/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Geometric.AhlforsRegular
public import PaperLib.MeasureTheory.Geometric.MetricSchmidtGame
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.MeasureTheory.Geometric.MetricSchmidtDim
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # McMullen's $\beta$-Absolute Game on Metric Spaces

Formalization of C. McMullen's $\beta$-absolute game (`0 < β < 1/3`) on metric spaces
$(X, d)$, including monotonicity in $S$ and $\beta$, transfer from $\beta$-absolute winning (for
all $\beta \in (0, 1/3)$) to Schmidt $\alpha$-winning (for all $\alpha \in (0, 1/2)$) on compact
intervals $[a, b] \subseteq \mathbb{R}$ (in particular $[0, 1]$), $\mathbb{R}$, and $\mathbb{R}^d$
($d \ge 1$), the Ahlfors $1$-regularity of Lebesgue measure on $[0, 1]$, and a discrete two-point
witness showing that the transfer fails on general complete metric spaces. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `McMullenGame.IsLegalAbsAliceMove`, `McMullenGame.IsLegalAbsBobMove`: legal move predicates for
  Alice and Bob in McMullen's $\beta$-absolute game.
* `McMullenGame.IsLegalAbsBobPrefix`, `McMullenGame.IsLegalAbsAlicePrefix`,
  `McMullenGame.IsLegalAbsPlay`: finite-prefix and infinite-play legality predicates.
* `McMullenGame.IsLegalAbsAliceStrategy`, `McMullenGame.IsLegalAbsBobStrategy`: legality
  predicates for full-history strategies.
* `McMullenGame.IsWinningAbsAliceStrategy`, `McMullenGame.IsBetaAbsWinning`,
  `McMullenGame.IsAbsWinning`: $\beta$-absolute winning and absolute winning sets.
* `McMullenGame.unitIntervalMeasure`: Lebesgue probability measure restricted to `[0, 1]`.

## Main results

* `McMullenGame.isLegalAbsPlay_playStrategies`: legal strategies generate a legal play.
* `McMullenGame.IsBetaAbsWinning.mono_set`, `McMullenGame.IsAbsWinning.mono_set`,
  `McMullenGame.IsBetaAbsWinning.mono_beta`: set-inclusion and $\beta$-monotonicity.
* `McMullenGame.isAbsWinning_empty_twoPointSet`: discrete two-point witness showing that absolute
  winning fails to imply Schmidt winning on general complete metric spaces.
* `McMullenGame.isAlphaWinning_of_isAbsWinning_Icc`,
  `McMullenGame.isAlphaWinning_of_isAbsWinning_unitInterval`,
  `McMullenGame.isAlphaWinning_of_isAbsWinning_real`,
  `McMullenGame.isAlphaWinning_of_isAbsWinning_euclidean`: McMullen-to-Schmidt transfer for all
  $\alpha \in (0, 1/2)$ on `[a, b]`, `[0, 1]`, `ℝ`, and `ℝ^d` (`d ≥ 1`).
* `McMullenGame.isProbabilityMeasure_unitIntervalMeasure`,
  `McMullenGame.isAhlforsRegularUpTo_unitIntervalMeasure`: Borel probability and Ahlfors
  `(1, 1, 2)`-regularity of `unitIntervalMeasure` up to scale `1`.
* `McMullenGame.IsAbsWinning.dimH_inter_isOpen_eq_unitInterval`,
  `McMullenGame.IsAbsWinning.dimH_eq_unitInterval`: local and global full Hausdorff dimension `1`
  for absolute winning subsets of `[0, 1]`.

## References

* C. T. McMullen, *Winning sets, quasiconformal maps and Diophantine approximation*,
  Geom. Funct. Anal. **20** (2010), 726–740, `doi:10.1007/s00039-010-0078-3`.
* R. Broderick, L. Fishman, D. Kleinbock, A. Reich, and B. Weiss, *The set of badly approximable
  vectors is strongly $C^1$ incompressible*, Math. Proc. Cambridge Philos. Soc. **153** (2012),
  319–339, `doi:10.1017/s0305004112000242`.
* P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Univ. Press, 1995,
  `doi:10.1017/CBO9780511623813`.
* K. J. Falconer, *Fractal Geometry: Mathematical Foundations and Applications*, 2nd ed., Wiley,
  2003, `doi:10.1002/0470013850`.
* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, Cambridge Univ. Press, 2016,
  `doi:10.1017/9781316460238`.
* David Lambert, David Simmons, Jiajie Zheng, *McMullen's game for equicontinuously-twisted
  badly approximable points in continued fractions and beta expansions*, arXiv:2512.04236 (2025)
  (source licensed under CC BY 4.0).

## Tags

McMullen game, absolute winning, Schmidt game, Hausdorff dimension, Ahlfors regularity
-/

public section

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology
open MetricSchmidtGame

namespace McMullenGame

/-! ### Legal moves, full-history plays, and winning predicates -/

section AbsGameDefs
variable {X : Type*}

/-- Legal move for Alice in McMullen's $\beta$-absolute game: Alice proposes a closed ball `Q` of
radius `0 < Q.radius ≤ β * P.radius` to remove from `P`. -/
@[expose] def IsLegalAbsAliceMove (β : ℝ) (P Q : ClosedBall X) : Prop :=
  IsPosBall Q ∧ Q.radius ≤ β * P.radius

/-- Definitional unfolding of `McMullenGame.IsLegalAbsAliceMove`. -/
theorem isLegalAbsAliceMove_def (β : ℝ) (P Q : ClosedBall X) :
    IsLegalAbsAliceMove β P Q = (IsPosBall Q ∧ Q.radius ≤ β * P.radius) := rfl

/-- Characterization of `McMullenGame.IsLegalAbsAliceMove` by positive radius and upper bound. -/
@[simp, grind =] theorem isLegalAbsAliceMove_iff (β : ℝ) (P Q : ClosedBall X) :
    IsLegalAbsAliceMove β P Q ↔ IsPosBall Q ∧ Q.radius ≤ β * P.radius := .rfl

section
variable [MetricSpace X]

/-- Legal move for Bob in McMullen's $\beta$-absolute game after Alice plays `A` inside `P`:
`Q` has positive radius, `Q.toSet ⊆ P.toSet \ A.toSet`, and `β * P.radius ≤ Q.radius`. -/
@[expose] def IsLegalAbsBobMove (β : ℝ) (P A Q : ClosedBall X) : Prop :=
  IsPosBall Q ∧ Q.toSet ⊆ P.toSet \ A.toSet ∧ β * P.radius ≤ Q.radius

/-- Definitional unfolding of `McMullenGame.IsLegalAbsBobMove`. -/
theorem isLegalAbsBobMove_def (β : ℝ) (P A Q : ClosedBall X) :
    IsLegalAbsBobMove β P A Q =
      (IsPosBall Q ∧ Q.toSet ⊆ P.toSet \ A.toSet ∧ β * P.radius ≤ Q.radius) := rfl

/-- Characterization of `McMullenGame.IsLegalAbsBobMove`. -/
@[simp, grind =] theorem isLegalAbsBobMove_iff (β : ℝ) (P A Q : ClosedBall X) :
    IsLegalAbsBobMove β P A Q ↔
      IsPosBall Q ∧ Q.toSet ⊆ P.toSet \ A.toSet ∧ β * P.radius ≤ Q.radius := .rfl

/-- Legality of a finite prefix `(B 0, A 0, ..., A (n - 1), B n)` in McMullen's $\beta$-game. -/
@[expose] def IsLegalAbsBobPrefix (β : ℝ) (n : ℕ) (B : Fin (n + 1) → ClosedBall X)
    (A : Fin n → ClosedBall X) : Prop :=
  IsPosBall (B 0) ∧ (∀ k : Fin n, IsLegalAbsAliceMove β (B k.castSucc) (A k)) ∧
    (∀ k : Fin n, IsLegalAbsBobMove β (B k.castSucc) (A k) (B k.succ))

/-- Definitional unfolding of `McMullenGame.IsLegalAbsBobPrefix`. -/
theorem isLegalAbsBobPrefix_def (β : ℝ) (n : ℕ) (B : Fin (n + 1) → ClosedBall X)
    (A : Fin n → ClosedBall X) :
    IsLegalAbsBobPrefix β n B A = (IsPosBall (B 0) ∧
      (∀ k, IsLegalAbsAliceMove β (B k.castSucc) (A k)) ∧
      (∀ k, IsLegalAbsBobMove β (B k.castSucc) (A k) (B k.succ))) := rfl

/-- Characterization of `McMullenGame.IsLegalAbsBobPrefix`. -/
theorem isLegalAbsBobPrefix_iff (β : ℝ) (n : ℕ)
    (B : Fin (n + 1) → ClosedBall X) (A : Fin n → ClosedBall X) :
    IsLegalAbsBobPrefix β n B A ↔ IsPosBall (B 0) ∧
      (∀ k, IsLegalAbsAliceMove β (B k.castSucc) (A k)) ∧
      (∀ k, IsLegalAbsBobMove β (B k.castSucc) (A k) (B k.succ)) := .rfl

/-- Legality of a finite prefix `(B 0, A 0, ..., B (n - 1), A (n - 1))` ending with Alice. -/
@[expose] def IsLegalAbsAlicePrefix (β : ℝ) (n : ℕ) (B A : Fin n → ClosedBall X) : Prop :=
  (∀ h0 : 0 < n, IsPosBall (B ⟨0, h0⟩)) ∧
    (∀ k : Fin n, IsLegalAbsAliceMove β (B k) (A k)) ∧
    (∀ (k : Fin n) (hk : k.val + 1 < n), IsLegalAbsBobMove β (B k) (A k) (B ⟨k.val + 1, hk⟩))

/-- Definitional unfolding of `McMullenGame.IsLegalAbsAlicePrefix`. -/
theorem isLegalAbsAlicePrefix_def (β : ℝ) (n : ℕ) (B A : Fin n → ClosedBall X) :
    IsLegalAbsAlicePrefix β n B A = ((∀ h0 : 0 < n, IsPosBall (B ⟨0, h0⟩)) ∧
      (∀ k, IsLegalAbsAliceMove β (B k) (A k)) ∧
      (∀ (k : Fin n) (hk : k.val + 1 < n),
        IsLegalAbsBobMove β (B k) (A k) (B ⟨k.val + 1, hk⟩))) := rfl

/-- Characterization of `McMullenGame.IsLegalAbsAlicePrefix`. -/
theorem isLegalAbsAlicePrefix_iff (β : ℝ) (n : ℕ) (B A : Fin n → ClosedBall X) :
    IsLegalAbsAlicePrefix β n B A ↔ (∀ h0 : 0 < n, IsPosBall (B ⟨0, h0⟩)) ∧
      (∀ k, IsLegalAbsAliceMove β (B k) (A k)) ∧
      (∀ (k : Fin n) (hk : k.val + 1 < n),
        IsLegalAbsBobMove β (B k) (A k) (B ⟨k.val + 1, hk⟩)) := .rfl

/-- Legality of an infinite play `(B, A)` in McMullen's $\beta$-absolute game. -/
@[expose] def IsLegalAbsPlay (β : ℝ) (B A : ℕ → ClosedBall X) : Prop :=
  IsPosBall (B 0) ∧ (∀ n, IsLegalAbsAliceMove β (B n) (A n)) ∧
    (∀ n, IsLegalAbsBobMove β (B n) (A n) (B (n + 1)))

/-- Definitional unfolding of `McMullenGame.IsLegalAbsPlay`. -/
theorem isLegalAbsPlay_def (β : ℝ) (B A : ℕ → ClosedBall X) :
    IsLegalAbsPlay β B A = (IsPosBall (B 0) ∧ (∀ n, IsLegalAbsAliceMove β (B n) (A n)) ∧
      (∀ n, IsLegalAbsBobMove β (B n) (A n) (B (n + 1)))) := rfl

/-- Characterization of `McMullenGame.IsLegalAbsPlay`. -/
theorem isLegalAbsPlay_iff (β : ℝ) (B A : ℕ → ClosedBall X) :
    IsLegalAbsPlay β B A ↔ IsPosBall (B 0) ∧ (∀ n, IsLegalAbsAliceMove β (B n) (A n)) ∧
      (∀ n, IsLegalAbsBobMove β (B n) (A n) (B (n + 1))) := .rfl

/-- Alice strategy `τ` is legal for McMullen's $\beta$-game if it answers every legal Bob prefix
with a legal Alice move. -/
@[expose] def IsLegalAbsAliceStrategy (β : ℝ) (τ : AliceStrategy X) : Prop :=
  ∀ (n : ℕ) (B : Fin (n + 1) → ClosedBall X),
    IsLegalAbsBobPrefix β n B (prefixAlice τ B) → IsLegalAbsAliceMove β (B (Fin.last n)) (τ n B)

/-- Definitional unfolding of `McMullenGame.IsLegalAbsAliceStrategy`. -/
theorem isLegalAbsAliceStrategy_def (β : ℝ) (τ : AliceStrategy X) :
    IsLegalAbsAliceStrategy β τ = (∀ n B,
      IsLegalAbsBobPrefix β n B (prefixAlice τ B) →
        IsLegalAbsAliceMove β (B (Fin.last n)) (τ n B)) := rfl

/-- Characterization of `McMullenGame.IsLegalAbsAliceStrategy`. -/
theorem isLegalAbsAliceStrategy_iff (β : ℝ) (τ : AliceStrategy X) :
    IsLegalAbsAliceStrategy β τ ↔ ∀ n B,
      IsLegalAbsBobPrefix β n B (prefixAlice τ B) →
        IsLegalAbsAliceMove β (B (Fin.last n)) (τ n B) := .rfl

/-- Bob strategy `σ` is legal for McMullen's $\beta$-game if its initial move is positive and
every subsequent move is a legal Bob response. -/
@[expose] def IsLegalAbsBobStrategy (β : ℝ) (σ : BobStrategy X) : Prop :=
  IsPosBall (σ 0 Fin.elim0) ∧
    ∀ (n : ℕ) (A : Fin (n + 1) → ClosedBall X),
      IsLegalAbsAlicePrefix β (n + 1) (prefixBob σ A) A →
        IsLegalAbsBobMove β (prefixBob σ A (Fin.last n)) (A (Fin.last n)) (σ (n + 1) A)

/-- Definitional unfolding of `McMullenGame.IsLegalAbsBobStrategy`. -/
theorem isLegalAbsBobStrategy_def (β : ℝ) (σ : BobStrategy X) :
    IsLegalAbsBobStrategy β σ = (IsPosBall (σ 0 Fin.elim0) ∧ ∀ n A,
      IsLegalAbsAlicePrefix β (n + 1) (prefixBob σ A) A →
        IsLegalAbsBobMove β (prefixBob σ A (Fin.last n)) (A (Fin.last n)) (σ (n + 1) A)) := rfl

/-- Characterization of `McMullenGame.IsLegalAbsBobStrategy`. -/
theorem isLegalAbsBobStrategy_iff (β : ℝ) (σ : BobStrategy X) :
    IsLegalAbsBobStrategy β σ ↔ IsPosBall (σ 0 Fin.elim0) ∧ ∀ n A,
      IsLegalAbsAlicePrefix β (n + 1) (prefixBob σ A) A →
        IsLegalAbsBobMove β (prefixBob σ A (Fin.last n)) (A (Fin.last n)) (σ (n + 1) A) := .rfl

/-- Alice strategy `τ` is $\beta$-absolute winning for `S` if it is legal and forces every legal
play's intersection to meet `S`. -/
@[expose] def IsWinningAbsAliceStrategy (β : ℝ) (S : Set X) (τ : AliceStrategy X) : Prop :=
  IsLegalAbsAliceStrategy β τ ∧
    ∀ B, IsLegalAbsPlay β B (playAlice τ B) → ((⋂ n, (B n).toSet) ∩ S).Nonempty

/-- Definitional unfolding of `McMullenGame.IsWinningAbsAliceStrategy`. -/
theorem isWinningAbsAliceStrategy_def (β : ℝ) (S : Set X) (τ : AliceStrategy X) :
    IsWinningAbsAliceStrategy β S τ = (IsLegalAbsAliceStrategy β τ ∧
      ∀ B, IsLegalAbsPlay β B (playAlice τ B) → ((⋂ n, (B n).toSet) ∩ S).Nonempty) := rfl

/-- Characterization of `McMullenGame.IsWinningAbsAliceStrategy`. -/
theorem isWinningAbsAliceStrategy_iff (β : ℝ) (S : Set X) (τ : AliceStrategy X) :
    IsWinningAbsAliceStrategy β S τ ↔ IsLegalAbsAliceStrategy β τ ∧
      ∀ B, IsLegalAbsPlay β B (playAlice τ B) → ((⋂ n, (B n).toSet) ∩ S).Nonempty := .rfl

/-- `S` is $\beta$-absolute winning in McMullen's game on `X`. -/
@[expose] def IsBetaAbsWinning (β : ℝ) (S : Set X) : Prop :=
  ∃ τ : AliceStrategy X, IsWinningAbsAliceStrategy β S τ

/-- Definitional unfolding of `McMullenGame.IsBetaAbsWinning`. -/
theorem isBetaAbsWinning_def (β : ℝ) (S : Set X) :
    IsBetaAbsWinning β S = ∃ τ : AliceStrategy X, IsWinningAbsAliceStrategy β S τ := rfl

/-- Characterization of `McMullenGame.IsBetaAbsWinning`. -/
theorem isBetaAbsWinning_iff (β : ℝ) (S : Set X) :
    IsBetaAbsWinning β S ↔ ∃ τ : AliceStrategy X, IsWinningAbsAliceStrategy β S τ := .rfl

/-- `S` is absolute winning (in McMullen's sense) if it is $\beta$-absolute winning for all
$\beta \in (0, 1/3)$. -/
@[expose] def IsAbsWinning (S : Set X) : Prop :=
  ∀ β : ℝ, 0 < β → β < 1 / 3 → IsBetaAbsWinning β S

/-- Definitional unfolding of `McMullenGame.IsAbsWinning`. -/
theorem isAbsWinning_def (S : Set X) :
    IsAbsWinning S = ∀ β : ℝ, 0 < β → β < 1 / 3 → IsBetaAbsWinning β S := rfl

/-- Characterization of `McMullenGame.IsAbsWinning`. -/
theorem isAbsWinning_iff (S : Set X) :
    IsAbsWinning S ↔ ∀ β : ℝ, 0 < β → β < 1 / 3 → IsBetaAbsWinning β S := .rfl

end

end AbsGameDefs

/-- The joint play of a legal McMullen Bob strategy `σ` and a legal McMullen Alice strategy `τ` is
a legal McMullen play. -/
theorem isLegalAbsPlay_playStrategies {X : Type*} [MetricSpace X] {β : ℝ}
    {σ : BobStrategy X} {τ : AliceStrategy X}
    (hσ : IsLegalAbsBobStrategy β σ) (hτ : IsLegalAbsAliceStrategy β τ) :
    IsLegalAbsPlay β (fun n ↦ (playStrategies σ τ n).1) (fun n ↦ (playStrategies σ τ n).2) := by
  set B := fun n ↦ (playStrategies σ τ n).1; set A := fun n ↦ (playStrategies σ τ n).2
  have hB0_pos : IsPosBall (B 0) := by dsimp [B]; rw [playStrategies_zero_fst]; exact hσ.1
  have hstep : ∀ n : ℕ, (∀ k ≤ n, IsLegalAbsAliceMove β (B k) (A k)) ∧
      (∀ k < n, IsLegalAbsBobMove β (B k) (A k) (B (k + 1))) := fun n ↦ by
    induction n with
    | zero =>
      refine ⟨fun k hk ↦ ?_, fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩
      obtain rfl : k = 0 := Nat.le_zero.mp hk
      simpa [A, B, playStrategies_snd_eq_playAlice] using hτ 0 (fun i ↦ B i.val)
        ⟨by simpa only [Fin.val_zero] using hB0_pos, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩
    | succ n ih =>
      have hprefB : prefixBob σ (fun i : Fin (n + 1) ↦ A i.val) = fun i ↦ B i.val :=
        funext fun i ↦ by
          simpa [B, A, prefixBob_apply, playBob_apply] using
            (playStrategies_fst_eq_playBob σ τ i.val).symm
      have hBn1 : IsLegalAbsBobMove β (B n) (A n) (B (n + 1)) := by
        have h := hσ.2 n (fun i ↦ A i.val)
          (hprefB ▸ ⟨fun _ ↦ hB0_pos, fun k ↦ ih.1 k.val (Nat.lt_succ_iff.mp k.isLt),
            fun k hk ↦ ih.2 k.val (Nat.lt_of_succ_lt_succ hk)⟩)
        simpa [B, A, hprefB, playStrategies_fst_eq_playBob] using h
      have hB_lt : ∀ k < n + 1, IsLegalAbsBobMove β (B k) (A k) (B (k + 1)) := fun k hk ↦
        (Nat.lt_succ_iff_lt_or_eq.mp hk).elim (ih.2 k) (fun h ↦ h ▸ hBn1)
      have hprefA : prefixAlice τ (fun i : Fin (n + 2) ↦ B i.val) = fun i ↦ A i.val :=
        funext fun i ↦ by
          simpa [A, B, prefixAlice_apply, playAlice_apply] using
            (playStrategies_snd_eq_playAlice σ τ i.val).symm
      have hAn1 : IsLegalAbsAliceMove β (B (n + 1)) (A (n + 1)) := by
        simpa [A, B, playStrategies_snd_eq_playAlice] using hτ (n + 1) (fun i ↦ B i.val)
          (hprefA ▸ ⟨by simpa only [Fin.val_zero] using hB0_pos,
            fun k ↦ ih.1 k.val (Nat.lt_succ_iff.mp k.isLt), fun k ↦ hB_lt k.val k.isLt⟩)
      exact ⟨fun k hk ↦ (Nat.eq_or_lt_of_le hk).elim (fun h ↦ h ▸ hAn1)
        (fun h ↦ ih.1 k (Nat.lt_succ_iff.mp h)), hB_lt⟩
  exact ⟨hB0_pos, fun n ↦ (hstep n).1 n le_rfl, fun n ↦ (hstep (n + 1)).2 n (Nat.lt_succ_self n)⟩

section AbsProperties
variable {X : Type*} [MetricSpace X] {S T : Set X} {β β' : ℝ}

/-- Every Bob ball in a legal McMullen play has positive radius. -/
theorem IsLegalAbsPlay.isPosBall_bob {B A : ℕ → ClosedBall X} (h : IsLegalAbsPlay β B A) :
    ∀ n, IsPosBall (B n)
  | 0 => h.1 | n + 1 => (h.2.2 n).1

/-- Bob's balls in a legal McMullen play form a decreasing nested sequence. -/
theorem IsLegalAbsPlay.antitone_bob {B A : ℕ → ClosedBall X} (h : IsLegalAbsPlay β B A) :
    Antitone (fun n ↦ (B n).toSet) :=
  antitone_nat_of_succ_le fun n ↦ (h.2.2 n).2.1.trans Set.sdiff_subset

/-- $\beta$-absolute winning is upward-closed under set inclusion. -/
theorem IsBetaAbsWinning.mono_set (hS : IsBetaAbsWinning β S) (hST : S ⊆ T) :
    IsBetaAbsWinning β T :=
  let ⟨τ, hleg, hwin⟩ := hS
  ⟨τ, hleg, fun B hplay ↦ let ⟨x, hxB, hxS⟩ := hwin B hplay; ⟨x, hxB, hST hxS⟩⟩

/-- Absolute winning is upward-closed under set inclusion. -/
theorem IsAbsWinning.mono_set (hS : IsAbsWinning S) (hST : S ⊆ T) : IsAbsWinning T :=
  fun β hβ0 hβ13 ↦ (hS β hβ0 hβ13).mono_set hST

private lemma isPosBall_abs_bob_prefix {n : ℕ} {B : Fin (n + 1) → ClosedBall X}
    {A : Fin n → ClosedBall X} (hpre : IsLegalAbsBobPrefix β n B A) (i : Fin (n + 1)) :
    IsPosBall (B i) := by
  cases i using Fin.cases with | zero => exact hpre.1 | succ k => exact (hpre.2.2 k).1

private lemma isLegalAbsBobPrefix_of_mono_beta {τ : AliceStrategy X} (hβle : β' ≤ β)
    (hτ : IsLegalAbsAliceStrategy β' τ) :
    ∀ (n : ℕ) (B : Fin (n + 1) → ClosedBall X),
      IsLegalAbsBobPrefix β n B (prefixAlice τ B) →
      IsLegalAbsBobPrefix β' n B (prefixAlice τ B) := by
  intro n
  induction n with
  | zero => intro B hpre; exact ⟨hpre.1, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k⟩
  | succ n ih =>
    intro B hpre
    let Binit : Fin (n + 1) → ClosedBall X := fun i ↦ B i.castSucc
    have hpre_init : IsLegalAbsBobPrefix β n Binit (prefixAlice τ Binit) :=
      ⟨hpre.1, fun k ↦ hpre.2.1 k.castSucc, fun k ↦ hpre.2.2 k.castSucc⟩
    have hpre'_init := ih Binit hpre_init
    have hAn : IsLegalAbsAliceMove β' (Binit (Fin.last n)) (τ n Binit) := hτ n Binit hpre'_init
    have hpref_cast : ∀ j : Fin n, prefixAlice τ B j.castSucc = prefixAlice τ Binit j := fun j ↦ by
      rw [prefixAlice_apply, prefixAlice_apply]; rfl
    have hpref_last : prefixAlice τ B (Fin.last n) = τ n Binit := by
      rw [prefixAlice_apply]; rfl
    have hBn1_pos := (isPosBall_abs_bob_prefix hpre_init (Fin.last n)).radius_nonneg
    have hBn1 : IsLegalAbsBobMove β' (B (Fin.last n).castSucc)
        (prefixAlice τ B (Fin.last n)) (B (Fin.last n).succ) := by
      have h := hpre.2.2 (Fin.last n)
      refine ⟨h.1, h.2.1, (mul_le_mul_of_nonneg_right hβle hBn1_pos).trans h.2.2⟩
    refine ⟨hpre.1, fun k ↦ ?_, fun k ↦ ?_⟩
    · cases k using Fin.lastCases with
      | last => rw [hpref_last]; exact hAn
      | cast j => rw [hpref_cast j]; exact hpre'_init.2.1 j
    · cases k using Fin.lastCases with
      | last => exact hBn1
      | cast j => rw [hpref_cast j]; exact hpre'_init.2.2 j

/-- **Monotonicity in $\beta$**: if $\beta' \le \beta$ and $S$ is $\beta'$-absolute winning,
then $S$ is $\beta$-absolute winning. -/
theorem IsBetaAbsWinning.mono_beta (hβle : β' ≤ β) (hS : IsBetaAbsWinning β' S) :
    IsBetaAbsWinning β S := by
  obtain ⟨τ, hleg, hwin⟩ := hS
  refine ⟨τ, fun n B hpre ↦ ?_, fun B hplay ↦ ?_⟩
  · have hAn := hleg n B (isLegalAbsBobPrefix_of_mono_beta hβle hleg n B hpre)
    have hpos := (isPosBall_abs_bob_prefix hpre (Fin.last n)).radius_nonneg
    exact ⟨hAn.1, hAn.2.trans (mul_le_mul_of_nonneg_right hβle hpos)⟩
  · have hpref : ∀ n : ℕ, IsLegalAbsBobPrefix β' n (fun i : Fin (n + 1) ↦ B i.val)
        (prefixAlice τ (fun i : Fin (n + 1) ↦ B i.val)) := fun n ↦
      isLegalAbsBobPrefix_of_mono_beta hβle hleg n (fun i ↦ B i.val)
        ⟨hplay.1, fun k ↦ hplay.2.1 k.val, fun k ↦ hplay.2.2 k.val⟩
    exact hwin B ⟨hplay.1, fun n ↦ (hpref (n + 1)).2.1 (Fin.last n),
      fun n ↦ (hpref (n + 1)).2.2 (Fin.last n)⟩

end AbsProperties

/-! ### Negative witness on a discrete two-point complete metric space -/

section DiscreteCounterexample

/-- On the two-point complete subspace `{0, 1} ⊆ ℝ`, `∅` is `β`-absolute winning for every
`β > 0` because no infinite legal McMullen play exists; hence `∅` is `IsAbsWinning` while failing
`MetricSchmidtGame.IsWinning`. -/
theorem isAbsWinning_empty_twoPointSet :
    IsAbsWinning (∅ : Set ({(0 : ℝ), 1} : Set ℝ)) ∧
      ¬ MetricSchmidtGame.IsWinning (∅ : Set ({(0 : ℝ), 1} : Set ℝ)) := by
  refine ⟨fun β hβ0 _ ↦ ?_, not_isWinning_empty⟩
  let τ : AliceStrategy ({(0 : ℝ), 1} : Set ℝ) :=
    fun n B ↦ ⟨(B (Fin.last n)).center, β * (B (Fin.last n)).radius⟩
  refine ⟨τ, fun n B hpre ↦ ⟨mul_pos hβ0 (isPosBall_abs_bob_prefix hpre (Fin.last n)).radius_pos,
      le_rfl⟩, fun B hplay ↦ ?_⟩
  exfalso
  have hB1_not_B0 : (B 0).center ∉ (B 1).toSet := fun hc ↦ by
    have hc' := (hplay.2.2 0).2.1 hc
    have hcA : (B 0).center ∈ (playAlice τ B 0).toSet := by
      rw [ClosedBall.mem_toSet_iff]
      change dist (B 0).center (B 0).center ≤ _
      rw [dist_self]
      exact (hplay.2.1 0).1.radius_nonneg
    exact hc'.2 hcA
  have hB1_center_ne : (B 1).center ≠ (B 0).center := fun heq ↦
    hB1_not_B0 (heq ▸ ClosedBall.center_mem_toSet (hplay.isPosBall_bob 1).radius_nonneg)
  have hdist_twoPoint : ∀ x y : ({(0 : ℝ), 1} : Set ℝ), x ≠ y → dist x y = 1 := by
    intro x y hne
    rcases x.property with hx | hx <;> rcases y.property with hy | hy
    · exact absurd (Subtype.ext (hx.trans hy.symm)) hne
    · change |(x : ℝ) - (y : ℝ)| = 1
      rw [hx, hy]; norm_num
    · change |(x : ℝ) - (y : ℝ)| = 1
      rw [hx, hy]; norm_num
    · exact absurd (Subtype.ext (hx.trans hy.symm)) hne
  have hdist_eq1 : dist (B 0).center (B 1).center = 1 :=
    hdist_twoPoint (B 0).center (B 1).center hB1_center_ne.symm
  have hB1_rad_lt1 : (B 1).radius < 1 := by
    by_contra hge; push Not at hge
    exact hB1_not_B0 (ClosedBall.mem_toSet_iff.mpr (hdist_eq1.le.trans hge))
  have hB2_sub : (B 2).toSet ⊆ (B 1).toSet \ (playAlice τ B 1).toSet := (hplay.2.2 1).2.1
  have hB2_center_mem : (B 2).center ∈ (B 1).toSet \ (playAlice τ B 1).toSet :=
    hB2_sub (ClosedBall.center_mem_toSet (hplay.isPosBall_bob 2).radius_nonneg)
  have hB2_eq_B1 : (B 2).center = (B 1).center := by
    by_contra hne
    have hdist21 : dist (B 2).center (B 1).center = 1 :=
      hdist_twoPoint (B 2).center (B 1).center hne
    have hle := ClosedBall.mem_toSet_iff.mp hB2_center_mem.1
    linarith
  exact hB2_center_mem.2 (ClosedBall.mem_toSet_iff.mpr (by
    rw [hB2_eq_B1]
    change dist (B 1).center (B 1).center ≤ _
    rw [dist_self]
    exact (hplay.2.1 1).1.radius_nonneg))

end DiscreteCounterexample

/-! ### Transfer from McMullen's game to Schmidt's game -/

section McMullenToSchmidt

private lemma exists_wait_index (r₀ : ℝ) {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ht : 0 < t) : ∃ n : ℕ, q ^ n * r₀ ≤ t := by
  have htend : Tendsto (fun n : ℕ ↦ q ^ n * r₀) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const r₀
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds ht)).exists
  exact ⟨n, hn.le⟩

private noncomputable def waitIndex (r₀ q t : ℝ) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, q ^ n * r₀ ≤ t then Nat.find h else 0

private lemma waitIndex_spec (r₀ : ℝ) {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ht : 0 < t) : q ^ (waitIndex r₀ q t) * r₀ ≤ t := by
  classical
  have h := exists_wait_index r₀ hq0 hq1 ht
  simpa [waitIndex, h] using Nat.find_spec h

private noncomputable def projIcc {a b : ℝ} (hab : a ≤ b) (y : ℝ) : Set.Icc a b :=
  ⟨max a (min b y), le_max_left _ _, max_le hab (min_le_left _ _)⟩

private lemma projIcc_coe_of_mem {a b : ℝ} (hab : a ≤ b) {y : ℝ} (hy : y ∈ Set.Icc a b) :
    (projIcc hab y : ℝ) = y := by
  dsimp [projIcc]
  rw [min_eq_right hy.2, max_eq_right hy.1]

private lemma radius_bob_prefix_schmidt {X : Type*} [MetricSpace X] {α β : ℝ}
    {n : ℕ} {B : Fin (n + 1) → ClosedBall X} {A : Fin n → ClosedBall X}
    (hpre : IsLegalBobPrefix α β n B A) (i : Fin (n + 1)) :
    (B i).radius = (α * β) ^ i.val * (B 0).radius := by
  rcases i with ⟨v, hv⟩; induction v with
  | zero => simp
  | succ j ih =>
    have hj : j < n := Nat.lt_of_succ_lt_succ hv
    have hmA := hpre.2.1 ⟨j, hj⟩; have hmB := hpre.2.2 ⟨j, hj⟩
    have ihj := ih (lt_trans (Nat.lt_succ_self j) hv)
    have hsucc : (⟨j, hj⟩ : Fin n).succ = ⟨j + 1, hv⟩ := rfl
    have hcast : (⟨j, hj⟩ : Fin n).castSucc = ⟨j, lt_trans (Nat.lt_succ_self j) hv⟩ := rfl
    rw [hsucc] at hmB; rw [hcast] at hmA; rw [hmB.2.2, hmA.2.2, ihj, pow_succ]; ring

private lemma isPosBall_bob_prefix_schmidt {X : Type*} [MetricSpace X] {α β : ℝ}
    {n : ℕ} {B : Fin (n + 1) → ClosedBall X} {A : Fin n → ClosedBall X}
    (hpre : IsLegalBobPrefix α β n B A) (i : Fin (n + 1)) : IsPosBall (B i) := by
  cases i using Fin.cases with | zero => exact hpre.1 | succ k => exact (hpre.2.2 k).1

private lemma waitBall_spec {a b α : ℝ} (hab : a < b) (hα0 : 0 < α) (hα1 : α < 1 / 2)
    {B : ClosedBall (Set.Icc a b)} (hB : IsPosBall B) (hBr : B.radius ≤ (b - a) / 2) :
    let lo : ℝ := max a ((B.center : ℝ) - B.radius)
    let hi : ℝ := min b ((B.center : ℝ) + B.radius)
    let c : Set.Icc a b := projIcc hab.le ((lo + hi) / 2)
    let A : ClosedBall (Set.Icc a b) := ⟨c, α * B.radius⟩
    IsLegalMove α B A ∧ ∀ x ∈ A.toSet, a < (x : ℝ) ∧ (x : ℝ) < b := by
  intro lo hi c A
  have hz_mem := B.center.property
  have hlo_a : a ≤ lo := le_max_left _ _
  have hhi_b : hi ≤ b := min_le_left _ _
  have hlo_z : lo ≤ (B.center : ℝ) := max_le hz_mem.1 (by linarith [hB.radius_pos])
  have hz_hi : (B.center : ℝ) ≤ hi := le_min hz_mem.2 (by linarith [hB.radius_pos])
  have hlen : B.radius ≤ hi - lo := by
    by_cases hz_mid : (B.center : ℝ) ≤ (a + b) / 2
    · have hhi_eq : hi = (B.center : ℝ) + B.radius := min_eq_right (by linarith)
      linarith
    · have hlo_eq : lo = (B.center : ℝ) - B.radius := max_eq_right (by linarith)
      linarith
  have hc_mem : (lo + hi) / 2 ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
  have hc_eq : (c : ℝ) = (lo + hi) / 2 := projIcc_coe_of_mem hab.le hc_mem
  have hA_rad_lt : α * B.radius < (hi - lo) / 2 := by nlinarith [hB.radius_pos]
  refine ⟨⟨mul_pos hα0 hB.radius_pos, fun x hx ↦ ?_, rfl⟩, fun x hx ↦ ?_⟩
  · rw [ClosedBall.mem_toSet_iff] at hx ⊢
    change |(x : ℝ) - (c : ℝ)| ≤ α * B.radius at hx
    rw [hc_eq, abs_le] at hx
    have hx_lo : (B.center : ℝ) - B.radius ≤ (x : ℝ) := by
      have : lo ≤ (x : ℝ) := by linarith
      exact (le_max_right _ _).trans this
    have hx_hi : (x : ℝ) ≤ (B.center : ℝ) + B.radius := by
      have : (x : ℝ) ≤ hi := by linarith
      exact this.trans (min_le_right _ _)
    change |(x : ℝ) - (B.center : ℝ)| ≤ B.radius
    rw [abs_le]; constructor <;> linarith
  · rw [ClosedBall.mem_toSet_iff] at hx
    change |(x : ℝ) - (c : ℝ)| ≤ α * B.radius at hx
    rw [hc_eq, abs_le] at hx
    constructor <;> linarith

private lemma stepBall_spec {a b α β : ℝ} (hab : a < b) (hα0 : 0 < α) (hβ0 : 0 ≤ β)
    (h2αβ : 2 * α + β < 1) {B M : ClosedBall (Set.Icc a b)} (hB : IsPosBall B)
    (hB_int : ∀ x ∈ B.toSet, a < (x : ℝ) ∧ (x : ℝ) < b) (hM : M.radius ≤ β * B.radius) :
    let z : ℝ := B.center
    let R : ℝ := B.radius
    let ζ : ℝ := M.center
    let y : ℝ := if z ≤ ζ then z - (1 - α) * R else z + (1 - α) * R
    let A : ClosedBall (Set.Icc a b) := ⟨projIcc hab.le y, α * R⟩
    IsLegalMove α B A ∧ A.toSet ⊆ B.toSet \ M.toSet := by
  intro z R ζ y A
  have hR_pos : 0 < R := hB.radius_pos
  have hα_lt1 : α < 1 := by linarith
  have hαR_le : α * R ≤ R := mul_le_of_le_one_left hR_pos.le hα_lt1.le
  have hsub_eq : (1 - α) * R = R - α * R := by ring
  have ha_not : (⟨a, le_refl a, hab.le⟩ : Set.Icc a b) ∉ B.toSet := fun hmem ↦
    (hB_int _ hmem).1.ne rfl
  have hb_not : (⟨b, hab.le, le_refl b⟩ : Set.Icc a b) ∉ B.toSet := fun hmem ↦
    (hB_int _ hmem).2.ne rfl
  rw [ClosedBall.mem_toSet_iff] at ha_not hb_not
  change ¬ |a - z| ≤ R at ha_not
  change ¬ |b - z| ≤ R at hb_not
  have hza : a < z - R := by
    rw [not_le] at ha_not
    have hz_a : a ≤ z := B.center.property.1
    rw [abs_of_nonpos (by linarith)] at ha_not
    linarith
  have hzb : z + R < b := by
    rw [not_le] at hb_not
    have hz_b : z ≤ b := B.center.property.2
    rw [abs_of_nonneg (by linarith)] at hb_not
    linarith
  have hy_mem : y ∈ Set.Icc a b := by
    have hmul : (1 - α) * R ≤ R := mul_le_of_le_one_left hR_pos.le (by linarith)
    dsimp [y]; split_ifs <;> constructor <;> linarith
  have hy_eq : (projIcc hab.le y : ℝ) = y := projIcc_coe_of_mem hab.le hy_mem
  have hx_in_B : ∀ x : Set.Icc a b, |(x : ℝ) - y| ≤ α * R → |(x : ℝ) - z| ≤ R := fun x hx ↦ by
    dsimp [y] at hx
    rw [hsub_eq] at hx
    split_ifs at hx <;> rw [abs_le] at hx ⊢ <;> constructor <;> linarith
  refine ⟨⟨mul_pos hα0 hR_pos, fun x hx ↦ ?_, rfl⟩, fun x hx ↦ ⟨?_, ?_⟩⟩
  · rw [ClosedBall.mem_toSet_iff] at hx ⊢
    change |(x : ℝ) - (projIcc hab.le y : ℝ)| ≤ α * R at hx
    rw [hy_eq] at hx
    exact hx_in_B x hx
  · rw [ClosedBall.mem_toSet_iff] at hx ⊢
    change |(x : ℝ) - (projIcc hab.le y : ℝ)| ≤ α * R at hx
    rw [hy_eq] at hx
    exact hx_in_B x hx
  · intro hxM
    rw [ClosedBall.mem_toSet_iff] at hx hxM
    change |(x : ℝ) - (projIcc hab.le y : ℝ)| ≤ α * R at hx
    change |(x : ℝ) - ζ| ≤ M.radius at hxM
    rw [hy_eq] at hx
    dsimp [y] at hx
    rw [hsub_eq] at hx
    have h2R : (2 * α + β) * R < R := by
      simpa [one_mul] using mul_lt_mul_of_pos_right h2αβ hR_pos
    have hsum : 2 * (α * R) + β * R < R := by linarith
    have hM' : M.radius ≤ β * R := hM
    split_ifs at hx with hle <;> rw [abs_le] at hx hxM <;> linarith

private lemma aliceStrategy_cast {X : Type*} (τ : AliceStrategy X) {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    {B₁ : Fin (m₁ + 1) → ClosedBall X} {B₂ : Fin (m₂ + 1) → ClosedBall X}
    (hB : ∀ i : ℕ, (h1 : i < m₁ + 1) → (h2 : i < m₂ + 1) → B₁ ⟨i, h1⟩ = B₂ ⟨i, h2⟩) :
    τ m₁ B₁ = τ m₂ B₂ := by
  subst hm; congr 1; funext i; exact hB i.val i.isLt i.isLt

private lemma exists_absParam_of_schmidt {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hγ0 : 0 < γ) :
    ∃ β : ℝ, 0 < β ∧ β < 1 / 3 ∧ β ≤ α * γ ∧ 2 * α + β < 1 := by
  let β : ℝ := min (α * γ / 2) (min ((1 - 2 * α) / 2) (1 / 4))
  have hβ0 : 0 < β := lt_min (by positivity) (lt_min (by linarith) (by norm_num))
  have hβ13 : β < 1 / 3 := (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num))
  have hβ_le_αγ : β ≤ α * γ := (min_le_left _ _).trans (half_le_self (by positivity))
  have h2α_add_β : 2 * α + β < 1 := by
    have h1 : β ≤ (1 - 2 * α) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  exact ⟨β, hβ0, hβ13, hβ_le_αγ, h2α_add_β⟩

private lemma isLegalBobPrefix_of_isLegalPlay {X : Type*} [MetricSpace X] {α γ : ℝ}
    {τ : AliceStrategy X} {B : ℕ → ClosedBall X} (hplay : IsLegalPlay α γ B (playAlice τ B))
    (n : ℕ) :
    IsLegalBobPrefix α γ n (fun i : Fin (n + 1) ↦ B i.val)
      (prefixAlice τ (fun i : Fin (n + 1) ↦ B i.val)) :=
  ⟨hplay.1, fun k ↦ by
    have hAeq : prefixAlice τ (fun i : Fin (n + 1) ↦ B i.val) k = playAlice τ B k.val := by
      rw [prefixAlice_apply, playAlice_apply]
    rw [hAeq]; exact hplay.2.1 k.val, fun k ↦ hplay.2.2 k.val⟩

/-- **McMullen-to-Schmidt transfer on `[a, b]`**: if `a < b` and `S ⊆ [a, b]` is $\beta$-absolute
winning for all $\beta \in (0, 1/3)$, then `S` is $\alpha$-winning in Schmidt's game on `[a, b]`
for all $\alpha \in (0, 1/2)$. -/
theorem isAlphaWinning_of_isAbsWinning_Icc {a b : ℝ} (hab : a < b) {S : Set (Set.Icc a b)}
    (hS : IsAbsWinning S) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    IsAlphaWinning α S := by
  classical
  intro γ hγ0 hγ1
  obtain ⟨β, hβ0, hβ13, hβ_le_αγ, h2α_add_β⟩ := exists_absParam_of_schmidt hα0 hα1 hγ0
  obtain ⟨τM, hτM_leg, hτM_win⟩ := hS β hβ0 hβ13
  let n₀Of : ClosedBall (Set.Icc a b) → ℕ := fun B₀ ↦ waitIndex B₀.radius (α * γ) ((b - a) / 2)
  let waitBall : ClosedBall (Set.Icc a b) → ClosedBall (Set.Icc a b) := fun B ↦
    let lo : ℝ := max a ((B.center : ℝ) - B.radius)
    let hi : ℝ := min b ((B.center : ℝ) + B.radius)
    ⟨projIcc hab.le ((lo + hi) / 2), α * B.radius⟩
  let stepBall : ClosedBall (Set.Icc a b) → ClosedBall (Set.Icc a b) → ClosedBall (Set.Icc a b) :=
    fun B M ↦
      let z : ℝ := B.center
      let R : ℝ := B.radius
      let ζ : ℝ := M.center
      let y : ℝ := if z ≤ ζ then z - (1 - α) * R else z + (1 - α) * R
      ⟨projIcc hab.le y, α * R⟩
  let τ : AliceStrategy (Set.Icc a b) := fun n B ↦
    let n₀ := n₀Of (B 0)
    if _hlt : n < n₀ then ⟨(B (Fin.last n)).center, α * (B (Fin.last n)).radius⟩
    else if _heq : n = n₀ then waitBall (B (Fin.last n))
    else if hgt : n₀ + 1 ≤ n then
      let m := n - (n₀ + 1)
      let Bsub : Fin (m + 1) → ClosedBall (Set.Icc a b) := fun i ↦
        B ⟨n₀ + 1 + i.val, by have := i.isLt; omega⟩
      stepBall (B (Fin.last n)) (τM m Bsub)
    else waitBall (B (Fin.last n))
  have hα_le1 : α ≤ 1 := by linarith
  have hαγ0 : 0 < α * γ := mul_pos hα0 hγ0
  have hαγ1 : α * γ < 1 := (mul_lt_of_lt_one_left hγ0 (hα1.trans (by norm_num))).trans hγ1
  have hinv : ∀ (n : ℕ) (B : Fin (n + 1) → ClosedBall (Set.Icc a b)),
      IsLegalBobPrefix α γ n B (prefixAlice τ B) →
      IsLegalMove α (B (Fin.last n)) (τ n B) ∧
        (n₀Of (B 0) ≤ n → ∀ x ∈ (τ n B).toSet, a < (x : ℝ) ∧ (x : ℝ) < b) ∧
        (∀ hm : n₀Of (B 0) < n,
          let n₀ := n₀Of (B 0)
          let m := n - (n₀ + 1)
          let Bsub : Fin (m + 1) → ClosedBall (Set.Icc a b) := fun i ↦
            B ⟨n₀ + 1 + i.val, by omega⟩
          IsLegalAbsBobPrefix β m Bsub (prefixAlice τM Bsub) ∧
            (τ n B).toSet ⊆ (B (Fin.last n)).toSet \ (τM m Bsub).toSet) := by
    intro n
    induction n with
    | zero =>
      intro B hpre
      set n₀ := n₀Of (B 0)
      by_cases hlt : 0 < n₀
      · have hτeq : τ 0 B = ⟨(B 0).center, α * (B 0).radius⟩ := by
          dsimp only [τ]; rw [dite_eq_left_of_eq_true (eq_true hlt), Fin.last_zero]
        have hpos := isPosBall_bob_prefix_schmidt hpre 0
        refine ⟨?_, fun hle ↦ absurd hle (not_le.mpr hlt), fun hm ↦ absurd hm (not_lt.mpr hlt.le)⟩
        rw [hτeq]
        exact ⟨mul_pos hα0 hpos.radius_pos, Metric.closedBall_subset_closedBall
          (mul_le_of_le_one_left hpos.radius_nonneg hα_le1), rfl⟩
      · have heq : (0 : ℕ) = n₀ := by omega
        have hτeq : τ 0 B = waitBall (B 0) := by
          dsimp only [τ]
          rw [dite_eq_right_of_eq_false (eq_false hlt),
            dite_eq_left_of_eq_true (eq_true heq), Fin.last_zero]
        have hpos := isPosBall_bob_prefix_schmidt hpre 0
        have hBr : (B 0).radius ≤ (b - a) / 2 := by
          have hs := waitIndex_spec (B 0).radius hαγ0 hαγ1 (half_pos (sub_pos.mpr hab))
          change (α * γ) ^ n₀ * (B 0).radius ≤ (b - a) / 2 at hs
          rwa [← heq, pow_zero, one_mul] at hs
        have hw := waitBall_spec hab hα0 hα1 hpos hBr
        rw [hτeq]
        exact ⟨hw.1, fun _ ↦ hw.2, fun hm ↦ absurd hm (by omega)⟩
    | succ k ih =>
      intro B hpre
      let Binit : Fin (k + 1) → ClosedBall (Set.Icc a b) := fun i ↦ B i.castSucc
      have hpre_init : IsLegalBobPrefix α γ k Binit (prefixAlice τ Binit) :=
        ⟨hpre.1, fun j ↦ hpre.2.1 j.castSucc, fun j ↦ hpre.2.2 j.castSucc⟩
      obtain ⟨_, ih_int, ih_abs⟩ := ih Binit hpre_init
      set n₀ := n₀Of (B 0)
      by_cases hlt : k + 1 < n₀
      · -- Step 1 (wait phase): shrink concentrically until `(α * γ) ^ n₀ * r(B 0) ≤ (b - a) / 2`.
        have hτeq : τ (k + 1) B =
            ⟨(B (Fin.last (k + 1))).center, α * (B (Fin.last (k + 1))).radius⟩ := by
          dsimp only [τ]; rw [dite_eq_left_of_eq_true (eq_true hlt)]
        have hpos := isPosBall_bob_prefix_schmidt hpre (Fin.last (k + 1))
        refine ⟨?_, fun hle ↦ absurd hle (not_le.mpr hlt), fun hm ↦ absurd hm (not_lt.mpr hlt.le)⟩
        rw [hτeq]
        exact ⟨mul_pos hα0 hpos.radius_pos, Metric.closedBall_subset_closedBall
          (mul_le_of_le_one_left hpos.radius_nonneg hα_le1), rfl⟩
      · by_cases heq : k + 1 = n₀
        · -- Step 2 (centering phase): recenter inside `(a, b)` at round `n₀`.
          have hτeq : τ (k + 1) B = waitBall (B (Fin.last (k + 1))) := by
            dsimp only [τ]
            rw [dite_eq_right_of_eq_false (eq_false hlt),
              dite_eq_left_of_eq_true (eq_true heq)]
          have hpos := isPosBall_bob_prefix_schmidt hpre (Fin.last (k + 1))
          have hBr : (B (Fin.last (k + 1))).radius ≤ (b - a) / 2 := by
            have hs := waitIndex_spec (B 0).radius hαγ0 hαγ1 (half_pos (sub_pos.mpr hab))
            change (α * γ) ^ n₀ * (B 0).radius ≤ (b - a) / 2 at hs
            have hrad := radius_bob_prefix_schmidt hpre (Fin.last (k + 1))
            have hrad' : (B (Fin.last (k + 1))).radius = (α * γ) ^ n₀ * (B 0).radius := by
              simpa [heq] using hrad
            linarith
          have hw := waitBall_spec hab hα0 hα1 hpos hBr
          rw [hτeq]
          exact ⟨hw.1, fun _ ↦ hw.2, fun hm ↦ absurd hm (by omega)⟩
        · -- Step 3 (McMullen evasion phase): lift shifted prefix to `τM` and evade inside `(a, b)`.
          have hgt : n₀ + 1 ≤ k + 1 := by omega
          have hle_k : n₀ ≤ k := by omega
          let m := k + 1 - (n₀ + 1)
          let Bsub : Fin (m + 1) → ClosedBall (Set.Icc a b) := fun i ↦
            B ⟨n₀ + 1 + i.val, by omega⟩
          have hτeq : τ (k + 1) B = stepBall (B (Fin.last (k + 1))) (τM m Bsub) := by
            dsimp only [τ]
            rw [dite_eq_right_of_eq_false (eq_false hlt),
              dite_eq_right_of_eq_false (eq_false heq),
              dite_eq_left_of_eq_true (eq_true hgt)]
          have hpreM : IsLegalAbsBobPrefix β m Bsub (prefixAlice τM Bsub) := by
            by_cases hk_eq : k = n₀
            · have hm0 : m = 0 := by omega
              refine ⟨isPosBall_bob_prefix_schmidt hpre _,
                fun j ↦ absurd j.isLt (by omega), fun j ↦ absurd j.isLt (by omega)⟩
            · have hk_gt : n₀ < k := by omega
              obtain ⟨hpreM_init, hsub_init⟩ := ih_abs hk_gt
              let m' := k - (n₀ + 1)
              have hm_succ : m = m' + 1 := by omega
              let Bsub_init : Fin (m' + 1) → ClosedBall (Set.Icc a b) := fun i ↦
                Binit ⟨n₀ + 1 + i.val, by omega⟩
              have hM_init := hτM_leg m' Bsub_init hpreM_init
              have hpref_cast : ∀ j : Fin m',
                  prefixAlice τM Bsub ⟨j.val, by omega⟩ = prefixAlice τM Bsub_init j :=
                fun j ↦ by
                  rw [prefixAlice_apply, prefixAlice_apply]
                  exact aliceStrategy_cast τM rfl fun i _ _ ↦ rfl
              have hpref_last : prefixAlice τM Bsub ⟨m', by omega⟩ = τM m' Bsub_init := by
                rw [prefixAlice_apply]
                exact aliceStrategy_cast τM rfl fun i _ _ ↦ rfl
              refine ⟨isPosBall_bob_prefix_schmidt hpre _, fun j ↦ ?_, fun j ↦ ?_⟩
              · by_cases hj : j.val < m'
                · have h1 := hpreM_init.2.1 ⟨j.val, hj⟩
                  have hp_eq : prefixAlice τM Bsub j = prefixAlice τM Bsub_init ⟨j.val, hj⟩ := by
                    have hj_fin : (⟨j.val, by omega⟩ : Fin m) = j := Fin.ext rfl
                    calc prefixAlice τM Bsub j = prefixAlice τM Bsub ⟨j.val, by omega⟩ :=
                            congrArg (prefixAlice τM Bsub) hj_fin.symm
                      _ = prefixAlice τM Bsub_init ⟨j.val, hj⟩ := hpref_cast ⟨j.val, hj⟩
                  have hc_eq : Bsub j.castSucc = Bsub_init (Fin.castSucc ⟨j.val, hj⟩) := by
                    apply congrArg B; ext; rfl
                  rw [hp_eq, hc_eq]
                  exact h1
                · have hj_eq : j.val = m' := by omega
                  have hp_eq : prefixAlice τM Bsub j = τM m' Bsub_init := by
                    have hj_fin : j = ⟨m', by omega⟩ := Fin.ext hj_eq
                    rw [hj_fin]; exact hpref_last
                  have hc_eq : Bsub j.castSucc = Bsub_init (Fin.last m') := by
                    apply congrArg B; ext; simp [hj_eq]
                  rw [hp_eq, hc_eq]
                  exact hM_init
              · by_cases hj : j.val < m'
                · have h1 := hpreM_init.2.2 ⟨j.val, hj⟩
                  have hp_eq : prefixAlice τM Bsub j = prefixAlice τM Bsub_init ⟨j.val, hj⟩ := by
                    have hj_fin : (⟨j.val, by omega⟩ : Fin m) = j := Fin.ext rfl
                    calc prefixAlice τM Bsub j = prefixAlice τM Bsub ⟨j.val, by omega⟩ :=
                            congrArg (prefixAlice τM Bsub) hj_fin.symm
                      _ = prefixAlice τM Bsub_init ⟨j.val, hj⟩ := hpref_cast ⟨j.val, hj⟩
                  have hc_eq : Bsub j.castSucc = Bsub_init (Fin.castSucc ⟨j.val, hj⟩) := by
                    apply congrArg B; ext; rfl
                  have hs_eq : Bsub j.succ = Bsub_init (Fin.succ ⟨j.val, hj⟩) := by
                    apply congrArg B; ext; rfl
                  rw [hp_eq, hc_eq, hs_eq]
                  exact h1
                · have hj_eq : j.val = m' := by omega
                  have hp_eq : prefixAlice τM Bsub j = τM m' Bsub_init := by
                    have hj_fin : j = ⟨m', by omega⟩ := Fin.ext hj_eq
                    rw [hj_fin]; exact hpref_last
                  have hc_eq : Bsub j.castSucc = Binit (Fin.last k) := by
                    apply congrArg B; ext; simp [hj_eq]; omega
                  have hs_eq : Bsub j.succ = B (Fin.last (k + 1)) := by
                    apply congrArg B; ext; simp [hj_eq]; omega
                  have hB_move := hpre.2.2 (Fin.last k)
                  have hA_move := hpre.2.1 (Fin.last k)
                  have hA_eq : prefixAlice τ B (Fin.last k) = τ k Binit := by
                    rw [prefixAlice_apply]; rfl
                  have hBlast_k : B (Fin.last k).castSucc = Binit (Fin.last k) := rfl
                  have hBlast_succ : B (Fin.last k).succ = B (Fin.last (k + 1)) := rfl
                  rw [hA_eq, hBlast_succ] at hB_move
                  rw [hA_eq, hBlast_k] at hA_move
                  have hsub1 : (B (Fin.last (k + 1))).toSet ⊆ (Binit (Fin.last k)).toSet \
                      (τM m' Bsub_init).toSet :=
                    hB_move.2.1.trans hsub_init
                  have hpos_k :=
                    (isPosBall_bob_prefix_schmidt hpre_init (Fin.last k)).radius_nonneg
                  have hrad1 :
                      β * (Binit (Fin.last k)).radius ≤ (B (Fin.last (k + 1))).radius := by
                    rw [hB_move.2.2, hA_move.2.2, ← mul_assoc, mul_comm γ α]
                    exact mul_le_mul_of_nonneg_right hβ_le_αγ hpos_k
                  rw [hp_eq, hc_eq, hs_eq]
                  exact ⟨isPosBall_bob_prefix_schmidt hpre (Fin.last (k + 1)), hsub1, hrad1⟩
          have hM_leg := hτM_leg m Bsub hpreM
          have hBlast_eq : Bsub (Fin.last m) = B (Fin.last (k + 1)) := by
            apply congrArg B; ext; simp [m]; omega
          have hM_rad : (τM m Bsub).radius ≤ β * (B (Fin.last (k + 1))).radius := by
            rw [← hBlast_eq]; exact hM_leg.2
          have hB_int : ∀ x ∈ (B (Fin.last (k + 1))).toSet, a < (x : ℝ) ∧ (x : ℝ) < b := by
            have hB_sub : (B (Fin.last (k + 1))).toSet ⊆ (τ k Binit).toSet := by
              have hA_eq : prefixAlice τ B (Fin.last k) = τ k Binit := by
                rw [prefixAlice_apply]; rfl
              have hB_succ : B (Fin.last k).succ = B (Fin.last (k + 1)) := rfl
              have hm := (hpre.2.2 (Fin.last k)).2.1
              rw [hA_eq, hB_succ] at hm; exact hm
            exact fun x hx ↦ ih_int hle_k x (hB_sub hx)
          have hs := stepBall_spec hab hα0 hβ0.le h2α_add_β
            (isPosBall_bob_prefix_schmidt hpre (Fin.last (k + 1))) hB_int hM_rad
          rw [hτeq]
          refine ⟨hs.1, fun _ x hx ↦ hB_int x (hs.2 hx).1, fun _ ↦ ⟨hpreM, hs.2⟩⟩
  refine ⟨τ, fun n B hpre ↦ (hinv n B hpre).1, fun B hplay ↦ ?_⟩
  have hpre_n := isLegalBobPrefix_of_isLegalPlay hplay
  let n₀ := n₀Of (B 0)
  let B_M : ℕ → ClosedBall (Set.Icc a b) := fun m ↦ B (n₀ + 1 + m)
  have hplay_M : IsLegalAbsPlay β B_M (playAlice τM B_M) := by
    refine ⟨hplay.isPosBall_bob (n₀ + 1), fun m ↦ ?_, fun m ↦ ?_⟩
    · have hm_gt : n₀Of ((fun i : Fin (n₀ + 1 + m + 1) ↦ B i.val) 0) < n₀ + 1 + m := by
        change n₀Of (B 0) < n₀ + 1 + m; omega
      have h := (hinv (n₀ + 1 + m) (fun i ↦ B i.val) (hpre_n (n₀ + 1 + m))).2.2 hm_gt
      have hpreM := h.1
      have hM_leg := hτM_leg _ _ hpreM
      dsimp only at hM_leg
      change IsLegalAbsAliceMove β _ _ at hM_leg
      have hdim : n₀ + 1 + m - (n₀Of (B (0 : Fin (n₀ + 1 + m + 1)).val) + 1) = m := by
        change n₀ + 1 + m - (n₀ + 1) = m; omega
      have hAeq : τM (n₀ + 1 + m - (n₀Of (B (0 : Fin (n₀ + 1 + m + 1)).val) + 1))
          (fun i ↦ B (n₀Of (B (0 : Fin (n₀ + 1 + m + 1)).val) + 1 + i.val)) =
          playAlice τM B_M m := by
        rw [playAlice_apply]
        exact aliceStrategy_cast τM hdim fun i _ _ ↦ by change B (n₀ + 1 + i) = B (n₀ + 1 + i); rfl
      have hBeq : B (n₀Of (B (0 : Fin (n₀ + 1 + m + 1)).val) + 1 +
          (Fin.last (n₀ + 1 + m - (n₀Of (B (0 : Fin (n₀ + 1 + m + 1)).val) + 1))).val) =
          B_M m := by
        apply congrArg B; change n₀ + 1 + (n₀ + 1 + m - (n₀ + 1)) = _; omega
      rw [hBeq, hAeq] at hM_leg
      exact hM_leg
    · have hm_gt : n₀Of ((fun i : Fin (n₀ + 1 + (m + 1) + 1) ↦ B i.val) 0) <
          n₀ + 1 + (m + 1) := by
        change n₀Of (B 0) < n₀ + 1 + (m + 1); omega
      have h := (hinv (n₀ + 1 + (m + 1)) (fun i ↦ B i.val) (hpre_n (n₀ + 1 + (m + 1)))).2.2 hm_gt
      have hm_lt : m < n₀ + 1 + (m + 1) -
          (n₀Of ((fun i : Fin (n₀ + 1 + (m + 1) + 1) ↦ B i.val) 0) + 1) := by
        change m < n₀ + 1 + (m + 1) - (n₀ + 1); omega
      have hbm := h.1.2.2 ⟨m, hm_lt⟩
      dsimp only at hbm
      have hpref_eq : prefixAlice τM
          (fun i : Fin (n₀ + 1 + (m + 1) -
            (n₀Of (B (0 : Fin (n₀ + 1 + (m + 1) + 1)).val) + 1) + 1) ↦
            B (n₀Of (B (0 : Fin (n₀ + 1 + (m + 1) + 1)).val) + 1 + i.val))
          ⟨m, hm_lt⟩ = playAlice τM B_M m := by
        rw [prefixAlice_apply, playAlice_apply]
        exact aliceStrategy_cast τM rfl fun i _ _ ↦ by
          change B (n₀ + 1 + i) = B (n₀ + 1 + i); rfl
      have hc_eq : B (n₀Of (B (0 : Fin (n₀ + 1 + (m + 1) + 1)).val) + 1 +
          (⟨m, hm_lt⟩ : Fin (n₀ + 1 + (m + 1) -
            (n₀Of (B (0 : Fin (n₀ + 1 + (m + 1) + 1)).val) + 1))).castSucc.val) =
          B_M m := rfl
      have hs_eq : B (n₀Of (B (0 : Fin (n₀ + 1 + (m + 1) + 1)).val) + 1 +
          (⟨m, hm_lt⟩ : Fin (n₀ + 1 + (m + 1) -
            (n₀Of (B (0 : Fin (n₀ + 1 + (m + 1) + 1)).val) + 1))).succ.val) =
          B_M (m + 1) := rfl
      rw [hpref_eq, hc_eq, hs_eq] at hbm
      exact hbm
  obtain ⟨x, hxB, hxS⟩ := hτM_win B_M hplay_M
  refine ⟨x, Set.mem_iInter.mpr fun k ↦ ?_, hxS⟩
  exact hplay.antitone_bob (by omega : k ≤ n₀ + 1 + k) (Set.mem_iInter.mp hxB k)

/-- **McMullen-to-Schmidt transfer on `[0, 1]`**: if `S ⊆ [0, 1]` is $\beta$-absolute winning for
all $\beta \in (0, 1/3)$, then `S` is $\alpha$-winning in Schmidt's game on `[0, 1]` for all
$\alpha \in (0, 1/2)$. -/
theorem isAlphaWinning_of_isAbsWinning_unitInterval {S : Set (Set.Icc (0 : ℝ) 1)}
    (hS : IsAbsWinning S) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    IsAlphaWinning α S :=
  isAlphaWinning_of_isAbsWinning_Icc zero_lt_one hS hα0 hα1

private lemma isWinningAliceStrategy_of_stepBall {X : Type*} [MetricSpace X]
    {α γ β : ℝ} (hβ_le_αγ : β ≤ α * γ) {S : Set X} {τM : AliceStrategy X}
    (hτM : IsWinningAbsAliceStrategy β S τM)
    (step : ClosedBall X → ClosedBall X → ClosedBall X)
    (hstep : ∀ {B M : ClosedBall X}, IsPosBall B → M.radius ≤ β * B.radius →
      IsLegalMove α B (step B M) ∧ (step B M).toSet ⊆ B.toSet \ M.toSet) :
    IsWinningAliceStrategy α γ S (fun n B ↦ step (B (Fin.last n)) (τM n B)) := by
  obtain ⟨hτM_leg, hτM_win⟩ := hτM
  let τ : AliceStrategy X := fun n B ↦ step (B (Fin.last n)) (τM n B)
  have hprefix : ∀ (n : ℕ) (B : Fin (n + 1) → ClosedBall X),
      IsLegalBobPrefix α γ n B (prefixAlice τ B) →
      IsLegalAbsBobPrefix β n B (prefixAlice τM B) ∧
        IsLegalMove α (B (Fin.last n)) (τ n B) ∧
        (τ n B).toSet ⊆ (B (Fin.last n)).toSet \ (τM n B).toSet := by
    intro n
    induction n with
    | zero =>
      intro B hpre
      have hpreM : IsLegalAbsBobPrefix β 0 B (prefixAlice τM B) :=
        ⟨hpre.1, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k⟩
      have hM := hτM_leg 0 B hpreM
      have hs := hstep hpre.1 hM.2
      exact ⟨hpreM, hs.1, hs.2⟩
    | succ n ih =>
      intro B hpre
      let Binit : Fin (n + 1) → ClosedBall X := fun i ↦ B i.castSucc
      have hpre_init : IsLegalBobPrefix α γ n Binit (prefixAlice τ Binit) :=
        ⟨hpre.1, fun k ↦ hpre.2.1 k.castSucc, fun k ↦ hpre.2.2 k.castSucc⟩
      obtain ⟨hpreM_init, _, hsub_init⟩ := ih Binit hpre_init
      have hM_init := hτM_leg n Binit hpreM_init
      have hBn1_sub : (B (Fin.last n).succ).toSet ⊆
          (B (Fin.last n).castSucc).toSet \ (prefixAlice τM B (Fin.last n)).toSet := by
        have h1 := (hpre.2.2 (Fin.last n)).2.1
        have hAeq : prefixAlice τ B (Fin.last n) = τ n Binit := by
          rw [prefixAlice_apply]; rfl
        have hMeq : prefixAlice τM B (Fin.last n) = τM n Binit := by
          rw [prefixAlice_apply]; rfl
        rw [hAeq] at h1; rw [hMeq]
        exact h1.trans hsub_init
      have hBn1_rad : β * (B (Fin.last n).castSucc).radius ≤ (B (Fin.last n).succ).radius := by
        have hA_rad := (hpre.2.1 (Fin.last n)).2.2
        have hB_rad := (hpre.2.2 (Fin.last n)).2.2
        have hpos := (isPosBall_bob_prefix_schmidt hpre (Fin.last n).castSucc).radius_nonneg
        rw [hB_rad, hA_rad, ← mul_assoc, mul_comm γ α]
        exact mul_le_mul_of_nonneg_right hβ_le_αγ hpos
      have hpreM : IsLegalAbsBobPrefix β (n + 1) B (prefixAlice τM B) := by
        refine ⟨hpre.1, fun k ↦ ?_, fun k ↦ ?_⟩
        · cases k using Fin.lastCases with
          | last =>
            rw [prefixAlice_apply]
            exact hM_init
          | cast j =>
            have hpeq : prefixAlice τM B j.castSucc = prefixAlice τM Binit j := by
              rw [prefixAlice_apply, prefixAlice_apply]; rfl
            rw [hpeq]; exact hpreM_init.2.1 j
        · cases k using Fin.lastCases with
          | last => exact ⟨isPosBall_bob_prefix_schmidt hpre _, hBn1_sub, hBn1_rad⟩
          | cast j =>
            have hpeq : prefixAlice τM B j.castSucc = prefixAlice τM Binit j := by
              rw [prefixAlice_apply, prefixAlice_apply]; rfl
            rw [hpeq]; exact hpreM_init.2.2 j
      have hM := hτM_leg (n + 1) B hpreM
      have hs := hstep (isPosBall_bob_prefix_schmidt hpre (Fin.last (n + 1))) hM.2
      exact ⟨hpreM, hs.1, hs.2⟩
  refine ⟨fun n B hpre ↦ (hprefix n B hpre).2.1, fun B hplay ↦ ?_⟩
  have hpre_n := isLegalBobPrefix_of_isLegalPlay hplay
  have hplay_M : IsLegalAbsPlay β B (playAlice τM B) := by
    refine ⟨hplay.1, fun n ↦ ?_, fun n ↦ ?_⟩
    · have h := (hprefix n (fun i ↦ B i.val) (hpre_n n)).1
      exact hτM_leg n _ h
    · have h := (hprefix (n + 1) (fun i ↦ B i.val) (hpre_n (n + 1))).1.2.2 (Fin.last n)
      have hMeq : prefixAlice τM (fun i : Fin (n + 2) ↦ B i.val) (Fin.last n) =
          playAlice τM B n := by
        rw [prefixAlice_apply, playAlice_apply]
        exact aliceStrategy_cast τM rfl fun i _ _ ↦ rfl
      simpa [hMeq] using h
  exact hτM_win B hplay_M

/-- **McMullen-to-Schmidt transfer on `ℝ`**: if `S ⊆ ℝ` is $\beta$-absolute winning for all
$\beta \in (0, 1/3)$, then `S` is $\alpha$-winning in Schmidt's game on `ℝ` for all
$\alpha \in (0, 1/2)$. -/
theorem isAlphaWinning_of_isAbsWinning_real {S : Set ℝ}
    (hS : IsAbsWinning S) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    IsAlphaWinning α S := by
  classical
  intro γ hγ0 _
  obtain ⟨β, hβ0, hβ13, hβ_le_αγ, h2α_add_β⟩ := exists_absParam_of_schmidt hα0 hα1 hγ0
  obtain ⟨τM, hτM⟩ := hS β hβ0 hβ13
  let stepCenter : ClosedBall ℝ → ClosedBall ℝ → ℝ := fun B M ↦
    if B.center ≤ M.center then B.center - (1 - α) * B.radius else B.center + (1 - α) * B.radius
  refine ⟨_, isWinningAliceStrategy_of_stepBall hβ_le_αγ hτM
    (fun B M ↦ ⟨stepCenter B M, α * B.radius⟩) ?_⟩
  intro B M hB hM
  have hR := hB.radius_pos
  refine ⟨⟨mul_pos hα0 hR, fun x hx ↦ ?_, rfl⟩, fun x hx ↦ ⟨?_, ?_⟩⟩
  · rw [ClosedBall.mem_toSet_iff] at hx ⊢
    dsimp [stepCenter] at hx; split_ifs at hx <;> rw [Real.dist_eq, abs_le] at hx ⊢ <;>
      constructor <;> nlinarith
  · rw [ClosedBall.mem_toSet_iff] at hx ⊢
    dsimp [stepCenter] at hx; split_ifs at hx <;> rw [Real.dist_eq, abs_le] at hx ⊢ <;>
      constructor <;> nlinarith
  · intro hxM
    rw [ClosedBall.mem_toSet_iff] at hx hxM
    dsimp [stepCenter] at hx
    rw [Real.dist_eq, abs_le] at hx hxM
    split_ifs at hx with hle <;> nlinarith

private noncomputable def firstUnitVec (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ if i.val = 0 then (1 : ℝ) else 0)

private lemma norm_firstUnitVec {d : ℕ} (hd : 0 < d) : ‖firstUnitVec d‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Finset.sum_eq_single ⟨0, hd⟩]
  · simp [firstUnitVec]
  · intro b _ hb; have hne : b.val ≠ 0 := fun h0 ↦ hb (Fin.ext h0); simp [firstUnitVec, hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- **McMullen-to-Schmidt transfer on `ℝ^d` (`d ≥ 1`)**: if `S ⊆ EuclideanSpace ℝ (Fin d)` is
$\beta$-absolute winning for all $\beta \in (0, 1/3)$, then `S` is $\alpha$-winning in Schmidt's
game on `EuclideanSpace ℝ (Fin d)` for all $\alpha \in (0, 1/2)$. -/
theorem isAlphaWinning_of_isAbsWinning_euclidean {d : ℕ} (hd : 0 < d)
    {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : IsAbsWinning S) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    IsAlphaWinning α S := by
  classical
  intro γ hγ0 _
  obtain ⟨β, hβ0, hβ13, hβ_le_αγ, h2α_add_β⟩ := exists_absParam_of_schmidt hα0 hα1 hγ0
  obtain ⟨τM, hτM⟩ := hS β hβ0 hβ13
  let dirVec : ClosedBall (EuclideanSpace ℝ (Fin d)) →
      ClosedBall (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) := fun B M ↦
    if B.center = M.center then firstUnitVec d
    else ‖B.center - M.center‖⁻¹ • (B.center - M.center)
  have hdir_norm : ∀ B M, ‖dirVec B M‖ = 1 := fun B M ↦ by
    dsimp [dirVec]; split_ifs with h
    · exact norm_firstUnitVec hd
    · rw [norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))]
  have hdir_inner : ∀ B M, 0 ≤ inner ℝ (dirVec B M) (B.center - M.center) := fun B M ↦ by
    dsimp [dirVec]; split_ifs with h
    · rw [h, sub_self, inner_zero_right]
    · rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (sq_nonneg _)
  let step : ClosedBall (EuclideanSpace ℝ (Fin d)) → ClosedBall (EuclideanSpace ℝ (Fin d)) →
      ClosedBall (EuclideanSpace ℝ (Fin d)) := fun B M ↦
    ⟨B.center + ((1 - α) * B.radius) • dirVec B M, α * B.radius⟩
  refine ⟨_, isWinningAliceStrategy_of_stepBall hβ_le_αγ hτM step ?_⟩
  intro B M hB hM
  have hR := hB.radius_pos
  have hc_dist : dist (step B M).center B.center = (1 - α) * B.radius := by
    dsimp [step]; rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (mul_nonneg (by linarith) hR.le), hdir_norm, mul_one]
  have hM_dist : (1 - α) * B.radius ≤ dist (step B M).center M.center := by
    have hsq : ((1 - α) * B.radius) ^ 2 ≤ dist (step B M).center M.center ^ 2 := by
      dsimp [step]
      rw [dist_eq_norm, show B.center + ((1 - α) * B.radius) • dirVec B M - M.center =
          (B.center - M.center) + ((1 - α) * B.radius) • dirVec B M by abel,
        norm_add_sq_real, norm_smul, Real.norm_of_nonneg (mul_nonneg (by linarith) hR.le),
        hdir_norm, mul_one, inner_smul_right, real_inner_comm]
      have h1 : 0 ≤ ‖B.center - M.center‖ ^ 2 := sq_nonneg _
      have h2 : 0 ≤ 2 * (((1 - α) * B.radius) * inner ℝ (dirVec B M) (B.center - M.center)) :=
        mul_nonneg zero_le_two (mul_nonneg (mul_nonneg (by linarith) hR.le) (hdir_inner B M))
      linarith
    exact le_of_sq_le_sq hsq dist_nonneg
  refine ⟨⟨mul_pos hα0 hR, ClosedBall.toSet_subset_toSet_of_dist_add_le (by
    change dist (step B M).center B.center + α * B.radius ≤ B.radius
    rw [hc_dist]; ring_nf; rfl), rfl⟩,
    fun x hx ↦ ⟨ClosedBall.toSet_subset_toSet_of_dist_add_le (by
      change dist (step B M).center B.center + α * B.radius ≤ B.radius
      rw [hc_dist]; ring_nf; rfl) hx,
      fun hxM ↦ ?_⟩⟩
  rw [ClosedBall.mem_toSet_iff] at hx hxM
  have htri := dist_triangle (step B M).center x M.center
  rw [dist_comm x (step B M).center] at hx
  have h2R : (2 * α + β) * B.radius < B.radius := by
    simpa [one_mul] using mul_lt_mul_of_pos_right h2α_add_β hR
  linarith

end McMullenToSchmidt

/-! ### Ahlfors $1$-regularity of `[0, 1]` and Hausdorff dimension of absolute winning sets -/

section UnitIntervalMeasure

/-- Lebesgue probability measure restricted to the unit interval subtype `Set.Icc (0 : ℝ) 1`. -/
@[expose] noncomputable def unitIntervalMeasure : Measure (Set.Icc (0 : ℝ) 1) :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).comap Subtype.val

/-- Definitional unfolding of `McMullenGame.unitIntervalMeasure`. -/
theorem unitIntervalMeasure_def :
    unitIntervalMeasure = (volume.restrict (Set.Icc (0 : ℝ) 1)).comap Subtype.val := rfl

private lemma measurableEmbedding_subtype_Icc :
    MeasurableEmbedding (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) :=
  MeasurableEmbedding.subtypeVal measurableSet_Icc

/-- Evaluation of `unitIntervalMeasure` on any subset `s ⊆ [0, 1]` as ambient Lebesgue measure of
its image in `ℝ`. -/
theorem unitIntervalMeasure_apply {s : Set (Set.Icc (0 : ℝ) 1)} :
    unitIntervalMeasure s = volume (Subtype.val '' s) := by
  rw [unitIntervalMeasure_def, measurableEmbedding_subtype_Icc.comap_apply,
    Measure.restrict_apply' measurableSet_Icc,
    Set.inter_eq_left.mpr (Subtype.coe_image_subset (Set.Icc (0 : ℝ) 1) s)]

/-- `unitIntervalMeasure` is a probability measure on `Set.Icc (0 : ℝ) 1`. -/
instance isProbabilityMeasure_unitIntervalMeasure : IsProbabilityMeasure unitIntervalMeasure :=
  ⟨by
    rw [unitIntervalMeasure_apply, Set.image_univ, Subtype.range_val,
      Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩

/-- `unitIntervalMeasure` is Ahlfors `(1, 1, 2)`-regular on `Set.univ : Set (Set.Icc 0 1)` up to
scale `R₀ = 1`. -/
theorem isAhlforsRegularUpTo_unitIntervalMeasure :
    IsAhlforsRegularUpTo unitIntervalMeasure 1 1 2 1 (Set.univ : Set (Set.Icc (0 : ℝ) 1)) := by
  refine ⟨zero_le_one, zero_lt_one, two_pos, zero_lt_one, fun x _ r hr hr1 ↦ ?_⟩
  have hr_lt1 : r < 1 := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp (ENNReal.ofReal_one ▸ hr1)
  have himg : Subtype.val '' (Metric.closedBall x r) =
      Set.Icc (max 0 ((x : ℝ) - r)) (min 1 ((x : ℝ) + r)) := by
    ext y
    simp only [Set.mem_image, Metric.mem_closedBall, Subtype.exists, exists_and_right,
      exists_eq_right, Set.mem_Icc]
    refine ⟨fun ⟨hy, hdist⟩ ↦ ?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
    · change |y - (x : ℝ)| ≤ r at hdist; rw [abs_le] at hdist
      exact ⟨max_le hy.1 (by linarith), le_min hy.2 (by linarith)⟩
    · have hy0 : 0 ≤ y := (le_max_left _ _).trans hlo
      have hy1 : y ≤ 1 := hhi.trans (min_le_left _ _)
      refine ⟨⟨hy0, hy1⟩, ?_⟩
      change |y - (x : ℝ)| ≤ r
      rw [abs_le]
      exact ⟨by linarith [(le_max_right _ _).trans hlo],
        by linarith [hhi.trans (min_le_right _ _)]⟩
  rw [Set.univ_inter, unitIntervalMeasure_apply,
    himg, Real.volume_Icc]
  have hx0 : (0 : ℝ) ≤ x := x.property.1
  have hx1 : (x : ℝ) ≤ 1 := x.property.2
  have hlow : r ≤ min 1 ((x : ℝ) + r) - max 0 ((x : ℝ) - r) := by
    by_cases h1 : 1 ≤ (x : ℝ) + r <;> by_cases h2 : (x : ℝ) - r ≤ 0
    · rw [min_eq_left h1, max_eq_left h2]; linarith
    · rw [min_eq_left h1, max_eq_right (le_of_not_ge h2)]; linarith
    · rw [min_eq_right (le_of_not_ge h1), max_eq_left h2]; linarith
    · rw [min_eq_right (le_of_not_ge h1), max_eq_right (le_of_not_ge h2)]; linarith
  have hup : min 1 ((x : ℝ) + r) - max 0 ((x : ℝ) - r) ≤ 2 * r := by
    linarith [min_le_right 1 ((x : ℝ) + r), le_max_right 0 ((x : ℝ) - r)]
  simpa using And.intro (ENNReal.ofReal_le_ofReal hlow) (ENNReal.ofReal_le_ofReal hup)

/-- Every $\beta$-absolute winning set (for all $\beta \in (0, 1/3)$) on `[0, 1]` has local
Hausdorff dimension $1$ on every nonempty open subset `U ⊆ [0, 1]` (and in `ℝ`). -/
theorem IsAbsWinning.dimH_inter_isOpen_eq_unitInterval {S U : Set (Set.Icc (0 : ℝ) 1)}
    (hS : IsAbsWinning S) (hU : IsOpen U) (hUne : U.Nonempty) :
    dimH (S ∩ U) = 1 := by
  have hwin : MetricSchmidtGame.IsWinning S :=
    ⟨1 / 4, by norm_num, by norm_num,
      isAlphaWinning_of_isAbsWinning_unitInterval hS (by norm_num) (by norm_num)⟩
  simpa using hwin.dimH_inter_isOpen_eq_of_isAhlforsRegularUpTo zero_lt_one
    isAhlforsRegularUpTo_unitIntervalMeasure (measure_ne_top _ _) hU hUne

/-- Every $\beta$-absolute winning set (for all $\beta \in (0, 1/3)$) on `[0, 1]` has full
Hausdorff dimension $1$. -/
theorem IsAbsWinning.dimH_eq_unitInterval {S : Set (Set.Icc (0 : ℝ) 1)} (hS : IsAbsWinning S) :
    dimH S = 1 := by
  simpa using hS.dimH_inter_isOpen_eq_unitInterval isOpen_univ Set.univ_nonempty

end UnitIntervalMeasure

end McMullenGame
