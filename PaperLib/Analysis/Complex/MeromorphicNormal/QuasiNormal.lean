/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.MeromorphicNormal.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Quasi-Normal Families and Orders of Quasi-Normality for Meromorphic Functions

This module develops Montel's theory of quasi-normal families and sequences of meromorphic
functions (`ℂ → OnePoint ℂ`), finite and exact orders of quasi-normality, equivalence between
order-zero quasi-normality and normality, subset restriction and finite-cover gluing,
irregular-point characterizations, criteria refuting quasi-normality from infinite non-normality
loci, and the exact order of quasi-normality for bounded-degree complex polynomials.

## Main declarations

* `Complex.IsQuasiNormalMeromorphicOn`, `Complex.IsQuasiNormalOfOrderAtMostOn`,
  `Complex.IsQuasiNormalOfExactOrderOn`: Montel discrete-in-domain quasi-normal families and finite
  or exact orders of quasi-normality.
* `Complex.IsQuasiNormalMeromorphicSeqOn`, `Complex.IsQuasiNormalSeqOfOrderAtMostOn`,
  `Complex.IsQuasiNormalSeqOfExactOrderOn`, `Complex.isQuasiNormalMeromorphicSeqOn_iff_setOn`,
  `Complex.isQuasiNormalSeqOfOrderAtMostOn_iff_setOn`: sequential quasi-normality and `Set.range`.
* `Complex.isOpen_sdiff_of_locallyFinite`, `Complex.isQuasiNormalOfOrderAtMostOn_zero_iff`,
  `Complex.isQuasiNormalOfExactOrderOn_zero_iff`: openness outside locally finite exceptional sets
  and order-zero equivalence with `Complex.IsNormalMeromorphicOn`.
* `Complex.IsQuasiNormalMeromorphicOn.mono_open`, `Complex.IsQuasiNormalOfOrderAtMostOn.mono_open`,
  `Complex.isQuasiNormalMeromorphicOn_union`, `Complex.isQuasiNormalMeromorphicOn_biUnion`,
  `Complex.isQuasiNormalOfOrderAtMostOn_biUnion`: restriction and open-cover gluing.
* `Complex.isQuasiNormalOfOrderAtMostOn_iff_exists_subseq_normalAt`,
  `Complex.isQuasiNormalMeromorphicOn_iff_exists_subseq_normalAt`,
  `Complex.not_isQuasiNormalMeromorphicSeqOn_of_infinite_nonNormal`,
  `Complex.not_isQuasiNormalMeromorphicOn_range_of_infinite_nonNormal`: irregular-point bridges and
  compact-subset infinite non-normality refutation criteria.
* `Complex.boundedDegreePolySphereFamily`,
  `Complex.isQuasiNormalOfOrderAtMostOn_boundedDegreePolySphereFamily`,
  `Complex.isQuasiNormalOfExactOrderOn_boundedDegreePolySphereFamily`: exact order `d` for
  polynomials of degree at most `d` on nonempty open planar sets.

## References

* P. Montel, *Leçons sur les familles normales de fonctions analytiques et leurs applications*,
  Gauthier-Villars, Paris, 1927.
* J. L. Schiff, *Normal Families*, Universitext, Springer, New York, 1993.
* Shahar Nevo, Xuecheng Pang, *A Non explicit counterexample to a problem of quasi-normality*,
  arXiv:1111.0841 (2011) (source licensed under CC BY 3.0).
-/

public section

open Filter Function Metric OnePoint Set Topology
open scoped Manifold Polynomial

namespace Complex

/-! ### Section 1: Quasi-normal families, sequences, and orders of quasi-normality -/

section QuasiNormalDefs

/-- Removing a set `E` that has no accumulation points in an open set `D` (every compact
`K ⊆ D` meets `E` in a finite set) yields an open subset `D \ E`. -/
theorem isOpen_sdiff_of_locallyFinite {D E : Set ℂ} (hD : IsOpen D)
    (hE : ∀ K ⊆ D, IsCompact K → (E ∩ K).Finite) : IsOpen (D \ E) := by
  rw [Metric.isOpen_iff]
  rintro z ⟨hzD, hzE⟩
  obtain ⟨R, hR, hballR⟩ := Metric.isOpen_iff.mp hD z hzD
  have hcb_D : closedBall z (R / 2) ⊆ D := (closedBall_subset_ball (half_lt_self hR)).trans hballR
  have hfin : (E ∩ closedBall z (R / 2)).Finite := hE _ hcb_D (isCompact_closedBall z (R / 2))
  have hopen : IsOpen (ball z (R / 2) \ (E ∩ closedBall z (R / 2))) :=
    isOpen_ball.sdiff hfin.isClosed
  obtain ⟨r, hr, hballr⟩ :=
    Metric.isOpen_iff.mp hopen z ⟨mem_ball_self (half_pos hR), fun h ↦ hzE h.1⟩
  refine ⟨r, hr, fun w hw ↦ ?_⟩
  have hwr := hballr hw
  exact ⟨hcb_D (ball_subset_closedBall hwr.1), fun hwE ↦ hwr.2 ⟨hwE, ball_subset_closedBall hwr.1⟩⟩

/-- A family `ℱ` of maps `ℂ → OnePoint ℂ` is **quasi-normal** on `D` (in Montel's sense) if every
sequence in `ℱ` admits a strictly monotone subsequence `φ`, a set `E ⊆ D` meeting every compact
`K ⊆ D` in a finite set, and `g` holomorphic on `D \ E` with `f ∘ φ` converging chordally locally
uniformly to `g` on `D \ E`. -/
def IsQuasiNormalMeromorphicOn (ℱ : Set (ℂ → OnePoint ℂ)) (D : Set ℂ) : Prop :=
  ∀ f : ℕ → ℂ → OnePoint ℂ, (∀ n, f n ∈ ℱ) →
    ∃ (φ : ℕ → ℕ) (E : Set ℂ) (g : ℂ → OnePoint ℂ),
      StrictMono φ ∧ E ⊆ D ∧ (∀ K ⊆ D, IsCompact K → (E ∩ K).Finite) ∧
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g (D \ E) ∧
        TendstoChordallyOn (fun k ↦ f (φ k)) g atTop (D \ E)

theorem isQuasiNormalMeromorphicOn_def (ℱ : Set (ℂ → OnePoint ℂ)) (D : Set ℂ) :
    IsQuasiNormalMeromorphicOn ℱ D ↔ ∀ f : ℕ → ℂ → OnePoint ℂ, (∀ n, f n ∈ ℱ) →
      ∃ (φ : ℕ → ℕ) (E : Set ℂ) (g : ℂ → OnePoint ℂ),
        StrictMono φ ∧ E ⊆ D ∧ (∀ K ⊆ D, IsCompact K → (E ∩ K).Finite) ∧
          MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g (D \ E) ∧
          TendstoChordallyOn (fun k ↦ f (φ k)) g atTop (D \ E) := Iff.rfl

@[simp, grind =]
theorem isQuasiNormalMeromorphicOn_iff {ℱ : Set (ℂ → OnePoint ℂ)} {D : Set ℂ} :
    IsQuasiNormalMeromorphicOn ℱ D ↔ ∀ f : ℕ → ℂ → OnePoint ℂ, (∀ n, f n ∈ ℱ) →
      ∃ (φ : ℕ → ℕ) (E : Set ℂ) (g : ℂ → OnePoint ℂ),
        StrictMono φ ∧ E ⊆ D ∧ (∀ K ⊆ D, IsCompact K → (E ∩ K).Finite) ∧
          MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g (D \ E) ∧
          TendstoChordallyOn (fun k ↦ f (φ k)) g atTop (D \ E) := Iff.rfl

/-- A family `ℱ` of maps `ℂ → OnePoint ℂ` is **quasi-normal of order at most `q`** on `D` if every
sequence in `ℱ` admits a strictly monotone subsequence `φ`, `E : Finset ℂ` with `(↑E : Set ℂ) ⊆ D`
and `E.card ≤ q`, and `g` holomorphic on `D \ ↑E` with `f ∘ φ → g` chordally on `D \ ↑E`. -/
def IsQuasiNormalOfOrderAtMostOn (ℱ : Set (ℂ → OnePoint ℂ)) (D : Set ℂ) (q : ℕ) : Prop :=
  ∀ f : ℕ → ℂ → OnePoint ℂ, (∀ n, f n ∈ ℱ) →
    ∃ (φ : ℕ → ℕ) (E : Finset ℂ) (g : ℂ → OnePoint ℂ),
      StrictMono φ ∧ (↑E : Set ℂ) ⊆ D ∧ E.card ≤ q ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g (D \ ↑E) ∧
        TendstoChordallyOn (fun k ↦ f (φ k)) g atTop (D \ ↑E)

theorem isQuasiNormalOfOrderAtMostOn_def (ℱ : Set (ℂ → OnePoint ℂ)) (D : Set ℂ) (q : ℕ) :
    IsQuasiNormalOfOrderAtMostOn ℱ D q ↔ ∀ f : ℕ → ℂ → OnePoint ℂ, (∀ n, f n ∈ ℱ) →
      ∃ (φ : ℕ → ℕ) (E : Finset ℂ) (g : ℂ → OnePoint ℂ),
        StrictMono φ ∧ (↑E : Set ℂ) ⊆ D ∧ E.card ≤ q ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g (D \ ↑E) ∧
          TendstoChordallyOn (fun k ↦ f (φ k)) g atTop (D \ ↑E) := Iff.rfl

@[simp, grind =]
theorem isQuasiNormalOfOrderAtMostOn_iff {ℱ : Set (ℂ → OnePoint ℂ)} {D : Set ℂ} {q : ℕ} :
    IsQuasiNormalOfOrderAtMostOn ℱ D q ↔ ∀ f : ℕ → ℂ → OnePoint ℂ, (∀ n, f n ∈ ℱ) →
      ∃ (φ : ℕ → ℕ) (E : Finset ℂ) (g : ℂ → OnePoint ℂ),
        StrictMono φ ∧ (↑E : Set ℂ) ⊆ D ∧ E.card ≤ q ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g (D \ ↑E) ∧
          TendstoChordallyOn (fun k ↦ f (φ k)) g atTop (D \ ↑E) := Iff.rfl

/-- A family `ℱ` of maps `ℂ → OnePoint ℂ` is **quasi-normal of exact order `q`** on `D` if `ℱ` is
quasi-normal of order at most `q` on `D` and not of order at most `r` on `D` for any `r < q`. -/
def IsQuasiNormalOfExactOrderOn (ℱ : Set (ℂ → OnePoint ℂ)) (D : Set ℂ) (q : ℕ) : Prop :=
  IsQuasiNormalOfOrderAtMostOn ℱ D q ∧ ∀ r < q, ¬ IsQuasiNormalOfOrderAtMostOn ℱ D r

theorem isQuasiNormalOfExactOrderOn_def (ℱ : Set (ℂ → OnePoint ℂ)) (D : Set ℂ) (q : ℕ) :
    IsQuasiNormalOfExactOrderOn ℱ D q ↔
      IsQuasiNormalOfOrderAtMostOn ℱ D q ∧ ∀ r < q, ¬ IsQuasiNormalOfOrderAtMostOn ℱ D r := Iff.rfl

@[simp, grind =]
theorem isQuasiNormalOfExactOrderOn_iff {ℱ : Set (ℂ → OnePoint ℂ)} {D : Set ℂ} {q : ℕ} :
    IsQuasiNormalOfExactOrderOn ℱ D q ↔
      IsQuasiNormalOfOrderAtMostOn ℱ D q ∧ ∀ r < q, ¬ IsQuasiNormalOfOrderAtMostOn ℱ D r := Iff.rfl

/-- Every family that is quasi-normal of order at most `q` on `D` is quasi-normal on `D`. -/
theorem IsQuasiNormalOfOrderAtMostOn.isQuasiNormalMeromorphicOn {ℱ : Set (ℂ → OnePoint ℂ)}
    {D : Set ℂ} {q : ℕ} (h : IsQuasiNormalOfOrderAtMostOn ℱ D q) :
    IsQuasiNormalMeromorphicOn ℱ D := fun f hf ↦ by
  obtain ⟨φ, E, g, hφ, hED, -, hg, hconv⟩ := h f hf
  exact ⟨φ, ↑E, g, hφ, hED, fun K _ _ ↦ E.finite_toSet.inter_of_left K, hg, hconv⟩

/-- Monotonicity of `Complex.IsQuasiNormalOfOrderAtMostOn` in the order bound `q`. -/
theorem IsQuasiNormalOfOrderAtMostOn.mono_order {ℱ : Set (ℂ → OnePoint ℂ)} {D : Set ℂ}
    {q q' : ℕ} (h : IsQuasiNormalOfOrderAtMostOn ℱ D q) (hle : q ≤ q') :
    IsQuasiNormalOfOrderAtMostOn ℱ D q' := fun f hf ↦ by
  obtain ⟨φ, E, g, hφ, hED, hcard, hg, hconv⟩ := h f hf
  exact ⟨φ, E, g, hφ, hED, hcard.trans hle, hg, hconv⟩

/-- Predecessor characterization of `Complex.IsQuasiNormalOfExactOrderOn`. -/
theorem isQuasiNormalOfExactOrderOn_iff_pred {ℱ : Set (ℂ → OnePoint ℂ)} {D : Set ℂ} {q : ℕ} :
    IsQuasiNormalOfExactOrderOn ℱ D q ↔ IsQuasiNormalOfOrderAtMostOn ℱ D q ∧
      (1 ≤ q → ¬ IsQuasiNormalOfOrderAtMostOn ℱ D (q - 1)) := by
  rw [isQuasiNormalOfExactOrderOn_def]
  exact and_congr_right fun _ ↦ ⟨fun h hq ↦ h (q - 1) (by omega),
    fun h r _ hqn ↦ h (by omega) (hqn.mono_order (by omega))⟩

/-- Uniqueness of the exact order of quasi-normality of `ℱ` on `D`. -/
theorem IsQuasiNormalOfExactOrderOn.unique {ℱ : Set (ℂ → OnePoint ℂ)} {D : Set ℂ} {q₁ q₂ : ℕ}
    (h₁ : IsQuasiNormalOfExactOrderOn ℱ D q₁) (h₂ : IsQuasiNormalOfExactOrderOn ℱ D q₂) :
    q₁ = q₂ := by
  rcases lt_trichotomy q₁ q₂ with hlt | rfl | hgt
  · exact False.elim (h₂.2 q₁ hlt h₁.1)
  · rfl
  · exact False.elim (h₁.2 q₂ hgt h₂.1)

/-- Monotonicity of `Complex.IsQuasiNormalMeromorphicOn` under shrinking the family. -/
theorem IsQuasiNormalMeromorphicOn.mono_family {ℱ ℱ' : Set (ℂ → OnePoint ℂ)} {D : Set ℂ}
    (h : IsQuasiNormalMeromorphicOn ℱ D) (hsub : ℱ' ⊆ ℱ) : IsQuasiNormalMeromorphicOn ℱ' D :=
  fun f hf ↦ h f fun n ↦ hsub (hf n)

/-- Monotonicity of `Complex.IsQuasiNormalOfOrderAtMostOn` under shrinking the family. -/
theorem IsQuasiNormalOfOrderAtMostOn.mono_family {ℱ ℱ' : Set (ℂ → OnePoint ℂ)} {D : Set ℂ}
    {q : ℕ} (h : IsQuasiNormalOfOrderAtMostOn ℱ D q) (hsub : ℱ' ⊆ ℱ) :
    IsQuasiNormalOfOrderAtMostOn ℱ' D q := fun f hf ↦ h f fun n ↦ hsub (hf n)

/-- Constructor for `Complex.IsQuasiNormalMeromorphicOn` on an open set `D`. -/
theorem isQuasiNormalMeromorphicOn_of_tendstoChordallyOn {ℱ : Set (ℂ → OnePoint ℂ)} {D : Set ℂ}
    (hD : IsOpen D) (hℱ : ∀ f ∈ ℱ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f D)
    (hsub : ∀ f : ℕ → ℂ → OnePoint ℂ, (∀ n, f n ∈ ℱ) → ∃ (φ : ℕ → ℕ) (E : Set ℂ)
      (g : ℂ → OnePoint ℂ), StrictMono φ ∧ E ⊆ D ∧
        (∀ K ⊆ D, IsCompact K → (E ∩ K).Finite) ∧
        TendstoChordallyOn (fun k ↦ f (φ k)) g atTop (D \ E)) :
    IsQuasiNormalMeromorphicOn ℱ D := fun f hf ↦ by
  obtain ⟨φ, E, g, hφ, hED, hEloc, hconv⟩ := hsub f hf
  exact ⟨φ, E, g, hφ, hED, hEloc,
    hconv.mdifferentiableOn (isOpen_sdiff_of_locallyFinite hD hEloc)
      (Eventually.of_forall fun k ↦ (hℱ _ (hf (φ k))).mono sdiff_subset), hconv⟩

/-- Constructor for `Complex.IsQuasiNormalOfOrderAtMostOn` on an open set `D`. -/
theorem isQuasiNormalOfOrderAtMostOn_of_tendstoChordallyOn {ℱ : Set (ℂ → OnePoint ℂ)} {D : Set ℂ}
    {q : ℕ} (hD : IsOpen D) (hℱ : ∀ f ∈ ℱ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f D)
    (hsub : ∀ f : ℕ → ℂ → OnePoint ℂ, (∀ n, f n ∈ ℱ) → ∃ (φ : ℕ → ℕ) (E : Finset ℂ)
      (g : ℂ → OnePoint ℂ), StrictMono φ ∧ (↑E : Set ℂ) ⊆ D ∧ E.card ≤ q ∧
        TendstoChordallyOn (fun k ↦ f (φ k)) g atTop (D \ ↑E)) :
    IsQuasiNormalOfOrderAtMostOn ℱ D q := fun f hf ↦ by
  obtain ⟨φ, E, g, hφ, hED, hcard, hconv⟩ := hsub f hf
  exact ⟨φ, E, g, hφ, hED, hcard, hconv.mdifferentiableOn (hD.sdiff E.finite_toSet.isClosed)
    (Eventually.of_forall fun k ↦ (hℱ _ (hf (φ k))).mono sdiff_subset), hconv⟩

/-- A sequence `F : ℕ → ℂ → OnePoint ℂ` is **sequentially quasi-normal** on `D` (in Montel's sense)
if every subsequence `F ∘ ψ` admits a further subsequence `φ`, a set `E ⊆ D` meeting every compact
`K ⊆ D` in a finite set, and holomorphic `g` on `D \ E` with `k ↦ F (ψ (φ k))` converging
chordally to `g` on `D \ E`. -/
def IsQuasiNormalMeromorphicSeqOn (F : ℕ → ℂ → OnePoint ℂ) (D : Set ℂ) : Prop :=
  ∀ ψ : ℕ → ℕ, StrictMono ψ →
    ∃ (φ : ℕ → ℕ) (E : Set ℂ) (g : ℂ → OnePoint ℂ),
      StrictMono φ ∧ E ⊆ D ∧ (∀ K ⊆ D, IsCompact K → (E ∩ K).Finite) ∧
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g (D \ E) ∧
        TendstoChordallyOn (fun k ↦ F (ψ (φ k))) g atTop (D \ E)

theorem isQuasiNormalMeromorphicSeqOn_def (F : ℕ → ℂ → OnePoint ℂ) (D : Set ℂ) :
    IsQuasiNormalMeromorphicSeqOn F D ↔ ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∃ (φ : ℕ → ℕ) (E : Set ℂ) (g : ℂ → OnePoint ℂ),
        StrictMono φ ∧ E ⊆ D ∧ (∀ K ⊆ D, IsCompact K → (E ∩ K).Finite) ∧
          MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g (D \ E) ∧
          TendstoChordallyOn (fun k ↦ F (ψ (φ k))) g atTop (D \ E) := Iff.rfl

@[simp, grind =]
theorem isQuasiNormalMeromorphicSeqOn_iff {F : ℕ → ℂ → OnePoint ℂ} {D : Set ℂ} :
    IsQuasiNormalMeromorphicSeqOn F D ↔ ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∃ (φ : ℕ → ℕ) (E : Set ℂ) (g : ℂ → OnePoint ℂ),
        StrictMono φ ∧ E ⊆ D ∧ (∀ K ⊆ D, IsCompact K → (E ∩ K).Finite) ∧
          MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g (D \ E) ∧
          TendstoChordallyOn (fun k ↦ F (ψ (φ k))) g atTop (D \ E) := Iff.rfl

/-- A sequence `F` is **sequentially quasi-normal of order at most `q`** on `D` if every
subsequence `F ∘ ψ` admits a further subsequence `φ`, `E : Finset ℂ` with `(↑E : Set ℂ) ⊆ D` and
`E.card ≤ q`, and holomorphic `g` on `D \ ↑E` with `k ↦ F (ψ (φ k)) → g` chordally on `D \ ↑E`. -/
def IsQuasiNormalSeqOfOrderAtMostOn (F : ℕ → ℂ → OnePoint ℂ) (D : Set ℂ) (q : ℕ) : Prop :=
  ∀ ψ : ℕ → ℕ, StrictMono ψ →
    ∃ (φ : ℕ → ℕ) (E : Finset ℂ) (g : ℂ → OnePoint ℂ),
      StrictMono φ ∧ (↑E : Set ℂ) ⊆ D ∧ E.card ≤ q ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g (D \ ↑E) ∧
        TendstoChordallyOn (fun k ↦ F (ψ (φ k))) g atTop (D \ ↑E)

theorem isQuasiNormalSeqOfOrderAtMostOn_def (F : ℕ → ℂ → OnePoint ℂ) (D : Set ℂ) (q : ℕ) :
    IsQuasiNormalSeqOfOrderAtMostOn F D q ↔ ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∃ (φ : ℕ → ℕ) (E : Finset ℂ) (g : ℂ → OnePoint ℂ),
        StrictMono φ ∧ (↑E : Set ℂ) ⊆ D ∧ E.card ≤ q ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g (D \ ↑E) ∧
          TendstoChordallyOn (fun k ↦ F (ψ (φ k))) g atTop (D \ ↑E) := Iff.rfl

@[simp, grind =]
theorem isQuasiNormalSeqOfOrderAtMostOn_iff {F : ℕ → ℂ → OnePoint ℂ} {D : Set ℂ} {q : ℕ} :
    IsQuasiNormalSeqOfOrderAtMostOn F D q ↔ ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∃ (φ : ℕ → ℕ) (E : Finset ℂ) (g : ℂ → OnePoint ℂ),
        StrictMono φ ∧ (↑E : Set ℂ) ⊆ D ∧ E.card ≤ q ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g (D \ ↑E) ∧
          TendstoChordallyOn (fun k ↦ F (ψ (φ k))) g atTop (D \ ↑E) := Iff.rfl

/-- A sequence `F` is **sequentially quasi-normal of exact order `q`** on `D` if `F` is
sequentially quasi-normal of order at most `q` on `D` and not of order at most `r` for `r < q`. -/
def IsQuasiNormalSeqOfExactOrderOn (F : ℕ → ℂ → OnePoint ℂ) (D : Set ℂ) (q : ℕ) : Prop :=
  IsQuasiNormalSeqOfOrderAtMostOn F D q ∧ ∀ r < q, ¬ IsQuasiNormalSeqOfOrderAtMostOn F D r

theorem isQuasiNormalSeqOfExactOrderOn_def (F : ℕ → ℂ → OnePoint ℂ) (D : Set ℂ) (q : ℕ) :
    IsQuasiNormalSeqOfExactOrderOn F D q ↔
      IsQuasiNormalSeqOfOrderAtMostOn F D q ∧ ∀ r < q, ¬ IsQuasiNormalSeqOfOrderAtMostOn F D r :=
  Iff.rfl

@[simp, grind =]
theorem isQuasiNormalSeqOfExactOrderOn_iff {F : ℕ → ℂ → OnePoint ℂ} {D : Set ℂ} {q : ℕ} :
    IsQuasiNormalSeqOfExactOrderOn F D q ↔
      IsQuasiNormalSeqOfOrderAtMostOn F D q ∧ ∀ r < q, ¬ IsQuasiNormalSeqOfOrderAtMostOn F D r :=
  Iff.rfl

/-- Every sequence that is quasi-normal of order at most `q` on `D` is quasi-normal on `D`. -/
theorem IsQuasiNormalSeqOfOrderAtMostOn.isQuasiNormalMeromorphicSeqOn {F : ℕ → ℂ → OnePoint ℂ}
    {D : Set ℂ} {q : ℕ} (h : IsQuasiNormalSeqOfOrderAtMostOn F D q) :
    IsQuasiNormalMeromorphicSeqOn F D := fun ψ hψ ↦ by
  obtain ⟨φ, E, g, hφ, hED, -, hg, hconv⟩ := h ψ hψ
  exact ⟨φ, ↑E, g, hφ, hED, fun K _ _ ↦ E.finite_toSet.inter_of_left K, hg, hconv⟩

/-- Monotonicity of `Complex.IsQuasiNormalSeqOfOrderAtMostOn` in the order bound `q`. -/
theorem IsQuasiNormalSeqOfOrderAtMostOn.mono_order {F : ℕ → ℂ → OnePoint ℂ} {D : Set ℂ}
    {q q' : ℕ} (h : IsQuasiNormalSeqOfOrderAtMostOn F D q) (hle : q ≤ q') :
    IsQuasiNormalSeqOfOrderAtMostOn F D q' := fun ψ hψ ↦ by
  obtain ⟨φ, E, g, hφ, hED, hcard, hg, hconv⟩ := h ψ hψ
  exact ⟨φ, E, g, hφ, hED, hcard.trans hle, hg, hconv⟩

/-- Predecessor characterization of `Complex.IsQuasiNormalSeqOfExactOrderOn`. -/
theorem isQuasiNormalSeqOfExactOrderOn_iff_pred {F : ℕ → ℂ → OnePoint ℂ} {D : Set ℂ} {q : ℕ} :
    IsQuasiNormalSeqOfExactOrderOn F D q ↔ IsQuasiNormalSeqOfOrderAtMostOn F D q ∧
      (1 ≤ q → ¬ IsQuasiNormalSeqOfOrderAtMostOn F D (q - 1)) := by
  rw [isQuasiNormalSeqOfExactOrderOn_def]
  exact and_congr_right fun _ ↦ ⟨fun h hq ↦ h (q - 1) (by omega),
    fun h r _ hqn ↦ h (by omega) (hqn.mono_order (by omega))⟩

/-- Every subsequence of a quasi-normal sequence on `D` is quasi-normal on `D`. -/
theorem IsQuasiNormalMeromorphicSeqOn.comp_strictMono {F : ℕ → ℂ → OnePoint ℂ} {D : Set ℂ}
    (h : IsQuasiNormalMeromorphicSeqOn F D) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    IsQuasiNormalMeromorphicSeqOn (fun n ↦ F (σ n)) D := fun ψ hψ ↦ h (σ ∘ ψ) (hσ.comp hψ)

/-- Subsequence invariance of `Complex.IsQuasiNormalSeqOfOrderAtMostOn`. -/
theorem IsQuasiNormalSeqOfOrderAtMostOn.comp_strictMono {F : ℕ → ℂ → OnePoint ℂ} {D : Set ℂ}
    {q : ℕ} (h : IsQuasiNormalSeqOfOrderAtMostOn F D q) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    IsQuasiNormalSeqOfOrderAtMostOn (fun n ↦ F (σ n)) D q := fun ψ hψ ↦ h (σ ∘ ψ) (hσ.comp hψ)

/-- Extracting a subsequence from `Complex.IsQuasiNormalMeromorphicSeqOn`. -/
theorem IsQuasiNormalMeromorphicSeqOn.exists_subseq {F : ℕ → ℂ → OnePoint ℂ} {D : Set ℂ}
    (h : IsQuasiNormalMeromorphicSeqOn F D) : ∃ (φ : ℕ → ℕ) (E : Set ℂ) (g : ℂ → OnePoint ℂ),
      StrictMono φ ∧ E ⊆ D ∧ (∀ K ⊆ D, IsCompact K → (E ∩ K).Finite) ∧
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g (D \ E) ∧
        TendstoChordallyOn (fun k ↦ F (φ k)) g atTop (D \ E) := h id strictMono_id

/-- Extracting a subsequence from `Complex.IsQuasiNormalSeqOfOrderAtMostOn`. -/
theorem IsQuasiNormalSeqOfOrderAtMostOn.exists_subseq {F : ℕ → ℂ → OnePoint ℂ} {D : Set ℂ}
    {q : ℕ} (h : IsQuasiNormalSeqOfOrderAtMostOn F D q) :
    ∃ (φ : ℕ → ℕ) (E : Finset ℂ) (g : ℂ → OnePoint ℂ), StrictMono φ ∧ (↑E : Set ℂ) ⊆ D ∧
      E.card ≤ q ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g (D \ ↑E) ∧
        TendstoChordallyOn (fun k ↦ F (φ k)) g atTop (D \ ↑E) := h id strictMono_id

/-- Constructor for `Complex.IsQuasiNormalMeromorphicSeqOn` on open `D`. -/
theorem isQuasiNormalMeromorphicSeqOn_of_tendstoChordallyOn {F : ℕ → ℂ → OnePoint ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hF : ∀ᶠ n in atTop, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (F n) D)
    (hsub : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ (φ : ℕ → ℕ) (E : Set ℂ) (g : ℂ → OnePoint ℂ),
      StrictMono φ ∧ E ⊆ D ∧ (∀ K ⊆ D, IsCompact K → (E ∩ K).Finite) ∧
        TendstoChordallyOn (fun k ↦ F (ψ (φ k))) g atTop (D \ E)) :
    IsQuasiNormalMeromorphicSeqOn F D := fun ψ hψ ↦ by
  obtain ⟨φ, E, g, hφ, hED, hEloc, hconv⟩ := hsub ψ hψ
  exact ⟨φ, E, g, hφ, hED, hEloc,
    hconv.mdifferentiableOn (isOpen_sdiff_of_locallyFinite hD hEloc)
      (((hψ.comp hφ).tendsto_atTop.eventually hF).mono fun _ hn ↦ hn.mono sdiff_subset), hconv⟩

/-- Constructor for `Complex.IsQuasiNormalSeqOfOrderAtMostOn` on open `D`. -/
theorem isQuasiNormalSeqOfOrderAtMostOn_of_tendstoChordallyOn {F : ℕ → ℂ → OnePoint ℂ}
    {D : Set ℂ} {q : ℕ} (hD : IsOpen D) (hF : ∀ᶠ n in atTop, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (F n) D)
    (hsub : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ (φ : ℕ → ℕ) (E : Finset ℂ) (g : ℂ → OnePoint ℂ),
      StrictMono φ ∧ (↑E : Set ℂ) ⊆ D ∧ E.card ≤ q ∧
        TendstoChordallyOn (fun k ↦ F (ψ (φ k))) g atTop (D \ ↑E)) :
    IsQuasiNormalSeqOfOrderAtMostOn F D q := fun ψ hψ ↦ by
  obtain ⟨φ, E, g, hφ, hED, hcard, hconv⟩ := hsub ψ hψ
  exact ⟨φ, E, g, hφ, hED, hcard, hconv.mdifferentiableOn (hD.sdiff E.finite_toSet.isClosed)
    (((hψ.comp hφ).tendsto_atTop.eventually hF).mono fun _ hn ↦ hn.mono sdiff_subset), hconv⟩

/-- Quasi-normality of `Set.range F` implies sequential quasi-normality of `F`. -/
theorem IsQuasiNormalMeromorphicOn.isQuasiNormalMeromorphicSeqOn {F : ℕ → ℂ → OnePoint ℂ}
    {D : Set ℂ} (h : IsQuasiNormalMeromorphicOn (Set.range F) D) :
    IsQuasiNormalMeromorphicSeqOn F D := fun ψ _ ↦ h (fun n ↦ F (ψ n)) fun n ↦ ⟨ψ n, rfl⟩

/-- Order-`q` quasi-normality of `Set.range F` implies sequential order-`q` quasi-normality. -/
theorem IsQuasiNormalOfOrderAtMostOn.isQuasiNormalSeqOfOrderAtMostOn {F : ℕ → ℂ → OnePoint ℂ}
    {D : Set ℂ} {q : ℕ} (h : IsQuasiNormalOfOrderAtMostOn (Set.range F) D q) :
    IsQuasiNormalSeqOfOrderAtMostOn F D q := fun ψ _ ↦ h (fun n ↦ F (ψ n)) fun n ↦ ⟨ψ n, rfl⟩

private lemma exists_const_subseq_or_strictMono_comp (idx : ℕ → ℕ) :
    (∃ (m : ℕ) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ k, idx (φ k) = m) ∨
      ∃ α : ℕ → ℕ, StrictMono α ∧ StrictMono (idx ∘ α) := by
  by_cases hfreq : ∃ m : ℕ, ∀ N : ℕ, ∃ k ≥ N, idx k = m
  · obtain ⟨m, hm⟩ := hfreq
    let φ : ℕ → ℕ := Nat.rec (hm 0).choose fun _ prev ↦ (hm (prev + 1)).choose
    have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_lt_of_le (Nat.lt_succ_self (φ k)) (hm (φ k + 1)).choose_spec.1
    exact Or.inl ⟨m, φ, hφ, fun k ↦ by cases k with
      | zero => exact (hm 0).choose_spec.2
      | succ k => exact (hm (φ k + 1)).choose_spec.2⟩
  · push Not at hfreq
    have hgt : ∀ M : ℕ, ∃ N : ℕ, ∀ k ≥ N, M < idx k := fun M ↦ by
      induction M with
      | zero => obtain ⟨N₀, hN₀⟩ := hfreq 0; exact ⟨N₀, fun k hk ↦ Nat.pos_of_ne_zero (hN₀ k hk)⟩
      | succ M ih =>
        obtain ⟨N₁, hN₁⟩ := ih; obtain ⟨N₂, hN₂⟩ := hfreq (M + 1)
        refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
        have h1 := hN₁ k ((le_max_left _ _).trans hk)
        have h2 := hN₂ k ((le_max_right _ _).trans hk)
        omega
    let α : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ max (prev + 1) (hgt (idx prev)).choose
    exact Or.inr ⟨α,
      strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _),
      strictMono_nat_of_lt_succ fun k ↦
        (hgt (idx (α k))).choose_spec (α (k + 1)) (le_max_right _ _)⟩

/-- **Equivalence of sequential quasi-normality and family quasi-normality**: for a sequence `F`
of maps holomorphic into `OnePoint ℂ` on `D`, `F` is sequentially quasi-normal on `D` if and only
if `Set.range F` is a quasi-normal family on `D`. -/
theorem isQuasiNormalMeromorphicSeqOn_iff_setOn {F : ℕ → ℂ → OnePoint ℂ} {D : Set ℂ}
    (hF : ∀ n, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (F n) D) :
    IsQuasiNormalMeromorphicSeqOn F D ↔ IsQuasiNormalMeromorphicOn (Set.range F) D := by
  refine ⟨fun h f hf ↦ ?_, IsQuasiNormalMeromorphicOn.isQuasiNormalMeromorphicSeqOn⟩
  let idx : ℕ → ℕ := fun n ↦ (hf n).choose
  have hidx : ∀ n, F (idx n) = f n := fun n ↦ (hf n).choose_spec
  rcases exists_const_subseq_or_strictMono_comp idx with ⟨m, φ, hφ, hφ_eq⟩ | ⟨α, hα, hidx_mono⟩
  · refine ⟨φ, ∅, F m, hφ, by simp, fun _ _ _ ↦ by simp, by simpa using hF m, ?_⟩
    simpa using (tendstoChordallyOn_const (F m) atTop D).congr
      (Eventually.of_forall fun k z _ ↦ by rw [← hidx (φ k), hφ_eq k])
  · obtain ⟨β, E, g, hβ, hED, hEloc, hg, hconv⟩ := h (idx ∘ α) hidx_mono
    exact ⟨α ∘ β, E, g, hα.comp hβ, hED, hEloc, hg,
      hconv.congr (Eventually.of_forall fun k z _ ↦ congrFun (hidx (α (β k))) z)⟩

/-- **Equivalence of sequential and family quasi-normality of order at most `q`** for a sequence
`F` of maps holomorphic into `OnePoint ℂ` on `D`. -/
theorem isQuasiNormalSeqOfOrderAtMostOn_iff_setOn {F : ℕ → ℂ → OnePoint ℂ} {D : Set ℂ} {q : ℕ}
    (hF : ∀ n, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (F n) D) :
    IsQuasiNormalSeqOfOrderAtMostOn F D q ↔ IsQuasiNormalOfOrderAtMostOn (Set.range F) D q := by
  refine ⟨fun h f hf ↦ ?_, IsQuasiNormalOfOrderAtMostOn.isQuasiNormalSeqOfOrderAtMostOn⟩
  let idx : ℕ → ℕ := fun n ↦ (hf n).choose
  have hidx : ∀ n, F (idx n) = f n := fun n ↦ (hf n).choose_spec
  rcases exists_const_subseq_or_strictMono_comp idx with ⟨m, φ, hφ, hφ_eq⟩ | ⟨α, hα, hidx_mono⟩
  · refine ⟨φ, ∅, F m, hφ, by simp, by simp, by simpa using hF m, ?_⟩
    simpa using (tendstoChordallyOn_const (F m) atTop D).congr
      (Eventually.of_forall fun k z _ ↦ by rw [← hidx (φ k), hφ_eq k])
  · obtain ⟨β, E, g, hβ, hED, hcard, hg, hconv⟩ := h (idx ∘ α) hidx_mono
    exact ⟨α ∘ β, E, g, hα.comp hβ, hED, hcard, hg,
      hconv.congr (Eventually.of_forall fun k z _ ↦ congrFun (hidx (α (β k))) z)⟩

/-- **Equivalence of sequential and family quasi-normality of exact order `q`** for a sequence `F`
of maps holomorphic into `OnePoint ℂ` on `D`. -/
theorem isQuasiNormalSeqOfExactOrderOn_iff_setOn {F : ℕ → ℂ → OnePoint ℂ} {D : Set ℂ} {q : ℕ}
    (hF : ∀ n, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (F n) D) :
    IsQuasiNormalSeqOfExactOrderOn F D q ↔ IsQuasiNormalOfExactOrderOn (Set.range F) D q := by
  rw [isQuasiNormalSeqOfExactOrderOn_def, isQuasiNormalOfExactOrderOn_def,
    isQuasiNormalSeqOfOrderAtMostOn_iff_setOn hF]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦
    not_congr (isQuasiNormalSeqOfOrderAtMostOn_iff_setOn hF)

end QuasiNormalDefs

/-! ### Section 2: Order-zero equivalence, open-cover gluing, and irregular points -/

section BasicPropertiesAndIrregularPoints

/-- **Order-zero quasi-normality is normality**: `ℱ` is quasi-normal of order at most `0` on `D`
if and only if `ℱ` is normal on `D`. -/
theorem isQuasiNormalOfOrderAtMostOn_zero_iff {ℱ : Set (ℂ → OnePoint ℂ)} {D : Set ℂ} :
    IsQuasiNormalOfOrderAtMostOn ℱ D 0 ↔ IsNormalMeromorphicOn ℱ D := by
  rw [isQuasiNormalOfOrderAtMostOn_iff, isNormalMeromorphicOn_iff]
  refine ⟨fun h f hf ↦ ?_, fun h f hf ↦ ?_⟩
  · obtain ⟨φ, E, g, hφ, -, hcard, hg, hconv⟩ := h f hf
    obtain rfl : E = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    exact ⟨φ, g, hφ, by simpa using hg, by simpa using hconv⟩
  · obtain ⟨φ, g, hφ, hg, hconv⟩ := h f hf
    exact ⟨φ, ∅, g, hφ, by simp, le_rfl, by simpa using hg, by simpa using hconv⟩

/-- **Exact order-zero quasi-normality is normality**: `ℱ` is quasi-normal of exact order `0` on
`D` if and only if `ℱ` is normal on `D`. -/
theorem isQuasiNormalOfExactOrderOn_zero_iff {ℱ : Set (ℂ → OnePoint ℂ)} {D : Set ℂ} :
    IsQuasiNormalOfExactOrderOn ℱ D 0 ↔ IsNormalMeromorphicOn ℱ D := by
  rw [isQuasiNormalOfExactOrderOn_def, isQuasiNormalOfOrderAtMostOn_zero_iff]
  simp

/-- Sequential order-zero quasi-normality on `D` coincides with sequential normality on `D`. -/
theorem isQuasiNormalSeqOfOrderAtMostOn_zero_iff {F : ℕ → ℂ → OnePoint ℂ} {D : Set ℂ} :
    IsQuasiNormalSeqOfOrderAtMostOn F D 0 ↔ IsNormalMeromorphicSeqOn F D := by
  rw [isQuasiNormalSeqOfOrderAtMostOn_iff, isNormalMeromorphicSeqOn_iff]
  refine ⟨fun h ψ hψ ↦ ?_, fun h ψ hψ ↦ ?_⟩
  · obtain ⟨φ, E, g, hφ, -, hcard, hg, hconv⟩ := h ψ hψ
    obtain rfl : E = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    exact ⟨φ, g, hφ, by simpa using hg, by simpa using hconv⟩
  · obtain ⟨φ, g, hφ, hg, hconv⟩ := h ψ hψ
    exact ⟨φ, ∅, g, hφ, by simp, le_rfl, by simpa using hg, by simpa using hconv⟩

/-- Sequential exact order-zero quasi-normality on `D` coincides with sequential normality on
`D`. -/
theorem isQuasiNormalSeqOfExactOrderOn_zero_iff {F : ℕ → ℂ → OnePoint ℂ} {D : Set ℂ} :
    IsQuasiNormalSeqOfExactOrderOn F D 0 ↔ IsNormalMeromorphicSeqOn F D := by
  rw [isQuasiNormalSeqOfExactOrderOn_def, isQuasiNormalSeqOfOrderAtMostOn_zero_iff]
  simp

/-- Every normal meromorphic family on `D` is quasi-normal of order at most `q` for every `q`. -/
theorem IsNormalMeromorphicOn.isQuasiNormalOfOrderAtMostOn {ℱ : Set (ℂ → OnePoint ℂ)} {D : Set ℂ}
    (h : IsNormalMeromorphicOn ℱ D) (q : ℕ) : IsQuasiNormalOfOrderAtMostOn ℱ D q :=
  (isQuasiNormalOfOrderAtMostOn_zero_iff.mpr h).mono_order (Nat.zero_le q)

/-- Every normal meromorphic family on `D` is quasi-normal on `D`. -/
theorem IsNormalMeromorphicOn.isQuasiNormalMeromorphicOn {ℱ : Set (ℂ → OnePoint ℂ)} {D : Set ℂ}
    (h : IsNormalMeromorphicOn ℱ D) : IsQuasiNormalMeromorphicOn ℱ D :=
  (h.isQuasiNormalOfOrderAtMostOn 0).isQuasiNormalMeromorphicOn

private lemma exists_filter_finset_sdiff_subset {D U : Set ℂ} (hsub : U ⊆ D) (E : Finset ℂ) :
    ∃ E' : Finset ℂ, (↑E' : Set ℂ) ⊆ U ∧ E'.card ≤ E.card ∧ U \ ↑E' ⊆ D \ ↑E := by
  classical
  exact ⟨E.filter (· ∈ U), fun z hz ↦ (Finset.mem_filter.mp hz).2, Finset.card_filter_le E _,
    fun z ⟨hzU, hzE'⟩ ↦
      ⟨hsub hzU, fun hzE ↦ hzE' (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hzE, hzU⟩))⟩⟩

/-- Restriction of `Complex.IsQuasiNormalMeromorphicOn` from `D` to any subset `U ⊆ D`. -/
theorem IsQuasiNormalMeromorphicOn.mono_open {ℱ : Set (ℂ → OnePoint ℂ)} {D U : Set ℂ}
    (h : IsQuasiNormalMeromorphicOn ℱ D) (hsub : U ⊆ D) :
    IsQuasiNormalMeromorphicOn ℱ U := fun f hf ↦ by
  obtain ⟨φ, E, g, hφ, -, hEloc, hg, hconv⟩ := h f hf
  have hdiff : U \ (E ∩ U) ⊆ D \ E := fun z ⟨hzU, hzEU⟩ ↦ ⟨hsub hzU, fun hzE ↦ hzEU ⟨hzE, hzU⟩⟩
  exact ⟨φ, E ∩ U, g, hφ, inter_subset_right,
    fun K hKU hK ↦ (hEloc K (hKU.trans hsub) hK).subset fun z hz ↦ ⟨hz.1.1, hz.2⟩,
    hg.mono hdiff, hconv.mono hdiff⟩

/-- Restriction of `Complex.IsQuasiNormalOfOrderAtMostOn` from `D` to any subset `U ⊆ D`. -/
theorem IsQuasiNormalOfOrderAtMostOn.mono_open {ℱ : Set (ℂ → OnePoint ℂ)} {D U : Set ℂ} {q : ℕ}
    (h : IsQuasiNormalOfOrderAtMostOn ℱ D q) (hsub : U ⊆ D) :
    IsQuasiNormalOfOrderAtMostOn ℱ U q := fun f hf ↦ by
  obtain ⟨φ, E, g, hφ, -, hcard, hg, hconv⟩ := h f hf
  obtain ⟨E', hE'U, hcard', hdiff⟩ := exists_filter_finset_sdiff_subset hsub E
  exact ⟨φ, E', g, hφ, hE'U, hcard'.trans hcard, hg.mono hdiff, hconv.mono hdiff⟩

/-- Restriction of `Complex.IsQuasiNormalMeromorphicSeqOn` from `D` to any subset `U ⊆ D`. -/
theorem IsQuasiNormalMeromorphicSeqOn.mono_open {F : ℕ → ℂ → OnePoint ℂ} {D U : Set ℂ}
    (h : IsQuasiNormalMeromorphicSeqOn F D) (hsub : U ⊆ D) :
    IsQuasiNormalMeromorphicSeqOn F U := fun ψ hψ ↦ by
  obtain ⟨φ, E, g, hφ, -, hEloc, hg, hconv⟩ := h ψ hψ
  have hdiff : U \ (E ∩ U) ⊆ D \ E := fun z ⟨hzU, hzEU⟩ ↦ ⟨hsub hzU, fun hzE ↦ hzEU ⟨hzE, hzU⟩⟩
  exact ⟨φ, E ∩ U, g, hφ, inter_subset_right,
    fun K hKU hK ↦ (hEloc K (hKU.trans hsub) hK).subset fun z hz ↦ ⟨hz.1.1, hz.2⟩,
    hg.mono hdiff, hconv.mono hdiff⟩

/-- Restriction of `Complex.IsQuasiNormalSeqOfOrderAtMostOn` from `D` to any subset `U ⊆ D`. -/
theorem IsQuasiNormalSeqOfOrderAtMostOn.mono_open {F : ℕ → ℂ → OnePoint ℂ} {D U : Set ℂ} {q : ℕ}
    (h : IsQuasiNormalSeqOfOrderAtMostOn F D q) (hsub : U ⊆ D) :
    IsQuasiNormalSeqOfOrderAtMostOn F U q := fun ψ hψ ↦ by
  obtain ⟨φ, E, g, hφ, -, hcard, hg, hconv⟩ := h ψ hψ
  obtain ⟨E', hE'U, hcard', hdiff⟩ := exists_filter_finset_sdiff_subset hsub E
  exact ⟨φ, E', g, hφ, hE'U, hcard'.trans hcard, hg.mono hdiff, hconv.mono hdiff⟩

private lemma glue_subseq_on_open_union_finset {f : ℕ → ℂ → OnePoint ℂ} {U V : Set ℂ}
    (hU : IsOpen U) (hV : IsOpen V) {φ₁ φ₂ : ℕ → ℕ} (hφ₁ : StrictMono φ₁) (hφ₂ : StrictMono φ₂)
    {E₁ E₂ : Finset ℂ} (hE₁U : (↑E₁ : Set ℂ) ⊆ U) (hE₂V : (↑E₂ : Set ℂ) ⊆ V)
    {g₁ g₂ : ℂ → OnePoint ℂ} (hg₁ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g₁ (U \ ↑E₁))
    (hg₂ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g₂ (V \ ↑E₂))
    (hconv₁ : TendstoChordallyOn (fun k ↦ f (φ₁ k)) g₁ atTop (U \ ↑E₁))
    (hconv₂ : TendstoChordallyOn (fun k ↦ f (φ₁ (φ₂ k))) g₂ atTop (V \ ↑E₂)) :
    ∃ (E : Finset ℂ) (g : ℂ → OnePoint ℂ),
      StrictMono (φ₁ ∘ φ₂) ∧ (↑E : Set ℂ) ⊆ U ∪ V ∧ E.card ≤ E₁.card + E₂.card ∧
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g ((U ∪ V) \ ↑E) ∧
        TendstoChordallyOn (fun k ↦ f (φ₁ (φ₂ k))) g atTop ((U ∪ V) \ ↑E) := by
  classical
  let E : Finset ℂ := E₁ ∪ E₂
  have hE_sub : (↑E : Set ℂ) ⊆ U ∪ V := Finset.coe_union E₁ E₂ ▸ union_subset_union hE₁U hE₂V
  let U' : Set ℂ := U \ ↑E
  let V' : Set ℂ := V \ ↑E
  have hU'_open : IsOpen U' := hU.sdiff E.finite_toSet.isClosed
  have hV'_open : IsOpen V' := hV.sdiff E.finite_toSet.isClosed
  have hU'_sub : U' ⊆ U \ ↑E₁ :=
    sdiff_subset_sdiff_right (Finset.coe_subset.mpr Finset.subset_union_left)
  have hV'_sub : V' ⊆ V \ ↑E₂ :=
    sdiff_subset_sdiff_right (Finset.coe_subset.mpr Finset.subset_union_right)
  have hconv₁' : TendstoChordallyOn (fun k ↦ f (φ₁ (φ₂ k))) g₁ atTop U' :=
    (hconv₁.comp_tendsto_index hφ₂.tendsto_atTop).mono hU'_sub
  have hconv₂' : TendstoChordallyOn (fun k ↦ f (φ₁ (φ₂ k))) g₂ atTop V' := hconv₂.mono hV'_sub
  let g : ℂ → OnePoint ℂ := fun z ↦ if z ∈ U' then g₁ z else g₂ z
  have hg_eq₁ : EqOn g g₁ U' := fun z hz ↦ by simp [g, hz]
  have hg_eq₂ : EqOn g g₂ V' := fun z hz ↦ by
    dsimp [g]; split_ifs with hzU'
    · exact tendsto_nhds_unique (hconv₁'.tendsto_at hzU') (hconv₂'.tendsto_at hz)
    · rfl
  have hunion : U' ∪ V' = (U ∪ V) \ ↑E := union_sdiff_distrib.symm
  refine ⟨E, g, hφ₁.comp hφ₂, hE_sub, Finset.card_union_le E₁ E₂, ?_, ?_⟩
  · rw [← hunion]; rintro z (hzU' | hzV')
    · exact (((hg₁.mono hU'_sub z hzU').mdifferentiableAt
        (hU'_open.mem_nhds hzU')).congr_of_eventuallyEq
          (Eventually.mono (hU'_open.mem_nhds hzU') hg_eq₁)).mdifferentiableWithinAt
    · exact (((hg₂.mono hV'_sub z hzV').mdifferentiableAt
        (hV'_open.mem_nhds hzV')).congr_of_eventuallyEq
          (Eventually.mono (hV'_open.mem_nhds hzV') hg_eq₂)).mdifferentiableWithinAt
  · rw [← hunion]
    exact (hconv₁'.congr_right hg_eq₁.symm).union hU'_open hV'_open
      (hconv₂'.congr_right hg_eq₂.symm)

private lemma glue_subseq_on_open_union_locallyFinite {f : ℕ → ℂ → OnePoint ℂ} {U V : Set ℂ}
    (hU : IsOpen U) (hV : IsOpen V) {φ₁ φ₂ : ℕ → ℕ} (hφ₁ : StrictMono φ₁) (hφ₂ : StrictMono φ₂)
    {E₁ E₂ : Set ℂ} (hE₁U : E₁ ⊆ U) (hE₂V : E₂ ⊆ V)
    (hE₁_loc : ∀ K ⊆ U, IsCompact K → (E₁ ∩ K).Finite)
    (hE₂_loc : ∀ K ⊆ V, IsCompact K → (E₂ ∩ K).Finite)
    {g₁ g₂ : ℂ → OnePoint ℂ} (hg₁ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g₁ (U \ E₁))
    (hg₂ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g₂ (V \ E₂))
    (hconv₁ : TendstoChordallyOn (fun k ↦ f (φ₁ k)) g₁ atTop (U \ E₁))
    (hconv₂ : TendstoChordallyOn (fun k ↦ f (φ₁ (φ₂ k))) g₂ atTop (V \ E₂)) :
    ∃ (E : Set ℂ) (g : ℂ → OnePoint ℂ),
      StrictMono (φ₁ ∘ φ₂) ∧ E ⊆ U ∪ V ∧ (∀ K ⊆ U ∪ V, IsCompact K → (E ∩ K).Finite) ∧
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g ((U ∪ V) \ E) ∧
        TendstoChordallyOn (fun k ↦ f (φ₁ (φ₂ k))) g atTop ((U ∪ V) \ E) := by
  classical
  let E : Set ℂ := (E₁ \ V) ∪ (E₂ \ U) ∪ (E₁ ∩ E₂)
  have hE_sub : E ⊆ U ∪ V := by
    rintro z ((⟨hz1, _⟩ | ⟨hz2, _⟩) | ⟨hz1, _⟩)
    · exact Or.inl (hE₁U hz1)
    · exact Or.inr (hE₂V hz2)
    · exact Or.inl (hE₁U hz1)
  have hEU : E ∩ U ⊆ E₁ := by
    rintro z ⟨(⟨hz1, _⟩ | ⟨_, hzU⟩) | ⟨hz1, _⟩, hzU'⟩
    · exact hz1
    · exact absurd hzU' hzU
    · exact hz1
  have hEV : E ∩ V ⊆ E₂ := by
    rintro z ⟨(⟨_, hzV⟩ | ⟨hz2, _⟩) | ⟨_, hz2⟩, hzV'⟩
    · exact absurd hzV' hzV
    · exact hz2
    · exact hz2
  have hEloc : ∀ K ⊆ U ∪ V, IsCompact K → (E ∩ K).Finite := by
    intro K hK_sub hK
    have hcov : ∀ z ∈ K, ∃ r > 0, closedBall z r ⊆ U ∨ closedBall z r ⊆ V := fun z hz ↦ by
      rcases hK_sub hz with hzU | hzV
      · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z hzU
        exact ⟨r / 2, half_pos hr, Or.inl ((closedBall_subset_ball (half_lt_self hr)).trans hball)⟩
      · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV z hzV
        exact ⟨r / 2, half_pos hr, Or.inr ((closedBall_subset_ball (half_lt_self hr)).trans hball)⟩
    choose r hr hcb using hcov
    obtain ⟨F, hF⟩ := hK.elim_finite_subcover (fun z : K ↦ ball z.val (r z.val z.property))
      (fun _ ↦ isOpen_ball) fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (hr z hz)⟩
    have hfin_piece : ∀ x : K, (E ∩ closedBall x.val (r x.val x.property)).Finite := fun x ↦ by
      rcases hcb x.val x.property with hBU | hBV
      · exact (hE₁_loc _ hBU (isCompact_closedBall _ _)).subset fun z hz ↦
          ⟨hEU ⟨hz.1, hBU hz.2⟩, hz.2⟩
      · exact (hE₂_loc _ hBV (isCompact_closedBall _ _)).subset fun z hz ↦
          ⟨hEV ⟨hz.1, hBV hz.2⟩, hz.2⟩
    refine (F.finite_toSet.biUnion fun x _ ↦ hfin_piece x).subset fun z ⟨hzE, hzK⟩ ↦ ?_
    obtain ⟨x, hxF, hxball⟩ := mem_iUnion₂.mp (hF hzK)
    exact mem_iUnion₂.mpr ⟨x, hxF, hzE, ball_subset_closedBall hxball⟩
  let U' : Set ℂ := U \ E₁
  let V' : Set ℂ := V \ E₂
  have hU'_open : IsOpen U' := isOpen_sdiff_of_locallyFinite hU hE₁_loc
  have hV'_open : IsOpen V' := isOpen_sdiff_of_locallyFinite hV hE₂_loc
  have hconv₁' : TendstoChordallyOn (fun k ↦ f (φ₁ (φ₂ k))) g₁ atTop U' :=
    hconv₁.comp_tendsto_index hφ₂.tendsto_atTop
  let g : ℂ → OnePoint ℂ := fun z ↦ if z ∈ U' then g₁ z else g₂ z
  have hg_eq₁ : EqOn g g₁ U' := fun z hz ↦ by simp [g, hz]
  have hg_eq₂ : EqOn g g₂ V' := fun z hz ↦ by
    dsimp [g]; split_ifs with hzU'
    · exact tendsto_nhds_unique (hconv₁'.tendsto_at hzU') (hconv₂.tendsto_at hz)
    · rfl
  have hunion : U' ∪ V' = (U ∪ V) \ E := by
    ext z
    have h1 : z ∈ E₁ → z ∈ U := fun hz1 ↦ hE₁U hz1
    have h2 : z ∈ E₂ → z ∈ V := fun hz2 ↦ hE₂V hz2
    simp only [U', V', E, mem_union, Set.mem_sdiff, mem_inter_iff]
    tauto
  refine ⟨E, g, hφ₁.comp hφ₂, hE_sub, hEloc, ?_, ?_⟩
  · rw [← hunion]; rintro z (hzU' | hzV')
    · exact (((hg₁ z hzU').mdifferentiableAt (hU'_open.mem_nhds hzU')).congr_of_eventuallyEq
        (Eventually.mono (hU'_open.mem_nhds hzU') hg_eq₁)).mdifferentiableWithinAt
    · exact (((hg₂ z hzV').mdifferentiableAt (hV'_open.mem_nhds hzV')).congr_of_eventuallyEq
        (Eventually.mono (hV'_open.mem_nhds hzV') hg_eq₂)).mdifferentiableWithinAt
  · rw [← hunion]
    exact (hconv₁'.congr_right hg_eq₁.symm).union hU'_open hV'_open
      (hconv₂.congr_right hg_eq₂.symm)

/-- **Subadditivity of quasi-normality order across a binary union of open sets**. -/
theorem isQuasiNormalOfOrderAtMostOn_union {ℱ : Set (ℂ → OnePoint ℂ)} {U V : Set ℂ} {p q : ℕ}
    (hU : IsOpen U) (hV : IsOpen V)
    (hFU : IsQuasiNormalOfOrderAtMostOn ℱ U p) (hFV : IsQuasiNormalOfOrderAtMostOn ℱ V q) :
    IsQuasiNormalOfOrderAtMostOn ℱ (U ∪ V) (p + q) := fun f hf ↦ by
  obtain ⟨φ₁, E₁, g₁, hφ₁, hE₁U, hcard₁, hg₁, hconv₁⟩ := hFU f hf
  obtain ⟨φ₂, E₂, g₂, hφ₂, hE₂V, hcard₂, hg₂, hconv₂⟩ :=
    hFV (fun k ↦ f (φ₁ k)) (fun k ↦ hf (φ₁ k))
  obtain ⟨E, g, hφ, hE_sub, hE_card, hg, hconv⟩ :=
    glue_subseq_on_open_union_finset hU hV hφ₁ hφ₂ hE₁U hE₂V hg₁ hg₂ hconv₁ hconv₂
  exact ⟨φ₁ ∘ φ₂, E, g, hφ, hE_sub, hE_card.trans (Nat.add_le_add hcard₁ hcard₂), hg, hconv⟩

/-- **Finite-cover gluing of quasi-normality orders**: if each `U i` (`i ∈ I`) is open and `ℱ` has
order at most `q i` on `U i`, then `ℱ` has order at most `∑ i ∈ I, q i` on `⋃ i ∈ I, U i`. -/
theorem isQuasiNormalOfOrderAtMostOn_biUnion {ι : Type*} (I : Finset ι) {U : ι → Set ℂ}
    {q : ι → ℕ} {ℱ : Set (ℂ → OnePoint ℂ)} (hU : ∀ i ∈ I, IsOpen (U i))
    (hq : ∀ i ∈ I, IsQuasiNormalOfOrderAtMostOn ℱ (U i) (q i)) :
    IsQuasiNormalOfOrderAtMostOn ℱ (⋃ i ∈ I, U i) (∑ i ∈ I, q i) := by
  classical
  induction I using Finset.induction with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_false, iUnion_empty, Finset.sum_empty,
      isQuasiNormalOfOrderAtMostOn_zero_iff, isNormalMeromorphicOn_iff]
    exact fun _ _ ↦ ⟨id, fun _ ↦ ((0 : ℂ) : OnePoint ℂ), strictMono_id,
      fun _ hz ↦ False.elim hz, by simp⟩
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact isQuasiNormalOfOrderAtMostOn_union (hU a (Finset.mem_insert_self a s))
      (isOpen_biUnion fun i hi ↦ hU i (Finset.mem_insert_of_mem hi))
      (hq a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hU i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hq i (Finset.mem_insert_of_mem hi)))

/-- Finite-cover order bound on any set `D ⊆ ⋃ i ∈ I, U i` covered by open sets `U i`. -/
theorem isQuasiNormalOfOrderAtMostOn_of_cover {ι : Type*} (I : Finset ι) {U : ι → Set ℂ}
    {q : ι → ℕ} {ℱ : Set (ℂ → OnePoint ℂ)} {D : Set ℂ} (hcov : D ⊆ ⋃ i ∈ I, U i)
    (hU : ∀ i ∈ I, IsOpen (U i)) (hq : ∀ i ∈ I, IsQuasiNormalOfOrderAtMostOn ℱ (U i) (q i)) :
    IsQuasiNormalOfOrderAtMostOn ℱ D (∑ i ∈ I, q i) :=
  (isQuasiNormalOfOrderAtMostOn_biUnion I hU hq).mono_open hcov

/-- **Binary open-union gluing for Montel quasi-normality**: if `ℱ` is quasi-normal on open sets
`U` and `V`, then `ℱ` is quasi-normal on `U ∪ V` with exceptional sets
`(E₁ \ V) ∪ (E₂ \ U) ∪ (E₁ ∩ E₂)`. -/
theorem isQuasiNormalMeromorphicOn_union {ℱ : Set (ℂ → OnePoint ℂ)} {U V : Set ℂ}
    (hU : IsOpen U) (hV : IsOpen V)
    (hFU : IsQuasiNormalMeromorphicOn ℱ U) (hFV : IsQuasiNormalMeromorphicOn ℱ V) :
    IsQuasiNormalMeromorphicOn ℱ (U ∪ V) := fun f hf ↦ by
  obtain ⟨φ₁, E₁, g₁, hφ₁, hE₁U, hE₁_loc, hg₁, hconv₁⟩ := hFU f hf
  obtain ⟨φ₂, E₂, g₂, hφ₂, hE₂V, hE₂_loc, hg₂, hconv₂⟩ :=
    hFV (fun k ↦ f (φ₁ k)) (fun k ↦ hf (φ₁ k))
  obtain ⟨E, g, hφ, hE_sub, hEloc, hg, hconv⟩ := glue_subseq_on_open_union_locallyFinite hU hV
    hφ₁ hφ₂ hE₁U hE₂V hE₁_loc hE₂_loc hg₁ hg₂ hconv₁ hconv₂
  exact ⟨φ₁ ∘ φ₂, E, g, hφ, hE_sub, hEloc, hg, hconv⟩

/-- Finite-cover gluing for `Complex.IsQuasiNormalMeromorphicOn` across open sets `U i`. -/
theorem isQuasiNormalMeromorphicOn_biUnion {ι : Type*} (I : Finset ι) {U : ι → Set ℂ}
    {ℱ : Set (ℂ → OnePoint ℂ)} (hU : ∀ i ∈ I, IsOpen (U i))
    (hℱ : ∀ i ∈ I, IsQuasiNormalMeromorphicOn ℱ (U i)) :
    IsQuasiNormalMeromorphicOn ℱ (⋃ i ∈ I, U i) := by
  classical
  induction I using Finset.induction with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_false, iUnion_empty]
    exact fun _ _ ↦ ⟨id, ∅, fun _ ↦ ((0 : ℂ) : OnePoint ℂ), strictMono_id, by simp,
      fun _ _ _ ↦ by simp, fun _ hz ↦ False.elim hz.1, by simp⟩
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact isQuasiNormalMeromorphicOn_union (hU a (Finset.mem_insert_self a s))
      (isOpen_biUnion fun i hi ↦ hU i (Finset.mem_insert_of_mem hi))
      (hℱ a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hU i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hℱ i (Finset.mem_insert_of_mem hi)))

/-- Every sequence converging chordally on `W` to a holomorphic map `g` is normal on `W`. -/
theorem TendstoChordallyOn.isNormalMeromorphicSeqOn {F : ℕ → ℂ → OnePoint ℂ}
    {g : ℂ → OnePoint ℂ} {W : Set ℂ} (hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g W)
    (hconv : TendstoChordallyOn F g atTop W) : IsNormalMeromorphicSeqOn F W :=
  isNormalMeromorphicSeqOn_iff.mpr fun _ hψ ↦
    ⟨id, g, strictMono_id, hg, hconv.comp_tendsto_index hψ.tendsto_atTop⟩

/-- Removing `E : Finset ℂ` from `D` preserves local sequential normality at `z ∈ D \ ↑E`. -/
theorem isNormalMeromorphicSeqAt_sdiff_finset_iff {F : ℕ → ℂ → OnePoint ℂ} {D : Set ℂ}
    {E : Finset ℂ} {z : ℂ} (hz : z ∈ D \ ↑E) :
    IsNormalMeromorphicSeqAt F (D \ ↑E) z ↔ IsNormalMeromorphicSeqAt F D z := by
  refine ⟨fun h ↦ h.mono_domain sdiff_subset, fun h ↦ ?_⟩
  obtain ⟨r₁, hr₁, hball₁, hnorm₁⟩ := isNormalMeromorphicSeqAt_iff.mp h
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp E.finite_toSet.isClosed.isOpen_compl z hz.2
  exact isNormalMeromorphicSeqAt_iff.mpr
    ⟨min r₁ r₂, lt_min hr₁ hr₂, fun w hw ↦ ⟨hball₁ (ball_subset_ball (min_le_left _ _) hw),
      hball₂ (ball_subset_ball (min_le_right _ _) hw)⟩,
      hnorm₁.mono (ball_subset_ball (min_le_left _ _))⟩

/-- Removing a locally finite subset `E` of an open set `D` preserves local sequential normality at
every point `z ∈ D \ E`. -/
theorem isNormalMeromorphicSeqAt_sdiff_of_locallyFinite_iff {F : ℕ → ℂ → OnePoint ℂ}
    {D E : Set ℂ} (hD : IsOpen D) (hE : ∀ K ⊆ D, IsCompact K → (E ∩ K).Finite)
    {z : ℂ} (hz : z ∈ D \ E) :
    IsNormalMeromorphicSeqAt F (D \ E) z ↔ IsNormalMeromorphicSeqAt F D z := by
  refine ⟨fun h ↦ h.mono_domain sdiff_subset, fun h ↦ ?_⟩
  obtain ⟨r₁, hr₁, hball₁, hnorm₁⟩ := isNormalMeromorphicSeqAt_iff.mp h
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp (isOpen_sdiff_of_locallyFinite hD hE) z hz
  exact isNormalMeromorphicSeqAt_iff.mpr
    ⟨min r₁ r₂, lt_min hr₁ hr₂, fun w hw ↦ hball₂ (ball_subset_ball (min_le_right _ _) hw),
      hnorm₁.mono (ball_subset_ball (min_le_left _ _))⟩

private lemma exists_further_subseq_of_normalAt {F : ℕ → ℂ → OnePoint ℂ} {D E : Set ℂ}
    (hD : IsOpen D) (hE : ∀ K ⊆ D, IsCompact K → (E ∩ K).Finite)
    (hF : ∀ k, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (F k) D)
    (hloc : ∀ z ∈ D \ E, IsNormalMeromorphicSeqAt F D z) :
    ∃ (ψ : ℕ → ℕ) (g : ℂ → OnePoint ℂ), StrictMono ψ ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g (D \ E) ∧
      TendstoChordallyOn (fun m ↦ F (ψ m)) g atTop (D \ E) :=
  ((isNormalMeromorphicSeqOn_iff_forall_isNormalMeromorphicSeqAt
    (isOpen_sdiff_of_locallyFinite hD hE) fun k ↦ (hF k).mono sdiff_subset).mpr
    fun z hz ↦ (isNormalMeromorphicSeqAt_sdiff_of_locallyFinite_iff hD hE hz).mpr
      (hloc z hz)).exists_subseq

/-- **Irregular-point characterization of quasi-normality of order at most `q`**: for `ℱ`
holomorphic on open `D`, `ℱ` is quasi-normal of order at most `q` on `D` iff every sequence in `ℱ`
admits a subsequence sequentially normal on `D` outside `E ⊆ D` with `E.card ≤ q`. -/
theorem isQuasiNormalOfOrderAtMostOn_iff_exists_subseq_normalAt {ℱ : Set (ℂ → OnePoint ℂ)}
    {D : Set ℂ} {q : ℕ} (hD : IsOpen D) (hℱ : ∀ f ∈ ℱ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f D) :
    IsQuasiNormalOfOrderAtMostOn ℱ D q ↔ ∀ f : ℕ → ℂ → OnePoint ℂ, (∀ n, f n ∈ ℱ) →
      ∃ (φ : ℕ → ℕ) (E : Finset ℂ), StrictMono φ ∧ (↑E : Set ℂ) ⊆ D ∧ E.card ≤ q ∧
        ∀ z ∈ D \ ↑E, IsNormalMeromorphicSeqAt (fun k ↦ f (φ k)) D z := by
  refine ⟨fun h f hf ↦ ?_, fun h f hf ↦ ?_⟩
  · obtain ⟨φ, E, g, hφ, hED, hcard, hg, hconv⟩ := h f hf
    refine ⟨φ, E, hφ, hED, hcard, fun z hz ↦ ?_⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hD.sdiff E.finite_toSet.isClosed) z hz
    exact isNormalMeromorphicSeqAt_iff.mpr
      ⟨r, hr, hball.trans sdiff_subset, (hconv.isNormalMeromorphicSeqOn hg).mono hball⟩
  · obtain ⟨φ, E, hφ, hED, hcard, hloc⟩ := h f hf
    obtain ⟨ψ, g, hψ, hg, hconv⟩ := exists_further_subseq_of_normalAt hD
      (fun K _ _ ↦ E.finite_toSet.inter_of_left K) (fun k ↦ hℱ _ (hf (φ k))) hloc
    exact ⟨φ ∘ ψ, E, g, hφ.comp hψ, hED, hcard, hg, hconv⟩

/-- **Irregular-point characterization of Montel quasi-normality**: for `ℱ` holomorphic on open `D`,
`ℱ` is quasi-normal on `D` iff every sequence in `ℱ` admits a subsequence sequentially normal on
`D` outside a subset `E ⊆ D` meeting every compact `K ⊆ D` finitely often. -/
theorem isQuasiNormalMeromorphicOn_iff_exists_subseq_normalAt {ℱ : Set (ℂ → OnePoint ℂ)}
    {D : Set ℂ} (hD : IsOpen D) (hℱ : ∀ f ∈ ℱ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f D) :
    IsQuasiNormalMeromorphicOn ℱ D ↔ ∀ f : ℕ → ℂ → OnePoint ℂ, (∀ n, f n ∈ ℱ) →
      ∃ (φ : ℕ → ℕ) (E : Set ℂ), StrictMono φ ∧ E ⊆ D ∧
        (∀ K ⊆ D, IsCompact K → (E ∩ K).Finite) ∧
        ∀ z ∈ D \ E, IsNormalMeromorphicSeqAt (fun k ↦ f (φ k)) D z := by
  refine ⟨fun h f hf ↦ ?_, fun h f hf ↦ ?_⟩
  · obtain ⟨φ, E, g, hφ, hED, hEloc, hg, hconv⟩ := h f hf
    refine ⟨φ, E, hφ, hED, hEloc, fun z hz ↦ ?_⟩
    obtain ⟨r, hr, hball⟩ :=
      Metric.isOpen_iff.mp (isOpen_sdiff_of_locallyFinite hD hEloc) z hz
    exact isNormalMeromorphicSeqAt_iff.mpr
      ⟨r, hr, hball.trans sdiff_subset, (hconv.isNormalMeromorphicSeqOn hg).mono hball⟩
  · obtain ⟨φ, E, hφ, hED, hEloc, hloc⟩ := h f hf
    obtain ⟨ψ, g, hψ, hg, hconv⟩ :=
      exists_further_subseq_of_normalAt hD hEloc (fun k ↦ hℱ _ (hf (φ k))) hloc
    exact ⟨φ ∘ ψ, E, g, hφ.comp hψ, hED, hEloc, hg, hconv⟩

/-- **Quantitative non-quasi-normality bridge**: if `(↑S : Set ℂ) ⊆ D` (`q < S.card`) and every
subsequence of `F` fails normality on `S`, then `¬ IsQuasiNormalSeqOfOrderAtMostOn F D q`. -/
theorem not_isQuasiNormalSeqOfOrderAtMostOn_of_card_lt_nonNormal {F : ℕ → ℂ → OnePoint ℂ}
    {D : Set ℂ} {S : Finset ℂ} {q : ℕ} (hD : IsOpen D) (hS : (↑S : Set ℂ) ⊆ D) (hq : q < S.card)
    (hnon : ∀ σ : ℕ → ℕ, StrictMono σ → ∀ z ∈ S, ¬ IsNormalMeromorphicSeqAt (fun k ↦ F (σ k)) D z) :
    ¬ IsQuasiNormalSeqOfOrderAtMostOn F D q := by
  classical
  intro hqn; obtain ⟨φ, E, g, hφ, -, hcard, hg, hconv⟩ := hqn.exists_subseq
  obtain ⟨z, hzS, hzE⟩ := Finset.exists_mem_notMem_of_card_lt_card (hcard.trans_lt hq)
  obtain ⟨r, hr, hball⟩ :=
    Metric.isOpen_iff.mp (hD.sdiff E.finite_toSet.isClosed) z ⟨hS hzS, hzE⟩
  exact hnon φ hφ z hzS (isNormalMeromorphicSeqAt_iff.mpr
    ⟨r, hr, hball.trans sdiff_subset, (hconv.isNormalMeromorphicSeqOn hg).mono hball⟩)

/-- **Compact-subset infinite non-normality bridge refuting sequential quasi-normality**: if
`S ⊆ D` meets a compact subset `K ⊆ D` in an infinite set `S ∩ K` and every subsequence `F ∘ σ`
fails normality at every `z ∈ S`, then `F` is not quasi-normal on `D`. -/
theorem not_isQuasiNormalMeromorphicSeqOn_of_infinite_nonNormal {F : ℕ → ℂ → OnePoint ℂ}
    {D S K : Set ℂ} (hD : IsOpen D) (hS : S ⊆ D) (hKD : K ⊆ D) (hK : IsCompact K)
    (hSK_inf : (S ∩ K).Infinite)
    (hnon : ∀ σ : ℕ → ℕ, StrictMono σ → ∀ z ∈ S, ¬ IsNormalMeromorphicSeqAt (fun k ↦ F (σ k)) D z) :
    ¬ IsQuasiNormalMeromorphicSeqOn F D := by
  intro hqn; obtain ⟨φ, E, g, hφ, -, hEloc, hg, hconv⟩ := hqn.exists_subseq
  obtain ⟨z, ⟨hzS, hzK⟩, hzEK⟩ := (hSK_inf.sdiff (hEloc K hKD hK)).nonempty
  have hzE : z ∉ E := fun hzE ↦ hzEK ⟨hzE, hzK⟩
  obtain ⟨r, hr, hball⟩ :=
    Metric.isOpen_iff.mp (isOpen_sdiff_of_locallyFinite hD hEloc) z ⟨hS hzS, hzE⟩
  exact hnon φ hφ z hzS (isNormalMeromorphicSeqAt_iff.mpr
    ⟨r, hr, hball.trans sdiff_subset, (hconv.isNormalMeromorphicSeqOn hg).mono hball⟩)

/-- **Compact-subset infinite non-normality bridge refuting family quasi-normality of
`Set.range F`**. -/
theorem not_isQuasiNormalMeromorphicOn_range_of_infinite_nonNormal {F : ℕ → ℂ → OnePoint ℂ}
    {D S K : Set ℂ} (hD : IsOpen D) (hS : S ⊆ D) (hKD : K ⊆ D) (hK : IsCompact K)
    (hSK_inf : (S ∩ K).Infinite)
    (hnon : ∀ σ : ℕ → ℕ, StrictMono σ → ∀ z ∈ S, ¬ IsNormalMeromorphicSeqAt (fun k ↦ F (σ k)) D z) :
    ¬ IsQuasiNormalMeromorphicOn (Set.range F) D :=
  fun hqn ↦ not_isQuasiNormalMeromorphicSeqOn_of_infinite_nonNormal hD hS hKD hK hSK_inf hnon
    hqn.isQuasiNormalMeromorphicSeqOn

end BasicPropertiesAndIrregularPoints

/-! ### Section 3: Exact order of quasi-normality for polynomials of bounded degree -/

section BoundedDegreePolynomials

/-- Complex polynomials of degree at most `d`, viewed as maps `ℂ → OnePoint ℂ`. -/
def boundedDegreePolySphereFamily (d : ℕ) : Set (ℂ → OnePoint ℂ) :=
  {f | ∃ P : ℂ[X], P.natDegree ≤ d ∧ ∀ z : ℂ, f z = (↑(P.eval z) : OnePoint ℂ)}

theorem boundedDegreePolySphereFamily_def (d : ℕ) :
    boundedDegreePolySphereFamily d =
      {f | ∃ P : ℂ[X], P.natDegree ≤ d ∧ ∀ z : ℂ, f z = (↑(P.eval z) : OnePoint ℂ)} := by rfl

@[simp, grind =]
theorem mem_boundedDegreePolySphereFamily_iff {d : ℕ} {f : ℂ → OnePoint ℂ} :
    f ∈ boundedDegreePolySphereFamily d ↔
      ∃ P : ℂ[X], P.natDegree ≤ d ∧ ∀ z : ℂ, f z = (↑(P.eval z) : OnePoint ℂ) := Iff.rfl

/-- Evaluating `P : ℂ[X]` with `P.natDegree ≤ d` lies in `boundedDegreePolySphereFamily d`. -/
theorem coe_eval_mem_boundedDegreePolySphereFamily {d : ℕ} {P : ℂ[X]} (hP : P.natDegree ≤ d) :
    (fun z : ℂ ↦ (↑(P.eval z) : OnePoint ℂ)) ∈ boundedDegreePolySphereFamily d :=
  ⟨P, hP, fun _ ↦ rfl⟩

/-- Monotonicity of `Complex.boundedDegreePolySphereFamily` in `d`. -/
theorem boundedDegreePolySphereFamily_mono {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) :
    boundedDegreePolySphereFamily d₁ ⊆ boundedDegreePolySphereFamily d₂ :=
  fun _ ⟨P, hP, hf⟩ ↦ ⟨P, hP.trans hle, hf⟩

/-- Every `f ∈ boundedDegreePolySphereFamily d` is holomorphic into `OnePoint ℂ` on `D`. -/
theorem mdifferentiableOn_of_mem_boundedDegreePolySphereFamily {d : ℕ} {f : ℂ → OnePoint ℂ}
    (hf : f ∈ boundedDegreePolySphereFamily d) (D : Set ℂ) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f D := by
  obtain ⟨P, -, hfP⟩ := hf; rw [funext hfP]
  exact fun _ _ ↦ (OnePoint.mdifferentiableAt_coe_comp_iff.mpr
    (mdifferentiableAt_iff_differentiableAt.mpr P.differentiableAt)).mdifferentiableWithinAt

private lemma eval_eq_fin_sum_of_natDegree_le {d : ℕ} {P : ℂ[X]} (hP : P.natDegree ≤ d) (z : ℂ) :
    P.eval z = ∑ j : Fin (d + 1), P.coeff (j : ℕ) * z ^ (j : ℕ) := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP) z, ← Fin.sum_univ_eq_sum_range]

private lemma tendstoLocallyUniformlyOn_poly_of_tendsto_coeff {d : ℕ}
    {u : ℕ → Fin (d + 1) → ℂ} {w : Fin (d + 1) → ℂ} (hu : Tendsto u atTop (𝓝 w)) (S : Set ℂ) :
    TendstoLocallyUniformlyOn (fun m z ↦ ∑ j : Fin (d + 1), u m j * z ^ (j : ℕ))
      (fun z ↦ ∑ j : Fin (d + 1), w j * z ^ (j : ℕ)) atTop S := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε z₀ _
  let R : ℝ := max (‖z₀‖ + 1) 1
  have hR_one : 1 ≤ R := le_max_right _ _
  have hconst_pos : 0 < ((d + 1 : ℝ) * R ^ d) := by positivity
  have hev := (Metric.tendsto_nhds.mp (tendsto_iff_norm_sub_tendsto_zero.mp hu))
    (ε / ((d + 1 : ℝ) * R ^ d)) (div_pos hε hconst_pos)
  refine ⟨ball z₀ 1, nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self one_pos)), ?_⟩
  filter_upwards [hev] with m hm z hz
  have hz_norm : ‖z‖ ≤ R := by
    have hlt : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using hz
    exact (by linarith [norm_le_insert' z z₀] : ‖z‖ ≤ ‖z₀‖ + 1).trans (le_max_left _ _)
  have hpow : ∀ j : Fin (d + 1), ‖z‖ ^ (j : ℕ) ≤ R ^ d := fun j ↦
    (pow_le_pow_left₀ (norm_nonneg z) hz_norm (j : ℕ)).trans
      (pow_le_pow_right₀ hR_one (Nat.le_of_lt_succ j.isLt))
  have hm' : ‖u m - w‖ < ε / ((d + 1 : ℝ) * R ^ d) := by
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hm
  rw [dist_comm, dist_eq_norm, ← Finset.sum_sub_distrib]
  calc
    ‖∑ j : Fin (d + 1), (u m j * z ^ (j : ℕ) - w j * z ^ (j : ℕ))‖
      ≤ ∑ j : Fin (d + 1), ‖u m j * z ^ (j : ℕ) - w j * z ^ (j : ℕ)‖ := norm_sum_le _ _
    _ = ∑ j : Fin (d + 1), ‖u m j - w j‖ * ‖z‖ ^ (j : ℕ) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [← sub_mul, norm_mul, norm_pow]
    _ ≤ ∑ _j : Fin (d + 1), ‖u m - w‖ * R ^ d := Finset.sum_le_sum fun j _ ↦
        mul_le_mul (norm_le_pi_norm (u m - w) j) (hpow j) (by positivity) (norm_nonneg _)
    _ = ((d + 1 : ℝ) * R ^ d) * ‖u m - w‖ := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc, mul_comm]
    _ < ((d + 1 : ℝ) * R ^ d) * (ε / ((d + 1 : ℝ) * R ^ d)) :=
        mul_lt_mul_of_pos_left hm' hconst_pos
    _ = ε := mul_div_cancel₀ ε hconst_pos.ne'

/-- **Upper bound on the order of quasi-normality for bounded-degree polynomials**: for every
`d : ℕ` and every open set `D ⊆ ℂ`, `Complex.boundedDegreePolySphereFamily d` is quasi-normal of
order at most `d` on `D`. -/
theorem isQuasiNormalOfOrderAtMostOn_boundedDegreePolySphereFamily (d : ℕ) {D : Set ℂ}
    (hD : IsOpen D) :
    IsQuasiNormalOfOrderAtMostOn (boundedDegreePolySphereFamily d) D d := by
  classical
  refine isQuasiNormalOfOrderAtMostOn_of_tendstoChordallyOn hD
    (fun _ hf ↦ mdifferentiableOn_of_mem_boundedDegreePolySphereFamily hf D) fun f hf ↦ ?_
  choose P hP_deg hfP using fun n ↦ mem_boundedDegreePolySphereFamily_iff.mp (hf n)
  let v : ℕ → Fin (d + 1) → ℂ := fun n j ↦ (P n).coeff (j : ℕ)
  let M : ℕ → ℝ := fun n ↦ ‖v n‖
  by_cases hM : Tendsto M atTop atTop
  · obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hM.eventually_ge_atTop 1)
    let ψ₀ : ℕ → ℕ := fun m ↦ m + N₀
    have hψ₀ : StrictMono ψ₀ := fun a b hab ↦ Nat.add_lt_add_right hab N₀
    have hM_pos : ∀ m, 0 < M (ψ₀ m) := fun m ↦
      lt_of_lt_of_le zero_lt_one (hN₀ (ψ₀ m) (Nat.le_add_left N₀ m))
    let u : ℕ → Fin (d + 1) → ℂ := fun m ↦ (M (ψ₀ m))⁻¹ • v (ψ₀ m)
    have hu_sph : ∀ m, u m ∈ Metric.sphere (0 : Fin (d + 1) → ℂ) 1 := fun m ↦ by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hM_pos m).le)]
      exact inv_mul_cancel₀ (hM_pos m).ne'
    obtain ⟨w, hw_sph, τ, hτ, hu_conv⟩ :=
      (isCompact_sphere (0 : Fin (d + 1) → ℂ) 1).tendsto_subseq hu_sph
    have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw_sph
    let φ : ℕ → ℕ := ψ₀ ∘ τ
    have hφ : StrictMono φ := hψ₀.comp hτ
    let Q : ℂ[X] := ∑ j : Fin (d + 1), Polynomial.C (w j) * Polynomial.X ^ (j : ℕ)
    have hQ_deg : Q.natDegree ≤ d :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦
        (Polynomial.natDegree_C_mul_X_pow_le (w j) (j : ℕ)).trans (Nat.le_of_lt_succ j.isLt)
    have hQ_coeff : ∀ j : Fin (d + 1), Q.coeff (j : ℕ) = w j := fun j ↦ by
      simp [Q, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Fin.val_inj]
    have hQ_eval : ∀ z : ℂ, Q.eval z = ∑ j : Fin (d + 1), w j * z ^ (j : ℕ) := fun z ↦ by
      rw [eval_eq_fin_sum_of_natDegree_le hQ_deg z]; simp [hQ_coeff]
    have hQ_ne : Q ≠ 0 := fun hQ0 ↦ by
      have hw0 : w = 0 := funext fun j ↦ by rw [← hQ_coeff j, hQ0, Polynomial.coeff_zero]; rfl
      rw [hw0, norm_zero] at hw_norm; exact zero_ne_one hw_norm
    let E : Finset ℂ := Q.roots.toFinset.filter (· ∈ D)
    have hED : (↑E : Set ℂ) ⊆ D := fun z hz ↦ (Finset.mem_filter.mp hz).2
    have hE_card : E.card ≤ d :=
      (((Finset.card_filter_le _ _).trans (Multiset.toFinset_card_le Q.roots)).trans
        (Polynomial.card_roots' Q)).trans hQ_deg
    have hQ_ne_zero_off : ∀ z ∈ D \ ↑E, Q.eval z ≠ 0 := fun z ⟨hzD, hzE⟩ hz0 ↦
      hzE (Finset.mem_filter.mpr
        ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ_ne).mpr hz0), hzD⟩)
    have hD' : IsOpen (D \ ↑E) := hD.sdiff E.finite_toSet.isClosed
    have hconv_inf :
        TendstoChordallyOn (fun m ↦ f (φ m)) (fun _ ↦ (∞ : OnePoint ℂ)) atTop (D \ ↑E) := by
      have hconv_eval : TendstoChordallyOn (fun m z ↦ (↑((P (φ m)).eval z) : OnePoint ℂ))
          (fun _ ↦ (∞ : OnePoint ℂ)) atTop (D \ ↑E) := by
        rw [tendstoChordallyOn_coe_infty_iff_forall_isCompact hD']; intro B K hKD hK
        rcases K.eq_empty_or_nonempty with rfl | hKne
        · exact Eventually.of_forall fun _ _ hz ↦ False.elim hz
        obtain ⟨z_min, hz_min, hmin⟩ :=
          hK.exists_isMinOn hKne Q.differentiable.continuous.norm.continuousOn
        let δ : ℝ := ‖Q.eval z_min‖
        have hδ_pos : 0 < δ := norm_pos_iff.mpr (hQ_ne_zero_off z_min (hKD hz_min))
        have hunif : TendstoUniformlyOn (fun m z ↦ ∑ j : Fin (d + 1), (u ∘ τ) m j * z ^ (j : ℕ))
            (fun z ↦ Q.eval z) atTop K := by
          simpa only [← hQ_eval] using (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
            hK).mp (tendstoLocallyUniformlyOn_poly_of_tendsto_coeff hu_conv K)
        have hev_u := Metric.tendstoUniformlyOn_iff.mp hunif (δ / 2) (half_pos hδ_pos)
        have hev_M := (hM.comp hφ.tendsto_atTop).eventually_ge_atTop (max B 0 / (δ / 2))
        filter_upwards [hev_u, hev_M] with m hmu hmM z hzK
        have hscale : (∑ j : Fin (d + 1), u (τ m) j * z ^ (j : ℕ)) =
            (((M (φ m))⁻¹ : ℝ) : ℂ) * (P (φ m)).eval z := by
          rw [eval_eq_fin_sum_of_natDegree_le (hP_deg (φ m)) z, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by simp [u, v, φ, Complex.real_smul, mul_assoc]
        have hdist : ‖Q.eval z - (((M (φ m))⁻¹ : ℝ) : ℂ) * (P (φ m)).eval z‖ < δ / 2 := by
          have hmu_z := hmu z hzK; rw [dist_eq_norm] at hmu_z
          simpa only [Function.comp_apply, hscale] using hmu_z
        have hm_pos : 0 < M (φ m) := hM_pos (τ m)
        have hQ_ge : δ ≤ ‖Q.eval z‖ := hmin hzK
        have hnorm_ge : δ / 2 ≤ (M (φ m))⁻¹ * ‖(P (φ m)).eval z‖ := by
          have htri := norm_sub_norm_le (Q.eval z) ((((M (φ m))⁻¹ : ℝ) : ℂ) * (P (φ m)).eval z)
          have hnorm_prod : ‖(((M (φ m))⁻¹ : ℝ) : ℂ) * (P (φ m)).eval z‖ =
              (M (φ m))⁻¹ * ‖(P (φ m)).eval z‖ := by
            rw [norm_mul, norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)]
          linarith
        have hprod_ge : δ / 2 * M (φ m) ≤ ‖(P (φ m)).eval z‖ := by
          have hmul := mul_le_mul_of_nonneg_left hnorm_ge hm_pos.le
          rwa [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul, mul_comm] at hmul
        have hB_le : max B 0 ≤ δ / 2 * M (φ m) := by
          have hmul := mul_le_mul_of_nonneg_left hmM (half_pos hδ_pos).le
          rwa [mul_div_cancel₀ _ (half_pos hδ_pos).ne'] at hmul
        exact ((le_max_left B 0).trans hB_le).trans hprod_ge
      exact hconv_eval.congr (Eventually.of_forall fun m z _ ↦ (hfP (φ m) z).symm)
    exact ⟨φ, E, fun _ ↦ (∞ : OnePoint ℂ), hφ, hED, hE_card, hconv_inf⟩
  · rw [Filter.tendsto_atTop_atTop] at hM; push Not at hM; obtain ⟨B, hB⟩ := hM
    let ψ : ℕ → ℕ := Nat.rec (hB 0).choose fun _ prev ↦ (hB (prev + 1)).choose
    have hψ : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_lt_of_le (Nat.lt_succ_self (ψ k)) (hB (ψ k + 1)).choose_spec.1
    have hψ_bdd : ∀ m, v (ψ m) ∈ closedBall (0 : Fin (d + 1) → ℂ) (max B 0) := fun m ↦ by
      rw [mem_closedBall_zero_iff]
      have hlt : M (ψ m) < B := by cases m with
        | zero => exact (hB 0).choose_spec.2
        | succ m => exact (hB (ψ m + 1)).choose_spec.2
      exact hlt.le.trans (le_max_left B 0)
    obtain ⟨w, -, τ, hτ, hv_conv⟩ :=
      (isCompact_closedBall (0 : Fin (d + 1) → ℂ) (max B 0)).tendsto_subseq hψ_bdd
    have hloc := tendstoLocallyUniformlyOn_poly_of_tendsto_coeff hv_conv (D \ ↑(∅ : Finset ℂ))
    have hconv_coe := (TendstoLocallyUniformlyOn.tendstoChordallyOn_coe hloc).congr
      (Eventually.of_forall fun m z _ ↦ by
        simp only [v, Function.comp_apply, ← eval_eq_fin_sum_of_natDegree_le (hP_deg _)]
        exact (hfP (ψ (τ m)) z).symm)
    exact ⟨ψ ∘ τ, ∅, fun z ↦ ((∑ j : Fin (d + 1), w j * z ^ (j : ℕ) : ℂ) : OnePoint ℂ),
      hψ.comp hτ, by simp, Nat.zero_le d, hconv_coe⟩

private lemma tendsto_natCast_mul_infty {φ : ℕ → ℕ} (hφ : StrictMono φ) {c : ℂ} (hc : c ≠ 0) :
    Tendsto (fun k ↦ (((φ k : ℂ) * c : ℂ) : OnePoint ℂ)) atTop (𝓝 (∞ : OnePoint ℂ)) := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hglob : TendstoChordallyOn (fun k (_ : ℂ) ↦ (((φ k : ℂ) * c : ℂ) : OnePoint ℂ))
      (fun _ ↦ (∞ : OnePoint ℂ)) atTop univ := by
    rw [tendstoChordallyOn_coe_infty_iff_forall_isCompact isOpen_univ]; intro M _ _ _
    refine eventually_atTop.mpr ⟨Nat.ceil (max M 0 / ‖c‖), fun k hk _ _ ↦ ?_⟩
    have hk' : max M 0 / ‖c‖ ≤ (φ k : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (hk.trans (hφ.id_le k)))
    rw [norm_mul, Complex.norm_natCast]
    exact (le_max_left M 0).trans ((div_le_iff₀ hc_pos).mp hk')
  exact hglob.tendsto_at (mem_univ (0 : ℂ))

/-- **Sharpness / lower bound on the order of quasi-normality for bounded-degree polynomials**: on
any nonempty open `D ⊆ ℂ`, for `r < d`, `Complex.boundedDegreePolySphereFamily d` is not
quasi-normal of order at most `r` on `D`. -/
theorem not_isQuasiNormalOfOrderAtMostOn_boundedDegreePolySphereFamily {d r : ℕ} (hr : r < d)
    {D : Set ℂ} (hD : IsOpen D) (hne : D.Nonempty) :
    ¬ IsQuasiNormalOfOrderAtMostOn (boundedDegreePolySphereFamily d) D r := by
  classical
  intro hqn; obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨rad, hrad, hball⟩ := Metric.isOpen_iff.mp hD z₀ hz₀
  let step : ℝ := rad / (2 * ((d : ℝ) + 1))
  have hstep_pos : 0 < step := by positivity
  let c : Fin d → ℂ := fun j ↦ z₀ + ((((j : ℕ) + 1 : ℝ) * step : ℝ) : ℂ)
  have hc_inj : Injective c := fun i j hij ↦ by
    have hreal := Complex.ofReal_injective (add_left_cancel hij)
    exact Fin.ext (by exact_mod_cast add_right_cancel (mul_right_cancel₀ hstep_pos.ne' hreal))
  have hc_mem : ∀ j : Fin d, c j ∈ D := fun j ↦ hball <| by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_real,
      Real.norm_of_nonneg (by positivity)]
    have hj_le : ((j : ℕ) + 1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast j.isLt
    exact (mul_le_mul_of_nonneg_right hj_le hstep_pos.le).trans_lt
      ((mul_div_assoc _ _ _).symm.trans_lt (by rw [div_lt_iff₀ (by positivity)]; nlinarith [hrad]))
  let Q : ℂ[X] := ∏ j : Fin d, (Polynomial.X - Polynomial.C (c j))
  have hQ_deg : Q.natDegree ≤ d :=
    (Polynomial.natDegree_prod_le Finset.univ _).trans
      ((Finset.sum_le_sum fun j _ ↦ Polynomial.natDegree_X_sub_C_le (c j)).trans (by simp))
  let P : ℕ → ℂ[X] := fun n ↦ Polynomial.C (n : ℂ) * Q
  have hP_deg : ∀ n, (P n).natDegree ≤ d := fun n ↦
    Polynomial.natDegree_mul_le.trans (by simpa [Polynomial.natDegree_C] using hQ_deg)
  let f : ℕ → ℂ → OnePoint ℂ := fun n z ↦ (↑((P n).eval z) : OnePoint ℂ)
  obtain ⟨φ, E, g, hφ, -, hcard, hg, hconv⟩ :=
    hqn f fun n ↦ coe_eval_mem_boundedDegreePolySphereFamily (hP_deg n)
  have hD' : IsOpen (D \ ↑E) := hD.sdiff E.finite_toSet.isClosed
  have hc_in_E : ∀ j : Fin d, c j ∈ E := fun j ↦ by
    by_contra hcjE
    have hcj : c j ∈ D \ ↑E := ⟨hc_mem j, hcjE⟩
    have hQ_cj : Q.eval (c j) = 0 := by
      rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    have hg_cj : g (c j) = ((0 : ℂ) : OnePoint ℂ) :=
      tendsto_nhds_unique (hconv.tendsto_at hcj) (by simp [f, P, hQ_cj])
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp hD' (c j) hcj
    let seq : ℕ → ℂ := fun m ↦ c j + ((δ₁ / (2 * ((m : ℝ) + 1)) : ℝ) : ℂ) * I
    have hseq_tendsto : Tendsto seq atTop (𝓝 (c j)) := by
      have hreal : Tendsto (fun m : ℕ ↦ δ₁ / (2 * ((m : ℝ) + 1))) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]; intro ε hε; refine ⟨Nat.ceil (δ₁ / (2 * ε)), fun m hm ↦ ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
        have hm1 : δ₁ / (2 * ε) < (m : ℝ) + 1 :=
          lt_of_le_of_lt (Nat.le_ceil _) (by linarith [(Nat.cast_le (α := ℝ)).mpr hm])
        linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).mp hm1]
      simpa [seq] using tendsto_const_nhds.add
        (by simpa using ((continuous_ofReal.tendsto 0).comp hreal).mul_const I :
          Tendsto (fun m : ℕ ↦ ((δ₁ / (2 * ((m : ℝ) + 1)) : ℝ) : ℂ) * I) atTop (𝓝 (0 : ℂ)))
    have hseq_inf : ∀ m : ℕ, g (seq m) = ∞ := fun m ↦ by
      let t : ℝ := δ₁ / (2 * ((m : ℝ) + 1))
      have ht_pos : 0 < t := by positivity
      have ht_lt : t < δ₁ := (div_le_div_of_nonneg_left hδ₁.le (by norm_num)
        (by linarith [Nat.cast_nonneg (α := ℝ) m] : (2 : ℝ) ≤ 2 * ((m : ℝ) + 1))).trans_lt
        (half_lt_self hδ₁)
      have hmem : seq m ∈ D \ ↑E := hball₁ <| by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real,
          Real.norm_of_nonneg ht_pos.le]; exact ht_lt
      have hQ_ne : Q.eval (seq m) ≠ 0 := by
        rw [Polynomial.eval_prod]; refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; intro hsub0
        have him : (c j + (t : ℂ) * I - c i).im = t := by simp [c]
        have hzero_im : (c j + (t : ℂ) * I - c i).im = 0 := by
          change (seq m - c i).im = 0; rw [hsub0, zero_im]
        exact ht_pos.ne (him.symm.trans hzero_im).symm
      exact tendsto_nhds_unique (hconv.tendsto_at hmem)
        (by simpa [f, P] using tendsto_natCast_mul_infty hφ hQ_ne)
    have hg_cont : ContinuousAt g (c j) :=
      (hg (c j) hcj).mdifferentiableAt (hD'.mem_nhds hcj) |>.continuousAt
    have hlim1 : Tendsto (g ∘ seq) atTop (𝓝 ((0 : ℂ) : OnePoint ℂ)) :=
      hg_cj ▸ hg_cont.tendsto.comp hseq_tendsto
    have hlim2 : Tendsto (g ∘ seq) atTop (𝓝 (∞ : OnePoint ℂ)) :=
      (tendsto_const_nhds (x := (∞ : OnePoint ℂ))).congr fun m ↦ (hseq_inf m).symm
    exact OnePoint.infty_ne_coe 0 (tendsto_nhds_unique hlim2 hlim1)
  have himg_sub : Finset.univ.image c ⊆ E := fun z hz ↦ by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hz; exact hc_in_E j
  have hd_le : d ≤ E.card := by
    simpa [Finset.card_image_of_injective _ hc_inj] using Finset.card_le_card himg_sub
  exact not_lt_of_ge (hd_le.trans hcard) hr

/-- **Exact order of quasi-normality for bounded-degree polynomials**: for every `d : ℕ` and
nonempty open `D ⊆ ℂ`, `Complex.boundedDegreePolySphereFamily d` has exact order `d` on `D`. -/
theorem isQuasiNormalOfExactOrderOn_boundedDegreePolySphereFamily (d : ℕ) {D : Set ℂ}
    (hD : IsOpen D) (hne : D.Nonempty) :
    IsQuasiNormalOfExactOrderOn (boundedDegreePolySphereFamily d) D d :=
  ⟨isQuasiNormalOfOrderAtMostOn_boundedDegreePolySphereFamily d hD,
    fun _ hr ↦ not_isQuasiNormalOfOrderAtMostOn_boundedDegreePolySphereFamily hr hD hne⟩

/-- For `k ≥ 2` and nonempty open `D ⊆ ℂ`, `Complex.boundedDegreePolySphereFamily (k - 1)` has
exact quasi-normality order `k - 1` on `D` and fails to be normal on `D`. -/
theorem isQuasiNormalOfExactOrderOn_boundedDegreePolySphereFamily_sub_one {k : ℕ} (hk : 2 ≤ k)
    {D : Set ℂ} (hD : IsOpen D) (hne : D.Nonempty) :
    IsQuasiNormalOfExactOrderOn (boundedDegreePolySphereFamily (k - 1)) D (k - 1) ∧
      ¬ IsNormalMeromorphicOn (boundedDegreePolySphereFamily (k - 1)) D :=
  ⟨isQuasiNormalOfExactOrderOn_boundedDegreePolySphereFamily (k - 1) hD hne, by
    rw [← isQuasiNormalOfOrderAtMostOn_zero_iff]
    exact not_isQuasiNormalOfOrderAtMostOn_boundedDegreePolySphereFamily (by omega) hD hne⟩

end BoundedDegreePolynomials

end Complex
