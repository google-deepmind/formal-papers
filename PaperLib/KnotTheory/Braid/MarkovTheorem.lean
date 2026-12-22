/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Meta.Megatheorem
public import PaperLib.KnotTheory.Braid.AlexanderMarkov
public import PaperLib.KnotTheory.Braid.AlexanderTheorem
public import TauCeti.KnotTheory.BraidWord.Components
public import TauCeti.KnotTheory.Markov.Closure

/-!
# Markov's Equivalence Theorem for Closed Braids

This module derives Markov's theorem for `TauCeti.MarkovBraid`
(`TauCeti.MarkovBraid.markovEquiv_of_reidemeisterEquiv_closure`) from
`PaperLib.MarkovEquiv.of_reidemeisterEquiv_closure` in
`PaperLib.KnotTheory.Braid.AlexanderMarkov` (Markov 1936; Birman 1974, Theorem 2.3; Traczyk
1998), combines it with `PaperLib.BraidWord.reidemeisterEquiv_closure_iff_markovEquiv` and
Alexander's theorem to derive the Markov equivalence characterization and link-diagram descent for
Markov invariants (`TauCeti.MarkovBraid.markovEquiv_iff_reidemeisterEquiv_closure`,
`KnotTheory.markovInvariantDescent`,
`KnotTheory.markovInvariantDescent_eq_of_reidemeisterEquiv`,
`KnotTheory.markovInvariantDescent_closure_eq`), and records three base-case and separation
results:

1. `KnotTheory.one_strand_markovEquiv_of_reidemeisterEquiv`: the `1`-strand base case of Markov's
   theorem (immediate from `PaperLib.BraidWord.markovEquiv_of_one_strand`, without using the
   Reidemeister equivalence hypothesis).
2. `KnotTheory.not_reidemeisterEquiv_closure_nil_of_ne`: distinct strand counts on trivial braids
   have non-Reidemeister-equivalent closures.
3. `KnotTheory.markovEquiv_and_reidemeisterEquiv_closure_stabilize`: explicit positive Markov
   stabilization example exhibiting both Markov and Reidemeister equivalence.

## Main declarations

* `TauCeti.MarkovBraid.markovEquiv_of_reidemeisterEquiv_closure`: Markov's theorem for
  `TauCeti.MarkovBraid`, derived from `PaperLib.MarkovEquiv.of_reidemeisterEquiv_closure`.
* `TauCeti.MarkovBraid.markovEquiv_iff_reidemeisterEquiv_closure`: Markov equivalence iff
  Reidemeister equivalence of closures.
* `KnotTheory.markovInvariantDescent`,
  `KnotTheory.markovInvariantDescent_eq_of_reidemeisterEquiv`,
  `KnotTheory.markovInvariantDescent_closure_eq`: canonical descent of Markov invariants to
  nonempty planar oriented PD-codes via Alexander's theorem.
* `KnotTheory.not_reidemeisterEquiv_closure_nil_of_ne`: strand-count separation for trivial
  braids.

## References

* Matthew Stevens, *Knots, Braids, and Knot Invariants*, arXiv:2202.06118 (2022) (source
  licensed under CC0 1.0).
-/

public section

open TauCeti

namespace TauCeti.MarkovBraid

/-- **Markov's theorem** (A. A. Markov, *Rec. Math. [Mat. Sbornik] N.S.* 1(43) (1936), no. 1,
73–78; J. S. Birman, *Braids, Links, and Mapping Class Groups*, Ann. of Math. Stud. 82 (1974),
Theorem 2.3; P. Traczyk, *Banach Center Publ.* 42 (1998), 409–419), derived for
`TauCeti.MarkovBraid` from `PaperLib.MarkovEquiv.of_reidemeisterEquiv_closure`: if two braid words
`w₁ : BraidWord (β.predStrands + 1)` and `w₂ : BraidWord (γ.predStrands + 1)` representing
Markov braids `β` and `γ` have Reidemeister-equivalent oriented closures, then `β` and `γ` are
Markov equivalent. -/
@[megatheorem_corollary]
theorem markovEquiv_of_reidemeisterEquiv_closure (β γ : MarkovBraid)
    {w₁ : BraidWord (β.predStrands + 1)} {w₂ : BraidWord (γ.predStrands + 1)}
    (hw₁ : w₁.toBraid = β.braid) (hw₂ : w₂.toBraid = γ.braid)
    (h : w₁.closure.ReidemeisterEquiv w₂.closure) :
    MarkovEquiv β γ := by
  have h' := PaperLib.MarkovEquiv.of_reidemeisterEquiv_closure h
  rwa [hw₁, hw₂] at h'

/-- Two Markov braids are Markov equivalent if and only if the oriented PD-code closures of any
representing braid words are Reidemeister equivalent. -/
@[megatheorem_corollary]
theorem markovEquiv_iff_reidemeisterEquiv_closure (β γ : MarkovBraid)
    {w₁ : BraidWord (β.predStrands + 1)} {w₂ : BraidWord (γ.predStrands + 1)}
    (hw₁ : w₁.toBraid = β.braid) (hw₂ : w₂.toBraid = γ.braid) :
    MarkovEquiv β γ ↔ w₁.closure.ReidemeisterEquiv w₂.closure := by
  have hiff := (PaperLib.BraidWord.reidemeisterEquiv_closure_iff_markovEquiv w₁ w₂).symm
  rwa [hw₁, hw₂] at hiff

end TauCeti.MarkovBraid

namespace KnotTheory

/-- Unbundled alias of `PaperLib.MarkovEquiv.of_reidemeisterEquiv_closure` for explicit braid
words on positive numbers of strands. -/
@[megatheorem_corollary]
theorem markovEquiv_of_reidemeisterEquiv_closure {n₁ n₂ : ℕ}
    {w₁ : BraidWord (n₁ + 1)} {w₂ : BraidWord (n₂ + 1)}
    (h : w₁.closure.ReidemeisterEquiv w₂.closure) :
    MarkovEquiv ⟨n₁, w₁.toBraid⟩ ⟨n₂, w₂.toBraid⟩ :=
  PaperLib.MarkovEquiv.of_reidemeisterEquiv_closure h

/-- Canonical descent of a braid-group function to nonempty planar oriented PD-codes via
Alexander's theorem. -/
noncomputable def markovInvariantDescent {α : Sort*} (f : MarkovBraid → α) {m : ℕ}
    (D : OrientedPDCode m) (hPlan : D.toPDCode.IsPlanar)
    (hPos : 0 < D.toPDCode.componentCount) : α :=
  f (D.exists_reidemeisterEquiv_markovBraid_closure hPlan hPos).choose

/-- When `f` is Markov invariant, `markovInvariantDescent f` is invariant under oriented
Reidemeister equivalence on nonempty planar PD-codes. -/
@[megatheorem_corollary]
theorem markovInvariantDescent_eq_of_reidemeisterEquiv {α : Sort*} (f : MarkovBraid → α)
    (hf : ∀ {β γ : MarkovBraid}, MarkovEquiv β γ → f β = f γ) {m₁ m₂ : ℕ}
    {D₁ : OrientedPDCode m₁} {D₂ : OrientedPDCode m₂}
    (hPlan₁ : D₁.toPDCode.IsPlanar) (hPos₁ : 0 < D₁.toPDCode.componentCount)
    (hPlan₂ : D₂.toPDCode.IsPlanar) (hPos₂ : 0 < D₂.toPDCode.componentCount)
    (h : D₁.ReidemeisterEquiv D₂) :
    markovInvariantDescent f D₁ hPlan₁ hPos₁ =
      markovInvariantDescent f D₂ hPlan₂ hPos₂ := by
  obtain ⟨w₁, hw₁, hD₁⟩ :=
    (D₁.exists_reidemeisterEquiv_markovBraid_closure hPlan₁ hPos₁).choose_spec
  obtain ⟨w₂, hw₂, hD₂⟩ :=
    (D₂.exists_reidemeisterEquiv_markovBraid_closure hPlan₂ hPos₂).choose_spec
  have hcl : w₁.closure.ReidemeisterEquiv w₂.closure := hD₁.symm.trans (h.trans hD₂)
  exact hf (TauCeti.MarkovBraid.markovEquiv_of_reidemeisterEquiv_closure _ _ hw₁ hw₂ hcl)

/-- A descended Markov invariant recovers `f ⟨n, w.toBraid⟩` on any closed braid diagram
`w.closure`. -/
@[megatheorem_corollary]
theorem markovInvariantDescent_closure_eq {α : Sort*} (f : MarkovBraid → α)
    (hf : ∀ {β γ : MarkovBraid}, MarkovEquiv β γ → f β = f γ) {n : ℕ}
    (w : BraidWord (n + 1)) :
    markovInvariantDescent f w.closure (KnotTheory.isPlanar_braidWord_closure w)
        (BraidWord.componentCount_closure_pos w) =
      f ⟨n, w.toBraid⟩ := by
  obtain ⟨w₁, hw₁, hD⟩ :=
    (w.closure.exists_reidemeisterEquiv_markovBraid_closure
      (KnotTheory.isPlanar_braidWord_closure w)
      (BraidWord.componentCount_closure_pos w)).choose_spec
  exact hf (TauCeti.MarkovBraid.markovEquiv_of_reidemeisterEquiv_closure
    _ ⟨n, w.toBraid⟩ hw₁ rfl hD.symm)

/-- The `1`-strand base case of Markov's theorem: any two `1`-strand braid words are Markov
equivalent by `PaperLib.BraidWord.markovEquiv_of_one_strand`, so the Reidemeister equivalence
hypothesis is not needed. -/
theorem one_strand_markovEquiv_of_reidemeisterEquiv (w₁ w₂ : BraidWord 1) :
    w₁.closure.ReidemeisterEquiv w₂.closure →
      MarkovEquiv ⟨0, w₁.toBraid⟩ ⟨0, w₂.toBraid⟩ :=
  fun _ ↦ PaperLib.BraidWord.markovEquiv_of_one_strand w₁ w₂

/-- **Trivial-braid strand-count separation**: trivial braids on distinct strand counts have
distinct component counts and hence closures that are not Reidemeister equivalent. -/
theorem not_reidemeisterEquiv_closure_nil_of_ne {m n : ℕ} (hmn : m ≠ n) :
    ¬ (BraidWord.closure ([] : BraidWord (m + 1))).ReidemeisterEquiv
      (BraidWord.closure ([] : BraidWord (n + 1))) := by
  intro h
  have hcount := h.componentCount_eq
  simp only [BraidWord.closure_nil, PDCode.componentCount_eq,
    PDCode.crossingComponentCount_eq_zero, zero_add] at hcount
  have hcard (k : ℕ) :
      (OrientedPDCode.unlink
        (Multiset.replicate (k + 1) true)).toPDCode.crossinglessComponentCount =
        k + 1 := by
    rw [← OrientedPDCode.card_crossinglessComponents,
      OrientedPDCode.crossinglessComponents_unlink, Multiset.card_replicate]
  rw [hcard m, hcard n] at hcount
  omega

/-- Positive stabilization example: the `2`-strand positive kink braid `σ₀` and the `1`-strand
identity braid `1` are Markov equivalent and have Reidemeister-equivalent closures. -/
theorem markovEquiv_and_reidemeisterEquiv_closure_stabilize :
    MarkovEquiv ⟨1, BraidGroup.sigma (n := 2) (Fin.last 0)⟩ ⟨0, (1 : BraidGroup 1)⟩ ∧
      (BraidWord.closure ([(0, (1 : ℤˣ))] : BraidWord 2)).ReidemeisterEquiv
        (BraidWord.closure ([] : BraidWord 1)) := by
  refine ⟨markovEquiv_sigma_last_one_one, ?_⟩
  have hto :
      BraidWord.toBraid ([(0, (1 : ℤˣ))] : BraidWord 2) =
        BraidGroup.sigma (n := 2) (Fin.last 0) := by
    rw [BraidWord.toBraid_cons, BraidWord.toBraid_nil]
    simp
  exact markovEquiv_sigma_last_one_one.reidemeisterEquiv_closure hto BraidWord.toBraid_nil

end KnotTheory
