/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.LocallyFinite
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Topology.Algebra.Ring.Real

/-!
# Continuity from Closed Covers and Piecewise Gluing

When a subset `s` of a topological space `X` is closed, a map `f : X → Y` is continuous within `s`
at `x` unconditionally whenever `x ∈ s` implies continuity within `s` at `x`, because points
outside `s` lie outside `closure s` and therefore have trivial trace neighbourhood filter. Combining
this principle with finite and locally finite supremum decompositions of `nhdsWithin` yields
pointwise and set-level gluing theorems for closed covers, extending
`TauCeti.continuousAt_of_isClosed_of_union_eq_univ`, together with piecewise gluing of maps
agreeing on the intersection of two closed subsets.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

* `PaperLib.IsClosed.continuousWithinAt_of_imp`, `PaperLib.IsClosed.continuousWithinAt_iff`: for
  closed `s`, continuity within `s` at `x` reduces to the conditional statement assuming `x ∈ s`.
* `PaperLib.continuousAt_of_isClosed_of_union_mem_nhds`: continuity at `x` from conditional
  continuity within two closed sets whose union is a neighbourhood of `x` (extending
  `TauCeti.continuousAt_of_isClosed_of_union_eq_univ`).
* `PaperLib.continuousWithinAt_biUnion_iff_of_isClosed`,
  `PaperLib.continuousWithinAt_iUnion_iff_of_isClosed`,
  `PaperLib.continuousAt_of_finite_isClosed_of_biUnion_mem_nhds`: pointwise continuity within and
  at finite unions of closed sets.
* `PaperLib.ContinuousOn.biUnion_of_isClosed`, `PaperLib.continuousOn_biUnion_iff_of_isClosed`,
  `PaperLib.Finset.continuousOn_biUnion_iff_of_isClosed`: relative continuity on finite unions of
  closed sets.
* `PaperLib.LocallyFinite.continuousWithinAt_iUnion_iff_of_isClosed`,
  `PaperLib.LocallyFinite.continuousAt_of_isClosed_of_iUnion_mem_nhds`,
  `PaperLib.LocallyFinite.continuousAt_of_isClosed_of_iUnion_eq_univ`,
  `PaperLib.LocallyFinite.continuousOn_iUnion_iff_of_isClosed`: pointwise and relative continuity
  across locally finite families of closed sets.
* `PaperLib.continuousOn_union_of_isClosed_of_eqOn`, `PaperLib.ContinuousOn.piecewise_of_isClosed`,
  `PaperLib.continuous_piecewise_of_isClosed_of_union_eq_univ`: gluing two relatively continuous
  maps that agree on the intersection of closed sets.
* `PaperLib.exists_continuous_piecewise_real_Iic_Ici`,
  `PaperLib.exists_not_continuousAt_piecewise_real_Iio_Ici`: nontrivial positive and negative
  examples on `ℝ` demonstrating closed-cover piecewise gluing and sharpness of the closedness
  hypothesis.

## References

* [R. Engelking, *General Topology*][engelking1989] (1989), 2nd ed., Sigma Series in Pure
  Mathematics 6, Heldermann Verlag, Berlin, Ch. 2 (§2.1), ISBN 3-88538-006-4.
* [J. R. Munkres, *Topology*][Munkres2000] (2000), 2nd ed., Prentice Hall, Ch. 2 (§18, Pasting
  Lemma), ISBN 0-13-181629-2.
* [N. Bourbaki, *Elements of Mathematics. General Topology. Part 1*][bourbaki1966] (1966; Springer
  reprint 1989), Ch. I (§2), DOI 10.1007/978-3-642-61703-4.

## Tags

closed cover, pasting lemma, locally finite cover, piecewise continuity, relative continuity
-/

public section

open Set Filter
open scoped Topology

namespace PaperLib

section ClosedCover

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- If `s` is closed in `X` and `f : X → Y` is continuous within `s` at `x` whenever `x ∈ s`, then
`f` is continuous within `s` at `x` unconditionally. -/
theorem IsClosed.continuousWithinAt_of_imp {f : X → Y} {s : Set X} {x : X} (hs : IsClosed s)
    (h : x ∈ s → ContinuousWithinAt f s x) : ContinuousWithinAt f s x := by
  by_cases hx : x ∈ s
  · exact h hx
  · exact continuousWithinAt_of_notMem_closure (by rwa [hs.closure_eq])

/-- For a closed subset `s` of `X`, `f : X → Y` is continuous within `s` at `x` if and only if
`x ∈ s` implies that `f` is continuous within `s` at `x`. -/
theorem IsClosed.continuousWithinAt_iff {f : X → Y} {s : Set X} {x : X} (hs : IsClosed s) :
    ContinuousWithinAt f s x ↔ (x ∈ s → ContinuousWithinAt f s x) :=
  ⟨Function.const (x ∈ s), IsClosed.continuousWithinAt_of_imp hs⟩

/-- If `s` and `t` are closed subsets of `X` whose union `s ∪ t` is a neighbourhood of `x`, and
`f : X → Y` is continuous within `s` at `x` whenever `x ∈ s` and continuous within `t` at `x`
whenever `x ∈ t`, then `f` is continuous at `x`. -/
theorem continuousAt_of_isClosed_of_union_mem_nhds {f : X → Y} {s t : Set X} {x : X}
    (hs : IsClosed s) (ht : IsClosed t) (hst : s ∪ t ∈ 𝓝 x)
    (h₁ : x ∈ s → ContinuousWithinAt f s x) (h₂ : x ∈ t → ContinuousWithinAt f t x) :
    ContinuousAt f x :=
  ((IsClosed.continuousWithinAt_of_imp hs h₁).union
    (IsClosed.continuousWithinAt_of_imp ht h₂)).continuousAt hst

/-- For a finite index set `I` and closed subsets `s i` (`i ∈ I`), `f : X → Y` is continuous
within `⋃ i ∈ I, s i` at `x` if and only if for every `i ∈ I` with `x ∈ s i`, `f` is continuous
within `s i` at `x`. -/
theorem continuousWithinAt_biUnion_iff_of_isClosed {ι : Type*} {I : Set ι} {s : ι → Set X}
    {f : X → Y} {x : X} (hI : I.Finite) (hs : ∀ i ∈ I, IsClosed (s i)) :
    ContinuousWithinAt f (⋃ i ∈ I, s i) x ↔
      ∀ i ∈ I, x ∈ s i → ContinuousWithinAt f (s i) x := by
  rw [ContinuousWithinAt, nhdsWithin_biUnion hI, tendsto_iSup]
  refine forall_congr' fun i ↦ ?_
  rw [tendsto_iSup]
  exact forall_congr' fun hi ↦ IsClosed.continuousWithinAt_iff (hs i hi)

/-- For a finite index sort `ι` and closed subsets `s i` (`i : ι`), `f : X → Y` is continuous
within `⋃ i, s i` at `x` if and only if for every `i` with `x ∈ s i`, `f` is continuous within
`s i` at `x`. -/
theorem continuousWithinAt_iUnion_iff_of_isClosed {ι : Sort*} [Finite ι] {s : ι → Set X}
    {f : X → Y} {x : X} (hs : ∀ i, IsClosed (s i)) :
    ContinuousWithinAt f (⋃ i, s i) x ↔ ∀ i, x ∈ s i → ContinuousWithinAt f (s i) x := by
  rw [ContinuousWithinAt, nhdsWithin_iUnion, tendsto_iSup]
  exact forall_congr' fun i ↦ IsClosed.continuousWithinAt_iff (hs i)

/-- If `I` is finite, each `s i` (`i ∈ I`) is closed, `⋃ i ∈ I, s i` is a neighbourhood of `x`,
and `f : X → Y` is continuous within `s i` at `x` for every `i ∈ I` with `x ∈ s i`, then `f` is
continuous at `x`. -/
theorem continuousAt_of_finite_isClosed_of_biUnion_mem_nhds {ι : Type*} {I : Set ι}
    {s : ι → Set X} {f : X → Y} {x : X} (hI : I.Finite) (hs : ∀ i ∈ I, IsClosed (s i))
    (hmem : (⋃ i ∈ I, s i) ∈ 𝓝 x) (hf : ∀ i ∈ I, x ∈ s i → ContinuousWithinAt f (s i) x) :
    ContinuousAt f x :=
  ((continuousWithinAt_biUnion_iff_of_isClosed hI hs).mpr hf).continuousAt hmem

/-- If `I` is finite and each `s i` (`i ∈ I`) is closed, a map continuous on each `s i` is
continuous on `⋃ i ∈ I, s i`. -/
theorem ContinuousOn.biUnion_of_isClosed {ι : Type*} {I : Set ι} {s : ι → Set X} {f : X → Y}
    (hI : I.Finite) (hs : ∀ i ∈ I, IsClosed (s i)) (hf : ∀ i ∈ I, ContinuousOn f (s i)) :
    ContinuousOn f (⋃ i ∈ I, s i) := by
  have : Finite I := hI.to_subtype
  rw [biUnion_eq_iUnion]
  exact (locallyFinite_of_finite fun i : I ↦ s i).continuousOn_iUnion
    (fun i ↦ hs i i.property) (fun i ↦ hf i i.property)

/-- For a finite index set `I` and closed subsets `s i` (`i ∈ I`), `f : X → Y` is continuous on
`⋃ i ∈ I, s i` if and only if `f` is continuous on `s i` for every `i ∈ I`. -/
theorem continuousOn_biUnion_iff_of_isClosed {ι : Type*} {I : Set ι} {s : ι → Set X} {f : X → Y}
    (hI : I.Finite) (hs : ∀ i ∈ I, IsClosed (s i)) :
    ContinuousOn f (⋃ i ∈ I, s i) ↔ ∀ i ∈ I, ContinuousOn f (s i) :=
  ⟨fun h i hi ↦ h.mono (subset_biUnion_of_mem (x := i) hi),
    ContinuousOn.biUnion_of_isClosed hI hs⟩

/-- For a finite set of indices `J : Finset ι` and closed subsets `s i` (`i ∈ J`), `f : X → Y` is
continuous on `⋃ i ∈ J, s i` if and only if `f` is continuous on `s i` for every `i ∈ J`. -/
theorem Finset.continuousOn_biUnion_iff_of_isClosed {ι : Type*} {J : Finset ι} {s : ι → Set X}
    {f : X → Y} (hs : ∀ i ∈ J, IsClosed (s i)) :
    ContinuousOn f (⋃ i ∈ J, s i) ↔ ∀ i ∈ J, ContinuousOn f (s i) := by
  simpa only [Finset.mem_coe] using
    PaperLib.continuousOn_biUnion_iff_of_isClosed J.finite_toSet
      (by simpa only [Finset.mem_coe] using hs)

/-- For a locally finite family `s : ι → Set X` of closed subsets, `f : X → Y` is continuous
within `⋃ i, s i` at `x` if and only if for every `i` with `x ∈ s i`, `f` is continuous within
`s i` at `x`. -/
theorem LocallyFinite.continuousWithinAt_iUnion_iff_of_isClosed {ι : Type*} {s : ι → Set X}
    {f : X → Y} {x : X} (hs : LocallyFinite s) (hcl : ∀ i, IsClosed (s i)) :
    ContinuousWithinAt f (⋃ i, s i) x ↔ ∀ i, x ∈ s i → ContinuousWithinAt f (s i) x := by
  rw [ContinuousWithinAt, hs.nhdsWithin_iUnion, tendsto_iSup]
  exact forall_congr' fun i ↦ IsClosed.continuousWithinAt_iff (hcl i)

/-- If `s : ι → Set X` is a locally finite family of closed subsets whose union is a neighbourhood
of `x`, and `f : X → Y` is continuous within `s i` at `x` for every `i` with `x ∈ s i`, then `f`
is continuous at `x`. -/
theorem LocallyFinite.continuousAt_of_isClosed_of_iUnion_mem_nhds {ι : Type*} {s : ι → Set X}
    {f : X → Y} {x : X} (hs : LocallyFinite s) (hcl : ∀ i, IsClosed (s i))
    (hmem : (⋃ i, s i) ∈ 𝓝 x) (hf : ∀ i, x ∈ s i → ContinuousWithinAt f (s i) x) :
    ContinuousAt f x :=
  ((LocallyFinite.continuousWithinAt_iUnion_iff_of_isClosed hs hcl).mpr hf).continuousAt hmem

/-- If `s : ι → Set X` is a locally finite closed cover of `X` and `f : X → Y` is continuous
within `s i` at `x` for every `i` with `x ∈ s i`, then `f` is continuous at `x`. -/
theorem LocallyFinite.continuousAt_of_isClosed_of_iUnion_eq_univ {ι : Type*} {s : ι → Set X}
    {f : X → Y} {x : X} (hs : LocallyFinite s) (hcl : ∀ i, IsClosed (s i))
    (hcov : ⋃ i, s i = univ) (hf : ∀ i, x ∈ s i → ContinuousWithinAt f (s i) x) :
    ContinuousAt f x :=
  LocallyFinite.continuousAt_of_isClosed_of_iUnion_mem_nhds hs hcl (hcov.symm ▸ univ_mem) hf

/-- For a locally finite family `s : ι → Set X` of closed subsets, `f : X → Y` is continuous on
`⋃ i, s i` if and only if `f` is continuous on `s i` for every `i`. -/
theorem LocallyFinite.continuousOn_iUnion_iff_of_isClosed {ι : Type*} {s : ι → Set X} {f : X → Y}
    (hs : LocallyFinite s) (hcl : ∀ i, IsClosed (s i)) :
    ContinuousOn f (⋃ i, s i) ↔ ∀ i, ContinuousOn f (s i) :=
  ⟨fun h i ↦ h.mono (subset_iUnion s i), hs.continuousOn_iUnion hcl⟩

/-- If `s` and `t` are closed subsets of `X`, `f` is continuous on `s`, `g` is continuous on `t`,
and `h : X → Y` agrees with `f` on `s` and with `g` on `t`, then `h` is continuous on `s ∪ t`. -/
theorem continuousOn_union_of_isClosed_of_eqOn {f g h : X → Y} {s t : Set X}
    (hs : IsClosed s) (ht : IsClosed t) (hf : ContinuousOn f s) (hg : ContinuousOn g t)
    (hfs : EqOn h f s) (hgt : EqOn h g t) : ContinuousOn h (s ∪ t) :=
  (hf.congr hfs).union_of_isClosed (hg.congr hgt) hs ht

/-- If `s` and `t` are closed subsets of `X`, `f : X → Y` is continuous on `s`, `g : X → Y` is
continuous on `t`, and `f` and `g` agree on `s ∩ t`, then `s.piecewise f g` is continuous on
`s ∪ t`. -/
theorem ContinuousOn.piecewise_of_isClosed {f g : X → Y} {s t : Set X} [∀ a, Decidable (a ∈ s)]
    (hf : ContinuousOn f s) (hg : ContinuousOn g t) (hs : IsClosed s) (ht : IsClosed t)
    (hfg : EqOn f g (s ∩ t)) : ContinuousOn (s.piecewise f g) (s ∪ t) := by
  refine continuousOn_union_of_isClosed_of_eqOn hs ht hf hg (s.piecewise_eqOn f g) fun x hxt ↦ ?_
  by_cases hxs : x ∈ s
  · exact (s.piecewise_eq_of_mem f g hxs).trans (hfg ⟨hxs, hxt⟩)
  · exact s.piecewise_eq_of_notMem f g hxs

/-- If `s` and `t` are closed subsets covering `X` (`s ∪ t = univ`), `f : X → Y` is continuous on
`s`, `g : X → Y` is continuous on `t`, and `f` and `g` agree on `s ∩ t`, then `s.piecewise f g` is
globally continuous. -/
theorem continuous_piecewise_of_isClosed_of_union_eq_univ {f g : X → Y} {s t : Set X}
    [∀ a, Decidable (a ∈ s)] (hs : IsClosed s) (ht : IsClosed t) (hst : s ∪ t = univ)
    (hf : ContinuousOn f s) (hg : ContinuousOn g t) (hfg : EqOn f g (s ∩ t)) :
    Continuous (s.piecewise f g) := by
  rw [← continuousOn_univ, ← hst]
  exact ContinuousOn.piecewise_of_isClosed hf hg hs ht hfg

end ClosedCover

/-- Positive example on `ℝ`: gluing `x ↦ -x` on `Iic 0` and `x ↦ x` on `Ici 0` produces a
globally continuous piecewise map from two distinct pieces agreeing at `0`. -/
theorem exists_continuous_piecewise_real_Iic_Ici :
    ∃ (f g h : ℝ → ℝ), ContinuousOn f (Iic 0) ∧ ContinuousOn g (Ici 0) ∧
      EqOn f g (Iic (0 : ℝ) ∩ Ici 0) ∧ EqOn h f (Iic 0) ∧ EqOn h g (Ici 0) ∧
      f (-1) ≠ g (-1) ∧ Continuous h := by
  classical
  refine ⟨fun x ↦ -x, fun x ↦ x, (Iic (0 : ℝ)).piecewise (fun x ↦ -x) (fun x ↦ x),
    continuous_neg.continuousOn, continuous_id.continuousOn, ?_,
    (Iic (0 : ℝ)).piecewise_eqOn _ _, ?_, by norm_num, ?_⟩
  · intro x hx
    have hx0 : x = 0 := le_antisymm hx.1 hx.2
    simp only [hx0, neg_zero]
  · intro x hx
    by_cases hle : x ≤ 0
    · have hx0 : x = 0 := le_antisymm hle hx
      subst hx0
      exact ((Iic (0 : ℝ)).piecewise_eq_of_mem _ _ le_rfl).trans neg_zero
    · exact (Iic (0 : ℝ)).piecewise_eq_of_notMem _ _ hle
  · refine continuous_piecewise_of_isClosed_of_union_eq_univ isClosed_Iic isClosed_Ici
      Iic_union_Ici continuous_neg.continuousOn continuous_id.continuousOn fun x hx ↦ ?_
    have hx0 : x = 0 := le_antisymm hx.1 hx.2
    simp only [hx0, neg_zero]

/-- Negative example on `ℝ`: replacing the closed ray `Iic 0` with the non-closed open ray `Iio 0`
breaks continuity at `0` even though `Iio 0 ∪ Ici 0 = univ`, `Ici 0` is closed, and the piecewise
step function is continuous on both `Iio 0` and `Ici 0`. -/
theorem exists_not_continuousAt_piecewise_real_Iio_Ici :
    ∃ h : ℝ → ℝ, Iio (0 : ℝ) ∪ Ici 0 = univ ∧ IsClosed (Ici (0 : ℝ)) ∧
      ¬IsClosed (Iio (0 : ℝ)) ∧
      ContinuousOn h (Iio 0) ∧ ContinuousOn h (Ici 0) ∧
      ¬ContinuousAt h 0 := by
  classical
  let f : ℝ → ℝ := Function.const ℝ 0
  let g : ℝ → ℝ := Function.const ℝ 1
  have hcl0 : (0 : ℝ) ∈ closure (Iio (0 : ℝ)) := by
    rw [closure_Iio]
    exact le_rfl
  refine ⟨(Iio (0 : ℝ)).piecewise f g, Iio_union_Ici, isClosed_Ici, ?_, ?_, ?_, ?_⟩
  · intro hcl
    have hmem : (0 : ℝ) ∈ Iio (0 : ℝ) := hcl.closure_eq ▸ hcl0
    exact lt_irrefl 0 hmem
  · exact (continuousOn_const (c := (0 : ℝ))).congr ((Iio (0 : ℝ)).piecewise_eqOn f g)
  · refine (continuousOn_const (c := (1 : ℝ))).congr fun x hx ↦ ?_
    exact (Iio (0 : ℝ)).piecewise_eq_of_notMem f g (not_lt_of_ge hx)
  · intro hcont
    have h0 : (Iio (0 : ℝ)).piecewise f g 0 = 1 :=
      (Iio (0 : ℝ)).piecewise_eq_of_notMem f g (lt_irrefl 0)
    have hnhds : (Iio (0 : ℝ)).piecewise f g ⁻¹' Ioi (0 : ℝ) ∈ 𝓝 (0 : ℝ) :=
      hcont (h0.symm ▸ Ioi_mem_nhds zero_lt_one)
    obtain ⟨x, hxpos, hxneg⟩ := mem_closure_iff_nhds.mp hcl0
      ((Iio (0 : ℝ)).piecewise f g ⁻¹' Ioi (0 : ℝ)) hnhds
    rw [mem_preimage, (Iio (0 : ℝ)).piecewise_eq_of_mem f g hxneg] at hxpos
    exact lt_irrefl 0 hxpos

end PaperLib

end
