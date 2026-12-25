/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic

/-!
# Closed half-plane and real-axis geometry

Definitions and inclusion lemmas used in the conformal and averaging coordinates.

This is a supporting module for L. V. Kovalev, *Sharp distortion growth for bilipschitz
extension of planar maps*, Conform. Geom. Dyn. **16** (2012), 124–131, Theorem 1.2
(doi:10.1090/s1088-4173-2012-00243-3).
-/

public section

open Set Complex

namespace PaperLib.EuclideanSpace.KovalevLine

/-- The closed upper half-plane in the complex plane. -/
abbrev closedHalfPlane : Set ℂ := {z | 0 ≤ z.im}
/-- The real axis in the complex plane. -/
abbrev realAxis : Set ℂ := {z | z.im = 0}

lemma upperHalfPlane_subset_closed :
    UpperHalfPlane.upperHalfPlaneSet ⊆ closedHalfPlane := by
  intro z h
  change 0 ≤ z.im
  exact (show 0 < z.im from h).le

lemma realAxis_subset_closed :
    realAxis ⊆ closedHalfPlane := fun _ h ↦ le_of_eq h.symm


end PaperLib.EuclideanSpace.KovalevLine
