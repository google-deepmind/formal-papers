/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import PaperLib.Analysis.Complex.RadialPoisson.HalfPlane

/-!
# Real-axis geometry

The real-axis carrier used in the conformal and averaging coordinates.

This is a supporting module for L. V. Kovalev, *Sharp distortion growth for bilipschitz
extension of planar maps*, Conform. Geom. Dyn. **16** (2012), 124–131, Theorem 1.2
(doi:10.1090/s1088-4173-2012-00243-3).
-/

public section

open Set Complex

namespace PaperLib.EuclideanSpace.KovalevLine

/-- The real axis in the complex plane. -/
abbrev realAxis : Set ℂ := {z | z.im = 0}

end PaperLib.EuclideanSpace.KovalevLine
