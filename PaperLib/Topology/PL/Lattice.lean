module

public import Mathlib.Order.Interval.Set.ProjIcc
public import TauCeti.Topology.PL.FiniteInf

import PaperLib.Topology.PL.Algebra

/-!
# Lattice Calculus of Real-Valued Piecewise-Affine and Piecewise-Linear Functionals

For a nonempty finite family of continuous affine functionals `f : ι → (E →ᴬ[ℝ] ℝ)` on a real
topological vector space `E`, the dominance cells `Finset.supCell` and minimality cells
`Finset.infCell` are convex polyhedra covering `E` on which the pointwise finite supremum and
infimum agree with the active functional. Consequently, finite suprema and infima of continuous
affine functionals are globally piecewise affine on `E`.

Specializing to coordinate projections on `ℝ × ℝ` and `ℝ` establishes global piecewise affineness
of binary minimum, binary maximum, positive part, negative part, and interval clamping
`Set.projIcc`. Composing real-valued maps `E → ℝ` (and finite coordinate tuples `E → (↥I → ℝ)`)
with these universal piecewise-affine operations closes `TauCeti.IsPiecewiseAffineOn`,
`TauCeti.IsPLOn`, and `TauCeti.IsPLWithinAt` under binary `min`/`⊓`, binary `max`/`⊔`, absolute
value, positive and negative parts, interval clamping, and nonempty finite `Finset.inf'` and
`Finset.sup'`. Explicit witnesses on `ℝ × ℝ` and `ℝ` verify non-affineness of the `ℓ^∞` norm and of
nontrivial interval clamping, as well as the sharpness of finiteness for countable suprema of
pointwise-bounded continuous affine functionals.

## Main declarations

* `Finset.isPiecewiseAffineOn_infAffine`: global piecewise affineness of a nonempty finite infimum
  of continuous affine functionals on `Set.univ`.
* `Finset.supCell`, `Finset.supCell_def`, `Finset.mem_supCell_iff`, `Finset.supCell_eq_infCell_neg`,
  `Finset.isConvexPolyhedron_supCell`, `Finset.subset_iUnion_supCell`,
  `Finset.supAffine_eq_of_mem_supCell`, `Finset.isPiecewiseAffineOn_supAffine`,
  `Finset.isPLOn_supAffine`: polyhedral dominance cells and global piecewise affineness / piecewise
  linearity of nonempty finite suprema of continuous affine functionals.
* `TauCeti.isPiecewiseAffineOn_min_prod`, `TauCeti.isPLOn_min_prod`,
  `TauCeti.isPiecewiseAffineOn_max_prod`, `TauCeti.isPLOn_max_prod`,
  `TauCeti.isPiecewiseAffineOn_posPart`, `TauCeti.isPLOn_posPart`,
  `TauCeti.isPiecewiseAffineOn_negPart`, `TauCeti.isPLOn_negPart`,
  `TauCeti.isPiecewiseAffineOn_clamp_univ`, `TauCeti.isPLOn_clamp`,
  `TauCeti.isPiecewiseAffineOn_coe_projIcc`, `TauCeti.isPLOn_coe_projIcc`: universal piecewise
  affine lattice operations on `ℝ × ℝ` and `ℝ`.
* `TauCeti.IsPiecewiseAffineOn.inf`, `TauCeti.IsPiecewiseAffineOn.inf'`,
  `TauCeti.IsPiecewiseAffineOn.sup`, `TauCeti.IsPiecewiseAffineOn.sup'`,
  `TauCeti.IsPiecewiseAffineOn.abs`, `TauCeti.IsPiecewiseAffineOn.posPart`,
  `TauCeti.IsPiecewiseAffineOn.posPart'`, `TauCeti.IsPiecewiseAffineOn.negPart`,
  `TauCeti.IsPiecewiseAffineOn.negPart'`, `TauCeti.IsPiecewiseAffineOn.clamp`,
  `TauCeti.IsPiecewiseAffineOn.coe_projIcc`: pointwise lattice closure for
  `TauCeti.IsPiecewiseAffineOn`.
* `TauCeti.IsPLOn.inf`, `TauCeti.IsPLOn.inf'`, `TauCeti.IsPLOn.sup`, `TauCeti.IsPLOn.sup'`,
  `TauCeti.IsPLOn.abs`, `TauCeti.IsPLOn.posPart`, `TauCeti.IsPLOn.posPart'`,
  `TauCeti.IsPLOn.negPart`, `TauCeti.IsPLOn.negPart'`, `TauCeti.IsPLOn.clamp`,
  `TauCeti.IsPLOn.coe_projIcc`: pointwise lattice closure for `TauCeti.IsPLOn`.
* `TauCeti.IsPLWithinAt.inf`, `TauCeti.IsPLWithinAt.inf'`, `TauCeti.IsPLWithinAt.sup`,
  `TauCeti.IsPLWithinAt.sup'`, `TauCeti.IsPLWithinAt.abs`, `TauCeti.IsPLWithinAt.posPart`,
  `TauCeti.IsPLWithinAt.posPart'`, `TauCeti.IsPLWithinAt.negPart`, `TauCeti.IsPLWithinAt.negPart'`,
  `TauCeti.IsPLWithinAt.clamp`, `TauCeti.IsPLWithinAt.coe_projIcc`: pointwise lattice closure for
  `TauCeti.IsPLWithinAt`.
* `TauCeti.IsPiecewiseAffineOn.finsetInf'`, `TauCeti.IsPiecewiseAffineOn.finsetSup'`,
  `TauCeti.IsPLOn.finsetInf'`, `TauCeti.IsPLOn.finsetSup'`,
  `TauCeti.IsPLWithinAt.finsetInf'`, `TauCeti.IsPLWithinAt.finsetSup'`: closure under nonempty
  finite `Finset.inf'` and `Finset.sup'`.
* `TauCeti.isPiecewiseAffineOn_max_abs_prod_univ`,
  `TauCeti.not_exists_continuousAffineMap_eq_max_abs_prod`,
  `TauCeti.exists_isPiecewiseAffineOn_max_abs_prod_not_affine`,
  `TauCeti.exists_continuousAffineMap_eq_coe_projIcc_iff`,
  `TauCeti.dyadicTangentAffine`, `TauCeti.bddAbove_range_dyadicTangentAffine`,
  `TauCeti.not_isPLWithinAt_sSup_dyadicTangentAffine_zero`,
  `TauCeti.not_isPLOn_sSup_dyadicTangentAffine_univ`,
  `TauCeti.exists_countable_affine_sSup_not_isPLOn`: non-vacuity and sharpness witnesses on
  `ℝ × ℝ` and `ℝ`.
-/

public section

open Filter Set Topology TauCeti

namespace Finset

section AffineSupInf

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- A nonempty finite infimum of continuous affine functionals `E →ᴬ[ℝ] ℝ` is globally piecewise
affine on `Set.univ`, with polyhedral cells `s.infCell f`. -/
theorem isPiecewiseAffineOn_infAffine {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → (E →ᴬ[ℝ] ℝ)) :
    IsPiecewiseAffineOn (fun x ↦ s.inf' hs fun i ↦ f i x) (Set.univ : Set E) :=
  isPiecewiseAffineOn_of_finite (C := s.infCell f) (A := fun i ↦ f i)
    (s.isConvexPolyhedron_infCell f) (s.subset_iUnion_infCell hs f)
    fun i _ hx ↦ s.infAffine_eq_of_mem_infCell hs f i hx.2

/-- The dominance cell on which the continuous affine functional indexed by `i : s` attains the
maximum over `s`. -/
def supCell {ι : Type*} (s : Finset ι) (f : ι → (E →ᴬ[ℝ] ℝ)) (i : s) : Set E :=
  {x | ∀ j ∈ s, f j x ≤ f i x}

/-- Definitional expansion of the dominance cell `Finset.supCell`. -/
theorem supCell_def {ι : Type*} (s : Finset ι) (f : ι → (E →ᴬ[ℝ] ℝ)) (i : s) :
    s.supCell f i = {x | ∀ j ∈ s, f j x ≤ f i x} := by
  rfl

/-- A point `x` lies in `s.supCell f i` if and only if `f j x ≤ f i x` for every `j ∈ s`. -/
@[simp, grind =]
theorem mem_supCell_iff {ι : Type*} (s : Finset ι) (f : ι → (E →ᴬ[ℝ] ℝ)) (i : s) (x : E) :
    x ∈ s.supCell f i ↔ ∀ j ∈ s, f j x ≤ f i x := by
  rfl

/-- The dominance cell `s.supCell f i` coincides with the minimality cell `s.infCell (-f) i` of the
negated affine family. -/
theorem supCell_eq_infCell_neg {ι : Type*} (s : Finset ι) (f : ι → (E →ᴬ[ℝ] ℝ)) (i : s) :
    s.supCell f i = s.infCell (fun j ↦ -f j) i := by
  ext x
  simp only [mem_supCell_iff, mem_infCell_iff, ContinuousAffineMap.neg_apply, neg_le_neg_iff]

/-- Every finite-supremum dominance cell is a convex polyhedron in `E`. -/
theorem isConvexPolyhedron_supCell {ι : Type*} (s : Finset ι) (f : ι → (E →ᴬ[ℝ] ℝ)) (i : s) :
    IsConvexPolyhedron (s.supCell f i) := by
  rw [s.supCell_eq_infCell_neg f i]
  exact s.isConvexPolyhedron_infCell (fun j ↦ -f j) i

/-- The dominance cells of a nonempty finite family of continuous affine functionals cover `E`. -/
theorem subset_iUnion_supCell {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → (E →ᴬ[ℝ] ℝ)) :
    (Set.univ : Set E) ⊆ ⋃ i : s, s.supCell f i := by
  simpa only [supCell_eq_infCell_neg] using s.subset_iUnion_infCell hs (fun j ↦ -f j)

/-- On the dominance cell `s.supCell f i`, the pointwise finite supremum agrees with `f i`. -/
theorem supAffine_eq_of_mem_supCell {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → (E →ᴬ[ℝ] ℝ)) (i : s) {x : E} (hx : x ∈ s.supCell f i) :
    s.sup' hs (fun j ↦ f j x) = f i x :=
  le_antisymm (s.sup'_le hs _ fun j hj ↦ (mem_supCell_iff s f i x).mp hx j hj)
    (s.le_sup' (fun j ↦ f j x) i.property)

/-- A nonempty finite supremum of continuous affine functionals `E →ᴬ[ℝ] ℝ` is globally piecewise
affine on `Set.univ`. -/
theorem isPiecewiseAffineOn_supAffine {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → (E →ᴬ[ℝ] ℝ)) :
    IsPiecewiseAffineOn (fun x ↦ s.sup' hs fun i ↦ f i x) (Set.univ : Set E) :=
  isPiecewiseAffineOn_of_finite (C := s.supCell f) (A := fun i ↦ f i)
    (s.isConvexPolyhedron_supCell f) (s.subset_iUnion_supCell hs f)
    fun i _ hx ↦ s.supAffine_eq_of_mem_supCell hs f i hx.2

/-- A nonempty finite supremum of continuous affine functionals `E →ᴬ[ℝ] ℝ` is piecewise linear on
every subset `V : Set E`. -/
theorem isPLOn_supAffine {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → (E →ᴬ[ℝ] ℝ)) (V : Set E) :
    IsPLOn (fun x ↦ s.sup' hs fun i ↦ f i x) V :=
  ((s.isPiecewiseAffineOn_supAffine hs f).mono (Set.subset_univ V)).isPLOn

end AffineSupInf

end Finset

namespace TauCeti

section UniversalLattice

/-- Binary minimum `p ↦ min p.1 p.2` is globally piecewise affine on `ℝ × ℝ`. -/
theorem isPiecewiseAffineOn_min_prod :
    IsPiecewiseAffineOn (fun p : ℝ × ℝ ↦ min p.1 p.2) Set.univ := by
  let proj : Bool → ((ℝ × ℝ) →ᴬ[ℝ] ℝ) := fun b ↦
    cond b (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
      (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
  refine (Finset.univ.isPiecewiseAffineOn_infAffine Finset.univ_nonempty proj).congr fun p _ ↦ ?_
  refine le_antisymm
    (Finset.le_inf' Finset.univ_nonempty _ fun b _ ↦ ?_)
    (le_min (Finset.inf'_le _ (Finset.mem_univ true)) (Finset.inf'_le _ (Finset.mem_univ false)))
  cases b
  · exact min_le_right p.1 p.2
  · exact min_le_left p.1 p.2

/-- Binary minimum `p ↦ min p.1 p.2` is piecewise linear on any subset `s : Set (ℝ × ℝ)`. -/
theorem isPLOn_min_prod (s : Set (ℝ × ℝ)) :
    IsPLOn (fun p : ℝ × ℝ ↦ min p.1 p.2) s :=
  (isPiecewiseAffineOn_min_prod.mono (subset_univ s)).isPLOn

/-- Binary maximum `p ↦ max p.1 p.2` is globally piecewise affine on `ℝ × ℝ`. -/
theorem isPiecewiseAffineOn_max_prod :
    IsPiecewiseAffineOn (fun p : ℝ × ℝ ↦ max p.1 p.2) Set.univ := by
  let proj : Bool → ((ℝ × ℝ) →ᴬ[ℝ] ℝ) := fun b ↦
    cond b (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
      (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
  refine (Finset.univ.isPiecewiseAffineOn_supAffine Finset.univ_nonempty proj).congr fun p _ ↦ ?_
  refine le_antisymm
    (max_le (Finset.le_sup' (fun b ↦ proj b p) (Finset.mem_univ true))
      (Finset.le_sup' (fun b ↦ proj b p) (Finset.mem_univ false)))
    (Finset.sup'_le Finset.univ_nonempty _ fun b _ ↦ ?_)
  cases b
  · exact le_max_right p.1 p.2
  · exact le_max_left p.1 p.2

/-- Binary maximum `p ↦ max p.1 p.2` is piecewise linear on any subset `s : Set (ℝ × ℝ)`. -/
theorem isPLOn_max_prod (s : Set (ℝ × ℝ)) :
    IsPLOn (fun p : ℝ × ℝ ↦ max p.1 p.2) s :=
  (isPiecewiseAffineOn_max_prod.mono (subset_univ s)).isPLOn

/-- The positive-part map `u ↦ max u 0` is globally piecewise affine on `ℝ`. -/
theorem isPiecewiseAffineOn_posPart :
    IsPiecewiseAffineOn (fun u : ℝ ↦ max u 0) Set.univ :=
  isPiecewiseAffineOn_max_prod.comp
    ((isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ ℝ) univ).prodMk
      isPiecewiseAffineOn_const)
    (mapsTo_univ _ _)

/-- The positive-part map `u ↦ max u 0` is piecewise linear on any subset `s : Set ℝ`. -/
theorem isPLOn_posPart (s : Set ℝ) : IsPLOn (fun u : ℝ ↦ max u 0) s :=
  (isPiecewiseAffineOn_posPart.mono (subset_univ s)).isPLOn

/-- The negative-part map `u ↦ max (-u) 0` is globally piecewise affine on `ℝ`. -/
theorem isPiecewiseAffineOn_negPart :
    IsPiecewiseAffineOn (fun u : ℝ ↦ max (-u) 0) Set.univ :=
  isPiecewiseAffineOn_max_prod.comp
    ((isPiecewiseAffineOn_continuousAffineMap (-ContinuousAffineMap.id ℝ ℝ) univ).prodMk
      isPiecewiseAffineOn_const)
    (mapsTo_univ _ _)

/-- The negative-part map `u ↦ max (-u) 0` is piecewise linear on any subset `s : Set ℝ`. -/
theorem isPLOn_negPart (s : Set ℝ) : IsPLOn (fun u : ℝ ↦ max (-u) 0) s :=
  (isPiecewiseAffineOn_negPart.mono (subset_univ s)).isPLOn

/-- Interval clamping `u ↦ max a (min b u)` is globally piecewise affine on `ℝ` for any
`a, b : ℝ`. -/
theorem isPiecewiseAffineOn_clamp_univ (a b : ℝ) :
    IsPiecewiseAffineOn (fun u : ℝ ↦ max a (min b u)) Set.univ :=
  isPiecewiseAffineOn_max_prod.comp
    (isPiecewiseAffineOn_const.prodMk
      (isPiecewiseAffineOn_min_prod.comp
        (isPiecewiseAffineOn_const.prodMk
          (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ ℝ) univ))
        (mapsTo_univ _ _)))
    (mapsTo_univ _ _)

/-- Interval clamping `u ↦ max a (min b u)` is piecewise linear on any subset `s : Set ℝ`. -/
theorem isPLOn_clamp (a b : ℝ) (s : Set ℝ) :
    IsPLOn (fun u : ℝ ↦ max a (min b u)) s :=
  ((isPiecewiseAffineOn_clamp_univ a b).mono (subset_univ s)).isPLOn

/-- For `a ≤ b`, the coerced closed-interval projection `u ↦ (Set.projIcc a b hab u : ℝ)` is
globally piecewise affine on `ℝ`. -/
theorem isPiecewiseAffineOn_coe_projIcc {a b : ℝ} (hab : a ≤ b) :
    IsPiecewiseAffineOn (fun u : ℝ ↦ (Set.projIcc a b hab u : ℝ)) Set.univ :=
  (isPiecewiseAffineOn_clamp_univ a b).congr fun u _ ↦ (Set.coe_projIcc a b hab u).symm

/-- For `a ≤ b`, the coerced closed-interval projection `u ↦ (Set.projIcc a b hab u : ℝ)` is
piecewise linear on any subset `s : Set ℝ`. -/
theorem isPLOn_coe_projIcc {a b : ℝ} (hab : a ≤ b) (s : Set ℝ) :
    IsPLOn (fun u : ℝ ↦ (Set.projIcc a b hab u : ℝ)) s :=
  ((isPiecewiseAffineOn_coe_projIcc hab).mono (subset_univ s)).isPLOn

end UniversalLattice

section PointwiseLatticeClosure

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- Pointwise binary minimum `z ↦ min (f z) (g z)` of two real-valued maps piecewise affine on
`V`. -/
theorem IsPiecewiseAffineOn.inf {f g : E → ℝ} {V : Set E}
    (hf : IsPiecewiseAffineOn f V) (hg : IsPiecewiseAffineOn g V) :
    IsPiecewiseAffineOn (fun z ↦ min (f z) (g z)) V :=
  isPiecewiseAffineOn_min_prod.comp (hf.prodMk hg) (mapsTo_univ _ _)

/-- Point-free lattice infimum `f ⊓ g` of two real-valued maps piecewise affine on `V`. -/
theorem IsPiecewiseAffineOn.inf' {f g : E → ℝ} {V : Set E}
    (hf : IsPiecewiseAffineOn f V) (hg : IsPiecewiseAffineOn g V) :
    IsPiecewiseAffineOn (f ⊓ g) V :=
  (hf.inf hg).congr fun _ _ ↦ rfl

/-- Pointwise binary maximum `z ↦ max (f z) (g z)` of two real-valued maps piecewise affine on
`V`. -/
theorem IsPiecewiseAffineOn.sup {f g : E → ℝ} {V : Set E}
    (hf : IsPiecewiseAffineOn f V) (hg : IsPiecewiseAffineOn g V) :
    IsPiecewiseAffineOn (fun z ↦ max (f z) (g z)) V :=
  isPiecewiseAffineOn_max_prod.comp (hf.prodMk hg) (mapsTo_univ _ _)

/-- Point-free lattice supremum `f ⊔ g` of two real-valued maps piecewise affine on `V`. -/
theorem IsPiecewiseAffineOn.sup' {f g : E → ℝ} {V : Set E}
    (hf : IsPiecewiseAffineOn f V) (hg : IsPiecewiseAffineOn g V) :
    IsPiecewiseAffineOn (f ⊔ g) V :=
  (hf.sup hg).congr fun _ _ ↦ rfl

/-- Pointwise absolute value `z ↦ |f z|` of a real-valued map piecewise affine on `V`. -/
theorem IsPiecewiseAffineOn.abs {f : E → ℝ} {V : Set E} (hf : IsPiecewiseAffineOn f V) :
    IsPiecewiseAffineOn (fun z ↦ |f z|) V :=
  (hf.sup hf.neg).congr fun _ _ ↦ abs_eq_max_neg.symm

/-- Pointwise positive part `z ↦ max (f z) 0` of a real-valued map piecewise affine on `V`. -/
theorem IsPiecewiseAffineOn.posPart {f : E → ℝ} {V : Set E} (hf : IsPiecewiseAffineOn f V) :
    IsPiecewiseAffineOn (fun z ↦ max (f z) 0) V :=
  isPiecewiseAffineOn_posPart.comp hf (mapsTo_univ _ _)

/-- Pointwise positive part `z ↦ (f z)⁺` of a real-valued map piecewise affine on `V`. -/
theorem IsPiecewiseAffineOn.posPart' {f : E → ℝ} {V : Set E} (hf : IsPiecewiseAffineOn f V) :
    IsPiecewiseAffineOn (fun z ↦ (f z)⁺) V :=
  hf.posPart.congr fun z _ ↦ (posPart_def (f z)).symm

/-- Pointwise negative part `z ↦ max (-f z) 0` of a real-valued map piecewise affine on `V`. -/
theorem IsPiecewiseAffineOn.negPart {f : E → ℝ} {V : Set E} (hf : IsPiecewiseAffineOn f V) :
    IsPiecewiseAffineOn (fun z ↦ max (-f z) 0) V :=
  isPiecewiseAffineOn_negPart.comp hf (mapsTo_univ _ _)

/-- Pointwise negative part `z ↦ (f z)⁻` of a real-valued map piecewise affine on `V`. -/
theorem IsPiecewiseAffineOn.negPart' {f : E → ℝ} {V : Set E} (hf : IsPiecewiseAffineOn f V) :
    IsPiecewiseAffineOn (fun z ↦ (f z)⁻) V :=
  hf.negPart.congr fun z _ ↦ (negPart_def (f z)).symm

/-- Pointwise clamping `z ↦ max a (min b (f z))` of a real-valued map piecewise affine on `V`. -/
theorem IsPiecewiseAffineOn.clamp {f : E → ℝ} {V : Set E} (hf : IsPiecewiseAffineOn f V)
    (a b : ℝ) :
    IsPiecewiseAffineOn (fun z ↦ max a (min b (f z))) V :=
  (isPiecewiseAffineOn_clamp_univ a b).comp hf (mapsTo_univ _ _)

/-- Pointwise closed-interval projection `z ↦ (Set.projIcc a b hab (f z) : ℝ)` of a real-valued
map piecewise affine on `V`. -/
theorem IsPiecewiseAffineOn.coe_projIcc {f : E → ℝ} {V : Set E} (hf : IsPiecewiseAffineOn f V)
    {a b : ℝ} (hab : a ≤ b) :
    IsPiecewiseAffineOn (fun z ↦ (Set.projIcc a b hab (f z) : ℝ)) V :=
  (isPiecewiseAffineOn_coe_projIcc hab).comp hf (mapsTo_univ _ _)

/-- Pointwise binary minimum `z ↦ min (f z) (g z)` of two real-valued maps piecewise linear on
`s`. -/
theorem IsPLOn.inf {f g : E → ℝ} {s : Set E} (hf : IsPLOn f s) (hg : IsPLOn g s) :
    IsPLOn (fun z ↦ min (f z) (g z)) s :=
  (isPLOn_min_prod univ).comp (hf.prodMk hg) (mapsTo_univ _ _)

/-- Point-free lattice infimum `f ⊓ g` of two real-valued maps piecewise linear on `s`. -/
theorem IsPLOn.inf' {f g : E → ℝ} {s : Set E} (hf : IsPLOn f s) (hg : IsPLOn g s) :
    IsPLOn (f ⊓ g) s :=
  (hf.inf hg).congr fun _ _ ↦ rfl

/-- Pointwise binary maximum `z ↦ max (f z) (g z)` of two real-valued maps piecewise linear on
`s`. -/
theorem IsPLOn.sup {f g : E → ℝ} {s : Set E} (hf : IsPLOn f s) (hg : IsPLOn g s) :
    IsPLOn (fun z ↦ max (f z) (g z)) s :=
  (isPLOn_max_prod univ).comp (hf.prodMk hg) (mapsTo_univ _ _)

/-- Point-free lattice supremum `f ⊔ g` of two real-valued maps piecewise linear on `s`. -/
theorem IsPLOn.sup' {f g : E → ℝ} {s : Set E} (hf : IsPLOn f s) (hg : IsPLOn g s) :
    IsPLOn (f ⊔ g) s :=
  (hf.sup hg).congr fun _ _ ↦ rfl

/-- Pointwise absolute value `z ↦ |f z|` of a real-valued map piecewise linear on `s`. -/
theorem IsPLOn.abs {f : E → ℝ} {s : Set E} (hf : IsPLOn f s) :
    IsPLOn (fun z ↦ |f z|) s :=
  (isPLOn_abs univ).comp hf (mapsTo_univ _ _)

/-- Pointwise positive part `z ↦ max (f z) 0` of a real-valued map piecewise linear on `s`. -/
theorem IsPLOn.posPart {f : E → ℝ} {s : Set E} (hf : IsPLOn f s) :
    IsPLOn (fun z ↦ max (f z) 0) s :=
  (isPLOn_posPart univ).comp hf (mapsTo_univ _ _)

/-- Pointwise positive part `z ↦ (f z)⁺` of a real-valued map piecewise linear on `s`. -/
theorem IsPLOn.posPart' {f : E → ℝ} {s : Set E} (hf : IsPLOn f s) :
    IsPLOn (fun z ↦ (f z)⁺) s :=
  hf.posPart.congr fun z _ ↦ (posPart_def (f z)).symm

/-- Pointwise negative part `z ↦ max (-f z) 0` of a real-valued map piecewise linear on `s`. -/
theorem IsPLOn.negPart {f : E → ℝ} {s : Set E} (hf : IsPLOn f s) :
    IsPLOn (fun z ↦ max (-f z) 0) s :=
  (isPLOn_negPart univ).comp hf (mapsTo_univ _ _)

/-- Pointwise negative part `z ↦ (f z)⁻` of a real-valued map piecewise linear on `s`. -/
theorem IsPLOn.negPart' {f : E → ℝ} {s : Set E} (hf : IsPLOn f s) :
    IsPLOn (fun z ↦ (f z)⁻) s :=
  hf.negPart.congr fun z _ ↦ (negPart_def (f z)).symm

/-- Pointwise clamping `z ↦ max a (min b (f z))` of a real-valued map piecewise linear on `s`. -/
theorem IsPLOn.clamp {f : E → ℝ} {s : Set E} (hf : IsPLOn f s) (a b : ℝ) :
    IsPLOn (fun z ↦ max a (min b (f z))) s :=
  (isPLOn_clamp a b univ).comp hf (mapsTo_univ _ _)

/-- Pointwise closed-interval projection `z ↦ (Set.projIcc a b hab (f z) : ℝ)` of a real-valued
map piecewise linear on `s`. -/
theorem IsPLOn.coe_projIcc {f : E → ℝ} {s : Set E} (hf : IsPLOn f s) {a b : ℝ} (hab : a ≤ b) :
    IsPLOn (fun z ↦ (Set.projIcc a b hab (f z) : ℝ)) s :=
  (isPLOn_coe_projIcc hab univ).comp hf (mapsTo_univ _ _)

/-- Pointwise binary minimum `z ↦ min (f z) (g z)` of two real-valued germs piecewise linear within
`s` at `x`. -/
theorem IsPLWithinAt.inf {f g : E → ℝ} {s : Set E} {x : E}
    (hf : IsPLWithinAt f s x) (hg : IsPLWithinAt g s x) :
    IsPLWithinAt (fun z ↦ min (f z) (g z)) s x :=
  IsPLWithinAt.comp (f := fun z ↦ (f z, g z))
    ((isPLOn_min_prod univ).isPLWithinAt (mem_univ (f x, g x)))
    (hf.prodMk hg) (mapsTo_univ _ _)

/-- Point-free lattice infimum `f ⊓ g` of two real-valued germs piecewise linear within `s` at
`x`. -/
theorem IsPLWithinAt.inf' {f g : E → ℝ} {s : Set E} {x : E}
    (hf : IsPLWithinAt f s x) (hg : IsPLWithinAt g s x) :
    IsPLWithinAt (f ⊓ g) s x :=
  (hf.inf hg).congr (fun _ _ ↦ rfl) rfl

/-- Pointwise binary maximum `z ↦ max (f z) (g z)` of two real-valued germs piecewise linear within
`s` at `x`. -/
theorem IsPLWithinAt.sup {f g : E → ℝ} {s : Set E} {x : E}
    (hf : IsPLWithinAt f s x) (hg : IsPLWithinAt g s x) :
    IsPLWithinAt (fun z ↦ max (f z) (g z)) s x :=
  IsPLWithinAt.comp (f := fun z ↦ (f z, g z))
    ((isPLOn_max_prod univ).isPLWithinAt (mem_univ (f x, g x)))
    (hf.prodMk hg) (mapsTo_univ _ _)

/-- Point-free lattice supremum `f ⊔ g` of two real-valued germs piecewise linear within `s` at
`x`. -/
theorem IsPLWithinAt.sup' {f g : E → ℝ} {s : Set E} {x : E}
    (hf : IsPLWithinAt f s x) (hg : IsPLWithinAt g s x) :
    IsPLWithinAt (f ⊔ g) s x :=
  (hf.sup hg).congr (fun _ _ ↦ rfl) rfl

/-- Pointwise absolute value `z ↦ |f z|` of a real-valued germ piecewise linear within `s` at
`x`. -/
theorem IsPLWithinAt.abs {f : E → ℝ} {s : Set E} {x : E} (hf : IsPLWithinAt f s x) :
    IsPLWithinAt (fun z ↦ |f z|) s x :=
  ((isPLOn_abs univ).isPLWithinAt (mem_univ (f x))).comp hf (mapsTo_univ _ _)

/-- Pointwise positive part `z ↦ max (f z) 0` of a real-valued germ piecewise linear within `s` at
`x`. -/
theorem IsPLWithinAt.posPart {f : E → ℝ} {s : Set E} {x : E} (hf : IsPLWithinAt f s x) :
    IsPLWithinAt (fun z ↦ max (f z) 0) s x :=
  ((isPLOn_posPart univ).isPLWithinAt (mem_univ (f x))).comp hf (mapsTo_univ _ _)

/-- Pointwise positive part `z ↦ (f z)⁺` of a real-valued germ piecewise linear within `s` at
`x`. -/
theorem IsPLWithinAt.posPart' {f : E → ℝ} {s : Set E} {x : E} (hf : IsPLWithinAt f s x) :
    IsPLWithinAt (fun z ↦ (f z)⁺) s x :=
  hf.posPart.congr (fun z _ ↦ (posPart_def (f z)).symm) (posPart_def (f x)).symm

/-- Pointwise negative part `z ↦ max (-f z) 0` of a real-valued germ piecewise linear within `s` at
`x`. -/
theorem IsPLWithinAt.negPart {f : E → ℝ} {s : Set E} {x : E} (hf : IsPLWithinAt f s x) :
    IsPLWithinAt (fun z ↦ max (-f z) 0) s x :=
  ((isPLOn_negPart univ).isPLWithinAt (mem_univ (f x))).comp hf (mapsTo_univ _ _)

/-- Pointwise negative part `z ↦ (f z)⁻` of a real-valued germ piecewise linear within `s` at
`x`. -/
theorem IsPLWithinAt.negPart' {f : E → ℝ} {s : Set E} {x : E} (hf : IsPLWithinAt f s x) :
    IsPLWithinAt (fun z ↦ (f z)⁻) s x :=
  hf.negPart.congr (fun z _ ↦ (negPart_def (f z)).symm) (negPart_def (f x)).symm

/-- Pointwise clamping `z ↦ max a (min b (f z))` of a real-valued germ piecewise linear within `s`
at `x`. -/
theorem IsPLWithinAt.clamp {f : E → ℝ} {s : Set E} {x : E} (hf : IsPLWithinAt f s x) (a b : ℝ) :
    IsPLWithinAt (fun z ↦ max a (min b (f z))) s x :=
  ((isPLOn_clamp a b univ).isPLWithinAt (mem_univ (f x))).comp hf (mapsTo_univ _ _)

/-- Pointwise closed-interval projection `z ↦ (Set.projIcc a b hab (f z) : ℝ)` of a real-valued
germ piecewise linear within `s` at `x`. -/
theorem IsPLWithinAt.coe_projIcc {f : E → ℝ} {s : Set E} {x : E} (hf : IsPLWithinAt f s x)
    {a b : ℝ} (hab : a ≤ b) :
    IsPLWithinAt (fun z ↦ (Set.projIcc a b hab (f z) : ℝ)) s x :=
  ((isPLOn_coe_projIcc hab univ).isPLWithinAt (mem_univ (f x))).comp hf (mapsTo_univ _ _)

end PointwiseLatticeClosure

section FinsetLatticeClosure

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

private theorem attach_inf'_eq {ι : Type*} (I : Finset ι) (hI : I.Nonempty) (g : ι → ℝ) :
    I.attach.inf' hI.attach (fun j ↦ g j.val) = I.inf' hI g :=
  le_antisymm
    (I.le_inf' hI _ fun i hi ↦ I.attach.inf'_le (fun j ↦ g j.val) (Finset.mem_attach I ⟨i, hi⟩))
    (I.attach.le_inf' hI.attach _ fun j _ ↦ I.inf'_le g j.property)

private theorem attach_sup'_eq {ι : Type*} (I : Finset ι) (hI : I.Nonempty) (g : ι → ℝ) :
    I.attach.sup' hI.attach (fun j ↦ g j.val) = I.sup' hI g :=
  le_antisymm
    (I.attach.sup'_le hI.attach _ fun j _ ↦ I.le_sup' g j.property)
    (I.sup'_le hI _ fun i hi ↦ I.attach.le_sup' (fun j ↦ g j.val) (Finset.mem_attach I ⟨i, hi⟩))

/-- Pointwise infimum `z ↦ I.inf' hI (fun i ↦ f i z)` of a nonempty finite family of real-valued
maps each piecewise affine on `V`. -/
theorem IsPiecewiseAffineOn.finsetInf' {ι : Type*} {I : Finset ι} (hI : I.Nonempty)
    {f : ι → E → ℝ} {V : Set E} (hf : ∀ i ∈ I, IsPiecewiseAffineOn (f i) V) :
    IsPiecewiseAffineOn (fun z ↦ I.inf' hI fun i ↦ f i z) V := by
  let ev : I → ((I → ℝ) →ᴬ[ℝ] ℝ) := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) j).toContinuousAffineMap
  have hmin : IsPiecewiseAffineOn (fun w : I → ℝ ↦ I.attach.inf' hI.attach fun j ↦ ev j w) univ :=
    I.attach.isPiecewiseAffineOn_infAffine hI.attach ev
  have hΦ : IsPiecewiseAffineOn (fun z (j : I) ↦ f j.val z) V :=
    isPiecewiseAffineOn_pi_iff.mpr fun j ↦ hf j.val j.property
  exact (hmin.comp hΦ (mapsTo_univ _ _)).congr fun z _ ↦
    (attach_inf'_eq I hI (fun i ↦ f i z)).symm

/-- Pointwise supremum `z ↦ I.sup' hI (fun i ↦ f i z)` of a nonempty finite family of real-valued
maps each piecewise affine on `V`. -/
theorem IsPiecewiseAffineOn.finsetSup' {ι : Type*} {I : Finset ι} (hI : I.Nonempty)
    {f : ι → E → ℝ} {V : Set E} (hf : ∀ i ∈ I, IsPiecewiseAffineOn (f i) V) :
    IsPiecewiseAffineOn (fun z ↦ I.sup' hI fun i ↦ f i z) V := by
  let ev : I → ((I → ℝ) →ᴬ[ℝ] ℝ) := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) j).toContinuousAffineMap
  have hmax : IsPiecewiseAffineOn (fun w : I → ℝ ↦ I.attach.sup' hI.attach fun j ↦ ev j w) univ :=
    I.attach.isPiecewiseAffineOn_supAffine hI.attach ev
  have hΦ : IsPiecewiseAffineOn (fun z (j : I) ↦ f j.val z) V :=
    isPiecewiseAffineOn_pi_iff.mpr fun j ↦ hf j.val j.property
  exact (hmax.comp hΦ (mapsTo_univ _ _)).congr fun z _ ↦
    (attach_sup'_eq I hI (fun i ↦ f i z)).symm

/-- Pointwise infimum `z ↦ I.inf' hI (fun i ↦ f i z)` of a nonempty finite family of real-valued
maps each piecewise linear on `s`. -/
theorem IsPLOn.finsetInf' {ι : Type*} {I : Finset ι} (hI : I.Nonempty)
    {f : ι → E → ℝ} {s : Set E} (hf : ∀ i ∈ I, IsPLOn (f i) s) :
    IsPLOn (fun z ↦ I.inf' hI fun i ↦ f i z) s := by
  let ev : I → ((I → ℝ) →ᴬ[ℝ] ℝ) := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) j).toContinuousAffineMap
  have hmin : IsPLOn (fun w : I → ℝ ↦ I.attach.inf' hI.attach fun j ↦ ev j w) univ :=
    (I.attach.isPiecewiseAffineOn_infAffine hI.attach ev).isPLOn
  have hΦ : IsPLOn (fun z (j : I) ↦ f j.val z) s :=
    isPLOn_pi_iff.mpr fun j ↦ hf j.val j.property
  exact (hmin.comp hΦ (mapsTo_univ _ _)).congr fun z _ ↦
    (attach_inf'_eq I hI (fun i ↦ f i z)).symm

/-- Pointwise supremum `z ↦ I.sup' hI (fun i ↦ f i z)` of a nonempty finite family of real-valued
maps each piecewise linear on `s`. -/
theorem IsPLOn.finsetSup' {ι : Type*} {I : Finset ι} (hI : I.Nonempty)
    {f : ι → E → ℝ} {s : Set E} (hf : ∀ i ∈ I, IsPLOn (f i) s) :
    IsPLOn (fun z ↦ I.sup' hI fun i ↦ f i z) s := by
  let ev : I → ((I → ℝ) →ᴬ[ℝ] ℝ) := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) j).toContinuousAffineMap
  have hmax : IsPLOn (fun w : I → ℝ ↦ I.attach.sup' hI.attach fun j ↦ ev j w) univ :=
    I.attach.isPLOn_supAffine hI.attach ev univ
  have hΦ : IsPLOn (fun z (j : I) ↦ f j.val z) s :=
    isPLOn_pi_iff.mpr fun j ↦ hf j.val j.property
  exact (hmax.comp hΦ (mapsTo_univ _ _)).congr fun z _ ↦
    (attach_sup'_eq I hI (fun i ↦ f i z)).symm

/-- Pointwise infimum `z ↦ I.inf' hI (fun i ↦ f i z)` of a nonempty finite family of real-valued
germs each piecewise linear within `s` at `x`. -/
theorem IsPLWithinAt.finsetInf' {ι : Type*} {I : Finset ι} (hI : I.Nonempty)
    {f : ι → E → ℝ} {s : Set E} {x : E} (hf : ∀ i ∈ I, IsPLWithinAt (f i) s x) :
    IsPLWithinAt (fun z ↦ I.inf' hI fun i ↦ f i z) s x := by
  let ev : I → ((I → ℝ) →ᴬ[ℝ] ℝ) := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) j).toContinuousAffineMap
  let Φ : E → (I → ℝ) := fun z j ↦ f j.val z
  have hmin : IsPLWithinAt (fun w : I → ℝ ↦ I.attach.inf' hI.attach fun j ↦ ev j w) univ (Φ x) :=
    (I.attach.isPiecewiseAffineOn_infAffine hI.attach ev).isPLOn.isPLWithinAt (mem_univ _)
  have hΦ : IsPLWithinAt Φ s x := isPLWithinAt_pi_iff.mpr fun j ↦ hf j.val j.property
  exact (hmin.comp hΦ (mapsTo_univ _ _)).congr
    (fun z _ ↦ (attach_inf'_eq I hI (fun i ↦ f i z)).symm)
    (attach_inf'_eq I hI (fun i ↦ f i x)).symm

/-- Pointwise supremum `z ↦ I.sup' hI (fun i ↦ f i z)` of a nonempty finite family of real-valued
germs each piecewise linear within `s` at `x`. -/
theorem IsPLWithinAt.finsetSup' {ι : Type*} {I : Finset ι} (hI : I.Nonempty)
    {f : ι → E → ℝ} {s : Set E} {x : E} (hf : ∀ i ∈ I, IsPLWithinAt (f i) s x) :
    IsPLWithinAt (fun z ↦ I.sup' hI fun i ↦ f i z) s x := by
  let ev : I → ((I → ℝ) →ᴬ[ℝ] ℝ) := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) j).toContinuousAffineMap
  let Φ : E → (I → ℝ) := fun z j ↦ f j.val z
  have hmax : IsPLWithinAt (fun w : I → ℝ ↦ I.attach.sup' hI.attach fun j ↦ ev j w) univ (Φ x) :=
    (I.attach.isPLOn_supAffine hI.attach ev univ).isPLWithinAt (mem_univ _)
  have hΦ : IsPLWithinAt Φ s x := isPLWithinAt_pi_iff.mpr fun j ↦ hf j.val j.property
  exact (hmax.comp hΦ (mapsTo_univ _ _)).congr
    (fun z _ ↦ (attach_sup'_eq I hI (fun i ↦ f i z)).symm)
    (attach_sup'_eq I hI (fun i ↦ f i x)).symm

end FinsetLatticeClosure

section Witnesses

/-- The `ℓ^∞` norm `p ↦ max |p.1| |p.2|` on `ℝ × ℝ` is globally piecewise affine on `Set.univ`. -/
theorem isPiecewiseAffineOn_max_abs_prod_univ :
    IsPiecewiseAffineOn (fun p : ℝ × ℝ ↦ max |p.1| |p.2|) Set.univ :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).isPiecewiseAffineOn univ).abs.sup
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).isPiecewiseAffineOn univ).abs

/-- The `ℓ^∞` norm `p ↦ max |p.1| |p.2|` on `ℝ × ℝ` agrees with no continuous affine functional
`(ℝ × ℝ) →ᴬ[ℝ] ℝ`. -/
theorem not_exists_continuousAffineMap_eq_max_abs_prod :
    ¬ ∃ A : (ℝ × ℝ) →ᴬ[ℝ] ℝ, ∀ p : ℝ × ℝ, max |p.1| |p.2| = A p := by
  refine not_exists_continuousAffineMap_eq (x := ((1 : ℝ), (0 : ℝ))) (y := ((-1 : ℝ), (0 : ℝ))) ?_
  have hmid : (2⁻¹ : ℝ) • ((1 : ℝ), (0 : ℝ)) + (2⁻¹ : ℝ) • ((-1 : ℝ), (0 : ℝ)) = (0, 0) := by
    ext <;> norm_num
  rw [hmid]
  norm_num

/-- Non-vacuity witness on `ℝ × ℝ`: the `ℓ^∞` norm `p ↦ max |p.1| |p.2|` is globally piecewise
affine on `Set.univ` yet agrees with no continuous affine functional on `ℝ × ℝ`. -/
theorem exists_isPiecewiseAffineOn_max_abs_prod_not_affine :
    Nontrivial (ℝ × ℝ) ∧
      ∃ f : ℝ × ℝ → ℝ, (∀ p, f p = max |p.1| |p.2|) ∧
        IsPiecewiseAffineOn f Set.univ ∧ ¬ ∃ A : (ℝ × ℝ) →ᴬ[ℝ] ℝ, ∀ p, f p = A p :=
  ⟨inferInstance, fun p ↦ max |p.1| |p.2|, fun _ ↦ rfl,
    isPiecewiseAffineOn_max_abs_prod_univ, not_exists_continuousAffineMap_eq_max_abs_prod⟩

/-- For `a ≤ b` in `ℝ`, the coerced clamping projection `u ↦ (Set.projIcc a b hab u : ℝ)` agrees
with a continuous affine functional on `ℝ` if and only if `a = b`. -/
theorem exists_continuousAffineMap_eq_coe_projIcc_iff {a b : ℝ} (hab : a ≤ b) :
    (∃ A : ℝ →ᴬ[ℝ] ℝ, ∀ u : ℝ, (Set.projIcc a b hab u : ℝ) = A u) ↔ a = b := by
  refine ⟨fun hA ↦ by_contra fun hne ↦ ?_, ?_⟩
  · have hlt : a < b := lt_of_le_of_ne hab hne
    refine not_exists_continuousAffineMap_eq (h := fun u : ℝ ↦ (Set.projIcc a b hab u : ℝ))
      (x := a) (y := 2 * b - a) ?_ hA
    have hmid : (2⁻¹ : ℝ) • a + (2⁻¹ : ℝ) • (2 * b - a) = b := by
      rw [smul_eq_mul, smul_eq_mul]
      ring
    have hy : (Set.projIcc a b hab (2 * b - a) : ℝ) = b :=
      congrArg Subtype.val (Set.projIcc_of_right_le hab (by linarith))
    rw [hmid, hy]
    simp only [Set.projIcc_right, Set.projIcc_left, smul_eq_mul]
    linarith
  · rintro rfl
    refine ⟨ContinuousAffineMap.const ℝ ℝ a, fun u ↦ ?_⟩
    exact le_antisymm (Set.projIcc a a hab u).property.2 (Set.projIcc a a hab u).property.1

/-- Countable family of continuous affine tangent functionals on `ℝ` indexed by `ℕ`, given by `0`
at `0` and the tangent line `x ↦ 2 * 2⁻ᵏ * x - (2⁻ᵏ)²` to `x ↦ x²` at `2⁻ᵏ` for `k + 1`. -/
noncomputable def dyadicTangentAffine : ℕ → (ℝ →ᴬ[ℝ] ℝ)
  | 0 => 0
  | k + 1 =>
    (2 * (2⁻¹ : ℝ) ^ k) • ContinuousAffineMap.id ℝ ℝ -
      ContinuousAffineMap.const ℝ ℝ (((2⁻¹ : ℝ) ^ k) ^ 2)

/-- Definitional expansion of `TauCeti.dyadicTangentAffine`. -/
theorem dyadicTangentAffine_def (m : ℕ) :
    dyadicTangentAffine m =
      match m with
      | 0 => 0
      | k + 1 =>
        (2 * (2⁻¹ : ℝ) ^ k) • ContinuousAffineMap.id ℝ ℝ -
          ContinuousAffineMap.const ℝ ℝ (((2⁻¹ : ℝ) ^ k) ^ 2) := by
  cases m <;> rfl

/-- The zeroth affine functional `dyadicTangentAffine 0` vanishes identically. -/
@[simp, grind =]
theorem dyadicTangentAffine_zero (x : ℝ) : dyadicTangentAffine 0 x = 0 := by
  rfl

/-- Pointwise evaluation formula for `dyadicTangentAffine (k + 1)` at `x : ℝ`. -/
@[simp, grind =]
theorem dyadicTangentAffine_succ (k : ℕ) (x : ℝ) :
    dyadicTangentAffine (k + 1) x = 2 * (2⁻¹ : ℝ) ^ k * x - ((2⁻¹ : ℝ) ^ k) ^ 2 := by
  rfl

private theorem dyadicTangentAffine_le_sq (m : ℕ) (x : ℝ) :
    dyadicTangentAffine m x ≤ x ^ 2 := by
  cases m with
  | zero => exact sq_nonneg x
  | succ k =>
    rw [dyadicTangentAffine_succ]
    nlinarith [sq_nonneg (x - (2⁻¹ : ℝ) ^ k)]

/-- At every `x : ℝ`, the countable family `{dyadicTangentAffine m x | m : ℕ}` is bounded above by
`x ^ 2`. -/
theorem bddAbove_range_dyadicTangentAffine (x : ℝ) :
    BddAbove (Set.range fun m : ℕ ↦ dyadicTangentAffine m x) :=
  ⟨x ^ 2, by rintro _ ⟨m, rfl⟩; exact dyadicTangentAffine_le_sq m x⟩

private theorem sSup_dyadicTangentAffine_zero :
    sSup (Set.range fun m : ℕ ↦ dyadicTangentAffine m 0) = 0 :=
  le_antisymm
    (csSup_le (range_nonempty _) (by
      rintro _ ⟨m, rfl⟩
      simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
        dyadicTangentAffine_le_sq m 0))
    (le_csSup (bddAbove_range_dyadicTangentAffine 0) ⟨0, dyadicTangentAffine_zero 0⟩)

private theorem sSup_dyadicTangentAffine_two_inv_pow (k : ℕ) :
    sSup (Set.range fun m : ℕ ↦ dyadicTangentAffine m ((2⁻¹ : ℝ) ^ k)) =
      ((2⁻¹ : ℝ) ^ k) ^ 2 :=
  le_antisymm
    (csSup_le (range_nonempty _) (by rintro _ ⟨m, rfl⟩; exact dyadicTangentAffine_le_sq m _))
    (le_csSup (bddAbove_range_dyadicTangentAffine _) ⟨k + 1, by
      dsimp only
      rw [dyadicTangentAffine_succ]
      ring⟩)

/-- The pointwise countable supremum `x ↦ sSup {dyadicTangentAffine m x | m : ℕ}` of bounded
continuous affine functionals is not piecewise linear within `ℝ` at `0`. -/
theorem not_isPLWithinAt_sSup_dyadicTangentAffine_zero :
    ¬ IsPLWithinAt (fun x : ℝ ↦ sSup (Set.range fun m : ℕ ↦ dyadicTangentAffine m x)) univ 0 := by
  intro h
  obtain ⟨V, hV, hPA⟩ := isPLWithinAt_univ.mp h
  obtain ⟨ε, hε, _, B, _, hB⟩ := hPA.isPLOn.exists_eqOn_Icc hV
  obtain ⟨k, hk⟩ := exists_nat_gt ε⁻¹
  have hk2 : ε⁻¹ < (2 : ℝ) ^ k := hk.trans (by exact_mod_cast k.lt_two_pow_self)
  have hu_lt : (2⁻¹ : ℝ) ^ k < ε := by
    rw [inv_pow]
    exact (inv_lt_comm₀ hε (by positivity)).mp hk2
  set u : ℝ := (2⁻¹ : ℝ) ^ k
  have hu_pos : 0 < u := by positivity
  have h0 : B 0 = 0 :=
    (hB ⟨le_rfl, by linarith⟩).symm.trans sSup_dyadicTangentAffine_zero
  have h1 : B u = u ^ 2 :=
    (hB ⟨hu_pos.le, by linarith⟩).symm.trans (sSup_dyadicTangentAffine_two_inv_pow k)
  have hline : AffineMap.lineMap (0 : ℝ) u (2⁻¹ : ℝ) = (2⁻¹ : ℝ) ^ (k + 1) := by
    rw [AffineMap.lineMap_apply_ring, pow_succ']
    ring
  have hpow : ((2⁻¹ : ℝ) ^ (k + 1)) ^ 2 = u ^ 2 / 4 := by
    dsimp only [u]
    rw [pow_succ']
    ring
  have hmid : B (AffineMap.lineMap (0 : ℝ) u (2⁻¹ : ℝ)) = u ^ 2 / 4 := by
    have hBm : B ((2⁻¹ : ℝ) ^ (k + 1)) =
        sSup (Set.range fun m : ℕ ↦ dyadicTangentAffine m ((2⁻¹ : ℝ) ^ (k + 1))) := by
      refine (hB ?_).symm
      rw [← hline, AffineMap.lineMap_apply_ring]
      exact ⟨by linarith, by linarith⟩
    rw [hline, hBm, sSup_dyadicTangentAffine_two_inv_pow (k + 1), hpow]
  rw [ContinuousAffineMap.apply_lineMap, h0, h1, AffineMap.lineMap_apply_ring] at hmid
  have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu_pos
  linarith

/-- The pointwise countable supremum `x ↦ sSup {dyadicTangentAffine m x | m : ℕ}` is not piecewise
linear on `ℝ`, demonstrating that finiteness of the index set in finite affine/PL suprema cannot be
relaxed even for pointwise-bounded countable families. -/
theorem not_isPLOn_sSup_dyadicTangentAffine_univ :
    ¬ IsPLOn (fun x : ℝ ↦ sSup (Set.range fun m : ℕ ↦ dyadicTangentAffine m x)) univ :=
  fun h ↦ not_isPLWithinAt_sSup_dyadicTangentAffine_zero (h.isPLWithinAt (mem_univ 0))

/-- Sharpness witness for finiteness: there exists a countable family `A : ℕ → (ℝ →ᴬ[ℝ] ℝ)` of
continuous affine functionals whose values at every `x : ℝ` are nonempty and bounded above, yet
whose pointwise supremum is neither piecewise affine on `ℝ`, nor piecewise linear on `ℝ`, nor
piecewise linear within `ℝ` at `0`. -/
theorem exists_countable_affine_sSup_not_isPLOn :
    ∃ A : ℕ → (ℝ →ᴬ[ℝ] ℝ),
      (∀ x : ℝ, (Set.range fun m : ℕ ↦ A m x).Nonempty ∧
        BddAbove (Set.range fun m : ℕ ↦ A m x)) ∧
      ¬ IsPiecewiseAffineOn (fun x : ℝ ↦ sSup (Set.range fun m : ℕ ↦ A m x)) univ ∧
      ¬ IsPLOn (fun x : ℝ ↦ sSup (Set.range fun m : ℕ ↦ A m x)) univ ∧
      ¬ IsPLWithinAt (fun x : ℝ ↦ sSup (Set.range fun m : ℕ ↦ A m x)) univ 0 :=
  ⟨dyadicTangentAffine, fun x ↦ ⟨range_nonempty _, bddAbove_range_dyadicTangentAffine x⟩,
    fun h ↦ not_isPLOn_sSup_dyadicTangentAffine_univ h.isPLOn,
    not_isPLOn_sSup_dyadicTangentAffine_univ,
    not_isPLWithinAt_sSup_dyadicTangentAffine_zero⟩

end Witnesses

end TauCeti
