/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Grid.ThreeColoringHeight

/-!
# Height Lifts of Proper $\mathrm{Fin}\,3$-Colorings of Rectangular Grids

`Combinatorics.Grid.ThreeColoringHeight` lifts proper $\mathbb{Z}/3\mathbb{Z}$-colorings of
`Combinatorics.Grid.rectGridGraph` $m$ $n$ up to a cyclic shift of colors to origin-normalized
height functions `Combinatorics.Grid.RectGridHeightFn`. Glauber dynamics
(`ProbabilityTheory.glauberGridColoringMatrix`) runs on all proper $\mathrm{Fin}\,3$-colorings,
with no quotient by color shifts. This module gives the matching unquotiented lift: every proper
$\mathrm{Fin}\,3$-coloring $c$ has a graph height function `Combinatorics.Grid.IsHeightFn` $h$ with
$h(u) \equiv c(u) \pmod 3$, unique up to an additive constant in $3\mathbb{Z}$, so fixing the
corner value in $\{0, 1, 2\}$ gives a bijection. It also adds the parity and lattice facts for
height functions used by monotone couplings.

## Main definitions

- `Combinatorics.Grid.IsHeightLift`: height lifts of a proper $\mathrm{Fin}\,3$-coloring.
- `Combinatorics.Grid.heightLift`, `Combinatorics.Grid.isHeightLift_heightLift`: a height lift
  of every proper $\mathrm{Fin}\,3$-coloring, built from `Combinatorics.Grid.coloringToHeightFn`.
- `Combinatorics.Grid.heightColoring`, `Combinatorics.Grid.isHeightLift_heightColoring`: the proper
  $\mathrm{Fin}\,3$-coloring obtained by reducing a height function modulo $3$.
- `Combinatorics.Grid.gridColoringEquivHeight`: proper $\mathrm{Fin}\,3$-colorings of a nonempty
  grid are in bijection with height functions whose corner value lies in $\{0, 1, 2\}$.

## Main results

- `Combinatorics.Grid.eq_of_forall_adj_eq`: maps constant across every edge of a preconnected
  graph are constant.
- `Combinatorics.Grid.IsHeightFn.emod_two_sub_eq`, `Combinatorics.Grid.IsHeightFn.min`,
  `Combinatorics.Grid.IsHeightFn.max`: two height functions on a preconnected graph keep the
  parity of their difference everywhere, and for equal parity their pointwise minimum and maximum
  are again height functions.
- `Combinatorics.Grid.IsHeightLift.sub_eq_sub`, `Combinatorics.Grid.IsHeightLift.emod_three_sub`:
  two lifts of the same coloring differ by a constant in $3\mathbb{Z}$.

## References

- [GMP2004] L. A. Goldberg, R. Martin, M. Paterson, *Random sampling of 3-colourings in
  $\mathbb{Z}^2$*, Random Structures Algorithms **24** (2004), no. 3, 279–302,
  DOI `10.1002/rsa.20002`.
-/

public section

namespace Combinatorics.Grid

variable {m n : ℕ}

/-! ### 1. Height functions and lifts -/

section Defs

/-- A height lift of a proper $3$-coloring $c$: a height function $h$ with
$h(u) \equiv c(u) \pmod 3$ at every cell $u$. -/
@[expose]
def IsHeightLift (c : (rectGridGraph m n).Coloring (Fin 3)) (h : Fin m × Fin n → ℤ) : Prop :=
  IsHeightFn (rectGridGraph m n) h ∧ ∀ u, h u % 3 = ((c u : ℕ) : ℤ)

/-- Definitional unfolding of `Combinatorics.Grid.IsHeightLift`. -/
lemma isHeightLift_def (c : (rectGridGraph m n).Coloring (Fin 3)) (h : Fin m × Fin n → ℤ) :
    IsHeightLift c h ↔ IsHeightFn (rectGridGraph m n) h ∧ ∀ u, h u % 3 = ((c u : ℕ) : ℤ) := Iff.rfl

/-- A height lift is a height function. -/
lemma IsHeightLift.isHeightFn {c : (rectGridGraph m n).Coloring (Fin 3)}
    {h : Fin m × Fin n → ℤ} (hl : IsHeightLift c h) : IsHeightFn (rectGridGraph m n) h :=
  hl.left

/-- A height lift has the residues of the coloring. -/
lemma IsHeightLift.emod_three {c : (rectGridGraph m n).Coloring (Fin 3)}
    {h : Fin m × Fin n → ℤ} (hl : IsHeightLift c h) (u : Fin m × Fin n) :
    h u % 3 = ((c u : ℕ) : ℤ) :=
  hl.right u

end Defs

/-! ### 2. Connectivity, parity and lattice operations -/

section Connectivity

/-- A map that agrees across every edge of a preconnected graph is constant. -/
theorem eq_of_forall_adj_eq {V α : Type*} {G : SimpleGraph V} (hG : G.Preconnected)
    (f : V → α) (hf : ∀ u v, G.Adj u v → f u = f v) (u v : V) : f u = f v := by
  obtain ⟨p⟩ := hG u v
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (hf _ _ hadj).trans ih

section Graph

variable {V : Type*} {G : SimpleGraph V}

/-- Across an edge a height function changes by $+1$ or $-1$. -/
lemma IsHeightFn.sub_eq_one_or {h : V → ℤ} (hh : IsHeightFn G h) {u v : V} (hadj : G.Adj u v) :
    h u - h v = 1 ∨ h u - h v = -1 := by
  have h1 := isHeightFn_iff.mp hh hadj
  omega

/-- On a preconnected graph, two height functions keep the parity of their difference
everywhere. -/
theorem IsHeightFn.emod_two_sub_eq {h₁ h₂ : V → ℤ} (hh₁ : IsHeightFn G h₁)
    (hG : G.Preconnected) (hh₂ : IsHeightFn G h₂) (u v : V) :
    (h₁ u - h₂ u) % 2 = (h₁ v - h₂ v) % 2 := by
  refine eq_of_forall_adj_eq hG (fun w ↦ (h₁ w - h₂ w) % 2) (fun a b hadj ↦ ?_) u v
  rcases hh₁.sub_eq_one_or hadj with h1 | h1 <;> rcases hh₂.sub_eq_one_or hadj with h2 | h2 <;>
    omega

/-- The pointwise minimum of two height functions of the same parity class is a height
function. -/
theorem IsHeightFn.min {h₁ h₂ : V → ℤ} (hh₁ : IsHeightFn G h₁) (hh₂ : IsHeightFn G h₂)
    (hpar : ∀ u, (h₁ u - h₂ u) % 2 = 0) : IsHeightFn G fun u ↦ Min.min (h₁ u) (h₂ u) := by
  rw [isHeightFn_iff]
  intro u v hadj
  have hu := hpar u
  have hv := hpar v
  rcases hh₁.sub_eq_one_or hadj with h1 | h1 <;> rcases hh₂.sub_eq_one_or hadj with h2 | h2 <;>
    omega

/-- The pointwise maximum of two height functions of the same parity class is a height
function. -/
theorem IsHeightFn.max {h₁ h₂ : V → ℤ} (hh₁ : IsHeightFn G h₁) (hh₂ : IsHeightFn G h₂)
    (hpar : ∀ u, (h₁ u - h₂ u) % 2 = 0) : IsHeightFn G fun u ↦ Max.max (h₁ u) (h₂ u) := by
  rw [isHeightFn_iff]
  intro u v hadj
  have hu := hpar u
  have hv := hpar v
  rcases hh₁.sub_eq_one_or hadj with h1 | h1 <;> rcases hh₂.sub_eq_one_or hadj with h2 | h2 <;>
    omega

end Graph

end Connectivity

/-! ### 3. Lifting a proper $3$-coloring -/

section Lift

/-- The height lift of a proper $3$-coloring $c$: the origin-normalized lift
`Combinatorics.Grid.coloringToHeightFn` $c$, shifted by the color of the corner $(0, 0)$. -/
@[expose] def heightLift (c : (rectGridGraph m n).Coloring (Fin 3)) (u : Fin m × Fin n) : ℤ :=
  coloringToHeightFn c u + ((c (⟨0, u.1.pos⟩, ⟨0, u.2.pos⟩) : ℕ) : ℤ)

/-- Definitional unfolding of `Combinatorics.Grid.heightLift`. -/
lemma heightLift_def (c : (rectGridGraph m n).Coloring (Fin 3)) (u : Fin m × Fin n) :
    heightLift c u = coloringToHeightFn c u + ((c (⟨0, u.1.pos⟩, ⟨0, u.2.pos⟩) : ℕ) : ℤ) := rfl

/-- The lift is a height function. -/
theorem isHeightFn_heightLift (c : (rectGridGraph m n).Coloring (Fin 3)) :
    IsHeightFn (rectGridGraph m n) (heightLift c) := by
  rw [isHeightFn_iff]
  intro u v huv
  have h := isHeightFn_iff.mp (coloringToHeightFn c).isHeight huv
  rw [heightLift_def, heightLift_def]
  omega

/-- The lift is a height lift of $c$. -/
theorem isHeightLift_heightLift (c : (rectGridGraph m n).Coloring (Fin 3)) :
    IsHeightLift c (heightLift c) := by
  refine ⟨isHeightFn_heightLift c, fun u ↦ ?_⟩
  set c₀ := c (⟨0, u.1.pos⟩, ⟨0, u.2.pos⟩)
  have h := coloringToHeightFn_zmod_eq c u.1.pos u.2.pos u
  have h₁ : coloringToHeightFn c u % 3 = ((coloringToHeightFn c u : ZMod 3).val : ℤ) :=
    (ZMod.val_intCast _).symm
  rw [h] at h₁
  have h₂ : ((c u - c₀ : Fin 3) : ℕ) = (3 - c₀ + c u) % 3 := Fin.val_sub _ _
  change coloringToHeightFn c u % 3 = (((c u - c₀ : Fin 3) : ℕ) : ℤ) at h₁
  have hu := (c u).isLt
  have h₀ := c₀.isLt
  rw [heightLift_def]
  omega

end Lift

/-! ### 4. Uniqueness of lifts and reduction modulo $3$ -/

section Uniqueness

/-- Two lifts of the same coloring change by the same amount across every edge, so they differ
by a constant. -/
theorem IsHeightLift.sub_eq_sub {c : (rectGridGraph m n).Coloring (Fin 3)}
    {h₁ h₂ : Fin m × Fin n → ℤ} (hl₁ : IsHeightLift c h₁) (hl₂ : IsHeightLift c h₂)
    (u v : Fin m × Fin n) :
    h₁ u - h₂ u = h₁ v - h₂ v := by
  refine eq_of_forall_adj_eq (preconnected_rectGridGraph m n) (fun w ↦ h₁ w - h₂ w)
    (fun a b hadj ↦ ?_) u v
  have ha₁ := hl₁.emod_three a
  have ha₂ := hl₂.emod_three a
  have hb₁ := hl₁.emod_three b
  have hb₂ := hl₂.emod_three b
  rcases hl₁.isHeightFn.sub_eq_one_or hadj with h1 | h1 <;>
    rcases hl₂.isHeightFn.sub_eq_one_or hadj with h2 | h2 <;> omega

/-- Two lifts of the same coloring differ by a multiple of $3$. -/
theorem IsHeightLift.emod_three_sub {c : (rectGridGraph m n).Coloring (Fin 3)}
    {h₁ h₂ : Fin m × Fin n → ℤ} (hl₁ : IsHeightLift c h₁) (hl₂ : IsHeightLift c h₂)
    (u : Fin m × Fin n) :
    (h₁ u - h₂ u) % 3 = 0 := by
  have h1 := hl₁.emod_three u
  have h2 := hl₂.emod_three u
  omega

/-- The residue of an integer modulo $3$, as an element of $\mathrm{Fin}\,3$. -/
def residueThree (x : ℤ) : Fin 3 :=
  ⟨(x % 3).toNat, by omega⟩

/-- The residue `Combinatorics.Grid.residueThree` $x$, cast back to `ℤ`, is $x \bmod 3$. -/
@[simp, grind =]
lemma residueThree_coe (x : ℤ) : (((residueThree x : Fin 3) : ℕ) : ℤ) = x % 3 := by
  simp only [residueThree]
  omega

/-- The proper $3$-coloring obtained by reducing a height function modulo $3$. -/
@[expose] def heightColoring (h : Fin m × Fin n → ℤ) (hh : IsHeightFn (rectGridGraph m n) h) :
    (rectGridGraph m n).Coloring (Fin 3) :=
  SimpleGraph.Coloring.mk (fun u ↦ residueThree (h u)) fun {u v} hadj heq ↦ by
    have hc := congrArg (fun k : Fin 3 ↦ ((k : ℕ) : ℤ)) heq
    simp only [residueThree_coe] at hc
    rcases hh.sub_eq_one_or hadj with h1 | h1 <;> omega

/-- Pointwise evaluation of `Combinatorics.Grid.heightColoring`. -/
@[simp, grind =]
lemma heightColoring_apply (h : Fin m × Fin n → ℤ) (hh : IsHeightFn (rectGridGraph m n) h)
    (u : Fin m × Fin n) :
    heightColoring h hh u = residueThree (h u) := rfl

/-- A height function is a lift of its reduction modulo $3$. -/
theorem isHeightLift_heightColoring (h : Fin m × Fin n → ℤ)
    (hh : IsHeightFn (rectGridGraph m n) h) :
    IsHeightLift (heightColoring h hh) h :=
  ⟨hh, fun u ↦ by rw [heightColoring_apply, residueThree_coe]⟩

/-- A coloring is the reduction modulo $3$ of any of its lifts. -/
theorem IsHeightLift.heightColoring_eq {c : (rectGridGraph m n).Coloring (Fin 3)}
    {h : Fin m × Fin n → ℤ} (hl : IsHeightLift c h) :
    heightColoring h hl.isHeightFn = c := by
  ext u
  have hc := hl.emod_three u
  rw [heightColoring_apply]
  have hr := residueThree_coe (h u)
  omega

/-- Reducing the explicit lift of $c$ modulo $3$ recovers $c$. -/
@[simp]
theorem heightColoring_heightLift (c : (rectGridGraph m n).Coloring (Fin 3)) :
    heightColoring (heightLift c) (isHeightFn_heightLift c) = c :=
  (isHeightLift_heightLift c).heightColoring_eq

/-- Two neighbors of one cell have the same color if and only if they sit at the same height. -/
theorem IsHeightLift.eq_iff_of_adj {c : (rectGridGraph m n).Coloring (Fin 3)}
    {h : Fin m × Fin n → ℤ} (hl : IsHeightLift c h) {u w w' : Fin m × Fin n}
    (hw : (rectGridGraph m n).Adj u w) (hw' : (rectGridGraph m n).Adj u w') :
    c w = c w' ↔ h w = h w' := by
  rw [Fin.ext_iff, ← Nat.cast_inj (R := ℤ), ← hl.emod_three w, ← hl.emod_three w']
  rcases hl.isHeightFn.sub_eq_one_or hw with h1 | h1 <;>
    rcases hl.isHeightFn.sub_eq_one_or hw' with h2 | h2 <;> omega

end Uniqueness

/-! ### 5. Normalized heights -/

section Normalized

/-- The corner cell $(0, 0)$ of a nonempty grid. -/
@[expose] def gridCorner (hm : 0 < m) (hn : 0 < n) : Fin m × Fin n := (⟨0, hm⟩, ⟨0, hn⟩)

/-- Definitional unfolding of `Combinatorics.Grid.gridCorner`. -/
lemma gridCorner_def (hm : 0 < m) (hn : 0 < n) : gridCorner hm hn = (⟨0, hm⟩, ⟨0, hn⟩) := rfl

/-- The explicit lift takes the corner's color at the corner. -/
lemma heightLift_gridCorner (c : (rectGridGraph m n).Coloring (Fin 3)) (hm : 0 < m)
    (hn : 0 < n) :
    heightLift c (gridCorner hm hn) = ((c (gridCorner hm hn) : ℕ) : ℤ) := by
  rw [heightLift_def, gridCorner_def, (coloringToHeightFn c).origin_zero hm hn, zero_add]

/-- A lift whose corner value lies in $\{0, 1, 2\}$ is the explicit lift. -/
theorem IsHeightLift.eq_heightLift {c : (rectGridGraph m n).Coloring (Fin 3)}
    {h : Fin m × Fin n → ℤ} (hl : IsHeightLift c h) (hm : 0 < m) (hn : 0 < n)
    (h₀ : 0 ≤ h (gridCorner hm hn)) (h₃ : h (gridCorner hm hn) < 3) :
    h = heightLift c := by
  have hcorner := hl.emod_three (gridCorner hm hn)
  have hlift := heightLift_gridCorner c hm hn
  funext u
  have hsub := hl.sub_eq_sub (isHeightLift_heightLift c) u (gridCorner hm hn)
  omega

/-- Normalized height functions on the grid: height functions whose corner value lies in
$\{0, 1, 2\}$. -/
structure NormalizedGridHeight (hm : 0 < m) (hn : 0 < n) where
  /-- Underlying integer-valued function on grid cells. -/
  toFun : Fin m × Fin n → ℤ
  /-- Unit-step height condition along every edge of `Combinatorics.Grid.rectGridGraph`. -/
  isHeight' : IsHeightFn (rectGridGraph m n) toFun
  /-- The corner value is nonnegative. -/
  corner_nonneg' : 0 ≤ toFun (gridCorner hm hn)
  /-- The corner value is less than $3$. -/
  corner_lt_three' : toFun (gridCorner hm hn) < 3

/-- Function-like coercion from `Combinatorics.Grid.NormalizedGridHeight` to
$\mathrm{Fin}\,m \times \mathrm{Fin}\,n \to \mathbb{Z}$. -/
instance instDFunLikeNormalizedGridHeight (hm : 0 < m) (hn : 0 < n) :
    DFunLike (NormalizedGridHeight hm hn) (Fin m × Fin n) (fun _ ↦ ℤ) where
  coe := NormalizedGridHeight.toFun
  coe_injective f g h := by cases f; cases g; congr

namespace NormalizedGridHeight

variable {hm : 0 < m} {hn : 0 < n}

/-- Coercion of a `Combinatorics.Grid.NormalizedGridHeight` constructed via `mk` recovers the
underlying function. -/
@[simp, grind =] lemma coe_mk (f : Fin m × Fin n → ℤ) (hf : IsHeightFn (rectGridGraph m n) f)
    (h₀ : 0 ≤ f (gridCorner hm hn)) (h₃ : f (gridCorner hm hn) < 3) :
    ⇑(mk f hf h₀ h₃ : NormalizedGridHeight hm hn) = f := rfl

/-- The `toFun` projection equals the function coercion. -/
lemma toFun_eq_coe (h : NormalizedGridHeight hm hn) : h.toFun = ⇑h := rfl

/-- Pointwise extensionality for `Combinatorics.Grid.NormalizedGridHeight`. -/
@[ext] theorem ext {h₁ h₂ : NormalizedGridHeight hm hn} (H : ∀ v, h₁ v = h₂ v) : h₁ = h₂ :=
  DFunLike.ext h₁ h₂ H

/-- A normalized height function is a height function. -/
lemma isHeight (h : NormalizedGridHeight hm hn) : IsHeightFn (rectGridGraph m n) h :=
  h.isHeight'

/-- The corner value of a normalized height function is nonnegative. -/
lemma corner_nonneg (h : NormalizedGridHeight hm hn) : 0 ≤ h (gridCorner hm hn) :=
  h.corner_nonneg'

/-- The corner value of a normalized height function is less than $3$. -/
lemma corner_lt_three (h : NormalizedGridHeight hm hn) : h (gridCorner hm hn) < 3 :=
  h.corner_lt_three'

end NormalizedGridHeight

/-- Proper $3$-colorings of a nonempty grid are in bijection with normalized height functions:
lift with `Combinatorics.Grid.heightLift`, and reduce modulo $3$ with
`Combinatorics.Grid.heightColoring`. -/
@[expose] def gridColoringEquivHeight (hm : 0 < m) (hn : 0 < n) :
    (rectGridGraph m n).Coloring (Fin 3) ≃ NormalizedGridHeight hm hn where
  toFun c := ⟨heightLift c, isHeightFn_heightLift c, by
    have hb := (c (gridCorner hm hn)).isLt
    rw [heightLift_gridCorner]
    omega, by
    have hb := (c (gridCorner hm hn)).isLt
    rw [heightLift_gridCorner]
    omega⟩
  invFun h := heightColoring h h.isHeight
  left_inv c := heightColoring_heightLift c
  right_inv h := NormalizedGridHeight.ext fun u ↦ congrFun
    ((isHeightLift_heightColoring h h.isHeight).eq_heightLift hm hn
      h.corner_nonneg h.corner_lt_three).symm u

/-- The forward map of `Combinatorics.Grid.gridColoringEquivHeight` is the explicit lift. -/
@[simp]
lemma gridColoringEquivHeight_apply_coe (hm : 0 < m) (hn : 0 < n)
    (c : (rectGridGraph m n).Coloring (Fin 3)) :
    ⇑(gridColoringEquivHeight hm hn c) = heightLift c := rfl

/-- The inverse map of `Combinatorics.Grid.gridColoringEquivHeight` reduces modulo $3$. -/
@[simp]
lemma gridColoringEquivHeight_symm_apply (hm : 0 < m) (hn : 0 < n)
    (h : NormalizedGridHeight hm hn) :
    (gridColoringEquivHeight hm hn).symm h = heightColoring h h.isHeight := rfl

end Normalized

end Combinatorics.Grid
