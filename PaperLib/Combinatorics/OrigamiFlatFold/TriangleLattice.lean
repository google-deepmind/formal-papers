module

public import PaperLib.Combinatorics.OrigamiFlatFold.FaceFlip
public import PaperLib.Combinatorics.OrigamiFlatFold.SingleVertexBounds
public import PaperLib.Probability.MarkovChain.DirichletComparison
public import PaperLib.Probability.MarkovChain.FiniteMixing

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Triangle-Lattice Origami Crease Patterns and the Face-Flip Mixing Conjecture

Combinatorial and geometric model of the finite $m \times n$ triangle-lattice crease pattern
$T_{m,n}$ on a parallelogram domain tiled by $2 m n$ congruent equilateral triangles, together with
the canonical formulation of the Hull--Michelen--Yap $O(m n \log(m n))$ face-flip mixing conjecture
and unconditional base-case and sharpness theorems under standard Lean axioms.

## Main declarations

- `OrigamiFlatFold.TriLatticeCrease`, `OrigamiFlatFold.triLatticeCreaseEquivSum`,
  `OrigamiFlatFold.card_triLatticeCrease`: interior creases of $T_{m,n}$ (horizontal, slanted, and
  cell-diagonal segments) and exact crease count $(m - 1) n + m (n - 1) + m n$.
- `OrigamiFlatFold.triLatticeVertexMV`, `OrigamiFlatFold.IsLocallyValidTriLattice`,
  `OrigamiFlatFold.isFoldableFlatVertex_sixty_iff_satisfiesMaekawa`,
  `OrigamiFlatFold.triLatticeBaseMV`, `OrigamiFlatFold.isLocallyValidTriLattice_triLatticeBaseMV`,
  `OrigamiFlatFold.nonempty_isLocallyValidTriLattice`: cyclic degree-$6$ interior vertex MV view,
  local flat-foldability equivalence with Maekawa's condition at equal $60^\circ$ sector angles, and
  explicit valid striped configuration for every $(m, n)$.
- `OrigamiFlatFold.TriLatticeFace`, `OrigamiFlatFold.card_triLatticeFace`,
  `OrigamiFlatFold.triLatticeFaceBoundary`: the $2 m n$ equilateral-triangle faces and their
  interior boundary crease sets.
- `OrigamiFlatFold.card_isLocallyValidTriLattice_one_one`,
  `OrigamiFlatFold.mixingTime_triLattice_one_one`: exact state count $2$ and $1 / 4$-mixing time $1$
  on the $T_{1,1}$ rhombus crease pattern.
- `OrigamiFlatFold.TriangleLatticeMixingConjecture`,
  `OrigamiFlatFold.TriangleLatticeMixingConjecture.mixingTime_le_sq_faces`,
  `OrigamiFlatFold.not_exists_const_mixingTime_triLattice_without_two_le`: canonical open
  conjecture $t_{\mathrm{mix}}(T_{m,n}, 1/4) = O(m n \log(m n))$, conditional polynomial-in-faces
  bound across all $m, n \ge 1$, and base-threshold sharpness at $(m, n) = (1, 1)$.

## References

* Thomas C. Hull, Marcus Michelen, Corrine Yap, *On random locally flat-foldable origami*,
  arXiv:2502.04279 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace OrigamiFlatFold

open Finset Matrix ProbabilityTheory
open scoped BigOperators

/-! ### 1. Interior creases, degree-6 vertices, and local flat-foldability on $T_{m,n}$ -/

section CreasePattern

/-- An interior crease of the $m \times n$ triangle-lattice parallelogram crease pattern $T_{m,n}$:
- `horiz r c`: horizontal segment on interior row line `r + 1` in column `c`,
- `slant r c`: slanted segment parallel to the side boundary in strip `r` at column line `c + 1`,
- `diag r c`: diagonal segment splitting parallelogram cell `(r, c)` into two triangles. -/
inductive TriLatticeCrease (m n : ℕ) : Type
  | horiz (r : Fin (m - 1)) (c : Fin n)
  | slant (r : Fin m) (c : Fin (n - 1))
  | diag (r : Fin m) (c : Fin n)
  deriving DecidableEq, Repr

/-- Equivalence decomposing `TriLatticeCrease m n` into horizontal, slanted, and diagonal
creases. -/
def triLatticeCreaseEquivSum (m n : ℕ) :
    TriLatticeCrease m n ≃
      (Fin (m - 1) × Fin n) ⊕ (Fin m × Fin (n - 1)) ⊕ (Fin m × Fin n) where
  toFun
    | .horiz r c => .inl (r, c)
    | .slant r c => .inr (.inl (r, c))
    | .diag r c => .inr (.inr (r, c))
  invFun
    | .inl (r, c) => .horiz r c
    | .inr (.inl (r, c)) => .slant r c
    | .inr (.inr (r, c)) => .diag r c
  left_inv e := by cases e <;> rfl
  right_inv x := by rcases x with ⟨r, c⟩ | ⟨r, c⟩ | ⟨r, c⟩ <;> rfl

/-- Definitional unfolding of `OrigamiFlatFold.triLatticeCreaseEquivSum`. -/
lemma triLatticeCreaseEquivSum_def (m n : ℕ) :
    triLatticeCreaseEquivSum m n =
      { toFun := fun
          | .horiz r c => .inl (r, c)
          | .slant r c => .inr (.inl (r, c))
          | .diag r c => .inr (.inr (r, c))
        invFun := fun
          | .inl (r, c) => .horiz r c
          | .inr (.inl (r, c)) => .slant r c
          | .inr (.inr (r, c)) => .diag r c
        left_inv := fun e ↦ by cases e <;> rfl
        right_inv := fun x ↦ by rcases x with ⟨r, c⟩ | ⟨r, c⟩ | ⟨r, c⟩ <;> rfl } := rfl

/-- Finite type instance on `TriLatticeCrease m n`. -/
instance instFintypeTriLatticeCrease (m n : ℕ) : Fintype (TriLatticeCrease m n) :=
  Fintype.ofEquiv _ (triLatticeCreaseEquivSum m n).symm

/-- Exact number of interior creases `(m - 1) * n + m * (n - 1) + m * n` in $T_{m,n}$. -/
@[simp, grind =]
theorem card_triLatticeCrease (m n : ℕ) :
    Fintype.card (TriLatticeCrease m n) = (m - 1) * n + m * (n - 1) + m * n := by
  rw [Fintype.card_congr (triLatticeCreaseEquivSum m n)]
  simp [Nat.add_assoc]

/-- The six creases incident to interior degree-6 vertex `(r, c)` of $T_{m,n}$ in cyclic order. -/
def triLatticeVertexMV {m n : ℕ} (σ : MVAssignment (TriLatticeCrease m n))
    (r : Fin (m - 1)) (c : Fin (n - 1)) : MVAssignment (Fin (2 * 3))
  | ⟨0, _⟩ => σ (.horiz r ⟨c.val, by omega⟩)
  | ⟨1, _⟩ => σ (.diag ⟨r.val, by omega⟩ ⟨c.val, by omega⟩)
  | ⟨2, _⟩ => σ (.slant ⟨r.val, by omega⟩ c)
  | ⟨3, _⟩ => σ (.horiz r ⟨c.val + 1, by omega⟩)
  | ⟨4, _⟩ => σ (.diag ⟨r.val + 1, by omega⟩ ⟨c.val + 1, by omega⟩)
  | ⟨5, _⟩ => σ (.slant ⟨r.val + 1, by omega⟩ c)

/-- Definitional unfolding of `OrigamiFlatFold.triLatticeVertexMV`. -/
lemma triLatticeVertexMV_def {m n : ℕ} (σ : MVAssignment (TriLatticeCrease m n))
    (r : Fin (m - 1)) (c : Fin (n - 1)) :
    triLatticeVertexMV σ r c = fun
      | ⟨0, _⟩ => σ (.horiz r ⟨c.val, by omega⟩)
      | ⟨1, _⟩ => σ (.diag ⟨r.val, by omega⟩ ⟨c.val, by omega⟩)
      | ⟨2, _⟩ => σ (.slant ⟨r.val, by omega⟩ c)
      | ⟨3, _⟩ => σ (.horiz r ⟨c.val + 1, by omega⟩)
      | ⟨4, _⟩ => σ (.diag ⟨r.val + 1, by omega⟩ ⟨c.val + 1, by omega⟩)
      | ⟨5, _⟩ => σ (.slant ⟨r.val + 1, by omega⟩ c) := rfl

/-- At an interior degree-6 equilateral-triangle vertex with six equal $60^\circ$ sector angles,
geometric single-vertex flat-foldability is equivalent to Maekawa's condition $M - V = \pm 2$. -/
theorem isFoldableFlatVertex_sixty_iff_satisfiesMaekawa (v : MVAssignment (Fin (2 * 3))) :
    IsFoldableFlatVertex (by decide : 0 < 3) (fun _ : Fin (2 * 3) ↦ (60 : ℤ)) v ↔
      v.SatisfiesMaekawa :=
  isFoldableFlatVertex_const_iff_satisfiesMaekawa (by decide : 0 < 3) (by decide : (0 : ℤ) < 60) v

/-- Local flat-foldability predicate on $T_{m,n}$: every interior degree-6 vertex satisfies
Maekawa's condition (equivalently, geometric flat-foldability at six equal $60^\circ$ sectors). -/
def IsLocallyValidTriLattice (m n : ℕ) (σ : MVAssignment (TriLatticeCrease m n)) : Prop :=
  ∀ (r : Fin (m - 1)) (c : Fin (n - 1)), (triLatticeVertexMV σ r c).SatisfiesMaekawa

/-- Definitional unfolding of `OrigamiFlatFold.IsLocallyValidTriLattice`. -/
lemma isLocallyValidTriLattice_def (m n : ℕ) (σ : MVAssignment (TriLatticeCrease m n)) :
    IsLocallyValidTriLattice m n σ =
      ∀ (r : Fin (m - 1)) (c : Fin (n - 1)), (triLatticeVertexMV σ r c).SatisfiesMaekawa := rfl

/-- Logical characterization of `OrigamiFlatFold.IsLocallyValidTriLattice`. -/
@[simp, grind =]
lemma isLocallyValidTriLattice_iff (m n : ℕ) (σ : MVAssignment (TriLatticeCrease m n)) :
    IsLocallyValidTriLattice m n σ ↔
      ∀ (r : Fin (m - 1)) (c : Fin (n - 1)), (triLatticeVertexMV σ r c).SatisfiesMaekawa :=
  Iff.rfl

/-- Decidability of `OrigamiFlatFold.IsLocallyValidTriLattice`. -/
instance instDecidablePredIsLocallyValidTriLattice (m n : ℕ) :
    DecidablePred (IsLocallyValidTriLattice m n) :=
  fun _ ↦ inferInstanceAs (Decidable (∀ _ _, _))

/-- Canonical striped MV assignment on $T_{m,n}$ assigning `.mountain` to all horizontal creases
and `.valley` to all slanted and diagonal creases (`2` mountains and `4` valleys at every interior
vertex). -/
def triLatticeBaseMV (m n : ℕ) : MVAssignment (TriLatticeCrease m n)
  | .horiz _ _ => .mountain
  | .slant _ _ => .valley
  | .diag _ _ => .valley

/-- Definitional unfolding of `OrigamiFlatFold.triLatticeBaseMV`. -/
lemma triLatticeBaseMV_def (m n : ℕ) :
    triLatticeBaseMV m n = fun
      | .horiz _ _ => .mountain
      | .slant _ _ => .valley
      | .diag _ _ => .valley := rfl

/-- `triLatticeBaseMV m n` is locally flat-foldable on $T_{m,n}$ for every `m, n`. -/
theorem isLocallyValidTriLattice_triLatticeBaseMV (m n : ℕ) :
    IsLocallyValidTriLattice m n (triLatticeBaseMV m n) := by
  intro r c
  rw [MVAssignment.satisfiesMaekawa_iff, MVAssignment.mvDiff_eq_sum_toInt]
  right
  have hv : triLatticeVertexMV (triLatticeBaseMV m n) r c =
      ![.mountain, .valley, .valley, .mountain, .valley, .valley] := by
    ext i; fin_cases i <;> rfl
  rw [hv]; decide

/-- `Subtype (IsLocallyValidTriLattice m n)` is nonempty for every `m, n`. -/
theorem nonempty_isLocallyValidTriLattice (m n : ℕ) :
    Nonempty (Subtype (IsLocallyValidTriLattice m n)) :=
  ⟨⟨triLatticeBaseMV m n, isLocallyValidTriLattice_triLatticeBaseMV m n⟩⟩

end CreasePattern

/-! ### 2. Triangular faces, boundary creases, and exact $T_{1,1}$ mixing -/

section FacesAndBaseCase

/-- A triangular face `(r, c, b)` of $T_{m,n}$: cell `(r, c) : Fin m × Fin n` split along
`diag r c` into its lower-left (`b = false`) and upper-right (`b = true`) equilateral triangles. -/
abbrev TriLatticeFace (m n : ℕ) : Type := Fin m × Fin n × Bool

/-- $T_{m,n}$ has `2 * m * n` triangular faces. -/
@[grind =]
theorem card_triLatticeFace (m n : ℕ) : Fintype.card (TriLatticeFace m n) = 2 * m * n := by
  simp [TriLatticeFace, Nat.mul_left_comm, Nat.mul_comm]

/-- Interior boundary creases of triangular face `F = (r, c, b)` in $T_{m,n}$. -/
def triLatticeFaceBoundary (m n : ℕ) (F : TriLatticeFace m n) : Finset (TriLatticeCrease m n) :=
  let r := F.1
  let c := F.2.1
  if F.2.2 then
    {.diag r c} ∪
      (if h : 0 < r.val then {.horiz ⟨r.val - 1, by omega⟩ c} else ∅) ∪
      (if h : c.val + 1 < n then {.slant r ⟨c.val, by omega⟩} else ∅)
  else
    {.diag r c} ∪
      (if h : r.val + 1 < m then {.horiz ⟨r.val, by omega⟩ c} else ∅) ∪
      (if h : 0 < c.val then {.slant r ⟨c.val - 1, by omega⟩} else ∅)

/-- Definitional unfolding of `OrigamiFlatFold.triLatticeFaceBoundary`. -/
lemma triLatticeFaceBoundary_def (m n : ℕ) (F : TriLatticeFace m n) :
    triLatticeFaceBoundary m n F =
      let r := F.1
      let c := F.2.1
      if F.2.2 then
        {.diag r c} ∪
          (if h : 0 < r.val then {.horiz ⟨r.val - 1, by omega⟩ c} else ∅) ∪
          (if h : c.val + 1 < n then {.slant r ⟨c.val, by omega⟩} else ∅)
      else
        {.diag r c} ∪
          (if h : r.val + 1 < m then {.horiz ⟨r.val, by omega⟩ c} else ∅) ∪
          (if h : 0 < c.val then {.slant r ⟨c.val - 1, by omega⟩} else ∅) := rfl

private def triOneOneEquiv : Fin 2 ≃ Subtype (IsLocallyValidTriLattice 1 1) where
  toFun i := ⟨fun _ ↦ if i = 0 then .mountain else .valley, fun r _ ↦ Fin.elim0 r⟩
  invFun σ := if σ.val (.diag 0 0) = .mountain then 0 else 1
  left_inv i := by fin_cases i <;> decide
  right_inv σ := by
    ext e
    cases e with
    | horiz r _ => exact Fin.elim0 r
    | slant _ c => exact Fin.elim0 c
    | diag r c =>
      fin_cases r; fin_cases c
      cases h : σ.val (.diag 0 0) <;> simp [h]

/-- On $T_{1,1}$, there are exactly `2` locally valid MV assignments (mountain or valley on the
single diagonal crease). -/
@[simp, grind =]
theorem card_isLocallyValidTriLattice_one_one :
    Fintype.card (Subtype (IsLocallyValidTriLattice 1 1)) = 2 :=
  Fintype.card_congr triOneOneEquiv.symm |>.trans (Fintype.card_fin 2)

/-- On $T_{1,1}$, the lazy face-flip Markov chain has exact `1 / 4`-mixing time `1`. -/
theorem mixingTime_triLattice_one_one :
    (faceFlipMatrix (IsLocallyValidTriLattice 1 1) (triLatticeFaceBoundary 1 1)).mixingTime
      (uniformDist (Subtype (IsLocallyValidTriLattice 1 1))) (1 / 4) = 1 := by
  have hflip : ∀ F : TriLatticeFace 1 1, triLatticeFaceBoundary 1 1 F = {.diag 0 0} := by
    rintro ⟨r, c, b⟩
    fin_cases r; fin_cases c; cases b <;> decide
  have hstep : ∀ (i : Fin 2) (F : TriLatticeFace 1 1),
      faceFlipStep (IsLocallyValidTriLattice 1 1) (triLatticeFaceBoundary 1 1)
        (triOneOneEquiv i) F = triOneOneEquiv (1 - i) := by
    intro i F
    have hval : IsLocallyValidTriLattice 1 1
        (faceFlip (triLatticeFaceBoundary 1 1) F (triOneOneEquiv i).val) := fun r _ ↦ Fin.elim0 r
    rw [faceFlipStep_apply_of_pos _ _ _ _ hval]
    refine Subtype.ext (funext fun e ↦ ?_)
    cases e with
    | horiz r _ => exact Fin.elim0 r
    | slant _ c => exact Fin.elim0 c
    | diag r c =>
      fin_cases r; fin_cases c
      change faceFlip (triLatticeFaceBoundary 1 1) F (triOneOneEquiv i).val (.diag 0 0) =
        (triOneOneEquiv (1 - i)).val (.diag 0 0)
      rw [faceFlip_apply_mem _ _ _ (by rw [hflip F]; simp)]
      fin_cases i <;> rfl
  let Unif2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
  have hPQ : ∀ i j : Fin 2,
      faceFlipMatrix (IsLocallyValidTriLattice 1 1) (triLatticeFaceBoundary 1 1)
        (triOneOneEquiv i) (triOneOneEquiv j) = Unif2 i j := by
    intro i j
    rw [faceFlipMatrix_apply, card_triLatticeFace]
    simp only [Unif2, Matrix.of_apply, triOneOneEquiv.injective.eq_iff, hstep]
    fin_cases i <;> fin_cases j <;>
      simp [show (Finset.univ.filter fun _ : TriLatticeFace 1 1 ↦ True) = Finset.univ by ext; simp]
  have hmix := Matrix.mixingTime_eq_of_equiv triOneOneEquiv hPQ
    (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (1 / 4)
  have hdist : (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ∘ ⇑triOneOneEquiv.symm =
      uniformDist (Subtype (IsLocallyValidTriLattice 1 1)) := by
    ext σ; simp [Function.comp_apply, uniformDist_apply, card_isLocallyValidTriLattice_one_one]
  rw [hdist] at hmix
  rw [hmix]
  apply le_antisymm
  · refine Matrix.mixingTime_le_of_le (Matrix.maxTvDist_le_of_forall (by norm_num) fun ν hν ↦ ?_)
    have hvec : ν ᵥ* Unif2 ^ 1 = fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by
      ext j
      have hs := hν.sum_eq_one
      rw [Fin.sum_univ_two] at hs
      simp only [Unif2, pow_one, Matrix.vecMul, dotProduct, Matrix.of_apply, Fin.sum_univ_two]
      linarith
    rw [hvec, tvDistVec_self]
    norm_num
  · refine Nat.one_le_iff_ne_zero.mpr fun h0 ↦ ?_
    have hex : ∃ t : ℕ, Unif2.maxTvDist (fun _ ↦ (1 / 2 : ℝ)) t ≤ 1 / 4 := by
      refine ⟨1, Matrix.maxTvDist_le_of_forall (by norm_num) fun ν hν ↦ ?_⟩
      have hvec : ν ᵥ* Unif2 ^ 1 = fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by
        ext j
        have hs := hν.sum_eq_one; rw [Fin.sum_univ_two] at hs
        simp only [Unif2, pow_one, Matrix.vecMul, dotProduct, Matrix.of_apply, Fin.sum_univ_two]
        linarith
      rw [hvec, tvDistVec_self]; norm_num
    have hle := Matrix.maxTvDist_mixingTime_le hex
    rw [h0] at hle
    let δ₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    have hδ₀ : IsProbDist δ₀ :=
      ⟨fun i ↦ by fin_cases i <;> norm_num [δ₀], by rw [Fin.sum_univ_two]; norm_num [δ₀]⟩
    have htv0 :=
      (Matrix.tvDistVec_vecMul_pow_le_maxTvDist Unif2 (fun _ ↦ (1 / 2 : ℝ)) 0 hδ₀).trans hle
    rw [pow_zero, Matrix.vecMul_one, tvDistVec_apply, Fin.sum_univ_two] at htv0
    norm_num [δ₀] at htv0

end FacesAndBaseCase

/-! ### 3. Hull--Michelen--Yap Triangle-Lattice Face-Flip Mixing Conjecture -/

section MixingConjecture

/-- **Hull--Michelen--Yap Triangle-Lattice Face-Flip Mixing Conjecture**: there exists an absolute
constant `C > 0` such that for all `m, n ≥ 1` with `2 ≤ m * n`, the `1 / 4`-mixing time of the lazy
face-flip Markov chain on $T_{m,n}$ is at most `C * (m * n) * Real.log (m * n)`. -/
def TriangleLatticeMixingConjecture : Prop :=
  ∃ C > 0, ∀ (m n : ℕ), 1 ≤ m → 1 ≤ n → 2 ≤ m * n →
    ((faceFlipMatrix (IsLocallyValidTriLattice m n) (triLatticeFaceBoundary m n)).mixingTime
      (uniformDist (Subtype (IsLocallyValidTriLattice m n))) (1 / 4) : ℝ) ≤
      C * ((m * n : ℕ) : ℝ) * Real.log (m * n)

/-- Definitional unfolding of `OrigamiFlatFold.TriangleLatticeMixingConjecture`. -/
lemma triangleLatticeMixingConjecture_def :
    TriangleLatticeMixingConjecture =
      (∃ C > 0, ∀ (m n : ℕ), 1 ≤ m → 1 ≤ n → 2 ≤ m * n →
        ((faceFlipMatrix (IsLocallyValidTriLattice m n) (triLatticeFaceBoundary m n)).mixingTime
          (uniformDist (Subtype (IsLocallyValidTriLattice m n))) (1 / 4) : ℝ) ≤
          C * ((m * n : ℕ) : ℝ) * Real.log (m * n)) := rfl

/-- Logical characterization of `OrigamiFlatFold.TriangleLatticeMixingConjecture`. -/
@[simp, grind =]
lemma triangleLatticeMixingConjecture_iff :
    TriangleLatticeMixingConjecture ↔
      ∃ C > 0, ∀ (m n : ℕ), 1 ≤ m → 1 ≤ n → 2 ≤ m * n →
        ((faceFlipMatrix (IsLocallyValidTriLattice m n) (triLatticeFaceBoundary m n)).mixingTime
          (uniformDist (Subtype (IsLocallyValidTriLattice m n))) (1 / 4) : ℝ) ≤
          C * ((m * n : ℕ) : ℝ) * Real.log (m * n) := Iff.rfl

/-- Conditional corollary: `TriangleLatticeMixingConjecture` implies a uniform quadratic bound in
the total number of triangular faces `2 * m * n` across all `1 ≤ m` and `1 ≤ n` (incorporating the
exact `T_{1,1}` mixing time `1` at `m = n = 1`). -/
theorem TriangleLatticeMixingConjecture.mixingTime_le_sq_faces
    (hconj : TriangleLatticeMixingConjecture) :
    ∃ C > 0, ∀ (m n : ℕ), 1 ≤ m → 1 ≤ n →
      ((faceFlipMatrix (IsLocallyValidTriLattice m n) (triLatticeFaceBoundary m n)).mixingTime
        (uniformDist (Subtype (IsLocallyValidTriLattice m n))) (1 / 4) : ℝ) ≤
        C * ((2 * m * n : ℕ) : ℝ) ^ 2 := by
  obtain ⟨C₀, hC₀, hbound⟩ := hconj
  refine ⟨max C₀ 1, by positivity, fun m n hm hn ↦ ?_⟩
  by_cases hmn : 2 ≤ m * n
  · have hpos : (0 : ℝ) < ((m * n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog : Real.log (m * n) ≤ ((m * n : ℕ) : ℝ) := by
      rw [show (↑m * ↑n : ℝ) = ((m * n : ℕ) : ℝ) by push_cast; ring]
      linarith [Real.log_le_sub_one_of_pos hpos]
    have hC_le : C₀ ≤ max C₀ 1 := le_max_left _ _
    calc ((faceFlipMatrix (IsLocallyValidTriLattice m n) (triLatticeFaceBoundary m n)).mixingTime
            (uniformDist (Subtype (IsLocallyValidTriLattice m n))) (1 / 4) : ℝ)
        ≤ C₀ * ((m * n : ℕ) : ℝ) * Real.log (m * n) := hbound m n hm hn hmn
      _ ≤ C₀ * ((m * n : ℕ) : ℝ) * ((m * n : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ ≤ max C₀ 1 * ((m * n : ℕ) : ℝ) ^ 2 := by
          have : C₀ * ((m * n : ℕ) : ℝ) ^ 2 ≤ max C₀ 1 * ((m * n : ℕ) : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hC_le (sq_nonneg _)
          linarith [show C₀ * ((m * n : ℕ) : ℝ) * ((m * n : ℕ) : ℝ) =
            C₀ * ((m * n : ℕ) : ℝ) ^ 2 by ring]
      _ ≤ max C₀ 1 * ((2 * m * n : ℕ) : ℝ) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hle : ((m * n : ℕ) : ℝ) ≤ ((2 * m * n : ℕ) : ℝ) := by
            exact_mod_cast (by nlinarith : m * n ≤ 2 * m * n)
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2
  · have hm1 : m = 1 := by nlinarith
    have hn1 : n = 1 := by nlinarith
    subst hm1 hn1
    rw [mixingTime_triLattice_one_one]
    have h1 : (1 : ℝ) ≤ max C₀ 1 := le_max_right _ _
    push_cast
    nlinarith

/-- Sharpness of the threshold `2 ≤ m * n` in `TriangleLatticeMixingConjecture`: because
`Real.log (1 * 1) = 0` whereas `T_{1,1}` has `1 / 4`-mixing time `1`, no constant `C` can bound the
mixing time by `C * (m * n) * Real.log (m * n)` at `(m, n) = (1, 1)`. -/
theorem not_exists_const_mixingTime_triLattice_without_two_le :
    ¬ ∃ C : ℝ, ∀ (m n : ℕ), 1 ≤ m → 1 ≤ n →
      ((faceFlipMatrix (IsLocallyValidTriLattice m n) (triLatticeFaceBoundary m n)).mixingTime
        (uniformDist (Subtype (IsLocallyValidTriLattice m n))) (1 / 4) : ℝ) ≤
        C * ((m * n : ℕ) : ℝ) * Real.log (m * n) := by
  rintro ⟨C, h⟩
  have h11 := h 1 1 le_rfl le_rfl
  rw [mixingTime_triLattice_one_one] at h11
  simp at h11
  linarith

end MixingConjecture

end OrigamiFlatFold
