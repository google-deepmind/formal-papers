module

public import PaperLib.RepresentationTheory.Crystal.PathDemazure
public import Mathlib.Geometry.Convex.Cone.Basic
public import Mathlib.Topology.Basic

import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Order.OrderClosed
import TauCeti.LinearAlgebra.RootSystem.Chamber
import TauCeti.LinearAlgebra.RootSystem.Coxeter.Length
import TauCeti.LinearAlgebra.RootSystem.Weyl.ParabolicQuotient

/-!
# String Coordinates, String Cones, String Polytopes, and Demazure String Polytopes

For a normal crystal `c : NormalCrystal P b B` over a root datum `P : RootDatum ι X Y` with base
`b : P.Base` and any word `ω : List b.support`, this module develops Kashiwara--Littelmann string
coordinates, Littelmann's string cone and string polytopes, and their Demazure slices and
coordinate projections for Lakshmibai--Seshadri path crystals:

1. **Crystal string coordinates (`TauCeti.NormalCrystal.stringTuple`, `stringCoord`,
   `stringHeadWord`, `wt_stringHeadWord`, `coroot'_stringCoord_le_of_stringHeadWord_eq`)**:
   iterated raising string lengths `c.ε ω[k] b_k` along the partial string-head trajectory
   `b_{k+1} = c.stringHead ω[k] b_k`, their weight balance identity, and the highest-weight
   upper-triangular coroot inequalities.
2. **Demazure LS path characterization
   (`TauCeti.LSPath.stringHeadWord_eq_straight_of_mem_crystalDemazureSet`,
   `stringHeadWord_eq_straight_of_isLongest`,
   `mem_crystalDemazureSet_iff_stringCoord_tail_eq_zero`)**:
   membership in `crystalDemazureSet lam w` characterizes vanishing of trailing string coordinates
   along any reduced longest-element extension `ω ++ tail`.
3. **String cones, string polytopes, and Demazure string polytopes (`DemazureString.stringCone`,
   `highestWeightRegion`, `stringPolytope`, `demazureStringPolytope`,
   `projectedStringPolytope`)**: closedness, convexity, Minkowski-sum additivity, backward
   coordinate boundedness and compactness, and containment of all Demazure LS path string tuples.
4. **Domain-authentic non-vacuity and sharpness witnesses**: rank-one simply connected type `A₁`
   witnesses separating interior/boundary crystal vectors from cone-violating and chamber-violating
   points.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `TauCeti.NormalCrystal.stringTuple`, `TauCeti.NormalCrystal.stringCoord`,
  `TauCeti.NormalCrystal.stringHeadWord`, `TauCeti.NormalCrystal.wt_stringHeadWord`,
  `TauCeti.NormalCrystal.coroot'_stringCoord_le_of_stringHeadWord_eq`: string coordinates and
  weight/coroot inequalities on a general normal crystal.
* `TauCeti.LSPath.stringHeadWord_eq_straight_of_mem_crystalDemazureSet`,
  `TauCeti.LSPath.stringHeadWord_eq_straight_of_isLongest`,
  `TauCeti.LSPath.mem_crystalDemazureSet_iff_stringCoord_tail_eq_zero`: string-coordinate
  characterization of `crystalDemazureSet`.
* `DemazureString.padZero`, `DemazureString.padZeroLinearMap`, `DemazureString.truncPrefix`,
  `DemazureString.truncPrefixLinearMap`: zero-padding and prefix-projection maps.
* `DemazureString.stringCoordinateSet`, `DemazureString.stringCone`,
  `DemazureString.highestWeightRegion`, `DemazureString.stringPolytope`,
  `DemazureString.demazureStringPolytope`, `DemazureString.projectedStringPolytope`: real string
  cones, string polytopes, Demazure slices, and projected string polytopes with closure,
  convexity, compactness, additivity, and crystal-membership theorems.
-/

public section

open RootPairing

namespace TauCeti.NormalCrystal

/-! ### String tuples, string coordinates, and highest-weight inequalities -/

section StringCoords

variable {ι X Y B : Type*} [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum ι X Y} {b : P.Base} (c : NormalCrystal P b B)

/-- The list of string coordinates `(ε_{i₁}(x), ε_{i₂}(\mathrm{top}_{i₁}(x)), …)` of `x : B`
along a word `ω : List b.support` in a normal crystal `c`. -/
noncomputable def stringTuple : List b.support → B → List ℕ
  | [], _ => []
  | i :: ω, x => c.ε i x :: stringTuple ω (c.stringHead i x)

/-- Empty-word specialization of `TauCeti.NormalCrystal.stringTuple`. -/
@[simp, grind =] theorem stringTuple_nil (x : B) : c.stringTuple [] x = [] := by
  unfold stringTuple; rfl

/-- Recursive step of `TauCeti.NormalCrystal.stringTuple` on `i :: ω`. -/
@[simp, grind =] theorem stringTuple_cons (i : b.support) (ω : List b.support) (x : B) :
    c.stringTuple (i :: ω) x = c.ε i x :: c.stringTuple ω (c.stringHead i x) := by
  conv_lhs => unfold stringTuple

/-- The length of `c.stringTuple ω x` equals `ω.length`. -/
@[simp, grind =] theorem length_stringTuple (ω : List b.support) (x : B) :
    (c.stringTuple ω x).length = ω.length := by
  induction ω generalizing x with
  | nil => rfl
  | cons i ω ih => simp [ih]

/-- Iterated string-head trajectory $\mathrm{top}_{i_r} \cdots \mathrm{top}_{i_1}(x)$ along
`ω : List b.support`. -/
noncomputable def stringHeadWord (ω : List b.support) (x : B) : B :=
  ω.foldl (fun y i ↦ c.stringHead i y) x

/-- Definitional fold formula for `TauCeti.NormalCrystal.stringHeadWord`. -/
theorem stringHeadWord_def (ω : List b.support) (x : B) :
    c.stringHeadWord ω x = ω.foldl (fun y i ↦ c.stringHead i y) x := (rfl)

/-- Empty-word specialization of `TauCeti.NormalCrystal.stringHeadWord`. -/
@[simp, grind =] theorem stringHeadWord_nil (x : B) : c.stringHeadWord [] x = x := by
  unfold stringHeadWord; rfl

/-- Cons step of `TauCeti.NormalCrystal.stringHeadWord`. -/
@[simp, grind =] theorem stringHeadWord_cons (i : b.support) (ω : List b.support) (x : B) :
    c.stringHeadWord (i :: ω) x = c.stringHeadWord ω (c.stringHead i x) := by
  unfold stringHeadWord; rfl

/-- Append composition law for `TauCeti.NormalCrystal.stringHeadWord`. -/
@[simp, grind =] theorem stringHeadWord_append (ω₁ ω₂ : List b.support) (x : B) :
    c.stringHeadWord (ω₁ ++ ω₂) x = c.stringHeadWord ω₂ (c.stringHeadWord ω₁ x) :=
  List.foldl_append

/-- A highest-weight element (`∀ i, c.e i x = none`) is fixed by `c.stringHeadWord ω`. -/
theorem stringHeadWord_eq_self_of_forall_e_eq_none (ω : List b.support) {x : B}
    (hx : ∀ i, c.e i x = none) : c.stringHeadWord ω x = x := by
  induction ω with
  | nil => rfl
  | cons i ω ih =>
    rw [stringHeadWord_cons, c.stringHead_eq_of_e_eq_none i (hx i), ih]

/-- String tuples split across list concatenation via `c.stringHeadWord`. -/
theorem stringTuple_append (ω₁ ω₂ : List b.support) (x : B) :
    c.stringTuple (ω₁ ++ ω₂) x =
      c.stringTuple ω₁ x ++ c.stringTuple ω₂ (c.stringHeadWord ω₁ x) := by
  induction ω₁ generalizing x with
  | nil => rfl
  | cons i ω₁ ih => simp [ih]

/-- The `Fin ω.length`-indexed string coordinate tuple of `x : B` along `ω : List b.support`. -/
noncomputable def stringCoord (ω : List b.support) (x : B) : Fin ω.length → ℕ :=
  fun k ↦ (c.stringTuple ω x)[k.val]'(by rw [c.length_stringTuple]; exact k.isLt)

/-- Definitional formula for `TauCeti.NormalCrystal.stringCoord`. -/
theorem stringCoord_def (ω : List b.support) (x : B) :
    c.stringCoord ω x =
      fun k ↦ (c.stringTuple ω x)[k.val]'(by rw [c.length_stringTuple]; exact k.isLt) := (rfl)

/-- Coordinatewise unfolding of `TauCeti.NormalCrystal.stringCoord`. -/
theorem stringCoord_apply (ω : List b.support) (x : B) (k : Fin ω.length) :
    c.stringCoord ω x k = (c.stringTuple ω x)[k.val]'(by rw [c.length_stringTuple]; exact k.isLt) :=
  (rfl)

/-- Zero-th string coordinate along `i :: ω` is `c.ε i x`. -/
@[simp, grind =] theorem stringCoord_cons_zero (i : b.support) (ω : List b.support) (x : B) :
    c.stringCoord (i :: ω) x 0 = c.ε i x := by
  unfold stringCoord stringTuple; rfl

/-- Successor string coordinate along `i :: ω` shifts to `ω` at `c.stringHead i x`. -/
@[simp, grind =] theorem stringCoord_cons_succ (i : b.support) (ω : List b.support) (x : B)
    (k : Fin ω.length) :
    c.stringCoord (i :: ω) x k.succ = c.stringCoord ω (c.stringHead i x) k := by
  simp only [stringCoord_apply, stringTuple_cons, Fin.val_succ, List.getElem_cons_succ]

/-- Taking a prefix of `ω` restricts `c.stringCoord` via `Fin.castLE`. -/
@[simp, grind =] theorem stringCoord_take_castLE (ω : List b.support) (x : B) (m : ℕ)
    (k : Fin (ω.take m).length) :
    c.stringCoord (ω.take m) x k =
      c.stringCoord ω x (k.castLE (by simp : (ω.take m).length ≤ ω.length)) := by
  induction ω generalizing m x with
  | nil =>
    simp only [List.take_nil, List.length_nil] at k
    exact Fin.elim0 k
  | cons i ω ih =>
    cases m with
    | zero => exact Fin.elim0 k
    | succ m =>
      refine Fin.cases ?_ ?_ k
      · rfl
      · intro k'
        exact ih (c.stringHead i x) m k'

/-- Prefix coordinates of `c.stringCoord (ω₁ ++ ω₂) x` agree with `c.stringCoord ω₁ x`. -/
theorem stringCoord_append_left (ω₁ ω₂ : List b.support) (x : B) (k : Fin ω₁.length) :
    c.stringCoord (ω₁ ++ ω₂) x ((k.castAdd ω₂.length).cast List.length_append.symm) =
      c.stringCoord ω₁ x k := by
  simp [stringCoord_apply, stringTuple_append, List.getElem_append_left]

/-- Suffix coordinates of `c.stringCoord (ω₁ ++ ω₂) x` equal `c.stringCoord ω₂` at
`c.stringHeadWord ω₁ x`. -/
theorem stringCoord_append_right (ω₁ ω₂ : List b.support) (x : B) (k : Fin ω₂.length) :
    c.stringCoord (ω₁ ++ ω₂) x ((k.natAdd ω₁.length).cast List.length_append.symm) =
      c.stringCoord ω₂ (c.stringHeadWord ω₁ x) k := by
  simp only [stringCoord_apply, stringTuple_append, Fin.val_cast, Fin.val_natAdd]
  rw [List.getElem_append_right (by rw [c.length_stringTuple]; omega)]
  simp [c.length_stringTuple]

/-- All string coordinates of a highest-weight element (`∀ i, c.e i x = none`) vanish. -/
theorem stringCoord_eq_zero_of_forall_e_eq_none (ω : List b.support) {x : B}
    (hx : ∀ i, c.e i x = none) (k : Fin ω.length) : c.stringCoord ω x k = 0 := by
  induction ω with
  | nil => exact Fin.elim0 k
  | cons i ω ih =>
    refine Fin.cases ?_ ?_ k
    · rw [stringCoord_cons_zero, c.ε_eq_zero_iff.mpr (hx i)]
    · intro k'
      rw [stringCoord_cons_succ, c.stringHead_eq_of_e_eq_none i (hx i)]
      exact ih k'

/-- If every string coordinate of `x` along `ω` vanishes, then `c.stringHeadWord ω x = x`. -/
theorem stringHeadWord_eq_of_forall_stringCoord_eq_zero {ω : List b.support} {x : B}
    (h : ∀ k : Fin ω.length, c.stringCoord ω x k = 0) : c.stringHeadWord ω x = x := by
  induction ω generalizing x with
  | nil => rfl
  | cons i ω ih =>
    have hε0 : c.ε i x = 0 := by simpa using h 0
    have hhead : c.stringHead i x = x :=
      c.stringHead_eq_of_e_eq_none i (c.ε_eq_zero_iff.mp hε0)
    rw [stringHeadWord_cons, hhead]
    exact ih fun k ↦ by simpa [hhead] using h k.succ

/-- If `c.stringHeadWord ω x = h₀`, then `x` lies in the lowering word saturation
`c.wordSaturate ω {h₀}`. -/
theorem mem_wordSaturate_of_stringHeadWord_eq {ω : List b.support} {x h₀ : B}
    (h : c.stringHeadWord ω x = h₀) : x ∈ c.wordSaturate ω {h₀} := by
  induction ω generalizing x with
  | nil =>
    rw [stringHeadWord_nil] at h
    simpa [wordSaturate_nil] using h
  | cons i ω ih =>
    rw [stringHeadWord_cons] at h
    rw [wordSaturate_cons, mem_stringSaturate_iff]
    exact ⟨c.stringHead i x, ih h, c.ε i x, c.fIter_ε_stringHead i x⟩

/-- **Weight balance along string heads**: the weight of `c.stringHeadWord ω x` equals `c.wt x`
plus the `stringCoord`-weighted sum of simple roots along `ω`. -/
theorem wt_stringHeadWord (ω : List b.support) (x : B) :
    c.wt (c.stringHeadWord ω x) =
      c.wt x + ∑ k : Fin ω.length, (c.stringCoord ω x k : ℤ) • P.root (ω[k] : ι) := by
  induction ω generalizing x with
  | nil => simp
  | cons i ω ih =>
    rw [stringHeadWord_cons, ih (c.stringHead i x), c.wt_stringHead i x]
    conv_rhs =>
      simp only [List.length_cons]
      rw [Fin.sum_univ_succ]
    simp only [stringCoord_cons_zero, stringCoord_cons_succ, Fin.getElem_fin, Fin.val_zero,
      List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, natCast_zsmul]
    rw [add_assoc]

/-- **Highest-weight coroot inequalities for string coordinates**: if `c.stringHeadWord ω x = b₀`
and `c.wt b₀ = η`, then every `k : Fin ω.length` satisfies
`(c.stringCoord ω x k : ℤ) ≤ ⟨η, α_{ω[k]}^∨⟩ - ∑_{j > k} ⟨α_{ω[j]}, α_{ω[k]}^∨⟩ x_j`. -/
theorem coroot'_stringCoord_le_of_stringHeadWord_eq {ω : List b.support} {x b₀ : B} {η : X}
    (hb₀ : c.stringHeadWord ω x = b₀) (hη : c.wt b₀ = η) (k : Fin ω.length) :
    (c.stringCoord ω x k : ℤ) ≤
      P.coroot' (ω[k] : ι) η -
        ∑ j ∈ Finset.univ.filter (k < ·),
          P.coroot' (ω[k] : ι) (P.root (ω[j] : ι)) * (c.stringCoord ω x j : ℤ) := by
  induction ω generalizing x with
  | nil => exact Fin.elim0 k
  | cons i ω ih =>
    refine Fin.cases ?_ ?_ k
    · have hwt : η = c.wt (c.stringHead i x) +
          ∑ j : Fin ω.length,
            (c.stringCoord ω (c.stringHead i x) j : ℤ) • P.root (ω[j] : ι) := by
        rw [← hη, ← hb₀, stringHeadWord_cons, c.wt_stringHeadWord ω (c.stringHead i x)]
      have hcor : P.coroot' (i : ι) η =
          P.coroot' (i : ι) (c.wt (c.stringHead i x)) +
            ∑ j : Fin ω.length,
              P.coroot' (i : ι) (P.root (ω[j] : ι)) *
                (c.stringCoord ω (c.stringHead i x) j : ℤ) := by
        conv_lhs => rw [hwt]
        simp only [map_add, map_sum, map_zsmul, smul_eq_mul]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      have hfilter : Finset.univ.filter ((0 : Fin (ω.length + 1)) < ·) =
          Finset.univ.map (Fin.succEmb ω.length) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · intro hj
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
          · exact False.elim (lt_irrefl 0 hj)
          · exact ⟨j', rfl⟩
        · rintro ⟨j', rfl⟩
          exact Fin.succ_pos j'
      have hle : (c.stringCoord (i :: ω) x 0 : ℤ) ≤
          P.coroot' (i : ι) (c.wt (c.stringHead i x)) := by
        rw [stringCoord_cons_zero, c.coroot'_wt_stringHead i x]
        exact_mod_cast c.ε_le_φ_stringHead i x
      have hsum :
          ∑ j ∈ Finset.univ.filter ((0 : Fin (i :: ω).length) < ·),
            P.coroot' ((i :: ω)[0] : ι) (P.root ((i :: ω)[j] : ι)) *
              (c.stringCoord (i :: ω) x j : ℤ) =
          ∑ j : Fin ω.length,
            P.coroot' (i : ι) (P.root (ω[j] : ι)) *
              (c.stringCoord ω (c.stringHead i x) j : ℤ) := by
        change ∑ j ∈ Finset.univ.filter ((0 : Fin (ω.length + 1)) < ·),
            P.coroot' ((i :: ω)[0] : ι) (P.root ((i :: ω)[j] : ι)) *
              (c.stringCoord (i :: ω) x j : ℤ) = _
        rw [hfilter, Finset.sum_map]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Fin.getElem_fin, List.getElem_cons_zero, Fin.coe_succEmb,
          stringCoord_cons_succ, Fin.val_succ, List.getElem_cons_succ]
      simp only [Fin.getElem_fin] at hcor
      simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero] at hsum ⊢
      rw [stringCoord_cons_zero] at hle
      rw [hsum, stringCoord_cons_zero]
      linarith
    · intro k'
      have hfilter : Finset.univ.filter (k'.succ < ·) =
          (Finset.univ.filter (k' < ·)).map (Fin.succEmb ω.length) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · intro hj
          refine Fin.cases (fun h0 ↦ False.elim ?_)
            (fun j' hj' ↦ ⟨j', Fin.succ_lt_succ_iff.mp hj', rfl⟩) j hj
          exact Nat.not_lt_zero _ h0
        · rintro ⟨j', hj', rfl⟩
          exact Fin.succ_lt_succ_iff.mpr hj'
      rw [stringHeadWord_cons] at hb₀
      have ihk := ih hb₀ k'
      simpa [hfilter, Fin.coe_succEmb] using ihk

end StringCoords

end TauCeti.NormalCrystal

namespace TauCeti.LSPath

open PaperLib.LSPath

/-! ### String coordinates and Demazure subsets of Lakshmibai--Seshadri paths -/

section DemazureString

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum ι X Y} [Finite ι] [P.IsReduced] {b : P.Base} {lam : X}

/-- Any LS path `π` in `crystalDemazureSet lam ((weylCoxeterSystem P b).demazureProd ω)` reaches
`straight lam` under `stringHeadWord ω`. -/
theorem stringHeadWord_eq_straight_of_mem_crystalDemazureSet
    (hlam : lam ∈ P.dominantChamber b) (ω : List b.support) {π : LSPath P b lam}
    (hπ : π ∈ crystalDemazureSet (P := P) (b := b) lam
      ((weylCoxeterSystem P b).demazureProd ω)) :
    (PaperLib.LSPath.crystal hlam).stringHeadWord ω π = straight lam := by
  induction ω generalizing π with
  | nil =>
    rw [CoxeterSystem.demazureProd_nil, crystalDemazureSet_one, Set.mem_singleton_iff] at hπ
    simpa using hπ
  | cons i ω ih =>
    rw [← wordSaturate_singleton_straight hlam (i :: ω), NormalCrystal.wordSaturate_cons,
      wordSaturate_singleton_straight hlam ω, NormalCrystal.mem_stringSaturate_iff] at hπ
    obtain ⟨y, hy, n, hny⟩ := hπ
    have hhead_mem : (PaperLib.LSPath.crystal hlam).stringHead i π ∈
        crystalDemazureSet (P := P) (b := b) lam ((weylCoxeterSystem P b).demazureProd ω) := by
      rw [(PaperLib.LSPath.crystal hlam).stringHead_of_fIter_eq_some i hny]
      exact (PaperLib.LSPath.crystal hlam).stringHead_mem_of_e_closed
        (fun _ _ hx he ↦ mem_demazureSet_of_crystal_e_eq_some hlam hx he) hy
    simpa using ih hhead_mem

/-- Characterization of `crystalDemazureSet lam (demazureProd ω)` via `stringHeadWord ω`. -/
theorem mem_crystalDemazureSet_demazureProd_iff_stringHeadWord_eq_straight
    (hlam : lam ∈ P.dominantChamber b) (ω : List b.support) (π : LSPath P b lam) :
    π ∈ crystalDemazureSet (P := P) (b := b) lam ((weylCoxeterSystem P b).demazureProd ω) ↔
      (PaperLib.LSPath.crystal hlam).stringHeadWord ω π = straight lam := by
  refine ⟨stringHeadWord_eq_straight_of_mem_crystalDemazureSet hlam ω, fun h ↦ ?_⟩
  rw [← wordSaturate_singleton_straight hlam ω]
  exact (PaperLib.LSPath.crystal hlam).mem_wordSaturate_of_stringHeadWord_eq h

/-- Along any word `ω` whose Weyl product is `longestWeyl P b`, every LS path `π : LSPath P b lam`
reaches `straight lam` under `stringHeadWord ω`. -/
theorem stringHeadWord_eq_straight_of_isLongest (hlam : lam ∈ P.dominantChamber b)
    {ω : List b.support} (hω : (weylCoxeterSystem P b).wordProd ω = longestWeyl P b)
    (π : LSPath P b lam) : (PaperLib.LSPath.crystal hlam).stringHeadWord ω π = straight lam := by
  have hdem : (weylCoxeterSystem P b).demazureProd ω = longestWeyl P b := by
    have h1 := (weylCoxeterSystem P b).bruhatLE_wordProd_demazureProd ω
    rw [hω] at h1
    exact ((isLongest_longestWeyl P b).bruhatLE _).antisymm h1
  refine stringHeadWord_eq_straight_of_mem_crystalDemazureSet hlam ω ?_
  rw [hdem, demazureSet_longestWeyl]
  exact Set.mem_univ π

/-- **Demazure vanishing of trailing string coordinates**: for any reduced word `ω ++ tail`
representing `longestWeyl P b`, an LS path `π` lies in `crystalDemazureSet lam (wordProd ω)` if and
only if its string coordinates along `ω ++ tail` vanish at all positions `j ≥ ω.length`. -/
theorem mem_crystalDemazureSet_iff_stringCoord_tail_eq_zero (hlam : lam ∈ P.dominantChamber b)
    {ω tail : List b.support} (hred : (weylCoxeterSystem P b).IsReduced (ω ++ tail))
    (hlong : (weylCoxeterSystem P b).wordProd (ω ++ tail) = longestWeyl P b)
    (π : LSPath P b lam) :
    π ∈ crystalDemazureSet (P := P) (b := b) lam ((weylCoxeterSystem P b).wordProd ω) ↔
      ∀ j : Fin (ω ++ tail).length, ω.length ≤ j.val →
        (PaperLib.LSPath.crystal hlam).stringCoord (ω ++ tail) π j = 0 := by
  have hω_red : (weylCoxeterSystem P b).IsReduced ω := by
    simpa [List.take_left] using hred.take ω.length
  have hdem : (weylCoxeterSystem P b).demazureProd ω = (weylCoxeterSystem P b).wordProd ω :=
    (weylCoxeterSystem P b).demazureProd_eq_wordProd_of_isReduced hω_red
  constructor
  · intro hπ j hj
    have hhead : (PaperLib.LSPath.crystal hlam).stringHeadWord ω π = straight lam :=
      stringHeadWord_eq_straight_of_mem_crystalDemazureSet hlam ω (hdem.symm ▸ hπ)
    let k : Fin tail.length := ⟨j.val - ω.length, by
      have hj' : (j : ℕ) < ω.length + tail.length := by
        simpa [List.length_append] using j.isLt
      omega⟩
    have hj_eq : j = (k.natAdd ω.length).cast List.length_append.symm := by
      ext
      simp [k]
      omega
    rw [hj_eq, (PaperLib.LSPath.crystal hlam).stringCoord_append_right ω tail π k, hhead]
    exact (PaperLib.LSPath.crystal hlam).stringCoord_eq_zero_of_forall_e_eq_none tail
      ((PaperLib.LSPath.forall_crystal_e_eq_none_iff hlam (straight lam)).mpr rfl) k
  · intro htail
    have htail_zero :
        ∀ k : Fin tail.length,
          (PaperLib.LSPath.crystal hlam).stringCoord tail
            ((PaperLib.LSPath.crystal hlam).stringHeadWord ω π) k = 0 := by
      intro k
      have hk := htail ((k.natAdd ω.length).cast List.length_append.symm) (by simp)
      rwa [(PaperLib.LSPath.crystal hlam).stringCoord_append_right ω tail π k] at hk
    have hfix : (PaperLib.LSPath.crystal hlam).stringHeadWord tail
          ((PaperLib.LSPath.crystal hlam).stringHeadWord ω π) =
        (PaperLib.LSPath.crystal hlam).stringHeadWord ω π :=
      (PaperLib.LSPath.crystal hlam).stringHeadWord_eq_of_forall_stringCoord_eq_zero htail_zero
    have hhead : (PaperLib.LSPath.crystal hlam).stringHeadWord ω π = straight lam := by
      rw [← hfix, ← NormalCrystal.stringHeadWord_append]
      exact stringHeadWord_eq_straight_of_isLongest hlam hlong π
    rw [← hdem, mem_crystalDemazureSet_demazureProd_iff_stringHeadWord_eq_straight]
    exact hhead

end DemazureString

end TauCeti.LSPath

namespace DemazureString

/-! ### Zero-padding, prefix truncation, and string cones -/

section Padding

/-- Zero-padding map extending `x : Fin L → ℝ` by `0` on indices `L ≤ k < L + R`. -/
def padZero {L R : ℕ} (x : Fin L → ℝ) : Fin (L + R) → ℝ :=
  fun k ↦ if hk : (k : ℕ) < L then x ⟨k, hk⟩ else 0

/-- Definitional formula for `DemazureString.padZero`. -/
theorem padZero_def {L R : ℕ} (x : Fin L → ℝ) :
    padZero (R := R) x = fun k : Fin (L + R) ↦ if hk : (k : ℕ) < L then x ⟨k, hk⟩ else 0 :=
  (rfl)

/-- Coordinate evaluation of `DemazureString.padZero`. -/
theorem padZero_apply {L R : ℕ} (x : Fin L → ℝ) (k : Fin (L + R)) :
    padZero x k = if hk : (k : ℕ) < L then x ⟨k, hk⟩ else 0 := (rfl)

/-- On prefix coordinates `Fin.castAdd R k`, `padZero x` returns `x k`. -/
@[simp, grind =] theorem padZero_castAdd {L R : ℕ} (x : Fin L → ℝ) (k : Fin L) :
    padZero x (Fin.castAdd R k) = x k := by
  simp [padZero_apply]

/-- On trailing coordinates `Fin.natAdd L j`, `padZero x` returns `0`. -/
@[simp, grind =] theorem padZero_natAdd {L R : ℕ} (x : Fin L → ℝ) (j : Fin R) :
    padZero x (Fin.natAdd L j) = 0 := by
  simp [padZero_apply]

/-- Zero-padding the zero vector yields `0`. -/
@[simp, grind =] theorem padZero_zero (L R : ℕ) : padZero (L := L) (R := R) 0 = 0 := by
  ext k
  simp only [padZero_apply, Pi.zero_apply]
  split_ifs <;> rfl

/-- Zero-padding distributes over addition. -/
@[simp, grind =] theorem padZero_add {L R : ℕ} (x y : Fin L → ℝ) :
    padZero (R := R) (x + y) = padZero x + padZero y := by
  ext k
  simp only [padZero_apply, Pi.add_apply]
  split_ifs <;> simp

/-- Zero-padding commutes with scalar multiplication. -/
@[simp, grind =] theorem padZero_smul {L R : ℕ} (r : ℝ) (x : Fin L → ℝ) :
    padZero (R := R) (r • x) = r • padZero x := by
  ext k
  simp only [padZero_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- `DemazureString.padZero` bundled as an `ℝ`-linear map `(Fin L → ℝ) →ₗ[ℝ] (Fin (L + R) → ℝ)`. -/
def padZeroLinearMap {L R : ℕ} : (Fin L → ℝ) →ₗ[ℝ] (Fin (L + R) → ℝ) where
  toFun := padZero
  map_add' := padZero_add
  map_smul' := padZero_smul

/-- Function application of `DemazureString.padZeroLinearMap`. -/
@[simp, grind =] theorem padZeroLinearMap_apply {L R : ℕ} (x : Fin L → ℝ) :
    padZeroLinearMap (L := L) (R := R) x = padZero x := (rfl)

/-- `DemazureString.padZero` is continuous in the product topology. -/
theorem continuous_padZero (L R : ℕ) : Continuous (padZero (L := L) (R := R)) := by
  refine continuous_pi fun k ↦ ?_
  by_cases hk : (k : ℕ) < L
  · have heq : (fun x : Fin L → ℝ ↦ padZero (R := R) x k) = fun x ↦ x ⟨k, hk⟩ := by
      ext x; simp [padZero_apply, hk]
    rw [heq]
    exact continuous_apply (⟨k, hk⟩ : Fin L)
  · have heq : (fun x : Fin L → ℝ ↦ padZero (R := R) x k) = fun _ ↦ 0 := by
      ext x; simp [padZero_apply, hk]
    rw [heq]
    exact continuous_const

/-- Prefix projection from `Fin (L + R) → ℝ` onto `Fin L → ℝ`. -/
def truncPrefix {L R : ℕ} (y : Fin (L + R) → ℝ) : Fin L → ℝ :=
  fun k ↦ y (Fin.castAdd R k)

/-- Definitional formula for `DemazureString.truncPrefix`. -/
theorem truncPrefix_def {L R : ℕ} (y : Fin (L + R) → ℝ) :
    truncPrefix y = fun k ↦ y (Fin.castAdd R k) := (rfl)

/-- Coordinate evaluation of `DemazureString.truncPrefix`. -/
@[simp, grind =] theorem truncPrefix_apply {L R : ℕ} (y : Fin (L + R) → ℝ) (k : Fin L) :
    truncPrefix y k = y (Fin.castAdd R k) := (rfl)

/-- Prefix projection is a left inverse to zero-padding. -/
@[simp, grind =] theorem truncPrefix_padZero {L R : ℕ} (x : Fin L → ℝ) :
    truncPrefix (padZero (R := R) x) = x := by
  ext k
  simp

/-- `DemazureString.truncPrefix` bundled as an `ℝ`-linear map
`(Fin (L + R) → ℝ) →ₗ[ℝ] (Fin L → ℝ)`. -/
def truncPrefixLinearMap {L R : ℕ} : (Fin (L + R) → ℝ) →ₗ[ℝ] (Fin L → ℝ) where
  toFun := truncPrefix
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Function application of `DemazureString.truncPrefixLinearMap`. -/
@[simp, grind =] theorem truncPrefixLinearMap_apply {L R : ℕ} (y : Fin (L + R) → ℝ) :
    truncPrefixLinearMap (L := L) (R := R) y = truncPrefix y := (rfl)

/-- `DemazureString.truncPrefix` is continuous in the product topology. -/
theorem continuous_truncPrefix (L R : ℕ) : Continuous (truncPrefix (L := L) (R := R)) :=
  continuous_pi fun k ↦ continuous_apply (Fin.castAdd R k)

end Padding

section Cone

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  (P : RootDatum ι X Y) [Finite ι] [P.IsReduced] (b : P.Base)

/-- **String coordinate set** along `ω : List b.support`: real vectors arising as string coordinate
tuples of Lakshmibai--Seshadri paths `π : LSPath P b η` across all dominant weights `η` whose
iterated string head along `ω` is `LSPath.straight η`. -/
def stringCoordinateSet (ω : List b.support) : Set (Fin ω.length → ℝ) :=
  { v | ∃ (η : X) (hη : η ∈ P.dominantChamber b) (π : TauCeti.LSPath P b η),
    (PaperLib.LSPath.crystal hη).stringHeadWord ω π = TauCeti.LSPath.straight η ∧
      ∀ k, v k = ((PaperLib.LSPath.crystal hη).stringCoord ω π k : ℝ) }

/-- Definitional set-builder formula for `DemazureString.stringCoordinateSet`. -/
theorem stringCoordinateSet_def (ω : List b.support) :
    stringCoordinateSet P b ω =
      { v | ∃ (η : X) (hη : η ∈ P.dominantChamber b) (π : TauCeti.LSPath P b η),
        (PaperLib.LSPath.crystal hη).stringHeadWord ω π = TauCeti.LSPath.straight η ∧
          ∀ k, v k = ((PaperLib.LSPath.crystal hη).stringCoord ω π k : ℝ) } := (rfl)

/-- Membership characterization for `DemazureString.stringCoordinateSet`. -/
@[simp, grind =] theorem mem_stringCoordinateSet_iff {ω : List b.support}
    {v : Fin ω.length → ℝ} :
    v ∈ stringCoordinateSet P b ω ↔
      ∃ (η : X) (hη : η ∈ P.dominantChamber b) (π : TauCeti.LSPath P b η),
        (PaperLib.LSPath.crystal hη).stringHeadWord ω π = TauCeti.LSPath.straight η ∧
          ∀ k, v k = ((PaperLib.LSPath.crystal hη).stringCoord ω π k : ℝ) := Iff.rfl

/-- **Littelmann string cone**: topological closure in `Fin ω.length → ℝ` of the convex cone
generated by `stringCoordinateSet P b ω`. -/
def stringCone (ω : List b.support) : Set (Fin ω.length → ℝ) :=
  closure (ConvexCone.hull ℝ (stringCoordinateSet P b ω) : Set (Fin ω.length → ℝ))

/-- Definitional formula for `DemazureString.stringCone`. -/
theorem stringCone_def (ω : List b.support) :
    stringCone P b ω =
      closure (ConvexCone.hull ℝ (stringCoordinateSet P b ω) : Set (Fin ω.length → ℝ)) := (rfl)

omit [Finite ι] [P.IsReduced] in
private theorem zero_mem_dominantChamber : (0 : X) ∈ P.dominantChamber b :=
  (mem_dominantChamber P b (0 : X)).mpr fun i _ ↦ by simp

/-- The zero vector belongs to `stringCone P b ω`. -/
theorem zero_mem_stringCone (ω : List b.support) : (0 : Fin ω.length → ℝ) ∈ stringCone P b ω := by
  have h0 : (0 : Fin ω.length → ℝ) ∈ stringCoordinateSet P b ω := by
    refine ⟨0, zero_mem_dominantChamber P b, TauCeti.LSPath.straight 0, ?_, ?_⟩
    · exact (PaperLib.LSPath.crystal _).stringHeadWord_eq_self_of_forall_e_eq_none ω
        ((PaperLib.LSPath.forall_crystal_e_eq_none_iff _ _).mpr rfl)
    · intro k
      have hcoord :
          (PaperLib.LSPath.crystal (zero_mem_dominantChamber P b)).stringCoord ω
            (TauCeti.LSPath.straight 0) k = 0 :=
        (PaperLib.LSPath.crystal _).stringCoord_eq_zero_of_forall_e_eq_none ω
          ((PaperLib.LSPath.forall_crystal_e_eq_none_iff _ _).mpr rfl) k
      simp [hcoord]
  exact subset_closure (ConvexCone.subset_hull h0)

/-- Every vector in `stringCone P b ω` has nonnegative coordinates. -/
theorem nonneg_of_mem_stringCone {ω : List b.support} {x : Fin ω.length → ℝ}
    (hx : x ∈ stringCone P b ω) (k : Fin ω.length) : 0 ≤ x k := by
  let Cpos : ConvexCone ℝ (Fin ω.length → ℝ) :=
    { carrier := { v | ∀ j, 0 ≤ v j }
      smul_mem' := fun _ hc _ hv j ↦ mul_nonneg hc.le (hv j)
      add_mem' := fun _ hx' _ hy' j ↦ add_nonneg (hx' j) (hy' j) }
  have hsub : (ConvexCone.hull ℝ (stringCoordinateSet P b ω) : Set (Fin ω.length → ℝ)) ⊆ Cpos :=
    ConvexCone.hull_min fun v ⟨η, hη, π, _, hv⟩ j ↦ by
      rw [hv j]; exact Nat.cast_nonneg _
  have hclosed : IsClosed (Cpos : Set (Fin ω.length → ℝ)) := by
    change IsClosed { v : Fin ω.length → ℝ | ∀ j, 0 ≤ v j }
    have heq : { v : Fin ω.length → ℝ | ∀ j, 0 ≤ v j } = ⋂ j, { v | 0 ≤ v j } := by
      ext v; simp
    rw [heq]
    exact isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j)
  exact (hclosed.closure_subset_iff.mpr hsub) hx k

/-- `stringCone P b ω` is convex over `ℝ`. -/
theorem convex_stringCone (ω : List b.support) : Convex ℝ (stringCone P b ω) :=
  (ConvexCone.hull ℝ (stringCoordinateSet P b ω)).convex.closure

/-- `stringCone P b ω` is closed in `Fin ω.length → ℝ`. -/
theorem isClosed_stringCone (ω : List b.support) : IsClosed (stringCone P b ω) :=
  isClosed_closure

/-- `stringCone P b ω` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_stringCone {ω : List b.support} {r : ℝ} (hr : 0 ≤ r)
    {x : Fin ω.length → ℝ} (hx : x ∈ stringCone P b ω) :
    r • x ∈ stringCone P b ω := by
  rcases hr.eq_or_lt with rfl | hrpos
  · simpa using zero_mem_stringCone P b ω
  · have hsub : (fun y : Fin ω.length → ℝ ↦ r • y) ''
        (ConvexCone.hull ℝ (stringCoordinateSet P b ω) : Set (Fin ω.length → ℝ)) ⊆
        (ConvexCone.hull ℝ (stringCoordinateSet P b ω) : Set (Fin ω.length → ℝ)) := by
      rintro _ ⟨y, hy, rfl⟩
      exact (ConvexCone.hull ℝ (stringCoordinateSet P b ω)).smul_mem hrpos hy
    have himg : r • x ∈ (fun y : Fin ω.length → ℝ ↦ r • y) '' stringCone P b ω :=
      ⟨x, hx, rfl⟩
    exact closure_mono hsub
      (image_closure_subset_closure_image (continuous_const_smul r) himg)

/-- `stringCone P b ω` is closed under vector addition. -/
theorem add_mem_stringCone {ω : List b.support} {x y : Fin ω.length → ℝ}
    (hx : x ∈ stringCone P b ω) (hy : y ∈ stringCone P b ω) :
    x + y ∈ stringCone P b ω := by
  let S : Set (Fin ω.length → ℝ) := (ConvexCone.hull ℝ (stringCoordinateSet P b ω) : Set _)
  have hxy : (x, y) ∈ closure (S ×ˢ S) := by
    rw [closure_prod_eq]
    exact ⟨hx, hy⟩
  have hsub : (fun p : (Fin ω.length → ℝ) × (Fin ω.length → ℝ) ↦ p.1 + p.2) '' (S ×ˢ S) ⊆ S := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact (ConvexCone.hull ℝ (stringCoordinateSet P b ω)).add_mem hu hv
  exact closure_mono hsub (image_closure_subset_closure_image continuous_add ⟨(x, y), hxy, rfl⟩)

/-- Every crystal element `π : LSPath P b η` with `stringHeadWord ω π = straight η` yields a point
in `stringCone P b ω`. -/
theorem stringCoord_mem_stringCone {ω : List b.support} {η : X} (hη : η ∈ P.dominantChamber b)
    (π : TauCeti.LSPath P b η)
    (hhead : (PaperLib.LSPath.crystal hη).stringHeadWord ω π = TauCeti.LSPath.straight η) :
    (fun k : Fin ω.length ↦ ((PaperLib.LSPath.crystal hη).stringCoord ω π k : ℝ)) ∈
      stringCone P b ω :=
  subset_closure (ConvexCone.subset_hull ⟨η, hη, π, hhead, fun _ ↦ rfl⟩)

end Cone

/-! ### Highest-weight region, string polytope, and Demazure string polytope -/

section HighestWeightRegion

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  (P : RootDatum ι X Y) (b : P.Base)

/-- **Highest-weight inequality region**: upper-triangular coroot half-space intersection cutting
out `stringPolytope P b ω η` inside `stringCone P b ω`. -/
def highestWeightRegion (ω : List b.support) (η : X) : Set (Fin ω.length → ℝ) :=
  { x | ∀ k : Fin ω.length,
    x k ≤ (P.coroot' (ω[k] : ι) η : ℝ) -
      ∑ j ∈ Finset.univ.filter (k < ·),
        (P.coroot' (ω[k] : ι) (P.root (ω[j] : ι)) : ℝ) * x j }

/-- Definitional set-builder formula for `DemazureString.highestWeightRegion`. -/
theorem highestWeightRegion_def (ω : List b.support) (η : X) :
    highestWeightRegion P b ω η =
      { x | ∀ k : Fin ω.length,
        x k ≤ (P.coroot' (ω[k] : ι) η : ℝ) -
          ∑ j ∈ Finset.univ.filter (k < ·),
            (P.coroot' (ω[k] : ι) (P.root (ω[j] : ι)) : ℝ) * x j } := (rfl)

/-- Membership characterization for `DemazureString.highestWeightRegion`. -/
@[simp, grind =] theorem mem_highestWeightRegion_iff {ω : List b.support} {η : X}
    {x : Fin ω.length → ℝ} :
    x ∈ highestWeightRegion P b ω η ↔
      ∀ k : Fin ω.length,
        x k ≤ (P.coroot' (ω[k] : ι) η : ℝ) -
          ∑ j ∈ Finset.univ.filter (k < ·),
            (P.coroot' (ω[k] : ι) (P.root (ω[j] : ι)) : ℝ) * x j := Iff.rfl

/-- `highestWeightRegion P b ω η` is closed in `Fin ω.length → ℝ`. -/
theorem isClosed_highestWeightRegion (ω : List b.support) (η : X) :
    IsClosed (highestWeightRegion P b ω η) := by
  have heq : highestWeightRegion P b ω η =
      ⋂ k : Fin ω.length,
        { x : Fin ω.length → ℝ |
          x k ≤ (P.coroot' (ω[k] : ι) η : ℝ) -
            ∑ j ∈ Finset.univ.filter (k < ·),
              (P.coroot' (ω[k] : ι) (P.root (ω[j] : ι)) : ℝ) * x j } := by
    ext x; simp
  rw [heq]
  refine isClosed_iInter fun k ↦ isClosed_le (continuous_apply k) ?_
  exact by fun_prop

/-- `highestWeightRegion P b ω η` is convex over `ℝ`. -/
theorem convex_highestWeightRegion (ω : List b.support) (η : X) :
    Convex ℝ (highestWeightRegion P b ω η) := by
  intro x hx y hy a b' ha hb hab k
  have hxk := hx k
  have hyk := hy k
  have hmulx := mul_le_mul_of_nonneg_left hxk ha
  have hmuly := mul_le_mul_of_nonneg_left hyk hb
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hsum :
      ∑ j ∈ Finset.univ.filter (k < ·),
        (P.coroot' (ω[k] : ι) (P.root (ω[j] : ι)) : ℝ) * (a * x j + b' * y j) =
      a * (∑ j ∈ Finset.univ.filter (k < ·),
        (P.coroot' (ω[k] : ι) (P.root (ω[j] : ι)) : ℝ) * x j) +
      b' * (∑ j ∈ Finset.univ.filter (k < ·),
        (P.coroot' (ω[k] : ι) (P.root (ω[j] : ι)) : ℝ) * y j) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hcomb : a * (P.coroot' (ω[k] : ι) η : ℝ) + b' * (P.coroot' (ω[k] : ι) η : ℝ) =
      (P.coroot' (ω[k] : ι) η : ℝ) := by
    rw [← add_mul, hab, one_mul]
  rw [hsum]
  nlinarith

/-- For dominant `η ∈ P.dominantChamber b`, the zero vector lies in
`highestWeightRegion P b ω η`. -/
theorem zero_mem_highestWeightRegion {ω : List b.support} {η : X}
    (hη : η ∈ P.dominantChamber b) :
    (0 : Fin ω.length → ℝ) ∈ highestWeightRegion P b ω η := by
  intro k
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero]
  exact_mod_cast (mem_dominantChamber P b η).mp hη (ω[k] : ι) ω[k].property

/-- `highestWeightRegion` is additive in `(x, η)`: summing elements for `η₁` and `η₂` gives an
element for `η₁ + η₂`. -/
theorem add_mem_highestWeightRegion {ω : List b.support} {η₁ η₂ : X}
    {x y : Fin ω.length → ℝ} (hx : x ∈ highestWeightRegion P b ω η₁)
    (hy : y ∈ highestWeightRegion P b ω η₂) :
    x + y ∈ highestWeightRegion P b ω (η₁ + η₂) := by
  intro k
  have hxk := hx k
  have hyk := hy k
  simp only [Pi.add_apply, map_add, Int.cast_add, mul_add, Finset.sum_add_distrib]
  linarith

/-- Zero-padding `x : Fin ω.length → ℝ` to `Fin (ω ++ tail).length → ℝ` preserves membership in
`highestWeightRegion` for dominant `η ∈ P.dominantChamber b`. -/
theorem mem_highestWeightRegion_padZero_iff (ω tail : List b.support) {η : X}
    (hη : η ∈ P.dominantChamber b) (x : Fin ω.length → ℝ) :
    (fun k : Fin (ω ++ tail).length ↦
      if hk : (k : ℕ) < ω.length then x ⟨k, hk⟩ else 0) ∈
        highestWeightRegion P b (ω ++ tail) η ↔
      x ∈ highestWeightRegion P b ω η := by
  let y : Fin (ω ++ tail).length → ℝ :=
    fun k ↦ if hk : (k : ℕ) < ω.length then x ⟨k, hk⟩ else 0
  change (∀ k : Fin (ω ++ tail).length, y k ≤ _) ↔ _
  constructor
  · intro hy k
    let k' : Fin (ω ++ tail).length := k.castLE (by simp)
    have hyk := hy k'
    have hsum :
        ∑ j ∈ Finset.univ.filter (k' < ·),
          (P.coroot' ((ω ++ tail)[k'] : ι) (P.root ((ω ++ tail)[j] : ι)) : ℝ) * y j =
        ∑ j ∈ Finset.univ.filter (k < ·),
          (P.coroot' (ω[k] : ι) (P.root (ω[j] : ι)) : ℝ) * x j := by
      let emb : Fin ω.length ↪ Fin (ω ++ tail).length :=
        ⟨Fin.castLE (by simp), fun a b hab ↦ Fin.ext (by simpa using congrArg Fin.val hab)⟩
      have heq :
          (Finset.univ.filter (k' < ·)).filter (fun j : Fin (ω ++ tail).length ↦
            (j : ℕ) < ω.length) = (Finset.univ.filter (k < ·)).map emb := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
        constructor
        · rintro ⟨hkj, hj⟩
          refine ⟨⟨j.val, hj⟩, ?_, Fin.ext rfl⟩
          exact hkj
        · rintro ⟨j', hkj', rfl⟩
          exact ⟨hkj', j'.isLt⟩
      rw [← Finset.sum_filter_of_ne (p := fun j : Fin (ω ++ tail).length ↦ (j : ℕ) < ω.length)]
      · rw [heq, Finset.sum_map]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hk'_elem : (ω ++ tail)[k'] = ω[k] := by
          exact List.getElem_append_left k.isLt
        have hj_elem : (ω ++ tail)[emb j] = ω[j] := by
          exact List.getElem_append_left j.isLt
        have hyj : y (emb j) = x j := by
          dsimp only [y, emb]
          split_ifs with h
          · exact congrArg x (Fin.ext rfl)
          · exact absurd j.isLt h
        rw [hk'_elem, hj_elem, hyj]
      · intro j _ hjnot
        by_contra hlt
        dsimp only [y] at hjnot
        simp [hlt] at hjnot
    have hk'_elem : (ω ++ tail)[k'] = ω[k] := by
      exact List.getElem_append_left k.isLt
    have hyk' : y k' = x k := by
      dsimp only [y, k']
      split_ifs with h
      · exact congrArg x (Fin.ext rfl)
      · exact absurd k.isLt h
    rw [hyk', hsum, hk'_elem] at hyk
    exact hyk
  · intro hx k
    by_cases hk : (k : ℕ) < ω.length
    · let k₀ : Fin ω.length := ⟨k.val, hk⟩
      have hxk := hx k₀
      have hsum :
          ∑ j ∈ Finset.univ.filter (k < ·),
            (P.coroot' ((ω ++ tail)[k] : ι) (P.root ((ω ++ tail)[j] : ι)) : ℝ) * y j =
          ∑ j ∈ Finset.univ.filter (k₀ < ·),
            (P.coroot' (ω[k₀] : ι) (P.root (ω[j] : ι)) : ℝ) * x j := by
        let emb : Fin ω.length ↪ Fin (ω ++ tail).length :=
          ⟨Fin.castLE (by simp), fun a b hab ↦ Fin.ext (by simpa using congrArg Fin.val hab)⟩
        have heq :
            (Finset.univ.filter (k < ·)).filter (fun j : Fin (ω ++ tail).length ↦
              (j : ℕ) < ω.length) = (Finset.univ.filter (k₀ < ·)).map emb := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
          constructor
          · rintro ⟨hkj, hj⟩
            exact ⟨⟨j.val, hj⟩, hkj, Fin.ext rfl⟩
          · rintro ⟨j', hkj', rfl⟩
            exact ⟨hkj', j'.isLt⟩
        rw [← Finset.sum_filter_of_ne
          (p := fun j : Fin (ω ++ tail).length ↦ (j : ℕ) < ω.length)]
        · rw [heq, Finset.sum_map]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hk_elem : (ω ++ tail)[k] = ω[k₀] := by
            exact List.getElem_append_left hk
          have hj_elem : (ω ++ tail)[emb j] = ω[j] := by
            exact List.getElem_append_left j.isLt
          have hyj : y (emb j) = x j := by
            dsimp only [y, emb]
            split_ifs with h
            · exact congrArg x (Fin.ext rfl)
            · exact absurd j.isLt h
          rw [hk_elem, hj_elem, hyj]
        · intro j _ hjnot
          by_contra hlt
          dsimp only [y] at hjnot
          simp [hlt] at hjnot
      have hk_elem : (ω ++ tail)[k] = ω[k₀] := by
        exact List.getElem_append_left hk
      have hyk : y k = x k₀ := by
        dsimp only [y]
        split_ifs
        exact congrArg x (Fin.ext rfl)
      rw [hyk, hsum, hk_elem]
      exact hxk
    · have hsum0 :
          ∑ j ∈ Finset.univ.filter (k < ·),
            (P.coroot' ((ω ++ tail)[k] : ι) (P.root ((ω ++ tail)[j] : ι)) : ℝ) * y j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hlt : (k : ℕ) < (j : ℕ) := (Finset.mem_filter.mp hj).2
        have hjnot : ¬ (j : ℕ) < ω.length := by omega
        dsimp only [y]
        split_ifs
        exact mul_zero _
      have hyk : y k = 0 := by
        dsimp only [y]
        split_ifs
        rfl
      rw [hyk, hsum0, sub_zero]
      exact_mod_cast (mem_dominantChamber P b η).mp hη ((ω ++ tail)[k] : ι) (ω ++ tail)[k].property

end HighestWeightRegion

section Polytopes

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  (P : RootDatum ι X Y) [Finite ι] [P.IsReduced] (b : P.Base)

/-- **Littelmann string polytope**: intersection of `stringCone P b ω` with
`highestWeightRegion P b ω η`. -/
def stringPolytope (ω : List b.support) (η : X) : Set (Fin ω.length → ℝ) :=
  stringCone P b ω ∩ highestWeightRegion P b ω η

/-- Definitional intersection formula for `DemazureString.stringPolytope`. -/
theorem stringPolytope_def (ω : List b.support) (η : X) :
    stringPolytope P b ω η = stringCone P b ω ∩ highestWeightRegion P b ω η := (rfl)

/-- Membership characterization for `DemazureString.stringPolytope`. -/
@[simp, grind =] theorem mem_stringPolytope_iff {ω : List b.support} {η : X}
    {x : Fin ω.length → ℝ} :
    x ∈ stringPolytope P b ω η ↔ x ∈ stringCone P b ω ∧ x ∈ highestWeightRegion P b ω η :=
  Iff.rfl

/-- `stringPolytope P b ω η` is closed in `Fin ω.length → ℝ`. -/
theorem isClosed_stringPolytope (ω : List b.support) (η : X) :
    IsClosed (stringPolytope P b ω η) :=
  (isClosed_stringCone P b ω).inter (isClosed_highestWeightRegion P b ω η)

/-- `stringPolytope P b ω η` is convex over `ℝ`. -/
theorem convex_stringPolytope (ω : List b.support) (η : X) :
    Convex ℝ (stringPolytope P b ω η) :=
  (convex_stringCone P b ω).inter (convex_highestWeightRegion P b ω η)

/-- Backward induction uniform coordinate bound on `stringPolytope P b ω η`. -/
theorem exists_coord_bound_stringPolytope (ω : List b.support) (η : X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ stringPolytope P b ω η, ∀ k : Fin ω.length, x k ≤ C := by
  have hstep : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ stringPolytope P b ω η, ∀ k : Fin ω.length, ω.length - m ≤ k.val → x k ≤ C := by
    intro m
    induction m with
    | zero =>
      refine ⟨0, le_rfl, fun x _ k hk ↦ False.elim ?_⟩
      omega
    | succ m ih =>
      obtain ⟨C₀, hC₀, hbound⟩ := ih
      let B : Fin ω.length → ℝ := fun k ↦
        |(P.coroot' (ω[k] : ι) η : ℝ)| +
          ∑ j : Fin ω.length, |(P.coroot' (ω[k] : ι) (P.root (ω[j] : ι)) : ℝ)| * C₀
      refine ⟨max C₀ (∑ k : Fin ω.length, B k), le_max_of_le_left hC₀, fun x hx k hk ↦ ?_⟩
      by_cases hkm : ω.length - m ≤ k.val
      · exact (hbound x hx k hkm).trans (le_max_left _ _)
      · have hxk := hx.2 k
        have hposj : ∀ j ∈ Finset.univ.filter (k < ·), 0 ≤ x j := fun j _ ↦
          nonneg_of_mem_stringCone P b hx.1 j
        have hle_j : ∀ j ∈ Finset.univ.filter (k < ·), x j ≤ C₀ := fun j hj ↦ by
          have hlt : k.val < j.val := (Finset.mem_filter.mp hj).2
          exact hbound x hx j (by omega)
        have hterm : ∀ j ∈ Finset.univ.filter (k < ·),
            -((P.coroot' (ω[k] : ι) (P.root (ω[j] : ι)) : ℝ) * x j) ≤
              |(P.coroot' (ω[k] : ι) (P.root (ω[j] : ι)) : ℝ)| * C₀ := by
          intro j hj
          have h1 : -((P.coroot' (ω[k] : ι) (P.root (ω[j] : ι)) : ℝ) * x j) ≤
              |(P.coroot' (ω[k] : ι) (P.root (ω[j] : ι)) : ℝ) * x j| := neg_le_abs _
          rw [abs_mul, abs_of_nonneg (hposj j hj)] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left (hle_j j hj) (abs_nonneg _))
        have hsum1 :
            -(∑ j ∈ Finset.univ.filter (k < ·),
                (P.coroot' (ω[k] : ι) (P.root (ω[j] : ι)) : ℝ) * x j) ≤
              ∑ j ∈ Finset.univ.filter (k < ·),
                |(P.coroot' (ω[k] : ι) (P.root (ω[j] : ι)) : ℝ)| * C₀ := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_le_sum hterm
        have hsum2 :
            ∑ j ∈ Finset.univ.filter (k < ·),
              |(P.coroot' (ω[k] : ι) (P.root (ω[j] : ι)) : ℝ)| * C₀ ≤
            ∑ j : Fin ω.length,
              |(P.coroot' (ω[k] : ι) (P.root (ω[j] : ι)) : ℝ)| * C₀ :=
          Finset.sum_le_univ_sum_of_nonneg fun j ↦ mul_nonneg (abs_nonneg _) hC₀
        have hBk : B k ≤ ∑ i : Fin ω.length, B i :=
          Finset.single_le_sum (f := B) (fun i _ ↦ add_nonneg (abs_nonneg _)
            (Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) hC₀)) (Finset.mem_univ k)
        have hkB : x k ≤ B k := by
          have hc : (P.coroot' (ω[k] : ι) η : ℝ) ≤ |(P.coroot' (ω[k] : ι) η : ℝ)| := le_abs_self _
          dsimp only [B]
          linarith
        exact hkB.trans (hBk.trans (le_max_right _ _))
  obtain ⟨C, hC, h⟩ := hstep ω.length
  exact ⟨C, hC, fun x hx k ↦ h x hx k (by omega)⟩

/-- `stringPolytope P b ω η` is compact in `Fin ω.length → ℝ`. -/
theorem isCompact_stringPolytope (ω : List b.support) (η : X) :
    IsCompact (stringPolytope P b ω η) := by
  obtain ⟨C, _, hC⟩ := exists_coord_bound_stringPolytope P b ω η
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin ω.length ↦ Set.Icc (0 : ℝ) C) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hbox.of_isClosed_subset (isClosed_stringPolytope P b ω η) fun x hx k _ ↦ ?_
  exact ⟨nonneg_of_mem_stringCone P b hx.1 k, hC x hx k⟩

/-- For dominant `η ∈ P.dominantChamber b`, the zero vector lies in `stringPolytope P b ω η`. -/
theorem zero_mem_stringPolytope {ω : List b.support} {η : X} (hη : η ∈ P.dominantChamber b) :
    (0 : Fin ω.length → ℝ) ∈ stringPolytope P b ω η :=
  ⟨zero_mem_stringCone P b ω, zero_mem_highestWeightRegion P b hη⟩

/-- Minkowski additivity of `stringPolytope`: `Δ_ω(η₁) + Δ_ω(η₂) ⊆ Δ_ω(η₁ + η₂)`. -/
theorem add_mem_stringPolytope {ω : List b.support} {η₁ η₂ : X} {x y : Fin ω.length → ℝ}
    (hx : x ∈ stringPolytope P b ω η₁) (hy : y ∈ stringPolytope P b ω η₂) :
    x + y ∈ stringPolytope P b ω (η₁ + η₂) :=
  ⟨add_mem_stringCone P b hx.1 hy.1, add_mem_highestWeightRegion P b hx.2 hy.2⟩

/-- Every LS path `π : LSPath P b η` with `stringHeadWord ω π = straight η` gives a lattice point
in `stringPolytope P b ω η`. -/
theorem stringCoord_mem_stringPolytope {ω : List b.support} {η : X}
    (hη : η ∈ P.dominantChamber b) (π : TauCeti.LSPath P b η)
    (hhead : (PaperLib.LSPath.crystal hη).stringHeadWord ω π = TauCeti.LSPath.straight η) :
    (fun k : Fin ω.length ↦ ((PaperLib.LSPath.crystal hη).stringCoord ω π k : ℝ)) ∈
      stringPolytope P b ω η := by
  refine ⟨stringCoord_mem_stringCone P b hη π hhead, fun k ↦ ?_⟩
  have hle := (PaperLib.LSPath.crystal hη).coroot'_stringCoord_le_of_stringHeadWord_eq
    hhead (PaperLib.LSPath.crystal_wt_straight hη) k
  dsimp only
  exact_mod_cast hle

/-- **Demazure string polytope**: slice of `stringPolytope P b (ω ++ tail) η` obtained by setting
all trailing coordinates `k ≥ ω.length` to `0`. -/
def demazureStringPolytope (ω tail : List b.support) (η : X) : Set (Fin ω.length → ℝ) :=
  { x | (fun k : Fin (ω ++ tail).length ↦
    if hk : (k : ℕ) < ω.length then x ⟨k, hk⟩ else 0) ∈ stringPolytope P b (ω ++ tail) η }

/-- Definitional set-builder formula for `DemazureString.demazureStringPolytope`. -/
theorem demazureStringPolytope_def (ω tail : List b.support) (η : X) :
    demazureStringPolytope P b ω tail η =
      { x | (fun k : Fin (ω ++ tail).length ↦
        if hk : (k : ℕ) < ω.length then x ⟨k, hk⟩ else 0) ∈
          stringPolytope P b (ω ++ tail) η } := (rfl)

/-- Membership characterization for `DemazureString.demazureStringPolytope`. -/
@[simp, grind =] theorem mem_demazureStringPolytope_iff {ω tail : List b.support} {η : X}
    {x : Fin ω.length → ℝ} :
    x ∈ demazureStringPolytope P b ω tail η ↔
      (fun k : Fin (ω ++ tail).length ↦
        if hk : (k : ℕ) < ω.length then x ⟨k, hk⟩ else 0) ∈
          stringPolytope P b (ω ++ tail) η := Iff.rfl

/-- **Projected string polytope**: image of `stringPolytope P b (ω ++ tail) η` under projection
onto the prefix coordinates `Fin ω.length`. -/
def projectedStringPolytope (ω tail : List b.support) (η : X) : Set (Fin ω.length → ℝ) :=
  (fun y : Fin (ω ++ tail).length → ℝ ↦
    fun k : Fin ω.length ↦ y (Fin.castLE (by simp) k)) ''
      stringPolytope P b (ω ++ tail) η

/-- Definitional image formula for `DemazureString.projectedStringPolytope`. -/
theorem projectedStringPolytope_def (ω tail : List b.support) (η : X) :
    projectedStringPolytope P b ω tail η =
      (fun y : Fin (ω ++ tail).length → ℝ ↦
        fun k : Fin ω.length ↦ y (Fin.castLE (by simp) k)) ''
          stringPolytope P b (ω ++ tail) η := (rfl)

/-- Membership characterization for `DemazureString.projectedStringPolytope`. -/
@[simp, grind =] theorem mem_projectedStringPolytope_iff {ω tail : List b.support} {η : X}
    {x : Fin ω.length → ℝ} :
    x ∈ projectedStringPolytope P b ω tail η ↔
      ∃ y ∈ stringPolytope P b (ω ++ tail) η,
        (fun k : Fin ω.length ↦ y (Fin.castLE (by simp) k)) = x := Iff.rfl

/-- The Demazure slice `demazureStringPolytope` is contained in `projectedStringPolytope`. -/
theorem demazureStringPolytope_subset_projectedStringPolytope (ω tail : List b.support) (η : X) :
    demazureStringPolytope P b ω tail η ⊆ projectedStringPolytope P b ω tail η := by
  intro x hx
  refine ⟨fun k : Fin (ω ++ tail).length ↦
    if hk : (k : ℕ) < ω.length then x ⟨k, hk⟩ else 0, hx, ?_⟩
  ext k
  simp

/-- For dominant `η ∈ P.dominantChamber b`, the zero vector lies in
`demazureStringPolytope P b ω tail η`. -/
theorem zero_mem_demazureStringPolytope {ω tail : List b.support} {η : X}
    (hη : η ∈ P.dominantChamber b) :
    (0 : Fin ω.length → ℝ) ∈ demazureStringPolytope P b ω tail η := by
  have hz : (fun k : Fin (ω ++ tail).length ↦
      if hk : (k : ℕ) < ω.length then (0 : Fin ω.length → ℝ) ⟨k, hk⟩ else 0) = 0 := by
    ext k; simp
  rw [mem_demazureStringPolytope_iff, hz]
  exact zero_mem_stringPolytope P b hη

/-- Minkowski additivity of `demazureStringPolytope`: adding points for `η₁` and `η₂` gives a point
for `η₁ + η₂`. -/
theorem add_mem_demazureStringPolytope {ω tail : List b.support} {η₁ η₂ : X}
    {x y : Fin ω.length → ℝ} (hx : x ∈ demazureStringPolytope P b ω tail η₁)
    (hy : y ∈ demazureStringPolytope P b ω tail η₂) :
    x + y ∈ demazureStringPolytope P b ω tail (η₁ + η₂) := by
  have hadd :
      (fun k : Fin (ω ++ tail).length ↦
        if hk : (k : ℕ) < ω.length then (x + y) ⟨k, hk⟩ else 0) =
      (fun k : Fin (ω ++ tail).length ↦
        if hk : (k : ℕ) < ω.length then x ⟨k, hk⟩ else 0) +
      (fun k : Fin (ω ++ tail).length ↦
        if hk : (k : ℕ) < ω.length then y ⟨k, hk⟩ else 0) := by
    ext k
    simp only [Pi.add_apply]
    split_ifs <;> simp
  rw [mem_demazureStringPolytope_iff, hadd]
  exact add_mem_stringPolytope P b hx hy

private def padZeroAppendLinearMap {α : Type*} (ω tail : List α) :
    (Fin ω.length → ℝ) →ₗ[ℝ] (Fin (ω ++ tail).length → ℝ) where
  toFun x k := if hk : (k : ℕ) < ω.length then x ⟨k, hk⟩ else 0
  map_add' x y := by
    ext k
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' r x := by
    ext k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

private theorem continuous_padZeroAppend {α : Type*} (ω tail : List α) :
    Continuous (padZeroAppendLinearMap ω tail) := by
  refine continuous_pi fun k ↦ ?_
  by_cases hk : (k : ℕ) < ω.length
  · have heq : (fun x : Fin ω.length → ℝ ↦ padZeroAppendLinearMap ω tail x k) =
        fun x ↦ x ⟨k, hk⟩ := by
      ext x; simp [padZeroAppendLinearMap, hk]
    rw [heq]
    exact continuous_apply (⟨k, hk⟩ : Fin ω.length)
  · have heq : (fun x : Fin ω.length → ℝ ↦ padZeroAppendLinearMap ω tail x k) =
        fun _ ↦ 0 := by
      ext x; simp [padZeroAppendLinearMap, hk]
    rw [heq]
    exact continuous_const

/-- `demazureStringPolytope P b ω tail η` is closed in `Fin ω.length → ℝ`. -/
theorem isClosed_demazureStringPolytope (ω tail : List b.support) (η : X) :
    IsClosed (demazureStringPolytope P b ω tail η) :=
  (isClosed_stringPolytope P b (ω ++ tail) η).preimage (continuous_padZeroAppend ω tail)

/-- `demazureStringPolytope P b ω tail η` is convex over `ℝ`. -/
theorem convex_demazureStringPolytope (ω tail : List b.support) (η : X) :
    Convex ℝ (demazureStringPolytope P b ω tail η) :=
  (convex_stringPolytope P b (ω ++ tail) η).linear_preimage (padZeroAppendLinearMap ω tail)

/-- `projectedStringPolytope P b ω tail η` is compact in `Fin ω.length → ℝ`. -/
theorem isCompact_projectedStringPolytope (ω tail : List b.support) (η : X) :
    IsCompact (projectedStringPolytope P b ω tail η) := by
  refine (isCompact_stringPolytope P b (ω ++ tail) η).image ?_
  exact continuous_pi fun k ↦ continuous_apply (Fin.castLE (by simp) k)

/-- `demazureStringPolytope P b ω tail η` is compact in `Fin ω.length → ℝ`. -/
theorem isCompact_demazureStringPolytope (ω tail : List b.support) (η : X) :
    IsCompact (demazureStringPolytope P b ω tail η) :=
  (isCompact_projectedStringPolytope P b ω tail η).of_isClosed_subset
    (isClosed_demazureStringPolytope P b ω tail η)
    (demazureStringPolytope_subset_projectedStringPolytope P b ω tail η)

/-- **Demazure LS path crystal coordinates lie in the Demazure string polytope**: for any
dominant `η`, reduced longest-element extension `ω ++ tail`, and `π ∈ crystalDemazureSet η
(wordProd ω)`, the prefix string coordinates of `π` along `ω` belong to
`demazureStringPolytope P b ω tail η`. -/
theorem stringCoord_mem_demazureStringPolytope {ω tail : List b.support} {η : X}
    (hη : η ∈ P.dominantChamber b)
    (hred : (TauCeti.weylCoxeterSystem P b).IsReduced (ω ++ tail))
    (hlong : (TauCeti.weylCoxeterSystem P b).wordProd (ω ++ tail) =
      PaperLib.LSPath.longestWeyl P b)
    {π : TauCeti.LSPath P b η}
    (hπ : π ∈ TauCeti.LSPath.crystalDemazureSet (P := P) (b := b) η
      ((TauCeti.weylCoxeterSystem P b).wordProd ω)) :
    (fun k : Fin ω.length ↦ ((PaperLib.LSPath.crystal hη).stringCoord ω π k : ℝ)) ∈
      demazureStringPolytope P b ω tail η := by
  have htail :=
    (TauCeti.LSPath.mem_crystalDemazureSet_iff_stringCoord_tail_eq_zero hη hred hlong π).mp hπ
  have heq :
      (fun k : Fin (ω ++ tail).length ↦
        if hk : (k : ℕ) < ω.length then
          ((PaperLib.LSPath.crystal hη).stringCoord ω π ⟨k, hk⟩ : ℝ)
        else 0) =
      (fun k : Fin (ω ++ tail).length ↦
        ((PaperLib.LSPath.crystal hη).stringCoord (ω ++ tail) π k : ℝ)) := by
    ext k
    by_cases hk : (k : ℕ) < ω.length
    · split_ifs
      let k₀ : Fin ω.length := ⟨k.val, hk⟩
      have hk_eq : k = (k₀.castAdd tail.length).cast List.length_append.symm := Fin.ext rfl
      conv_rhs => rw [hk_eq, (PaperLib.LSPath.crystal hη).stringCoord_append_left ω tail π k₀]
    · split_ifs
      simp [htail k (Nat.le_of_not_lt hk)]
  rw [mem_demazureStringPolytope_iff, heq]
  exact stringCoord_mem_stringPolytope P b hη π
    (TauCeti.LSPath.stringHeadWord_eq_straight_of_isLongest hη hlong π)

end Polytopes

/-! ### Domain-authentic non-vacuity and sharpness witnesses -/

section Witnesses

open TauCeti.DynkinType PaperLib.LSPath TauCeti.NormalCrystal
open TauCeti.LSPath

private theorem eq_typeA1SimpleRoot_aux (i : (typeASimplyConnectedBase 1).support) :
    i = typeA1SimpleRoot := by
  apply Subtype.ext
  apply Fin.ext
  have hi := mem_typeASimplyConnectedBase_support.mp i.property
  have ha : (typeA1SimpleRoot.val : ℕ) = 0 := by
    rw [typeA1SimpleRoot_def]
    exact typeASimpleIndex_val 0
  omega

private theorem typeA1SimpleRoot_root_aux :
    (typeASimplyConnectedRootDatum 1).root typeA1SimpleRoot = fun _ ↦ 2 := by
  ext k; fin_cases k; rw [typeA1SimpleRoot_def, root_typeASimpleIndex]; decide

private theorem typeA1SimpleRoot_coroot'_aux (w : Fin 1 → ℤ) :
    (typeASimplyConnectedRootDatum 1).coroot' typeA1SimpleRoot w = w 0 := by
  change (typeASimplyConnectedRootDatum 1).toLinearMap w
    ((typeASimplyConnectedRootDatum 1).coroot typeA1SimpleRoot) = w 0
  rw [toLinearMap_typeASimplyConnectedRootDatum, typeA1SimpleRoot_def, coroot_typeASimpleIndex,
    dotProduct_single, mul_one]

private noncomputable def halfPathA1 :
    TauCeti.LSPath (typeASimplyConnectedRootDatum 1) (typeASimplyConnectedBase 1)
      (Pi.single 0 2) :=
  simple typeA1SimpleRoot (by rw [typeA1SimpleRoot_coroot'_aux]; decide) (1 / 2)
    (by norm_num) (by norm_num) ⟨1, by rw [typeA1SimpleRoot_coroot'_aux]; norm_num⟩

private theorem stringCoord_halfPathA1 :
    (crystal typeA1_two_mem_dominantChamber).stringHeadWord [typeA1SimpleRoot] halfPathA1 =
        straight (Pi.single 0 2) ∧
      (crystal typeA1_two_mem_dominantChamber).stringCoord [typeA1SimpleRoot] halfPathA1 0 =
        1 := by
  have he_all : ∀ i : (typeASimplyConnectedBase 1).support,
      (crystal typeA1_two_mem_dominantChamber).e i
        ((crystal typeA1_two_mem_dominantChamber).stringHead typeA1SimpleRoot halfPathA1) =
          none := fun i ↦ by
    rw [eq_typeA1SimpleRoot_aux i, e_stringHead]
  have hhead :
      (crystal typeA1_two_mem_dominantChamber).stringHead typeA1SimpleRoot halfPathA1 =
        straight (Pi.single 0 2) :=
    (forall_crystal_e_eq_none_iff typeA1_two_mem_dominantChamber _).mp he_all
  refine ⟨by simpa using hhead, ?_⟩
  have hwt_half :
      (crystal typeA1_two_mem_dominantChamber).wt halfPathA1 = 0 := by
    have hrat := ratWeightMap_crystal_wt typeA1_two_mem_dominantChamber halfPathA1
    have hend :
        (halfPathA1.toPLPath ℚ (ratWeightMap (typeASimplyConnectedRootDatum 1))).endpoint = 0 := by
      simp only [halfPathA1, toPLPath_simple, TauCeti.PLPath.endpoint_ofSegments, List.sum_cons,
        List.sum_nil, add_zero, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
      have hrefl :
          (TauCeti.weylCoxeterSystem (typeASimplyConnectedRootDatum 1)
            (typeASimplyConnectedBase 1)).simple typeA1SimpleRoot • (Pi.single 0 2 : Fin 1 → ℤ) =
            -(Pi.single 0 2 : Fin 1 → ℤ) := by
        conv_lhs =>
          rw [← mul_one ((TauCeti.weylCoxeterSystem (typeASimplyConnectedRootDatum 1)
            (typeASimplyConnectedBase 1)).simple typeA1SimpleRoot)]
        rw [TauCeti.simple_mul_smul_eq_reflection, one_smul, RootPairing.reflection_apply]
        have hcor :
            (typeASimplyConnectedRootDatum 1).coroot' typeA1SimpleRoot (Pi.single 0 2) = 2 := by
          rw [typeA1SimpleRoot_coroot'_aux]; simp
        have hroot : (typeASimplyConnectedRootDatum 1).root typeA1SimpleRoot =
            (Pi.single 0 2 : Fin 1 → ℤ) := by
          ext k; fin_cases k; rw [typeA1SimpleRoot_def, root_typeASimpleIndex]; decide
        change (Pi.single 0 2 : Fin 1 → ℤ) -
          (typeASimplyConnectedRootDatum 1).coroot' typeA1SimpleRoot (Pi.single 0 2) •
            (typeASimplyConnectedRootDatum 1).root typeA1SimpleRoot = _
        rw [hcor, hroot]
        ext k; fin_cases k; simp
      rw [hrefl, map_neg, one_div]
      module
    rw [hend, ← map_zero (ratWeightMap (typeASimplyConnectedRootDatum 1))] at hrat
    exact ratWeightMap_injective _ hrat
  have hwt := (crystal typeA1_two_mem_dominantChamber).wt_stringHead typeA1SimpleRoot halfPathA1
  rw [hhead, crystal_wt_straight, hwt_half, zero_add] at hwt
  have h0 := congrFun hwt 0
  simp only [Pi.single_eq_same, Pi.smul_apply, typeA1SimpleRoot_root_aux] at h0
  change (2 : ℤ) =
    ((crystal typeA1_two_mem_dominantChamber).ε typeA1SimpleRoot halfPathA1 : ℤ) * 2 at h0
  have hε :
      ((crystal typeA1_two_mem_dominantChamber).ε typeA1SimpleRoot halfPathA1 : ℤ) = 1 := by
    linarith
  simpa using (by exact_mod_cast hε :
    (crystal typeA1_two_mem_dominantChamber).ε typeA1SimpleRoot halfPathA1 = 1)

/-- Non-vacuity and sharpness witness on simply connected type `A₁` with weight `2 ω₁`:
the string polytope contains both `0` and the nontrivial lattice point `fun _ ↦ 1`, while
excluding both `fun _ ↦ 3` (violating the highest-weight bound) and `fun _ ↦ -1` (violating cone
nonnegativity), and the half-time bent path of shape `2 ω₁` has nonzero string coordinate `1`
along `[typeA1SimpleRoot]`. -/
theorem demazureStringPolytope_witness_typeA1 :
    (0 : Fin 1 → ℝ) ∈
        stringPolytope (typeASimplyConnectedRootDatum 1) (typeASimplyConnectedBase 1)
          [typeA1SimpleRoot] (Pi.single 0 2) ∧
      (fun _ : Fin 1 ↦ (1 : ℝ)) ∈
        demazureStringPolytope (typeASimplyConnectedRootDatum 1) (typeASimplyConnectedBase 1)
          [typeA1SimpleRoot] [] (Pi.single 0 2) ∧
      (fun _ : Fin 1 ↦ (3 : ℝ)) ∉
        stringPolytope (typeASimplyConnectedRootDatum 1) (typeASimplyConnectedBase 1)
          [typeA1SimpleRoot] (Pi.single 0 2) ∧
      (fun _ : Fin 1 ↦ (-1 : ℝ)) ∉
        stringPolytope (typeASimplyConnectedRootDatum 1) (typeASimplyConnectedBase 1)
          [typeA1SimpleRoot] (Pi.single 0 2) ∧
      (fun _ : Fin 1 ↦ (1 : ℝ)) ≠ 0 := by
  refine ⟨zero_mem_stringPolytope _ _ typeA1_two_mem_dominantChamber, ?_, ?_, ?_, ?_⟩
  · have hmem := stringCoord_mem_stringPolytope (typeASimplyConnectedRootDatum 1)
      (typeASimplyConnectedBase 1) typeA1_two_mem_dominantChamber halfPathA1
      stringCoord_halfPathA1.1
    have hvec :
        (fun k : Fin [typeA1SimpleRoot].length ↦
          ((crystal typeA1_two_mem_dominantChamber).stringCoord [typeA1SimpleRoot]
            halfPathA1 k : ℝ)) =
        fun _ ↦ (1 : ℝ) := by
      ext k
      fin_cases k
      simp [stringCoord_halfPathA1.2]
    rw [hvec] at hmem
    simpa [demazureStringPolytope_def] using hmem
  · intro h3
    have hle := h3.2 0
    simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero] at hle
    rw [typeA1SimpleRoot_coroot'_aux, Pi.single_eq_same] at hle
    have hlt : Finset.univ.filter ((0 : Fin [typeA1SimpleRoot].length) < ·) = ∅ := by
      ext j; fin_cases j; simp
    rw [hlt, Finset.sum_empty, sub_zero] at hle
    norm_num at hle
  · intro hm1
    have h0 := nonneg_of_mem_stringCone _ _ hm1.1 0
    norm_num at h0
  · intro h
    have h0 := congrFun h 0
    norm_num at h0

end Witnesses

end DemazureString
