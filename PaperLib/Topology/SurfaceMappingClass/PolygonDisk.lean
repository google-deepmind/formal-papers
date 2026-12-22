module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Homeomorph.Quotient

import TauCeti.Topology.Circle.AddCircle
import TauCeti.Topology.Homeomorph.Quotient

/-!
# Polygonal Surface Words, Disk Quotients, and Elementary Word Symmetries

This module defines closed polygonal surface words (`IsSurfaceWord`), the standard normal-form
words (`sphereWord`, `orientableWord`, `crosscapWord`), the closed-disk quotient space
`PolygonQuotient w`, radial coning of circle homeomorphisms (`diskHomeomorphOfCircleHomeomorph`),
piecewise-linear boundary reparametrizations (`diskPwlHomeomorph`), and elementary symmetries of
`PolygonQuotient` (cyclic rotation, reversal-inversion, relabeling, and single-label orientation
flip).

## Main declarations

- **Surface words**: `Homeomorph.MappingClassGroup.IsSurfaceWord`,
  `Homeomorph.MappingClassGroup.isSurfaceWord_def`, `Homeomorph.MappingClassGroup.invertWord`,
  `Homeomorph.MappingClassGroup.sphereWord`, `Homeomorph.MappingClassGroup.orientableWord`,
  `Homeomorph.MappingClassGroup.crosscapWord`.
- **Disk quotient**: `Homeomorph.MappingClassGroup.polygonArc`,
  `Homeomorph.MappingClassGroup.polygonRel`, `Homeomorph.MappingClassGroup.polygonSetoid`,
  `Homeomorph.MappingClassGroup.PolygonQuotient`, `Homeomorph.MappingClassGroup.polygonQuotientMk`.
- **Disk coning & word symmetries**:
  `Homeomorph.MappingClassGroup.diskHomeomorphOfCircleHomeomorph`,
  `Homeomorph.MappingClassGroup.polygonQuotientRotateHomeomorph`,
  `Homeomorph.MappingClassGroup.polygonQuotientInvertHomeomorph`,
  `Homeomorph.MappingClassGroup.polygonQuotientMapLabelHomeomorph`,
  `Homeomorph.MappingClassGroup.polygonQuotientFlipLabelHomeomorph`.
-/

public section

open Metric Set Topology

namespace Homeomorph.MappingClassGroup

/-! ### 1. Polygonal Surface Words and Standard Normal Forms -/

/-- A closed polygonal *surface word* is a nonempty list of oriented edge labels `(a, s)` in which
every label `a : ℕ` appears either `0` or `2` times (counting both orientations). -/
def IsSurfaceWord (w : List (ℕ × Bool)) : Prop :=
  w ≠ [] ∧ ∀ a : ℕ, w.count (a, true) + w.count (a, false) = 0 ∨
    w.count (a, true) + w.count (a, false) = 2

/-- Definitional unfolding of `IsSurfaceWord`. -/
theorem isSurfaceWord_def (w : List (ℕ × Bool)) :
    IsSurfaceWord w ↔
      w ≠ [] ∧ ∀ a : ℕ, w.count (a, true) + w.count (a, false) = 0 ∨
        w.count (a, true) + w.count (a, false) = 2 := by rfl

/-- Reversal and orientation flip of a polygonal boundary word. -/
def invertWord (w : List (ℕ × Bool)) : List (ℕ × Bool) :=
  w.reverse.map fun p ↦ (p.1, !p.2)

/-- Definitional unfolding of `invertWord`. -/
theorem invertWord_def (w : List (ℕ × Bool)) :
    invertWord w = w.reverse.map fun p ↦ (p.1, !p.2) := by rfl

/-- Inverting the empty word yields the empty word. -/
@[simp] theorem invertWord_nil : invertWord [] = [] := by rfl

/-- Inverting a singleton flips its orientation. -/
@[simp] theorem invertWord_singleton (a : ℕ) (s : Bool) : invertWord [(a, s)] = [(a, !s)] := by rfl

/-- Inverting a word preserves its length. -/
@[simp] theorem invertWord_length (w : List (ℕ × Bool)) : (invertWord w).length = w.length := by
  simp [invertWord_def]

/-- Inversion reverses concatenation. -/
@[simp] theorem invertWord_append (u v : List (ℕ × Bool)) :
    invertWord (u ++ v) = invertWord v ++ invertWord u := by simp [invertWord_def]

/-- Word inversion is an involution. -/
@[simp] theorem invertWord_invertWord (w : List (ℕ × Bool)) :
    invertWord (invertWord w) = w := by
  simp [invertWord_def, List.map_reverse, List.map_map, Function.comp_def]

/-- The standard 2-gon surface word `a a⁻¹` representing the 2-sphere. -/
def sphereWord : List (ℕ × Bool) := [(0, true), (0, false)]

/-- Definitional unfolding of `sphereWord`. -/
theorem sphereWord_def : sphereWord = [(0, true), (0, false)] := by rfl

/-- `sphereWord` has length `2`. -/
@[simp] theorem sphereWord_length : sphereWord.length = 2 := by rfl

/-- The standard `4g`-gon orientable surface word `∏_{i < g} aᵢ bᵢ aᵢ⁻¹ bᵢ⁻¹`. -/
def orientableWord (g : ℕ) : List (ℕ × Bool) :=
  (List.range g).flatMap fun i ↦
    [(2 * i, true), (2 * i + 1, true), (2 * i, false), (2 * i + 1, false)]

/-- Definitional unfolding of `orientableWord`. -/
theorem orientableWord_def (g : ℕ) :
    orientableWord g =
      (List.range g).flatMap fun i ↦
        [(2 * i, true), (2 * i + 1, true), (2 * i, false), (2 * i + 1, false)] := by rfl

/-- `orientableWord g` has length `4 * g`. -/
@[simp] theorem orientableWord_length (g : ℕ) : (orientableWord g).length = 4 * g := by
  simp [orientableWord_def, List.length_flatMap, List.map_const', mul_comm]

/-- The standard `2k`-gon non-orientable surface word `∏_{i < k} cᵢ cᵢ`. -/
def crosscapWord (k : ℕ) : List (ℕ × Bool) :=
  (List.range k).flatMap fun i ↦ [(i, true), (i, true)]

/-- Definitional unfolding of `crosscapWord`. -/
theorem crosscapWord_def (k : ℕ) :
    crosscapWord k = (List.range k).flatMap fun i ↦ [(i, true), (i, true)] := by rfl

/-- `crosscapWord k` has length `2 * k`. -/
@[simp] theorem crosscapWord_length (k : ℕ) : (crosscapWord k).length = 2 * k := by
  simp [crosscapWord_def, List.length_flatMap, List.map_const', mul_comm]

private lemma labelCount_append (u v : List (ℕ × Bool)) (a : ℕ) :
    (u ++ v).count (a, true) + (u ++ v).count (a, false) =
      (u.count (a, true) + u.count (a, false)) + (v.count (a, true) + v.count (a, false)) := by
  simp only [List.count_append]; omega

/-- Label `a` has total count `0` in `w` iff no entry of `w` carries label `a`. -/
theorem labelCount_eq_zero_iff {w : List (ℕ × Bool)} {a : ℕ} :
    w.count (a, true) + w.count (a, false) = 0 ↔ ∀ p ∈ w, p.1 ≠ a := by
  simp only [Nat.add_eq_zero_iff, List.count_eq_zero]
  refine ⟨fun ⟨ht, hf⟩ ⟨b, s⟩ hp hba ↦ ?_,
    fun h ↦ ⟨fun ht ↦ h (a, true) ht rfl, fun hf ↦ h (a, false) hf rfl⟩⟩
  dsimp only at hba; subst hba; cases s
  · exact hf hp
  · exact ht hp

private lemma labelCount_map_flip (w : List (ℕ × Bool)) (P : ℕ → Bool) (a : ℕ) :
    (w.map fun p ↦ if P p.1 then (p.1, !p.2) else p).count (a, true) +
      (w.map fun p ↦ if P p.1 then (p.1, !p.2) else p).count (a, false) =
    w.count (a, true) + w.count (a, false) := by
  induction w with
  | nil => simp
  | cons p t ih =>
    rcases p with ⟨b, s⟩
    simp only [List.map_cons, List.count_cons]
    cases P b <;> cases s <;> by_cases hba : b = a <;> simp [hba] <;> omega

/-- Inverting a word preserves total label counts. -/
theorem labelCount_invertWord (w : List (ℕ × Bool)) (a : ℕ) :
    (invertWord w).count (a, true) + (invertWord w).count (a, false) =
      w.count (a, true) + w.count (a, false) := by
  rw [invertWord_def, List.map_reverse, List.count_reverse, List.count_reverse]
  simpa using labelCount_map_flip w (fun _ ↦ true) a

/-- Cyclic rotation preserves `IsSurfaceWord`. -/
theorem isSurfaceWord_rotate {u v : List (ℕ × Bool)} (h : IsSurfaceWord (u ++ v)) :
    IsSurfaceWord (v ++ u) := by
  refine ⟨fun hnil ↦ h.1 (by rcases List.append_eq_nil_iff.mp hnil with ⟨rfl, rfl⟩; rfl),
    fun a ↦ ?_⟩
  have ha := h.2 a; simp only [labelCount_append] at ha ⊢; omega

/-- Inversion preserves `IsSurfaceWord`. -/
theorem isSurfaceWord_invert {w : List (ℕ × Bool)} (h : IsSurfaceWord w) :
    IsSurfaceWord (invertWord w) := by
  refine ⟨fun hnil ↦ h.1 ?_, fun a ↦ by simpa [labelCount_invertWord] using h.2 a⟩
  have hlen : w.length = 0 := by simpa using congrArg List.length hnil
  exact List.eq_nil_of_length_eq_zero hlen

/-- Flipping the orientation of a single label preserves `IsSurfaceWord`. -/
theorem isSurfaceWord_flipLabel {w : List (ℕ × Bool)} (h : IsSurfaceWord w) (a : ℕ) :
    IsSurfaceWord (w.map fun p ↦ if p.1 = a then (p.1, !p.2) else p) := by
  refine ⟨by simp [h.1], fun b ↦ ?_⟩
  have hcnt := labelCount_map_flip w (fun c ↦ c == a) b
  simp only [beq_iff_eq] at hcnt
  rw [hcnt]; exact h.2 b

/-- `sphereWord` is a surface word. -/
theorem isSurfaceWord_sphereWord : IsSurfaceWord sphereWord := by
  refine ⟨by simp [sphereWord_def], fun a ↦ ?_⟩
  by_cases h : a = 0
  · subst h; simp [sphereWord_def]
  · left; rw [labelCount_eq_zero_iff]
    intro p hp; simp only [sphereWord_def, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact Ne.symm h

/-- `orientableWord g` is a surface word whenever `1 ≤ g`. -/
theorem isSurfaceWord_orientableWord {g : ℕ} (hg : 1 ≤ g) : IsSurfaceWord (orientableWord g) := by
  refine ⟨fun h ↦ by have hl := congrArg List.length h; simp at hl; omega, fun a ↦ ?_⟩
  have hcnt : ∀ n : ℕ, (orientableWord n).count (a, true) + (orientableWord n).count (a, false) =
      if a < 2 * n then 2 else 0 := by
    intro n; induction n with
    | zero => simp [orientableWord_def]
    | succ n ih =>
      rw [orientableWord_def, List.range_succ, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, labelCount_append, ← orientableWord_def, ih]
      by_cases h1 : a = 2 * n
      · subst h1; simp [show 2 * n < 2 * (n + 1) by omega]
      · by_cases h2 : a = 2 * n + 1
        · subst h2
          simp [show ¬ 2 * n + 1 < 2 * n by omega, show 2 * n + 1 < 2 * (n + 1) by omega]
        · have hiff : a < 2 * (n + 1) ↔ a < 2 * n := by omega
          simp [hiff, show 2 * n ≠ a from Ne.symm h1, show 2 * n + 1 ≠ a from Ne.symm h2]
  rw [hcnt]; split_ifs <;> simp

/-- `crosscapWord k` is a surface word whenever `1 ≤ k`. -/
theorem isSurfaceWord_crosscapWord {k : ℕ} (hk : 1 ≤ k) : IsSurfaceWord (crosscapWord k) := by
  refine ⟨fun h ↦ by have hl := congrArg List.length h; simp at hl; omega, fun a ↦ ?_⟩
  have hcnt : ∀ n : ℕ, (crosscapWord n).count (a, true) + (crosscapWord n).count (a, false) =
      if a < n then 2 else 0 := by
    intro n; induction n with
    | zero => simp [crosscapWord_def]
    | succ n ih =>
      rw [crosscapWord_def, List.range_succ, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, labelCount_append, ← crosscapWord_def, ih]
      by_cases h1 : a = n
      · subst h1; simp
      · have hiff : a < n + 1 ↔ a < n := by omega
        simp [hiff, show n ≠ a from Ne.symm h1]
  rw [hcnt]; split_ifs <;> simp

/-! ### 2. Disk Quotient `PolygonQuotient w` -/

/-- Reverses a parameter in `[0, 1]` via `t ↦ 1 - t`. -/
def flipUnit (t : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨1 - t.val, sub_nonneg.mpr t.property.2, sub_le_self 1 t.property.1⟩

/-- Definitional unfolding of `flipUnit`. -/
@[simp] theorem flipUnit_val (t : Icc (0 : ℝ) 1) : (flipUnit t : ℝ) = 1 - t.val := by rfl

/-- `flipUnit` is an involution. -/
@[simp] theorem flipUnit_flipUnit (t : Icc (0 : ℝ) 1) : flipUnit (flipUnit t) = t := by
  ext; simp

/-- Unit-period boundary circle point `exp (2πi θ)` in `closedBall (0 : ℂ) 1`. -/
noncomputable def polygonCirclePt (θ : ℝ) : closedBall (0 : ℂ) 1 :=
  ⟨(Circle.exp (2 * Real.pi * θ) : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩

/-- Complex coordinate of `polygonCirclePt θ`. -/
theorem polygonCirclePt_val (θ : ℝ) :
    (polygonCirclePt θ : ℂ) = Complex.exp (↑(2 * Real.pi * θ) * Complex.I) := by rfl

/-- `polygonCirclePt` is invariant under integer shifts. -/
theorem polygonCirclePt_add_int (θ : ℝ) (m : ℤ) :
    polygonCirclePt (θ + m) = polygonCirclePt θ := by
  apply Subtype.ext
  rw [polygonCirclePt_val, polygonCirclePt_val]
  have harg : (↑(2 * Real.pi * (θ + m)) * Complex.I : ℂ) =
      ↑(2 * Real.pi * θ) * Complex.I + m * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `polygonCirclePt` is 1-periodic. -/
theorem polygonCirclePt_add_one (θ : ℝ) : polygonCirclePt (θ + 1) = polygonCirclePt θ := by
  simpa using polygonCirclePt_add_int θ 1

/-- The `k`-th boundary arc of a regular `n`-gon on `closedBall (0 : ℂ) 1`, parametrized by
`t ∈ [0, 1]` at `exp (2πi (k + t) / n)`. -/
noncomputable def polygonArc (n : ℕ) (k : Fin n) (t : Icc (0 : ℝ) 1) : closedBall (0 : ℂ) 1 :=
  ⟨Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) + (t : ℝ)) / (n : ℝ)), by
    have harg : (2 * Real.pi * Complex.I * ((k : ℝ) + (t : ℝ)) / (n : ℝ) : ℂ) =
        ↑(2 * Real.pi * (((k : ℝ) + (t : ℝ)) / (n : ℝ))) * Complex.I := by push_cast; ring
    rw [mem_closedBall_zero_iff, harg, Complex.norm_exp_ofReal_mul_I]⟩

/-- Definitional unfolding of `polygonArc`. -/
theorem polygonArc_val (n : ℕ) (k : Fin n) (t : Icc (0 : ℝ) 1) :
    (polygonArc n k t : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) + (t : ℝ)) / (n : ℝ)) := by rfl

/-- Rewriting `polygonArc` in terms of `polygonCirclePt`. -/
theorem polygonArc_eq_circlePt (n : ℕ) (k : Fin n) (t : Icc (0 : ℝ) 1) :
    polygonArc n k t = polygonCirclePt (((k : ℝ) + (t : ℝ)) / (n : ℝ)) := by
  apply Subtype.ext; rw [polygonArc_val, polygonCirclePt_val]; congr 1; push_cast; ring

/-- Casting the polygon side count preserves `polygonArc`. -/
theorem polygonArc_cast {n m : ℕ} (h : n = m) (k : Fin n) (t : Icc (0 : ℝ) 1) :
    polygonArc n k t = polygonArc m (k.cast h) t := by subst h; rfl

/-- The generating boundary-edge identification relation of a polygonal surface word `w`. -/
def polygonRel (w : List (ℕ × Bool)) (x y : closedBall (0 : ℂ) 1) : Prop :=
  ∃ (k₁ k₂ : Fin w.length) (t : Icc (0 : ℝ) 1),
    k₁ ≠ k₂ ∧ w[k₁.val].1 = w[k₂.val].1 ∧ x = polygonArc w.length k₁ t ∧
    y = if w[k₁.val].2 = w[k₂.val].2 then polygonArc w.length k₂ t
        else polygonArc w.length k₂ (flipUnit t)

/-- Definitional unfolding of `polygonRel`. -/
theorem polygonRel_def (w : List (ℕ × Bool)) (x y : closedBall (0 : ℂ) 1) :
    polygonRel w x y ↔
      ∃ (k₁ k₂ : Fin w.length) (t : Icc (0 : ℝ) 1),
        k₁ ≠ k₂ ∧ w[k₁.val].1 = w[k₂.val].1 ∧ x = polygonArc w.length k₁ t ∧
        y = if w[k₁.val].2 = w[k₂.val].2 then polygonArc w.length k₂ t
            else polygonArc w.length k₂ (flipUnit t) := by rfl

/-- The setoid on `closedBall (0 : ℂ) 1` generated by `polygonRel w`. -/
def polygonSetoid (w : List (ℕ × Bool)) : Setoid (closedBall (0 : ℂ) 1) :=
  Relation.EqvGen.setoid (polygonRel w)

/-- Definitional unfolding of `polygonSetoid`. -/
theorem polygonSetoid_def (w : List (ℕ × Bool)) (x y : closedBall (0 : ℂ) 1) :
    (polygonSetoid w).r x y ↔ Relation.EqvGen (polygonRel w) x y := by rfl

/-- The topological quotient surface obtained by gluing the boundary arcs of the closed unit disk
according to the surface word `w`. -/
def PolygonQuotient (w : List (ℕ × Bool)) : Type :=
  Quotient (polygonSetoid w)

/-- Quotient topology on `PolygonQuotient w`. -/
instance instTopologicalSpacePolygonQuotient (w : List (ℕ × Bool)) :
    TopologicalSpace (PolygonQuotient w) :=
  inferInstanceAs (TopologicalSpace (Quotient (polygonSetoid w)))

/-- Canonical quotient projection `closedBall (0 : ℂ) 1 → PolygonQuotient w`. -/
def polygonQuotientMk (w : List (ℕ × Bool)) (x : closedBall (0 : ℂ) 1) : PolygonQuotient w :=
  Quotient.mk (polygonSetoid w) x

/-- `polygonQuotientMk w` is a topological quotient map. -/
theorem isQuotientMap_polygonQuotientMk (w : List (ℕ × Bool)) :
    IsQuotientMap (polygonQuotientMk w) :=
  isQuotientMap_quotient_mk'

/-- Equality of two images under `polygonQuotientMk w` is equivalent to `EqvGen (polygonRel w)`. -/
theorem polygonQuotientMk_eq_iff (w : List (ℕ × Bool)) (x y : closedBall (0 : ℂ) 1) :
    polygonQuotientMk w x = polygonQuotientMk w y ↔ Relation.EqvGen (polygonRel w) x y := by
  exact Quotient.eq

/-- Every `PolygonQuotient w` is compact as the continuous image of the closed unit disk. -/
instance instCompactSpacePolygonQuotient (w : List (ℕ × Bool)) :
    CompactSpace (PolygonQuotient w) := by
  have hD : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  have hq := isQuotientMap_polygonQuotientMk w
  rw [← isCompact_univ_iff, ← hq.surjective.range_eq]
  exact isCompact_range hq.continuous

/-- Two topological quotient maps out of the same space with the same equivalence kernel have
homeomorphic codomains. -/
noncomputable def homeomorphOfQuotientMaps {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {q₁ : X → Y} {q₂ : X → Z} (hq₁ : IsQuotientMap q₁) (hq₂ : IsQuotientMap q₂)
    (hker : ∀ x y, q₁ x = q₁ y ↔ q₂ x = q₂ y) : Y ≃ₜ Z :=
  let c₁ : C(X, Y) := ⟨q₁, hq₁.continuous⟩
  let c₂ : C(X, Z) := ⟨q₂, hq₂.continuous⟩
  have h₁ : IsQuotientMap c₁ := hq₁
  have h₂ : IsQuotientMap c₂ := hq₂
  have h₁₂ : Function.FactorsThrough c₂ c₁ := fun _ _ h ↦ (hker _ _).mp h
  have h₂₁ : Function.FactorsThrough c₁ c₂ := fun _ _ h ↦ (hker _ _).mpr h
  let f : C(Y, Z) := h₁.lift c₂ h₁₂
  let g : C(Z, Y) := h₂.lift c₁ h₂₁
  { toFun := f
    invFun := g
    left_inv y := by
      obtain ⟨x, rfl⟩ := hq₁.surjective y
      have hf : f (c₁ x) = c₂ x := DFunLike.congr_fun (h₁.lift_comp c₂ h₁₂) x
      have hg : g (c₂ x) = c₁ x := DFunLike.congr_fun (h₂.lift_comp c₁ h₂₁) x
      exact (congrArg g hf).trans hg
    right_inv z := by
      obtain ⟨x, rfl⟩ := hq₂.surjective z
      have hg : g (c₂ x) = c₁ x := DFunLike.congr_fun (h₂.lift_comp c₁ h₂₁) x
      have hf : f (c₁ x) = c₂ x := DFunLike.congr_fun (h₁.lift_comp c₂ h₁₂) x
      exact (congrArg f hg).trans hf
    continuous_toFun := f.continuous
    continuous_invFun := g.continuous }

/-- Transporting `Relation.EqvGen` across an equivalence that preserves generating relations in both
directions. -/
theorem eqvGen_map_iff {X Y : Type*} {rX : X → X → Prop} {rY : Y → Y → Prop}
    (e : X ≃ Y) (hf : ∀ x₁ x₂, rX x₁ x₂ → rY (e x₁) (e x₂))
    (hb : ∀ y₁ y₂, rY y₁ y₂ → rX (e.symm y₁) (e.symm y₂)) (x₁ x₂ : X) :
    Relation.EqvGen rX x₁ x₂ ↔ Relation.EqvGen rY (e x₁) (e x₂) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | rel a b hab => exact Relation.EqvGen.rel _ _ (hf a b hab)
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂
  · have h' : ∀ y₁ y₂, Relation.EqvGen rY y₁ y₂ →
        Relation.EqvGen rX (e.symm y₁) (e.symm y₂) := by
      intro y₁ y₂ hy
      induction hy with
      | rel a b hab => exact Relation.EqvGen.rel _ _ (hb a b hab)
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂
    simpa [e.symm_apply_apply] using h' (e x₁) (e x₂) h

/-! ### 3. Radial Coning and Piecewise-Linear Circle Reparametrization -/

private noncomputable def mkCircle (z : ℂ) (hz : ‖z‖ = 1) : Circle :=
  ⟨z, mem_sphere_zero_iff_norm.2 hz⟩

private lemma norm_inv_smul_eq_one {z : ℂ} (hz : z ≠ 0) : ‖‖z‖⁻¹ • z‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

private noncomputable def diskConeFun (ψ : Circle → Circle) (z : closedBall (0 : ℂ) 1) :
    closedBall (0 : ℂ) 1 := by
  classical
  exact if hz : (z : ℂ) = 0 then ⟨0, mem_closedBall_self zero_le_one⟩
  else ⟨‖(z : ℂ)‖ • (ψ (mkCircle (‖(z : ℂ)‖⁻¹ • (z : ℂ)) (norm_inv_smul_eq_one hz)) : ℂ), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      Circle.norm_coe, mul_one]
    exact mem_closedBall_zero_iff.mp z.property⟩

private lemma diskConeFun_zero (ψ : Circle → Circle) {z : closedBall (0 : ℂ) 1}
    (hz : (z : ℂ) = 0) : (diskConeFun ψ z : ℂ) = 0 := by simp [diskConeFun, hz]

private lemma diskConeFun_ne_zero (ψ : Circle → Circle) {z : closedBall (0 : ℂ) 1}
    (hz : (z : ℂ) ≠ 0) :
    (diskConeFun ψ z : ℂ) =
      ‖(z : ℂ)‖ • (ψ (mkCircle (‖(z : ℂ)‖⁻¹ • (z : ℂ)) (norm_inv_smul_eq_one hz)) : ℂ) := by
  simp [diskConeFun, hz]

private lemma norm_diskConeFun (ψ : Circle → Circle) (z : closedBall (0 : ℂ) 1) :
    ‖(diskConeFun ψ z : ℂ)‖ = ‖(z : ℂ)‖ := by
  by_cases hz : (z : ℂ) = 0
  · simp [diskConeFun_zero ψ hz, hz]
  · rw [diskConeFun_ne_zero ψ hz, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      Circle.norm_coe, mul_one]

private lemma diskConeFun_comp (ψ₂ ψ₁ : Circle → Circle) (z : closedBall (0 : ℂ) 1) :
    diskConeFun (ψ₂ ∘ ψ₁) z = diskConeFun ψ₂ (diskConeFun ψ₁ z) := by
  ext
  by_cases hz : (z : ℂ) = 0
  · rw [diskConeFun_zero _ hz, diskConeFun_zero _ (diskConeFun_zero _ hz)]
  · have hnorm := norm_diskConeFun ψ₁ z
    have hy : (diskConeFun ψ₁ z : ℂ) ≠ 0 := fun h0 ↦
      hz (norm_eq_zero.mp (by rw [← hnorm, h0, norm_zero]))
    have hdir : mkCircle (‖(diskConeFun ψ₁ z : ℂ)‖⁻¹ • (diskConeFun ψ₁ z : ℂ))
          (norm_inv_smul_eq_one hy) =
        ψ₁ (mkCircle (‖(z : ℂ)‖⁻¹ • (z : ℂ)) (norm_inv_smul_eq_one hz)) := by
      apply Circle.ext; change ‖(diskConeFun ψ₁ z : ℂ)‖⁻¹ • (diskConeFun ψ₁ z : ℂ) = _
      rw [hnorm, diskConeFun_ne_zero ψ₁ hz, smul_smul,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]
    rw [diskConeFun_ne_zero _ hz, diskConeFun_ne_zero _ hy, hdir, hnorm, Function.comp_apply]

private lemma diskConeFun_id (z : closedBall (0 : ℂ) 1) : diskConeFun id z = z := by
  ext
  by_cases hz : (z : ℂ) = 0
  · rw [diskConeFun_zero id hz, hz]
  · rw [diskConeFun_ne_zero id hz, id_eq]
    change ‖(z : ℂ)‖ • (‖(z : ℂ)‖⁻¹ • (z : ℂ)) = (z : ℂ)
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]

private lemma continuous_diskConeFun {ψ : Circle → Circle} (hψ : Continuous ψ) :
    Continuous (diskConeFun ψ) := by
  rw [continuous_iff_continuousAt]; intro z
  by_cases hz : (z : ℂ) = 0
  · rw [Metric.continuousAt_iff]
    refine fun ε hε ↦ ⟨ε, hε, fun y hy ↦ ?_⟩
    rw [Subtype.dist_eq, diskConeFun_zero ψ hz, dist_zero_right, norm_diskConeFun]
    simpa [Subtype.dist_eq, hz, dist_zero_right] using hy
  · let U : Set (closedBall (0 : ℂ) 1) := {y | (y : ℂ) ≠ 0}
    have hU : IsOpen U := isOpen_ne.preimage continuous_subtypeVal
    have hcont : ContinuousOn (diskConeFun ψ) U := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hval : Continuous (fun y : U ↦ ((y : closedBall (0 : ℂ) 1) : ℂ)) :=
        continuous_subtypeVal.comp continuous_subtypeVal
      have hdir : Continuous (fun y : U ↦
          mkCircle (‖((y : closedBall (0 : ℂ) 1) : ℂ)‖⁻¹ • ((y : closedBall (0 : ℂ) 1) : ℂ))
            (norm_inv_smul_eq_one y.property)) :=
        Continuous.subtype_mk ((hval.norm.inv₀ fun y ↦ norm_ne_zero_iff.mpr y.property).smul hval) _
      exact Continuous.subtype_mk
        ((hval.norm.smul (continuous_subtypeVal.comp (hψ.comp hdir))).congr fun y ↦
          (diskConeFun_ne_zero ψ y.property).symm) _
    exact hcont.continuousAt (hU.mem_nhds hz)

/-- **Radial coning homeomorphism**: extends any self-homeomorphism `ψ : Circle ≃ₜ Circle`
radially (`z ↦ ‖z‖ • ψ(z / ‖z‖)`) to a self-homeomorphism of `closedBall (0 : ℂ) 1`. -/
noncomputable def diskHomeomorphOfCircleHomeomorph (ψ : Circle ≃ₜ Circle) :
    closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 where
  toFun := diskConeFun ψ
  invFun := diskConeFun ψ.symm
  left_inv z := by
    rw [← diskConeFun_comp, show (⇑ψ.symm : Circle → Circle) ∘ ⇑ψ = id from
      funext ψ.symm_apply_apply, diskConeFun_id]
  right_inv z := by
    rw [← diskConeFun_comp, show (⇑ψ : Circle → Circle) ∘ ⇑ψ.symm = id from
      funext ψ.apply_symm_apply, diskConeFun_id]
  continuous_toFun := continuous_diskConeFun ψ.continuous
  continuous_invFun := continuous_diskConeFun ψ.symm.continuous

/-- The radial coning extension fixes `0`. -/
@[simp]
theorem diskHomeomorphOfCircleHomeomorph_zero (ψ : Circle ≃ₜ Circle) :
    (diskHomeomorphOfCircleHomeomorph ψ ⟨0, mem_closedBall_self zero_le_one⟩ : ℂ) = 0 :=
  diskConeFun_zero ψ rfl

/-- On the boundary circle `‖z‖ = 1`, `diskHomeomorphOfCircleHomeomorph ψ` agrees with `ψ`. -/
@[simp]
theorem diskHomeomorphOfCircleHomeomorph_of_mem_circle (ψ : Circle ≃ₜ Circle) (u : Circle) :
    (diskHomeomorphOfCircleHomeomorph ψ
      ⟨(u : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩ : ℂ) = (ψ u : ℂ) := by
  have hu : (u : ℂ) ≠ 0 := Circle.coe_ne_zero u
  have hdir : mkCircle (‖(u : ℂ)‖⁻¹ • (u : ℂ)) (norm_inv_smul_eq_one hu) = u := by
    apply Circle.ext; change ‖(u : ℂ)‖⁻¹ • (u : ℂ) = (u : ℂ); simp [Circle.norm_coe]
  change (diskConeFun ψ ⟨(u : ℂ), _⟩ : ℂ) = (ψ u : ℂ)
  rw [diskConeFun_ne_zero ψ hu, hdir, Circle.norm_coe, one_smul]

private noncomputable def pwlUnit (a b x : ℝ) : ℝ :=
  if x ≤ a then (b / a) * x else b + ((1 - b) / (1 - a)) * (x - a)

private lemma continuous_pwlUnit (a b : ℝ) (ha0 : 0 < a) : Continuous (pwlUnit a b) := by
  refine continuous_if_le continuous_id continuous_const (by fun_prop) (by fun_prop) ?_
  intro x hx; rw [hx, sub_self, mul_zero, add_zero, div_mul_cancel₀ b ha0.ne']

private lemma pwlUnit_zero {a b : ℝ} (ha0 : 0 < a) : pwlUnit a b 0 = 0 := by
  simp [pwlUnit, ha0.le]

private lemma pwlUnit_one {a b : ℝ} (ha1 : a < 1) : pwlUnit a b 1 = 1 := by
  simp only [pwlUnit, show ¬ (1 : ℝ) ≤ a from not_le.mpr ha1, ite_false]
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr ha1.ne')]; ring

/-- Periodic 2-piece piecewise-linear lift on `ℝ` sending `[0, a]` to `[0, b]` and
`[a, 1]` to `[b, 1]`. -/
noncomputable def circlePwlLift (a b x : ℝ) : ℝ := (⌊x⌋ : ℝ) + pwlUnit a b (Int.fract x)

private lemma circlePwlLift_add_int (a b x : ℝ) (m : ℤ) :
    circlePwlLift a b (x + m) = circlePwlLift a b x + m := by
  simp only [circlePwlLift, Int.floor_add_intCast, Int.fract_add_intCast, Int.cast_add]; ring

private lemma circlePwlLift_eq_pwlUnit {a b x : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : circlePwlLift a b x = pwlUnit a b x := by
  rcases eq_or_lt_of_le hx1 with rfl | hlt
  · simp [circlePwlLift, pwlUnit_zero ha0, pwlUnit_one ha1]
  · simp [circlePwlLift, Int.fract, Int.floor_eq_zero_iff.mpr ⟨hx0, hlt⟩]

private lemma circlePwlLift_comp {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (x : ℝ) : circlePwlLift b a (circlePwlLift a b x) = x := by
  have h1 : ∀ y : ℝ, 0 ≤ y → y < 1 → circlePwlLift b a (circlePwlLift a b y) = y := by
    intro y hy0 hy1
    rw [circlePwlLift_eq_pwlUnit ha0 ha1 hy0 hy1.le]
    by_cases hya : y ≤ a
    · have hyb0 : 0 ≤ (b / a) * y := mul_nonneg (div_nonneg hb0.le ha0.le) hy0
      have hyb1 : (b / a) * y ≤ b :=
        (mul_le_mul_of_nonneg_left hya (div_nonneg hb0.le ha0.le)).trans
          (div_mul_cancel₀ b ha0.ne').le
      simp only [pwlUnit, hya, ite_true]
      rw [circlePwlLift_eq_pwlUnit hb0 hb1 hyb0 (hyb1.trans hb1.le)]
      simp only [pwlUnit, hyb1, ite_true]; field_simp [ha0.ne', hb0.ne']
    · push Not at hya
      have hgt : b < b + ((1 - b) / (1 - a)) * (y - a) := by
        linarith [mul_pos (div_pos (sub_pos.mpr hb1) (sub_pos.mpr ha1)) (sub_pos.mpr hya)]
      have hle : b + ((1 - b) / (1 - a)) * (y - a) ≤ 1 := by
        have hs := mul_le_mul_of_nonneg_left (show y - a ≤ 1 - a by linarith)
          (div_nonneg (sub_nonneg.mpr hb1.le) (sub_nonneg.mpr ha1.le))
        rw [div_mul_cancel₀ _ (sub_ne_zero.mpr ha1.ne')] at hs; linarith
      simp only [pwlUnit, show ¬ y ≤ a from not_le.mpr hya, ite_false]
      rw [circlePwlLift_eq_pwlUnit hb0 hb1 (hb0.trans hgt).le hle]
      simp only [pwlUnit, show ¬ (b + ((1 - b) / (1 - a)) * (y - a) ≤ b) from not_le.mpr hgt,
        ite_false]
      field_simp [sub_ne_zero.mpr ha1.ne', sub_ne_zero.mpr hb1.ne']; ring
  have hx : x = Int.fract x + (⌊x⌋ : ℤ) := by rw [Int.fract_add_floor]
  conv_lhs => rw [hx, circlePwlLift_add_int, circlePwlLift_add_int]
  rw [h1 (Int.fract x) (Int.fract_nonneg x) (Int.fract_lt_one x), ← hx]

private lemma continuous_circlePwlLift {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Continuous (circlePwlLift a b) := by
  rw [continuous_iff_continuousAt]; intro x₀
  rw [continuousAt_iff_continuous_left_right]; constructor
  · have hleft : ∀ᶠ x in nhdsWithin x₀ (Iio x₀),
        circlePwlLift a b x = ((⌈x₀⌉ - 1 : ℤ) : ℝ) + pwlUnit a b (x - ((⌈x₀⌉ - 1 : ℤ) : ℝ)) := by
      have hlt : ((⌈x₀⌉ - 1 : ℤ) : ℝ) < x₀ := by push_cast; linarith [Int.ceil_lt_add_one x₀]
      filter_upwards [Ioo_mem_nhdsLT hlt] with x hx
      have hfl : ⌊x⌋ = ⌈x₀⌉ - 1 := Int.floor_eq_iff.mpr
        ⟨hx.1.le, by push_cast; linarith [hx.2, Int.le_ceil x₀]⟩
      simp [circlePwlLift, Int.fract, hfl]
    have hval : circlePwlLift a b x₀ =
        ((⌈x₀⌉ - 1 : ℤ) : ℝ) + pwlUnit a b (x₀ - ((⌈x₀⌉ - 1 : ℤ) : ℝ)) := by
      by_cases hint : ((⌈x₀⌉ : ℤ) : ℝ) = x₀
      · have hm : ∃ m : ℤ, x₀ = (m : ℝ) := ⟨⌈x₀⌉, hint.symm⟩
        rcases hm with ⟨m, rfl⟩
        have hce : ⌈(m : ℝ)⌉ = m := Int.ceil_intCast m
        rw [hce, circlePwlLift, Int.floor_intCast, Int.fract_intCast, pwlUnit_zero ha0,
          show (m : ℝ) - ((m - 1 : ℤ) : ℝ) = 1 by push_cast; ring, pwlUnit_one ha1]
        push_cast; ring
      · have hlt : x₀ < (⌈x₀⌉ : ℝ) := lt_of_le_of_ne (Int.le_ceil x₀) (Ne.symm hint)
        have hfl : ⌊x₀⌋ = ⌈x₀⌉ - 1 := Int.floor_eq_iff.mpr
          ⟨by push_cast; linarith [Int.ceil_lt_add_one x₀], by push_cast; linarith⟩
        rw [circlePwlLift, Int.fract, hfl]
    have hc : ContinuousAt
        (fun x ↦ ((⌈x₀⌉ - 1 : ℤ) : ℝ) + pwlUnit a b (x - ((⌈x₀⌉ - 1 : ℤ) : ℝ))) x₀ :=
      continuousAt_const.add
        ((continuous_pwlUnit a b ha0).continuousAt.comp (continuousAt_id.sub continuousAt_const))
    exact continuousWithinAt_Iio_iff_Iic.mp (hc.continuousWithinAt.congr_of_eventuallyEq hleft hval)
  · have hright : ∀ᶠ x in nhdsWithin x₀ (Ici x₀),
        circlePwlLift a b x = (⌊x₀⌋ : ℝ) + pwlUnit a b (x - (⌊x₀⌋ : ℝ)) := by
      filter_upwards [Ico_mem_nhdsGE (Int.lt_floor_add_one x₀)] with x hx
      have hfl : ⌊x⌋ = ⌊x₀⌋ := Int.floor_eq_iff.mpr ⟨(Int.floor_le x₀).trans hx.1, hx.2⟩
      rw [circlePwlLift, Int.fract, hfl]
    have hc : ContinuousAt (fun x ↦ (⌊x₀⌋ : ℝ) + pwlUnit a b (x - (⌊x₀⌋ : ℝ))) x₀ :=
      continuousAt_const.add
        ((continuous_pwlUnit a b ha0).continuousAt.comp (continuousAt_id.sub continuousAt_const))
    exact hc.continuousWithinAt.congr_of_eventuallyEq hright (by rw [circlePwlLift, Int.fract])

/-- Self-homeomorphism of `closedBall (0 : ℂ) 1` obtained by radially coning the 2-piece
piecewise-linear circle homeomorphism sending `[0, a] ↦ [0, b]` and `[a, 1] ↦ [b, 1]`. -/
noncomputable def diskPwlHomeomorph {a b : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
  let eR : ℝ ≃ₜ ℝ :=
    { toFun := circlePwlLift a b, invFun := circlePwlLift b a
      left_inv := circlePwlLift_comp ha0 ha1 hb0 hb1
      right_inv := circlePwlLift_comp hb0 hb1 ha0 ha1
      continuous_toFun := continuous_circlePwlLift ha0 ha1
      continuous_invFun := continuous_circlePwlLift hb0 hb1 }
  let eAC : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ) :=
    Homeomorph.Quotient.congr eR fun x y ↦ by
      rw [QuotientAddGroup.leftRel_apply, QuotientAddGroup.leftRel_apply,
        AddSubgroup.mem_zmultiples_iff, AddSubgroup.mem_zmultiples_iff]
      simp only [zsmul_eq_mul, mul_one]
      refine ⟨fun ⟨m, hm⟩ ↦ ⟨m, ?_⟩, fun ⟨m, hm⟩ ↦ ⟨m, ?_⟩⟩
      · have hy : y = x + m := by linarith
        change (m : ℝ) = -circlePwlLift a b x + circlePwlLift a b y
        rw [hy, circlePwlLift_add_int]; ring
      · have hpy : circlePwlLift a b y = circlePwlLift a b x + m := by
          change (m : ℝ) = -circlePwlLift a b x + circlePwlLift a b y at hm
          linarith
        have hy : y = circlePwlLift b a (circlePwlLift a b x + m) := by
          rw [← hpy, circlePwlLift_comp ha0 ha1 hb0 hb1]
        rw [hy, circlePwlLift_add_int, circlePwlLift_comp ha0 ha1 hb0 hb1]; ring
  diskHomeomorphOfCircleHomeomorph (((AddCircle.homeomorphCircle one_ne_zero).symm.trans eAC).trans
    (AddCircle.homeomorphCircle one_ne_zero))

/-- Boundary evaluation of `diskPwlHomeomorph` on `polygonCirclePt`. -/
theorem diskPwlHomeomorph_circlePt {a b : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) (θ : ℝ) :
    diskPwlHomeomorph ha0 ha1 hb0 hb1 (polygonCirclePt θ) =
      polygonCirclePt (circlePwlLift a b θ) := by
  apply Subtype.ext
  change (diskHomeomorphOfCircleHomeomorph _
    ⟨(Circle.exp (2 * Real.pi * θ) : ℂ), _⟩ : ℂ) = _
  rw [diskHomeomorphOfCircleHomeomorph_of_mem_circle]
  have h1 : (AddCircle.homeomorphCircle one_ne_zero).symm (Circle.exp (2 * Real.pi * θ)) =
      (θ : AddCircle (1 : ℝ)) := by
    simp
  simp only [Homeomorph.trans_apply, h1]
  have h2 : ∀ (e : ℝ ≃ₜ ℝ) (he),
      Homeomorph.Quotient.congr (rX := QuotientAddGroup.leftRel (AddSubgroup.zmultiples (1 : ℝ)))
        (rY := QuotientAddGroup.leftRel (AddSubgroup.zmultiples (1 : ℝ))) e he
        (θ : AddCircle (1 : ℝ)) = (e θ : AddCircle (1 : ℝ)) := fun _ _ ↦ rfl
  rw [h2, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
  simp [polygonCirclePt, div_one]

/-- Evaluation of `circlePwlLift` on the first linear piece `[0, p / (p + q)]`. -/
theorem circlePwlLift_first {p q x : ℝ} (hp : 0 < p) (hq : 0 < q) (hx0 : 0 ≤ x) (hxp : x ≤ p) :
    circlePwlLift (p / (p + q)) (1 / 2) (x / (p + q)) = x / (2 * p) := by
  have ha0 : 0 < p / (p + q) := div_pos hp (by linarith)
  have ha1 : p / (p + q) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hxa : x / (p + q) ≤ p / (p + q) := div_le_div_of_nonneg_right hxp (by linarith)
  rw [circlePwlLift_eq_pwlUnit ha0 ha1 (div_nonneg hx0 (by linarith)) (hxa.trans ha1.le)]
  simp only [pwlUnit, hxa, ite_true]
  field_simp [hp.ne', show p + q ≠ 0 by linarith]

/-- Evaluation of `circlePwlLift` on the second linear piece `[p / (p + q), 1]`. -/
theorem circlePwlLift_second {p q y : ℝ} (hp : 0 < p) (hq : 0 < q) (hy0 : 0 ≤ y) (hyq : y ≤ q) :
    circlePwlLift (p / (p + q)) (1 / 2) ((p + y) / (p + q)) = 1 / 2 + y / (2 * q) := by
  have hsum : 0 < p + q := by linarith
  have ha0 : 0 < p / (p + q) := div_pos hp hsum
  have ha1 : p / (p + q) < 1 := (div_lt_one hsum).mpr (by linarith)
  rw [circlePwlLift_eq_pwlUnit ha0 ha1 (div_nonneg (by linarith) hsum.le)
    ((div_le_one hsum).mpr (by linarith))]
  by_cases hle : (p + y) / (p + q) ≤ p / (p + q)
  · have hyz : y = 0 := by linarith [(div_le_div_iff_of_pos_right hsum).mp hle]
    simp only [pwlUnit, hle, ite_true]; rw [hyz, add_zero, zero_div, add_zero]
    field_simp [hp.ne', hsum.ne']
  · simp only [pwlUnit, hle, ite_false]
    have h1a : 1 - p / (p + q) ≠ 0 := sub_ne_zero.mpr ha1.ne'
    field_simp [hp.ne', hq.ne', hsum.ne', h1a]; ring

/-! ### 4. Disk Symmetries and Word Homeomorphisms -/

/-- Counterclockwise rotation of `closedBall (0 : ℂ) 1` by angle `2π α`. -/
noncomputable def rotDiskHomeomorph (α : ℝ) : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 where
  toFun z := ⟨Complex.exp (↑(2 * Real.pi * α) * Complex.I) * (z : ℂ), by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact mem_closedBall_zero_iff.mp z.property⟩
  invFun z := ⟨Complex.exp (↑(2 * Real.pi * (-α)) * Complex.I) * (z : ℂ), by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact mem_closedBall_zero_iff.mp z.property⟩
  left_inv z := by
    apply Subtype.ext; dsimp only; rw [← mul_assoc, ← Complex.exp_add]
    have h0 : (↑(2 * Real.pi * (-α)) * Complex.I + ↑(2 * Real.pi * α) * Complex.I : ℂ) = 0 := by
      push_cast; ring
    rw [h0, Complex.exp_zero, one_mul]
  right_inv z := by
    apply Subtype.ext; dsimp only; rw [← mul_assoc, ← Complex.exp_add]
    have h0 : (↑(2 * Real.pi * α) * Complex.I + ↑(2 * Real.pi * (-α)) * Complex.I : ℂ) = 0 := by
      push_cast; ring
    rw [h0, Complex.exp_zero, one_mul]
  continuous_toFun := Continuous.subtype_mk (continuous_const.mul continuous_subtypeVal) _
  continuous_invFun := Continuous.subtype_mk (continuous_const.mul continuous_subtypeVal) _

/-- Action of `rotDiskHomeomorph` on `polygonCirclePt`. -/
theorem rotDiskHomeomorph_circlePt (α θ : ℝ) :
    rotDiskHomeomorph α (polygonCirclePt θ) = polygonCirclePt (θ + α) := by
  apply Subtype.ext
  change Complex.exp (↑(2 * Real.pi * α) * Complex.I) *
      Complex.exp (↑(2 * Real.pi * θ) * Complex.I) =
    Complex.exp (↑(2 * Real.pi * (θ + α)) * Complex.I)
  rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- Complex conjugation on `closedBall (0 : ℂ) 1`. -/
noncomputable def conjDiskHomeomorph : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 where
  toFun z := ⟨starRingEnd ℂ (z : ℂ), by
    rw [mem_closedBall_zero_iff, Complex.norm_conj]; exact mem_closedBall_zero_iff.mp z.property⟩
  invFun z := ⟨starRingEnd ℂ (z : ℂ), by
    rw [mem_closedBall_zero_iff, Complex.norm_conj]; exact mem_closedBall_zero_iff.mp z.property⟩
  left_inv z := Subtype.ext (Complex.conj_conj _)
  right_inv z := Subtype.ext (Complex.conj_conj _)
  continuous_toFun := Continuous.subtype_mk
    (Complex.continuous_conj.comp continuous_subtypeVal)
    fun z ↦ by
      simp only [Function.comp_apply, mem_closedBall_zero_iff, Complex.norm_conj]
      exact mem_closedBall_zero_iff.mp z.property
  continuous_invFun := Continuous.subtype_mk
    (Complex.continuous_conj.comp continuous_subtypeVal)
    fun z ↦ by
      simp only [Function.comp_apply, mem_closedBall_zero_iff, Complex.norm_conj]
      exact mem_closedBall_zero_iff.mp z.property

/-- Underlying complex value of `conjDiskHomeomorph`. -/
@[simp] theorem conjDiskHomeomorph_val (z : closedBall (0 : ℂ) 1) :
    (conjDiskHomeomorph z : ℂ) = starRingEnd ℂ (z : ℂ) := by rfl

/-- `conjDiskHomeomorph` is its own inverse. -/
@[simp] theorem conjDiskHomeomorph_symm : conjDiskHomeomorph.symm = conjDiskHomeomorph := by
  ext z; rfl

/-- Action of `conjDiskHomeomorph` on `polygonArc`. -/
theorem conjDiskHomeomorph_polygonArc (n : ℕ) (k : Fin n) (t : Icc (0 : ℝ) 1) :
    conjDiskHomeomorph (polygonArc n k t) =
      polygonArc n ⟨n - 1 - k.val, by omega⟩ (flipUnit t) := by
  have hk := k.isLt
  apply Subtype.ext
  rw [conjDiskHomeomorph_val, polygonArc_eq_circlePt, polygonArc_eq_circlePt,
    polygonCirclePt_val, polygonCirclePt_val, flipUnit_val]
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  have hcast : ((n - 1 - k.val : ℕ) : ℝ) = (n : ℝ) - 1 - (k.val : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hsub : ((((n - 1 - k.val : ℕ) : ℝ) + (1 - t.val)) / (n : ℝ)) =
      1 - ((k.val : ℝ) + t.val) / (n : ℝ) := by rw [hcast]; field_simp [hn]; ring
  rw [hsub, show (↑(2 * Real.pi * (1 - ((k.val : ℝ) + t.val) / (n : ℝ))) * Complex.I : ℂ) =
      ↑(2 * Real.pi * (((k.val : ℝ) + t.val) / (n : ℝ))) * (-Complex.I) + 2 * Real.pi * Complex.I by
    push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- Cyclic index permutation matching `w₁ ++ w₂` to `w₂ ++ w₁`. -/
def rotatePolygonIdx (w₁ w₂ : List (ℕ × Bool)) (k : Fin (w₁ ++ w₂).length) :
    Fin (w₂ ++ w₁).length :=
  if hk : k.val < w₁.length then ⟨w₂.length + k.val, by simp; omega⟩
  else ⟨k.val - w₁.length, by have hk2 := k.isLt; simp only [List.length_append] at hk2 ⊢; omega⟩

/-- `rotatePolygonIdx` preserves word entries. -/
theorem rotatePolygonIdx_entry (w₁ w₂ : List (ℕ × Bool)) (k : Fin (w₁ ++ w₂).length) :
    (w₂ ++ w₁)[(rotatePolygonIdx w₁ w₂ k).val] = (w₁ ++ w₂)[k.val] := by
  have hk2 := k.isLt; simp only [List.length_append] at hk2
  dsimp only [rotatePolygonIdx]; split_ifs with hk
  · simp [List.getElem_append_left hk, List.getElem_append_right (Nat.le_add_right w₂.length _)]
  · simp [List.getElem_append_right (Nat.le_of_not_lt hk),
      List.getElem_append_left (show k.val - w₁.length < w₂.length by omega)]

/-- `rotatePolygonIdx` is equivariant with `rotDiskHomeomorph`. -/
theorem rotatePolygonIdx_arc (w₁ w₂ : List (ℕ × Bool)) (k : Fin (w₁ ++ w₂).length)
    (t : Icc (0 : ℝ) 1) :
    rotDiskHomeomorph (-(w₁.length : ℝ) / ((w₁ ++ w₂).length : ℝ))
        (polygonArc (w₁ ++ w₂).length k t) =
      polygonArc (w₂ ++ w₁).length (rotatePolygonIdx w₁ w₂ k) t := by
  rw [polygonArc_eq_circlePt, polygonArc_eq_circlePt, rotDiskHomeomorph_circlePt]
  have hlen : ((w₁ ++ w₂).length : ℝ) = ((w₂ ++ w₁).length : ℝ) := by simp [add_comm]
  have hne : ((w₁.length : ℝ) + (w₂.length : ℝ)) ≠ 0 := by
    have hk := k.isLt; simp only [List.length_append] at hk
    exact_mod_cast (show w₁.length + w₂.length ≠ 0 by omega)
  dsimp only [rotatePolygonIdx]; split_ifs with hk
  · rw [← polygonCirclePt_add_one]
    congr 1; rw [← hlen]; simp only [List.length_append, Nat.cast_add]
    field_simp [hne]; ring
  · congr 1; rw [← hlen, Nat.cast_sub (Nat.le_of_not_lt hk)]
    simp only [List.length_append, Nat.cast_add]; field_simp [hne]; ring

/-- `rotatePolygonIdx w₂ w₁` is inverse to `rotatePolygonIdx w₁ w₂`. -/
theorem rotatePolygonIdx_comp (w₁ w₂ : List (ℕ × Bool)) (k : Fin (w₂ ++ w₁).length) :
    rotatePolygonIdx w₁ w₂ (rotatePolygonIdx w₂ w₁ k) = k := by
  have hk2 := k.isLt; simp only [List.length_append] at hk2
  dsimp only [rotatePolygonIdx]
  split_ifs with h1 h2 h3
  · dsimp only at h2; omega
  · ext; dsimp only; omega
  · ext; dsimp only; omega
  · dsimp only at h3; omega

/-- Cyclic rotation `w₁ ++ w₂ ↦ w₂ ++ w₁` induces a homeomorphism of `PolygonQuotient`. -/
noncomputable def polygonQuotientRotateHomeomorph (w₁ w₂ : List (ℕ × Bool)) :
    PolygonQuotient (w₁ ++ w₂) ≃ₜ PolygonQuotient (w₂ ++ w₁) := by
  let α : ℝ := -(w₁.length : ℝ) / ((w₁ ++ w₂).length : ℝ)
  refine Homeomorph.Quotient.congr (rotDiskHomeomorph α)
    (eqvGen_map_iff (rotDiskHomeomorph α).toEquiv ?_ ?_)
  · rintro x y ⟨k₁, k₂, t, hne, hlab, rfl, rfl⟩
    have hinj : rotatePolygonIdx w₁ w₂ k₁ ≠ rotatePolygonIdx w₁ w₂ k₂ := fun h ↦
      hne (by rw [← rotatePolygonIdx_comp w₂ w₁ k₁, ← rotatePolygonIdx_comp w₂ w₁ k₂, h])
    refine ⟨rotatePolygonIdx w₁ w₂ k₁, rotatePolygonIdx w₁ w₂ k₂, t, hinj,
      by rw [rotatePolygonIdx_entry, rotatePolygonIdx_entry, hlab],
      rotatePolygonIdx_arc w₁ w₂ k₁ t, ?_⟩
    rw [rotatePolygonIdx_entry, rotatePolygonIdx_entry]
    split_ifs <;> exact rotatePolygonIdx_arc w₁ w₂ k₂ _
  · rintro x y ⟨k₁, k₂, t, hne, hlab, rfl, rfl⟩
    have hinv : ∀ (k : Fin (w₂ ++ w₁).length) (s : Icc (0 : ℝ) 1),
        (rotDiskHomeomorph α).symm (polygonArc (w₂ ++ w₁).length k s) =
          polygonArc (w₁ ++ w₂).length (rotatePolygonIdx w₂ w₁ k) s := fun k s ↦ by
      have h' := rotatePolygonIdx_arc w₁ w₂ (rotatePolygonIdx w₂ w₁ k) s
      rw [rotatePolygonIdx_comp] at h'
      exact (rotDiskHomeomorph α).symm_apply_eq.mpr h'.symm
    have hinj : rotatePolygonIdx w₂ w₁ k₁ ≠ rotatePolygonIdx w₂ w₁ k₂ := fun h ↦
      hne (by rw [← rotatePolygonIdx_comp w₁ w₂ k₁, ← rotatePolygonIdx_comp w₁ w₂ k₂, h])
    refine ⟨rotatePolygonIdx w₂ w₁ k₁, rotatePolygonIdx w₂ w₁ k₂, t, hinj,
      by rw [rotatePolygonIdx_entry, rotatePolygonIdx_entry, hlab], hinv k₁ t, ?_⟩
    rw [rotatePolygonIdx_entry, rotatePolygonIdx_entry]
    split_ifs <;> exact hinv k₂ _

/-- Reversal and orientation flip `w ↦ invertWord w` induces a homeomorphism via complex
conjugation on the closed unit disk. -/
noncomputable def polygonQuotientInvertHomeomorph (w : List (ℕ × Bool)) :
    PolygonQuotient w ≃ₜ PolygonQuotient (invertWord w) := by
  have hstep : ∀ (u : List (ℕ × Bool)) (x y : closedBall (0 : ℂ) 1),
      polygonRel u x y →
        polygonRel (invertWord u) (conjDiskHomeomorph x) (conjDiskHomeomorph y) := by
    rintro u x y ⟨k₁, k₂, t, hne, hlab, rfl, rfl⟩
    let k₁' : Fin (invertWord u).length := ⟨u.length - 1 - k₁.val, by simp; omega⟩
    let k₂' : Fin (invertWord u).length := ⟨u.length - 1 - k₂.val, by simp; omega⟩
    have he : ∀ k : Fin u.length,
        (invertWord u)[u.length - 1 - k.val]'(by simp; omega) = (u[k.val].1, !u[k.val].2) :=
          fun k ↦ by
      have hidx : u.length - 1 - (u.length - 1 - k.val) = k.val := by omega
      simp [invertWord_def, List.getElem_reverse, hidx]
    have hkne : k₁' ≠ k₂' := fun h ↦ hne (Fin.ext (by
      have hv := congrArg Fin.val h; dsimp only [k₁', k₂'] at hv; omega))
    refine ⟨k₁', k₂', flipUnit t, hkne, by simp [k₁', k₂', he, hlab], ?_, ?_⟩
    · rw [conjDiskHomeomorph_polygonArc, polygonArc_cast (invertWord_length u).symm]; rfl
    · simp only [k₁', k₂', he, flipUnit_flipUnit]
      cases h1 : u[k₁.val].2 <;> cases h2 : u[k₂.val].2 <;>
        simp [conjDiskHomeomorph_polygonArc, polygonArc_cast (invertWord_length u).symm]
  refine Homeomorph.Quotient.congr conjDiskHomeomorph
    (eqvGen_map_iff conjDiskHomeomorph.toEquiv (hstep w) ?_)
  intro y₁ y₂ hy; have h' := hstep (invertWord w) y₁ y₂ hy
  simpa [invertWord_invertWord, conjDiskHomeomorph_symm] using h'

/-- Relabeling edges by a function `σ : ℕ → ℕ` injective on the labels appearing in `w` induces a
homeomorphism of `PolygonQuotient`. -/
noncomputable def polygonQuotientMapLabelHomeomorph (w : List (ℕ × Bool)) (σ : ℕ → ℕ)
    (hσ : ∀ p ∈ w, ∀ q ∈ w, σ p.1 = σ q.1 → p.1 = q.1) :
    PolygonQuotient w ≃ₜ PolygonQuotient (w.map fun p ↦ (σ p.1, p.2)) := by
  let w' := w.map fun p ↦ (σ p.1, p.2)
  have hlen : w.length = w'.length := by simp [w']
  refine Homeomorph.Quotient.congrRight (eqvGen_map_iff (Equiv.refl _) ?_ ?_)
  · rintro x y ⟨k₁, k₂, t, hne, hlab, rfl, rfl⟩
    refine ⟨k₁.cast hlen, k₂.cast hlen, t, fun h ↦ hne (Fin.cast_injective hlen h),
      by simp [w', hlab], polygonArc_cast hlen k₁ t, ?_⟩
    simp only [w', Fin.val_cast, List.getElem_map]
    split_ifs <;> exact polygonArc_cast hlen k₂ _
  · rintro x y ⟨k₁, k₂, t, hne, hlab, rfl, rfl⟩
    have hk1 : k₁.val < w.length := by simpa [w'] using k₁.isLt
    have hk2 : k₂.val < w.length := by simpa [w'] using k₂.isLt
    have hlab' : w[k₁.val].1 = w[k₂.val].1 :=
      hσ _ (List.getElem_mem hk1) _ (List.getElem_mem hk2) (by simpa [w'] using hlab)
    refine ⟨k₁.cast hlen.symm, k₂.cast hlen.symm, t, fun h ↦ hne (Fin.cast_injective hlen.symm h),
      hlab', polygonArc_cast hlen.symm k₁ t, ?_⟩
    simp only [w', Fin.val_cast, List.getElem_map]
    split_ifs <;> exact polygonArc_cast hlen.symm k₂ _

/-- Flipping the orientation of all occurrences of a single label `a` in `w` induces a
homeomorphism of `PolygonQuotient`. -/
noncomputable def polygonQuotientFlipLabelHomeomorph (w : List (ℕ × Bool)) (a : ℕ) :
    PolygonQuotient w ≃ₜ
      PolygonQuotient (w.map fun p ↦ if p.1 = a then (p.1, !p.2) else p) := by
  let fl : ℕ × Bool → ℕ × Bool := fun p ↦ if p.1 = a then (p.1, !p.2) else p
  let w' := w.map fl
  have hlen : w.length = w'.length := by simp [w']
  have hfst : ∀ p, (fl p).1 = p.1 := fun p ↦ by dsimp only [fl]; split_ifs <;> rfl
  have hsnd : ∀ p q, p.1 = q.1 → ((fl p).2 = (fl q).2 ↔ p.2 = q.2) := fun p q h ↦ by
    dsimp only [fl]; by_cases ha : p.1 = a <;> simp [ha, ← h]
  refine Homeomorph.Quotient.congrRight (eqvGen_map_iff (Equiv.refl _) ?_ ?_)
  · rintro x y ⟨k₁, k₂, t, hne, hlab, rfl, rfl⟩
    have hk1' : k₁.val < w'.length := by simp [w']
    have hk2' : k₂.val < w'.length := by simp [w']
    have hb : (w'[k₁.val]'hk1').2 = (w'[k₂.val]'hk2').2 ↔ w[k₁.val].2 = w[k₂.val].2 := by
      simp only [w', List.getElem_map]; exact hsnd _ _ hlab
    refine ⟨k₁.cast hlen, k₂.cast hlen, t, fun h ↦ hne (Fin.cast_injective hlen h), ?_,
      polygonArc_cast hlen k₁ t, ?_⟩
    · simp only [Fin.val_cast, List.getElem_map]
      exact (hfst _).trans (hlab.trans (hfst _).symm)
    · change (if w[k₁.val].2 = w[k₂.val].2 then polygonArc w.length k₂ t
          else polygonArc w.length k₂ (flipUnit t)) =
        if (w'[k₁.val]'hk1').2 = (w'[k₂.val]'hk2').2
        then polygonArc w'.length (k₂.cast hlen) t
        else polygonArc w'.length (k₂.cast hlen) (flipUnit t)
      simp only [hb]; split_ifs <;> exact polygonArc_cast hlen k₂ _
  · rintro x y ⟨k₁, k₂, t, hne, hlab, rfl, rfl⟩
    have hk1 : k₁.val < w.length := by simpa [w'] using k₁.isLt
    have hk2 : k₂.val < w.length := by simpa [w'] using k₂.isLt
    have hlab' : w[k₁.val].1 = w[k₂.val].1 := by
      have h1 : (w'[k₁.val]).1 = w[k₁.val].1 := by simp only [w', List.getElem_map]; exact hfst _
      have h2 : (w'[k₂.val]).1 = w[k₂.val].1 := by simp only [w', List.getElem_map]; exact hfst _
      exact h1.symm.trans (hlab.trans h2)
    have hb : w'[k₁.val].2 = w'[k₂.val].2 ↔ w[k₁.val].2 = w[k₂.val].2 := by
      simp only [w', List.getElem_map]; exact hsnd _ _ hlab'
    refine ⟨k₁.cast hlen.symm, k₂.cast hlen.symm, t, fun h ↦ hne (Fin.cast_injective hlen.symm h),
      hlab', polygonArc_cast hlen.symm k₁ t, ?_⟩
    change (if w'[k₁.val].2 = w'[k₂.val].2 then polygonArc w'.length k₂ t
        else polygonArc w'.length k₂ (flipUnit t)) =
      if w[k₁.val].2 = w[k₂.val].2 then polygonArc w.length (k₂.cast hlen.symm) t
      else polygonArc w.length (k₂.cast hlen.symm) (flipUnit t)
    simp only [hb]; split_ifs <;> exact polygonArc_cast hlen.symm k₂ _

end Homeomorph.MappingClassGroup

