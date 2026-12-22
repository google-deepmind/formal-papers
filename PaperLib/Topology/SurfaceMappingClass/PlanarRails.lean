module

public import PaperLib.Topology.SurfaceMappingClass.BrickGraph

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Planar Parallel Grid Rails and Non-Crossing Boundary Segments

This module provides elementary planar path-routing tools in open connected subsets of `ℂ`:

1. `segParam`: linear reparametrization of `I = [0, 1]` onto `[a, b]`.
2. `exists_two_disjoint_rails_in_open`: any two distinct points `u ≠ w` in an open connected
   planar set `V ⊆ ℂ` are connected by two disjoint injective curves inside `V` whose endpoints
   lie inside arbitrarily small balls around `u` and `w` (constructed by thickening a nodup
   `IntGridAdj` chain onto the `1/4`-refined integer lattice).
3. `exists_trimmed_subpath_between_disjoint`: trims an injective curve between two disjoint
   closed sets to its last exit from the first and first entry into the second.
4. `exists_simple_path_in_open`: any two distinct points in an open connected subset `V ⊆ ℂ`
   are joined by an injective `Path u w` inside `V`.
5. `exists_disjoint_segments_to_arc`: any two distinct interior points `a₁ ≠ a₂ ∈ ball 0 1`
   can be connected to two distinct points on any nonempty open arc of `sphere 0 1` by two
   disjoint straight segments (via the strict triangle inequality in `ℂ`).
-/

@[expose] public section

noncomputable section

open Set Topology Metric Real unitInterval

namespace TopologicalSpace

/-! ### 1. Linear Reparametrization of the Unit Interval -/

section SegParam

/-- Linear reparametrization of `I = [0, 1]` from `a` to `b`. -/
def segParam (a b : I) : C(I, I) :=
  ⟨fun t ↦ ⟨(1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ),
    ⟨by nlinarith [t.property.1, t.property.2, a.property.1, b.property.1],
     by nlinarith [t.property.1, t.property.2, a.property.2, b.property.2]⟩⟩,
    (((continuous_const.sub continuous_subtypeVal).mul continuous_const).add
      (continuous_subtypeVal.mul continuous_const)).subtype_mk _⟩

/-- Underlying real value of `segParam a b t`. -/
@[simp] theorem segParam_coe (a b t : I) :
    (segParam a b t : ℝ) = (1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ) := rfl

/-- Starting endpoint of `segParam a b`. -/
@[simp] theorem segParam_zero (a b : I) : segParam a b 0 = a :=
  Subtype.ext (by simp)

/-- Ending endpoint of `segParam a b`. -/
@[simp] theorem segParam_one (a b : I) : segParam a b 1 = b :=
  Subtype.ext (by simp)

/-- `segParam a b` is injective whenever `a ≠ b`. -/
theorem segParam_injective {a b : I} (hab : a ≠ b) : Function.Injective (segParam a b) := by
  intro t₁ t₂ h
  have hv := congrArg Subtype.val h; simp only [segParam_coe] at hv
  have hab' : (a : ℝ) ≠ (b : ℝ) := fun h' ↦ hab (Subtype.ext h')
  have hprod : ((t₁ : ℝ) - (t₂ : ℝ)) * ((b : ℝ) - (a : ℝ)) = 0 := by linarith
  rcases mul_eq_zero.mp hprod with ht | hba
  · exact Subtype.ext (by linarith)
  · exact (hab' (by linarith)).elim

/-- Interior points of `I` map into `(a, b)` under `segParam a b` when `a < b`. -/
theorem segParam_mem_Ioo {a b t : I} (hab : a < b) (ht : t ∈ Ioo (0 : I) 1) :
    a < segParam a b t ∧ segParam a b t < b := by
  have hab' : (a : ℝ) < (b : ℝ) := hab
  have h0 : (0 : ℝ) < (t : ℝ) := ht.1; have h1 : (t : ℝ) < 1 := ht.2
  exact ⟨show (a : ℝ) < _ by rw [segParam_coe]; nlinarith,
    show _ < (b : ℝ) by rw [segParam_coe]; nlinarith⟩

/-- The range of `segParam a b` is `Icc a b` when `a < b`. -/
theorem segParam_range {a b : I} (hab : a < b) : range (segParam a b) = Icc a b := by
  have hab' : (0 : ℝ) < (b : ℝ) - (a : ℝ) := sub_pos.mpr hab
  ext s; constructor
  · rintro ⟨t, rfl⟩
    exact ⟨show (a : ℝ) ≤ _ by rw [segParam_coe]; nlinarith [t.property.1, t.property.2],
      show _ ≤ (b : ℝ) by rw [segParam_coe]; nlinarith [t.property.1, t.property.2]⟩
  · rintro ⟨hlo, hhi⟩
    have hlo' : (a : ℝ) ≤ (s : ℝ) := hlo; have hhi' : (s : ℝ) ≤ (b : ℝ) := hhi
    refine ⟨⟨((s : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ)),
      div_nonneg (by linarith) hab'.le, (div_le_one hab').mpr (by linarith)⟩, Subtype.ext ?_⟩
    rw [segParam_coe]; dsimp; field_simp [hab'.ne']; ring

/-- The image of `(0, 1)` under `segParam a b` is `Ioo a b` when `a < b`. -/
theorem segParam_image_Ioo {a b : I} (hab : a < b) :
    segParam a b '' Ioo (0 : I) 1 = Ioo a b := by
  have hab' : (0 : ℝ) < (b : ℝ) - (a : ℝ) := sub_pos.mpr hab
  ext s; constructor
  · rintro ⟨t, ht, rfl⟩; exact segParam_mem_Ioo hab ht
  · rintro ⟨hlo, hhi⟩
    have hlo' : (a : ℝ) < (s : ℝ) := hlo; have hhi' : (s : ℝ) < (b : ℝ) := hhi
    refine ⟨⟨((s : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ)),
      div_nonneg (by linarith) hab'.le, (div_le_one hab').mpr (by linarith)⟩,
      ⟨show (0 : ℝ) < _ from div_pos (by linarith) hab',
        show _ < (1 : ℝ) from (div_lt_one hab').mpr (by linarith)⟩, Subtype.ext ?_⟩
    rw [segParam_coe]; dsimp; field_simp [hab'.ne']; ring

end SegParam

/-! ### 2. Parallel Integer-Grid Rails and Simple Paths in Open Planar Sets -/

section ParallelGridRails

private inductive GridDir : Type
  | east | north | west | south
  deriving DecidableEq

private def GridDir.vec : GridDir → ℤ × ℤ
  | .east => (1, 0) | .north => (0, 1) | .west => (-1, 0) | .south => (0, -1)

private def GridDir.rot : Bool → GridDir → GridDir
  | true, .east => .north
  | true, .north => .west
  | true, .west => .south
  | true, .south => .east
  | false, .east => .south
  | false, .south => .west
  | false, .west => .north
  | false, .north => .east

private def GridDir.opp : GridDir → GridDir
  | .east => .west | .west => .east | .north => .south | .south => .north

private def addPt (p q : ℤ × ℤ) : ℤ × ℤ := (p.1 + q.1, p.2 + q.2)

private def subPt (p q : ℤ × ℤ) : ℤ × ℤ := (p.1 - q.1, p.2 - q.2)

private def scale4 (p : ℤ × ℤ) : ℤ × ℤ := (4 * p.1, 4 * p.2)

private lemma intGridAdj_iff_exists_dir (p q : ℤ × ℤ) :
    IntGridAdj p q ↔ ∃ d : GridDir, q = addPt p d.vec := by
  constructor
  · rintro (⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩)
    · exact ⟨.north, Prod.ext (by dsimp [addPt, GridDir.vec]; omega)
        (by dsimp [addPt, GridDir.vec]; omega)⟩
    · exact ⟨.south, Prod.ext (by dsimp [addPt, GridDir.vec]; omega)
        (by dsimp [addPt, GridDir.vec]; omega)⟩
    · exact ⟨.east, Prod.ext (by dsimp [addPt, GridDir.vec]; omega)
        (by dsimp [addPt, GridDir.vec]; omega)⟩
    · exact ⟨.west, Prod.ext (by dsimp [addPt, GridDir.vec]; omega)
        (by dsimp [addPt, GridDir.vec]; omega)⟩
  · rintro ⟨d, rfl⟩
    cases d
    · exact Or.inr ⟨by dsimp [addPt, GridDir.vec]; omega, Or.inl rfl⟩
    · exact Or.inl ⟨by dsimp [addPt, GridDir.vec]; omega, Or.inl rfl⟩
    · exact Or.inr ⟨by dsimp [addPt, GridDir.vec]; omega,
        Or.inr (by dsimp [addPt, GridDir.vec]; omega)⟩
    · exact Or.inl ⟨by dsimp [addPt, GridDir.vec]; omega,
        Or.inr (by dsimp [addPt, GridDir.vec]; omega)⟩

private def dirBetween (p q : ℤ × ℤ) : GridDir :=
  if q.1 = p.1 + 1 then .east else if q.1 = p.1 - 1 then .west
  else if q.2 = p.2 + 1 then .north else .south

private lemma dirBetween_spec {p q : ℤ × ℤ} (h : IntGridAdj p q) :
    q = addPt p (dirBetween p q).vec := by
  rcases (intGridAdj_iff_exists_dir p q).mp h with ⟨d, rfl⟩
  cases d <;>
    (dsimp only [dirBetween, addPt, GridDir.vec]; split_ifs <;> dsimp only [GridDir.vec] <;>
      exact Prod.ext (by omega) (by omega))

private def intGridAdjBool (p q : ℤ × ℤ) : Bool :=
  (p.1 == q.1 && (p.2 + 1 == q.2 || q.2 + 1 == p.2)) ||
  (p.2 == q.2 && (p.1 + 1 == q.1 || q.1 + 1 == p.1))

private lemma intGridAdj_of_bool {p q : ℤ × ℤ} (h : intGridAdjBool p q = true) :
    IntGridAdj p q := by
  simp only [intGridAdjBool, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  exact h

private lemma intGridAdj_addPt_left (p a b : ℤ × ℤ) (h : IntGridAdj a b) :
    IntGridAdj (addPt p a) (addPt p b) := by
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
  · exact Or.inl ⟨by dsimp [addPt]; omega, Or.inl (by dsimp [addPt]; omega)⟩
  · exact Or.inl ⟨by dsimp [addPt]; omega, Or.inr (by dsimp [addPt]; omega)⟩
  · exact Or.inr ⟨by dsimp [addPt]; omega, Or.inl (by dsimp [addPt]; omega)⟩
  · exact Or.inr ⟨by dsimp [addPt]; omega, Or.inr (by dsimp [addPt]; omega)⟩

private def turnPiece (b : Bool) (d₁ d₂ : GridDir) : List (ℤ × ℤ) :=
  let v₁ := d₁.vec; let s₁ := (d₁.rot b).vec; let p0 := addPt (-v₁.1, -v₁.2) s₁
  if d₂ = d₁ then [p0, s₁, addPt v₁ s₁]
  else if d₂ = d₁.rot b then [p0]
  else if d₂ = d₁.rot (!b) then [p0, s₁, addPt v₁ s₁, v₁, subPt v₁ s₁]
  else []

private def startPiece (b : Bool) (d : GridDir) : List (ℤ × ℤ) :=
  [(d.rot b).vec, addPt d.vec (d.rot b).vec]

private def endPiece (b : Bool) (d : GridDir) : List (ℤ × ℤ) :=
  [addPt (-d.vec.1, -d.vec.2) (d.rot b).vec, (d.rot b).vec]

private def bridgePt (b : Bool) (p : ℤ × ℤ) (d : GridDir) : ℤ × ℤ :=
  addPt (scale4 p) (addPt (2 * d.vec.1, 2 * d.vec.2) (d.rot b).vec)

private def isChainBool : List (ℤ × ℤ) → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => intGridAdjBool a b && isChainBool (b :: t)

private lemma isChain_of_bool :
    ∀ (L : List (ℤ × ℤ)), isChainBool L = true → L.IsChain IntGridAdj
  | [], _ => List.IsChain.nil
  | [_], _ => List.IsChain.singleton _
  | _ :: b :: t, h => by
    simp only [isChainBool, Bool.and_eq_true] at h
    exact List.IsChain.cons_cons (intGridAdj_of_bool h.1) (isChain_of_bool (b :: t) h.2)

private lemma list_isChain_map {α β : Type*} {R : α → α → Prop} {S : β → β → Prop}
    {f : α → β} (hf : ∀ a b, R a b → S (f a) (f b)) :
    ∀ {l : List α}, l.IsChain R → (l.map f).IsChain S
  | [], _ => List.IsChain.nil
  | [_], _ => List.IsChain.singleton _
  | _ :: b :: t, h => by
    rw [List.isChain_cons_cons] at h
    exact List.IsChain.cons_cons (hf _ _ h.1) (list_isChain_map hf h.2)

private lemma list_isChain_append_of_adj {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
    (h1 : l₁.IsChain R) (h2 : l₂.IsChain R)
    (hjoin : ∀ a ∈ l₁.getLast?, ∀ b ∈ l₂.head?, R a b) : (l₁ ++ l₂).IsChain R := by
  induction l₁ with
  | nil => simpa using h2
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases l₂ with
      | nil => exact List.IsChain.singleton x
      | cons y ys => exact List.IsChain.cons_cons (hjoin x (by simp) y (by simp)) h2
    | cons x' xs' =>
      rw [List.cons_append]; rw [List.isChain_cons_cons] at h1
      exact List.IsChain.cons_cons h1.1
        (ih h1.2 fun a ha b hb ↦ hjoin a (by simpa using ha) b hb)

private lemma turnPiece_props (b : Bool) (d₁ d₂ : GridDir) (h : d₂ ≠ d₁.opp) :
    (turnPiece b d₁ d₂).Nodup ∧ isChainBool (turnPiece b d₁ d₂) = true ∧
    (∀ q ∈ turnPiece b d₁ d₂, -1 ≤ q.1 ∧ q.1 ≤ 1 ∧ -1 ≤ q.2 ∧ q.2 ≤ 1) ∧
    (turnPiece b d₁ d₂).head? = some (addPt (-d₁.vec.1, -d₁.vec.2) (d₁.rot b).vec) ∧
    (turnPiece b d₁ d₂).getLast? = some (addPt d₂.vec (d₂.rot b).vec) := by
  cases b <;> cases d₁ <;> cases d₂ <;> first | exact (h rfl).elim | decide

private lemma turnPiece_disj (d₁ d₂ : GridDir) (h : d₂ ≠ d₁.opp) :
    ∀ q ∈ turnPiece true d₁ d₂, q ∉ turnPiece false d₁ d₂ := by
  cases d₁ <;> cases d₂ <;> first | exact (h rfl).elim | decide

private lemma startEnd_props (b : Bool) (d : GridDir) :
    (startPiece b d).Nodup ∧ (endPiece b d).Nodup ∧
    isChainBool (startPiece b d) = true ∧ isChainBool (endPiece b d) = true ∧
    (∀ q ∈ startPiece b d, -1 ≤ q.1 ∧ q.1 ≤ 1 ∧ -1 ≤ q.2 ∧ q.2 ≤ 1) ∧
    (∀ q ∈ endPiece b d, -1 ≤ q.1 ∧ q.1 ≤ 1 ∧ -1 ≤ q.2 ∧ q.2 ≤ 1) := by
  cases b <;> cases d <;> decide

private lemma startEnd_disj (d : GridDir) :
    (∀ q ∈ startPiece true d, q ∉ startPiece false d) ∧
    (∀ q ∈ endPiece true d, q ∉ endPiece false d) := by
  cases d <;> decide

private def inBox (p q : ℤ × ℤ) : Prop :=
  4 * p.1 - 1 ≤ q.1 ∧ q.1 ≤ 4 * p.1 + 1 ∧ 4 * p.2 - 1 ≤ q.2 ∧ q.2 ≤ 4 * p.2 + 1

private lemma inBox_unique {p₁ p₂ q : ℤ × ℤ} (h1 : inBox p₁ q) (h2 : inBox p₂ q) :
    p₁ = p₂ :=
  Prod.ext (by rcases h1 with ⟨_, _, _, _⟩; rcases h2 with ⟨_, _, _, _⟩; omega)
    (by rcases h1 with ⟨_, _, _, _⟩; rcases h2 with ⟨_, _, _, _⟩; omega)

private lemma bridgePt_not_inBox (b : Bool) (p r : ℤ × ℤ) (d : GridDir) :
    ¬ inBox r (bridgePt b p d) := by
  cases b <;> cases d <;> simp only [inBox, bridgePt, addPt, scale4, GridDir.vec, GridDir.rot] <;>
    omega

private lemma bridgePt_eq_imp {p₁ p₂ : ℤ × ℤ} {d₁ d₂ : GridDir} {b₁ b₂ : Bool}
    (heq : bridgePt b₁ p₁ d₁ = bridgePt b₂ p₂ d₂) :
    (p₁ = p₂ ∧ d₁ = d₂ ∧ b₁ = b₂) ∨
      (p₂ = addPt p₁ d₁.vec ∧ d₂ = d₁.opp ∧ b₂ = !b₁) := by
  rcases p₁ with ⟨x₁, y₁⟩; rcases p₂ with ⟨x₂, y₂⟩
  cases b₁ <;> cases b₂ <;> cases d₁ <;> cases d₂ <;>
    simp only [bridgePt, addPt, scale4, GridDir.vec, GridDir.rot, GridDir.opp,
      Bool.not_true, Bool.not_false, Prod.mk.injEq] at heq ⊢ <;>
    rcases heq with ⟨hx, hy⟩ <;>
    first
    | exact Or.inl ⟨⟨by omega, by omega⟩, trivial, trivial⟩
    | exact Or.inr ⟨⟨by omega, by omega⟩, trivial, trivial⟩
    | omega

private lemma norm_div4_sub_of_bound {p q : ℤ × ℤ} {c : ℝ}
    (hx : |(q.1 : ℝ) - 4 * (p.1 : ℝ)| ≤ 4 * c)
    (hy : |(q.2 : ℝ) - 4 * (p.2 : ℝ)| ≤ 4 * c) :
    ‖intGridPt q / 4 - intGridPt p‖ ≤ 2 * c := by
  have hnorm := Complex.norm_le_abs_re_add_abs_im (intGridPt q / 4 - intGridPt p)
  have hre : (intGridPt q / 4 - intGridPt p).re = ((q.1 : ℝ) - 4 * (p.1 : ℝ)) / 4 := by
    rw [Complex.sub_re, Complex.div_ofNat_re, intGridPt_re, intGridPt_re]; ring
  have him : (intGridPt q / 4 - intGridPt p).im = ((q.2 : ℝ) - 4 * (p.2 : ℝ)) / 4 := by
    rw [Complex.sub_im, Complex.div_ofNat_im, intGridPt_im, intGridPt_im]; ring
  rw [hre, him, abs_div, abs_div, show |(4 : ℝ)| = 4 by norm_num] at hnorm
  linarith

private lemma bridgePt_adj_last (b : Bool) (p : ℤ × ℤ) (d : GridDir) :
    IntGridAdj (addPt (scale4 p) (addPt d.vec (d.rot b).vec)) (bridgePt b p d) := by
  cases b <;> cases d <;>
    simp only [bridgePt, addPt, scale4, GridDir.vec, GridDir.rot] <;>
    first
    | exact Or.inl ⟨by omega, Or.inl (by omega)⟩
    | exact Or.inl ⟨by omega, Or.inr (by omega)⟩
    | exact Or.inr ⟨by omega, Or.inl (by omega)⟩
    | exact Or.inr ⟨by omega, Or.inr (by omega)⟩

private lemma bridgePt_adj_next (b : Bool) (p : ℤ × ℤ) (d : GridDir) :
    IntGridAdj (bridgePt b p d)
      (addPt (scale4 (addPt p d.vec)) (addPt (-d.vec.1, -d.vec.2) (d.rot b).vec)) := by
  cases b <;> cases d <;>
    simp only [bridgePt, addPt, scale4, GridDir.vec, GridDir.rot] <;>
    first
    | exact Or.inl ⟨by omega, Or.inl (by omega)⟩
    | exact Or.inl ⟨by omega, Or.inr (by omega)⟩
    | exact Or.inr ⟨by omega, Or.inl (by omega)⟩
    | exact Or.inr ⟨by omega, Or.inr (by omega)⟩

/-- Build two disjoint parallel `1/4`-grid chains (left and right rails) from any nodup
`IntGridAdj` chain `L` of length `≥ 2`. -/
private lemma exists_parallel_intGrid_chains :
    ∀ (L : List (ℤ × ℤ)), L.Nodup → L.IsChain IntGridAdj → 2 ≤ L.length →
      ∃ L₁ L₂ : List (ℤ × ℤ),
        L₁.Nodup ∧ L₂.Nodup ∧ L₁.IsChain IntGridAdj ∧ L₂.IsChain IntGridAdj ∧
        2 ≤ L₁.length ∧ 2 ≤ L₂.length ∧ (∀ q ∈ L₁, q ∉ L₂) ∧
        (∀ q ∈ L₁, ∃ p ∈ L, ‖intGridPt q / 4 - intGridPt p‖ ≤ 1) ∧
        (∀ q ∈ L₂, ∃ p ∈ L, ‖intGridPt q / 4 - intGridPt p‖ ≤ 1) ∧
        (∀ hL : 0 < L.length, ∀ h1 : 0 < L₁.length,
          ‖intGridPt (L₁[0]'h1) / 4 - intGridPt (L[0]'hL)‖ ≤ 1 / 2) ∧
        (∀ hL : 0 < L.length, ∀ h2 : 0 < L₂.length,
          ‖intGridPt (L₂[0]'h2) / 4 - intGridPt (L[0]'hL)‖ ≤ 1 / 2) ∧
        (∀ hL : 0 < L.length, ∀ h1 : 0 < L₁.length,
          ‖intGridPt (L₁[L₁.length - 1]'(by omega)) / 4 -
            intGridPt (L[L.length - 1]'(by omega))‖ ≤ 1 / 2) ∧
        (∀ hL : 0 < L.length, ∀ h2 : 0 < L₂.length,
          ‖intGridPt (L₂[L₂.length - 1]'(by omega)) / 4 -
            intGridPt (L[L.length - 1]'(by omega))‖ ≤ 1 / 2) := by
  intro L hnd hch hlen
  let m := L.length
  have hm2 : 2 ≤ m := hlen
  let pt : Fin m → ℤ × ℤ := fun i ↦ L[i.val]'i.isLt
  have hpt_inj : Function.Injective pt := fun _ _ h ↦
    Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h)
  let dir : Fin (m - 1) → GridDir := fun i ↦
    dirBetween (pt ⟨i.val, by omega⟩) (pt ⟨i.val + 1, by omega⟩)
  have hdir_spec : ∀ i : Fin (m - 1),
      pt ⟨i.val + 1, by omega⟩ = addPt (pt ⟨i.val, by omega⟩) (dir i).vec := fun i ↦
    dirBetween_spec (List.isChain_iff_getElem.mp hch i.val (by omega))
  have hdir_no_back : ∀ i : Fin (m - 2),
      dir ⟨i.val + 1, by omega⟩ ≠ (dir ⟨i.val, by omega⟩).opp := by
    intro i hback
    have h2 := hdir_spec ⟨i.val + 1, by omega⟩
    rw [hback, hdir_spec ⟨i.val, by omega⟩] at h2
    have hcancel : ∀ (p : ℤ × ℤ) (d : GridDir), addPt (addPt p d.vec) d.opp.vec = p := by
      intro p d; cases d <;> exact Prod.ext (by dsimp [addPt, GridDir.vec, GridDir.opp]; omega)
        (by dsimp [addPt, GridDir.vec, GridDir.opp]; omega)
    rw [hcancel] at h2
    have := congrArg Fin.val (hpt_inj h2); dsimp at this; omega
  let mapBox (p : ℤ × ℤ) (l : List (ℤ × ℤ)) : List (ℤ × ℤ) :=
    l.map (addPt (scale4 p))
  let boxPiece (b : Bool) (i : Fin m) : List (ℤ × ℤ) :=
    if _ : i.val = 0 then mapBox (pt i) (startPiece b (dir ⟨0, by omega⟩))
    else if _ : i.val = m - 1 then mapBox (pt i) (endPiece b (dir ⟨m - 2, by omega⟩))
    else mapBox (pt i) (turnPiece b (dir ⟨i.val - 1, by omega⟩) (dir ⟨i.val, by omega⟩))
  let seg (b : Bool) (i : Fin m) : List (ℤ × ℤ) :=
    if hlt : i.val < m - 1 then boxPiece b i ++ [bridgePt b (pt i) (dir ⟨i.val, hlt⟩)]
    else boxPiece b i
  let rail (b : Bool) : List (ℤ × ℤ) := (List.finRange m).flatMap (seg b)
  have hnb_at : ∀ i : Fin m, (h0 : i.val ≠ 0) → (hl : i.val ≠ m - 1) →
      dir ⟨i.val, by have := i.isLt; omega⟩ ≠
        (dir ⟨i.val - 1, by have := i.isLt; omega⟩).opp := by
    intro i h0 hl
    have hlt := i.isLt
    have h := hdir_no_back ⟨i.val - 1, by omega⟩
    have hidx : (⟨i.val - 1 + 1, by omega⟩ : Fin (m - 1)) = ⟨i.val, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rwa [hidx] at h
  have hbox_inBox : ∀ b i q, q ∈ boxPiece b i → inBox (pt i) q := by
    intro b i q hq; dsimp only [boxPiece] at hq; split_ifs at hq with h0 hl
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
      have h := (startEnd_props b _).2.2.2.2.1 r hr
      exact ⟨by dsimp [addPt, scale4]; omega, by dsimp [addPt, scale4]; omega,
        by dsimp [addPt, scale4]; omega, by dsimp [addPt, scale4]; omega⟩
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
      have h := (startEnd_props b _).2.2.2.2.2 r hr
      exact ⟨by dsimp [addPt, scale4]; omega, by dsimp [addPt, scale4]; omega,
        by dsimp [addPt, scale4]; omega, by dsimp [addPt, scale4]; omega⟩
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
      have h := (turnPiece_props b _ _ (hnb_at i h0 hl)).2.2.1 r hr
      exact ⟨by dsimp [addPt, scale4]; omega, by dsimp [addPt, scale4]; omega,
        by dsimp [addPt, scale4]; omega, by dsimp [addPt, scale4]; omega⟩
  have hbox_nodup : ∀ b i, (boxPiece b i).Nodup := by
    intro b i
    have hm_nd : ∀ p l, l.Nodup → (mapBox p l).Nodup := fun p l hl ↦
      hl.map fun _ _ h ↦ Prod.ext (by simp [addPt] at h; omega) (by simp [addPt] at h; omega)
    dsimp only [boxPiece]; split_ifs with h0 hl
    · exact hm_nd _ _ (startEnd_props b _).1
    · exact hm_nd _ _ (startEnd_props b _).2.1
    · exact hm_nd _ _ (turnPiece_props b _ _ (hnb_at i h0 hl)).1
  have hbox_chain : ∀ b i, (boxPiece b i).IsChain IntGridAdj := by
    intro b i
    have hm_ch : ∀ p l, isChainBool l = true → (mapBox p l).IsChain IntGridAdj := fun p l hl ↦
      list_isChain_map (fun _ _ h ↦ intGridAdj_addPt_left _ _ _ h) (isChain_of_bool l hl)
    dsimp only [boxPiece]; split_ifs with h0 hl
    · exact hm_ch _ _ (startEnd_props b _).2.2.1
    · exact hm_ch _ _ (startEnd_props b _).2.2.2.1
    · exact hm_ch _ _ (turnPiece_props b _ _ (hnb_at i h0 hl)).2.1
  have hbox_head : ∀ b (i : Fin m), 0 < i.val →
      (boxPiece b i).head? = some (addPt (scale4 (pt i))
        (addPt (-(dir ⟨i.val - 1, by omega⟩).vec.1, -(dir ⟨i.val - 1, by omega⟩).vec.2)
          ((dir ⟨i.val - 1, by omega⟩).rot b).vec)) := by
    intro b i hi; have hlt := i.isLt; dsimp only [boxPiece]
    have h0 : i.val ≠ 0 := by omega
    simp only [h0, ↓reduceDIte]; split_ifs with hl
    · have hidx : (⟨i.val - 1, by omega⟩ : Fin (m - 1)) = ⟨m - 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx]; simp [mapBox, endPiece]
    · rw [List.head?_map, (turnPiece_props b _ _ (hnb_at i h0 hl)).2.2.2.1]; rfl
  have hbox_last : ∀ b (i : Fin m) (hlt : i.val < m - 1),
      (boxPiece b i).getLast? = some (addPt (scale4 (pt i))
        (addPt (dir ⟨i.val, hlt⟩).vec ((dir ⟨i.val, hlt⟩).rot b).vec)) := by
    intro b i hlt; dsimp only [boxPiece]; split_ifs with h0 hl
    · have hidx : (⟨i.val, hlt⟩ : Fin (m - 1)) = ⟨0, by omega⟩ := Fin.ext h0
      rw [hidx]; simp [mapBox, startPiece]
    · omega
    · rw [List.getLast?_map, (turnPiece_props b _ _ (hnb_at i h0 hl)).2.2.2.2]; rfl
  have hbridge_inj : ∀ {i₁ i₂ : Fin (m - 1)} {b₁ b₂ : Bool},
      bridgePt b₁ (pt ⟨i₁.val, by omega⟩) (dir i₁) =
        bridgePt b₂ (pt ⟨i₂.val, by omega⟩) (dir i₂) → i₁ = i₂ ∧ b₁ = b₂ := by
    intro i₁ i₂ b₁ b₂ heq
    rcases bridgePt_eq_imp heq with ⟨hp, _, hb⟩ | ⟨hp, hd, _⟩
    · have hv : (⟨i₁.val, by omega⟩ : Fin m).val = (⟨i₂.val, by omega⟩ : Fin m).val :=
        congrArg Fin.val (hpt_inj hp)
      exact ⟨Fin.ext hv, hb⟩
    · exfalso
      have hi2 : i₂.val = i₁.val + 1 :=
        congrArg Fin.val (hpt_inj (hp.trans (hdir_spec i₁).symm))
      have hp1 : pt ⟨i₂.val + 1, by omega⟩ = pt ⟨i₁.val, by omega⟩ := by
        rw [hdir_spec i₂, hd, hp]
        cases dir i₁ <;> exact Prod.ext (by dsimp [addPt, GridDir.vec, GridDir.opp]; omega)
          (by dsimp [addPt, GridDir.vec, GridDir.opp]; omega)
      have hi1 : i₂.val + 1 = i₁.val := congrArg Fin.val (hpt_inj hp1)
      omega
  have hseg_mem : ∀ b i q, q ∈ seg b i →
      q ∈ boxPiece b i ∨
        ∃ hlt : i.val < m - 1, q = bridgePt b (pt i) (dir ⟨i.val, hlt⟩) := by
    intro b i q hq; dsimp only [seg] at hq; split_ifs at hq with hlt
    · rcases List.mem_append.mp hq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨hlt, List.mem_singleton.mp h⟩
    · exact Or.inl hq
  have hseg_disj_all : ∀ b₁ b₂ i₁ i₂ q, (b₁ ≠ b₂ ∨ i₁ ≠ i₂) →
      q ∈ seg b₁ i₁ → q ∉ seg b₂ i₂ := by
    intro b₁ b₂ i₁ i₂ q hne hq1 hq2
    rcases hseg_mem b₁ i₁ q hq1 with hb1 | ⟨hlt1, hq1_eq⟩ <;>
      rcases hseg_mem b₂ i₂ q hq2 with hb2 | ⟨hlt2, hq2_eq⟩
    · have hi : i₁ = i₂ :=
        hpt_inj (inBox_unique (hbox_inBox b₁ i₁ q hb1) (hbox_inBox b₂ i₂ q hb2))
      subst hi
      have hbb : b₁ ≠ b₂ := hne.resolve_right (not_not.mpr rfl)
      have hbox_LR : ∀ r ∈ boxPiece true i₁, r ∉ boxPiece false i₁ := by
        intro r hr1 hr2
        have hinj : Function.Injective (addPt (scale4 (pt i₁))) := fun _ _ h ↦
          Prod.ext (by simp [addPt] at h; omega) (by simp [addPt] at h; omega)
        dsimp only [boxPiece] at hr1 hr2; split_ifs at hr1 hr2 with h0 hl
        · obtain ⟨u1, hu1, e1⟩ := List.mem_map.mp hr1
          obtain ⟨u2, hu2, e2⟩ := List.mem_map.mp hr2
          exact (startEnd_disj _).1 u1 hu1 ((hinj (e1.trans e2.symm)) ▸ hu2)
        · obtain ⟨u1, hu1, e1⟩ := List.mem_map.mp hr1
          obtain ⟨u2, hu2, e2⟩ := List.mem_map.mp hr2
          exact (startEnd_disj _).2 u1 hu1 ((hinj (e1.trans e2.symm)) ▸ hu2)
        · obtain ⟨u1, hu1, e1⟩ := List.mem_map.mp hr1
          obtain ⟨u2, hu2, e2⟩ := List.mem_map.mp hr2
          exact turnPiece_disj _ _ (hnb_at i₁ h0 hl) u1 hu1 ((hinj (e1.trans e2.symm)) ▸ hu2)
      cases b₁ <;> cases b₂
      · exact hbb rfl
      · exact hbox_LR q hb2 hb1
      · exact hbox_LR q hb1 hb2
      · exact hbb rfl
    · exact bridgePt_not_inBox _ _ _ _ (hq2_eq ▸ hbox_inBox b₁ i₁ q hb1)
    · exact bridgePt_not_inBox _ _ _ _ (hq1_eq ▸ hbox_inBox b₂ i₂ q hb2)
    · obtain ⟨hi, hb⟩ := hbridge_inj (i₁ := ⟨i₁.val, hlt1⟩)
        (i₂ := ⟨i₂.val, hlt2⟩) (hq1_eq.symm.trans hq2_eq)
      rcases hne with hbb | hii
      · exact hbb hb
      · exact hii (Fin.ext (congrArg (Fin.val : Fin (m - 1) → ℕ) hi))
  have hrail_nodup : ∀ b, (rail b).Nodup := by
    intro b
    rw [List.nodup_flatMap]
    refine ⟨fun i _ ↦ ?_,
      List.Pairwise.imp (fun hne q h1 h2 ↦ hseg_disj_all b b _ _ q (Or.inr hne) h1 h2)
        (List.nodup_finRange m)⟩
    dsimp only [seg]; split_ifs with hlt
    · rw [List.nodup_append]
      refine ⟨hbox_nodup b i, List.nodup_singleton _, fun q hq r hr heq ↦ ?_⟩
      rw [List.mem_singleton] at hr
      exact bridgePt_not_inBox _ _ _ _ ((heq.trans hr) ▸ hbox_inBox b i q hq)
    · exact hbox_nodup b i
  have hseg_ne : ∀ b i, seg b i ≠ [] := by
    intro b i
    dsimp only [seg]; split_ifs with hlt
    · exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    · dsimp only [boxPiece]; split_ifs with h0 hl
      · simp [mapBox, startPiece]
      · simp [mapBox, endPiece]
      · omega
  have hseg_head : ∀ b i, (seg b i).head? = (boxPiece b i).head? := by
    intro b i
    dsimp only [seg]; split_ifs with hlt
    · refine List.head?_append_of_ne_nil _ ?_
      dsimp only [boxPiece]; split_ifs with h0 hl
      · simp [mapBox, startPiece]
      · omega
      · intro hnil
        have hh := (turnPiece_props b _ _ (hnb_at i h0 hl)).2.2.2.1
        have hnone :
            (mapBox (pt i) (turnPiece b (dir ⟨i.val - 1, by omega⟩)
              (dir ⟨i.val, by omega⟩))).head? = none := by
          rw [hnil]; rfl
        simp only [mapBox, List.head?_map, hh, Option.map_some] at hnone
        exact nomatch hnone
    · rfl
  have hrail_chain : ∀ b, (rail b).IsChain IntGridAdj := by
    intro b
    have hseg_ch : ∀ i, (seg b i).IsChain IntGridAdj := by
      intro i
      dsimp only [seg]; split_ifs with hlt
      · refine list_isChain_append_of_adj (hbox_chain b i) (List.IsChain.singleton _) ?_
        intro a ha c hc
        rw [hbox_last b i hlt, Option.mem_some_iff] at ha
        simp only [List.head?_cons, Option.mem_some_iff] at hc
        subst ha; subst hc; exact bridgePt_adj_last b (pt i) (dir ⟨i.val, hlt⟩)
      · exact hbox_chain b i
    have haux : ∀ k : ℕ, (hk : k ≤ m) →
        (((List.finRange m).take k).flatMap (seg b)).IsChain IntGridAdj ∧
        (∀ _ : 0 < k, (((List.finRange m).take k).flatMap (seg b)).getLast? =
          (seg b ⟨k - 1, by omega⟩).getLast?) := by
      intro k; induction k with
      | zero => intro _; exact ⟨by simp, fun h ↦ (Nat.lt_irrefl 0 h).elim⟩
      | succ k ih =>
        intro hkm; obtain ⟨hck, hlk⟩ := ih (by omega)
        have ht : (List.finRange m).take (k + 1) =
            (List.finRange m).take k ++ [⟨k, by omega⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
        rw [ht, List.flatMap_append, List.flatMap_singleton]
        refine ⟨list_isChain_append_of_adj hck (hseg_ch ⟨k, by omega⟩) ?_, fun _ ↦
          List.getLast?_append_of_ne_nil _ (hseg_ne b ⟨k, by omega⟩)⟩
        intro a ha c hc
        cases k with
        | zero => simp at ha
        | succ k' =>
          rw [hlk (Nat.succ_pos _)] at ha
          have ha' : a = bridgePt b (pt ⟨k', by omega⟩) (dir ⟨k', by omega⟩) := by
            dsimp only [seg] at ha
            split_ifs at ha
            · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at ha
              simp only [List.getLast?_singleton, Option.mem_some_iff] at ha
              exact ha.symm
            · omega
          have hk'1 : k' + 1 < m := by omega
          have hk'm : k' < m - 1 := by omega
          rw [hseg_head, hbox_head b ⟨k' + 1, hk'1⟩ (Nat.succ_pos k'),
            Option.mem_some_iff] at hc
          subst ha'; subst hc
          have hidx : (⟨k' + 1 - 1, by omega⟩ : Fin (m - 1)) = ⟨k', hk'm⟩ := Fin.ext rfl
          rw [hidx, hdir_spec ⟨k', hk'm⟩]
          exact bridgePt_adj_next b (pt ⟨k', by omega⟩) (dir ⟨k', hk'm⟩)
    have hfull := (haux m le_rfl).1
    rwa [List.take_of_length_le (by simp)] at hfull
  have hrail_len : ∀ b, 2 ≤ (rail b).length := by
    intro b
    have hsub : (seg b ⟨0, by omega⟩).length ≤ (rail b).length := by
      dsimp only [rail]; rw [List.length_flatMap]
      exact List.le_sum_of_mem (List.mem_map_of_mem (List.mem_finRange _))
    have h0 : 2 ≤ (seg b ⟨0, by omega⟩).length := by
      dsimp only [seg, boxPiece]; simp [show (0 : ℕ) < m - 1 by omega, mapBox, startPiece]
    omega
  have hbox_half : ∀ p q, inBox p q → ‖intGridPt q / 4 - intGridPt p‖ ≤ 1 / 2 := by
    intro p q ⟨h1, h2, h3, h4⟩
    have h1' : (4 * p.1 - 1 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast h1
    have h2' : (q.1 : ℝ) ≤ (4 * p.1 + 1 : ℝ) := by exact_mod_cast h2
    have h3' : (4 * p.2 - 1 : ℝ) ≤ (q.2 : ℝ) := by exact_mod_cast h3
    have h4' : (q.2 : ℝ) ≤ (4 * p.2 + 1 : ℝ) := by exact_mod_cast h4
    have := norm_div4_sub_of_bound (p := p) (q := q) (c := 1 / 4)
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
    linarith
  have hrail_near : ∀ b q, q ∈ rail b →
      ∃ p ∈ L, ‖intGridPt q / 4 - intGridPt p‖ ≤ 1 := by
    intro b q hq; obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp hq
    refine ⟨pt i, List.getElem_mem _, ?_⟩
    rcases hseg_mem b i q hi with hb | ⟨hlt, rfl⟩
    · linarith [hbox_half _ _ (hbox_inBox b i q hb)]
    · have hbd : ∀ (d : GridDir) (p : ℤ × ℤ),
          |((bridgePt b p d).1 : ℝ) - 4 * (p.1 : ℝ)| ≤ 4 * (1 / 2) ∧
          |((bridgePt b p d).2 : ℝ) - 4 * (p.2 : ℝ)| ≤ 4 * (1 / 2) := fun d p ↦ by
        cases b <;> cases d <;>
          simp only [bridgePt, addPt, scale4, GridDir.vec, GridDir.rot] <;>
          exact ⟨abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩,
            abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
      have := norm_div4_sub_of_bound (hbd (dir ⟨i.val, hlt⟩) (pt i)).1
        (hbd (dir ⟨i.val, hlt⟩) (pt i)).2
      linarith
  have hrail_end_inBox : ∀ b,
      (∀ h : 0 < (rail b).length, inBox (pt ⟨0, by omega⟩) ((rail b)[0]'h)) ∧
      (∀ h : 0 < (rail b).length,
        inBox (pt ⟨m - 1, by omega⟩) ((rail b)[(rail b).length - 1]'(by omega))) := by
    intro b
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hcons : ∃ tl, List.finRange m = ⟨0, by omega⟩ :: tl := by
        cases hfr : List.finRange m with
        | nil => have := congrArg List.length hfr; simp at this; omega
        | cons a tl =>
          have h0 : (List.finRange m).head? = some (⟨0, by omega⟩ : Fin m) := by
            rw [List.head?_eq_getElem?]; simp [show 0 < m by omega]
          rw [hfr] at h0; simp only [List.head?_cons, Option.some.injEq] at h0
          exact ⟨tl, h0 ▸ rfl⟩
      obtain ⟨tl, htl⟩ := hcons
      have hh : (rail b).head? = some ((rail b)[0]'h) := by
        rw [List.head?_eq_getElem?]; simp [h]
      have hh2 : (rail b).head? = (boxPiece b ⟨0, by omega⟩).head? := by
        dsimp only [rail]; rw [htl, List.flatMap_cons,
          List.head?_append_of_ne_nil _ (hseg_ne b _), hseg_head]
      rw [hh] at hh2
      exact hbox_inBox b ⟨0, by omega⟩ _ (List.mem_of_head? hh2.symm)
    · have hne : List.finRange m ≠ [] := by
        intro hc; have := congrArg List.length hc; simp at this; omega
      have hlast : List.finRange m = (List.finRange m).dropLast ++ [⟨m - 1, by omega⟩] := by
        have hl : (List.finRange m).getLast hne = ⟨m - 1, by omega⟩ := by
          rw [List.getLast_eq_getElem]; simp
        rw [← hl]; exact (List.dropLast_append_getLast hne).symm
      have hl : (rail b).getLast? = some ((rail b)[(rail b).length - 1]'(by omega)) := by
        rw [List.getLast?_eq_getElem?]; simp [show (rail b).length - 1 < (rail b).length by omega]
      have hl2 : (rail b).getLast? = (boxPiece b ⟨m - 1, by omega⟩).getLast? := by
        dsimp only [rail]; rw [hlast, List.flatMap_append, List.flatMap_singleton,
          List.getLast?_append_of_ne_nil _ (hseg_ne b _)]
        dsimp only [seg]; simp
      rw [hl] at hl2
      exact hbox_inBox b ⟨m - 1, by omega⟩ _ (List.mem_of_getLast? hl2.symm)
  refine ⟨rail true, rail false, hrail_nodup true, hrail_nodup false, hrail_chain true,
    hrail_chain false, hrail_len true, hrail_len false, ?_, hrail_near true, hrail_near false,
    fun _ h ↦ hbox_half _ _ ((hrail_end_inBox true).1 h),
    fun _ h ↦ hbox_half _ _ ((hrail_end_inBox false).1 h),
    fun _ h ↦ hbox_half _ _ ((hrail_end_inBox true).2 h),
    fun _ h ↦ hbox_half _ _ ((hrail_end_inBox false).2 h)⟩
  intro q h1 h2
  obtain ⟨i₁, -, hi₁⟩ := List.mem_flatMap.mp h1
  obtain ⟨i₂, -, hi₂⟩ := List.mem_flatMap.mp h2
  have htf : true ≠ false := by decide
  exact hseg_disj_all true false i₁ i₂ q (Or.inl htf) hi₁ hi₂

private lemma abs_floor_sub_le_one {M : ℝ} (hM : 0 < M) {x y : ℝ}
    (hxy : |x - y| < 1 / (2 * M)) : |⌊M * x⌋ - ⌊M * y⌋| ≤ 1 := by
  have hx1 := Int.floor_le (M * x)
  have hx2 := Int.lt_floor_add_one (M * x)
  have hy1 := Int.floor_le (M * y)
  have hy2 := Int.lt_floor_add_one (M * y)
  have h3 : |M * x - M * y| < 1 / 2 := by
    rw [← mul_sub, abs_mul, abs_of_pos hM]
    have := mul_lt_mul_of_pos_left hxy hM
    have heq : M * (1 / (2 * M)) = 1 / 2 := by field_simp [hM.ne']
    linarith
  rw [abs_lt] at h3
  have hdiff : |(⌊M * x⌋ - ⌊M * y⌋ : ℝ)| < 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have : |(⌊M * x⌋ - ⌊M * y⌋ : ℤ)| < 2 := by exact_mod_cast hdiff
  omega

/-- Find a nodup `IntGridAdj` chain inside an open connected set `V ⊆ ℂ` (at scale `1 / M`). -/
private lemma exists_intGrid_chain_in_open
    {V : Set ℂ} (hV_open : IsOpen V) (hV_conn : IsConnected V)
    {u w : ℂ} (hu : u ∈ V) (hw : w ∈ V) (huw : u ≠ w) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (L : List (ℤ × ℤ)),
      0 < M ∧ 1 / (M : ℝ) < ε / 2 ∧ L.Nodup ∧ L.IsChain IntGridAdj ∧ 2 ≤ L.length ∧
      (∀ p ∈ L, ∀ z : ℂ, ‖z - intGridPt p‖ ≤ 2 → z / (M : ℂ) ∈ V) ∧
      (∀ h0 : 0 < L.length, dist (intGridPt (L[0]'h0) / (M : ℂ)) u < ε / 2) ∧
      (∀ h0 : 0 < L.length,
        dist (intGridPt (L[L.length - 1]'(by omega)) / (M : ℂ)) w < ε / 2) := by
  classical
  obtain ⟨γ, hγV⟩ := ((hV_open.isConnected_iff_isPathConnected).mp hV_conn).joinedIn u hu w hw
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ :
      ∃ δ₀ > 0, ∀ t : I, closedBall (γ t) δ₀ ⊆ V := by
    obtain ⟨δ₀, hδ₀_pos, hthick⟩ :=
      (isCompact_range γ.continuous).exists_thickening_subset_open hV_open
        (fun _ ⟨t, ht⟩ ↦ ht ▸ hγV t)
    refine ⟨δ₀ / 2, half_pos hδ₀_pos, fun t z hz ↦ hthick ?_⟩
    rw [Metric.mem_thickening_iff]
    exact ⟨γ t, mem_range_self t,
      lt_of_le_of_lt (mem_closedBall.mp hz) (half_lt_self hδ₀_pos)⟩
  let δ : ℝ := min (min δ₀ ε) (dist u w / 2)
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₀_pos hε) (half_pos (dist_pos.mpr huw))
  obtain ⟨M, hM⟩ := exists_nat_gt (16 / δ)
  have hM_real : (0 : ℝ) < (M : ℝ) := lt_trans (by positivity) hM
  have hM_pos : 0 < M := Nat.cast_pos.mp hM_real
  have h16M : 16 / (M : ℝ) < δ := by rwa [div_lt_iff₀ hM_real, ← div_lt_iff₀' hδ_pos]
  let good : Set (ℤ × ℤ) :=
    {p | ∃ t : I, dist (intGridPt p / (M : ℂ)) (γ t) < 4 / (M : ℝ)}
  let roundPt (z : ℂ) : ℤ × ℤ := (⌊(M : ℝ) * z.re⌋, ⌊(M : ℝ) * z.im⌋)
  have hround_dist : ∀ z : ℂ,
      dist (intGridPt (roundPt z) / (M : ℂ)) z < 2 / (M : ℝ) := fun z ↦ by
    rw [dist_eq_norm]
    have hnorm := Complex.norm_le_abs_re_add_abs_im (intGridPt (roundPt z) / (M : ℂ) - z)
    have hre : (intGridPt (roundPt z) / (M : ℂ) - z).re =
        ((⌊(M : ℝ) * z.re⌋ : ℝ) - (M : ℝ) * z.re) / (M : ℝ) := by
      rw [Complex.sub_re, show (M : ℂ) = ((M : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_re,
        intGridPt_re]; dsimp only [roundPt]; field_simp [hM_real.ne']
    have him : (intGridPt (roundPt z) / (M : ℂ) - z).im =
        ((⌊(M : ℝ) * z.im⌋ : ℝ) - (M : ℝ) * z.im) / (M : ℝ) := by
      rw [Complex.sub_im, show (M : ℂ) = ((M : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_im,
        intGridPt_im]; dsimp only [roundPt]; field_simp [hM_real.ne']
    have hfl : ∀ x : ℝ, |((⌊x⌋ : ℝ) - x) / (M : ℝ)| < 1 / (M : ℝ) := fun x ↦ by
      rw [abs_div, abs_of_pos hM_real, div_lt_div_iff_of_pos_right hM_real, abs_lt]
      exact ⟨by linarith [Int.lt_floor_add_one x], by linarith [Int.floor_le x]⟩
    rw [hre, him] at hnorm
    have h1 := hfl ((M : ℝ) * z.re); have h2 := hfl ((M : ℝ) * z.im)
    have hsum : 1 / (M : ℝ) + 1 / (M : ℝ) = 2 / (M : ℝ) := by ring
    linarith
  have hgood_ball : ∀ p ∈ good,
      ∀ z : ℂ, ‖z - intGridPt p‖ ≤ 2 → z / (M : ℂ) ∈ V := by
    rintro p ⟨t, ht⟩ z hz
    have hstep : dist (z / (M : ℂ)) (intGridPt p / (M : ℂ)) ≤ 2 / (M : ℝ) := by
      rw [dist_eq_norm, ← sub_div, norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right hz hM_real.le
    have hδ_le : δ ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
    have h6 : 6 / (M : ℝ) < δ₀ := by
      have : 0 < 10 / (M : ℝ) := by positivity
      have : 6 / (M : ℝ) + 10 / (M : ℝ) = 16 / (M : ℝ) := by ring
      linarith
    have h42 : 2 / (M : ℝ) + 4 / (M : ℝ) = 6 / (M : ℝ) := by ring
    exact hδ₀_sub t (mem_closedBall.mpr
      (by linarith [dist_triangle (z / (M : ℂ)) (intGridPt p / (M : ℂ)) (γ t)]))
  let Ggrid : SimpleGraph good :=
    { Adj := fun p q ↦ IntGridAdj p.val q.val
      symm := ⟨fun _ _ h ↦ by
        rcases h with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
        · exact Or.inl ⟨h1.symm, Or.inr h2⟩
        · exact Or.inl ⟨h1.symm, Or.inl h2⟩
        · exact Or.inr ⟨h2.symm, Or.inr h1⟩
        · exact Or.inr ⟨h2.symm, Or.inl h1⟩⟩
      loopless := ⟨fun _ h ↦ by rcases h with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> omega⟩ }
  have huc : UniformContinuous γ := CompactSpace.uniformContinuous_of_continuous γ.continuous
  obtain ⟨η, hη_pos, hη⟩ :=
    Metric.uniformContinuous_iff.mp huc (1 / (2 * (M : ℝ))) (by positivity)
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / η)
  have hK_real : (0 : ℝ) < (K : ℝ) := lt_trans (by positivity) hK
  have hK_pos : 0 < K := Nat.cast_pos.mp hK_real
  have hstep_η : 1 / (K : ℝ) < η := by rwa [div_lt_iff₀ hK_real, ← div_lt_iff₀' hη_pos]
  let samp : Fin (K + 1) → I := fun k ↦
    ⟨(k.val : ℝ) / (K : ℝ), div_nonneg (Nat.cast_nonneg _) hK_real.le,
      (div_le_one hK_real).mpr (by exact_mod_cast Nat.le_of_lt_succ k.isLt)⟩
  let gPt : Fin (K + 1) → good := fun k ↦
    ⟨roundPt (γ (samp k)), samp k, lt_trans (hround_dist (γ (samp k))) (by
      have : 0 < 2 / (M : ℝ) := by positivity
      have : 2 / (M : ℝ) + 2 / (M : ℝ) = 4 / (M : ℝ) := by ring
      linarith)⟩
  have hreach_step : ∀ k : Fin K,
      Ggrid.Reachable (gPt ⟨k.val, by omega⟩) (gPt ⟨k.val + 1, by omega⟩) := by
    intro k
    have hdist_γ : dist (γ (samp ⟨k.val, by omega⟩)) (γ (samp ⟨k.val + 1, by omega⟩)) <
        1 / (2 * (M : ℝ)) := hη (by
      rw [Subtype.dist_eq, Real.dist_eq]; dsimp only [samp]
      rw [show (k.val : ℝ) / (K : ℝ) - ((k.val + 1 : ℕ) : ℝ) / (K : ℝ) = -1 / (K : ℝ) by
        push_cast; ring, abs_div, abs_neg, abs_one, abs_of_pos hK_real]; exact hstep_η)
    let p₁ := (gPt ⟨k.val, by omega⟩).val; let p₂ := (gPt ⟨k.val + 1, by omega⟩).val
    have hre_sub :
        |(γ (samp ⟨k.val, by omega⟩)).re - (γ (samp ⟨k.val + 1, by omega⟩)).re| <
        1 / (2 * (M : ℝ)) := by
      rw [← Complex.sub_re]
      exact lt_of_le_of_lt (Complex.abs_re_le_norm _) (by simpa [dist_eq_norm] using hdist_γ)
    have him_sub :
        |(γ (samp ⟨k.val, by omega⟩)).im - (γ (samp ⟨k.val + 1, by omega⟩)).im| <
        1 / (2 * (M : ℝ)) := by
      rw [← Complex.sub_im]
      exact lt_of_le_of_lt (Complex.abs_im_le_norm _) (by simpa [dist_eq_norm] using hdist_γ)
    have hre_abs : |p₁.1 - p₂.1| ≤ 1 := abs_floor_sub_le_one hM_real hre_sub
    have him_abs : |p₁.2 - p₂.2| ≤ 1 := abs_floor_sub_le_one hM_real him_sub
    obtain ⟨hre1, hre2⟩ := abs_le.mp hre_abs
    obtain ⟨him1, him2⟩ := abs_le.mp him_abs
    by_cases hx : p₁.1 = p₂.1
    · by_cases hy : p₁.2 = p₂.2
      · rw [show gPt ⟨k.val, by omega⟩ = gPt ⟨k.val + 1, by omega⟩ from
          Subtype.ext (Prod.ext hx hy)]
      · have hy' : p₁.2 + 1 = p₂.2 ∨ p₂.2 + 1 = p₁.2 := by omega
        exact SimpleGraph.Adj.reachable (G := Ggrid) (Or.inl ⟨hx, hy'⟩)
    · by_cases hy : p₁.2 = p₂.2
      · have hx' : p₁.1 + 1 = p₂.1 ∨ p₂.1 + 1 = p₁.1 := by omega
        exact SimpleGraph.Adj.reachable (G := Ggrid) (Or.inr ⟨hy, hx'⟩)
      · have hmid_good : (p₁.1, p₂.2) ∈ good := by
          refine ⟨samp ⟨k.val, by omega⟩, ?_⟩
          have hd1 : dist (intGridPt (p₁.1, p₂.2) / (M : ℂ)) (intGridPt p₁ / (M : ℂ)) ≤
              1 / (M : ℝ) := by
            rw [dist_eq_norm, ← sub_div, norm_div, Complex.norm_natCast]
            have hnorm :=
              Complex.norm_le_abs_re_add_abs_im (intGridPt (p₁.1, p₂.2) - intGridPt p₁)
            have hre0 : (intGridPt (p₁.1, p₂.2) - intGridPt p₁).re = 0 := by
              rw [Complex.sub_re, intGridPt_re, intGridPt_re]; ring
            have him0 : (intGridPt (p₁.1, p₂.2) - intGridPt p₁).im =
                ((p₂.2 - p₁.2 : ℤ) : ℝ) := by
              rw [Complex.sub_im, intGridPt_im, intGridPt_im]; push_cast; ring
            rw [hre0, abs_zero, zero_add, him0] at hnorm
            have habs : |((p₂.2 - p₁.2 : ℤ) : ℝ)| ≤ 1 := by
              have hle : |p₂.2 - p₁.2| ≤ 1 := abs_le.mpr ⟨by omega, by omega⟩
              exact_mod_cast hle
            exact div_le_div_of_nonneg_right (hnorm.trans habs) hM_real.le
          have h34 : 1 / (M : ℝ) + 2 / (M : ℝ) < 4 / (M : ℝ) := by
            have : 0 < 1 / (M : ℝ) := by positivity
            have : 1 / (M : ℝ) + 2 / (M : ℝ) + 1 / (M : ℝ) = 4 / (M : ℝ) := by ring
            linarith
          linarith [dist_triangle (intGridPt (p₁.1, p₂.2) / (M : ℂ))
            (intGridPt p₁ / (M : ℂ)) (γ (samp ⟨k.val, by omega⟩)),
            hround_dist (γ (samp ⟨k.val, by omega⟩))]
        have hy' : p₁.2 + 1 = p₂.2 ∨ p₂.2 + 1 = p₁.2 := by omega
        have hx' : p₁.1 + 1 = p₂.1 ∨ p₂.1 + 1 = p₁.1 := by omega
        exact (SimpleGraph.Adj.reachable (G := Ggrid) (u := gPt ⟨k.val, by omega⟩)
          (v := ⟨(p₁.1, p₂.2), hmid_good⟩) (Or.inl ⟨rfl, hy'⟩)).trans
          (SimpleGraph.Adj.reachable (G := Ggrid) (u := ⟨(p₁.1, p₂.2), hmid_good⟩)
            (v := gPt ⟨k.val + 1, by omega⟩) (Or.inr ⟨rfl, hx'⟩))
  have hreach_all : ∀ k : ℕ, (hk : k ≤ K) →
      Ggrid.Reachable (gPt ⟨0, by omega⟩) (gPt ⟨k, by omega⟩) := by
    intro k; induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih => intro hk; exact (ih (by omega)).trans (hreach_step ⟨k, by omega⟩)
  obtain ⟨W⟩ := hreach_all K le_rfl
  let P := W.bypass
  let L : List (ℤ × ℤ) := P.support.map Subtype.val
  have hg0_eq : (gPt ⟨0, by omega⟩).val = roundPt u := by
    have : samp ⟨0, by omega⟩ = 0 := Subtype.ext (by simp [samp])
    dsimp only [gPt]; rw [this, γ.source]
  have hgK_eq : (gPt ⟨K, by omega⟩).val = roundPt w := by
    have : samp ⟨K, by omega⟩ = 1 := Subtype.ext (by simp [samp, hK_real.ne'])
    dsimp only [gPt]; rw [this, γ.target]
  have hstart_ne_end : gPt ⟨0, by omega⟩ ≠ gPt ⟨K, by omega⟩ := fun heq ↦ by
    have hpt : roundPt u = roundPt w := hg0_eq.symm.trans ((congrArg Subtype.val heq).trans hgK_eq)
    have hdw := hround_dist w; rw [← hpt] at hdw
    have hδ_le : δ ≤ dist u w / 2 := min_le_right _ _
    have h4 : 2 / (M : ℝ) + 2 / (M : ℝ) < δ := by
      have : 0 < 12 / (M : ℝ) := by positivity
      have : 2 / (M : ℝ) + 2 / (M : ℝ) + 12 / (M : ℝ) = 16 / (M : ℝ) := by ring
      linarith
    linarith [dist_triangle_left u w (intGridPt (roundPt u) / (M : ℂ)), hround_dist u]
  have hL_len : 2 ≤ L.length := by
    have h1 : 1 ≤ P.length := Nat.pos_of_ne_zero fun h0 ↦
      hstart_ne_end (SimpleGraph.Walk.eq_of_length_eq_zero h0)
    have hsup : L.length = P.length + 1 := by
      dsimp only [L]; rw [List.length_map, SimpleGraph.Walk.length_support]
    omega
  have hδ_le_ε : δ ≤ ε := (min_le_left _ _).trans (min_le_right _ _)
  have h2M_lt : 2 / (M : ℝ) < ε / 2 := by
    have : 16 / (M : ℝ) = 8 * (2 / (M : ℝ)) := by ring
    linarith
  have h1M_lt : 1 / (M : ℝ) < ε / 2 := by
    have : 2 / (M : ℝ) = 2 * (1 / (M : ℝ)) := by ring
    have : 0 < 1 / (M : ℝ) := by positivity
    linarith
  refine ⟨M, L, hM_pos, h1M_lt, W.bypass_isPath.support_nodup.map Subtype.val_injective,
    list_isChain_map (f := Subtype.val) (fun _ _ h ↦ h) P.isChain_adj_support, hL_len,
    ?_, ?_, ?_⟩
  · intro p hp z hz; obtain ⟨q, -, rfl⟩ :=
      List.mem_map.mp hp; exact hgood_ball q.val q.property z hz
  · intro h0
    have hEq : L[0]'h0 = roundPt u := by
      dsimp only [L]
      rw [List.getElem_map, ← List.head_eq_getElem_zero (SimpleGraph.Walk.support_ne_nil P),
        SimpleGraph.Walk.head_support, hg0_eq]
    rw [hEq]; linarith [hround_dist u]
  · intro h0
    have hEq : L[L.length - 1]'(by omega) = roundPt w := by
      have hne : P.support ≠ [] := SimpleGraph.Walk.support_ne_nil P
      have hlen_eq : L.length = P.support.length := List.length_map _
      dsimp only [L]; rw [List.getElem_map]
      have hlast : P.support[L.length - 1]'(by omega) = P.support.getLast hne := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      rw [hlast, SimpleGraph.Walk.getLast_support, hgK_eq]
    rw [hEq]; linarith [hround_dist w]

/-- **Two disjoint parallel rails in an open connected planar set**: any two distinct points
`u ≠ w` in an open connected subset `V ⊆ ℂ` are joined by two completely disjoint injective
curves inside `V` whose endpoints lie in `ball u ε` and `ball w ε`. -/
theorem exists_two_disjoint_rails_in_open
    {V : Set ℂ} (hV_open : IsOpen V) (hV_conn : IsConnected V)
    {u w : ℂ} (hu : u ∈ V) (hw : w ∈ V) (huw : u ≠ w) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₁ R₂ : C(I, ℂ),
      Function.Injective R₁ ∧ Function.Injective R₂ ∧
      range R₁ ⊆ V ∧ range R₂ ⊆ V ∧ Disjoint (range R₁) (range R₂) ∧
      R₁ 0 ∈ ball u ε ∧ R₂ 0 ∈ ball u ε ∧
      R₁ 1 ∈ ball w ε ∧ R₂ 1 ∈ ball w ε := by
  obtain ⟨M, L, hM_pos, hMε, hnd, hch, hlen, hgood, hstart, hend⟩ :=
    exists_intGrid_chain_in_open hV_open hV_conn hu hw huw hε
  obtain ⟨L₁, L₂, hnd1, hnd2, hch1, hch2, hlen1, hlen2, hdisj, hnear1, hnear2,
    h0_1, h0_2, h1_1, h1_2⟩ := exists_parallel_intGrid_chains L hnd hch hlen
  obtain ⟨γ₁, hγ₁_inj, hγ₁_rng⟩ := exists_path_of_intGrid_chain L₁ hnd1 hch1 hlen1
  obtain ⟨γ₂, hγ₂_inj, hγ₂_rng⟩ := exists_path_of_intGrid_chain L₂ hnd2 hch2 hlen2
  have hM_real : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have h4M_ne : (4 * (M : ℂ)) ≠ 0 := by
    have : (4 * (M : ℝ)) ≠ 0 := by positivity
    exact_mod_cast this
  let sc : ℂ → ℂ := fun z ↦ z / (4 * (M : ℂ))
  have hsc_inj : Function.Injective sc := fun _ _ h ↦ (div_left_inj₀ h4M_ne).mp h
  let R₁ : C(I, ℂ) :=
    ⟨fun t ↦ sc (γ₁ t), (continuous_id.div_const _).comp γ₁.continuous⟩
  let R₂ : C(I, ℂ) :=
    ⟨fun t ↦ sc (γ₂ t), (continuous_id.div_const _).comp γ₂.continuous⟩
  have hseg_in_V : ∀ (L' : List (ℤ × ℤ)), L'.IsChain IntGridAdj →
      (∀ q ∈ L', ∃ p ∈ L, ‖intGridPt q / 4 - intGridPt p‖ ≤ 1) →
      ∀ (i : Fin (L'.length - 1)) (z : ℂ),
        z ∈ segment ℝ (intGridPt (L'[i.val]'(by omega)))
          (intGridPt (L'[i.val + 1]'(by omega))) → sc z ∈ V := by
    intro L' hch' hnear' i z hz
    obtain ⟨p, hpL, hpn⟩ := hnear' (L'[i.val]'(by omega)) (List.getElem_mem _)
    have hstep1 : ‖intGridPt (L'[i.val + 1]'(by omega)) -
        intGridPt (L'[i.val]'(by omega))‖ ≤ 1 := by
      rcases (intGridAdj_iff_exists_dir _ _).mp
        (List.isChain_iff_getElem.mp hch' i.val (by omega)) with ⟨d, hd⟩
      rw [hd]
      have hnorm := Complex.norm_le_abs_re_add_abs_im
        (intGridPt (addPt (L'[i.val]'(by omega)) d.vec) - intGridPt (L'[i.val]'(by omega)))
      rw [Complex.sub_re, Complex.sub_im, intGridPt_re, intGridPt_re,
        intGridPt_im, intGridPt_im] at hnorm
      cases d <;>
        (dsimp only [addPt, GridDir.vec] at hnorm ⊢; push_cast at hnorm;
          simp only [add_sub_cancel_left, abs_zero, abs_one, abs_neg] at hnorm;
          linarith)
    obtain ⟨t₁, t₂, ht₁, ht₂, ht12, hzeq⟩ := hz
    have hdist_q : ‖z - intGridPt (L'[i.val]'(by omega))‖ ≤ 1 := by
      rw [show z - intGridPt (L'[i.val]'(by omega)) =
          t₂ • (intGridPt (L'[i.val + 1]'(by omega)) - intGridPt (L'[i.val]'(by omega))) by
        rw [← hzeq, show t₁ = 1 - t₂ by linarith]; simp [sub_smul, smul_sub]; ring,
        norm_smul, Real.norm_of_nonneg ht₂]
      nlinarith
    have h1 : ‖z / 4 - intGridPt (L'[i.val]'(by omega)) / 4‖ ≤ 1 / 4 := by
      rw [← sub_div, norm_div, Complex.norm_ofNat]; linarith
    rw [show sc z = (z / 4) / (M : ℂ) by dsimp only [sc]; ring]
    exact hgood p hpL (z / 4) (by
      linarith [norm_sub_le_norm_sub_add_norm_sub (z / 4) (intGridPt (L'[i.val]'(by omega)) / 4)
        (intGridPt p)])
  have hball_pt : ∀ (q p : ℤ × ℤ) (c : ℂ),
      ‖intGridPt q / 4 - intGridPt p‖ ≤ 1 / 2 →
      dist (intGridPt p / (M : ℂ)) c < ε / 2 →
      sc (intGridPt q) ∈ ball c ε := by
    intro q p c hqp hpc; rw [mem_ball]
    have hstep : dist (sc (intGridPt q)) (intGridPt p / (M : ℂ)) ≤ 1 / (2 * (M : ℝ)) := by
      rw [dist_eq_norm, show sc (intGridPt q) - intGridPt p / (M : ℂ) =
        (intGridPt q / 4 - intGridPt p) / (M : ℂ) by dsimp only [sc]; ring,
        norm_div, Complex.norm_natCast]
      calc ‖intGridPt q / 4 - intGridPt p‖ / (M : ℝ) ≤ (1 / 2) / (M : ℝ) :=
            div_le_div_of_nonneg_right hqp hM_real.le
        _ = 1 / (2 * (M : ℝ)) := by ring
    have hhalf : 1 / (2 * (M : ℝ)) < ε / 2 := by
      have : 1 / (2 * (M : ℝ)) = (1 / (M : ℝ)) / 2 := by ring
      linarith
    linarith [dist_triangle (sc (intGridPt q)) (intGridPt p / (M : ℂ)) c]
  refine ⟨R₁, R₂, hsc_inj.comp hγ₁_inj, hsc_inj.comp hγ₂_inj,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hγ₁_rng ▸ mem_range_self t)
    exact hseg_in_V L₁ hch1 hnear1 i (γ₁ t) hi
  · rintro _ ⟨t, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hγ₂_rng ▸ mem_range_self t)
    exact hseg_in_V L₂ hch2 hnear2 i (γ₂ t) hi
  · rw [Set.disjoint_left]; rintro _ ⟨t₁, rfl⟩ ⟨t₂, ht₂⟩
    obtain ⟨i₁, hi₁⟩ := mem_iUnion.mp (hγ₁_rng ▸ mem_range_self t₁)
    have hγ₂_mem : γ₁ t₁ ∈ range γ₂ := ⟨t₂, (hsc_inj ht₂.symm).symm⟩
    rw [hγ₂_rng, mem_iUnion] at hγ₂_mem
    obtain ⟨i₂, hi₂⟩ := hγ₂_mem
    let p₁ := L₁[i₁.val]'(by omega); let q₁ := L₁[i₁.val + 1]'(by omega)
    let p₂ := L₂[i₂.val]'(by omega); let q₂ := L₂[i₂.val + 1]'(by omega)
    have hne_set : ({p₁, q₁} : Set (ℤ × ℤ)) ≠ {p₂, q₂} := fun hs ↦ by
      rcases (hs ▸ Or.inl rfl : p₁ ∈ ({p₂, q₂} : Set (ℤ × ℤ))) with h | h
      · exact hdisj p₁ (List.getElem_mem _) (h ▸ List.getElem_mem _)
      · exact hdisj p₁ (List.getElem_mem _) (h ▸ List.getElem_mem _)
    obtain ⟨hz1, hz2⟩ := segment_intGridPt_inter
      (List.isChain_iff_getElem.mp hch1 i₁.val (by omega))
      (List.isChain_iff_getElem.mp hch2 i₂.val (by omega)) hne_set hi₁ hi₂
    rcases hz1 with h1 | h1 <;> rcases hz2 with h2 | h2
    · have heq : p₁ = p₂ := intGridPt_injective (h1.symm.trans h2)
      exact hdisj p₁ (List.getElem_mem _) (heq ▸ List.getElem_mem _)
    · have heq : p₁ = q₂ := intGridPt_injective (h1.symm.trans h2)
      exact hdisj p₁ (List.getElem_mem _) (heq ▸ List.getElem_mem _)
    · have heq : q₁ = p₂ := intGridPt_injective (h1.symm.trans h2)
      exact hdisj q₁ (List.getElem_mem _) (heq ▸ List.getElem_mem _)
    · have heq : q₁ = q₂ := intGridPt_injective (h1.symm.trans h2)
      exact hdisj q₁ (List.getElem_mem _) (heq ▸ List.getElem_mem _)
  · change sc (γ₁ 0) ∈ ball u ε; rw [γ₁.source]
    exact hball_pt _ _ u (h0_1 (by omega) (by omega)) (hstart (by omega))
  · change sc (γ₂ 0) ∈ ball u ε; rw [γ₂.source]
    exact hball_pt _ _ u (h0_2 (by omega) (by omega)) (hstart (by omega))
  · change sc (γ₁ 1) ∈ ball w ε; rw [γ₁.target]
    exact hball_pt _ _ w (h1_1 (by omega) (by omega)) (hend (by omega))
  · change sc (γ₂ 1) ∈ ball w ε; rw [γ₂.target]
    exact hball_pt _ _ w (h1_2 (by omega) (by omega)) (hend (by omega))

/-- Trim an injective curve `R : C(I, ℂ)` starting in `C₁` and ending in `C₂` (for disjoint
closed sets `C₁, C₂`) to an injective subpath from its last exit `R s ∈ C₁` to its first
subsequent entry `R e ∈ C₂`. -/
theorem exists_trimmed_subpath_between_disjoint
    {R : C(I, ℂ)} (hR : Function.Injective R) {C₁ C₂ : Set ℂ}
    (hC₁ : IsClosed C₁) (hC₂ : IsClosed C₂) (hdisj : Disjoint C₁ C₂)
    (h0 : R 0 ∈ C₁) (h1 : R 1 ∈ C₂) :
    ∃ (s e : I) (γ : Path (R s) (R e)),
      s < e ∧ Function.Injective γ ∧ range γ = R '' Icc s e ∧
      R s ∈ C₁ ∧ R e ∈ C₂ ∧
      (∀ t : I, s < t → R t ∉ C₁) ∧ (∀ t ∈ Ioo s e, R t ∉ C₁ ∧ R t ∉ C₂) ∧
      (∀ U : Set ℂ, IsOpen U → U ⊆ C₁ → R s ∉ U) ∧
      (∀ U : Set ℂ, IsOpen U → U ⊆ C₂ → R e ∉ U) := by
  let S₁ : Set I := R ⁻¹' C₁
  let s : I := sSup S₁
  have hs_mem : s ∈ S₁ :=
    (hC₁.preimage R.continuous).csSup_mem ⟨0, h0⟩ (OrderTop.bddAbove S₁)
  have hs_after : ∀ t : I, s < t → R t ∉ C₁ := fun t ht htC ↦
    not_le_of_gt ht (le_csSup (OrderTop.bddAbove S₁) htC)
  let S₂ : Set I := {t : I | s ≤ t ∧ R t ∈ C₂}
  let e : I := sInf S₂
  have he_mem : e ∈ S₂ :=
    (isClosed_Ici.inter (hC₂.preimage R.continuous)).csInf_mem
      ⟨1, s.property.2, h1⟩ (OrderBot.bddBelow S₂)
  have hs_lt_e : s < e := lt_of_le_of_ne he_mem.1 fun hse ↦
    Set.disjoint_left.mp hdisj hs_mem (hse ▸ he_mem.2)
  have hmid : ∀ t ∈ Ioo s e, R t ∉ C₁ ∧ R t ∉ C₂ := fun t ht ↦
    ⟨hs_after t ht.1, fun htC₂ ↦
      not_le_of_gt ht.2 (csInf_le (OrderBot.bddBelow S₂) ⟨ht.1.le, htC₂⟩)⟩
  let γ : Path (R s) (R e) := ⟨R.comp (segParam s e), by simp, by simp⟩
  refine ⟨s, e, γ, hs_lt_e, hR.comp (segParam_injective hs_lt_e.ne),
    by change range (R ∘ segParam s e) = _; rw [range_comp, segParam_range hs_lt_e],
    hs_mem, he_mem.2, hs_after, hmid, ?_, ?_⟩
  · intro U hU hUC₁ hsU
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp (hU.preimage R.continuous) s hsU
    let t : I := ⟨min ((s : ℝ) + δ / 2) (e : ℝ),
      le_min (by linarith [s.property.1]) e.property.1, (min_le_right _ _).trans e.property.2⟩
    have hst : s < t := show (s : ℝ) < min _ _ from lt_min (by linarith) hs_lt_e
    have hdt : dist t s < δ := by
      have hst' : (s : ℝ) < (t : ℝ) := hst
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hst')]
      linarith [min_le_left ((s : ℝ) + δ / 2) (e : ℝ)]
    exact hs_after t hst (hUC₁ (hδ_sub hdt))
  · intro U hU hUC₂ heU
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp (hU.preimage R.continuous) e heU
    let t : I := ⟨max ((e : ℝ) - δ / 2) (((s : ℝ) + (e : ℝ)) / 2),
      (le_max_right _ _).trans' (by linarith [s.property.1, e.property.1]),
      max_le (by linarith [e.property.2]) (by linarith [s.property.2, e.property.2])⟩
    have hse' : (s : ℝ) < (e : ℝ) := hs_lt_e
    have hte : t < e := show max _ _ < (e : ℝ) from max_lt (by linarith) (by linarith)
    have hst : s < t := show (s : ℝ) < max _ _ from lt_max_of_lt_right (by linarith)
    have hdt : dist t e < δ := by
      have hte' : (t : ℝ) < (e : ℝ) := hte
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hte')]
      linarith [le_max_left ((e : ℝ) - δ / 2) (((s : ℝ) + (e : ℝ)) / 2)]
    exact (hmid t ⟨hst, hte⟩).2 (hUC₂ (hδ_sub hdt))

/-- **Simple path in an open connected planar set**: any two distinct points `u ≠ w` in an open
connected subset `V ⊆ ℂ` are joined by an injective `Path u w` whose range stays inside `V`. -/
theorem exists_simple_path_in_open
    {V : Set ℂ} (hV_open : IsOpen V) (hV_conn : IsConnected V)
    {u w : ℂ} (hu : u ∈ V) (hw : w ∈ V) (huw : u ≠ w) :
    ∃ γ : Path u w, Function.Injective γ ∧ range γ ⊆ V := by
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hV_open u hu
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.isOpen_iff.mp hV_open w hw
  let r : ℝ := min (min (r₁ / 2) (r₂ / 2)) (dist u w / 3)
  have hr_pos : 0 < r :=
    lt_min (lt_min (half_pos hr₁_pos) (half_pos hr₂_pos)) (by positivity [dist_pos.mpr huw])
  have hr_cb₁ : closedBall u r ⊆ V := (closedBall_subset_ball (by
    have : r ≤ r₁ / 2 := (min_le_left _ _).trans (min_le_left _ _); linarith)).trans hr₁_sub
  have hr_cb₂ : closedBall w r ⊆ V := (closedBall_subset_ball (by
    have : r ≤ r₂ / 2 := (min_le_left _ _).trans (min_le_right _ _); linarith)).trans hr₂_sub
  have hcb_disj : Disjoint (closedBall u r) (closedBall w r) := by
    rw [Set.disjoint_left]; intro z hz1 hz2
    have h1 : dist z u ≤ r := mem_closedBall.mp hz1
    have h2 : dist z w ≤ r := mem_closedBall.mp hz2
    have h3 : r ≤ dist u w / 3 := min_le_right _ _
    linarith [dist_triangle_left u w z, dist_pos.mpr huw]
  obtain ⟨R, -, hR_inj, -, hR_V, -, -, hR0, -, hR1, -⟩ :=
    exists_two_disjoint_rails_in_open hV_open hV_conn hu hw huw hr_pos
  obtain ⟨s, e, γm, _, hγm_inj, hγm_rng, hs_cb, he_cb, hs_after, hmid_out,
    hs_not_b, he_not_b⟩ :=
    exists_trimmed_subpath_between_disjoint hR_inj isClosed_closedBall isClosed_closedBall
      hcb_disj (ball_subset_closedBall hR0) (ball_subset_closedBall hR1)
  have hRs_ne_u : u ≠ R s := fun h ↦
    hs_not_b (ball u r) isOpen_ball ball_subset_closedBall (h ▸ mem_ball_self hr_pos)
  have hRe_ne_w : R e ≠ w := fun h ↦
    he_not_b (ball w r) isOpen_ball ball_subset_closedBall (h ▸ mem_ball_self hr_pos)
  let γ₁ : Path u (R s) := segPath u (R s)
  let γ₂ : Path (R e) w := segPath (R e) w
  have hγ₁_sub : range γ₁ ⊆ closedBall u r := by
    rw [segPath_range]
    exact (convex_closedBall u r).segment_subset (mem_closedBall_self hr_pos.le) hs_cb
  have hγ₂_sub : range γ₂ ⊆ closedBall w r := by
    rw [segPath_range]
    exact (convex_closedBall w r).segment_subset he_cb (mem_closedBall_self hr_pos.le)
  have hmeet₁ : range γ₁ ∩ range γm = {R s} := by
    ext z; constructor
    · rintro ⟨hz1, hzm⟩
      obtain ⟨t, ht, rfl⟩ := hγm_rng ▸ hzm
      rcases eq_or_lt_of_le ht.1 with rfl | hlt
      · rfl
      · exact (hs_after t hlt (hγ₁_sub hz1)).elim
    · rintro rfl; exact ⟨⟨1, γ₁.target⟩, ⟨0, γm.source⟩⟩
  have h1m_inj : Function.Injective (γ₁.trans γm) :=
    path_trans_injective (segPath_injective hRs_ne_u) hγm_inj hmeet₁
  have hmeet₂ : range (γ₁.trans γm) ∩ range γ₂ = {R e} := by
    ext z; constructor
    · rintro ⟨hz1m, hz2⟩
      rw [Path.trans_range] at hz1m
      rcases hz1m with hz1 | hzm
      · exact (Set.disjoint_left.mp hcb_disj (hγ₁_sub hz1) (hγ₂_sub hz2)).elim
      · obtain ⟨t, ht, rfl⟩ := hγm_rng ▸ hzm
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · rfl
        · rcases eq_or_lt_of_le ht.1 with rfl | hst
          · exact (Set.disjoint_left.mp hcb_disj hs_cb (hγ₂_sub hz2)).elim
          · exact ((hmid_out t ⟨hst, hlt⟩).2 (hγ₂_sub hz2)).elim
    · rintro rfl; exact ⟨⟨1, (γ₁.trans γm).target⟩, ⟨0, γ₂.source⟩⟩
  refine ⟨(γ₁.trans γm).trans γ₂,
    path_trans_injective h1m_inj (segPath_injective hRe_ne_w) hmeet₂, ?_⟩
  rw [Path.trans_range, Path.trans_range]
  exact union_subset (union_subset (hγ₁_sub.trans hr_cb₁)
    (hγm_rng.symm ▸ (image_subset_range _ _).trans hR_V)) (hγ₂_sub.trans hr_cb₂)

end ParallelGridRails

/-! ### 3. Disjoint Straight Segments to a Boundary Arc of the Unit Disk -/

section DisjointBoundarySegments

private lemma ray_hit_unitSphere_unique {a d : ℂ} (ha : ‖a‖ < 1) (hd : d ≠ 0)
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (h1 : ‖a + s₁ • d‖ = 1) (h2 : ‖a + s₂ • d‖ = 1) : s₁ = s₂ := by
  have hsq : ∀ s : ℝ, ‖a + s • d‖ ^ 2 =
      ‖a‖ ^ 2 + 2 * s * (a.re * d.re + a.im * d.im) + s ^ 2 * ‖d‖ ^ 2 := fun s ↦ by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have e1 := hsq s₁; rw [h1, one_pow] at e1
  have e2 := hsq s₂; rw [h2, one_pow] at e2
  have hdn : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd)
  have ha1 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hprod : (s₁ - s₂) * (s₁ * s₂ * ‖d‖ ^ 2 + (1 - ‖a‖ ^ 2)) = 0 := by nlinarith
  rcases mul_eq_zero.mp hprod with h | h
  · linarith
  · nlinarith [mul_pos hs₁ hs₂]

private lemma line_inter_unitSphere_card_le_two {a d : ℂ} (hd : d ≠ 0)
    {t₁ t₂ t₃ : ℝ} (h1 : ‖a + t₁ • d‖ = 1) (h2 : ‖a + t₂ • d‖ = 1)
    (h3 : ‖a + t₃ • d‖ = 1) :
    t₁ = t₂ ∨ t₁ = t₃ ∨ t₂ = t₃ := by
  have hsq : ∀ s : ℝ, ‖a + s • d‖ ^ 2 =
      ‖a‖ ^ 2 + 2 * s * (a.re * d.re + a.im * d.im) + s ^ 2 * ‖d‖ ^ 2 := fun s ↦ by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have e1 := hsq t₁; rw [h1, one_pow] at e1
  have e2 := hsq t₂; rw [h2, one_pow] at e2
  have e3 := hsq t₃; rw [h3, one_pow] at e3
  have hdn : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd)
  by_contra h
  push Not at h
  obtain ⟨h12, h13, h23⟩ := h
  have s12 : (t₁ - t₂) * ((t₁ + t₂) * ‖d‖ ^ 2 +
      2 * (a.re * d.re + a.im * d.im)) = 0 := by nlinarith
  have s13 : (t₁ - t₃) * ((t₁ + t₃) * ‖d‖ ^ 2 +
      2 * (a.re * d.re + a.im * d.im)) = 0 := by nlinarith
  have f12 : (t₁ + t₂) * ‖d‖ ^ 2 + 2 * (a.re * d.re + a.im * d.im) = 0 :=
    (mul_eq_zero.mp s12).resolve_left (sub_ne_zero.mpr h12)
  have f13 : (t₁ + t₃) * ‖d‖ ^ 2 + 2 * (a.re * d.re + a.im * d.im) = 0 :=
    (mul_eq_zero.mp s13).resolve_left (sub_ne_zero.mpr h13)
  have : (t₂ - t₃) * ‖d‖ ^ 2 = 0 := by linarith
  exact h23 (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hdn.ne'))

private lemma complex_pos_smul_of_norm_add {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (heq : ‖u + v‖ = ‖u‖ + ‖v‖) : ∃ c : ℝ, 0 < c ∧ v = c • u := by
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hsq : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * (u.re * v.re + u.im * v.im) + ‖v‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]; ring
  have hdot : u.re * v.re + u.im * v.im = ‖u‖ * ‖v‖ := by
    have h2 : ‖u + v‖ ^ 2 = (‖u‖ + ‖v‖) ^ 2 := by rw [heq]
    nlinarith
  have hnorm_u : u.re * u.re + u.im * u.im = ‖u‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hnorm_v : v.re * v.re + v.im * v.im = ‖v‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hcross_sq : (u.re * v.im - u.im * v.re) ^ 2 = 0 := by nlinarith
  have hcross : u.re * v.im - u.im * v.re = 0 := sq_eq_zero_iff.mp hcross_sq
  refine ⟨‖v‖ / ‖u‖, div_pos hvn hun, Complex.ext ?_ ?_⟩
  · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    field_simp [hun.ne']
    have h1 : v.re * ‖u‖ ^ 2 = ‖v‖ * ‖u‖ * u.re := by
      calc v.re * ‖u‖ ^ 2 = v.re * (u.re * u.re + u.im * u.im) := by rw [hnorm_u]
        _ = u.re * (u.re * v.re + u.im * v.im) - u.im * (u.re * v.im - u.im * v.re) := by ring
        _ = ‖v‖ * ‖u‖ * u.re := by rw [hdot, hcross]; ring
    exact mul_right_cancel₀ hun.ne' (by
      linarith [show v.re * ‖u‖ ^ 2 = v.re * ‖u‖ * ‖u‖ by ring,
        show ‖v‖ * ‖u‖ * u.re = ‖v‖ * u.re * ‖u‖ by ring])
  · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    field_simp [hun.ne']
    have h1 : v.im * ‖u‖ ^ 2 = ‖v‖ * ‖u‖ * u.im := by
      calc v.im * ‖u‖ ^ 2 = v.im * (u.re * u.re + u.im * u.im) := by rw [hnorm_u]
        _ = u.im * (u.re * v.re + u.im * v.im) + u.re * (u.re * v.im - u.im * v.re) := by ring
        _ = ‖v‖ * ‖u‖ * u.im := by rw [hdot, hcross]; ring
    exact mul_right_cancel₀ hun.ne' (by
      linarith [show v.im * ‖u‖ ^ 2 = v.im * ‖u‖ * ‖u‖ by ring,
        show ‖v‖ * ‖u‖ * u.im = ‖v‖ * u.im * ‖u‖ by ring])

/-- **Non-crossing boundary chords**: any two distinct points `a₁ ≠ a₂ ∈ ball 0 1` can be
connected to two distinct points `w₁ ≠ w₂` in any nonempty open ball neighborhood of `w₀` on
`sphere 0 1` by two completely disjoint straight segments. -/
theorem exists_disjoint_segments_to_arc
    {a₁ a₂ w₀ : ℂ} (ha₁ : a₁ ∈ ball (0 : ℂ) 1) (_ha₂ : a₂ ∈ ball (0 : ℂ) 1)
    (ha12 : a₁ ≠ a₂) (hw₀ : w₀ ∈ sphere (0 : ℂ) 1) {r : ℝ} (hr : 0 < r) :
    ∃ w₁ w₂ : ℂ,
      w₁ ∈ ball w₀ r ∩ sphere (0 : ℂ) 1 ∧
      w₂ ∈ ball w₀ r ∩ sphere (0 : ℂ) 1 ∧
      w₁ ≠ w₂ ∧ Disjoint (segment ℝ a₁ w₁) (segment ℝ a₂ w₂) := by
  classical
  let L : Set ℂ := {z | ∃ t : ℝ, z = a₁ + t • (a₂ - a₁)}
  have hda : a₂ - a₁ ≠ 0 := sub_ne_zero.mpr ha12.symm
  let f : ℝ → ℂ := fun θ ↦ w₀ * Complex.exp ((θ : ℂ) * Complex.I)
  have hf_cont : Continuous f :=
    continuous_const.mul
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
  have hf0 : f 0 = w₀ := by simp [f]
  have hf_sph : ∀ θ : ℝ, f θ ∈ sphere (0 : ℂ) 1 := fun θ ↦ by
    rw [mem_sphere_zero_iff_norm]
    simp only [f, norm_mul, mem_sphere_zero_iff_norm.mp hw₀, one_mul,
      Complex.norm_exp_ofReal_mul_I]
  have hf0_ball : (0 : ℝ) ∈ f ⁻¹' ball w₀ r := by
    rw [mem_preimage, hf0]; exact mem_ball_self hr
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    Metric.isOpen_iff.mp (isOpen_ball.preimage hf_cont) 0 hf0_ball
  let step : ℝ := min (δ / 5) (π / 5)
  have hstep_pos : 0 < step := lt_min (by positivity) (by positivity [Real.pi_pos])
  let pts : Fin 4 → ℂ := fun k ↦ f ((k.val + 1 : ℕ) * step)
  have hpts_in : ∀ k : Fin 4, pts k ∈ ball w₀ r ∩ sphere (0 : ℂ) 1 := fun k ↦ by
    refine ⟨hδ_sub ?_, hf_sph _⟩
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hk : ((k.val + 1 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (show k.val + 1 ≤ 4 by omega)
    have hs : step ≤ δ / 5 := min_le_left _ _
    nlinarith
  have hpts_inj : Function.Injective pts := fun j k hjk ↦ by
    have hw0_ne : w₀ ≠ 0 := fun h ↦ by
      have := mem_sphere_zero_iff_norm.mp hw₀; rw [h, norm_zero] at this; norm_num at this
    have hexp : Complex.exp ((((j.val + 1 : ℕ) * step : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((((k.val + 1 : ℕ) * step : ℝ) : ℂ) * Complex.I) :=
      mul_left_cancel₀ hw0_ne hjk
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have him : ((j.val + 1 : ℕ) : ℝ) * step =
        ((k.val + 1 : ℕ) : ℝ) * step + (n : ℝ) * (2 * π) := by
      have h' := congrArg Complex.im hn
      simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im,
        Complex.re_ofNat, Complex.im_ofNat] at h'
      linarith
    have hdiff : |(((j.val + 1 : ℕ) : ℝ) - ((k.val + 1 : ℕ) : ℝ)) * step| < 2 * π := by
      have hbd : |((j.val + 1 : ℕ) : ℝ) - ((k.val + 1 : ℕ) : ℝ)| ≤ 3 := by
        have hj : (j.val : ℝ) ≤ 3 := by exact_mod_cast (show j.val ≤ 3 by omega)
        have hk : (k.val : ℝ) ≤ 3 := by exact_mod_cast (show k.val ≤ 3 by omega)
        rw [abs_le]; constructor <;> push_cast <;> linarith
      rw [abs_mul, abs_of_pos hstep_pos]
      have hs : step ≤ π / 5 := min_le_right _ _
      nlinarith [Real.pi_pos]
    have hn0 : n = 0 := by
      have hn_lt : |(n : ℝ)| * (2 * π) < 2 * π := by
        have h2pi : (0 : ℝ) < 2 * π := by positivity
        have hab : |(n : ℝ)| * (2 * π) = |(n : ℝ) * (2 * π)| := by
          rw [abs_mul, abs_of_pos h2pi]
        rw [hab]
        have heq : (n : ℝ) * (2 * π) =
            (((j.val + 1 : ℕ) : ℝ) - ((k.val + 1 : ℕ) : ℝ)) * step := by linarith
        rw [heq]; exact hdiff
      have hn1 : |(n : ℝ)| < 1 := by nlinarith [Real.pi_pos]
      have hn1' : ((|n| : ℤ) : ℝ) < (1 : ℤ) := by simpa using hn1
      have hlt : |n| < 1 := Int.cast_lt.mp hn1'
      rw [abs_lt] at hlt; omega
    subst hn0; simp only [Int.cast_zero, zero_mul, add_zero] at him
    have hjk_r : ((j.val + 1 : ℕ) : ℝ) = ((k.val + 1 : ℕ) : ℝ) :=
      mul_right_cancel₀ hstep_pos.ne' him
    have hjk_n : j.val + 1 = k.val + 1 := Nat.cast_injective hjk_r
    exact Fin.ext (by omega)
  have htwo_off_L : ∃ u₁ u₂ : ℂ,
      u₁ ∈ ball w₀ r ∩ sphere (0 : ℂ) 1 ∧
      u₂ ∈ ball w₀ r ∩ sphere (0 : ℂ) 1 ∧
      u₁ ≠ u₂ ∧ u₁ ∉ L ∧ u₂ ∉ L := by
    have hcard_L : (Finset.univ.filter fun k : Fin 4 ↦ pts k ∈ L).card ≤ 2 := by
      by_contra hgt; push Not at hgt
      obtain ⟨k₁, hk₁, k₂, hk₂, k₃, hk₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hgt
      obtain ⟨t₁, ht₁⟩ := (Finset.mem_filter.mp hk₁).2
      obtain ⟨t₂, ht₂⟩ := (Finset.mem_filter.mp hk₂).2
      obtain ⟨t₃, ht₃⟩ := (Finset.mem_filter.mp hk₃).2
      have h1s := mem_sphere_zero_iff_norm.mp (hpts_in k₁).2
      have h2s := mem_sphere_zero_iff_norm.mp (hpts_in k₂).2
      have h3s := mem_sphere_zero_iff_norm.mp (hpts_in k₃).2
      rw [ht₁] at h1s; rw [ht₂] at h2s; rw [ht₃] at h3s
      rcases line_inter_unitSphere_card_le_two hda h1s h2s h3s with h | h | h
      · exact h12 (hpts_inj (ht₁.trans (h ▸ ht₂.symm)))
      · exact h13 (hpts_inj (ht₁.trans (h ▸ ht₃.symm)))
      · exact h23 (hpts_inj (ht₂.trans (h ▸ ht₃.symm)))
    have hcard_notL : 2 ≤ (Finset.univ.filter fun k : Fin 4 ↦ pts k ∉ L).card := by
      have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun k : Fin 4 ↦ pts k ∈ L)
      simp only [Finset.card_univ, Fintype.card_fin] at hsum; omega
    obtain ⟨k₁, hk₁, k₂, hk₂, h12⟩ := Finset.one_lt_card.mp
      (show 1 < (Finset.univ.filter fun k : Fin 4 ↦ pts k ∉ L).card by omega)
    exact ⟨pts k₁, pts k₂, hpts_in k₁, hpts_in k₂, fun h ↦ h12 (hpts_inj h),
      (Finset.mem_filter.mp hk₁).2, (Finset.mem_filter.mp hk₂).2⟩
  obtain ⟨u₁, u₂, hu₁, hu₂, hu12, hu₁L, hu₂L⟩ := htwo_off_L
  have hdisj_of_le : ∀ {w₁ w₂ : ℂ},
      w₁ ∈ sphere (0 : ℂ) 1 → w₂ ∈ sphere (0 : ℂ) 1 →
      w₁ ≠ w₂ → w₁ ∉ L → w₂ ∉ L →
      ‖a₁ - w₁‖ + ‖a₂ - w₂‖ ≤ ‖a₁ - w₂‖ + ‖a₂ - w₁‖ →
      Disjoint (segment ℝ a₁ w₁) (segment ℝ a₂ w₂) := by
    intro w₁ w₂ hw₁ hw₂ hw12 hw₁L hw₂L hlen
    rw [Set.disjoint_left]; intro x hx₁ hx₂
    obtain ⟨s₁, t₁, hs₁, ht₁, hst₁, hxe₁⟩ := hx₁
    obtain ⟨s₂, t₂, hs₂, ht₂, hst₂, hxe₂⟩ := hx₂
    have hnorm1 : ‖a₁ - x‖ + ‖x - w₁‖ = ‖a₁ - w₁‖ := by
      have ha1x : a₁ - x = t₁ • (a₁ - w₁) := by
        rw [← hxe₁, show s₁ = 1 - t₁ by linarith]; simp [sub_smul, smul_sub]; ring
      have hxw1 : x - w₁ = s₁ • (a₁ - w₁) := by
        rw [← hxe₁, show t₁ = 1 - s₁ by linarith]; simp [sub_smul, smul_sub]; ring
      rw [ha1x, hxw1, norm_smul, norm_smul, Real.norm_of_nonneg ht₁, Real.norm_of_nonneg hs₁]
      calc t₁ * ‖a₁ - w₁‖ + s₁ * ‖a₁ - w₁‖
          = (s₁ + t₁) * ‖a₁ - w₁‖ := by ring
        _ = ‖a₁ - w₁‖ := by rw [hst₁, one_mul]
    have hnorm2 : ‖a₂ - x‖ + ‖x - w₂‖ = ‖a₂ - w₂‖ := by
      have ha2x : a₂ - x = t₂ • (a₂ - w₂) := by
        rw [← hxe₂, show s₂ = 1 - t₂ by linarith]; simp [sub_smul, smul_sub]; ring
      have hxw2 : x - w₂ = s₂ • (a₂ - w₂) := by
        rw [← hxe₂, show t₂ = 1 - s₂ by linarith]; simp [sub_smul, smul_sub]; ring
      rw [ha2x, hxw2, norm_smul, norm_smul, Real.norm_of_nonneg ht₂, Real.norm_of_nonneg hs₂]
      calc t₂ * ‖a₂ - w₂‖ + s₂ * ‖a₂ - w₂‖
          = (s₂ + t₂) * ‖a₂ - w₂‖ := by ring
        _ = ‖a₂ - w₂‖ := by rw [hst₂, one_mul]
    have htri1 : ‖a₁ - w₂‖ ≤ ‖a₁ - x‖ + ‖x - w₂‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (a₁ - x) (x - w₂)
    have htri2 : ‖a₂ - w₁‖ ≤ ‖a₂ - x‖ + ‖x - w₁‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (a₂ - x) (x - w₁)
    have heq1 : ‖(a₁ - x) + (x - w₂)‖ = ‖a₁ - x‖ + ‖x - w₂‖ := by
      rw [sub_add_sub_cancel]; linarith
    have hxa₁ : x ≠ a₁ := fun hxa ↦ by
      have ht2_pos : 0 < t₂ := lt_of_le_of_ne ht₂ fun ht20 ↦ by
        have hs21 : s₂ = 1 := by linarith
        rw [← ht20, hs21, one_smul, zero_smul, add_zero] at hxe₂
        exact ha12 (hxa.symm.trans hxe₂.symm)
      refine hw₂L ⟨1 - 1 / t₂, ?_⟩
      have hxe₂' : s₂ • a₂ + t₂ • w₂ = a₁ := hxe₂.trans hxa
      have heq_w2 : w₂ = t₂⁻¹ • (a₁ - s₂ • a₂) := by
        rw [← hxe₂', add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht2_pos.ne', one_smul]
      rw [heq_w2, show s₂ = 1 - t₂ by linarith]; simp only [Complex.real_smul]
      push_cast; field_simp [ht2_pos.ne']; ring
    have hxw₂ : x ≠ w₂ := fun hxw ↦ by
      have hs1_zero : s₁ = 0 := by
        by_contra hs10
        have hs1_pos : 0 < s₁ := lt_of_le_of_ne hs₁ (Ne.symm hs10)
        have hlt : ‖x‖ < 1 := by
          rw [← hxe₁]
          calc ‖s₁ • a₁ + t₁ • w₁‖
              ≤ ‖s₁ • a₁‖ + ‖t₁ • w₁‖ := norm_add_le _ _
            _ = s₁ * ‖a₁‖ + t₁ * ‖w₁‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hs₁, Real.norm_of_nonneg ht₁]
            _ < s₁ * 1 + t₁ * 1 := by
              rw [mem_sphere_zero_iff_norm.mp hw₁]
              nlinarith [mem_ball_zero_iff.mp ha₁]
            _ = 1 := by linarith
        exact hlt.ne (hxw ▸ mem_sphere_zero_iff_norm.mp hw₂)
      have ht1_one : t₁ = 1 := by linarith
      rw [hs1_zero, ht1_one, zero_smul, one_smul, zero_add] at hxe₁
      exact hw12 (hxe₁.trans hxw)
    have ht1_pos : 0 < t₁ := lt_of_le_of_ne ht₁ fun ht10 ↦ by
      have hs11 : s₁ = 1 := by linarith
      rw [← ht10, hs11, one_smul, zero_smul, add_zero] at hxe₁; exact hxa₁ hxe₁.symm
    have hw1_ray : w₁ = a₁ + t₁⁻¹ • (x - a₁) := by
      have hx_sub : x - a₁ = t₁ • (w₁ - a₁) := by
        rw [← hxe₁, show s₁ = 1 - t₁ by linarith]; simp [sub_smul, smul_sub]; ring
      rw [hx_sub, smul_smul, inv_mul_cancel₀ ht1_pos.ne', one_smul]; abel
    obtain ⟨c, hc_pos, hc_eq⟩ :=
      complex_pos_smul_of_norm_add (sub_ne_zero.mpr hxa₁.symm) (sub_ne_zero.mpr hxw₂) heq1
    have hw2_ray : w₂ = a₁ + (1 + c) • (x - a₁) := by
      have hxw : w₂ - x = c • (x - a₁) := by
        rw [← neg_sub x w₂, hc_eq, ← smul_neg, neg_sub]
      calc w₂ = a₁ + (x - a₁) + (w₂ - x) := by abel
        _ = a₁ + (1 + c) • (x - a₁) := by rw [hxw, add_smul, one_smul, add_assoc]
    have hparam := ray_hit_unitSphere_unique (mem_ball_zero_iff.mp ha₁) (sub_ne_zero.mpr hxa₁)
      (inv_pos.mpr ht1_pos) (by positivity)
      (hw1_ray ▸ mem_sphere_zero_iff_norm.mp hw₁)
      (hw2_ray ▸ mem_sphere_zero_iff_norm.mp hw₂)
    exact hw12 (hw1_ray.trans (hparam ▸ hw2_ray.symm))
  by_cases hle : ‖a₁ - u₁‖ + ‖a₂ - u₂‖ ≤ ‖a₁ - u₂‖ + ‖a₂ - u₁‖
  · exact ⟨u₁, u₂, hu₁, hu₂, hu12, hdisj_of_le hu₁.2 hu₂.2 hu12 hu₁L hu₂L hle⟩
  · push Not at hle
    exact ⟨u₂, u₁, hu₂, hu₁, hu12.symm,
      hdisj_of_le hu₂.2 hu₁.2 hu12.symm hu₂L hu₁L hle.le⟩

end DisjointBoundarySegments

end TopologicalSpace
