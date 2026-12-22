/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovProcess.CycleFlux
public import Mathlib.Data.Fintype.List

/-!
# Simple Vertex Paths, Loop-Erased Stack Steps, and Forest-Splitting Identities

Combinatorial foundations for the Qian--Qian--Qian derived loop-erased Markov chain on a finite
state space `S`:
* `SimplePath S`, one-step loop-erasure `SimplePath.loopEraseStep`, popped simple cycles
  `SimplePath.poppedCycle?`, derived path trajectories `SimplePath.derivedPath`, and sample-path
  cycle counts `SimplePath.pathCycleCount`;
* Path edge-weight products `Matrix.pathEdgeProd` and off-diagonal row sums `Matrix.departureSum`;
* Generalized spanning-forest splitting bijections
  (`Matrix.departureSum_mul_complPrincipalMinor_insert` and
  `Matrix.sum_simplePathPrefix_mul_complPrincipalMinor`) for zero-row-sum matrices over an
  arbitrary commutative ring `R`.

## Main declarations

* `SimplePath`, `SimplePath.singleton`, `SimplePath.head`, `SimplePath.last`,
  `SimplePath.toFinset`, `SimplePath.loopEraseStep`, `SimplePath.poppedCycle?`,
  `SimplePath.derivedPath`, `SimplePath.pathCycleCount`.
* `Matrix.pathEdgeProd`, `Matrix.departureSum`, `Matrix.simpleCycle_rotate_head`,
  `Matrix.unique_head_list_of_cycle`, `Matrix.departureSum_mul_complPrincipalMinor_insert`,
  `Matrix.sum_simplePathPrefix_mul_complPrincipalMinor`.

## References

* Yong Chen, Wu-Jun Gao, Lu-Yao Qiao, Ying Sheng, *The limit of mesoscopic one-way fluxes in a
  nonequilibrium chemical reaction with complex mechanism*, arXiv:2111.07497 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Matrix

/-! ### 1. Simple vertex paths and loop-erased stack transitions -/

/-- A nonempty duplicate-free vertex path `[z₀, ..., zᵣ]` on `S`. -/
@[ext]
structure SimplePath (S : Type*) where
  /-- Underlying vertex list. -/
  vertices : List S
  /-- Nonemptiness of the vertex list. -/
  nonempty : vertices ≠ []
  /-- Absence of duplicate vertices. -/
  nodup : vertices.Nodup

namespace SimplePath

section Basic
variable {S : Type*}

/-- Singleton simple path `[x]`. -/
def singleton (x : S) : SimplePath S where
  vertices := [x]
  nonempty := List.cons_ne_nil x []
  nodup := List.nodup_singleton x

@[simp, grind =] theorem vertices_singleton (x : S) : (singleton x).vertices = [x] := rfl

@[simp] theorem length_pos (γ : SimplePath S) : 0 < γ.vertices.length :=
  List.length_pos_of_ne_nil γ.nonempty

/-- Initial vertex `z₀` of a simple path `γ`. -/
def head (γ : SimplePath S) : S := γ.vertices.head γ.nonempty

/-- Terminal vertex `zᵣ` of a simple path `γ`. -/
def last (γ : SimplePath S) : S := γ.vertices.getLast γ.nonempty

theorem head_def (γ : SimplePath S) : γ.head = γ.vertices.head γ.nonempty := rfl

theorem last_def (γ : SimplePath S) : γ.last = γ.vertices.getLast γ.nonempty := rfl

@[simp, grind =] theorem head_singleton (x : S) : (singleton x).head = x := rfl

@[simp, grind =] theorem last_singleton (x : S) : (singleton x).last = x := rfl

theorem head_mem (γ : SimplePath S) : γ.head ∈ γ.vertices := List.head_mem γ.nonempty

theorem last_mem (γ : SimplePath S) : γ.last ∈ γ.vertices := List.getLast_mem γ.nonempty

/-- Vertex support finset `γ.vertices.toFinset` of a simple path `γ`. -/
def toFinset [DecidableEq S] (γ : SimplePath S) : Finset S := γ.vertices.toFinset

theorem toFinset_def [DecidableEq S] (γ : SimplePath S) :
    γ.toFinset = γ.vertices.toFinset := rfl

@[simp, grind =] theorem mem_toFinset [DecidableEq S] {γ : SimplePath S} {x : S} :
    x ∈ γ.toFinset ↔ x ∈ γ.vertices := List.mem_toFinset

@[simp, grind =] theorem toFinset_singleton [DecidableEq S] (x : S) :
    (singleton x).toFinset = {x} := by simp [toFinset_def]

theorem nonempty_toFinset [DecidableEq S] (γ : SimplePath S) : γ.toFinset.Nonempty :=
  ⟨γ.head, mem_toFinset.mpr γ.head_mem⟩

theorem card_toFinset_eq_length [DecidableEq S] (γ : SimplePath S) :
    γ.toFinset.card = γ.vertices.length := List.toFinset_card_of_nodup γ.nodup

/-- Decidable equality on `SimplePath S` when `S` has decidable equality. -/
instance instDecidableEq [DecidableEq S] : DecidableEq (SimplePath S) := fun a b ↦
  decidable_of_iff (a.vertices = b.vertices) ⟨fun h ↦ SimplePath.ext h, fun h ↦ congrArg vertices h⟩

/-- Finiteness of `SimplePath S` over a finite vertex type `S`. -/
instance instFintype [Fintype S] : Fintype (SimplePath S) :=
  Fintype.ofEquiv {l : {l : List S // l.Nodup} // l.val ≠ []}
    { toFun := fun l ↦ ⟨l.val.val, l.property, l.val.property⟩
      invFun := fun γ ↦ ⟨⟨γ.vertices, γ.nodup⟩, γ.nonempty⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Discrete measurable space on `SimplePath S`. -/
instance instMeasurableSpace : MeasurableSpace (SimplePath S) := ⊤

/-- Singleton measurability on `SimplePath S`. -/
instance instMeasurableSingletonClass : MeasurableSingletonClass (SimplePath S) := ⟨fun _ ↦ trivial⟩

end Basic

section LoopErase
variable {S : Type*} [DecidableEq S]

/-- One-step loop-erased stack update: if `x ∈ γ`, truncate `γ` to the prefix ending at `x`;
otherwise append `x` to `γ`. -/
def loopEraseStep (γ : SimplePath S) (x : S) : SimplePath S :=
  if hx : x ∈ γ.vertices then
    { vertices := γ.vertices.take (γ.vertices.idxOf x + 1)
      nonempty := List.ne_nil_of_length_pos (by
        rw [List.length_take]; exact Nat.lt_min.mpr ⟨Nat.succ_pos _, γ.length_pos⟩)
      nodup := γ.nodup.take }
  else
    { vertices := γ.vertices ++ [x]
      nonempty := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil x [])
      nodup := List.nodup_append.mpr ⟨γ.nodup, List.nodup_singleton x, fun a ha b hb ↦ by
        rw [List.mem_singleton.mp hb]; exact fun heq ↦ hx (heq ▸ ha)⟩ }

theorem loopEraseStep_of_mem {γ : SimplePath S} {x : S} (hx : x ∈ γ.vertices) :
    (γ.loopEraseStep x).vertices = γ.vertices.take (γ.vertices.idxOf x + 1) := by
  simp [loopEraseStep, hx]

theorem loopEraseStep_of_notMem {γ : SimplePath S} {x : S} (hx : x ∉ γ.vertices) :
    (γ.loopEraseStep x).vertices = γ.vertices ++ [x] := by
  simp [loopEraseStep, hx]

private lemma idxOf_add_one_le_length {l : List S} {x : S} (hx : x ∈ l) :
    l.idxOf x + 1 ≤ l.length := List.idxOf_lt_length_of_mem hx

@[simp, grind =] theorem head_loopEraseStep (γ : SimplePath S) (x : S) :
    (γ.loopEraseStep x).head = γ.head := by
  rw [head_def, head_def]; by_cases hx : x ∈ γ.vertices
  · simp only [loopEraseStep_of_mem hx, List.head_eq_getElem]; exact List.getElem_take
  · simp only [loopEraseStep_of_notMem hx]; exact List.head_append_of_ne_nil γ.nonempty

@[simp, grind =] theorem last_loopEraseStep (γ : SimplePath S) (x : S) :
    (γ.loopEraseStep x).last = x := by
  rw [last_def]; by_cases hx : x ∈ γ.vertices
  · have hle := idxOf_add_one_le_length hx
    have hlen : (γ.vertices.take (γ.vertices.idxOf x + 1)).length = γ.vertices.idxOf x + 1 :=
      List.length_take_of_le hle
    simp only [loopEraseStep_of_mem hx, List.getLast_eq_getElem]
    have h1 : (γ.vertices.take (γ.vertices.idxOf x + 1))[(γ.vertices.take
        (γ.vertices.idxOf x + 1)).length - 1]'(Nat.sub_lt (by omega) Nat.one_pos) =
        γ.vertices[γ.vertices.idxOf x]'(List.idxOf_lt_length_of_mem hx) := by
      have hidx : (γ.vertices.take (γ.vertices.idxOf x + 1)).length - 1 = γ.vertices.idxOf x := by
        omega
      simp only [hidx, List.getElem_take]
    exact h1.trans (List.getElem_idxOf (List.idxOf_lt_length_of_mem hx))
  · simp only [loopEraseStep_of_notMem hx, List.getLast_append_singleton]

@[simp] theorem loopEraseStep_head (γ : SimplePath S) :
    γ.loopEraseStep γ.head = singleton γ.head := by
  ext1; rw [loopEraseStep_of_mem γ.head_mem]
  rcases h : γ.vertices with - | ⟨a, t⟩
  · exact absurd h γ.nonempty
  · have ha : γ.head = a := by simp [head_def, h]
    simp [ha]

/-- Directed simple cycle closed when stepping from `γ` to `x`, if `x ∈ γ.vertices` and `x` is not
the terminal vertex of `γ`. -/
def poppedCycle? (γ : SimplePath S) (x : S) : Option (Cycle S) :=
  if _ : x ∈ γ.vertices ∧ γ.vertices.idxOf x + 1 < γ.vertices.length then
    some ((γ.vertices.drop (γ.vertices.idxOf x) : List S) : Cycle S)
  else none

theorem poppedCycle?_def (γ : SimplePath S) (x : S) :
    γ.poppedCycle? x =
      if _ : x ∈ γ.vertices ∧ γ.vertices.idxOf x + 1 < γ.vertices.length then
        some ((γ.vertices.drop (γ.vertices.idxOf x) : List S) : Cycle S)
      else none := rfl

private lemma idxOf_last_eq {γ : SimplePath S} :
    γ.vertices.idxOf γ.last = γ.vertices.length - 1 := by
  rw [last_def, List.getLast_eq_getElem]
  exact List.Nodup.idxOf_getElem γ.nodup (γ.vertices.length - 1)
    (Nat.sub_lt γ.length_pos Nat.one_pos)

theorem idxOf_add_one_lt_iff_ne_last {γ : SimplePath S} {x : S} (hx : x ∈ γ.vertices) :
    γ.vertices.idxOf x + 1 < γ.vertices.length ↔ x ≠ γ.last := by
  have hlen := idxOf_add_one_le_length hx
  constructor
  · intro hlt heq; subst heq; rw [idxOf_last_eq] at hlt; omega
  · intro hne; refine lt_of_le_of_ne hlen fun heq ↦ hne ?_
    have hidx : γ.vertices.idxOf x = γ.vertices.length - 1 := by omega
    rw [last_def, List.getLast_eq_getElem]
    have h1 : γ.vertices[γ.vertices.idxOf x]'(List.idxOf_lt_length_of_mem hx) =
        γ.vertices[γ.vertices.length - 1]'(Nat.sub_lt γ.length_pos Nat.one_pos) := by
      congr 1
    exact (List.getElem_idxOf (List.idxOf_lt_length_of_mem hx)).symm.trans h1

theorem isSimpleCycle_of_poppedCycle?_eq_some {γ : SimplePath S} {x : S} {c : Cycle S}
    (hp : γ.poppedCycle? x = some c) : c.IsSimpleCycle := by
  rw [poppedCycle?_def] at hp; split_ifs at hp with h
  obtain rfl := Option.some.inj hp
  have hnd : (γ.vertices.drop (γ.vertices.idxOf x)).Nodup :=
    γ.nodup.sublist (List.drop_sublist _ _)
  have hlen : 2 ≤ (γ.vertices.drop (γ.vertices.idxOf x)).length := by
    rw [List.length_drop]; omega
  refine ⟨Cycle.nodup_coe_iff.mpr hnd, (Cycle.nontrivial_coe_nodup_iff hnd).mpr ?_⟩
  rcases hd : γ.vertices.drop (γ.vertices.idxOf x) with - | ⟨a, - | ⟨b, t⟩⟩ <;> simp_all

/-- A step `(γ, x)` pops a simple cycle `c` iff `γ.vertices` splits at `x`, i.e.
`γ.vertices = (γ.loopEraseStep x).vertices ++ tail` with `tail ≠ []` and
`((x :: tail : List S) : Cycle S) = c`. -/
theorem poppedCycle?_eq_some_iff_append {γ : SimplePath S} {x : S} {c : Cycle S} :
    γ.poppedCycle? x = some c ↔
      ∃ tail : List S, tail ≠ [] ∧
        γ.vertices = (γ.loopEraseStep x).vertices ++ tail ∧
        ((x :: tail : List S) : Cycle S) = c := by
  constructor
  · intro hp; rw [poppedCycle?_def] at hp; split_ifs at hp with h
    obtain rfl := Option.some.inj hp
    set k := γ.vertices.idxOf x
    have hdrop : γ.vertices.drop k = x :: γ.vertices.drop (k + 1) := by
      rw [← List.getElem_cons_drop (List.idxOf_lt_length_of_mem h.1), List.getElem_idxOf]
    refine ⟨γ.vertices.drop (k + 1), List.ne_nil_of_length_pos ?_, ?_, ?_⟩
    · rw [List.length_drop]; omega
    · rw [loopEraseStep_of_mem h.1, List.take_append_drop]
    · rw [hdrop]
  · rintro ⟨tail, htail, happ, hc⟩
    have hx : x ∈ γ.vertices := by
      rw [happ]; refine List.mem_append_left _ ?_
      simpa only [last_loopEraseStep] using (γ.loopEraseStep x).last_mem
    have hx_ne : x ≠ γ.last := fun heq ↦ by
      subst heq
      have hne_app : (γ.loopEraseStep γ.last).vertices ++ tail ≠ [] :=
        List.append_ne_nil_of_right_ne_nil _ htail
      have hlast_eq : γ.vertices.getLast γ.nonempty =
          ((γ.loopEraseStep γ.last).vertices ++ tail).getLast hne_app := by congr 1
      have hlast : γ.last = tail.getLast htail := by
        rw [last_def, hlast_eq, List.getLast_append_of_ne_nil _ htail]
      have hnd : ((γ.loopEraseStep γ.last).vertices ++ tail).Nodup := happ ▸ γ.nodup
      have hdisj := (List.nodup_append.mp hnd).2.2
      have hmem1 : γ.last ∈ (γ.loopEraseStep γ.last).vertices := by
        simpa only [last_loopEraseStep] using (γ.loopEraseStep γ.last).last_mem
      exact hdisj _ hmem1 _ (List.getLast_mem htail) hlast
    have hlt := (idxOf_add_one_lt_iff_ne_last hx).mpr hx_ne
    rw [poppedCycle?_def, dite_eq_left ⟨hx, hlt⟩]; congr 1
    have htake : (γ.loopEraseStep x).vertices = γ.vertices.take (γ.vertices.idxOf x + 1) :=
      loopEraseStep_of_mem hx
    have happ' : γ.vertices.take (γ.vertices.idxOf x + 1) ++
          γ.vertices.drop (γ.vertices.idxOf x + 1) =
        γ.vertices.take (γ.vertices.idxOf x + 1) ++ tail := by
      conv_lhs => rw [List.take_append_drop, happ, htake]
    have hdrop_eq : γ.vertices.drop (γ.vertices.idxOf x + 1) = tail :=
      List.append_cancel_left happ'
    have hdrop : γ.vertices.drop (γ.vertices.idxOf x) =
        x :: γ.vertices.drop (γ.vertices.idxOf x + 1) := by
      rw [← List.getElem_cons_drop (List.idxOf_lt_length_of_mem hx), List.getElem_idxOf]
    rwa [hdrop, hdrop_eq]

/-- Derived loop-erased simple-path sequence `η_n` along a discrete trajectory `X : ℕ → S`. -/
def derivedPath (X : ℕ → S) : ℕ → SimplePath S
  | 0 => singleton (X 0)
  | n + 1 => (derivedPath X n).loopEraseStep (X (n + 1))

@[simp] theorem derivedPath_zero (X : ℕ → S) : derivedPath X 0 = singleton (X 0) := rfl

@[simp] theorem derivedPath_succ (X : ℕ → S) (n : ℕ) :
    derivedPath X (n + 1) = (derivedPath X n).loopEraseStep (X (n + 1)) := rfl

@[simp] theorem head_derivedPath (X : ℕ → S) (n : ℕ) : (derivedPath X n).head = X 0 := by
  induction n with | zero => rfl | succ n ih => simp [ih]

@[simp] theorem last_derivedPath (X : ℕ → S) (n : ℕ) : (derivedPath X n).last = X n := by
  induction n with | zero => rfl | succ n _ => simp

/-- Number of occurrences of cycle `c` popped along the derived chain up to `m` jumps. -/
def pathCycleCount (c : Cycle S) (X : ℕ → S) (m : ℕ) : ℕ :=
  ∑ l ∈ Finset.range m, if (derivedPath X l).poppedCycle? (X (l + 1)) = some c then 1 else 0

theorem pathCycleCount_def (c : Cycle S) (X : ℕ → S) (m : ℕ) :
    pathCycleCount c X m = ∑ l ∈ Finset.range m,
      if (derivedPath X l).poppedCycle? (X (l + 1)) = some c then 1 else 0 := rfl

@[simp] theorem pathCycleCount_zero (c : Cycle S) (X : ℕ → S) : pathCycleCount c X 0 = 0 := by
  simp [pathCycleCount_def]

theorem pathCycleCount_eq_sum_Icc (c : Cycle S) (X : ℕ → S) (m : ℕ) :
    pathCycleCount c X m = ∑ l ∈ Finset.Icc 1 m,
      if (derivedPath X (l - 1)).poppedCycle? (X l) = some c then 1 else 0 := by
  rw [pathCycleCount_def]
  refine Finset.sum_bij (fun l _ ↦ l + 1) (fun l hl ↦ by
    rw [Finset.mem_range] at hl; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun a _ b _ h ↦ by omega) (fun l hl ↦ by
      rw [Finset.mem_Icc] at hl; exact ⟨l - 1, Finset.mem_range.mpr (by omega), by omega⟩)
    (fun _ _ ↦ rfl)

end LoopErase
end SimplePath

/-! ### 2. Path edge products and generalized forest-splitting bijections -/

namespace Matrix
section PathWeights
variable {S R : Type*}

/-- Product of matrix entries `Q u v` along consecutive vertices of a list `l : List S`. -/
def pathEdgeProd [CommRing R] (Q : Matrix S S R) : List S → R
  | [] => 1
  | [_] => 1
  | a :: b :: t => Q a b * pathEdgeProd Q (b :: t)

@[simp] theorem pathEdgeProd_nil [CommRing R] (Q : Matrix S S R) : Q.pathEdgeProd [] = 1 := rfl

@[simp] theorem pathEdgeProd_singleton [CommRing R] (Q : Matrix S S R) (a : S) :
    Q.pathEdgeProd [a] = 1 := rfl

@[simp] theorem pathEdgeProd_cons_cons [CommRing R] (Q : Matrix S S R) (a b : S) (t : List S) :
    Q.pathEdgeProd (a :: b :: t) = Q a b * Q.pathEdgeProd (b :: t) := rfl

theorem pathEdgeProd_append_cons [CommRing R] (Q : Matrix S S R) (l₁ : List S) (x : S)
    (l₂ : List S) (hl₁ : l₁ ≠ []) :
    Q.pathEdgeProd (l₁ ++ x :: l₂) =
      Q.pathEdgeProd l₁ * Q (l₁.getLast hl₁) x * Q.pathEdgeProd (x :: l₂) := by
  induction l₁ with
  | nil => exact absurd rfl hl₁
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b u =>
      have hne : b :: u ≠ [] := List.cons_ne_nil b u
      have hlast : (a :: b :: u).getLast (List.cons_ne_nil a _) = (b :: u).getLast hne := rfl
      have hcons : (a :: b :: u) ++ x :: l₂ = a :: b :: (u ++ x :: l₂) := rfl
      have hcons2 : b :: (u ++ x :: l₂) = (b :: u) ++ x :: l₂ := rfl
      rw [hcons, pathEdgeProd_cons_cons, hcons2, ih hne, pathEdgeProd_cons_cons, hlast]; ring

theorem pathEdgeProd_append_singleton [CommRing R] (Q : Matrix S S R) (l : List S) (x : S)
    (hl : l ≠ []) :
    Q.pathEdgeProd (l ++ [x]) = Q.pathEdgeProd l * Q (l.getLast hl) x := by
  simpa using Q.pathEdgeProd_append_cons l x [] hl

theorem pathEdgeProd_append [CommRing R] (Q : Matrix S S R) (l₁ l₂ : List S)
    (hl₁ : l₁ ≠ []) (hl₂ : l₂ ≠ []) :
    Q.pathEdgeProd (l₁ ++ l₂) =
      Q.pathEdgeProd l₁ * Q (l₁.getLast hl₁) (l₂.head hl₂) * Q.pathEdgeProd l₂ := by
  rcases l₂ with - | ⟨x, t⟩
  · exact absurd rfl hl₂
  · exact Q.pathEdgeProd_append_cons l₁ x t hl₁

theorem pathEdgeProd_cycle_eq [CommRing R] (Q : Matrix S S R) (a : S) (t : List S) :
    Q.cycleEdgeProd ((a :: t : List S) : Cycle S) =
      Q.pathEdgeProd (a :: t) * Q ((a :: t).getLast (List.cons_ne_nil a t)) a := by
  cases t with
  | nil => simp [cycleEdgeProd_cons]
  | cons b u =>
    rw [cycleEdgeProd_cons]
    suffices key : ∀ (x : S) (l : List S) (hl : l ≠ []),
        (((l).zip (l.drop 1 ++ [x])).map fun p ↦ Q p.1 p.2).prod =
          Q.pathEdgeProd l * Q (l.getLast hl) x by
      simpa using key a (a :: b :: u) (List.cons_ne_nil _ _)
    intro x l; induction l with
    | nil => intro h; exact absurd rfl h
    | cons c r ih =>
      intro _; cases r with
      | nil => simp
      | cons d s =>
        have hs : d :: s ≠ [] := List.cons_ne_nil d s
        change Q c d * (((d :: s).zip ((d :: s).drop 1 ++ [x])).map fun p ↦ Q p.1 p.2).prod = _
        rw [ih hs, pathEdgeProd_cons_cons, mul_assoc]; rfl

/-- Total off-diagonal outgoing sum `∑_{y ≠ x} Q x y` (equal to `-Q x x` when rows sum to `0`). -/
def departureSum [Fintype S] [DecidableEq S] [CommRing R] (Q : Matrix S S R) (x : S) : R :=
  ∑ y ∈ Finset.univ.erase x, Q x y

theorem departureSum_def [Fintype S] [DecidableEq S] [CommRing R] (Q : Matrix S S R) (x : S) :
    Q.departureSum x = ∑ y ∈ Finset.univ.erase x, Q x y := rfl

end PathWeights

section CycleRotateHelpers
variable {S : Type*}

/-- Rotation of a simple cycle `c` to start at a prescribed vertex `z ∈ c`. -/
theorem simpleCycle_rotate_head {c : Cycle S} (hc : c.IsSimpleCycle) {z : S} (hzc : z ∈ c) :
    ∃ t : List S, t ≠ [] ∧ (z :: t).Nodup ∧ ((z :: t : List S) : Cycle S) = c := by
  classical
  induction c using Quotient.inductionOn with | h l₀ =>
  simp only [Cycle.mk''_eq_coe] at hc hzc ⊢
  have hl₀ := hc.nodup; have hz₀ : z ∈ l₀ := Cycle.mem_coe_iff.mp hzc
  have hhead : (l₀.rotate (l₀.idxOf z)).head? = some z := by
    rw [List.head?_rotate (List.idxOf_lt_length_of_mem hz₀),
      List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hz₀), List.getElem_idxOf]
  rcases hleq : l₀.rotate (l₀.idxOf z) with - | ⟨a, - | ⟨b, u⟩⟩
  · simp [hleq] at hhead
  · have hl_coe : ([a] : Cycle S) = (l₀ : Cycle S) :=
      Cycle.coe_eq_coe.mpr (hleq ▸ List.IsRotated.symm ⟨l₀.idxOf z, rfl⟩)
    have hlen := hc.two_le_length; rw [← hl_coe, Cycle.length_coe] at hlen; simp at hlen
  · rw [hleq] at hhead; simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
    exact ⟨b :: u, List.cons_ne_nil b u, hleq ▸ List.nodup_rotate.mpr hl₀,
      Cycle.coe_eq_coe.mpr (hleq ▸ List.IsRotated.symm ⟨l₀.idxOf a, rfl⟩)⟩

/-- Uniqueness of the tail following `z` in a nodup cycle `c`. -/
theorem unique_head_list_of_cycle {c : Cycle S} (hc : c.Nodup) {z : S}
    {t₁ t₂ : List S} (h₁ : ((z :: t₁ : List S) : Cycle S) = c)
    (h₂ : ((z :: t₂ : List S) : Cycle S) = c) : t₁ = t₂ := by
  have hrot : (z :: t₁).IsRotated (z :: t₂) := Cycle.coe_eq_coe.mp (h₁.trans h₂.symm)
  obtain ⟨k, hk⟩ := hrot
  have hnd : (z :: t₁).Nodup := by rwa [← Cycle.nodup_coe_iff, h₁]
  have hk_lt : k % (z :: t₁).length < (z :: t₁).length := Nat.mod_lt _ (by simp)
  rw [← List.rotate_mod] at hk
  have h0 := congrArg List.head? hk
  rw [List.head?_rotate hk_lt, List.getElem?_eq_getElem hk_lt] at h0
  have hhead : (z :: t₁)[k % (z :: t₁).length] = (z :: t₁)[0] := by simpa using h0
  have hidx : k % (z :: t₁).length = 0 := (hnd.getElem_inj_iff).mp hhead
  rw [hidx, List.rotate_zero] at hk
  exact (List.cons.inj hk).2

private lemma iterate_mem_of_eqOn_set {A B : Finset S} {f₁ f₂ : S → S}
    (hsub : A ⊆ B) (heq : ∀ u, u ∉ B → f₁ u = f₂ u) {k : ℕ} {u : S} (hk : f₁^[k] u ∈ A) :
    ∃ m : ℕ, f₂^[m] u ∈ B := by
  induction k generalizing u with
  | zero => exact ⟨0, hsub hk⟩
  | succ k ih =>
    by_cases hu : u ∈ B
    · exact ⟨0, hu⟩
    · rw [Function.iterate_succ_apply, heq u hu] at hk
      obtain ⟨m, hm⟩ := ih hk; exact ⟨m + 1, by rwa [Function.iterate_succ_apply]⟩

private lemma forestReaches [DecidableEq S] (B : Finset S) (φ : {u : S // u ∉ B} → S)
    (hφ : IsForestChoice B φ) (y : S) : ∃ n : ℕ, (forestStep B φ)^[n] y ∈ B := by
  by_cases hy : y ∈ B
  · exact ⟨0, hy⟩
  · exact ((isForestChoice_iff_exists_iterate B φ).mp hφ).2 ⟨y, hy⟩

private lemma forestTrace_nodup [DecidableEq S] {B : Finset S} {φ : {u : S // u ∉ B} → S}
    (N : ℕ) (y : S) (hN_mem : (forestStep B φ)^[N] y ∈ B)
    (hN_min : ∀ i < N, (forestStep B φ)^[i] y ∉ B) :
    ((List.range N).map fun i ↦ (forestStep B φ)^[i] y).Nodup := by
  rw [List.nodup_map_iff_inj_on List.nodup_range]
  intro i hi j hj heq; rw [List.mem_range] at hi hj; by_contra hij
  have hbad : ∀ {a b : ℕ}, a < b → b < N →
      (forestStep B φ)^[a] y = (forestStep B φ)^[b] y → False := fun {a b} hab hb hEq ↦ by
    have hs : (forestStep B φ)^[a + (N - b)] y ∈ B := by
      rw [add_comm, Function.iterate_add_apply, hEq, ← Function.iterate_add_apply,
        Nat.sub_add_cancel hb.le]; exact hN_mem
    exact hN_min (a + (N - b)) (by omega) hs
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact hbad hlt hj heq
  · exact hbad hlt hi heq.symm

end CycleRotateHelpers

section ForestChoiceHelpers
variable {S : Type*} [DecidableEq S]

private def insertInlChoice (A : Finset S) (z y : S) (φ : {u : S // u ∉ insert z A} → S) :
    {u : S // u ∉ A} → S := fun u ↦
  if hu : u.val = z then y
  else φ ⟨u.val, fun hm ↦ (Finset.mem_insert.mp hm).elim hu u.property⟩

private lemma isForestChoice_insertInl {A : Finset S} {z : S} (hz : z ∉ A) {y : S} (hyz : y ≠ z)
    {φ : {u : S // u ∉ insert z A} → S} (hφ : IsForestChoice (insert z A) φ)
    (hhit : (forestStep (insert z A) φ)^[Nat.find (forestReaches (insert z A) φ hφ y)] y ∈ A) :
    IsForestChoice A (insertInlChoice A z y φ) := by
  classical
  let phi' := insertInlChoice A z y φ
  rw [isForestChoice_iff_exists_iterate]; refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
  · dsimp only [phi', insertInlChoice]; split_ifs with hu
    · exact hu ▸ hyz
    · exact hφ.1 _
  · have hstep : ∀ {w}, w ∉ insert z A → forestStep A phi' w = forestStep (insert z A) φ w :=
      fun {w} hw ↦ by
        rw [forestStep_of_notMem phi' (fun ha ↦ hw (Finset.mem_insert_of_mem ha)),
          forestStep_of_notMem φ hw]
        dsimp only [phi', insertInlChoice]
        exact dite_eq_right (fun hz' : w = z ↦ hw (hz' ▸ Finset.mem_insert_self z A))
    let N := Nat.find (forestReaches (insert z A) φ hφ y)
    have hlt : ∀ k < N, (forestStep (insert z A) φ)^[k] y ∉ insert z A :=
      fun k hk ↦ Nat.find_min (forestReaches (insert z A) φ hφ y) hk
    have hy_reach : ∃ n, (forestStep A phi')^[n] y ∈ A := by
      have hinv : ∀ k ≤ N, (forestStep A phi')^[k] y = (forestStep (insert z A) φ)^[k] y := by
        intro k hk; induction k with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
          exact hstep (hlt k (by omega))
      exact ⟨N, by rw [hinv N le_rfl]; exact hhit⟩
    suffices reachAll : ∀ w, ∃ n, (forestStep A phi')^[n] w ∈ A from reachAll u.val
    intro w; by_cases hwA : w ∈ A
    · exact ⟨0, hwA⟩
    · by_cases hwz : w = z
      · subst hwz; obtain ⟨n, hn⟩ := hy_reach
        refine ⟨n + 1, ?_⟩
        rw [Function.iterate_succ_apply, forestStep_of_notMem phi' hz]
        simpa [phi', insertInlChoice]
      · have hwAZ : w ∉ insert z A := fun hm ↦
          (Finset.mem_insert.mp hm).elim hwz hwA
        have hex := ((isForestChoice_iff_exists_iterate (insert z A) φ).mp hφ).2 ⟨w, hwAZ⟩
        let m₀ := Nat.find hex
        have hm₀ : (forestStep (insert z A) φ)^[m₀] w ∈ insert z A := Nat.find_spec hex
        have hinv : ∀ k ≤ m₀, (forestStep A phi')^[k] w = (forestStep (insert z A) φ)^[k] w := by
          intro k hk; induction k with
          | zero => rfl
          | succ k ih =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
            exact hstep (Nat.find_min hex (by omega))
        rcases Finset.mem_insert.mp hm₀ with hz' | ha'
        · obtain ⟨n, hn⟩ := hy_reach
          refine ⟨n + 1 + m₀, ?_⟩
          rw [Function.iterate_add_apply, hinv m₀ le_rfl, hz', Function.iterate_succ_apply,
            forestStep_of_notMem phi' hz]
          simpa [phi', insertInlChoice]
        · exact ⟨m₀, by rwa [hinv m₀ le_rfl]⟩

private def insertCycleChoice (A : Finset S) (z : S) (c : Cycle S) (hc : c.Nodup)
    (ψ : {u : S // u ∉ c.toFinset ∪ A} → S) : {u : S // u ∉ insert z A} → S := fun u ↦
  if hu : u.val ∈ c.toFinset then c.next hc u.val (Cycle.mem_toFinset.mp hu)
  else ψ ⟨u.val, fun hm ↦ (Finset.mem_union.mp hm).elim hu
    (fun ha ↦ u.property (Finset.mem_insert_of_mem ha))⟩

private lemma cycle_iterate_eq {A : Finset S} {z : S} {c : Cycle S} (hc : c.IsSimpleCycle)
    (hdisj : Disjoint c.toFinset A) (ψ : {u : S // u ∉ c.toFinset ∪ A} → S)
    {t : List S} (ht : t ≠ []) (hnd : (z :: t).Nodup)
    (hcoe : ((z :: t : List S) : Cycle S) = c) (i : ℕ) (hi : i ≤ t.length) :
    (forestStep (insert z A) (insertCycleChoice A z c hc.nodup ψ))^[i]
      (t[0]'(List.length_pos_of_ne_nil ht)) =
      if _ : i < t.length then t[i] else z := by
  let φ := insertCycleChoice A z c hc.nodup ψ
  have hz_not_t : z ∉ t := (List.nodup_cons.mp hnd).1
  induction i with
  | zero => simp [List.length_pos_of_ne_nil ht]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih (Nat.le_of_lt hi)]
    have hi_lt : i < t.length := Nat.lt_of_succ_le hi; simp only [hi_lt, ↓reduceDIte]
    have hmemC : t[i] ∈ c.toFinset := by
      rw [← hcoe, Cycle.coe_toFinset, List.mem_toFinset]
      exact List.mem_cons_of_mem z (List.getElem_mem hi_lt)
    have hnotA : t[i] ∉ A := (Finset.disjoint_left.mp hdisj) hmemC
    have hnotAZ : t[i] ∉ insert z A := fun hm ↦
      (Finset.mem_insert.mp hm).elim (fun h ↦ hz_not_t (h ▸ List.getElem_mem hi_lt)) hnotA
    rw [forestStep_of_notMem φ hnotAZ]; dsimp only [φ, insertCycleChoice]; rw [dite_eq_left hmemC]
    have hed : c.hasDirectedEdge t[i] (if _ : i + 1 < t.length then t[i + 1] else z) := by
      rw [← hcoe, Cycle.hasDirectedEdge_iff_next (Cycle.nodup_coe_iff.mpr hnd)]
      refine ⟨Cycle.mem_coe_iff.mpr (List.mem_cons_of_mem z (List.getElem_mem hi_lt)), ?_⟩
      have hzi : i + 1 < (z :: t).length := by simpa using Nat.succ_lt_succ hi_lt
      have hn := List.next_getElem (z :: t) hnd (i + 1) hzi
      change (z :: t).next (z :: t)[i + 1] (List.getElem_mem hzi) = _
      rw [hn]; by_cases hi1 : i + 1 < t.length
      · have hmod : (i + 1 + 1) % (z :: t).length = i + 2 := by
          rw [List.length_cons, Nat.mod_eq_of_lt (Nat.succ_lt_succ hi1)]
        simp only [hi1, ↓reduceDIte, hmod, List.getElem_cons_succ]
      · have hmod : (i + 1 + 1) % (z :: t).length = 0 := by
          rw [List.length_cons, show i + 1 = t.length by omega, Nat.mod_self]
        simp only [hi1, ↓reduceDIte, hmod, List.getElem_cons_zero]
    exact ((Cycle.hasDirectedEdge_iff_next hc.nodup).mp hed).2

private lemma isForestChoice_insertCycle {A : Finset S} {z : S} {c : Cycle S}
    (hc : c.IsSimpleCycle) (hzc : z ∈ c) (hdisj : Disjoint c.toFinset A)
    {ψ : {u : S // u ∉ c.toFinset ∪ A} → S} (hψ : IsForestChoice (c.toFinset ∪ A) ψ) :
    IsForestChoice (insert z A) (insertCycleChoice A z c hc.nodup ψ) := by
  let φ := insertCycleChoice A z c hc.nodup ψ
  rw [isForestChoice_iff_exists_iterate]; refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
  · dsimp only [φ, insertCycleChoice]; split_ifs with hu
    · exact Cycle.next_ne_self_of_isSimpleCycle hc (Cycle.mem_toFinset.mp hu)
    · exact hψ.1 _
  · obtain ⟨t, ht, hnd, hcoe⟩ := simpleCycle_rotate_head hc hzc
    have hiter := cycle_iterate_eq (A := A) hc hdisj ψ ht hnd hcoe
    have hreach_c : ∀ w ∈ c.toFinset, ∃ n : ℕ, (forestStep (insert z A) φ)^[n] w = z :=
      fun w hw ↦ by
        have hw_mem : w ∈ z :: t := by rwa [← List.mem_toFinset, ← Cycle.coe_toFinset, hcoe]
        rcases List.mem_cons.mp hw_mem with rfl | hwt
        · exact ⟨0, rfl⟩
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hwt
          have h1 := hiter i hi.le
          have h2 := hiter t.length le_rfl
          simp only [hi, ↓reduceDIte] at h1; simp only [lt_irrefl, ↓reduceDIte] at h2
          refine ⟨t.length - i, ?_⟩
          change (forestStep (insert z A) (insertCycleChoice A z c hc.nodup ψ))^[t.length - i]
            t[i] = z
          rw [← h1, ← Function.iterate_add_apply, Nat.sub_add_cancel hi.le]; exact h2
    by_cases huc : u.val ∈ c.toFinset
    · obtain ⟨n, hn⟩ := hreach_c u.val huc; exact ⟨n, by rw [hn]; exact Finset.mem_insert_self z A⟩
    · obtain ⟨n, hn⟩ := ((isForestChoice_iff_exists_iterate (c.toFinset ∪ A) ψ).mp hψ).2
        ⟨u.val, fun hm ↦ (Finset.mem_union.mp hm).elim huc
          (fun ha ↦ u.property (Finset.mem_insert_of_mem ha))⟩
      have heqOn : ∀ w, w ∉ c.toFinset ∪ insert z A →
          forestStep (c.toFinset ∪ A) ψ w = forestStep (insert z A) φ w := fun w hw ↦ by
        have hwCA : w ∉ c.toFinset ∪ A := fun hm ↦ hw ((Finset.mem_union.mp hm).elim
          (Finset.mem_union_left _)
          (fun h ↦ Finset.mem_union_right _ (Finset.mem_insert_of_mem h)))
        have hwAZ : w ∉ insert z A := fun hm ↦ hw (Finset.mem_union_right _ hm)
        rw [forestStep_of_notMem _ hwCA, forestStep_of_notMem _ hwAZ]
        dsimp only [φ, insertCycleChoice]
        rw [dite_eq_right (fun h ↦ hw (Finset.mem_union_left _ h))]
      have hsub : c.toFinset ∪ A ⊆ c.toFinset ∪ insert z A := fun w hw ↦
        (Finset.mem_union.mp hw).elim (Finset.mem_union_left _)
          (fun h ↦ Finset.mem_union_right _ (Finset.mem_insert_of_mem h))
      obtain ⟨m, hm⟩ := iterate_mem_of_eqOn_set hsub heqOn hn
      rcases Finset.mem_union.mp hm with hmc | hmAZ
      · obtain ⟨r, hr⟩ := hreach_c _ hmc
        exact ⟨r + m, by rw [Function.iterate_add_apply, hr]; exact Finset.mem_insert_self z A⟩
      · exact ⟨m, hmAZ⟩

private lemma sigma_cycle_ext {A : Finset S} {P : Cycle S → Prop}
    {Q : ∀ c : Cycle S, ({u : S // u ∉ c.toFinset ∪ A} → S) → Prop}
    {c₁ c₂ : {c : Cycle S // P c}} {ψ₁ : {ψ // Q c₁.val ψ}} {ψ₂ : {ψ // Q c₂.val ψ}}
    (hc : c₁ = c₂) (hψ : ∀ u (hu₁ : u ∉ c₁.val.toFinset ∪ A) (hu₂ : u ∉ c₂.val.toFinset ∪ A),
      ψ₁.val ⟨u, hu₁⟩ = ψ₂.val ⟨u, hu₂⟩) :
    (⟨c₁, ψ₁⟩ : Σ c : {c : Cycle S // P c}, {ψ // Q c.val ψ}) = ⟨c₂, ψ₂⟩ := by
  cases hc; congr 1; ext ⟨u, hu⟩; exact hψ u hu hu

private lemma insertInl_hit_mem {A : Finset S} {z : S} (hz : z ∉ A)
    {phi' : {u : S // u ∉ A} → S} (hphi' : IsForestChoice A phi') :
    let φ : {u : S // u ∉ insert z A} → S := fun u ↦
      phi' ⟨u.val, fun ha ↦ u.property (Finset.mem_insert_of_mem ha)⟩
    have hφ : IsForestChoice (insert z A) φ := by
      rw [isForestChoice_iff_exists_iterate]; refine ⟨fun u ↦ hphi'.1 _, fun u ↦ ?_⟩
      obtain ⟨n, hn⟩ := ((isForestChoice_iff_exists_iterate A phi').mp hphi').2
        ⟨u.val, fun ha ↦ u.property (Finset.mem_insert_of_mem ha)⟩
      exact iterate_mem_of_eqOn_set (Finset.subset_insert z A) (fun w hw ↦ by
        rw [forestStep_of_notMem _ (fun ha ↦ hw (Finset.mem_insert_of_mem ha)),
          forestStep_of_notMem _ hw]) hn
    (forestStep (insert z A) φ)^[Nat.find (forestReaches (insert z A) φ hφ (phi' ⟨z, hz⟩))]
      (phi' ⟨z, hz⟩) ∈ A := by
  classical
  intro φ hφ
  have hstep_eq : ∀ {w}, w ∉ insert z A →
      forestStep (insert z A) φ w = forestStep A phi' w := fun {w} hw ↦
    by rw [forestStep_of_notMem φ hw, forestStep_of_notMem phi'
      (fun ha ↦ hw (Finset.mem_insert_of_mem ha))]
  obtain ⟨n, hn⟩ := ((isForestChoice_iff_exists_iterate A phi').mp hphi').2 ⟨z, hz⟩
  change (forestStep A phi')^[n] z ∈ A at hn
  have hnz : 0 < n := by
    by_contra h0; have hn0 : n = 0 := by omega
    rw [hn0, Function.iterate_zero_apply] at hn; exact hz hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hnz.ne'
  rw [Function.iterate_succ_apply, forestStep_of_notMem phi' hz] at hn
  have hex : ∃ k : ℕ, (forestStep A phi')^[k] (phi' ⟨z, hz⟩) ∈ A := ⟨m, hn⟩
  let n₀ := Nat.find hex
  have hn₀ : (forestStep A phi')^[n₀] (phi' ⟨z, hz⟩) ∈ A := Nat.find_spec hex
  have hinv : ∀ k ≤ n₀, (forestStep (insert z A) φ)^[k] (phi' ⟨z, hz⟩) =
      (forestStep A phi')^[k] (phi' ⟨z, hz⟩) := by
    intro k hk; induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
      have hnotA : (forestStep A phi')^[k] (phi' ⟨z, hz⟩) ∉ A := Nat.find_min hex (by omega)
      have hnotz : (forestStep A phi')^[k] (phi' ⟨z, hz⟩) ≠ z := fun hz' ↦ by
        have hc : (forestStep A phi')^[n₀ - k] z ∈ A := by
          rw [← hz', ← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_of_lt hk)]
          exact hn₀
        have hpos : 0 < n₀ - k := by omega
        rw [show n₀ - k = (n₀ - k - 1) + 1 by omega, Function.iterate_succ_apply,
          forestStep_of_notMem phi' hz] at hc
        exact Nat.find_min hex (by omega) hc
      exact hstep_eq (fun hm ↦ (Finset.mem_insert.mp hm).elim hnotz hnotA)
  let hexAZ := forestReaches (insert z A) φ hφ (phi' ⟨z, hz⟩)
  let k₀ := Nat.find hexAZ
  have hhit_le : k₀ ≤ n₀ :=
    @Nat.find_le _ _ _ hexAZ (by rw [hinv n₀ le_rfl]; exact Finset.mem_insert_of_mem hn₀)
  have heq_hit := hinv k₀ hhit_le
  rcases Finset.mem_insert.mp (Nat.find_spec hexAZ) with hzz | ha
  · exfalso
    have hzz' : (forestStep A phi')^[k₀] (phi' ⟨z, hz⟩) = z := heq_hit.symm.trans hzz
    have hc : (forestStep A phi')^[n₀ - k₀] z ∈ A := by
      have hiter_eq : (forestStep A phi')^[n₀ - k₀] z =
          (forestStep A phi')^[n₀ - k₀ + k₀] (phi' ⟨z, hz⟩) := by
        rw [Function.iterate_add_apply, hzz']
      rw [hiter_eq, Nat.sub_add_cancel hhit_le]; exact hn₀
    have hpos : 0 < n₀ - k₀ := by
      by_contra h0; have hz0 : n₀ - k₀ = 0 := by omega
      rw [hz0, Function.iterate_zero_apply] at hc; exact hz hc
    rw [show n₀ - k₀ = (n₀ - k₀ - 1) + 1 by omega,
      Function.iterate_succ_apply, forestStep_of_notMem phi' hz] at hc
    exact Nat.find_min hex (by omega) hc
  · exact ha

private def forestPrefixChoice (H : Finset S) (p : SimplePath S) (y : H)
    (ψ : {u : S // u ∉ H ∪ p.toFinset} → S) : {u : S // u ∉ H} → S := fun u ↦
  if hu : u.val ∈ p.toFinset then
    if hlast : u.val = p.last then y.val
    else p.vertices[p.vertices.idxOf u.val + 1]'(
      (SimplePath.idxOf_add_one_lt_iff_ne_last (SimplePath.mem_toFinset.mp hu)).mpr hlast)
  else ψ ⟨u.val, fun hm ↦ (Finset.mem_union.mp hm).elim u.property hu⟩

private lemma forestPrefix_list_iterate {H : Finset S} {p : SimplePath S}
    (hpH : Disjoint p.toFinset H) (y : H) (ψ : {u : S // u ∉ H ∪ p.toFinset} → S)
    (i : ℕ) (hi : i ≤ p.vertices.length) :
    (forestStep H (forestPrefixChoice H p y ψ))^[i] p.head =
      if _ : i < p.vertices.length then p.vertices[i] else y.val := by
  let φ := forestPrefixChoice H p y ψ
  induction i with
  | zero => simp [SimplePath.head_def, List.head_eq_getElem]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih (Nat.le_of_lt hi)]
    have hi_lt : i < p.vertices.length := Nat.lt_of_succ_le hi; simp only [hi_lt, ↓reduceDIte]
    have hmemP : p.vertices[i] ∈ p.toFinset :=
      SimplePath.mem_toFinset.mpr (List.getElem_mem hi_lt)
    have hnotH : p.vertices[i] ∉ H := (Finset.disjoint_left.mp hpH) hmemP
    rw [forestStep_of_notMem φ hnotH]
    dsimp only [φ, forestPrefixChoice]; rw [dite_eq_left hmemP]
    by_cases hi1 : i + 1 < p.vertices.length
    · have hne : p.vertices[i] ≠ p.last := fun heq ↦ by
        rw [SimplePath.last_def, List.getLast_eq_getElem] at heq
        have := p.nodup.getElem_inj_iff.mp heq; omega
      rw [dite_eq_right hne, dite_eq_left hi1]
      have hidx : p.vertices.idxOf p.vertices[i] = i := List.Nodup.idxOf_getElem p.nodup i hi_lt
      congr 1; omega
    · have hieq : i = p.vertices.length - 1 := by omega
      have heq_last : p.vertices[i] = p.last := by
        rw [SimplePath.last_def, List.getLast_eq_getElem]; congr 1
      rw [dite_eq_left heq_last, dite_eq_right hi1]

private lemma isForestChoice_forestPrefixChoice {H : Finset S} {p : SimplePath S}
    (hpH : Disjoint p.toFinset H) (y : H) {ψ : {u : S // u ∉ H ∪ p.toFinset} → S}
    (hψ : IsForestChoice (H ∪ p.toFinset) ψ) :
    IsForestChoice H (forestPrefixChoice H p y ψ) := by
  let φ := forestPrefixChoice H p y ψ
  rw [isForestChoice_iff_exists_iterate]; refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
  · dsimp only [φ, forestPrefixChoice]; split_ifs with hu hlast
    · exact fun h ↦ (Finset.disjoint_left.mp hpH) hu (h ▸ y.property)
    · have hlt := (SimplePath.idxOf_add_one_lt_iff_ne_last
        (SimplePath.mem_toFinset.mp hu)).mpr hlast
      intro heq
      have hidx := p.nodup.getElem_inj_iff.mp (heq.trans (List.getElem_idxOf
        (List.idxOf_lt_length_of_mem (SimplePath.mem_toFinset.mp hu))).symm)
      omega
    · exact hψ.1 _
  · have hp_reach : ∀ w ∈ p.toFinset, ∃ n, (forestStep H φ)^[n] w ∈ H := fun w hw ↦ by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (SimplePath.mem_toFinset.mp hw)
      have h1 := forestPrefix_list_iterate hpH y ψ i hi.le
      have h2 := forestPrefix_list_iterate hpH y ψ p.vertices.length le_rfl
      simp only [hi, ↓reduceDIte] at h1; simp only [lt_irrefl, ↓reduceDIte] at h2
      refine ⟨p.vertices.length - i, ?_⟩
      change (forestStep H (forestPrefixChoice H p y ψ))^[p.vertices.length - i] p.vertices[i] ∈ H
      rw [← h1, ← Function.iterate_add_apply, Nat.sub_add_cancel hi.le, h2]; exact y.property
    by_cases huP : u.val ∈ p.toFinset
    · exact hp_reach u.val huP
    · obtain ⟨n, hn⟩ := ((isForestChoice_iff_exists_iterate (H ∪ p.toFinset) ψ).mp hψ).2
        ⟨u.val, fun hm ↦ (Finset.mem_union.mp hm).elim u.property huP⟩
      have heqOn : ∀ w, w ∉ H ∪ p.toFinset →
          forestStep (H ∪ p.toFinset) ψ w = forestStep H φ w := fun w hw ↦ by
        rw [forestStep_of_notMem _ hw,
          forestStep_of_notMem _ (fun h ↦ hw (Finset.mem_union_left _ h))]
        dsimp only [φ, forestPrefixChoice]
        rw [dite_eq_right (fun h ↦ hw (Finset.mem_union_right _ h))]
      obtain ⟨m, hm⟩ := iterate_mem_of_eqOn_set Finset.Subset.rfl heqOn hn
      rcases Finset.mem_union.mp hm with hmH | hmP
      · exact ⟨m, hmH⟩
      · obtain ⟨r, hr⟩ := hp_reach _ hmP
        exact ⟨r + m, by rwa [Function.iterate_add_apply]⟩

private lemma sigma_prefix_ext {H : Finset S} {P : SimplePath S → Prop}
    {Q : ∀ py : {p : SimplePath S // P p} × H, ({u : S // u ∉ H ∪ py.1.val.toFinset} → S) → Prop}
    {py₁ py₂ : {p : SimplePath S // P p} × H} {ψ₁ : {ψ // Q py₁ ψ}} {ψ₂ : {ψ // Q py₂ ψ}}
    (hpy : py₁ = py₂)
    (hψ : ∀ u (hu₁ : u ∉ H ∪ py₁.1.val.toFinset) (hu₂ : u ∉ H ∪ py₂.1.val.toFinset),
      ψ₁.val ⟨u, hu₁⟩ = ψ₂.val ⟨u, hu₂⟩) :
    (⟨py₁, ψ₁⟩ : Σ py : {p : SimplePath S // P p} × H, {ψ // Q py ψ}) = ⟨py₂, ψ₂⟩ := by
  cases hpy; congr 1; ext ⟨u, hu⟩; exact hψ u hu hu

end ForestChoiceHelpers

section ForestInsertSplitting
variable {S : Type*} [Fintype S] [DecidableEq S]

private noncomputable def generalizedForestBijection (A : Finset S) (z : S) (hz : z ∉ A) :
    ({y : S // y ≠ z} × {φ : {u : S // u ∉ insert z A} → S // IsForestChoice (insert z A) φ}) ≃
      ({phi' : {u : S // u ∉ A} → S // IsForestChoice A phi'} ⊕
        (Σ c : {c : Cycle S // c.IsSimpleCycle ∧ z ∈ c ∧ Disjoint c.toFinset A},
          {ψ : {u : S // u ∉ c.val.toFinset ∪ A} →
              S // IsForestChoice (c.val.toFinset ∪ A) ψ})) := by
  let AZ := insert z A
  let hitN := fun y φ hφ ↦ Nat.find (forestReaches AZ φ hφ y)
  let hitV := fun y φ hφ ↦ (forestStep AZ φ)^[hitN y φ hφ] y
  have hhitV_mem : ∀ y φ hφ, hitV y φ hφ ∈ AZ :=
    fun y φ hφ ↦ Nat.find_spec (forestReaches AZ φ hφ y)
  have hlt_notMem : ∀ y φ hφ i, i < hitN y φ hφ → (forestStep AZ φ)^[i] y ∉ AZ :=
    fun y φ hφ i hi ↦ Nat.find_min (forestReaches AZ φ hφ y) hi
  let mkCycList := fun y φ hφ ↦
    z :: (List.range (hitN y φ hφ)).map (fun i ↦ (forestStep AZ φ)^[i] y)
  have hmk_nodup : ∀ y φ hφ, y ≠ z → hitV y φ hφ = z → (mkCycList y φ hφ).Nodup :=
    fun y φ hφ _ hhit ↦ List.nodup_cons.mpr ⟨fun hm ↦ by
      obtain ⟨i, hi, heq⟩ := List.mem_map.mp hm
      exact hlt_notMem y φ hφ i (List.mem_range.mp hi) (heq ▸ Finset.mem_insert_self z A),
      forestTrace_nodup (hitN y φ hφ) y
        (by change hitV y φ hφ ∈ AZ; rw [hhit]; exact Finset.mem_insert_self z A)
        (hlt_notMem y φ hφ)⟩
  have hN_pos : ∀ y φ hφ, y ≠ z → hitV y φ hφ = z → 0 < hitN y φ hφ := fun y φ hφ hyz hhit ↦ by
    by_contra h0; have hz0 : hitN y φ hφ = 0 := by omega
    dsimp only [hitV] at hhit; rw [hz0, Function.iterate_zero_apply] at hhit; exact hyz hhit
  let mkCyc : ∀ y φ hφ, y ≠ z → hitV y φ hφ = z →
      {c : Cycle S // c.IsSimpleCycle ∧ z ∈ c ∧ Disjoint c.toFinset A} := fun y φ hφ hyz hhit ↦
    let L := mkCycList y φ hφ
    have hnd := hmk_nodup y φ hφ hyz hhit
    have hpos := hN_pos y φ hφ hyz hhit
    ⟨(L : Cycle S), ⟨⟨Cycle.nodup_coe_iff.mpr hnd, (Cycle.nontrivial_coe_nodup_iff hnd).mpr (by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'; simp [mkCycList, hm])⟩,
      Cycle.mem_coe_iff.mpr List.mem_cons_self, by
        rw [Finset.disjoint_left]; intro u hu hA
        have huL : u ∈ L := List.mem_toFinset.mp (by simpa [Cycle.coe_toFinset] using hu)
        rcases List.mem_cons.mp huL with rfl | hum
        · exact hz hA
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hum
          exact hlt_notMem y φ hφ i (List.mem_range.mp hi) (Finset.mem_insert_of_mem hA)⟩⟩
  let Codom := ({phi' : {u : S // u ∉ A} → S // IsForestChoice A phi'} ⊕
    (Σ c : {c : Cycle S // c.IsSimpleCycle ∧ z ∈ c ∧ Disjoint c.toFinset A},
      {ψ : {u : S // u ∉ c.val.toFinset ∪ A} → S // IsForestChoice (c.val.toFinset ∪ A) ψ}))
  let toFun : ({y : S // y ≠ z} × {φ // IsForestChoice AZ φ}) → Codom := fun ⟨⟨y, hyz⟩, ⟨φ, hφ⟩⟩ ↦
    if hhit : hitV y φ hφ ∈ A then
      Sum.inl ⟨insertInlChoice A z y φ, isForestChoice_insertInl hz hyz hφ hhit⟩
    else
      have hhit_z : hitV y φ hφ = z :=
        (Finset.mem_insert.mp (hhitV_mem y φ hφ)).elim id (fun h ↦ absurd h hhit)
      let c := mkCyc y φ hφ hyz hhit_z
      Sum.inr ⟨c, ⟨fun u ↦ φ ⟨u.val, fun hm ↦ (Finset.mem_insert.mp hm).elim
        (fun h ↦ u.property (Finset.mem_union_left A (Cycle.mem_toFinset.mpr
            (h.symm ▸ c.property.2.1))))
        (fun ha ↦ u.property (Finset.mem_union_right _ ha))⟩, by
        rw [isForestChoice_iff_exists_iterate]; refine ⟨fun u ↦ hφ.1 _, fun u ↦ ?_⟩
        have huAZ : u.val ∉ AZ := fun hm ↦ (Finset.mem_insert.mp hm).elim
          (fun h ↦ u.property (Finset.mem_union_left A (Cycle.mem_toFinset.mpr
              (h.symm ▸ c.property.2.1))))
          (fun ha ↦ u.property (Finset.mem_union_right _ ha))
        obtain ⟨m, hm⟩ := ((isForestChoice_iff_exists_iterate AZ φ).mp hφ).2 ⟨u.val, huAZ⟩
        have hsub : AZ ⊆ c.val.toFinset ∪ A := fun w hw ↦ (Finset.mem_insert.mp hw).elim
          (fun h ↦ Finset.mem_union_left A (Cycle.mem_toFinset.mpr (h.symm ▸ c.property.2.1)))
          (Finset.mem_union_right _)
        exact iterate_mem_of_eqOn_set hsub (fun w hw ↦ by
          rw [forestStep_of_notMem _ (fun h ↦ hw (hsub h)), forestStep_of_notMem _ hw]) hm⟩⟩
  let invFun : Codom → ({y : S // y ≠ z} × {φ // IsForestChoice AZ φ})
    | Sum.inl ⟨phi', hphi'⟩ =>
      ⟨⟨phi' ⟨z, hz⟩, hphi'.1 ⟨z, hz⟩⟩,
        ⟨fun u ↦ phi' ⟨u.val, fun ha ↦ u.property (Finset.mem_insert_of_mem ha)⟩, by
          rw [isForestChoice_iff_exists_iterate]; refine ⟨fun u ↦ hphi'.1 _, fun u ↦ ?_⟩
          obtain ⟨n, hn⟩ := ((isForestChoice_iff_exists_iterate A phi').mp hphi').2
            ⟨u.val, fun ha ↦ u.property (Finset.mem_insert_of_mem ha)⟩
          exact iterate_mem_of_eqOn_set (Finset.subset_insert z A) (fun w hw ↦ by
            rw [forestStep_of_notMem _ (fun ha ↦ hw (Finset.mem_insert_of_mem ha)),
              forestStep_of_notMem _ hw]) hn⟩⟩
    | Sum.inr ⟨⟨c, hc, hzc, hdisj⟩, ⟨ψ, hψ⟩⟩ =>
      ⟨⟨c.next hc.nodup z hzc, Cycle.next_ne_self_of_isSimpleCycle hc hzc⟩,
        ⟨insertCycleChoice A z c hc.nodup ψ, isForestChoice_insertCycle hc hzc hdisj hψ⟩⟩
  refine { toFun := toFun, invFun := invFun, left_inv := ?_, right_inv := ?_ }
  · rintro ⟨⟨y, hyz⟩, ⟨φ, hφ⟩⟩; dsimp only [toFun]
    by_cases hhit : hitV y φ hφ ∈ A
    · rw [dite_eq_left hhit]; dsimp only [invFun, insertInlChoice]
      refine Prod.ext (Subtype.ext (by simp)) (Subtype.ext (funext fun u ↦ ?_))
      have huz : u.val ≠ z := fun h ↦ u.property (h ▸ Finset.mem_insert_self z A)
      simp [huz]
    · rw [dite_eq_right hhit]
      have hhit_z : hitV y φ hφ = z :=
        (Finset.mem_insert.mp (hhitV_mem y φ hφ)).elim id (fun h ↦ absurd h hhit)
      dsimp only [invFun]
      let c := mkCyc y φ hφ hyz hhit_z
      have hnd := hmk_nodup y φ hφ hyz hhit_z
      have hpos := hN_pos y φ hφ hyz hhit_z
      have hy_next : c.val.next c.property.1.nodup z c.property.2.1 = y := by
        have hed : c.val.hasDirectedEdge z y := by
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
          change (z, y) ∈ ((mkCycList y φ hφ : List S) : Cycle S).edgeCycle
          have hL : mkCycList y φ hφ = z :: y :: (List.range m).map
              (fun i ↦ (forestStep AZ φ)^[i + 1] y) := by
            simp only [mkCycList, hm, List.range_succ_eq_map, List.map_cons,
              Function.iterate_zero_apply, List.map_map]; rfl
          rw [hL, Cycle.edgeCycle_cons, Cycle.mem_coe_iff]; simp
        exact ((Cycle.hasDirectedEdge_iff_next c.property.1.nodup).mp hed).2
      refine Prod.ext (Subtype.ext hy_next) (Subtype.ext (funext fun u ↦ ?_))
      dsimp only [insertCycleChoice]; split_ifs with hu
      · have huL : u.val ∈ mkCycList y φ hφ := by
          change u.val ∈ ((mkCycList y φ hφ : List S) : Cycle S).toFinset at hu
          rwa [Cycle.coe_toFinset, List.mem_toFinset] at hu
        obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem huL
        have hnext_eq : ((mkCycList y φ hφ : List S) : Cycle S).next
            (Cycle.nodup_coe_iff.mpr hnd) u.val (Cycle.mem_toFinset.mp hu) =
            (mkCycList y φ hφ).next (mkCycList y φ hφ)[j] (List.getElem_mem hj) := by
          change (mkCycList y φ hφ).next u.val huL = _; simp only [hjeq]
        rw [hnext_eq, List.next_getElem (mkCycList y φ hφ) hnd j hj]
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · simp [mkCycList] at hjeq
          exact absurd hjeq.symm (fun h ↦ u.property (h ▸ Finset.mem_insert_self z A))
        · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0.ne'
          have hi : i < hitN y φ hφ := by simpa [mkCycList] using hj
          have hui : (forestStep AZ φ)^[i] y = u.val := by simpa [mkCycList] using hjeq
          have hlen : (mkCycList y φ hφ).length = hitN y φ hφ + 1 := by simp [mkCycList]
          by_cases hi1 : i + 1 < hitN y φ hφ
          · have hmod : (i.succ + 1) % (mkCycList y φ hφ).length = i + 2 := by
              rw [hlen, Nat.mod_eq_of_lt (by omega)]
            simp only [hmod]
            rw [show (mkCycList y φ hφ)[i + 2]'(by rw [hlen]; omega) =
              (forestStep AZ φ)^[i + 1] y by simp [mkCycList],
              Function.iterate_succ_apply', hui, forestStep_of_notMem φ u.property]
          · have hieq : i + 1 = hitN y φ hφ := by omega
            have hmod : (i.succ + 1) % (mkCycList y φ hφ).length = 0 := by
              rw [hlen, show i.succ + 1 = hitN y φ hφ + 1 by omega, Nat.mod_self]
            simp only [hmod]
            have hstep_z : (forestStep AZ φ)^[hitN y φ hφ] y = φ u := by
              rw [← hieq, Function.iterate_succ_apply', hui, forestStep_of_notMem φ u.property]
            exact (show (mkCycList y φ hφ)[0]'(by rw [hlen]; omega) = z from rfl).trans
              (hhit_z.symm.trans hstep_z)
      · rfl
  · rintro (⟨phi', hphi'⟩ | ⟨⟨c, hc, hzc, hdisj⟩, ⟨ψ, hψ⟩⟩)
    · dsimp only [invFun, toFun]
      have hhit : hitV (phi' ⟨z, hz⟩) (invFun (Sum.inl ⟨phi', hphi'⟩)).2.val
          (invFun (Sum.inl ⟨phi', hphi'⟩)).2.property ∈ A := insertInl_hit_mem hz hphi'
      rw [dite_eq_left hhit]; congr 1; ext ⟨u, hu⟩
      dsimp only [insertInlChoice]; split_ifs with huz
      · subst huz; rfl
      · rfl
    · dsimp only [invFun, toFun]
      let y := c.next hc.nodup z hzc
      have hyz : y ≠ z := Cycle.next_ne_self_of_isSimpleCycle hc hzc
      let φ := insertCycleChoice A z c hc.nodup ψ
      have hφ := isForestChoice_insertCycle hc hzc hdisj hψ
      obtain ⟨t, ht, hnd, hcoe⟩ := simpleCycle_rotate_head hc hzc
      have ht_pos : 0 < t.length := List.length_pos_of_ne_nil ht
      have hy_t0 : y = t[0]'ht_pos := by
        have hed : c.hasDirectedEdge z (t[0]'ht_pos) := by
          rw [← hcoe, Cycle.hasDirectedEdge_iff, Cycle.edgeCycle_cons, Cycle.mem_coe_iff]
          cases t with
          | nil => exact absurd rfl ht
          | cons b u => simp
        exact ((Cycle.hasDirectedEdge_iff_next hc.nodup).mp hed).2
      have hiter := cycle_iterate_eq (A := A) hc hdisj ψ ht hnd hcoe
      have hN_eq : hitN y φ hφ = t.length := le_antisymm
        (Nat.find_le (p := fun n ↦ (forestStep AZ φ)^[n] y ∈ AZ) (by
          have h := hiter t.length le_rfl
          change (forestStep AZ φ)^[t.length] (t[0]'ht_pos) = _ at h
          simp only [lt_irrefl, ↓reduceDIte] at h
          rw [hy_t0, h]; exact Finset.mem_insert_self z A))
        (by
          by_contra hlt; push Not at hlt
          have hspec : (forestStep AZ φ)^[hitN y φ hφ] y ∈ AZ := hhitV_mem y φ hφ
          have h := hiter (hitN y φ hφ) hlt.le
          simp only [hlt, ↓reduceDIte] at h
          change (forestStep AZ φ)^[hitN y φ hφ] (t[0]'ht_pos) = t[hitN y φ hφ] at h
          rw [← hy_t0] at h
          have hmem : t[hitN y φ hφ] ∈ AZ := h ▸ hspec
          rcases Finset.mem_insert.mp hmem with hzz | ha
          · exact (List.nodup_cons.mp hnd).1 (hzz ▸ List.getElem_mem hlt)
          · exact (Finset.disjoint_left.mp hdisj) (by
              rw [← hcoe, Cycle.coe_toFinset, List.mem_toFinset]
              exact List.mem_cons_of_mem z (List.getElem_mem hlt)) ha)
      have hhitA : hitV y φ hφ ∉ A := by
        have h := hiter t.length le_rfl
        have hhit_z : hitV y φ hφ = z := by
          change (forestStep (insert z A) (insertCycleChoice A z c hc.nodup ψ))^[hitN y φ hφ] y = z
          rw [hN_eq, hy_t0, h]; simp
        rw [hhit_z]; exact hz
      rw [dite_eq_right hhitA]; congr 1
      have hlist_eq : mkCycList y φ hφ = z :: t := by
        dsimp only [mkCycList]; rw [hN_eq]; congr 1
        refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
        have hi : i < t.length := by simpa using hi1
        have h := hiter i hi.le; simp only [hi, ↓reduceDIte] at h
        rw [List.getElem_map, List.getElem_range, hy_t0]; exact h
      have hc_eq : mkCyc y φ hφ hyz ((Finset.mem_insert.mp (hhitV_mem y φ hφ)).elim id
          (fun h ↦ absurd h hhitA)) = ⟨c, hc, hzc, hdisj⟩ :=
        Subtype.ext (by dsimp [mkCyc]; rw [hlist_eq, hcoe])
      exact sigma_cycle_ext (A := A) (P := fun c ↦ c.IsSimpleCycle ∧ z ∈ c ∧ Disjoint c.toFinset A)
        (Q := fun c ψ ↦ IsForestChoice (c.toFinset ∪ A) ψ) hc_eq fun u _ hu₂ ↦ by
          change insertCycleChoice A z c hc.nodup ψ ⟨u, _⟩ = ψ ⟨u, hu₂⟩
          dsimp only [insertCycleChoice]
          exact dite_eq_right (fun huC ↦ hu₂ (Finset.mem_union_left _ huC))

private lemma insertForestWeight_eq {R : Type*} [CommRing R] (Q : Matrix S S R)
    (A : Finset S) {z : S} (hz : z ∉ A)
    (s : {phi' : {u : S // u ∉ A} → S // IsForestChoice A phi'} ⊕
      (Σ c : {c : Cycle S // c.IsSimpleCycle ∧ z ∈ c ∧ Disjoint c.toFinset A},
        {ψ : {u : S // u ∉ c.val.toFinset ∪ A} → S // IsForestChoice (c.val.toFinset ∪ A) ψ})) :
    Q z ((generalizedForestBijection A z hz).symm s).1.val *
        (∏ u : {u : S // u ∉ insert z A},
          Q u.val (((generalizedForestBijection A z hz).symm s).2.val u)) =
      Sum.elim
        (fun phi' : {phi' : {u : S // u ∉ A} → S // IsForestChoice A phi'} ↦
          ∏ u : {u : S // u ∉ A}, Q u.val (phi'.val u))
        (fun p : (Σ c : {c : Cycle S // c.IsSimpleCycle ∧ z ∈ c ∧ Disjoint c.toFinset A},
            {ψ : {u : S // u ∉ c.val.toFinset ∪ A} → S // IsForestChoice (c.val.toFinset ∪ A) ψ}) ↦
          Q.cycleEdgeProd p.1.val * ∏ u : {u : S // u ∉ p.1.val.toFinset ∪ A}, Q u.val
              (p.2.val u)) s := by
  rcases s with ⟨phi', hphi'⟩ | ⟨⟨c, hc, hzc, hdisj⟩, ⟨ψ, hψ⟩⟩
  · change Q z (phi' ⟨z, hz⟩) * ∏ u : {u : S // u ∉ insert z A},
        Q u.val (phi' ⟨u.val, fun ha ↦ u.property (Finset.mem_insert_of_mem ha)⟩) =
      ∏ u : {u : S // u ∉ A}, Q u.val (phi' u)
    let eSplit : {u : S // u ∉ A} ≃ Unit ⊕ {u : S // u ∉ insert z A} :=
      { toFun := fun u ↦ if hu : u.val = z then Sum.inl () else Sum.inr ⟨u.val, fun hm ↦
          (Finset.mem_insert.mp hm).elim hu u.property⟩
        invFun := fun
          | Sum.inl () => ⟨z, hz⟩
          | Sum.inr u => ⟨u.val, fun ha ↦ u.property (Finset.mem_insert_of_mem ha)⟩
        left_inv := fun u ↦ by by_cases hu : u.val = z <;> simp [hu, Subtype.ext_iff]
        right_inv := fun
          | Sum.inl () => by simp
          | Sum.inr u => by
            have huz : u.val ≠ z := fun h ↦ u.property (by rw [h]; exact Finset.mem_insert_self z A)
            simp [huz] }
    let fS : Unit ⊕ {u : S // u ∉ insert z A} → R :=
      Sum.elim (fun _ : Unit ↦ Q z (phi' ⟨z, hz⟩))
        (fun u : {u : S // u ∉ insert z A} ↦
          Q u.val (phi' ⟨u.val, fun ha ↦ u.property (Finset.mem_insert_of_mem ha)⟩))
    have hsum_prod : ∏ s, fS s = Q z (phi' ⟨z, hz⟩) *
        ∏ u : {u : S // u ∉ insert z A},
          Q u.val (phi' ⟨u.val, fun ha ↦ u.property (Finset.mem_insert_of_mem ha)⟩) := by
      rw [Fintype.prod_sum_type fS]
      have hu : (∏ a : Unit, fS (Sum.inl a)) = Q z (phi' ⟨z, hz⟩) := Fintype.prod_unique _
      rw [hu]; rfl
    rw [← hsum_prod]
    exact Fintype.prod_equiv eSplit.symm fS (fun u ↦ Q u.val (phi' u)) fun s ↦ by
      rcases s with ⟨⟩ | u <;> simp [eSplit, fS]
  · let y := c.next hc.nodup z hzc
    change Q z y * (∏ u : {u : S // u ∉ insert z A},
        Q u.val (insertCycleChoice A z c hc.nodup ψ u)) =
      Q.cycleEdgeProd c * ∏ u : {u : S // u ∉ c.toFinset ∪ A}, Q u.val (ψ u)
    let eSplit : {u : S // u ∉ insert z A} ≃
        {u : S // u ∈ c.toFinset ∧ u ≠ z} ⊕ {u : S // u ∉ c.toFinset ∪ A} :=
      { toFun := fun u ↦ if hu : u.val ∈ c.toFinset then
          Sum.inl ⟨u.val, hu, fun h ↦ u.property (by rw [h]; exact Finset.mem_insert_self z A)⟩
        else Sum.inr ⟨u.val, fun hm ↦ (Finset.mem_union.mp hm).elim hu
          (fun ha ↦ u.property (Finset.mem_insert_of_mem ha))⟩
        invFun := fun
          | Sum.inl u => ⟨u.val, fun hm ↦ (Finset.mem_insert.mp hm).elim u.property.2
              (fun ha ↦ (Finset.disjoint_left.mp hdisj) u.property.1 ha)⟩
          | Sum.inr u => ⟨u.val, fun hm ↦ (Finset.mem_insert.mp hm).elim
              (fun h ↦ u.property (Finset.mem_union_left A (h ▸ Cycle.mem_toFinset.mpr hzc)))
              (fun ha ↦ u.property (Finset.mem_union_right _ ha))⟩
        left_inv := fun u ↦ by by_cases hu : u.val ∈ c.toFinset <;> simp [hu]
        right_inv := fun
          | Sum.inl u => by simp [u.property.1]
          | Sum.inr u => by
            have hnot : u.val ∉ c.toFinset := fun h ↦ u.property (Finset.mem_union_left _ h)
            simp [hnot] }
    have hprod_split : (∏ u : {u : S // u ∉ insert z A},
          Q u.val (insertCycleChoice A z c hc.nodup ψ u)) =
        (∏ u : {u : S // u ∈ c.toFinset ∧ u ≠ z},
            Q u.val (c.next hc.nodup u.val (Cycle.mem_toFinset.mp u.property.1))) *
          (∏ u : {u : S // u ∉ c.toFinset ∪ A}, Q u.val (ψ u)) := by
      calc _ = ∏ s : {u : S // u ∈ c.toFinset ∧ u ≠ z} ⊕ {u : S // u ∉ c.toFinset ∪ A},
          Sum.elim (fun u ↦ Q u.val (c.next hc.nodup u.val (Cycle.mem_toFinset.mp u.property.1)))
            (fun u ↦ Q u.val (ψ u)) s :=
          Fintype.prod_equiv eSplit _ _ fun u ↦ by
            by_cases hu : u.val ∈ c.toFinset
            · dsimp only [eSplit, Equiv.coe_fn_mk, insertCycleChoice]
              rw [dite_eq_left hu, dite_eq_left hu]; rfl
            · dsimp only [eSplit, Equiv.coe_fn_mk, insertCycleChoice]
              rw [dite_eq_right hu, dite_eq_right hu]; rfl
        _ = _ := Fintype.prod_sum_type _
    let eCyc : c.toFinset ≃ Unit ⊕ {u : S // u ∈ c.toFinset ∧ u ≠ z} :=
      { toFun := fun u ↦ if hu : u.val = z then Sum.inl () else Sum.inr ⟨u.val, u.property, hu⟩
        invFun := fun
          | Sum.inl () => ⟨z, Cycle.mem_toFinset.mpr hzc⟩
          | Sum.inr u => ⟨u.val, u.property.1⟩
        left_inv := fun u ↦ by by_cases hu : u.val = z <;> simp [hu, Subtype.ext_iff]
        right_inv := fun
          | Sum.inl () => by simp
          | Sum.inr u => by simp [u.property.2] }
    have hprod_cyc : Q.cycleEdgeProd c =
        Q z y * ∏ u : {u : S // u ∈ c.toFinset ∧ u ≠ z},
            Q u.val (c.next hc.nodup u.val (Cycle.mem_toFinset.mp u.property.1)) := by
      rw [Q.cycleEdgeProd_eq_prod_next hc.nodup]
      calc _ = ∏ s : Unit ⊕ {u : S // u ∈ c.toFinset ∧ u ≠ z},
          Sum.elim (fun _ ↦ Q z y)
            (fun u ↦ Q u.val (c.next hc.nodup u.val (Cycle.mem_toFinset.mp u.property.1))) s :=
          Fintype.prod_equiv eCyc _ _ fun u ↦ by
            by_cases hu : u.val = z
            · subst hu; simp [eCyc, y]
            · simp [eCyc, hu]
        _ = _ := by rw [Fintype.prod_sum_type, Fintype.prod_unique]; rfl
    rw [hprod_split, hprod_cyc]; ring

/-- **Generalized forest-splitting identity**: for any zero-row-sum matrix `Q` over a commutative
ring `R`, subset `A : Finset S`, and vertex `z ∉ A`,
`Q.departureSum z * (-1) ^ (|S| - |insert z A|) * Q.complPrincipalMinor (insert z A)` splits into
the `A`-complement minor (if `A.Nonempty`) plus the sum over all simple cycles containing `z` and
disjoint from `A`. -/
theorem departureSum_mul_complPrincipalMinor_insert {R : Type*} [CommRing R]
    {Q : Matrix S S R} (hrow : ∀ i : S, ∑ j : S, Q i j = 0) (A : Finset S) {z : S} (hz : z ∉ A) :
    Q.departureSum z * ((-1 : R) ^ (Fintype.card S - (insert z A).card) *
        Q.complPrincipalMinor (insert z A)) =
      (if _ : A.Nonempty then (-1 : R) ^ (Fintype.card S - A.card) * Q.complPrincipalMinor A
        else 0) +
        ∑ c : {c : Cycle S // c.IsSimpleCycle},
          if z ∈ c.val ∧ Disjoint c.val.toFinset A then
            Q.cycleEdgeProd c.val * ((-1 : R) ^ (Fintype.card S - (c.val.toFinset ∪ A).card) *
              Q.complPrincipalMinor (c.val.toFinset ∪ A))
          else 0 := by
  classical
  let instFC : Fintype {c : Cycle S // c.IsSimpleCycle ∧ z ∈ c ∧ Disjoint c.toFinset A} :=
    Fintype.ofEquiv {c : {c : Cycle S // c.IsSimpleCycle} // z ∈ c.val ∧ Disjoint c.val.toFinset A}
      ⟨fun c ↦ ⟨c.val.val, c.val.property, c.property.1, c.property.2⟩, fun c ↦ ⟨⟨c.val,
          c.property.1⟩, c.property.2.1, c.property.2.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsum_y : Q.departureSum z = ∑ y : {y : S // y ≠ z}, Q z y.val := by
    rw [departureSum_def]
    exact Finset.sum_subtype (p := fun y : S ↦ y ≠ z) (Finset.univ.erase z)
      (fun _ ↦ by simp) (fun y ↦ Q z y)
  have hsum_phi : (-1 : R) ^ (Fintype.card S - (insert z A).card) *
      Q.complPrincipalMinor (insert z A) =
      ∑ φ : {φ : {u : S // u ∉ insert z A} → S // IsForestChoice (insert z A) φ},
        ∏ u : {u : S // u ∉ insert z A}, Q u.val (φ.val u) := by
    rw [neg_one_pow_mul_complPrincipalMinor_eq_sum_isForestChoice hrow (Finset.insert_nonempty z A),
      Finset.sum_subtype (p := IsForestChoice (insert z A)) _ (fun _ ↦ by simp)
        (fun φ ↦ ∏ u : {u : S // u ∉ insert z A}, Q u.val (φ u))]
  have hLHS : Q.departureSum z * ((-1 : R) ^ (Fintype.card S - (insert z A).card) *
      Q.complPrincipalMinor (insert z A)) =
      ∑ p : {y : S // y ≠ z} ×
          {φ : {u : S // u ∉ insert z A} → S // IsForestChoice (insert z A) φ},
        Q z p.1.val * ∏ u : {u : S // u ∉ insert z A}, Q u.val (p.2.val u) := by
    rw [hsum_y, hsum_phi, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  have hTerm1 : (if _ : A.Nonempty then (-1 : R) ^ (Fintype.card S - A.card) *
      Q.complPrincipalMinor A else 0) =
      ∑ phi' : {phi' : {u : S // u ∉ A} → S // IsForestChoice A phi'},
        ∏ u : {u : S // u ∉ A}, Q u.val (phi'.val u) := by
    by_cases hA : A.Nonempty
    · rw [dite_eq_left hA, neg_one_pow_mul_complPrincipalMinor_eq_sum_isForestChoice hrow hA,
        Finset.sum_subtype (p := IsForestChoice A) _ (fun _ ↦ by simp)
          (fun phi' ↦ ∏ u : {u : S // u ∉ A}, Q u.val (phi' u))]
    · rw [dite_eq_right hA]
      have hEmpty : IsEmpty {phi' : {u : S // u ∉ A} → S // IsForestChoice A phi'} :=
        ⟨fun ⟨phi', hphi'⟩ ↦ by
          obtain ⟨h, hh, _⟩ := hphi'.2 ⟨z, hz⟩
          exact absurd (Finset.not_nonempty_iff_eq_empty.mp hA ▸ hh) (Finset.notMem_empty h)⟩
      simp
  have hTerm2 : (∑ c : {c : Cycle S // c.IsSimpleCycle},
        if z ∈ c.val ∧ Disjoint c.val.toFinset A then
          Q.cycleEdgeProd c.val * ((-1 : R) ^ (Fintype.card S - (c.val.toFinset ∪ A).card) *
            Q.complPrincipalMinor (c.val.toFinset ∪ A))
        else 0) =
      ∑ p : (Σ c : {c : Cycle S // c.IsSimpleCycle ∧ z ∈ c ∧ Disjoint c.toFinset A},
          {ψ : {u : S // u ∉ c.val.toFinset ∪ A} → S // IsForestChoice (c.val.toFinset ∪ A) ψ}),
        Q.cycleEdgeProd p.1.val * ∏ u : {u : S // u ∉ p.1.val.toFinset ∪ A}, Q u.val
            (p.2.val u) := by
    rw [← Finset.sum_filter, Fintype.sum_sigma]
    have hbij : (∑ c ∈ Finset.univ.filter (fun c : {c : Cycle S // c.IsSimpleCycle} ↦
            z ∈ c.val ∧ Disjoint c.val.toFinset A),
          Q.cycleEdgeProd c.val * ((-1 : R) ^ (Fintype.card S - (c.val.toFinset ∪ A).card) *
            Q.complPrincipalMinor (c.val.toFinset ∪ A))) =
        ∑ c : {c : Cycle S // c.IsSimpleCycle ∧ z ∈ c ∧ Disjoint c.toFinset A},
          Q.cycleEdgeProd c.val * ((-1 : R) ^ (Fintype.card S - (c.val.toFinset ∪ A).card) *
            Q.complPrincipalMinor (c.val.toFinset ∪ A)) :=
      Finset.sum_bij (fun c hc ↦ ⟨c.val, c.property, (Finset.mem_filter.mp hc).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ heq ↦ Subtype.ext (congrArg (fun x :
          {c : Cycle S // c.IsSimpleCycle ∧ z ∈ c ∧ Disjoint c.toFinset A} ↦ x.val) heq))
        (fun c _ ↦ ⟨⟨c.val, c.property.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            c.property.2⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hbij]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hcA : (c.val.toFinset ∪ A).Nonempty :=
      ⟨z, Finset.mem_union_left A (Cycle.mem_toFinset.mpr c.property.2.1)⟩
    rw [neg_one_pow_mul_complPrincipalMinor_eq_sum_isForestChoice hrow hcA, Finset.mul_sum,
      Finset.sum_subtype (p := IsForestChoice (c.val.toFinset ∪ A)) _ (fun _ ↦ by simp)
        (fun ψ ↦ Q.cycleEdgeProd c.val * ∏ u : {u : S // u ∉ c.val.toFinset ∪ A}, Q u.val (ψ u))]
  rw [hLHS, hTerm1, hTerm2]
  let fInl : {phi' : {u : S // u ∉ A} → S // IsForestChoice A phi'} → R :=
    fun phi' ↦ ∏ u : {u : S // u ∉ A}, Q u.val (phi'.val u)
  let fInr : (Σ c : {c : Cycle S // c.IsSimpleCycle ∧ z ∈ c ∧ Disjoint c.toFinset A},
      {ψ : {u : S // u ∉ c.val.toFinset ∪ A} → S // IsForestChoice (c.val.toFinset ∪ A) ψ}) → R :=
    fun p ↦ Q.cycleEdgeProd p.1.val * ∏ u : {u : S // u ∉ p.1.val.toFinset ∪ A}, Q u.val (p.2.val u)
  let gDom : ({y : S // y ≠ z} ×
      {φ : {u : S // u ∉ insert z A} → S // IsForestChoice (insert z A) φ}) → R :=
    fun p ↦ Q z p.1.val * ∏ u : {u : S // u ∉ insert z A}, Q u.val (p.2.val u)
  have hsum_elim : (∑ phi', fInl phi') + (∑ p, fInr p) = ∑ s, Sum.elim fInl fInr s :=
    (Fintype.sum_sum_type (Sum.elim fInl fInr)).symm
  change ∑ p, gDom p = (∑ phi', fInl phi') + ∑ p, fInr p
  rw [hsum_elim]
  exact (Fintype.sum_equiv (generalizedForestBijection A z hz).symm (Sum.elim fInl fInr) gDom
    fun s ↦ (insertForestWeight_eq Q A hz s).symm).symm

end ForestInsertSplitting

section ForestPrefixSplitting
variable {S : Type*} [Fintype S] [DecidableEq S]

private noncomputable def forestPrefixBijection (H : Finset S) (z₀ : S) (hz₀ : z₀ ∉ H) :
    {φ : {u : S // u ∉ H} → S // IsForestChoice H φ} ≃
      (Σ py : {p : SimplePath S // p.head = z₀ ∧ Disjoint p.toFinset H} × H,
        {ψ : {u : S // u ∉ H ∪ py.1.val.toFinset} → S //
          IsForestChoice (H ∪ py.1.val.toFinset) ψ}) := by
  let hitN := fun φ hφ ↦ Nat.find (forestReaches H φ hφ z₀)
  have hN_pos : ∀ φ hφ, 0 < hitN φ hφ := fun φ hφ ↦ by
    by_contra h0; have hn0 : hitN φ hφ = 0 := by omega
    have hspec := Nat.find_spec (forestReaches H φ hφ z₀)
    dsimp only [hitN] at hn0; rw [hn0, Function.iterate_zero_apply] at hspec; exact hz₀ hspec
  have hlt_notMem : ∀ φ hφ i, i < hitN φ hφ → (forestStep H φ)^[i] z₀ ∉ H :=
    fun φ hφ i hi ↦ Nat.find_min (forestReaches H φ hφ z₀) hi
  let mkList := fun φ hφ ↦ (List.range (hitN φ hφ)).map (fun i ↦ (forestStep H φ)^[i] z₀)
  have hmk_ne : ∀ φ hφ, mkList φ hφ ≠ [] := fun φ hφ ↦
    List.ne_nil_of_length_pos (by simp [mkList, hN_pos φ hφ])
  have hmk_nd : ∀ φ hφ, (mkList φ hφ).Nodup := fun φ hφ ↦
    forestTrace_nodup (hitN φ hφ) z₀ (Nat.find_spec (forestReaches H φ hφ z₀)) (hlt_notMem φ hφ)
  let mkPath : ∀ φ hφ, {p : SimplePath S // p.head = z₀ ∧ Disjoint p.toFinset H} := fun φ hφ ↦
    ⟨⟨mkList φ hφ, hmk_ne φ hφ, hmk_nd φ hφ⟩, by
      rw [SimplePath.head_def, List.head_eq_getElem]; simp [mkList], by
      rw [Finset.disjoint_left]; intro u hu huH
      rw [SimplePath.mem_toFinset] at hu; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu
      exact hlt_notMem φ hφ i (List.mem_range.mp hi) huH⟩
  let Codom := (Σ py : {p : SimplePath S // p.head = z₀ ∧ Disjoint p.toFinset H} × H,
    {ψ : {u : S // u ∉ H ∪ py.1.val.toFinset} → S // IsForestChoice (H ∪ py.1.val.toFinset) ψ})
  let toFun : {φ : {u : S // u ∉ H} → S // IsForestChoice H φ} → Codom := fun ⟨φ, hφ⟩ ↦
    let p := mkPath φ hφ
    let y : H := ⟨(forestStep H φ)^[hitN φ hφ] z₀, Nat.find_spec (forestReaches H φ hφ z₀)⟩
    ⟨(p, y), ⟨fun u ↦ φ ⟨u.val, fun hu ↦ u.property (Finset.mem_union_left _ hu)⟩, by
      rw [isForestChoice_iff_exists_iterate]; refine ⟨fun u ↦ hφ.1 _, fun u ↦ ?_⟩
      obtain ⟨n, hn⟩ := ((isForestChoice_iff_exists_iterate H φ).mp hφ).2
        ⟨u.val, fun hu ↦ u.property (Finset.mem_union_left _ hu)⟩
      exact iterate_mem_of_eqOn_set Finset.subset_union_left (fun w hw ↦ by
        rw [forestStep_of_notMem _ (fun h ↦ hw (Finset.mem_union_left _ h)),
          forestStep_of_notMem _ hw]) hn⟩⟩
  let invFun : Codom → {φ : {u : S // u ∉ H} → S // IsForestChoice H φ}
    | ⟨⟨⟨p, _, hpH⟩, y⟩, ⟨ψ, hψ⟩⟩ =>
      ⟨forestPrefixChoice H p y ψ, isForestChoice_forestPrefixChoice hpH y hψ⟩
  refine { toFun := toFun, invFun := invFun, left_inv := ?_, right_inv := ?_ }
  · rintro ⟨φ, hφ⟩; dsimp only [toFun, invFun]; ext ⟨u, hu⟩
    dsimp only [forestPrefixChoice]; split_ifs with huP hlast
    · have hlen : 0 < (mkList φ hφ).length := (mkPath φ hφ).val.length_pos
      have hsub_lt : (mkList φ hφ).length - 1 < (mkList φ hφ).length :=
        Nat.sub_lt hlen Nat.one_pos
      have hget : (mkList φ hφ)[(mkList φ hφ).length - 1]'hsub_lt = u := by
        rw [← List.getLast_eq_getElem (mkPath φ hφ).val.nonempty]; exact hlast.symm
      have hval : (mkList φ hφ)[(mkList φ hφ).length - 1]'hsub_lt =
          (forestStep H φ)^[hitN φ hφ - 1] z₀ := by
        rw [List.getElem_map, List.getElem_range]; congr 1; simp [mkList]
      have hu_eq : u = (forestStep H φ)^[hitN φ hφ - 1] z₀ := hget.symm.trans hval
      have hnotH : (forestStep H φ)^[hitN φ hφ - 1] z₀ ∉ H :=
        hlt_notMem φ hφ (hitN φ hφ - 1) (Nat.sub_lt (hN_pos φ hφ) Nat.one_pos)
      calc (forestStep H φ)^[hitN φ hφ] z₀
          = forestStep H φ ((forestStep H φ)^[hitN φ hφ - 1] z₀) := by
              conv_lhs => rw [show hitN φ hφ = (hitN φ hφ - 1) + 1 by have := hN_pos φ hφ; omega,
                Function.iterate_succ_apply']
        _ = φ ⟨u, hu⟩ := by rw [forestStep_of_notMem φ hnotH]; congr 1; exact Subtype.ext hu_eq.symm
    · have huL : u ∈ mkList φ hφ := SimplePath.mem_toFinset.mp huP
      obtain ⟨i, hi, hieq⟩ := List.mem_map.mp huL; rw [List.mem_range] at hi
      have hidx : (mkList φ hφ).idxOf u = i := by
        have hlen : i < (mkList φ hφ).length := by simp [mkList, hi]
        have hget : (mkList φ hφ)[i]'hlen = u := by
          rw [List.getElem_map, List.getElem_range]; exact hieq
        rw [← hget]; exact List.Nodup.idxOf_getElem (hmk_nd φ hφ) i hlen
      have hlen_gt : (mkList φ hφ).idxOf u + 1 < (mkList φ hφ).length :=
        (SimplePath.idxOf_add_one_lt_iff_ne_last huL).mpr hlast
      have hnext_val : (mkList φ hφ)[(mkList φ hφ).idxOf u + 1]'hlen_gt =
          (forestStep H φ)^[i + 1] z₀ := by
        rw [List.getElem_map, List.getElem_range, hidx]
      have hnotH : (forestStep H φ)^[i] z₀ ∉ H := hlt_notMem φ hφ i hi
      rw [hnext_val, Function.iterate_succ_apply', forestStep_of_notMem φ hnotH]
      congr 1; exact Subtype.ext hieq
    · rfl
  · rintro ⟨⟨⟨p, hp_head, hpH⟩, y⟩, ⟨ψ, hψ⟩⟩; dsimp only [invFun, toFun]
    let φ := forestPrefixChoice H p y ψ
    have hφ := isForestChoice_forestPrefixChoice hpH y hψ
    have hiter := forestPrefix_list_iterate hpH y ψ
    have hN_eq : hitN φ hφ = p.vertices.length := le_antisymm
      (Nat.find_le (p := fun n ↦ (forestStep H φ)^[n] z₀ ∈ H) (by
        have h := hiter p.vertices.length le_rfl
        change (forestStep H φ)^[p.vertices.length] p.head = _ at h
        simp only [lt_irrefl, ↓reduceDIte] at h
        rw [← hp_head, h]; exact y.property))
      (by
        by_contra hlt; push Not at hlt
        have hspec := Nat.find_spec (forestReaches H φ hφ z₀)
        have h := hiter (hitN φ hφ) hlt.le; simp only [hlt, ↓reduceDIte] at h
        change (forestStep H φ)^[hitN φ hφ] p.head = p.vertices[hitN φ hφ] at h
        rw [hp_head] at h; rw [h] at hspec
        exact (Finset.disjoint_left.mp hpH) (SimplePath.mem_toFinset.mpr (List.getElem_mem hlt))
          hspec)
    have hlist_eq : mkList φ hφ = p.vertices := by
      dsimp only [mkList]; rw [hN_eq]
      refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
      have hi : i < p.vertices.length := by simpa using hi1
      have h := hiter i hi.le; simp only [hi, ↓reduceDIte] at h
      rw [List.getElem_map, List.getElem_range, ← hp_head]; exact h
    have hp_eq : mkPath φ hφ = ⟨p, hp_head, hpH⟩ :=
      Subtype.ext (SimplePath.ext hlist_eq)
    have hy_eq : (⟨(forestStep H φ)^[hitN φ hφ] z₀,
        Nat.find_spec (forestReaches H φ hφ z₀)⟩ : H) = y := by
      ext; have h := hiter p.vertices.length le_rfl
      change (forestStep H φ)^[hitN φ hφ] z₀ = y.val
      rw [hN_eq, ← hp_head, h]; simp
    exact sigma_prefix_ext (H := H) (P := fun p ↦ p.head = z₀ ∧ Disjoint p.toFinset H)
      (Q := fun py ψ ↦ IsForestChoice (H ∪ py.1.val.toFinset) ψ)
      (Prod.ext hp_eq hy_eq) fun u _ hu₂ ↦ by
        change forestPrefixChoice H p y ψ ⟨u, _⟩ = ψ ⟨u, hu₂⟩
        dsimp only [forestPrefixChoice]
        exact dite_eq_right (fun h ↦ hu₂ (Finset.mem_union_right _ h))

private lemma prefixForestWeight_eq {R : Type*} [CommRing R] (Q : Matrix S S R)
    (H : Finset S) {z₀ : S} (hz₀ : z₀ ∉ H)
    (s : Σ py : {p : SimplePath S // p.head = z₀ ∧ Disjoint p.toFinset H} × H,
      {ψ : {u : S // u ∉ H ∪ py.1.val.toFinset} → S // IsForestChoice (H ∪ py.1.val.toFinset) ψ}) :
    (∏ u : {u : S // u ∉ H}, Q u.val (((forestPrefixBijection H z₀ hz₀).symm s).val u)) =
      (Q.pathEdgeProd s.1.1.val.vertices * Q s.1.1.val.last s.1.2.val) *
        ∏ u : {u : S // u ∉ H ∪ s.1.1.val.toFinset}, Q u.val (s.2.val u) := by
  rcases s with ⟨⟨⟨p, hp_head, hpH⟩, y⟩, ⟨ψ, hψ⟩⟩
  change (∏ u : {u : S // u ∉ H}, Q u.val (forestPrefixChoice H p y ψ u)) =
    (Q.pathEdgeProd p.vertices * Q p.last y.val) *
      ∏ u : {u : S // u ∉ H ∪ p.toFinset}, Q u.val (ψ u)
  let eSplit : {u : S // u ∉ H} ≃ p.toFinset ⊕ {u : S // u ∉ H ∪ p.toFinset} :=
    { toFun := fun u ↦ if hu : u.val ∈ p.toFinset then Sum.inl ⟨u.val, hu⟩
        else Sum.inr ⟨u.val, fun hm ↦ (Finset.mem_union.mp hm).elim u.property hu⟩
      invFun := fun
        | Sum.inl u => ⟨u.val, (Finset.disjoint_left.mp hpH) u.property⟩
        | Sum.inr u => ⟨u.val, fun h ↦ u.property (Finset.mem_union_left _ h)⟩
      left_inv := fun u ↦ by by_cases hu : u.val ∈ p.toFinset <;> simp [hu]
      right_inv := fun
        | Sum.inl u => by simp [u.property]
        | Sum.inr u => by
          have hnot : u.val ∉ p.toFinset := fun h ↦ u.property (Finset.mem_union_right _ h)
          simp [hnot] }
  have hprod_split : (∏ u : {u : S // u ∉ H}, Q u.val (forestPrefixChoice H p y ψ u)) =
      (∏ u : p.toFinset, Q u.val (if hlast : u.val = p.last then y.val
        else p.vertices[p.vertices.idxOf u.val + 1]'(
          (SimplePath.idxOf_add_one_lt_iff_ne_last
              (SimplePath.mem_toFinset.mp u.property)).mpr hlast))) *
        (∏ u : {u : S // u ∉ H ∪ p.toFinset}, Q u.val (ψ u)) := by
    calc _ = ∏ s : p.toFinset ⊕ {u : S // u ∉ H ∪ p.toFinset},
        Sum.elim (fun u : p.toFinset ↦ Q u.val (if hlast : u.val = p.last then y.val
          else p.vertices[p.vertices.idxOf u.val + 1]'(
            (SimplePath.idxOf_add_one_lt_iff_ne_last
                (SimplePath.mem_toFinset.mp u.property)).mpr hlast)))
          (fun u ↦ Q u.val (ψ u)) s :=
        Fintype.prod_equiv eSplit _ _ fun u ↦ by
          by_cases hu : u.val ∈ p.toFinset
          · dsimp only [eSplit, Equiv.coe_fn_mk, forestPrefixChoice]
            rw [dite_eq_left hu, dite_eq_left hu]; rfl
          · dsimp only [eSplit, Equiv.coe_fn_mk, forestPrefixChoice]
            rw [dite_eq_right hu, dite_eq_right hu]; rfl
      _ = _ := Fintype.prod_sum_type _
  have hprod_path : (∏ u : p.toFinset, Q u.val (if hlast : u.val = p.last then y.val
      else p.vertices[p.vertices.idxOf u.val + 1]'(
        (SimplePath.idxOf_add_one_lt_iff_ne_last
            (SimplePath.mem_toFinset.mp u.property)).mpr hlast))) =
      Q.pathEdgeProd p.vertices * Q p.last y.val := by
    let ePath : Fin p.vertices.length ≃ p.toFinset :=
      { toFun := fun i ↦ ⟨p.vertices[i.val], SimplePath.mem_toFinset.mpr (List.getElem_mem i.isLt)⟩
        invFun := fun u ↦ ⟨p.vertices.idxOf u.val,
          List.idxOf_lt_length_of_mem (SimplePath.mem_toFinset.mp u.property)⟩
        left_inv := fun i ↦ Fin.ext (List.Nodup.idxOf_getElem p.nodup i.val i.isLt)
        right_inv := fun u ↦ Subtype.ext (List.getElem_idxOf
          (List.idxOf_lt_length_of_mem (SimplePath.mem_toFinset.mp u.property))) }
    have hPathEq : (∏ i : Fin p.vertices.length,
          if _ : i.val + 1 < p.vertices.length then Q p.vertices[i.val] p.vertices[i.val + 1]
          else Q p.vertices[i.val] y.val) =
        ∏ u : p.toFinset, Q u.val (if hlast : u.val = p.last then y.val
          else p.vertices[p.vertices.idxOf u.val + 1]'(
            (SimplePath.idxOf_add_one_lt_iff_ne_last
              (SimplePath.mem_toFinset.mp u.property)).mpr hlast)) :=
      Fintype.prod_equiv ePath _ _ fun i ↦ by
        dsimp only [ePath, Equiv.coe_fn_mk]
        by_cases hlast : p.vertices[i.val] = p.last
        · have hi_eq : i.val = p.vertices.length - 1 := by
            rw [SimplePath.last_def, List.getLast_eq_getElem] at hlast
            exact p.nodup.getElem_inj_iff.mp hlast
          rw [dite_eq_right (by omega), dite_eq_left hlast]
        · have hi_lt : i.val + 1 < p.vertices.length := by
            rw [← List.Nodup.idxOf_getElem p.nodup i.val i.isLt]
            exact (SimplePath.idxOf_add_one_lt_iff_ne_last (List.getElem_mem i.isLt)).mpr hlast
          rw [dite_eq_left hi_lt, dite_eq_right hlast]
          congr 2; rw [List.Nodup.idxOf_getElem p.nodup i.val i.isLt]
    rw [← hPathEq]
    suffices key : ∀ (l : List S) (hl : l ≠ []),
        (∏ i : Fin l.length, if _ : i.val + 1 < l.length then Q l[i.val] l[i.val + 1]
          else Q l[i.val] y.val) = Q.pathEdgeProd l * Q (l.getLast hl) y.val by
      simpa [SimplePath.last_def] using key p.vertices p.nonempty
    intro l; induction l with
    | nil => intro hl; exact absurd rfl hl
    | cons a t ih =>
      intro _; cases t with
      | nil => simp
      | cons b u =>
        have hne : b :: u ≠ [] := List.cons_ne_nil b u
        let stepF : Fin (b :: u).length.succ → R := fun i ↦
          if _ : i.val +
              1 < (a :: b :: u).length then Q (a :: b :: u)[i.val] (a :: b :: u)[i.val + 1]
          else Q (a :: b :: u)[i.val] y.val
        change (∏ i, stepF i) = Q.pathEdgeProd (a :: b :: u) * Q ((a :: b :: u).getLast _) y.val
        rw [Fin.prod_univ_succ stepF, pathEdgeProd_cons_cons]
        have h0 : stepF 0 = Q a b := by simp [stepF]
        have htail : (∏ i : Fin (b :: u).length, stepF i.succ) =
            ∏ i : Fin (b :: u).length, if _ : i.val + 1 < (b :: u).length then
            Q (b :: u)[i.val] (b :: u)[i.val + 1] else Q (b :: u)[i.val] y.val := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          dsimp only [stepF, Fin.val_succ]
          by_cases h : i.val + 1 < (b :: u).length
          · have h' : i.val + 1 + 1 < (a :: b :: u).length := by simpa using Nat.succ_lt_succ h
            rw [dite_eq_left h', dite_eq_left h]; rfl
          · have h' : ¬ i.val + 1 + 1 < (a :: b :: u).length :=
              fun hc ↦ h (Nat.lt_of_succ_lt_succ hc)
            rw [dite_eq_right h', dite_eq_right h]; rfl
        rw [h0, htail, ih hne]
        have hlast : (a :: b :: u).getLast (List.cons_ne_nil a _) = (b :: u).getLast hne := rfl
        rw [hlast]; ring
  rw [hprod_split, hprod_path]

/-- **Forest-prefix splitting identity**: for any zero-row-sum matrix `Q` over a commutative ring
`R`, nonempty subset `H : Finset S`, and external vertex `z₀ ∉ H`, summing
`(Q.pathEdgeProd p.vertices * Q p.last y) * (-1) ^ (|S| - |H ∪ p.toFinset|) *
Q.complPrincipalMinor (H ∪ p.toFinset)` over all simple paths `p` starting at `z₀` disjoint from
`H` and terminal entries `y ∈ H` equals `(-1) ^ (|S| - |H|) * Q.complPrincipalMinor H`. -/
theorem sum_simplePathPrefix_mul_complPrincipalMinor {R : Type*} [CommRing R]
    {Q : Matrix S S R} (hrow : ∀ i : S, ∑ j : S, Q i j = 0) {H : Finset S} (hH : H.Nonempty)
    {z₀ : S} (hz₀ : z₀ ∉ H) :
    ∑ p : {p : SimplePath S // p.head = z₀ ∧ Disjoint p.toFinset H},
      ∑ y : H, (Q.pathEdgeProd p.val.vertices * Q p.val.last y.val) *
        ((-1 : R) ^ (Fintype.card S - (H ∪ p.val.toFinset).card) *
          Q.complPrincipalMinor (H ∪ p.val.toFinset)) =
      (-1 : R) ^ (Fintype.card S - H.card) * Q.complPrincipalMinor H := by
  classical
  let fDom : {φ : {u : S // u ∉ H} → S // IsForestChoice H φ} → R :=
    fun φ ↦ ∏ u : {u : S // u ∉ H}, Q u.val (φ.val u)
  let gCod : (Σ py : {p : SimplePath S // p.head = z₀ ∧ Disjoint p.toFinset H} × H,
      {ψ : {u : S // u ∉ H ∪ py.1.val.toFinset} →
          S // IsForestChoice (H ∪ py.1.val.toFinset) ψ}) → R :=
    fun p ↦ (Q.pathEdgeProd p.1.1.val.vertices * Q p.1.1.val.last p.1.2.val) *
      ∏ u : {u : S // u ∉ H ∪ p.1.1.val.toFinset}, Q u.val (p.2.val u)
  have hLHS_sum : (-1 : R) ^ (Fintype.card S - H.card) * Q.complPrincipalMinor H = ∑ φ, fDom φ := by
    rw [neg_one_pow_mul_complPrincipalMinor_eq_sum_isForestChoice hrow hH,
      Finset.sum_subtype (p := IsForestChoice H) _ (fun _ ↦ by simp)
        (fun φ ↦ ∏ u : {u : S // u ∉ H}, Q u.val (φ u))]
  rw [hLHS_sum]
  have hRHS : (∑ p : {p : SimplePath S // p.head = z₀ ∧ Disjoint p.toFinset H},
      ∑ y : H, (Q.pathEdgeProd p.val.vertices * Q p.val.last y.val) *
        ((-1 : R) ^ (Fintype.card S - (H ∪ p.val.toFinset).card) *
          Q.complPrincipalMinor (H ∪ p.val.toFinset))) = ∑ p, gCod p := by
    rw [Fintype.sum_sigma, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    have hHp : (H ∪ p.val.toFinset).Nonempty := hH.mono Finset.subset_union_left
    rw [neg_one_pow_mul_complPrincipalMinor_eq_sum_isForestChoice hrow hHp, Finset.mul_sum,
      Finset.sum_subtype (p := IsForestChoice (H ∪ p.val.toFinset)) _ (fun _ ↦ by simp)
        (fun ψ ↦ (Q.pathEdgeProd p.val.vertices * Q p.val.last y.val) *
          ∏ u : {u : S // u ∉ H ∪ p.val.toFinset}, Q u.val (ψ u))]
  rw [hRHS]
  exact Fintype.sum_equiv (forestPrefixBijection H z₀ hz₀).symm gCod fDom
    fun s ↦ (prefixForestWeight_eq Q H hz₀ s).symm

end ForestPrefixSplitting
end Matrix
