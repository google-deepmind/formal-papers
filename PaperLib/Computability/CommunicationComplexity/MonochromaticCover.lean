module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ENat.Lattice
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Monochromatic Rectangle Covers and Sign-Matrix Distinct Rows

A combinatorial rectangle `A ×ˢ B` is monochromatic for `f : X → Y → Z` when `f` is constant on
`A ×ˢ B`. The minimum monochromatic rectangle cover number `monochromaticCoverNumber f` counts the
fewest monochromatic rectangles needed to cover `X × Y` (allowing overlaps), proved here under
standard Lean axioms together with its exact relationship to nondeterministic `0`- and `1`-cover
numbers, protocol leaf partitions, rectangle averaging, and the `2 ^ rank` upper bound on distinct
rows and columns of `±1` sign matrices over fields.

## Main definitions

* `PaperLib.Communication.IsMonochromaticRectangle`: `f` is constant on `A ×ˢ B`.
* `PaperLib.Communication.IsMonochromaticCover`: a family of monochromatic rectangles covering all
  of `X × Y`.
* `PaperLib.Communication.monochromaticCoverNumber`: minimum number of monochromatic rectangles
  covering `X × Y`, valued in `ℕ∞`.

## Main results

* `PaperLib.Communication.monochromaticCoverNumber_bool_eq_add`: for Boolean `f`, the monochromatic
  cover number equals `C⁰(f) + C¹(f)`.
* `PaperLib.Communication.monochromaticCoverNumber_le_tilingNumber`: every monochromatic tiling
  gives a monochromatic cover of no greater size.
* `PaperLib.Communication.logb_monochromaticCoverNumber_le_ecomplexityFun`: `log₂ C(f) ≤ D(f)` on
  finite domains.
* `PaperLib.Communication.exists_monochromaticRectangle_card_ge`: by averaging, some monochromatic
  rectangle in an optimal cover has cardinality at least `|X| · |Y| / C(f)`.
* `PaperLib.Communication.card_image_signMatrix_le_two_pow_rank` and
  `PaperLib.Communication.card_rows_le_two_pow_rank_signMatrix`: a `±1` sign matrix of rank `r` over
  a field has at most `2 ^ r` distinct rows (and symmetrically at most `2 ^ r` distinct columns).

## References

* E. Kushilevitz and N. Nisan, *Communication Complexity*, Cambridge University Press, 1997,
  Chapter 2, Definition 2.1 and Proposition 2.2.
* A. Rao and A. Yehudayoff, *Communication Complexity: and Applications*, Cambridge University
  Press, 2020, Chapter 1, `doi:10.1017/9781108671644`.
-/

public section

namespace PaperLib.Communication.MonochromaticCover

open Finset

section DetachedCarriers

variable {X Y Z : Type*}

/-- Deterministic two-party binary communication protocol tree. -/
inductive Protocol (X Y Z : Type*) where
  /-- Leaf outputting `z : Z`. -/
  | output (z : Z) : Protocol X Y Z
  /-- Alice sends a bit and branches. -/
  | alice (send : X → Bool) (p₀ p₁ : Protocol X Y Z) : Protocol X Y Z
  /-- Bob sends a bit and branches. -/
  | bob (send : Y → Bool) (p₀ p₁ : Protocol X Y Z) : Protocol X Y Z

namespace Protocol

/-- Output computed by `p` on `(x, y)`. -/
@[expose]
def run : Protocol X Y Z → X → Y → Z
  | .output z, _, _ => z
  | .alice send p₀ p₁, x, y => if send x then p₁.run x y else p₀.run x y
  | .bob send p₀ p₁, x, y => if send y then p₁.run x y else p₀.run x y

/-- Worst-case communication depth of `p`. -/
@[expose]
def depth : Protocol X Y Z → ℕ
  | .output _ => 0
  | .alice _ p₀ p₁ => max p₀.depth p₁.depth + 1
  | .bob _ p₀ p₁ => max p₀.depth p₁.depth + 1

/-- Number of leaves of `p`. -/
@[expose]
def leafCount : Protocol X Y Z → ℕ
  | .output _ => 1
  | .alice _ p₀ p₁ => p₀.leafCount + p₁.leafCount
  | .bob _ p₀ p₁ => p₀.leafCount + p₁.leafCount

private theorem leafCount_le_two_pow_depth : ∀ p : Protocol X Y Z, p.leafCount ≤ 2 ^ p.depth
  | .output _ => by simp [leafCount, depth]
  | .alice _ p₀ p₁ => by
    have h0 := p₀.leafCount_le_two_pow_depth
    have h1 := p₁.leafCount_le_two_pow_depth
    have hm0 : 2 ^ p₀.depth ≤ 2 ^ max p₀.depth p₁.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have hm1 : 2 ^ p₁.depth ≤ 2 ^ max p₀.depth p₁.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    simp only [leafCount, depth, pow_succ]
    omega
  | .bob _ p₀ p₁ => by
    have h0 := p₀.leafCount_le_two_pow_depth
    have h1 := p₁.leafCount_le_two_pow_depth
    have hm0 : 2 ^ p₀.depth ≤ 2 ^ max p₀.depth p₁.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have hm1 : 2 ^ p₁.depth ≤ 2 ^ max p₀.depth p₁.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    simp only [leafCount, depth, pow_succ]
    omega

/-- Deterministic communication complexity `D(f)` in `ℕ∞`. -/
@[expose]
noncomputable def ecomplexityFun (f : X → Y → Z) : ℕ∞ :=
  ⨅ (p : Protocol X Y Z) (_ : p.run = f), (p.depth : ℕ∞)

private theorem ecomplexityFun_le_iff {f : X → Y → Z} {k : ℕ} :
    ecomplexityFun f ≤ (k : ℕ∞) ↔ ∃ p : Protocol X Y Z, p.run = f ∧ p.depth ≤ k := by
  constructor
  · intro h
    by_contra hnone
    push Not at hnone
    have hge : ((k + 1 : ℕ) : ℕ∞) ≤ ecomplexityFun f :=
      le_iInf fun p ↦ le_iInf fun hp ↦ Nat.cast_le.mpr (Nat.succ_le_of_lt (hnone p hp))
    have hlt : (k : ℕ∞) < ((k + 1 : ℕ) : ℕ∞) := Nat.cast_lt.mpr (Nat.lt_succ_self k)
    exact (lt_of_lt_of_le hlt (hge.trans h)).false
  · rintro ⟨p, rfl, hdepth⟩
    exact (iInf_le _ p).trans ((iInf_le _ rfl).trans (Nat.cast_le.mpr hdepth))

private def sendAllBob [DecidableEq Y] (l : List Y) (f : Y → Z) (d : Z) : Protocol X Y Z :=
  match l with
  | [] => .output d
  | y₀ :: ys => .bob (fun y ↦ decide (y = y₀)) (sendAllBob ys f d) (.output (f y₀))

private theorem run_sendAllBob [DecidableEq Y] (l : List Y) (f : Y → Z) (d : Z) (x : X) (y : Y)
    (hy : y ∈ l) : (sendAllBob (X := X) l f d).run x y = f y := by
  induction l with
  | nil => cases hy
  | cons y₀ ys ih =>
    simp only [sendAllBob, run]
    by_cases heq : y = y₀
    · subst heq; simp
    · simp only [decide_eq_true_eq, heq, ↓reduceIte]
      exact ih ((List.mem_cons.mp hy).resolve_left heq)

private def sendAllAlice [DecidableEq X] [DecidableEq Y] (lx : List X) (ly : List Y)
    (f : X → Y → Z) (d : Z) : Protocol X Y Z :=
  match lx with
  | [] => .output d
  | x₀ :: xs =>
    .alice (fun x ↦ decide (x = x₀))
      (sendAllAlice xs ly f d)
      (sendAllBob ly (f x₀) d)

private theorem run_sendAllAlice [DecidableEq X] [DecidableEq Y] (lx : List X) (ly : List Y)
    (f : X → Y → Z) (d : Z) (x : X) (y : Y) (hx : x ∈ lx) (hy : y ∈ ly) :
    (sendAllAlice lx ly f d).run x y = f x y := by
  induction lx with
  | nil => cases hx
  | cons x₀ xs ih =>
    simp only [sendAllAlice, run]
    by_cases heq : x = x₀
    · subst heq; simp [run_sendAllBob ly (f x) d x y hy]
    · simp only [decide_eq_true_eq, heq, ↓reduceIte]
      exact ih ((List.mem_cons.mp hx).resolve_left heq)

private theorem ecomplexityFun_ne_top [Finite X] [Finite Y] [Nonempty Z] (f : X → Y → Z) :
    ecomplexityFun f ≠ ⊤ := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  let d : Z := Classical.arbitrary Z
  let p := sendAllAlice (Finset.univ : Finset X).toList (Finset.univ : Finset Y).toList f d
  have hrun : p.run = f := funext fun x ↦ funext fun y ↦
    run_sendAllAlice _ _ f d x y (by simp) (by simp)
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top p.depth)
    (ecomplexityFun_le_iff.mpr ⟨p, hrun, le_rfl⟩)

end Protocol

/-- A monochromatic disjoint rectangle partition (tiling) of `X × Y` computing `run : X → Y → Z`. -/
structure RectanglePartition (X Y Z : Type*) where
  /-- Number of rectangles in the partition. -/
  size : ℕ
  /-- Alice side of each rectangle. -/
  alice : Fin size → Set X
  /-- Bob side of each rectangle. -/
  bob : Fin size → Set Y
  /-- Output value on each rectangle. -/
  output : Fin size → Z
  /-- Function computed by the partition. -/
  run : X → Y → Z
  /-- Partition index of each input pair. -/
  part : X → Y → Fin size
  /-- Every `(x, y)` lies in its assigned rectangle. -/
  part_mem : ∀ x y, x ∈ alice (part x y) ∧ y ∈ bob (part x y)
  /-- Rectangles are monochromatic with value `output i`. -/
  run_eq_output : ∀ {i x y}, x ∈ alice i → y ∈ bob i → run x y = output i

/-- Disjoint monochromatic tiling number `χ(f)` in `ℕ∞`. -/
@[expose]
noncomputable def tilingNumber (f : X → Y → Z) : ℕ∞ :=
  ⨅ (p : RectanglePartition X Y Z) (_ : p.run = f), (p.size : ℕ∞)

private theorem le_tilingNumber_iff {f : X → Y → Z} {c : ℕ∞} :
    c ≤ tilingNumber f ↔ ∀ p : RectanglePartition X Y Z, p.run = f → c ≤ p.size := by
  simp [tilingNumber]

private theorem exists_minimal_tiling [Finite X] [Finite Y] (f : X → Y → Z) :
    ∃ p : RectanglePartition X Y Z, p.run = f ∧ (p.size : ℕ∞) = tilingNumber f := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  let e := Fintype.equivFin (X × Y)
  let triv : RectanglePartition X Y Z :=
    { size := Fintype.card (X × Y)
      alice := fun i ↦ {(e.symm i).1}
      bob := fun i ↦ {(e.symm i).2}
      output := fun i ↦ f (e.symm i).1 (e.symm i).2
      run := f
      part := fun x y ↦ e (x, y)
      part_mem := fun x y ↦ by simp
      run_eq_output := fun {i x y} hx hy ↦ by
        simp only [Set.mem_singleton_iff] at hx hy
        rw [hx, hy] }
  have hne : tilingNumber f ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top triv.size)
      ((iInf_le _ triv).trans (iInf_le _ rfl))
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp hne
  have hex : ∃ p : RectanglePartition X Y Z, p.run = f ∧ p.size ≤ r := by
    by_contra hnone
    push Not at hnone
    have hge : ((r + 1 : ℕ) : ℕ∞) ≤ tilingNumber f :=
      le_tilingNumber_iff.mpr fun p hp ↦ Nat.cast_le.mpr (Nat.succ_le_of_lt (hnone p hp))
    have hlt : (r : ℕ∞) < ((r + 1 : ℕ) : ℕ∞) := Nat.cast_lt.mpr (Nat.lt_succ_self r)
    exact (lt_of_lt_of_le hlt (hge.trans hr.ge)).false
  obtain ⟨p, hrun, hle⟩ := hex
  have hge : (r : ℕ∞) ≤ p.size := hr ▸ le_tilingNumber_iff.mp le_rfl p hrun
  exact ⟨p, hrun, le_antisymm ((Nat.cast_le.mpr hle).trans hr.le) (hr.symm ▸ hge)⟩

private theorem Protocol.exists_partition (p : Protocol X Y Z) :
    ∃ t : RectanglePartition X Y Z, t.run = p.run ∧ t.size = p.leafCount := by
  induction p with
  | output z =>
    refine ⟨{
      size := 1, alice := fun _ ↦ Set.univ, bob := fun _ ↦ Set.univ, output := fun _ ↦ z,
      run := fun _ _ ↦ z, part := fun _ _ ↦ 0, part_mem := fun _ _ ↦ ⟨trivial, trivial⟩,
      run_eq_output := fun _ _ ↦ rfl }, rfl, rfl⟩
  | alice send p₀ p₁ ih₀ ih₁ =>
    obtain ⟨t₀, hrun₀, hsz₀⟩ := ih₀
    obtain ⟨t₁, hrun₁, hsz₁⟩ := ih₁
    refine ⟨{
      size := t₀.size + t₁.size
      alice := fun i ↦
        if h : i.val < t₀.size then {x | send x = false} ∩ t₀.alice ⟨i.val, h⟩
        else {x | send x = true} ∩ t₁.alice ⟨i.val - t₀.size, by omega⟩
      bob := fun i ↦
        if h : i.val < t₀.size then t₀.bob ⟨i.val, h⟩
        else t₁.bob ⟨i.val - t₀.size, by omega⟩
      output := fun i ↦
        if h : i.val < t₀.size then t₀.output ⟨i.val, h⟩
        else t₁.output ⟨i.val - t₀.size, by omega⟩
      run := (Protocol.alice send p₀ p₁).run
      part := fun x y ↦
        if send x then ⟨t₀.size + (t₁.part x y).val, by omega⟩
        else ⟨(t₀.part x y).val, by omega⟩
      part_mem := fun x y ↦ by
        cases hx : send x
        · simp only [Bool.false_eq_true, ↓reduceIte, Fin.is_lt, ↓reduceDIte, Set.mem_inter_iff,
            Set.mem_ofPred_eq, hx, true_and]
          exact t₀.part_mem x y
        · have hnot : ¬ (t₀.size + (t₁.part x y).val < t₀.size) := by omega
          simp only [↓reduceIte, hnot, ↓reduceDIte, Set.mem_inter_iff, Set.mem_ofPred_eq, hx,
            true_and, Nat.add_sub_cancel_left]
          exact t₁.part_mem x y
      run_eq_output := fun {i x y} hx hy ↦ by
        by_cases h : i.val < t₀.size
        · simp only [h, ↓reduceDIte, Set.mem_inter_iff, Set.mem_ofPred_eq] at hx hy ⊢
          simp only [Protocol.run, hx.1, Bool.false_eq_true, ↓reduceIte]
          rw [← congrFun (congrFun hrun₀ x) y]
          exact t₀.run_eq_output hx.2 hy
        · simp only [h, ↓reduceDIte, Set.mem_inter_iff, Set.mem_ofPred_eq] at hx hy ⊢
          simp only [Protocol.run, hx.1, ↓reduceIte]
          rw [← congrFun (congrFun hrun₁ x) y]
          exact t₁.run_eq_output hx.2 hy }, rfl, by simp [Protocol.leafCount, hsz₀, hsz₁]⟩
  | bob send p₀ p₁ ih₀ ih₁ =>
    obtain ⟨t₀, hrun₀, hsz₀⟩ := ih₀
    obtain ⟨t₁, hrun₁, hsz₁⟩ := ih₁
    refine ⟨{
      size := t₀.size + t₁.size
      alice := fun i ↦
        if h : i.val < t₀.size then t₀.alice ⟨i.val, h⟩
        else t₁.alice ⟨i.val - t₀.size, by omega⟩
      bob := fun i ↦
        if h : i.val < t₀.size then {y | send y = false} ∩ t₀.bob ⟨i.val, h⟩
        else {y | send y = true} ∩ t₁.bob ⟨i.val - t₀.size, by omega⟩
      output := fun i ↦
        if h : i.val < t₀.size then t₀.output ⟨i.val, h⟩
        else t₁.output ⟨i.val - t₀.size, by omega⟩
      run := (Protocol.bob send p₀ p₁).run
      part := fun x y ↦
        if send y then ⟨t₀.size + (t₁.part x y).val, by omega⟩
        else ⟨(t₀.part x y).val, by omega⟩
      part_mem := fun x y ↦ by
        cases hy : send y
        · simp only [Bool.false_eq_true, ↓reduceIte, Fin.is_lt, ↓reduceDIte, Set.mem_inter_iff,
            Set.mem_ofPred_eq, hy, true_and]
          exact t₀.part_mem x y
        · have hnot : ¬ (t₀.size + (t₁.part x y).val < t₀.size) := by omega
          simp only [↓reduceIte, hnot, ↓reduceDIte, Set.mem_inter_iff, Set.mem_ofPred_eq, hy,
            true_and, Nat.add_sub_cancel_left]
          exact t₁.part_mem x y
      run_eq_output := fun {i x y} hx hy ↦ by
        by_cases h : i.val < t₀.size
        · simp only [h, ↓reduceDIte, Set.mem_inter_iff, Set.mem_ofPred_eq] at hx hy ⊢
          simp only [Protocol.run, hy.1, Bool.false_eq_true, ↓reduceIte]
          rw [← congrFun (congrFun hrun₀ x) y]
          exact t₀.run_eq_output hx hy.2
        · simp only [h, ↓reduceDIte, Set.mem_inter_iff, Set.mem_ofPred_eq] at hx hy ⊢
          simp only [Protocol.run, hy.1, ↓reduceIte]
          rw [← congrFun (congrFun hrun₁ x) y]
          exact t₁.run_eq_output hx hy.2 }, rfl, by simp [Protocol.leafCount, hsz₀, hsz₁]⟩

private theorem Protocol.tilingNumber_le_leafCount (p : Protocol X Y Z) :
    tilingNumber p.run ≤ p.leafCount := by
  obtain ⟨t, hrun, hsz⟩ := p.exists_partition
  exact ((iInf_le _ t).trans (iInf_le _ hrun)).trans_eq (by rw [hsz])

namespace Nondeterministic

/-- Family of `b`-monochromatic rectangles covering `A × B` pairs with `R x y b`. -/
@[expose]
def IsCover (b : Z) (R : X → Y → Z → Prop) (A : Set X) (B : Set Y) {κ : Type*}
    (C : κ → Set X × Set Y) : Prop :=
  (∀ i x, x ∈ A → x ∈ (C i).1 → ∀ y, y ∈ B → y ∈ (C i).2 → R x y b) ∧
    ∀ x, x ∈ A → ∀ y, y ∈ B → R x y b → ∃ i, x ∈ (C i).1 ∧ y ∈ (C i).2

/-- Nondeterministic `b`-cover number `C^b(f)` restricted to `A × B`. -/
@[expose]
noncomputable def coverNumberFun (b : Z) (f : X → Y → Z) (A : Set X) (B : Set Y) : ℕ∞ :=
  ⨅ r : {r : ℕ // ∃ C : Fin r → Set X × Set Y, IsCover b (fun x y z ↦ f x y = z) A B C},
    (r.val : ℕ∞)

private theorem isCover_fun_iff {b : Z} {f : X → Y → Z} {A : Set X} {B : Set Y}
    {κ : Type*} {C : κ → Set X × Set Y} :
    IsCover b (fun x y z ↦ f x y = z) A B C ↔
      (∀ i x, x ∈ A → x ∈ (C i).1 → ∀ y, y ∈ B → y ∈ (C i).2 → f x y = b) ∧
        ∀ x, x ∈ A → ∀ y, y ∈ B → f x y = b → ∃ i, x ∈ (C i).1 ∧ y ∈ (C i).2 :=
  Iff.rfl

private theorem IsCover.of_embedding {b : Z} {R : X → Y → Z → Prop} {A : Set X} {B : Set Y}
    {κ κ' : Type*} {C : κ → Set X × Set Y} (hC : IsCover b R A B C) (e : κ ↪ κ') :
    IsCover b R A B (Function.extend e C fun _ ↦ (∅, ∅)) := by
  refine ⟨fun j x hxA hx y hyB hy ↦ ?_, fun x hxA y hyB hR ↦ ?_⟩
  · by_cases hj : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [e.injective.extend_apply] at hx hy
      exact hC.1 i x hxA hx y hyB hy
    · rw [Function.extend_apply' _ _ _ hj] at hx
      exact hx.elim
  · obtain ⟨i, hxy⟩ := hC.2 x hxA y hyB hR
    exact ⟨e i, by rwa [e.injective.extend_apply]⟩

private theorem IsCover.coverNumberFun_le {b : Z} {f : X → Y → Z} {A : Set X} {B : Set Y}
    {κ : Type*} [Fintype κ] {C : κ → Set X × Set Y}
    (hC : IsCover b (fun x y z ↦ f x y = z) A B C) :
    coverNumberFun b f A B ≤ Fintype.card κ := by
  classical
  let s : {r : ℕ // ∃ C : Fin r → Set X × Set Y, IsCover b (fun x y z ↦ f x y = z) A B C} :=
    ⟨Fintype.card κ, _, hC.of_embedding (Fintype.equivFin κ).toEmbedding⟩
  exact iInf_le (fun r ↦ (r.val : ℕ∞)) s

private theorem coverNumberFun_le_iff {b : Z} {f : X → Y → Z} {A : Set X} {B : Set Y} {r : ℕ} :
    coverNumberFun b f A B ≤ r ↔
      ∃ C : Fin r → Set X × Set Y, IsCover b (fun x y z ↦ f x y = z) A B C := by
  constructor
  · intro h
    by_contra hnone
    have hge : ((r + 1 : ℕ) : ℕ∞) ≤ coverNumberFun b f A B := by
      refine le_iInf fun s ↦ ?_
      by_contra hlt
      have hs : s.val ≤ r := by
        have hlt' : (s.val : ℕ∞) < ((r + 1 : ℕ) : ℕ∞) := not_le.mp hlt
        have hlt'' : s.val < r + 1 := Nat.cast_lt.mp hlt'
        omega
      obtain ⟨C, hC⟩ := s.property
      exact hnone ⟨_, hC.of_embedding (Fin.castLEEmb hs)⟩
    have hlt : (r : ℕ∞) < ((r + 1 : ℕ) : ℕ∞) := Nat.cast_lt.mpr (Nat.lt_succ_self r)
    exact (lt_of_lt_of_le hlt (hge.trans h)).false
  · rintro ⟨C, hC⟩
    let s : {k : ℕ // ∃ C : Fin k → Set X × Set Y, IsCover b (fun x y z ↦ f x y = z) A B C} :=
      ⟨r, C, hC⟩
    exact iInf_le (fun k ↦ (k.val : ℕ∞)) s

end Nondeterministic

/-- The `±1` sign matrix of a Boolean function `f : X → Y → Bool` over a ring `K`. -/
@[expose]
def signMatrix (K : Type*) [Ring K] (f : X → Y → Bool) : Matrix X Y K :=
  Matrix.of fun x y ↦ if f x y then (-1 : K) else 1

end DetachedCarriers

section MonochromaticCover

variable {X Y Z X' Y' : Type*}

/-- A rectangle `A ×ˢ B` is monochromatic for `f` when `f` takes at most one value on `A ×ˢ B`. -/
@[expose]
def IsMonochromaticRectangle (f : X → Y → Z) (A : Set X) (B : Set Y) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, ∀ x' ∈ A, ∀ y' ∈ B, f x y = f x' y'

/-- A rectangle with empty left side is vacuously monochromatic. -/
@[simp]
theorem isMonochromaticRectangle_empty_left (f : X → Y → Z) (B : Set Y) :
    IsMonochromaticRectangle f ∅ B :=
  fun _ hx ↦ hx.elim

/-- A rectangle with empty right side is vacuously monochromatic. -/
@[simp]
theorem isMonochromaticRectangle_empty_right (f : X → Y → Z) (A : Set X) :
    IsMonochromaticRectangle f A ∅ :=
  fun _ _ _ hy ↦ hy.elim

/-- Every singleton rectangle `{a} ×ˢ {b}` is monochromatic. -/
@[simp]
theorem isMonochromaticRectangle_singleton (f : X → Y → Z) (a : X) (b : Y) :
    IsMonochromaticRectangle f {a} {b} := by
  rintro _ rfl _ rfl _ rfl _ rfl
  rfl

/-- On a nonempty output alphabet `Z`, a rectangle is monochromatic iff some fixed output `z : Z`
is taken on all of `A ×ˢ B`. -/
theorem isMonochromaticRectangle_iff_exists [Nonempty Z] {f : X → Y → Z} {A : Set X} {B : Set Y} :
    IsMonochromaticRectangle f A B ↔ ∃ z : Z, ∀ x ∈ A, ∀ y ∈ B, f x y = z := by
  refine ⟨fun h ↦ ?_, fun ⟨z, hz⟩ x hx y hy x' hx' y' hy' ↦
    (hz x hx y hy).trans (hz x' hx' y' hy').symm⟩
  by_cases hne : A.Nonempty ∧ B.Nonempty
  · obtain ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩ := hne
    exact ⟨f x₀ y₀, fun x hx y hy ↦ h x hx y hy x₀ hx₀ y₀ hy₀⟩
  · refine ⟨Classical.arbitrary Z, fun x hx y hy ↦ (hne ⟨⟨x, hx⟩, ⟨y, hy⟩⟩).elim⟩

/-- Monochromaticity is preserved when shrinking either side of the rectangle. -/
theorem IsMonochromaticRectangle.mono {f : X → Y → Z} {A A' : Set X} {B B' : Set Y}
    (h : IsMonochromaticRectangle f A B) (hA : A' ⊆ A) (hB : B' ⊆ B) :
    IsMonochromaticRectangle f A' B' :=
  fun x hx y hy x' hx' y' hy' ↦ h x (hA hx) y (hB hy) x' (hA hx') y' (hB hy')

/-- Pulling back a monochromatic rectangle along input maps yields a monochromatic rectangle. -/
theorem IsMonochromaticRectangle.preimage {f : X → Y → Z} {A : Set X} {B : Set Y}
    (h : IsMonochromaticRectangle f A B) (a : X' → X) (b : Y' → Y) :
    IsMonochromaticRectangle (fun x' y' ↦ f (a x') (b y')) (a ⁻¹' A) (b ⁻¹' B) :=
  fun _ hx _ hy _ hx' _ hy' ↦ h _ hx _ hy _ hx' _ hy'

/-- A family `C : κ → Set X × Set Y` of rectangles is a monochromatic cover of `f` when every
rectangle in `C` is monochromatic for `f` and their union covers `X × Y`. -/
@[expose]
def IsMonochromaticCover (f : X → Y → Z) {κ : Type*} (C : κ → Set X × Set Y) : Prop :=
  (∀ i, IsMonochromaticRectangle f (C i).1 (C i).2) ∧
    ∀ x y, ∃ i, x ∈ (C i).1 ∧ y ∈ (C i).2

/-- Reindexing a monochromatic cover along an injective map, padding unused indices with
`(∅, ∅)`. -/
theorem IsMonochromaticCover.of_embedding {f : X → Y → Z} {κ κ' : Type*}
    {C : κ → Set X × Set Y} (hC : IsMonochromaticCover f C) (e : κ ↪ κ') :
    IsMonochromaticCover f (Function.extend e C fun _ ↦ (∅, ∅)) := by
  refine ⟨fun j x hx y hy x' hx' y' hy' ↦ ?_, fun x y ↦ ?_⟩
  · by_cases hj : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [e.injective.extend_apply] at hx hy hx' hy'
      exact hC.1 i x hx y hy x' hx' y' hy'
    · rw [Function.extend_apply' _ _ _ hj] at hx
      exact hx.elim
  · obtain ⟨i, hxy⟩ := hC.2 x y
    exact ⟨e i, by rwa [e.injective.extend_apply]⟩

/-- Minimum number of monochromatic rectangles needed to cover `X × Y`, or `⊤` if no finite
monochromatic cover exists. -/
noncomputable def monochromaticCoverNumber (f : X → Y → Z) : ℕ∞ :=
  ⨅ r : {r : ℕ // ∃ C : Fin r → Set X × Set Y, IsMonochromaticCover f C}, (r.val : ℕ∞)

/-- Any finite monochromatic cover indexed by `κ` bounds `monochromaticCoverNumber f` by `|κ|`. -/
theorem IsMonochromaticCover.monochromaticCoverNumber_le {f : X → Y → Z} {κ : Type*} [Fintype κ]
    {C : κ → Set X × Set Y} (hC : IsMonochromaticCover f C) :
    monochromaticCoverNumber f ≤ Fintype.card κ := by
  classical
  let s : {r : ℕ // ∃ C : Fin r → Set X × Set Y, IsMonochromaticCover f C} :=
    ⟨Fintype.card κ, _, hC.of_embedding (Fintype.equivFin κ).toEmbedding⟩
  exact iInf_le (fun r ↦ (r.val : ℕ∞)) s

/-- Lower bounds on `monochromaticCoverNumber f` are lower bounds on every finite cover. -/
theorem le_monochromaticCoverNumber_iff {f : X → Y → Z} {c : ℕ∞} :
    c ≤ monochromaticCoverNumber f ↔
      ∀ r (C : Fin r → Set X × Set Y), IsMonochromaticCover f C → c ≤ r := by
  simp only [monochromaticCoverNumber, le_iInf_iff, Subtype.forall]
  exact ⟨fun h r C hC ↦ h r ⟨C, hC⟩, fun h r ⟨C, hC⟩ ↦ h r C hC⟩

/-- `monochromaticCoverNumber f ≤ r` iff `f` admits a monochromatic cover of `r` rectangles. -/
theorem monochromaticCoverNumber_le_iff {f : X → Y → Z} {r : ℕ} :
    monochromaticCoverNumber f ≤ r ↔
      ∃ C : Fin r → Set X × Set Y, IsMonochromaticCover f C := by
  constructor
  · intro h
    by_contra hnone
    have hge : ((r + 1 : ℕ) : ℕ∞) ≤ monochromaticCoverNumber f := by
      refine le_monochromaticCoverNumber_iff.mpr fun s C hC ↦ ?_
      by_contra hlt
      have hs : s ≤ r := by
        have hlt' : (s : ℕ∞) < ((r + 1 : ℕ) : ℕ∞) := not_le.mp hlt
        have hlt'' : s < r + 1 := Nat.cast_lt.mp hlt'
        omega
      exact hnone ⟨_, hC.of_embedding (Fin.castLEEmb hs)⟩
    have hlt : (r : ℕ∞) < ((r + 1 : ℕ) : ℕ∞) := Nat.cast_lt.mpr (Nat.lt_succ_self r)
    exact (lt_of_lt_of_le hlt (hge.trans h)).false
  · rintro ⟨C, hC⟩
    let s : {k : ℕ // ∃ C : Fin k → Set X × Set Y, IsMonochromaticCover f C} := ⟨r, C, hC⟩
    exact iInf_le (fun k ↦ (k.val : ℕ∞)) s

/-- Pulling back inputs along `a : X' → X` and `b : Y' → Y` cannot increase the monochromatic
cover number. -/
theorem monochromaticCoverNumber_comap_le (f : X → Y → Z) (a : X' → X) (b : Y' → Y) :
    monochromaticCoverNumber (fun x' y' ↦ f (a x') (b y')) ≤ monochromaticCoverNumber f := by
  refine le_monochromaticCoverNumber_iff.mpr fun r C hC ↦ ?_
  have hpre : IsMonochromaticCover (fun x' y' ↦ f (a x') (b y'))
      (fun i : Fin r ↦ (a ⁻¹' (C i).1, b ⁻¹' (C i).2)) :=
    ⟨fun i ↦ (hC.1 i).preimage a b, fun x' y' ↦ hC.2 (a x') (b y')⟩
  simpa using hpre.monochromaticCoverNumber_le

/-- Every monochromatic rectangle partition `p` induces a monochromatic cover of the same size. -/
theorem isMonochromaticCover_of_partition (p : RectanglePartition X Y Z) :
    IsMonochromaticCover p.run (fun i ↦ (p.alice i, p.bob i)) :=
  ⟨fun _ _ hx _ hy _ hx' _ hy' ↦
      (p.run_eq_output hx hy).trans (p.run_eq_output hx' hy').symm,
    fun x y ↦ ⟨p.part x y, p.part_mem x y⟩⟩

/-- The monochromatic cover number is at most the disjoint tiling number `tilingNumber f`. -/
theorem monochromaticCoverNumber_le_tilingNumber (f : X → Y → Z) :
    monochromaticCoverNumber f ≤ tilingNumber f :=
  le_tilingNumber_iff.mpr fun p hp ↦ by
    subst hp
    simpa using (isMonochromaticCover_of_partition p).monochromaticCoverNumber_le

/-- A protocol `p` covers `X × Y` by at most `p.leafCount` monochromatic leaf rectangles. -/
theorem monochromaticCoverNumber_run_le_leafCount (p : Protocol X Y Z) :
    monochromaticCoverNumber p.run ≤ p.leafCount :=
  (monochromaticCoverNumber_le_tilingNumber p.run).trans p.tilingNumber_le_leafCount

/-- On finite input types, `monochromaticCoverNumber f` is finite and attained by a cover. -/
theorem exists_minimal_monochromaticCover [Finite X] [Finite Y] (f : X → Y → Z) :
    ∃ (r : ℕ) (C : Fin r → Set X × Set Y),
      IsMonochromaticCover f C ∧ (r : ℕ∞) = monochromaticCoverNumber f := by
  obtain ⟨p, hp, hpt⟩ := exists_minimal_tiling f
  have hfin : monochromaticCoverNumber f ≠ ⊤ :=
    ne_top_of_le_ne_top (hpt ▸ ENat.natCast_ne_top p.size)
      (monochromaticCoverNumber_le_tilingNumber f)
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp hfin
  obtain ⟨C, hC⟩ := monochromaticCoverNumber_le_iff.mp hr.ge
  exact ⟨r, C, hC, hr⟩

/-- On finite input types, `monochromaticCoverNumber f ≠ ⊤`. -/
theorem monochromaticCoverNumber_ne_top [Finite X] [Finite Y] (f : X → Y → Z) :
    monochromaticCoverNumber f ≠ ⊤ := by
  obtain ⟨r, _, _, hr⟩ := exists_minimal_monochromaticCover f
  exact hr ▸ ENat.natCast_ne_top r

/-- On nonempty input domains, every monochromatic cover uses at least one rectangle. -/
theorem one_le_monochromaticCoverNumber [Nonempty X] [Nonempty Y] (f : X → Y → Z) :
    (1 : ℕ∞) ≤ monochromaticCoverNumber f := by
  refine le_monochromaticCoverNumber_iff.mpr fun r C hC ↦ ?_
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  obtain ⟨i, -⟩ := hC.2 x₀ y₀
  exact_mod_cast Nat.succ_le_of_lt i.pos

/-- On finite nonempty input domains, `1 ≤ (monochromaticCoverNumber f).toNat`. -/
theorem monochromaticCoverNumber_toNat_pos [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → Z) : 1 ≤ (monochromaticCoverNumber f).toNat := by
  obtain ⟨r, C, hC, hr⟩ := exists_minimal_monochromaticCover f
  have h1 : (1 : ℕ∞) ≤ r := hr.symm ▸ one_le_monochromaticCoverNumber f
  rw [← hr, ENat.toNat_natCast]
  exact_mod_cast h1

/-- Standard cover bound `log₂ C(f) ≤ D(f)` for functions on finite input types. -/
theorem logb_monochromaticCoverNumber_le_ecomplexityFun [Finite X] [Finite Y] [Nonempty Z]
    (f : X → Y → Z) :
    Real.logb 2 ((monochromaticCoverNumber f).toNat : ℝ) ≤
      ((Protocol.ecomplexityFun f).toNat : ℝ) := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  have hfin_e : Protocol.ecomplexityFun f ≠ ⊤ := Protocol.ecomplexityFun_ne_top f
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hfin_e
  obtain ⟨p, hp_run, hp_depth⟩ := Protocol.ecomplexityFun_le_iff.mp hd.ge
  obtain ⟨r, _, _, hr⟩ := exists_minimal_monochromaticCover f
  have hr_le : r ≤ 2 ^ d := by
    have h1 : (r : ℕ∞) ≤ p.leafCount := by
      rw [hr, ← hp_run]
      exact monochromaticCoverNumber_run_le_leafCount p
    have h2 : r ≤ p.leafCount := by exact_mod_cast h1
    exact h2.trans
      (p.leafCount_le_two_pow_depth.trans (Nat.pow_le_pow_right (by norm_num) hp_depth))
  rw [← hr, ← hd, ENat.toNat_natCast, ENat.toNat_natCast]
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · simp
  · calc Real.logb 2 (r : ℝ)
        ≤ Real.logb 2 ((2 : ℝ) ^ d) :=
          Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hr_pos) (by exact_mod_cast hr_le)
      _ = d := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-- **Kushilevitz–Nisan Proposition 2.2**: for any Boolean function `f : X → Y → Bool`, the
monochromatic cover number equals the sum of the `false`-cover and `true`-cover numbers. -/
theorem monochromaticCoverNumber_bool_eq_add (f : X → Y → Bool) :
    monochromaticCoverNumber f =
      Nondeterministic.coverNumberFun false f Set.univ Set.univ +
        Nondeterministic.coverNumberFun true f Set.univ Set.univ := by
  classical
  refine le_antisymm ?_ ?_
  · by_cases htop : Nondeterministic.coverNumberFun false f Set.univ Set.univ = ⊤ ∨
        Nondeterministic.coverNumberFun true f Set.univ Set.univ = ⊤
    · rcases htop with h | h <;> simp [h]
    · push Not at htop
      obtain ⟨r₀, hr₀⟩ := ENat.ne_top_iff_exists.mp htop.1
      obtain ⟨r₁, hr₁⟩ := ENat.ne_top_iff_exists.mp htop.2
      obtain ⟨C₀, hC₀⟩ := Nondeterministic.coverNumberFun_le_iff.mp hr₀.ge
      obtain ⟨C₁, hC₁⟩ := Nondeterministic.coverNumberFun_le_iff.mp hr₁.ge
      obtain ⟨hm₀, hc₀⟩ := Nondeterministic.isCover_fun_iff.mp hC₀
      obtain ⟨hm₁, hc₁⟩ := Nondeterministic.isCover_fun_iff.mp hC₁
      let C : Fin r₀ ⊕ Fin r₁ → Set X × Set Y := Sum.elim C₀ C₁
      have hcov : IsMonochromaticCover f C := by
        refine ⟨?_, fun x y ↦ ?_⟩
        · rintro (i | i) x hx y hy x' hx' y' hy'
          · exact (hm₀ i x trivial hx y trivial hy).trans (hm₀ i x' trivial hx' y' trivial hy').symm
          · exact (hm₁ i x trivial hx y trivial hy).trans (hm₁ i x' trivial hx' y' trivial hy').symm
        · cases hxy : f x y
          · obtain ⟨i, hx, hy⟩ := hc₀ x trivial y trivial hxy
            exact ⟨Sum.inl i, hx, hy⟩
          · obtain ⟨i, hx, hy⟩ := hc₁ x trivial y trivial hxy
            exact ⟨Sum.inr i, hx, hy⟩
      calc monochromaticCoverNumber f ≤ Fintype.card (Fin r₀ ⊕ Fin r₁) :=
            hcov.monochromaticCoverNumber_le
        _ = (r₀ : ℕ∞) + r₁ := by simp
        _ = _ := by rw [hr₀, hr₁]
  · refine le_monochromaticCoverNumber_iff.mpr fun r C hC ↦ ?_
    let S₁ : Finset (Fin r) := univ.filter fun i ↦ ∃ x ∈ (C i).1, ∃ y ∈ (C i).2, f x y = true
    let S₀ : Finset (Fin r) := univ \ S₁
    have hcov₁ : Nondeterministic.IsCover true (fun x y b ↦ f x y = b) Set.univ Set.univ
        (fun i : S₁ ↦ C i.val) := by
      refine Nondeterministic.isCover_fun_iff.mpr ⟨fun ⟨i, hi⟩ x _ hx y _ hy ↦ ?_,
        fun x _ y _ hxy ↦ ?_⟩
      · simp only [S₁, mem_filter, mem_univ, true_and] at hi
        obtain ⟨x₀, hx₀, y₀, hy₀, htrue⟩ := hi
        exact (hC.1 i x hx y hy x₀ hx₀ y₀ hy₀).trans htrue
      · obtain ⟨i, hx, hy⟩ := hC.2 x y
        exact ⟨⟨i, mem_filter.mpr ⟨mem_univ i, x, hx, y, hy, hxy⟩⟩, hx, hy⟩
    have hcov₀ : Nondeterministic.IsCover false (fun x y b ↦ f x y = b) Set.univ Set.univ
        (fun i : S₀ ↦ C i.val) := by
      refine Nondeterministic.isCover_fun_iff.mpr ⟨fun ⟨i, hi⟩ x _ hx y _ hy ↦ ?_,
        fun x _ y _ hxy ↦ ?_⟩
      · simp only [S₀, S₁, mem_sdiff, mem_univ, true_and, mem_filter] at hi
        cases hval : f x y
        · rfl
        · exact (hi ⟨x, hx, y, hy, hval⟩).elim
      · obtain ⟨i, hx, hy⟩ := hC.2 x y
        refine ⟨⟨i, mem_sdiff.mpr ⟨mem_univ i, fun hi ↦ ?_⟩⟩, hx, hy⟩
        simp only [S₁, mem_filter, mem_univ, true_and] at hi
        obtain ⟨x₀, hx₀, y₀, hy₀, htrue⟩ := hi
        have := (hC.1 i x hx y hy x₀ hx₀ y₀ hy₀).symm.trans hxy
        rw [htrue] at this
        exact Bool.false_ne_true this.symm
    calc Nondeterministic.coverNumberFun false f Set.univ Set.univ +
          Nondeterministic.coverNumberFun true f Set.univ Set.univ
        ≤ (Fintype.card S₀ : ℕ∞) + Fintype.card S₁ :=
          add_le_add hcov₀.coverNumberFun_le hcov₁.coverNumberFun_le
      _ = ((#S₀ + #S₁ : ℕ) : ℕ∞) := by simp
      _ = r := by
          have hs : #S₀ + #S₁ = #(univ : Finset (Fin r)) :=
            card_sdiff_add_card_eq_card (subset_univ S₁)
          rw [hs, card_fin]

/-- **Averaging bound for monochromatic covers**: on finite nonempty input types `X` and `Y`, there
exists a monochromatic rectangle `A ×ˢ B` for `f` with
`Fintype.card X * Fintype.card Y ≤ (monochromaticCoverNumber f).toNat * (#A * #B)`. -/
theorem exists_monochromaticRectangle_card_ge [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → Z) :
    ∃ (A : Finset X) (B : Finset Y),
      IsMonochromaticRectangle f (A : Set X) (B : Set Y) ∧
        Fintype.card X * Fintype.card Y ≤ (monochromaticCoverNumber f).toNat * (#A * #B) := by
  classical
  obtain ⟨r, C, hC, hr⟩ := exists_minimal_monochromaticCover f
  rw [← hr, ENat.toNat_natCast]
  have hr_pos : 0 < r := by
    have := monochromaticCoverNumber_toNat_pos f
    rw [← hr, ENat.toNat_natCast] at this
    omega
  let A (i : Fin r) : Finset X := univ.filter (· ∈ (C i).1)
  let B (i : Fin r) : Finset Y := univ.filter (· ∈ (C i).2)
  have huniv : (univ : Finset (X × Y)) ⊆ univ.biUnion fun i ↦ A i ×ˢ B i := by
    intro ⟨x, y⟩ _
    obtain ⟨i, hx, hy⟩ := hC.2 x y
    exact mem_biUnion.mpr ⟨i, mem_univ i, mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ x, hx⟩,
      mem_filter.mpr ⟨mem_univ y, hy⟩⟩⟩
  have hsum : Fintype.card X * Fintype.card Y ≤ ∑ i : Fin r, # (A i) * # (B i) := by
    calc Fintype.card X * Fintype.card Y
        = #(univ : Finset (X × Y)) := by simp [Fintype.card_prod]
      _ ≤ #(univ.biUnion fun i ↦ A i ×ˢ B i) := card_le_card huniv
      _ ≤ ∑ i : Fin r, #(A i ×ˢ B i) := card_biUnion_le
      _ = ∑ i : Fin r, #(A i) * #(B i) := by simp [card_product]
  have hne : (univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr_pos⟩, mem_univ _⟩
  obtain ⟨i₀, _, hi₀⟩ := exists_max_image univ (fun i ↦ #(A i) * #(B i)) hne
  refine ⟨A i₀, B i₀, (hC.1 i₀).mono (fun x hx ↦ (mem_filter.mp hx).2)
    (fun y hy ↦ (mem_filter.mp hy).2), ?_⟩
  calc Fintype.card X * Fintype.card Y
      ≤ ∑ i : Fin r, #(A i) * #(B i) := hsum
    _ ≤ ∑ _i : Fin r, #(A i₀) * #(B i₀) := sum_le_sum fun i _ ↦ hi₀ i (mem_univ i)
    _ = r * (#(A i₀) * #(B i₀)) := by simp

end MonochromaticCover

section SignMatrixRows

/-- **Distinct rows of a `±1` sign matrix**: over any field `K`, `signMatrix K f` has at most
`2 ^ (signMatrix K f).rank` distinct rows. -/
theorem card_image_signMatrix_le_two_pow_rank {X Y : Type*} [Fintype X] [Finite Y]
    (K : Type*) [Field K] [DecidableEq (Y → K)] (f : X → Y → Bool) :
    #(univ.image (signMatrix K f)) ≤ 2 ^ (signMatrix K f).rank := by
  classical
  let _ := Fintype.ofFinite Y
  set M := signMatrix K f
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent K (Set.range M.col)
  have hbfin : b.Finite := (Set.finite_range _).subset hbsub
  let _ : Fintype b := hbfin.fintype
  have hcard : Fintype.card b = M.rank := by
    rw [← Matrix.finrank_span_range_col, ← hbspan, finrank_span_set_eq_card hbli,
      Set.toFinset_card]
  choose c hc using fun v : b ↦ hbsub v.property
  have hdet : ∀ x x' : X, (∀ v : b, f x (c v) = f x' (c v)) → M x = M x' := by
    intro x x' h
    let φ : (X → K) →ₗ[K] K :=
      LinearMap.proj (R := K) (φ := fun _ : X ↦ K) x - LinearMap.proj x'
    have hb : b ⊆ LinearMap.ker φ := by
      intro w hw
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      have hw' : w = M.col (c ⟨w, hw⟩) := (hc ⟨w, hw⟩).symm
      rw [hw']
      simp [φ, M, signMatrix, Function.swap, h ⟨w, hw⟩]
    funext y
    have hy : M.col y ∈ LinearMap.ker φ :=
      Submodule.span_le.mpr hb (hbspan ▸ Submodule.subset_span (Set.mem_range_self y))
    rw [LinearMap.mem_ker] at hy
    simpa [φ, sub_eq_zero] using hy
  have hsurj : (univ.image M) ⊆
      (univ : Finset (b → Bool)).image
        (fun g : b → Bool ↦
          if h : ∃ x : X, ∀ v : b, f x (c v) = g v then M h.choose else fun _ ↦ 0) := by
    intro r hr
    obtain ⟨x, -, rfl⟩ := mem_image.mp hr
    refine mem_image.mpr ⟨fun v ↦ f x (c v), mem_univ _, ?_⟩
    have hex : ∃ x' : X, ∀ v : b, f x' (c v) = f x (c v) := ⟨x, fun _ ↦ rfl⟩
    simp only [hex, ↓reduceDIte]
    exact hdet hex.choose x hex.choose_spec
  calc #(univ.image M)
      ≤ #((univ : Finset (b → Bool)).image
          (fun g : b → Bool ↦
            if h : ∃ x : X, ∀ v : b, f x (c v) = g v then M h.choose else fun _ ↦ 0)) :=
        card_le_card hsurj
    _ ≤ #(univ : Finset (b → Bool)) := card_image_le
    _ = 2 ^ M.rank := by simp [hcard]

/-- Over any field `K` of characteristic not `2`, a Boolean function `f` has at most
`2 ^ (signMatrix K f).rank` distinct rows. -/
theorem card_rows_le_two_pow_rank_signMatrix {X Y : Type*} [Fintype X] [Finite Y]
    (K : Type*) [Field K] [NeZero (2 : K)] [DecidableEq (Y → Bool)] (f : X → Y → Bool) :
    #(univ.image f) ≤ 2 ^ (signMatrix K f).rank := by
  classical
  have hinj : Function.Injective (fun r : Y → Bool ↦ fun y ↦ if r y then (-1 : K) else 1) := by
    intro r₁ r₂ h
    funext y
    have hy := congrFun h y
    cases hr₁ : r₁ y <;> cases hr₂ : r₂ y
    · rfl
    · simp only [hr₁, hr₂, Bool.false_eq_true, ↓reduceIte] at hy
      exfalso
      apply two_ne_zero (α := K)
      linear_combination hy
    · simp only [hr₁, hr₂, Bool.false_eq_true, ↓reduceIte] at hy
      exfalso
      apply two_ne_zero (α := K)
      linear_combination -hy
    · rfl
  have himg : univ.image (signMatrix K f) =
      (univ.image f).image (fun r : Y → Bool ↦ fun y ↦ if r y then (-1 : K) else 1) := by
    rw [image_image]
    rfl
  rw [← card_image_of_injective (univ.image f) hinj, ← himg]
  exact card_image_signMatrix_le_two_pow_rank K f

/-- Over any field `K` of characteristic not `2`, a Boolean function `f` has at most
`2 ^ (signMatrix K f).rank` distinct columns. -/
theorem card_cols_le_two_pow_rank_signMatrix {X Y : Type*} [Finite X] [Fintype Y]
    (K : Type*) [Field K] [NeZero (2 : K)]
    [DecidableEq (X → Bool)] (f : X → Y → Bool) :
    #(univ.image fun y : Y ↦ fun x : X ↦ f x y) ≤ 2 ^ (signMatrix K f).rank := by
  let := Fintype.ofFinite X
  have htr : signMatrix K (fun y x ↦ f x y) = (signMatrix K f).transpose := rfl
  simpa only [htr, Matrix.rank_transpose] using
    card_rows_le_two_pow_rank_signMatrix K (fun y x ↦ f x y)

end SignMatrixRows

end PaperLib.Communication.MonochromaticCover
