/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.PropertyTau.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Prod

/-!
# Small-Depth Tuple Mixing and Hilbert Contraction on Product Cubes

This module proves constant-depth total-variation mixing and Hilbert-space contraction for the
coordinate-fiber product subgroups `Γ_j = (Ω_{-j} → H)` (`j : ι`) acting on ordered `t`-tuples
of distinct points `Fin t ↪ (ι → Ω₀)` over a finite nonempty set `Ω₀` (`K = |Ω₀| ≥ 1`) equipped
with a transitive subgroup `H ≤ Equiv.Perm Ω₀`. All results are proved under standard Lean axioms.

Averaging over `Γ_{j₀}` separates coordinate `j₀` with probability `≥ 1 - t^2 / (2 K)`, placing
all `t` points in pairwise distinct coordinate-`j` fibers for all `j ≠ j₀`. For any schedule
`L : List ι` whose `t`-tuple transition distribution lies within TV distance `ε < 1 / 2` from
uniform, Schur's test and telescoping yield `‖v‖ ≤ (2 * L.length / (1 - 2 * ε)) * δ * ‖v‖` on
mean-zero vectors. Specializing to `ι = Fin 6` gives the `7`-step and `10`-step TV bounds
`2 t^2 / K` and `2 t^2 / K^4` and contraction constants `28` (`4 t^2 ≤ K`) and `25`
(`20 t^2 ≤ K^4`).

## Main declarations

* `PaperLib.Equiv.Perm.cubeFiberProj`, `PaperLib.Equiv.Perm.cubeCoordHom`,
  `PaperLib.Equiv.Perm.cubeCoordHom_injective`, `PaperLib.Equiv.Perm.cubeCoordSubgroup`,
  `PaperLib.Equiv.Perm.embeddingPermHom`
* `PaperLib.Equiv.Perm.cubeWalkPerm`, `PaperLib.Equiv.Perm.cubeWalkProb`,
  `PaperLib.Equiv.Perm.cubeWalkInjProb`, `PaperLib.Equiv.Perm.IsHybridSeparating`,
  `PaperLib.Equiv.Perm.cubeWalkAvg`
* `PaperLib.Equiv.Perm.injective_cubeFiberProj_of_injective_coord`,
  `PaperLib.Equiv.Perm.card_goodCoord_cubeCoordSubgroup_ge`,
  `PaperLib.Equiv.Perm.prob_goodCoord_cubeCoordSubgroup_ge`,
  `PaperLib.Equiv.Perm.card_not_injective_cubeWalk_le`
* `PaperLib.Equiv.Perm.tvDist_cubeWalkProb_append_le`,
  `PaperLib.Equiv.Perm.tvDist_cubeReturnWalkProb_le`,
  `PaperLib.Equiv.Perm.tvDist_cubeReturnWalkInjProb_le`,
  `PaperLib.Equiv.Perm.tvDist_cubeThreeBlockWalkProb_le`,
  `PaperLib.Equiv.Perm.tvDist_cubeThreeBlockWalkInjProb_le`
* `PaperLib.Equiv.Perm.norm_cubeWalkAvg_reverse_append_le`,
  `PaperLib.Equiv.Perm.norm_cubeWalkAvg_sub_le`,
  `PaperLib.Equiv.Perm.norm_le_of_cubeWalkInjProb_tvDist`,
  `PaperLib.Equiv.Perm.norm_le_of_cubeReturnWalk_almostInvariant`,
  `PaperLib.Equiv.Perm.norm_le_of_cubeThreeBlockWalk_almostInvariant`
* `PaperLib.Equiv.Perm.cubeSevenStepProb`, `PaperLib.Equiv.Perm.cubeSevenStepInjProb`,
  `PaperLib.Equiv.Perm.tvDist_cubeSevenStepProb_le`,
  `PaperLib.Equiv.Perm.tvDist_cubeSevenStepInjProb_le`,
  `PaperLib.Equiv.Perm.cubeTenStepProb`, `PaperLib.Equiv.Perm.cubeTenStepInjProb`,
  `PaperLib.Equiv.Perm.tvDist_cubeTenStepProb_le`,
  `PaperLib.Equiv.Perm.tvDist_cubeTenStepInjProb_le`,
  `PaperLib.Equiv.Perm.norm_le_mul_of_cubeCoordSubgroup_almostInvariant_of_linear`,
  `PaperLib.Equiv.Perm.norm_le_mul_of_cubeCoordSubgroup_almostInvariant`

## References

* M. Kassabov, *Symmetric groups and expander graphs*, Invent. Math. 170 (2007), 327–354.
* S. Hoory, N. Linial, and A. Wigderson, *Expander graphs and their applications*,
  Bull. Amer. Math. Soc. 43 (2006), 439–561.
* J. D. Dixon and B. Mortimer, *Permutation Groups*, GTM 163, Springer, New York, 1996.
* A. Lubotzky, *Discrete Groups, Expanding Graphs and Invariant Measures*,
  Progress in Mathematics 125, Birkhäuser Basel, 1994.
* Sean Eberhard, Luca Sabatini, *Expanding groups with large diameter*, arXiv:2602.13582 (2026)
  (source licensed under CC BY 4.0).
-/

open scoped InnerProductSpace

universe u v w

/-! ### 1. Coordinate-fiber product subgroups on `ι → Ω₀` and `t`-tuple actions -/

namespace PaperLib

namespace Equiv.Perm

public section

/-- Projection of a cube point `ω : ι → Ω₀` onto its coordinates distinct from `j`. -/
@[expose] def cubeFiberProj {ι : Type w} {Ω₀ : Type u} (j : ι) (ω : ι → Ω₀) :
    {i : ι // i ≠ j} → Ω₀ :=
  fun i ↦ ω i.val

/-- Evaluation of `PaperLib.Equiv.Perm.cubeFiberProj` at a coordinate distinct from `j`. -/
@[simp] theorem cubeFiberProj_apply {ι : Type w} {Ω₀ : Type u} (j : ι) (ω : ι → Ω₀)
    (i : {i : ι // i ≠ j}) : cubeFiberProj j ω i = ω i.val := (rfl)

/-- Updating coordinate `j` preserves `PaperLib.Equiv.Perm.cubeFiberProj j`. -/
@[simp] theorem cubeFiberProj_update_self {ι : Type w} {Ω₀ : Type u} [DecidableEq ι]
    (j : ι) (ω : ι → Ω₀) (z : Ω₀) :
    cubeFiberProj j (Function.update ω j z) = cubeFiberProj j ω :=
  funext fun i ↦ show Function.update ω j z i.val =
      ω i.val from Function.update_of_ne i.property z ω

/-- Group homomorphism `({i : ι // i ≠ j} → Ω₀) → H →* Equiv.Perm (ι → Ω₀)` acting on the
`j`-th coordinate independently along each coordinate-`j` fiber. -/
@[expose] def cubeCoordHom {ι : Type w} {Ω₀ : Type u} [DecidableEq ι]
    (H : Subgroup (_root_.Equiv.Perm Ω₀)) (j : ι) :
    (({i : ι // i ≠ j} → Ω₀) → H) →* _root_.Equiv.Perm (ι → Ω₀) where
  toFun α :=
    { toFun ω := Function.update ω j ((α (cubeFiberProj j ω)).val (ω j)),
      invFun ω := Function.update ω j ((α (cubeFiberProj j ω)).val.symm (ω j)),
      left_inv ω := by dsimp only; rw [cubeFiberProj_update_self, Function.update_idem]; simp
      right_inv ω := by dsimp only; rw [cubeFiberProj_update_self, Function.update_idem]; simp }
  map_one' := by ext ω i; by_cases hi : i = j <;> simp [hi]
  map_mul' α β := by
    ext ω i; by_cases hi : i = j
    · subst hi; simp [cubeFiberProj_update_self]
    · simp [hi]

/-- Evaluation of `PaperLib.Equiv.Perm.cubeCoordHom` at the updated coordinate `j`. -/
@[simp] theorem cubeCoordHom_apply_same {ι : Type w} {Ω₀ : Type u} [DecidableEq ι]
    (H : Subgroup (_root_.Equiv.Perm Ω₀)) (j : ι)
    (α : ({i : ι // i ≠ j} → Ω₀) → H) (ω : ι → Ω₀) :
    cubeCoordHom H j α ω j = (α (cubeFiberProj j ω)).val (ω j) := Function.update_self j _ ω

/-- Evaluation of `PaperLib.Equiv.Perm.cubeCoordHom` at any coordinate `i ≠ j`. -/
@[simp] theorem cubeCoordHom_apply_of_ne {ι : Type w} {Ω₀ : Type u} [DecidableEq ι]
    (H : Subgroup (_root_.Equiv.Perm Ω₀)) (j : ι)
    (α : ({i : ι // i ≠ j} → Ω₀) → H) (ω : ι → Ω₀) {i : ι} (hi : i ≠ j) :
    cubeCoordHom H j α ω i = ω i := Function.update_of_ne hi _ ω

/-- The fiberwise coordinate action `PaperLib.Equiv.Perm.cubeCoordHom H j` is injective. -/
theorem cubeCoordHom_injective {ι : Type w} {Ω₀ : Type u} [DecidableEq ι]
    (H : Subgroup (_root_.Equiv.Perm Ω₀)) (j : ι) :
    Function.Injective (cubeCoordHom H j) := fun α β hαβ ↦
  funext fun y ↦ Subtype.ext (_root_.Equiv.ext fun z ↦ by
    let ω : ι → Ω₀ := fun i ↦ if hi : i = j then z else y ⟨i, hi⟩
    have hfib : cubeFiberProj j ω = y := funext fun ⟨i, hi⟩ ↦ by simp [ω, hi]
    simpa [hfib, ω] using congrFun (_root_.Equiv.congr_fun hαβ ω) j)

/-- Coordinate-`j` fiberwise product subgroup `Γ_j ≤ Equiv.Perm (ι → Ω₀)`. -/
@[expose] def cubeCoordSubgroup {ι : Type w} {Ω₀ : Type u} [DecidableEq ι]
    (H : Subgroup (_root_.Equiv.Perm Ω₀)) (j : ι) :
    Subgroup (_root_.Equiv.Perm (ι → Ω₀)) :=
  (cubeCoordHom H j).range

/-- Induced permutation action `Equiv.Perm β →* Equiv.Perm (α ↪ β)` by post-composition. -/
@[expose] def embeddingPermHom (α : Type u) (β : Type v) :
    _root_.Equiv.Perm β →* _root_.Equiv.Perm (α ↪ β) where
  toFun g := _root_.Equiv.embeddingCongr (_root_.Equiv.refl α) g
  map_one' := _root_.Equiv.embeddingCongr_refl
  map_mul' _ _ := _root_.Equiv.ext fun _ ↦ Function.Embedding.ext fun _ ↦ rfl

/-- Pointwise evaluation of `PaperLib.Equiv.Perm.embeddingPermHom`. -/
@[simp] theorem embeddingPermHom_apply_apply (α : Type u) (β : Type v)
    (g : _root_.Equiv.Perm β) (x : α ↪ β) (a : α) :
    embeddingPermHom α β g x a = g (x a) := (rfl)

/-- Injectivity at coordinate `j₀` forces injectivity of `cubeFiberProj j` for every `j ≠ j₀`. -/
theorem injective_cubeFiberProj_of_injective_coord {ι : Type w} {Ω₀ : Type u} {t : ℕ}
    {y : Fin t → (ι → Ω₀)} {j₀ : ι} (hinj : Function.Injective fun r : Fin t ↦ y r j₀)
    {j : ι} (hj : j ≠ j₀) :
    Function.Injective fun r : Fin t ↦ cubeFiberProj j (y r) :=
  fun _ _ heq ↦ hinj (congrFun heq ⟨j₀, hj.symm⟩)

/-- Injectivity at coordinate `0` forces injectivity of `cubeFiberProj j` for every `j ≠ 0`. -/
theorem injective_cubeFiberProj_of_injective_coordZero {ι : Type w} {Ω₀ : Type u} [Zero ι]
    {t : ℕ} {y : Fin t → (ι → Ω₀)} (hinj : Function.Injective fun r : Fin t ↦ y r 0)
    {j : ι} (hj : j ≠ 0) :
    Function.Injective fun r : Fin t ↦ cubeFiberProj j (y r) :=
  injective_cubeFiberProj_of_injective_coord hinj hj

/-- Composite cube permutation along a coordinate schedule `L : List ι` from a tuple of subgroup
elements `g : ∀ k : Fin L.length, cubeCoordSubgroup H (L.get k)`. -/
@[expose] def cubeWalkPerm {ι : Type w} {Ω₀ : Type u} [DecidableEq ι]
    (H : Subgroup (_root_.Equiv.Perm Ω₀)) (L : List ι)
    (g : ∀ k : Fin L.length, cubeCoordSubgroup H (L.get k)) :
    _root_.Equiv.Perm (ι → Ω₀) :=
  (List.ofFn fun k ↦ (g k).val).reverse.prod

/-- Transition probability of a coordinate walk along `L` from `x : Fin t ↪ (ι → Ω₀)` to
`y : Fin t → (ι → Ω₀)`. -/
@[expose] noncomputable def cubeWalkProb {ι : Type w} {Ω₀ : Type u} [DecidableEq ι]
    (H : Subgroup (_root_.Equiv.Perm Ω₀)) (L : List ι) {t : ℕ}
    (x : Fin t ↪ (ι → Ω₀)) (y : Fin t → (ι → Ω₀)) : ℝ :=
  ({g : ∀ k : Fin L.length, cubeCoordSubgroup H (L.get k) |
      (fun r ↦ cubeWalkPerm H L g (x r)) = y}.ncard : ℝ) /
    (Nat.card (∀ k : Fin L.length, cubeCoordSubgroup H (L.get k)) : ℝ)

/-- Transition probability of a coordinate walk along `L` from `x` to `y` on `Fin t ↪ (ι → Ω₀)`. -/
@[expose] noncomputable def cubeWalkInjProb {ι : Type w} {Ω₀ : Type u} [DecidableEq ι]
    (H : Subgroup (_root_.Equiv.Perm Ω₀)) (L : List ι) {t : ℕ}
    (x y : Fin t ↪ (ι → Ω₀)) : ℝ :=
  ({g : ∀ k : Fin L.length, cubeCoordSubgroup H (L.get k) |
      embeddingPermHom (Fin t) (ι → Ω₀) (cubeWalkPerm H L g) x = y}.ncard : ℝ) /
    (Nat.card (∀ k : Fin L.length, cubeCoordSubgroup H (L.get k)) : ℝ)

/-- Recursive hybrid-separation condition along a coordinate schedule `L : List ι`. -/
@[expose] def IsHybridSeparating {ι : Type w} {Ω₀ : Type u} [DecidableEq ι] {t : ℕ}
    (x y : Fin t → (ι → Ω₀)) : List ι → Prop
  | [] => True
  | j :: L => (Function.Injective fun r : Fin t ↦ cubeFiberProj j (x r)) ∧
      IsHybridSeparating (fun r ↦ Function.update (x r) j (y r j)) y L

/-- Unitary averaging operator on `EuclideanSpace ℂ (Fin t ↪ (ι → Ω₀))` along `L : List ι`. -/
noncomputable def cubeWalkAvg {ι : Type w} {Ω₀ : Type u} [Fintype ι] [DecidableEq ι] [Fintype Ω₀]
    (H : Subgroup (_root_.Equiv.Perm Ω₀)) (t : ℕ) (L : List ι)
    (v : EuclideanSpace ℂ (Fin t ↪ (ι → Ω₀))) :
    EuclideanSpace ℂ (Fin t ↪ (ι → Ω₀)) := by
  classical
  let _ : Fintype (∀ k : Fin L.length, cubeCoordSubgroup H (L.get k)) := Fintype.ofFinite _
  exact ((Nat.card (∀ k : Fin L.length, cubeCoordSubgroup H (L.get k)) : ℂ)⁻¹) •
    ∑ g : ∀ k : Fin L.length, cubeCoordSubgroup H (L.get k),
      ContRepresentation.ofPerm (embeddingPermHom (Fin t) (ι → Ω₀)) ((cubeWalkPerm H L g)⁻¹) v

end

end Equiv.Perm

end PaperLib

/-! ### 2. Private Markov-walk combinatorics and Schur contraction -/

section CubeWalkAux

open PaperLib.Equiv.Perm

private abbrev Cube (ι : Type w) (Ω₀ : Type u) : Type (max w u) := ι → Ω₀
private abbrev CoordFamily {ι : Type w} {Ω₀ : Type u}
    (H : Subgroup (Equiv.Perm Ω₀)) (j : ι) : Type (max w u) :=
  ({i : ι // i ≠ j} → Ω₀) → H
private abbrev WalkFamily {ι : Type w} {Ω₀ : Type u}
    (H : Subgroup (Equiv.Perm Ω₀)) (L : List ι) : Type (max w u) :=
  ∀ k : Fin L.length, CoordFamily H (L.get k)
private abbrev SubWalk {ι : Type w} {Ω₀ : Type u} [DecidableEq ι]
    (H : Subgroup (Equiv.Perm Ω₀)) (L : List ι) : Type (max w u) :=
  ∀ k : Fin L.length, cubeCoordSubgroup H (L.get k)
private abbrev embAct (ι : Type w) (Ω₀ : Type u) (t : ℕ) :=
  embeddingPermHom (Fin t) (Cube ι Ω₀)

variable {ι : Type w} {Ω₀ : Type u}

private noncomputable def cubeCoordEquiv [DecidableEq ι]
    (H : Subgroup (Equiv.Perm Ω₀)) (j : ι) : CoordFamily H j ≃* cubeCoordSubgroup H j :=
  MonoidHom.ofInjective (cubeCoordHom_injective H j)
private theorem ncard_setOf_eq_card {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    {a : α | P a}.ncard = ((Finset.univ : Finset α).filter P).card :=
  Set.ncard_coe_finset _ ▸ congrArg Set.ncard (Set.ext fun _ ↦ by simp)
private theorem card_filter_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (P : α → Prop) [DecidablePred P] [DecidablePred fun b ↦ P (e.symm b)] :
    ((Finset.univ : Finset α).filter P).card =
      ((Finset.univ : Finset β).filter fun b ↦ P (e.symm b)).card := by
  simp_rw [Finset.card_filter, ← Equiv.sum_comp e.symm]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
private theorem card_filter_equiv_prod {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (e : α ≃ β × γ) (P : α → Prop) [DecidablePred P]
    [∀ b, DecidablePred fun c ↦ P (e.symm (b, c))] :
    ((Finset.univ : Finset α).filter P).card =
      ∑ b : β, ((Finset.univ : Finset γ).filter fun c ↦ P (e.symm (b, c))).card := by
  simp_rw [Finset.card_filter, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
private theorem two_mul_card_lt_pairs_le_sq (t : ℕ) :
    2 * ((Finset.univ : Finset (Fin t × Fin t)).filter fun p ↦ p.1.val < p.2.val).card ≤ t ^ 2 := by
  let S₁ : Finset (Fin t × Fin t) := Finset.univ.filter fun p ↦ p.1.val < p.2.val
  let S₂ : Finset (Fin t × Fin t) := Finset.univ.filter fun p ↦ p.2.val < p.1.val
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hcard : S₂.card = S₁.card := card_filter_equiv (Equiv.prodComm (Fin t) (Fin t)) _
  have hu := Finset.card_le_univ (S₁ ∪ S₂)
  rwa [Finset.card_union_of_disjoint hdisj, hcard, ← two_mul, Fintype.card_prod,
    Fintype.card_fin, ← sq] at hu
private theorem two_mul_card_not_injective_le {α β : Type*} [Fintype α] [DecidableEq β] {t : ℕ}
    (f : α → Fin t → β) {M : ℕ} (hpair : ∀ {r₁ r₂ : Fin t}, r₁ ≠ r₂ →
      M * ((Finset.univ : Finset α).filter fun a ↦ f a r₁ = f a r₂).card ≤ Fintype.card α) :
    2 * M * ((Finset.univ : Finset α).filter fun a ↦ ¬ Function.Injective (f a)).card ≤
      t ^ 2 * Fintype.card α := by classical
  let Pairs : Finset (Fin t × Fin t) := Finset.univ.filter fun p ↦ p.1.val < p.2.val
  let BadPair (p : Fin t × Fin t) : Finset α := Finset.univ.filter fun a ↦ f a p.1 = f a p.2
  have hsub : ((Finset.univ : Finset α).filter fun a ↦ ¬ Function.Injective (f a)) ⊆
      Pairs.biUnion BadPair := fun a ha ↦ by
    have hnot := (Finset.mem_filter.mp ha).2; unfold Function.Injective at hnot; push Not at hnot
    obtain ⟨r₁, r₂, heq, hne⟩ := hnot
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact Finset.mem_biUnion.mpr ⟨(r₁, r₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ a, heq⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨(r₂, r₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ a, heq.symm⟩⟩
  have hp_le : M * (Pairs.biUnion BadPair).card ≤ Pairs.card * Fintype.card α := by
    refine (Nat.mul_le_mul_left M Finset.card_biUnion_le).trans ?_
    rw [Finset.mul_sum, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun p hp ↦
      hpair fun h ↦ lt_irrefl _ (congrArg Fin.val h ▸ (Finset.mem_filter.mp hp).2)
  exact (mul_assoc 2 M _ ▸ Nat.mul_le_mul_left 2
    ((Nat.mul_le_mul_left M (Finset.card_le_card hsub)).trans hp_le)).trans
    (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (two_mul_card_lt_pairs_le_sq t))
private theorem card_hit_transitive [Fintype Ω₀] [DecidableEq Ω₀] (H : Subgroup (Equiv.Perm Ω₀))
    [Fintype H] (htrans : ∀ a b : Ω₀, ∃ h ∈ H, h a = b) (a b : Ω₀) :
    Fintype.card Ω₀ * ((Finset.univ : Finset H).filter fun h : H ↦ h.val a = b).card =
      Fintype.card H := by
  have hcongr (b₁ b₂ : Ω₀) : ((Finset.univ : Finset H).filter fun h : H ↦ h.val a = b₁).card =
      ((Finset.univ : Finset H).filter fun h : H ↦ h.val a = b₂).card := by
    obtain ⟨g₀, hg₀_mem, hg₀_eq⟩ := htrans b₁ b₂; let gH : H := ⟨g₀, hg₀_mem⟩
    rw [card_filter_equiv ⟨(gH * ·), (gH⁻¹ * ·), inv_mul_cancel_left gH, mul_inv_cancel_left gH⟩]
    congr 1; ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change g₀.symm (h.val a) = b₁ ↔ h.val a = b₂; rw [Equiv.symm_apply_eq, hg₀_eq]
  have hfib := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset H))
    (t := (Finset.univ : Finset Ω₀)) (f := fun h : H ↦ h.val a) (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_univ, ← Finset.sum_congr rfl fun c _ ↦ hcongr b c, Finset.sum_const,
    Finset.card_univ, smul_eq_mul] at hfib; exact hfib.symm
private theorem card_pair_collision_le [Fintype ι] [DecidableEq ι] [Fintype Ω₀] [DecidableEq Ω₀]
    (H : Subgroup (Equiv.Perm Ω₀)) [Fintype H] (htrans : ∀ a b : Ω₀, ∃ h ∈ H, h a = b) (j : ι)
    {ω₁ ω₂ : Cube ι Ω₀} (hne : ω₁ ≠ ω₂) :
    Fintype.card Ω₀ * ((Finset.univ : Finset (CoordFamily H j)).filter
        fun α ↦ cubeCoordHom H j α ω₁ j = cubeCoordHom H j α ω₂ j).card ≤
      Fintype.card (CoordFamily H j) := by classical
  let y₁ := cubeFiberProj j ω₁; let y₂ := cubeFiberProj j ω₂
  by_cases hy : y₁ = y₂
  · have hωj_ne : ω₁ j ≠ ω₂ j := fun hj_eq ↦
      hne (funext fun i ↦ if hij : i = j then hij ▸ hj_eq else congrFun hy ⟨i, hij⟩)
    rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun α _ h ↦ by
      rw [cubeCoordHom_apply_same, cubeCoordHom_apply_same] at h
      change (α y₁).val (ω₁ j) = (α y₂).val (ω₂ j) at h; rw [hy] at h
      exact hωj_ne ((α y₂).val.injective h)), mul_zero]; exact Nat.zero_le _
  · let esplit : CoordFamily H j ≃ ({y : {i : ι // i ≠ j} → Ω₀ // y ≠ y₂} → H) × H :=
      ⟨fun α ↦ (fun y ↦ α y.val, α y₂), fun p y ↦ if h : y = y₂ then p.2 else p.1 ⟨y, h⟩,
        fun _ ↦ funext fun y ↦ by dsimp; split_ifs with h <;> simp [h],
        fun _ ↦ Prod.ext (funext fun y ↦ by simp [y.property]) (by simp)⟩
    rw [card_filter_equiv_prod esplit, Fintype.card_congr esplit, Fintype.card_prod, Finset.mul_sum]
    have hterm (rest) : Fintype.card Ω₀ * ((Finset.univ : Finset H).filter fun h : H ↦
        cubeCoordHom H j (esplit.symm (rest, h)) ω₁ j =
          cubeCoordHom H j (esplit.symm (rest, h)) ω₂ j).card = Fintype.card H := by
      simp only [cubeCoordHom_apply_same, esplit, y₁, y₂, hy, ↓reduceDIte, Equiv.coe_fn_symm_mk]
      simpa only [eq_comm] using card_hit_transitive H htrans (ω₂ j) ((rest ⟨y₁, hy⟩).val (ω₁ j))
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul, le_rfl]
private theorem card_hit_tuple_of_injective_fiberProj [Fintype ι] [DecidableEq ι] [Fintype Ω₀]
    [DecidableEq Ω₀] (H : Subgroup (Equiv.Perm Ω₀)) [Fintype H]
    (htrans : ∀ a b : Ω₀, ∃ h ∈ H, h a = b) (j : ι) {t : ℕ} {x : Fin t → Cube ι Ω₀}
    (hinj : Function.Injective fun r : Fin t ↦ cubeFiberProj j (x r)) (c : Fin t → Ω₀) :
    (Fintype.card Ω₀) ^ t * ((Finset.univ : Finset (CoordFamily H j)).filter
        fun α ↦ ∀ r : Fin t, cubeCoordHom H j α (x r) j = c r).card =
      Fintype.card (CoordFamily H j) := by classical
  let f : Fin t ↪ ({i : ι // i ≠ j} → Ω₀) := ⟨fun r ↦ cubeFiberProj j (x r), hinj⟩
  have hmem (r) : f r ∈ Set.range f := ⟨r, rfl⟩
  have hback (r) : f.toEquivRange.symm ⟨f r, hmem r⟩ = r :=
    f.injective (congrArg Subtype.val (f.toEquivRange.apply_symm_apply ⟨f r, hmem r⟩))
  let esplit : CoordFamily H j ≃
      ({y : {i : ι // i ≠ j} → Ω₀ // y ∉ Set.range f} → H) × (Fin t → H) :=
    ⟨fun α ↦ (fun y ↦ α y.val, fun r ↦ α (f r)),
      fun p y ↦ if hy : y ∈ Set.range f then p.2 (f.toEquivRange.symm ⟨y, hy⟩) else p.1 ⟨y, hy⟩,
      fun α ↦ funext fun y ↦ by
        dsimp; split_ifs with hy
        · obtain ⟨r, rfl⟩ := hy; exact congrArg (fun r ↦ α (f r)) (hback r)
        · rfl,
      fun _ ↦ Prod.ext (funext fun y ↦ by simp [y.property])
          (funext fun r ↦ by simp [hmem r, hback r])⟩
  rw [card_filter_equiv_prod esplit, Fintype.card_congr esplit, Fintype.card_prod, Finset.mul_sum]
  have hterm (rest) : (Fintype.card Ω₀) ^ t * ((Finset.univ : Finset (Fin t → H)).filter
      fun htup ↦ ∀ r : Fin t, cubeCoordHom H j (esplit.symm (rest, htup)) (x r) j = c r).card =
      Fintype.card (Fin t → H) := by
    rw [show ((Finset.univ : Finset (Fin t → H)).filter fun htup ↦
        ∀ r : Fin t, cubeCoordHom H j (esplit.symm (rest, htup)) (x r) j = c r) =
        Fintype.piFinset fun r : Fin t ↦ (Finset.univ : Finset H).filter
          fun h ↦ h.val (x r j) = c r from Finset.ext fun htup ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
        cubeCoordHom_apply_same]
      exact forall_congr' fun r ↦ by
        change ((esplit.symm (rest, htup)) (f r)).val (x r j) = c r ↔ _
        simp [esplit, hback r],
      Fintype.card_piFinset, Fintype.card_pi,
      show Fintype.card Ω₀ ^ t = ∏ _r : Fin t, Fintype.card Ω₀ by simp, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r _ ↦ card_hit_transitive H htrans (x r j) (c r)
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul]
private def walkConsEquiv (H : Subgroup (Equiv.Perm Ω₀)) (j : ι) (L : List ι) :
    (CoordFamily H j × WalkFamily H L) ≃ WalkFamily H (j :: L) where
  toFun p k := Fin.cases p.1 (fun i ↦ p.2 i) k
  invFun γ := (γ 0, fun i ↦ γ i.succ)
  left_inv _ := Prod.ext rfl (funext fun _ ↦ rfl)
  right_inv _ := funext fun k ↦ Fin.cases rfl (fun _ ↦ rfl) k
private def walkPerm [DecidableEq ι] (H : Subgroup (Equiv.Perm Ω₀)) :
    (L : List ι) → WalkFamily H L → Equiv.Perm (Cube ι Ω₀)
  | [], _ => 1
  | j :: L, γ => walkPerm H L (fun i ↦ γ i.succ) * cubeCoordHom H j (γ 0)
@[simp] private theorem walkPerm_nil [DecidableEq ι] (H : Subgroup (Equiv.Perm Ω₀))
    (γ : WalkFamily H ([] : List ι)) : walkPerm H ([] : List ι) γ = 1 := rfl
@[simp] private theorem walkPerm_walkConsEquiv [DecidableEq ι] (H : Subgroup (Equiv.Perm Ω₀))
    (j : ι) (L : List ι) (α : CoordFamily H j) (γ : WalkFamily H L) :
    walkPerm H (j :: L) (walkConsEquiv H j L (α, γ)) = walkPerm H L γ * cubeCoordHom H j α := (rfl)
private theorem walkPerm_apply_of_notMem [DecidableEq ι] (H : Subgroup (Equiv.Perm Ω₀)) :
    ∀ (L : List ι) (γ : WalkFamily H L) (ω : Cube ι Ω₀) {i : ι}, i ∉ L → walkPerm H L γ ω i = ω i
  | [], _, _, _, _ => rfl
  | j :: L, γ, ω, i, hi => by
    rw [List.mem_cons, not_or] at hi
    change walkPerm H L (fun k ↦ γ k.succ) (cubeCoordHom H j (γ 0) ω) i = ω i
    rw [walkPerm_apply_of_notMem H L _ _ hi.2, cubeCoordHom_apply_of_ne H j (γ 0) ω hi.1]
private def walkAppendEquiv (H : Subgroup (Equiv.Perm Ω₀)) :
    (L₁ L₂ : List ι) → (WalkFamily H L₁ × WalkFamily H L₂) ≃ WalkFamily H (L₁ ++ L₂)
  | [], _ => ⟨(·.2), fun γ ↦ (fun k ↦ Fin.elim0 k, γ),
      fun _ ↦ Prod.ext (funext fun k ↦ Fin.elim0 k) rfl, fun _ ↦ rfl⟩
  | j :: L₁, L₂ => ((Equiv.symm (walkConsEquiv H j L₁)).prodCongr (Equiv.refl _)).trans
      ((Equiv.prodAssoc _ _ _).trans (((Equiv.refl _).prodCongr (walkAppendEquiv H L₁ L₂)).trans
        (walkConsEquiv H j (L₁ ++ L₂))))
private theorem walkPerm_walkAppendEquiv [DecidableEq ι] (H : Subgroup (Equiv.Perm Ω₀)) :
    ∀ (L₁ L₂ : List ι) (γ₁ : WalkFamily H L₁) (γ₂ : WalkFamily H L₂),
      walkPerm H (L₁ ++ L₂) (walkAppendEquiv H L₁ L₂ (γ₁, γ₂)) = walkPerm H L₂ γ₂ * walkPerm H L₁ γ₁
  | [], _, _, _ => by simp [walkAppendEquiv]
  | j :: L₁, L₂, γ₁, γ₂ => by
    change walkPerm H (L₁ ++ L₂) (walkAppendEquiv H L₁ L₂ (fun i ↦ γ₁ i.succ, γ₂)) *
      cubeCoordHom H j (γ₁ 0) = _
    rw [walkPerm_walkAppendEquiv H L₁ L₂, mul_assoc]; rfl
private theorem card_pair_collision_walk_le [Fintype ι] [DecidableEq ι] [Fintype Ω₀]
    [DecidableEq Ω₀] (H : Subgroup (Equiv.Perm Ω₀)) [Fintype H]
    (htrans : ∀ a b : Ω₀, ∃ h ∈ H, h a = b) :
    ∀ (L : List ι) (_ : L.Nodup) {ω₁ ω₂ : Cube ι Ω₀} (_ : ω₁ ≠ ω₂),
      (Fintype.card Ω₀) ^ L.length * ((Finset.univ : Finset (WalkFamily H L)).filter
          fun γ ↦ ∀ i ∈ L, walkPerm H L γ ω₁ i = walkPerm H L γ ω₂ i).card ≤
        Fintype.card (WalkFamily H L)
  | [], _, _, _, _ => by simp only [List.length_nil, pow_zero, one_mul]; exact Finset.card_le_univ _
  | j :: L, hnodup, ω₁, ω₂, hne => by classical
    rw [List.nodup_cons] at hnodup; let ec := (walkConsEquiv H j L).symm
    rw [card_filter_equiv_prod ec, Fintype.card_congr ec, Fintype.card_prod,
      List.length_cons, pow_succ', mul_assoc, Finset.mul_sum]
    let G0 : Finset (CoordFamily H j) :=
      Finset.univ.filter fun α ↦ cubeCoordHom H j α ω₁ j = cubeCoordHom H j α ω₂ j
    have hsum_sub : (∑ α : CoordFamily H j, (Fintype.card Ω₀) ^ L.length *
        ((Finset.univ : Finset (WalkFamily H L)).filter fun γ' ↦ ∀ i ∈ j :: L,
          walkPerm H (j :: L) (ec.symm (α, γ')) ω₁ i =
            walkPerm H (j :: L) (ec.symm (α, γ')) ω₂ i).card) ≤
        ∑ _α ∈ G0, Fintype.card (WalkFamily H L) := by
      rw [← Finset.sum_subset (Finset.subset_univ G0)]
      · refine Finset.sum_le_sum fun α _ ↦ (Nat.mul_le_mul_left _ (Finset.card_le_card
          fun γ' hγ' ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ by
            simpa only [ec, Equiv.symm_symm, walkPerm_walkConsEquiv, Equiv.Perm.mul_apply] using
              (Finset.mem_filter.mp hγ').2 i (List.mem_cons_of_mem j hi)⟩)).trans
          (card_pair_collision_walk_le H htrans L hnodup.2 fun heq ↦
            hne ((cubeCoordHom H j α).injective heq))
      · intro α _ hα; rw [Finset.mem_filter, not_and] at hα
        rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun γ' _ hall ↦ by
          have hj := hall j List.mem_cons_self; dsimp only [ec, Equiv.symm_symm] at hj
          rw [walkPerm_walkConsEquiv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
            walkPerm_apply_of_notMem H L _ _ hnodup.1,
            walkPerm_apply_of_notMem H L _ _ hnodup.1] at hj
          exact hα (Finset.mem_univ α) hj), mul_zero]
    exact (Nat.mul_le_mul_left (Fintype.card Ω₀) hsum_sub).trans
      (by rw [Finset.sum_const, smul_eq_mul, ← mul_assoc]
          exact Nat.mul_le_mul_right _ (card_pair_collision_le H htrans j hne))
private theorem card_pair_collision_walk_append_right [Fintype ι] [DecidableEq ι] [Fintype Ω₀]
    [DecidableEq Ω₀] (H : Subgroup (Equiv.Perm Ω₀)) [Fintype H]
    (htrans : ∀ a b : Ω₀, ∃ h ∈ H, h a = b) (A B : List ι) (hB : B.Nodup)
    {ω₁ ω₂ : Cube ι Ω₀} (hne : ω₁ ≠ ω₂) :
    (Fintype.card Ω₀) ^ B.length * ((Finset.univ : Finset (WalkFamily H (A ++ B))).filter
        fun γ ↦ ∀ i ∈ B, walkPerm H (A ++ B) γ ω₁ i = walkPerm H (A ++ B) γ ω₂ i).card ≤
      Fintype.card (WalkFamily H (A ++ B)) := by
  let ea := (walkAppendEquiv H A B).symm
  rw [card_filter_equiv_prod ea, Fintype.card_congr ea, Fintype.card_prod, Finset.mul_sum]
  refine (Finset.sum_le_sum fun γ_a _ ↦ ?_).trans
    (by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul])
  rw [show ((Finset.univ : Finset (WalkFamily H B)).filter fun γ_b ↦ ∀ i ∈ B,
      walkPerm H (A ++ B) (ea.symm (γ_a, γ_b)) ω₁ i =
        walkPerm H (A ++ B) (ea.symm (γ_a, γ_b)) ω₂ i) =
      ((Finset.univ : Finset (WalkFamily H B)).filter fun γ_b ↦ ∀ i ∈ B,
        walkPerm H B γ_b (walkPerm H A γ_a ω₁) i = walkPerm H B γ_b (walkPerm H A γ_a ω₂) i) from
    Finset.ext fun γ_b ↦ by simp [ea, walkPerm_walkAppendEquiv]]
  exact card_pair_collision_walk_le H htrans B hB fun heq ↦ hne ((walkPerm H A γ_a).injective heq)
private theorem card_not_sep_walk_le [Fintype ι] [DecidableEq ι] [Fintype Ω₀] [DecidableEq Ω₀]
    (H : Subgroup (Equiv.Perm Ω₀)) [Fintype H] (htrans : ∀ a b : Ω₀, ∃ h ∈ H, h a = b)
    (L : List ι) (hnodup : L.Nodup) {t : ℕ} (x : Fin t ↪ Cube ι Ω₀) :
    2 * (Fintype.card Ω₀) ^ L.length * ((Finset.univ : Finset (WalkFamily H L)).filter fun γ ↦
        ¬ Function.Injective fun r : Fin t ↦ fun k : {i : ι // i ∈ L} ↦
          walkPerm H L γ (x r) k.val).card ≤ t ^ 2 * Fintype.card (WalkFamily H L) := by
  refine two_mul_card_not_injective_le
    (fun (γ : WalkFamily H L) (r : Fin t) (k : {i : ι // i ∈ L}) ↦ walkPerm H L γ (x r) k.val)
    fun {r₁ r₂} hne ↦ ?_
  simpa only [funext_iff, Subtype.forall] using
    card_pair_collision_walk_le H htrans L hnodup (x.injective.ne hne)
private def hybridStepAux [DecidableEq ι] {t : ℕ} (x₀ y : Fin t → Cube ι Ω₀) :
    Finset ι → List ι → Prop
  | _, [] => True
  | s, j :: L => (Function.Injective fun r : Fin t ↦
      cubeFiberProj j (fun i ↦ if i ∈ s then y r i else x₀ r i)) ∧ hybridStepAux x₀ y (insert j s) L
private theorem isHybridSeparating_of_hybridStepAux [DecidableEq ι] {t : ℕ}
    (x₀ y : Fin t → Cube ι Ω₀) : ∀ (s : Finset ι) (L : List ι) (x : Fin t → Cube ι Ω₀),
      (∀ r : Fin t, ∀ i : ι, x r i = if i ∈ s then y r i else x₀ r i) →
      hybridStepAux x₀ y s L → IsHybridSeparating x y L
  | _, [], _, _, _ => trivial
  | s, j :: L, x, hx, ⟨hinj, hnext⟩ =>
    ⟨(funext fun r ↦ funext (hx r) : x = _) ▸ hinj,
      isHybridSeparating_of_hybridStepAux x₀ y (insert j s) L _ (fun r i ↦ by
        by_cases hij : i = j <;> simp [Function.update_of_ne, hx r i, hij]) hnext⟩
private theorem hybridStepAux_of_pair [DecidableEq ι] {t : ℕ} (x y : Fin t → Cube ι Ω₀)
    (u₁ u₂ : Finset ι)
    (hsep : Function.Injective fun r : Fin t ↦
      ((fun i : u₁ ↦ x r i.val), (fun i : u₂ ↦ y r i.val))) :
    ∀ (L : List ι) (s : Finset ι), (∀ j ∈ L, j ∉ u₁ ∧ j ∉ u₂) →
      Disjoint u₁ s → u₂ ⊆ s → hybridStepAux x y s L
  | [], _, _, _, _ => trivial
  | j :: L, s, hL, hdisj, hsub =>
    ⟨fun _ _ heq ↦ hsep (Prod.ext
      (funext fun ⟨i, hi⟩ ↦ by
        simpa [Finset.disjoint_left.mp hdisj hi] using
          congrFun heq ⟨i, fun h ↦ (hL j List.mem_cons_self).1 (h ▸ hi)⟩)
      (funext fun ⟨i, hi⟩ ↦ by
        simpa [hsub hi] using
          congrFun heq ⟨i, fun h ↦ (hL j List.mem_cons_self).2 (h ▸ hi)⟩)),
      hybridStepAux_of_pair x y u₁ u₂ hsep L (insert j s)
        (fun k hk ↦ hL k (List.mem_cons_of_mem j hk))
        (Finset.disjoint_insert_right.mpr ⟨(hL j List.mem_cons_self).1, hdisj⟩)
        (hsub.trans (Finset.subset_insert j s))⟩
private theorem hybridStepAux_append [DecidableEq ι] {t : ℕ} (x y : Fin t → Cube ι Ω₀) :
    ∀ (L₁ L₂ : List ι) (s : Finset ι), hybridStepAux x y s L₁ →
      hybridStepAux x y (s ∪ L₁.toFinset) L₂ → hybridStepAux x y s (L₁ ++ L₂)
  | [], _, _, _, h₂ => by simpa using h₂
  | j :: L₁, L₂, s, ⟨hj, h₁⟩, h₂ =>
    ⟨hj, hybridStepAux_append x y L₁ L₂ (insert j s) h₁
      (by rw [Finset.insert_union]; simpa only [List.toFinset_cons, Finset.union_insert] using h₂)⟩
private theorem threeBlock_isHybridSeparating [DecidableEq ι] (A B C : List ι)
    (hAB_disj : List.Disjoint A B) (hAC_disj : List.Disjoint A C) (hBC_disj : List.Disjoint B C)
    {t : ℕ} {x₁ y : Fin t → Cube ι Ω₀}
    (hx₁ : Function.Injective fun r : Fin t ↦ fun i : (A ++ B).toFinset ↦ x₁ r i.val)
    (hy₂ : Function.Injective fun r : Fin t ↦ fun i : (C ++ A).toFinset ↦ y r i.val)
    (hmid : Function.Injective fun r : Fin t ↦
      ((fun i : B.toFinset ↦ x₁ r i.val), (fun i : C.toFinset ↦ y r i.val))) :
    IsHybridSeparating x₁ y (C ++ A ++ B) :=
  isHybridSeparating_of_hybridStepAux x₁ y ∅ (C ++ A ++ B) x₁ (fun _ _ ↦ by simp)
    (hybridStepAux_append x₁ y (C ++ A) B ∅ (hybridStepAux_append x₁ y C A ∅
      (hybridStepAux_of_pair x₁ y (A ++ B).toFinset ∅
        (fun _ _ heq ↦ hx₁ (congrArg Prod.fst heq)) C ∅
        (fun _ hc ↦ ⟨fun hm ↦ (List.mem_append.mp (List.mem_toFinset.mp hm)).elim
          (fun ha ↦ hAC_disj ha hc) (fun hb ↦ hBC_disj hb hc), by simp⟩)
        (Finset.disjoint_empty_right _) (Finset.Subset.refl _))
      (hybridStepAux_of_pair x₁ y B.toFinset C.toFinset hmid A (∅ ∪ C.toFinset)
        (fun _ ha ↦ ⟨fun h ↦ hAB_disj ha (List.mem_toFinset.mp h),
          fun h ↦ hAC_disj ha (List.mem_toFinset.mp h)⟩)
        (Finset.disjoint_iff_ne.mpr fun _ hb _ hc h ↦ by
          simp only [Finset.empty_union, List.mem_toFinset] at hb hc
          exact hBC_disj hb (h ▸ hc)) (by simp)))
      (hybridStepAux_of_pair x₁ y ∅ (C ++ A).toFinset
        (fun _ _ heq ↦ hy₂ (congrArg Prod.snd heq)) B (∅ ∪ (C ++ A).toFinset)
        (fun _ hb ↦ ⟨by simp, fun hm ↦ (List.mem_append.mp (List.mem_toFinset.mp hm)).elim
          (fun hc ↦ hBC_disj hb hc) (fun ha ↦ hAB_disj ha hb)⟩)
        (Finset.disjoint_empty_left _) (by simp)))
private theorem card_hit_walk_of_isHybridSeparating [Fintype ι] [DecidableEq ι] [Fintype Ω₀]
    [DecidableEq Ω₀] (H : Subgroup (Equiv.Perm Ω₀)) [Fintype H]
    (htrans : ∀ a b : Ω₀, ∃ h ∈ H, h a = b) {t : ℕ} :
    ∀ (L : List ι) (_ : L.Nodup) (x y : Fin t → Cube ι Ω₀)
      (_ : ∀ r : Fin t, ∀ i : ι, i ∉ L → x r i = y r i) (_ : IsHybridSeparating x y L),
      (Fintype.card Ω₀) ^ (L.length * t) * ((Finset.univ : Finset (WalkFamily H L)).filter
          fun γ ↦ (fun r ↦ walkPerm H L γ (x r)) = y).card = Fintype.card (WalkFamily H L)
  | [], _, x, y, hout, _ => by
    obtain rfl : x = y := funext fun r ↦ funext fun i ↦ hout r i List.not_mem_nil; simp
  | j :: L, hnodup, x, y, hout, ⟨hinj_j, hhyb_next⟩ => by
    rw [List.nodup_cons] at hnodup
    let x' : Fin t → Cube ι Ω₀ := fun r ↦ Function.update (x r) j (y r j)
    have hout' (r i) (hiL : i ∉ L) : x' r i = y r i := if hij : i = j then hij ▸ by simp [x']
      else (Function.update_of_ne hij _ _).trans (hout r i (by simp [hij, hiL]))
    let ec := (walkConsEquiv H j L).symm
    have hx'_of_hj {α : CoordFamily H j} (hj_eq : ∀ r, cubeCoordHom H j α (x r) j = y r j) :
        (fun r ↦ cubeCoordHom H j α (x r)) = x' := funext fun r ↦ funext fun i ↦
      if hij : i = j then by subst hij; simpa [x'] using hj_eq r else
        (cubeCoordHom_apply_of_ne H j _ (x r) hij).trans (Function.update_of_ne hij _ _).symm
    have hprod_eq : ((Finset.univ : Finset (CoordFamily H j × WalkFamily H L)).filter
        fun p ↦ (fun r ↦ walkPerm H (j :: L) (ec.symm p) (x r)) = y) =
        (Finset.univ.filter fun α ↦ ∀ r, cubeCoordHom H j α (x r) j = y r j) ×ˢ
          (Finset.univ.filter fun γ' ↦ (fun r ↦ walkPerm H L γ' (x' r)) = y) := by
      ext ⟨α, γ'⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        ec, Equiv.symm_symm, walkPerm_walkConsEquiv, Equiv.Perm.mul_apply]
      refine ⟨fun heq ↦ ?_, fun ⟨hj_eq, hw_eq⟩ ↦ by rwa [show (fun r ↦ walkPerm H L γ'
        (cubeCoordHom H j α (x r))) = _ from congrArg (fun u r ↦ walkPerm H L γ' (u r))
          (hx'_of_hj hj_eq)]⟩
      have hj_eq (r) : cubeCoordHom H j α (x r) j = y r j := by
        have hr := congrFun (congrFun heq r) j
        rwa [walkPerm_apply_of_notMem H L _ _ hnodup.1] at hr
      exact ⟨hj_eq, by rwa [← hx'_of_hj hj_eq]⟩
    rw [card_filter_equiv ec, Fintype.card_congr ec, Fintype.card_prod, List.length_cons,
      Nat.succ_mul, add_comm, pow_add, hprod_eq, Finset.card_product, mul_mul_mul_comm,
      card_hit_tuple_of_injective_fiberProj H htrans j hinj_j (fun r ↦ y r j),
      card_hit_walk_of_isHybridSeparating H htrans L hnodup.2 x' y hout' hhyb_next]
private theorem card_uniform_pair_collision [Fintype ι] [DecidableEq ι] [Fintype Ω₀]
    [DecidableEq Ω₀] {t : ℕ} {r₁ r₂ : Fin t} (hne : r₁ ≠ r₂) (s : Finset ι) :
    (Fintype.card Ω₀) ^ s.card * ((Finset.univ : Finset (Fin t → Cube ι Ω₀)).filter
        fun y ↦ ∀ i ∈ s, y r₁ i = y r₂ i).card = Fintype.card (Fin t → Cube ι Ω₀) := by
  let esplit := (Equiv.piSplitAt r₂ (fun _ : Fin t ↦ Cube ι Ω₀)).trans (Equiv.prodComm _ _)
  rw [card_filter_equiv_prod esplit, Fintype.card_congr esplit, Fintype.card_prod, Finset.mul_sum]
  have hslice (rest : {r : Fin t // r ≠ r₂} → Cube ι Ω₀) : (Fintype.card Ω₀) ^ s.card *
      ((Finset.univ : Finset (Cube ι Ω₀)).filter fun ω ↦
        ∀ i ∈ s, esplit.symm (rest, ω) r₁ i = esplit.symm (rest, ω) r₂ i).card =
      Fintype.card (Cube ι Ω₀) := by
    let e_sub : Cube ι Ω₀ ≃ ({i : ι // i ∉ s} → Ω₀) × (s → Ω₀) :=
      ⟨fun ω ↦ (fun i ↦ ω i.val, fun i ↦ ω i.val),
        fun q i ↦ if hi : i ∈ s then q.2 ⟨i, hi⟩ else q.1 ⟨i, hi⟩,
        fun _ ↦ funext fun i ↦ by dsimp; split_ifs <;> rfl,
        fun _ ↦ Prod.ext (funext fun i ↦ by simp [i.property])
            (funext fun i ↦ by simp [i.property])⟩
    rw [card_filter_equiv_prod e_sub, Fintype.card_congr e_sub, Fintype.card_prod, Finset.mul_sum]
    have hinner (q₁) : ((Finset.univ : Finset (s → Ω₀)).filter fun q₂ ↦ ∀ i ∈ s,
        esplit.symm (rest, e_sub.symm (q₁, q₂)) r₁ i =
          esplit.symm (rest, e_sub.symm (q₁, q₂)) r₂ i) = {fun i : s ↦ rest ⟨r₁, hne⟩ i.val} :=
      Finset.ext fun q₂ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hall ↦ funext fun ⟨i, hi⟩ ↦ by
          simpa [esplit, e_sub, Equiv.piSplitAt, hne, hi, eq_comm] using hall i hi,
          by rintro rfl i hi; simp [esplit, e_sub, Equiv.piSplitAt, hne, hi]⟩
    simp_rw [hinner, Finset.card_singleton, mul_one, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_comm, Fintype.card_fun, Fintype.card_coe]
  simp_rw [hslice, Finset.sum_const, Finset.card_univ, smul_eq_mul]
private theorem card_uniform_not_sep_le [Fintype ι] [DecidableEq ι] [Fintype Ω₀] [DecidableEq Ω₀]
    (t : ℕ) (s : Finset ι) :
    2 * (Fintype.card Ω₀) ^ s.card * ((Finset.univ : Finset (Fin t → Cube ι Ω₀)).filter
        fun y ↦ ¬ Function.Injective fun r : Fin t ↦ fun i : s ↦ y r i.val).card ≤
      t ^ 2 * Fintype.card (Fin t → Cube ι Ω₀) := by
  refine two_mul_card_not_injective_le
    (fun (y : Fin t → Cube ι Ω₀) (r : Fin t) (i : s) ↦ y r i.val) fun {r₁ r₂} hne ↦ ?_
  simpa only [funext_iff, Subtype.forall] using (card_uniform_pair_collision hne s).le
private noncomputable def walkPushProb {α : Type*} [DecidableEq ι]
    (H : Subgroup (Equiv.Perm Ω₀)) (L : List ι) (φ : Equiv.Perm (Cube ι Ω₀) → α) (y : α) : ℝ :=
  ({γ : WalkFamily H L | φ (walkPerm H L γ) = y}.ncard : ℝ) / (Nat.card (WalkFamily H L) : ℝ)
private noncomputable abbrev walkProbAux [DecidableEq ι] (H : Subgroup (Equiv.Perm Ω₀))
    (L : List ι) {t : ℕ} (x : Fin t ↪ Cube ι Ω₀) (y : Fin t → Cube ι Ω₀) : ℝ :=
  walkPushProb H L (fun g r ↦ g (x r)) y
private noncomputable abbrev walkInjProbAux [DecidableEq ι] (H : Subgroup (Equiv.Perm Ω₀))
    (L : List ι) {t : ℕ} (x y : Fin t ↪ Cube ι Ω₀) : ℝ :=
  walkPushProb H L (fun g ↦ embAct ι Ω₀ t g x) y
private theorem walkPushProb_eq_finset {α : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω₀]
    [DecidableEq Ω₀] [DecidableEq α] (H : Subgroup (Equiv.Perm Ω₀)) [Fintype H] (L : List ι)
    (φ : Equiv.Perm (Cube ι Ω₀) → α) (y : α) : walkPushProb H L φ y =
      (((Finset.univ : Finset (WalkFamily H L)).filter fun γ ↦ φ (walkPerm H L γ) = y).card : ℝ) /
        (Fintype.card (WalkFamily H L) : ℝ) := by
  rw [walkPushProb, Nat.card_eq_fintype_card, ncard_setOf_eq_card]
private theorem sum_walkPushProb_eq_one {α : Type*} [Finite ι] [DecidableEq ι] [Finite Ω₀]
    [Fintype α] (H : Subgroup (Equiv.Perm Ω₀)) (L : List ι) (φ : Equiv.Perm (Cube ι Ω₀) → α) :
    (∑ y : α, walkPushProb H L φ y) = 1 := by classical
  let _ := Fintype.ofFinite ι; let _ := Fintype.ofFinite Ω₀; let _ := Fintype.ofFinite H
  simp_rw [walkPushProb_eq_finset, ← Finset.sum_div]
  have hfib := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (WalkFamily H L))) (t := (Finset.univ : Finset α))
    (f := fun γ ↦ φ (walkPerm H L γ)) (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_univ] at hfib
  rw [← Nat.cast_sum, ← hfib, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
private theorem sum_one_div_card {α : Type*} [Fintype α] [Nonempty α] :
    (∑ _a : α, 1 / (Fintype.card α : ℝ)) = 1 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one_div_cancel (Nat.cast_pos.mpr Fintype.card_pos).ne']
private theorem tvDist_eq_sum_max_sub {α : Type*} [Fintype α] {p u : α → ℝ}
    (hp : ∑ a : α, p a = 1) (hu : ∑ a : α, u a = 1) :
    (1 / 2 : ℝ) * ∑ a : α, |p a - u a| = ∑ a : α, max 0 (u a - p a) := by
  have hpt : ∀ a : α, |p a - u a| = 2 * max 0 (u a - p a) - (u a - p a) := fun a ↦ by
    rcases le_total 0 (u a - p a) with hnn | hnp
    · rw [max_eq_right hnn, abs_sub_comm, abs_of_nonneg hnn]; ring
    · rw [max_eq_left hnp, abs_of_nonneg (by linarith)]; ring
  simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, hu, hp, sub_self]; ring
private theorem walkPushProb_append {α : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω₀]
    [DecidableEq Ω₀] (H : Subgroup (Equiv.Perm Ω₀)) [Fintype H] (L₁ L₂ : List ι)
    (φ : Equiv.Perm (Cube ι Ω₀) → α) (y : α) :
    walkPushProb H (L₁ ++ L₂) φ y = (1 / (Fintype.card (WalkFamily H L₁) : ℝ)) *
      ∑ γ₁ : WalkFamily H L₁, walkPushProb H L₂ (fun g ↦ φ (g * walkPerm H L₁ γ₁)) y := by
  classical
  simp_rw [walkPushProb_eq_finset]
  let ea := (walkAppendEquiv H L₁ L₂).symm
  rw [card_filter_equiv_prod ea, Fintype.card_congr ea, Fintype.card_prod, Nat.cast_mul,
    Nat.cast_sum, ← Finset.sum_div]
  simp_rw [show ∀ γ₁, ((Finset.univ : Finset (WalkFamily H L₂)).filter fun γ₂ ↦
      φ (walkPerm H (L₁ ++ L₂) (ea.symm (γ₁, γ₂))) = y) =
      (Finset.univ.filter fun γ₂ ↦ φ (walkPerm H L₂ γ₂ * walkPerm H L₁ γ₁) = y) from
    fun γ₁ ↦ Finset.ext fun γ₂ ↦ by simp [ea, walkPerm_walkAppendEquiv]]; ring
private theorem walkInjProbAux_append [Fintype ι] [DecidableEq ι] [Fintype Ω₀] [DecidableEq Ω₀]
    (H : Subgroup (Equiv.Perm Ω₀)) [Fintype H] (L₁ L₂ : List ι) {t : ℕ} (x y : Fin t ↪ Cube ι Ω₀) :
    walkInjProbAux H (L₁ ++ L₂) x y = (1 / (Fintype.card (WalkFamily H L₁) : ℝ)) *
      ∑ γ₁ : WalkFamily H L₁, walkInjProbAux H L₂ (embAct ι Ω₀ t (walkPerm H L₁ γ₁) x) y := by
  simpa only [map_mul, Equiv.Perm.mul_apply] using
    walkPushProb_append H L₁ L₂ (fun g ↦ embAct ι Ω₀ t g x) y
private theorem tvDist_walkProbAux_append_le [Fintype ι] [DecidableEq ι] [Fintype Ω₀]
    [DecidableEq Ω₀] [Nonempty Ω₀] (H : Subgroup (Equiv.Perm Ω₀)) [Fintype H]
    (htrans : ∀ a b : Ω₀, ∃ h ∈ H, h a = b) (L₁ L₂ : List ι) (hL₂_nodup : L₂.Nodup)
    (hL₂_mem : ∀ i : ι, i ∈ L₂) {t : ℕ} (x : Fin t ↪ Cube ι Ω₀) {N D : ℕ} (hD : 0 < D)
    (hbad : D * {p : WalkFamily H L₁ × (Fin t → Cube ι Ω₀) |
      ¬ IsHybridSeparating (embAct ι Ω₀ t (walkPerm H L₁ p.1) x) p.2 L₂}.ncard ≤
        N * (Fintype.card (WalkFamily H L₁) * Fintype.card (Fin t → Cube ι Ω₀))) :
    (1 / 2 : ℝ) * ∑ y : Fin t → Cube ι Ω₀,
        |walkProbAux H (L₁ ++ L₂) x y - 1 / (Fintype.card Ω₀ : ℝ) ^ (Fintype.card ι * t)| ≤
      (N : ℝ) / (D : ℝ) := by classical
  let W₁ := WalkFamily H L₁; let Y := Fin t → Cube ι Ω₀
  let uY : ℝ := 1 / (Fintype.card Ω₀ : ℝ) ^ (Fintype.card ι * t)
  have hL₂_len : L₂.length = Fintype.card ι := by rw [← List.toFinset_card_of_nodup hL₂_nodup,
    Finset.eq_univ_iff_forall.mpr fun i ↦ List.mem_toFinset.mpr (hL₂_mem i), Finset.card_univ]
  have huY_eq : uY = 1 / (Fintype.card Y : ℝ) := by
    simp only [uY, Y, Fintype.card_fun, Fintype.card_fin, ← pow_mul, Nat.cast_pow]
  have hW₁_pos : (0 : ℝ) < Fintype.card W₁ := Nat.cast_pos.mpr Fintype.card_pos
  have hY_pos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  change (1 / 2 : ℝ) * ∑ y : Y, |walkProbAux H (L₁ ++ L₂) x y - uY| ≤ (N : ℝ) / (D : ℝ)
  rw [tvDist_eq_sum_max_sub (sum_walkPushProb_eq_one H (L₁ ++ L₂) _) (huY_eq ▸ sum_one_div_card)]
  let Bad (γ₁ : W₁) (y : Y) : Prop :=
    ¬ IsHybridSeparating (embAct ι Ω₀ t (walkPerm H L₁ γ₁) x) y L₂
  let BadSet : Finset (W₁ × Y) := Finset.univ.filter fun p : W₁ × Y ↦ Bad p.1 p.2
  change D * {p : W₁ × Y | Bad p.1 p.2}.ncard ≤ N * (Fintype.card W₁ * Fintype.card Y) at hbad
  rw [ncard_setOf_eq_card] at hbad
  have hgood (γ₁ y) (h : ¬ Bad γ₁ y) :
      walkProbAux H L₂ (embAct ι Ω₀ t (walkPerm H L₁ γ₁) x) y = uY := by
    have hhit : ((Fintype.card Ω₀ : ℝ) ^ (Fintype.card ι * t)) *
        (((Finset.univ : Finset (WalkFamily H L₂)).filter fun γ ↦ (fun r ↦ walkPerm H L₂ γ
          (embAct ι Ω₀ t (walkPerm H L₁ γ₁) x r)) = y).card : ℝ) =
        Fintype.card (WalkFamily H L₂) := mod_cast hL₂_len ▸ card_hit_walk_of_isHybridSeparating
          H htrans L₂ hL₂_nodup _ y (fun _ i hi ↦ False.elim (hi (hL₂_mem i))) (not_not.mp h)
    rw [walkProbAux, walkPushProb_eq_finset, div_eq_div_iff
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (by positivity)]; linarith
  have hmax (y : Y) : max 0 (uY - walkProbAux H (L₁ ++ L₂) x y) ≤
      (1 / (Fintype.card W₁ : ℝ)) * ∑ γ₁ : W₁, (if Bad γ₁ y then uY else 0) := by
    refine max_le (by positivity) ?_
    rw [show uY - walkProbAux H (L₁ ++ L₂) x y = (1 / (Fintype.card W₁ : ℝ)) * ∑ γ₁ : W₁,
        (uY - walkProbAux H L₂ (embAct ι Ω₀ t (walkPerm H L₁ γ₁) x) y) by
      rw [walkProbAux, walkPushProb_append H L₁ L₂ (fun g r ↦ g (x r)) y, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_sub, one_div,
        inv_mul_cancel_left₀ hW₁_pos.ne']; simp only [walkProbAux, Equiv.Perm.mul_apply]; rfl]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun γ₁ _ ↦ ?_) (by positivity)
    by_cases hb : Bad γ₁ y
    · simpa [hb] using sub_le_self uY (show 0 ≤ walkProbAux H L₂ _ y by
        unfold walkProbAux walkPushProb; positivity)
    · simp [hb, hgood γ₁ y hb]
  calc ∑ y : Y, max 0 (uY - walkProbAux H (L₁ ++ L₂) x y)
      ≤ ∑ y : Y, (1 / (Fintype.card W₁ : ℝ)) * ∑ γ₁ : W₁, (if Bad γ₁ y then uY else 0) :=
        Finset.sum_le_sum fun y _ ↦ hmax y
    _ = (BadSet.card : ℝ) / ((Fintype.card W₁ : ℝ) * (Fintype.card Y : ℝ)) := by
        rw [← Finset.mul_sum, Finset.sum_comm, show (∑ γ₁ : W₁, ∑ y : Y,
            if Bad γ₁ y then uY else 0) = uY * (BadSet.card : ℝ) by
          rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum, Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun γ₁ _ ↦ Finset.sum_congr rfl fun y _ ↦ by
            dsimp only; by_cases hb : Bad γ₁ y <;> simp [Bad, hb], huY_eq]; ring
    _ ≤ (N : ℝ) / (D : ℝ) := by
        rw [div_le_div_iff₀ (mul_pos hW₁_pos hY_pos) (Nat.cast_pos.mpr hD),
          mul_comm (BadSet.card : ℝ) D]; exact mod_cast hbad
private theorem tvDist_walkProbAux_append_of_sub [Fintype ι] [DecidableEq ι] [Fintype Ω₀]
    [DecidableEq Ω₀] [Nonempty Ω₀] (H : Subgroup (Equiv.Perm Ω₀)) [Fintype H]
    (htrans : ∀ a b : Ω₀, ∃ h ∈ H, h a = b) (L₁ L₂ : List ι) (hL₂_nodup : L₂.Nodup)
    (hL₂_mem : ∀ i : ι, i ∈ L₂) {t : ℕ} (x : Fin t ↪ Cube ι Ω₀)
    {B₁ : Finset (WalkFamily H L₁)} {B₂ : Finset (Fin t → Cube ι Ω₀)}
    {B₃ : Finset (WalkFamily H L₁ × (Fin t → Cube ι Ω₀))} {D c₁ c₂ c₃ : ℕ} (hD : 0 < D)
    (hsub : ∀ γ₁ y, γ₁ ∉ B₁ → y ∉ B₂ → (γ₁, y) ∉ B₃ →
      IsHybridSeparating (embAct ι Ω₀ t (walkPerm H L₁ γ₁) x) y L₂)
    (hb₁ : D * B₁.card ≤ c₁ * Fintype.card (WalkFamily H L₁))
    (hb₂ : D * B₂.card ≤ c₂ * Fintype.card (Fin t → Cube ι Ω₀))
    (hb₃ : D * B₃.card ≤
      c₃ * (Fintype.card (WalkFamily H L₁) * Fintype.card (Fin t → Cube ι Ω₀))) :
    (1 / 2 : ℝ) * ∑ y : Fin t → Cube ι Ω₀, |walkProbAux H (L₁ ++ L₂) x y -
        1 / (Fintype.card Ω₀ : ℝ) ^ (Fintype.card ι * t)| ≤
      ((c₁ + c₂ + c₃ : ℕ) : ℝ) / (D : ℝ) := by classical
  let W₁ := WalkFamily H L₁; let Y := Fin t → Cube ι Ω₀
  let BadSet := (Finset.univ : Finset (W₁ × Y)).filter fun p : W₁ × Y ↦
    ¬ IsHybridSeparating (embAct ι Ω₀ t (walkPerm H L₁ p.1) x) p.2 L₂
  have hsub_cov : BadSet ⊆ (B₁ ×ˢ Finset.univ ∪ Finset.univ ×ˢ B₂) ∪ B₃ := fun ⟨γ₁, y⟩ hp ↦ by
    by_contra h
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_univ, and_true, true_and,
      not_or] at h
    exact (Finset.mem_filter.mp hp).2 (hsub γ₁ y h.1.1 h.1.2 h.2)
  have hcu : BadSet.card ≤ B₁.card * Fintype.card Y + Fintype.card W₁ * B₂.card + B₃.card :=
    (Finset.card_le_card hsub_cov).trans ((Finset.card_union_le _ B₃).trans (Nat.add_le_add_right
      ((Finset.card_union_le (B₁ ×ˢ Finset.univ) (Finset.univ ×ˢ B₂)).trans_eq
        (by simp only [Finset.card_product, Finset.card_univ]; rfl)) B₃.card))
  refine tvDist_walkProbAux_append_le H htrans L₁ L₂ hL₂_nodup hL₂_mem x hD (by
    have h1 := Nat.mul_le_mul_left D hcu
    rw [mul_add, mul_add, ← mul_assoc, mul_left_comm D (Fintype.card W₁) B₂.card] at h1
    have h2 := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right (Fintype.card Y) hb₁)
      (Nat.mul_le_mul_left (Fintype.card W₁) hb₂)) hb₃
    simpa only [BadSet, W₁, Y, ncard_setOf_eq_card] using h1.trans (h2.trans_eq (by ring)))
private theorem walkInjProbAux_chapman_kolmogorov [Fintype ι] [DecidableEq ι] [Fintype Ω₀]
    (H : Subgroup (Equiv.Perm Ω₀)) (L₁ L₂ : List ι) {t : ℕ} (x y : Fin t ↪ Cube ι Ω₀) :
    walkInjProbAux H (L₁ ++ L₂) x y =
      ∑ z : Fin t ↪ Cube ι Ω₀, walkInjProbAux H L₁ x z * walkInjProbAux H L₂ z y := by classical
  let _ := Fintype.ofFinite H
  rw [walkInjProbAux_append, ← Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (WalkFamily H L₁)))
    (t := (Finset.univ : Finset (Fin t ↪ Cube ι Ω₀)))
    (g := fun γ₁ ↦ embAct ι Ω₀ t (walkPerm H L₁ γ₁) x) (fun _ _ ↦ Finset.mem_univ _),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_; unfold walkInjProbAux
  rw [Finset.sum_congr rfl fun _ hγ₁ ↦ by rw [(Finset.mem_filter.mp hγ₁).2], Finset.sum_const,
    nsmul_eq_mul, walkPushProb_eq_finset H L₁ (fun g ↦ embAct ι Ω₀ t g x) z]; ring
private theorem walkInjProbAux_reverse_eq [Finite ι] [DecidableEq ι] [Finite Ω₀]
    (H : Subgroup (Equiv.Perm Ω₀)) {t : ℕ} : ∀ (L : List ι) (x y : Fin t ↪ Cube ι Ω₀),
    walkInjProbAux H L.reverse y x = walkInjProbAux H L x y
  | [], x, y => by classical
    let _ := Fintype.ofFinite ι; let _ := Fintype.ofFinite Ω₀; let _ := Fintype.ofFinite H
    simp only [List.reverse_nil, walkInjProbAux, walkPushProb_eq_finset]
    congr 3; ext γ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, walkPerm_nil, map_one,
      Equiv.Perm.one_apply, eq_comm]
  | j :: L, x, y => by classical
    let _ := Fintype.ofFinite ι; let _ := Fintype.ofFinite Ω₀; let _ := Fintype.ofFinite H
    have hsingle (a b : Fin t ↪ Cube ι Ω₀) :
        walkInjProbAux H [j] b a = walkInjProbAux H [j] a b := by
      simp only [walkInjProbAux, walkPushProb_eq_finset]
      let einv : WalkFamily H [j] ≃ WalkFamily H [j] := ⟨(·⁻¹), (·⁻¹), inv_inv, inv_inv⟩
      rw [card_filter_equiv einv]; congr 3; ext γ; simp only [Finset.mem_filter, Finset.mem_univ,
        true_and]
      have hw : walkPerm H [j] (einv.symm γ) = (walkPerm H [j] γ)⁻¹ := by
        change walkPerm H [] _ * cubeCoordHom H j (γ 0)⁻¹ =
          (walkPerm H [] _ * cubeCoordHom H j (γ 0))⁻¹
        rw [walkPerm_nil, walkPerm_nil, one_mul, one_mul]; exact map_inv (cubeCoordHom H j) (γ 0)
      rw [hw, map_inv, Equiv.Perm.inv_def]
      exact ⟨fun h ↦ h ▸ Equiv.apply_symm_apply _ b, fun h ↦ h ▸ Equiv.symm_apply_apply _ a⟩
    rw [List.reverse_cons, show j :: L = [j] ++ L from rfl,
      walkInjProbAux_chapman_kolmogorov H L.reverse [j] y x,
      walkInjProbAux_chapman_kolmogorov H [j] L x y]
    exact Finset.sum_congr rfl fun z _ ↦ by
      rw [walkInjProbAux_reverse_eq H L z y, hsingle z x, mul_comm]
private theorem norm_cubeWalkPerm_sub_le [Fintype ι] [DecidableEq ι] [Fintype Ω₀]
    (H : Subgroup (Equiv.Perm Ω₀)) (t : ℕ) {δ : ℝ} {v : EuclideanSpace ℂ (Fin t ↪ Cube ι Ω₀)} :
    ∀ (L : List ι), (∀ j ∈ L, ∀ g ∈ cubeCoordSubgroup H j,
        ‖ContRepresentation.ofPerm (embAct ι Ω₀ t) g v - v‖ ≤ δ * ‖v‖) →
      ∀ (g : SubWalk H L), ‖ContRepresentation.ofPerm (embAct ι Ω₀ t)
        ((cubeWalkPerm H L g)⁻¹) v - v‖ ≤ (L.length : ℝ) * δ * ‖v‖
  | [], _, _ => by simp [cubeWalkPerm, List.ofFn_zero]
  | j :: L, hδ, g => by
    let π := ContRepresentation.ofPerm (embAct ι Ω₀ t)
    let a := (g 0).val⁻¹; let b := (cubeWalkPerm H L (fun i ↦ g i.succ))⁻¹
    have hperm : cubeWalkPerm H (j :: L) g = cubeWalkPerm H L (fun i ↦ g i.succ) * (g 0).val := by
      simp only [cubeWalkPerm, List.ofFn_succ, List.reverse_cons, List.prod_append,
        List.prod_singleton]
    have hdecomp : π (a * b) v - v = π a (π b v - v) + (π a v - v) := by
      rw [map_mul]; change π a (π b v) - v = _; rw [map_sub, sub_add_sub_cancel]
    change ‖π ((cubeWalkPerm H (j :: L) g)⁻¹) v - v‖ ≤ _
    rw [hperm, mul_inv_rev, hdecomp, List.length_cons]
    have ha : ‖π a v - v‖ ≤ δ * ‖v‖ := hδ j List.mem_cons_self a (inv_mem (g 0).property)
    have hb := norm_cubeWalkPerm_sub_le H t L
      (fun k hk ↦ hδ k (List.mem_cons_of_mem j hk)) (fun i ↦ g i.succ)
    have htri := (norm_add_le (π a (π b v - v)) (π a v - v)).trans
      (by rw [(ContRepresentation.isUnitary_ofPerm (embAct ι Ω₀ t)).norm_map a (π b v - v)])
    push_cast; linarith
private theorem subWalkPerm_eq_walkPerm [DecidableEq ι] (H : Subgroup (Equiv.Perm Ω₀)) :
    ∀ (L : List ι) (γ : WalkFamily H L),
      cubeWalkPerm H L (Equiv.piCongrRight (fun i ↦ (cubeCoordEquiv H (L.get i)).toEquiv) γ) =
        walkPerm H L γ
  | [], _ => rfl
  | j :: L, γ => by
    unfold cubeWalkPerm
    rw [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton]
    exact congrArg (· * cubeCoordHom H j (γ 0)) (subWalkPerm_eq_walkPerm H L (fun i ↦ γ i.succ))
private theorem subWalk_card_filter_eq [Finite ι] [DecidableEq ι] [Finite Ω₀]
    (H : Subgroup (Equiv.Perm Ω₀)) (L : List ι) (P : Equiv.Perm (Cube ι Ω₀) → Prop) :
    {g : SubWalk H L | P (cubeWalkPerm H L g)}.ncard =
      {γ : WalkFamily H L | P (walkPerm H L γ)}.ncard ∧
    Nat.card (SubWalk H L) = Nat.card (WalkFamily H L) := by classical
  let _ := Fintype.ofFinite ι; let _ := Fintype.ofFinite Ω₀; let _ := Fintype.ofFinite H
  let _ (k : Fin L.length) : Fintype (cubeCoordSubgroup H (L.get k)) := Fintype.ofFinite _
  let e := Equiv.piCongrRight fun k : Fin L.length ↦ (cubeCoordEquiv H (L.get k)).toEquiv
  refine ⟨?_, Nat.card_eq_fintype_card.trans ((Fintype.card_congr e.symm).trans
    Nat.card_eq_fintype_card.symm)⟩
  rw [ncard_setOf_eq_card, ncard_setOf_eq_card, card_filter_equiv e.symm]
  congr 2; ext γ
  rw [show e.symm.symm γ = e γ from congrArg (· γ) (Equiv.symm_symm e), subWalkPerm_eq_walkPerm]
private theorem cubeWalkProb_eq_walkProbAux [Finite ι] [DecidableEq ι] [Finite Ω₀]
    (H : Subgroup (Equiv.Perm Ω₀)) (L : List ι) {t : ℕ}
    (x : Fin t ↪ Cube ι Ω₀) (y : Fin t → Cube ι Ω₀) :
    cubeWalkProb H L x y = walkProbAux H L x y := by
  let _ := Fintype.ofFinite ι; let _ := Fintype.ofFinite Ω₀
  have h := subWalk_card_filter_eq H L (fun g ↦ (fun r ↦ g (x r)) = y)
  unfold cubeWalkProb walkProbAux walkPushProb; rw [h.1, h.2]
private theorem cubeWalkInjProb_eq_walkInjProbAux [Finite ι] [DecidableEq ι] [Finite Ω₀]
    (H : Subgroup (Equiv.Perm Ω₀)) (L : List ι) {t : ℕ} (x y : Fin t ↪ Cube ι Ω₀) :
    cubeWalkInjProb H L x y = walkInjProbAux H L x y := by
  let _ := Fintype.ofFinite ι; let _ := Fintype.ofFinite Ω₀
  have h := subWalk_card_filter_eq H L (fun g ↦ embAct ι Ω₀ t g x = y)
  unfold cubeWalkInjProb walkInjProbAux walkPushProb; rw [h.1, h.2]

private theorem card_toFinset_of_ne_mem [Fintype ι] [DecidableEq ι] (j₀ : ι) (L : List ι)
    (hj₀ : j₀ ∉ L) (hmem : ∀ i : ι, i ≠ j₀ → i ∈ L) : L.toFinset.card = Fintype.card ι - 1 := by
  have hu : insert j₀ L.toFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr fun i ↦
    if hi : i = j₀ then by rw [hi]; exact Finset.mem_insert_self _ _
    else Finset.mem_insert_of_mem (List.mem_toFinset.mpr (hmem i hi))
  have hc := congrArg Finset.card hu
  rw [Finset.card_insert_of_notMem (by simpa using hj₀), Finset.card_univ] at hc; omega

end CubeWalkAux

/-! ### 3. Public mixing bounds, Schur contraction, and 6-dimensional corollaries -/

namespace PaperLib

namespace Equiv.Perm

public section

/-- Nonnegativity of `PaperLib.Equiv.Perm.cubeWalkProb`. -/
theorem cubeWalkProb_nonneg {ι : Type w} {Ω₀ : Type u} [DecidableEq ι]
    (H : Subgroup (_root_.Equiv.Perm Ω₀)) (L : List ι) {t : ℕ}
    (x : Fin t ↪ (ι → Ω₀)) (y : Fin t → (ι → Ω₀)) : 0 ≤ cubeWalkProb H L x y :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Nonnegativity of `PaperLib.Equiv.Perm.cubeWalkInjProb`. -/
theorem cubeWalkInjProb_nonneg {ι : Type w} {Ω₀ : Type u} [DecidableEq ι]
    (H : Subgroup (_root_.Equiv.Perm Ω₀)) (L : List ι) {t : ℕ}
    (x y : Fin t ↪ (ι → Ω₀)) : 0 ≤ cubeWalkInjProb H L x y :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Agreement of `cubeWalkProb` and `cubeWalkInjProb` on injective `t`-tuples. -/
theorem cubeWalkProb_coe_eq {ι : Type w} {Ω₀ : Type u} [DecidableEq ι]
    (H : Subgroup (_root_.Equiv.Perm Ω₀)) (L : List ι) {t : ℕ} (x y : Fin t ↪ (ι → Ω₀)) :
    cubeWalkProb H L x (y : Fin t → (ι → Ω₀)) = cubeWalkInjProb H L x y := by
  unfold cubeWalkProb cubeWalkInjProb; congr 2
  exact congrArg Set.ncard (Set.ext fun _ ↦
    ⟨fun h ↦ DFunLike.ext _ _ (congrFun h), fun h ↦ funext (DFunLike.congr_fun h)⟩)

/-- The transition weights `cubeWalkProb H L x` sum to `1` over `Fin t → (ι → Ω₀)`. -/
theorem sum_cubeWalkProb_eq_one {ι : Type w} {Ω₀ : Type u} [Fintype ι] [DecidableEq ι] [Fintype Ω₀]
    (H : Subgroup (_root_.Equiv.Perm Ω₀)) (L : List ι) {t : ℕ} (x : Fin t ↪ (ι → Ω₀)) :
    (∑ y : Fin t → (ι → Ω₀), cubeWalkProb H L x y) = 1 := by
  simp_rw [cubeWalkProb_eq_walkProbAux]; exact sum_walkPushProb_eq_one H L _

/-- The transition weights `cubeWalkInjProb H L x` sum to `1` over `Fin t ↪ (ι → Ω₀)`. -/
theorem sum_cubeWalkInjProb_eq_one {ι : Type w} {Ω₀ : Type u} [Fintype ι] [DecidableEq ι]
    [Fintype Ω₀] (H : Subgroup (_root_.Equiv.Perm Ω₀)) (L : List ι) {t : ℕ}
    (x : Fin t ↪ (ι → Ω₀)) :
    (∑ y : Fin t ↪ (ι → Ω₀), cubeWalkInjProb H L x y) = 1 := by
  simp_rw [cubeWalkInjProb_eq_walkInjProbAux]; exact sum_walkPushProb_eq_one H L _

/-- Chapman–Kolmogorov concatenation identity for `cubeWalkInjProb` along `L₁ ++ L₂`. -/
theorem cubeWalkInjProb_append {ι : Type w} {Ω₀ : Type u} [Fintype ι] [DecidableEq ι] [Fintype Ω₀]
    (H : Subgroup (_root_.Equiv.Perm Ω₀)) (L₁ L₂ : List ι) {t : ℕ}
    (x y : Fin t ↪ (ι → Ω₀)) :
    cubeWalkInjProb H (L₁ ++ L₂) x y =
      ∑ z : Fin t ↪ (ι → Ω₀), cubeWalkInjProb H L₁ x z * cubeWalkInjProb H L₂ z y := by
  simp_rw [cubeWalkInjProb_eq_walkInjProbAux]; exact walkInjProbAux_chapman_kolmogorov H L₁ L₂ x y

/-- Reversibility of `cubeWalkInjProb`: reversing `L` transposes the transition kernel. -/
theorem cubeWalkInjProb_reverse_eq {ι : Type w} {Ω₀ : Type u} [Finite ι] [DecidableEq ι]
    [Finite Ω₀] (H : Subgroup (_root_.Equiv.Perm Ω₀)) (L : List ι) {t : ℕ}
    (x y : Fin t ↪ (ι → Ω₀)) :
    cubeWalkInjProb H L.reverse y x = cubeWalkInjProb H L x y := by classical
  let _ := Fintype.ofFinite ι; let _ := Fintype.ofFinite Ω₀
  simp_rw [cubeWalkInjProb_eq_walkInjProbAux]; exact walkInjProbAux_reverse_eq H L x y

/-- Total-variation comparison between `cubeWalkInjProb` and `cubeWalkProb`. -/
theorem tvDist_cubeWalkInjProb_le_tvDist_cubeWalkProb {ι : Type w} {Ω₀ : Type u} [Fintype ι]
    [DecidableEq ι] [Fintype Ω₀] [Nonempty Ω₀] (H : Subgroup (_root_.Equiv.Perm Ω₀))
    (L : List ι) {t : ℕ} (x : Fin t ↪ (ι → Ω₀)) :
    (1 / 2 : ℝ) * ∑ y : Fin t ↪ (ι → Ω₀),
        |cubeWalkInjProb H L x y - 1 / (Fintype.card (Fin t ↪ (ι → Ω₀)) : ℝ)| ≤
      (1 / 2 : ℝ) * ∑ y : Fin t → (ι → Ω₀),
        |cubeWalkProb H L x y - 1 / (Fintype.card Ω₀ : ℝ) ^ (Fintype.card ι * t)| := by classical
  have : Nonempty (Fin t ↪ (ι → Ω₀)) := ⟨x⟩
  let X := Fin t ↪ (ι → Ω₀); let Y := Fin t → (ι → Ω₀)
  let embXY : X ↪ Y := ⟨fun z : X ↦ (z : Y), DFunLike.coe_injective⟩
  let uX : ℝ := 1 / (Fintype.card X : ℝ)
  let uY : ℝ := 1 / (Fintype.card Ω₀ : ℝ) ^ (Fintype.card ι * t)
  have huY_eq : uY = 1 / (Fintype.card Y : ℝ) := by
    simp only [uY, Y, Fintype.card_fun, Fintype.card_fin, ← pow_mul, Nat.cast_pow]
  have huY_le_uX : uY ≤ uX := huY_eq ▸ one_div_le_one_div_of_le
    (Nat.cast_pos.mpr Fintype.card_pos) (mod_cast Fintype.card_le_of_embedding embXY)
  change (1 / 2 : ℝ) * ∑ y : X, |cubeWalkInjProb H L x y - uX| ≤
    (1 / 2 : ℝ) * ∑ y : Y, |cubeWalkProb H L x y - uY|
  simp_rw [abs_sub_comm (cubeWalkInjProb H L x _), abs_sub_comm (cubeWalkProb H L x _)]
  rw [tvDist_eq_sum_max_sub sum_one_div_card (sum_cubeWalkInjProb_eq_one H L x),
    tvDist_eq_sum_max_sub (huY_eq ▸ sum_one_div_card) (sum_cubeWalkProb_eq_one H L x)]
  calc ∑ z : X, max 0 (cubeWalkInjProb H L x z - uX)
      ≤ ∑ z : X, max 0 (cubeWalkProb H L x (embXY z) - uY) :=
        Finset.sum_le_sum fun z _ ↦ max_le_max_left 0 (by
          change cubeWalkInjProb H L x z - uX ≤ cubeWalkProb H L x (z : Y) - uY
          rw [cubeWalkProb_coe_eq]; linarith)
    _ ≤ ∑ y : Y, max 0 (cubeWalkProb H L x y - uY) := by
        rw [← Finset.sum_map Finset.univ embXY (fun y ↦ max 0 (cubeWalkProb H L x y - uY))]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ le_max_left 0 _

/-- At least `(1 - t^2 / (2 K)) |Γ_{j₀}|` elements of `Γ_{j₀}` separate coordinate `j₀`. -/
theorem card_goodCoord_cubeCoordSubgroup_ge {ι : Type w} {Ω₀ : Type u} [Finite ι] [DecidableEq ι]
    [Fintype Ω₀] {H : Subgroup (_root_.Equiv.Perm Ω₀)}
    (htrans : ∀ a b : Ω₀, ∃ h ∈ H, h a = b) (j₀ : ι) {t : ℕ} (x : Fin t ↪ (ι → Ω₀)) :
    2 * Fintype.card Ω₀ * Nat.card (cubeCoordSubgroup H j₀) ≤
      2 * Fintype.card Ω₀ *
        {g : cubeCoordSubgroup H j₀ | Function.Injective fun r : Fin t ↦ g.val (x r) j₀}.ncard +
      t ^ 2 * Nat.card (cubeCoordSubgroup H j₀) := by classical
  let _ := Fintype.ofFinite ι; let _ := Fintype.ofFinite H
  let _ : Fintype (cubeCoordSubgroup H j₀) := Fintype.ofFinite _
  let Good : Finset (cubeCoordSubgroup H j₀) :=
    Finset.univ.filter fun g ↦ Function.Injective fun r : Fin t ↦ g.val (x r) j₀
  rw [ncard_setOf_eq_card, Nat.card_eq_fintype_card]; let e0 := (cubeCoordEquiv H j₀).toEquiv
  have hbad_le : 2 * Fintype.card Ω₀ * Goodᶜ.card ≤
      t ^ 2 * Fintype.card (cubeCoordSubgroup H j₀) := by
    rw [show Goodᶜ = Finset.univ.filter fun g : cubeCoordSubgroup H j₀ ↦
        ¬ Function.Injective fun r : Fin t ↦ g.val (x r) j₀ from Finset.ext fun g ↦ by simp [Good],
      card_filter_equiv e0.symm, ← Fintype.card_congr e0]
    exact two_mul_card_not_injective_le
      (fun (α : CoordFamily H j₀) r ↦ cubeCoordHom H j₀ α (x r) j₀)
      fun hne ↦ card_pair_collision_le H htrans j₀ (x.injective.ne hne)
  conv_lhs => rw [← Finset.card_add_card_compl Good, mul_add]
  exact Nat.add_le_add_left hbad_le _

/-- Probability `≥ 1 - t^2 / (2 K)` that `g ∈ Γ_{j₀}` separates coordinate `j₀` across `x`. -/
theorem prob_goodCoord_cubeCoordSubgroup_ge {ι : Type w} {Ω₀ : Type u} [Finite ι] [DecidableEq ι]
    [Fintype Ω₀] [Nonempty Ω₀] {H : Subgroup (_root_.Equiv.Perm Ω₀)}
    (htrans : ∀ a b : Ω₀, ∃ h ∈ H, h a = b) (j₀ : ι) {t : ℕ} (x : Fin t ↪ (ι → Ω₀)) :
    1 - (t : ℝ) ^ 2 / (2 * (Fintype.card Ω₀ : ℝ)) ≤
      ({g : cubeCoordSubgroup H j₀ | Function.Injective fun r : Fin t ↦ g.val (x r) j₀}.ncard : ℝ) /
        (Nat.card (cubeCoordSubgroup H j₀) : ℝ) := by
  have h2K : (0 : ℝ) < 2 * (Fintype.card Ω₀ : ℝ) :=
    mul_pos two_pos (Nat.cast_pos.mpr Fintype.card_pos)
  rw [show 1 - (t : ℝ) ^ 2 / (2 * (Fintype.card Ω₀ : ℝ)) =
      (2 * (Fintype.card Ω₀ : ℝ) - (t : ℝ) ^ 2) / (2 * (Fintype.card Ω₀ : ℝ)) by
    field_simp [h2K.ne'], div_le_div_iff₀ h2K (Nat.cast_pos.mpr Nat.card_pos), sub_mul,
    mul_comm _ (2 * (Fintype.card Ω₀ : ℝ)), sub_le_iff_le_add]
  exact_mod_cast card_goodCoord_cubeCoordSubgroup_ge htrans j₀ x

/-- At least `(1 - t^2 / (2 K)) |Γ_0|` elements of `Γ_0` separate coordinate `0` across `x`. -/
theorem card_goodCoordZero_cubeCoordSubgroup_ge {ι : Type w} {Ω₀ : Type u} [Finite ι]
    [DecidableEq ι] [Zero ι] [Fintype Ω₀] {H : Subgroup (_root_.Equiv.Perm Ω₀)}
    (htrans : ∀ a b : Ω₀, ∃ h ∈ H, h a = b) {t : ℕ} (x : Fin t ↪ (ι → Ω₀)) :
    2 * Fintype.card Ω₀ * Nat.card (cubeCoordSubgroup H (0 : ι)) ≤
      2 * Fintype.card Ω₀ *
        {g : cubeCoordSubgroup H (0 : ι) | Function.Injective fun r : Fin t ↦ g.val (x r) 0}.ncard +
      t ^ 2 * Nat.card (cubeCoordSubgroup H (0 : ι)) :=
  card_goodCoord_cubeCoordSubgroup_ge htrans (0 : ι) x

/-- Probability `≥ 1 - t^2 / (2 K)` that `g ∈ Γ_0` separates coordinate `0` across `x`. -/
theorem prob_goodCoordZero_cubeCoordSubgroup_ge {ι : Type w} {Ω₀ : Type u} [Finite ι]
    [DecidableEq ι] [Zero ι] [Fintype Ω₀] [Nonempty Ω₀]
    {H : Subgroup (_root_.Equiv.Perm Ω₀)} (htrans : ∀ a b : Ω₀, ∃ h ∈ H, h a = b)
    {t : ℕ} (x : Fin t ↪ (ι → Ω₀)) :
    1 - (t : ℝ) ^ 2 / (2 * (Fintype.card Ω₀ : ℝ)) ≤
      ({g : cubeCoordSubgroup H (0 : ι) |
          Function.Injective fun r : Fin t ↦ g.val (x r) 0}.ncard : ℝ) /
        (Nat.card (cubeCoordSubgroup H (0 : ι)) : ℝ) :=
  prob_goodCoord_cubeCoordSubgroup_ge htrans (0 : ι) x

/-- Along any duplicate-free schedule `L : List ι`, the fraction of walk elements failing to
separate `x : Fin t ↪ (ι → Ω₀)` on `L` is at most `t^2 / (2 K^{|L|})`. -/
theorem card_not_injective_cubeWalk_le {ι : Type w} {Ω₀ : Type u} [Finite ι] [DecidableEq ι]
    [Fintype Ω₀] {H : Subgroup (_root_.Equiv.Perm Ω₀)} (htrans : ∀ a b : Ω₀, ∃ h ∈ H, h a = b)
    {L : List ι} (hnodup : L.Nodup) {t : ℕ} (x : Fin t ↪ (ι → Ω₀)) :
    2 * (Fintype.card Ω₀) ^ L.length *
        {g : ∀ k : Fin L.length, cubeCoordSubgroup H (L.get k) |
          ¬ Function.Injective fun r : Fin t ↦ fun k : {i : ι // i ∈ L} ↦
            cubeWalkPerm H L g (x r) k.val}.ncard ≤
      t ^ 2 * Nat.card (∀ k : Fin L.length, cubeCoordSubgroup H (L.get k)) := by classical
  let _ := Fintype.ofFinite ι; let _ := Fintype.ofFinite H
  have h := subWalk_card_filter_eq H L fun w ↦
    ¬ Function.Injective fun r : Fin t ↦ fun k : {i : ι // i ∈ L} ↦ w (x r) k.val
  rw [h.1, h.2, Nat.card_eq_fintype_card, ncard_setOf_eq_card]
  exact card_not_sep_walk_le H htrans L hnodup x

/-- General hybrid total-variation bound along `L₁ ++ L₂` when `L₂` is a duplicate-free enumeration
of all coordinates in `ι`. -/
theorem tvDist_cubeWalkProb_append_le {ι : Type w} {Ω₀ : Type u} [Fintype ι] [DecidableEq ι]
    [Fintype Ω₀] [Nonempty Ω₀] {H : Subgroup (_root_.Equiv.Perm Ω₀)}
    (htrans : ∀ a b : Ω₀, ∃ h ∈ H, h a = b) (L₁ L₂ : List ι)
    (hL₂_nodup : L₂.Nodup) (hL₂_mem : ∀ i : ι, i ∈ L₂) {t : ℕ} (x : Fin t ↪ (ι → Ω₀))
    {N D : ℕ} (hD : 0 < D)
    (hbad : D * {p : (∀ k : Fin L₁.length, cubeCoordSubgroup H (L₁.get k)) ×
        (Fin t → (ι → Ω₀)) |
        ¬ IsHybridSeparating (fun r ↦ cubeWalkPerm H L₁ p.1 (x r)) p.2 L₂}.ncard ≤
      N * Nat.card ((∀ k : Fin L₁.length, cubeCoordSubgroup H (L₁.get k)) ×
        (Fin t → (ι → Ω₀)))) :
    (1 / 2 : ℝ) * ∑ y : Fin t → (ι → Ω₀),
        |cubeWalkProb H (L₁ ++ L₂) x y -
          1 / (Fintype.card Ω₀ : ℝ) ^ (Fintype.card ι * t)| ≤
      (N : ℝ) / (D : ℝ) := by classical
  let _ := Fintype.ofFinite H
  let _ (k : Fin L₁.length) : Fintype (cubeCoordSubgroup H (L₁.get k)) := Fintype.ofFinite _
  let e : WalkFamily H L₁ ≃ SubWalk H L₁ :=
    _root_.Equiv.piCongrRight fun k ↦ (cubeCoordEquiv H (L₁.get k)).toEquiv
  let eprod : WalkFamily H L₁ × (Fin t → Cube ι Ω₀) ≃ SubWalk H L₁ × (Fin t → (ι → Ω₀)) :=
    e.prodCongr (_root_.Equiv.refl _)
  have hcard : {p : SubWalk H L₁ × (Fin t → (ι → Ω₀)) |
      ¬ IsHybridSeparating (fun r ↦ cubeWalkPerm H L₁ p.1 (x r)) p.2 L₂}.ncard =
      {p : WalkFamily H L₁ × (Fin t → Cube ι Ω₀) |
        ¬ IsHybridSeparating (embAct ι Ω₀ t (walkPerm H L₁ p.1) x) p.2 L₂}.ncard := by
    rw [ncard_setOf_eq_card, ncard_setOf_eq_card, card_filter_equiv eprod.symm]
    congr 1; ext ⟨γ₁, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eprod, _root_.Equiv.symm_symm,
      _root_.Equiv.prodCongr_apply, Prod.map_apply, _root_.Equiv.refl_apply]
    rw [show cubeWalkPerm H L₁ (e γ₁) = walkPerm H L₁ γ₁ from subWalkPerm_eq_walkPerm H L₁ γ₁]; rfl
  rw [hcard, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_congr e.symm] at hbad
  simp_rw [cubeWalkProb_eq_walkProbAux]
  exact tvDist_walkProbAux_append_le H htrans L₁ L₂ hL₂_nodup hL₂_mem x hD hbad

/-- General `(|ι| + 1)`-step one-pass return walk TV bound `≤ t^2 / K` on `Fin t → (ι → Ω₀)`
for any finite `ι` with `2 ≤ Fintype.card ι`. -/
theorem tvDist_cubeReturnWalkProb_le {ι : Type w} {Ω₀ : Type u} [Fintype ι] [DecidableEq ι]
    (hι : 2 ≤ Fintype.card ι) [Fintype Ω₀] [Nonempty Ω₀] {H : Subgroup (_root_.Equiv.Perm Ω₀)}
    (htrans : ∀ a b : Ω₀, ∃ h ∈ H, h a = b) (j₀ : ι) (L_rest : List ι) (h_nodup : L_rest.Nodup)
    (hj₀ : j₀ ∉ L_rest) (h_mem : ∀ i : ι, i ≠ j₀ → i ∈ L_rest) {t : ℕ}
    (x : Fin t ↪ (ι → Ω₀)) :
    (1 / 2 : ℝ) * ∑ y : Fin t → (ι → Ω₀),
        |cubeWalkProb H ([j₀] ++ L_rest ++ [j₀]) x y -
          1 / (Fintype.card Ω₀ : ℝ) ^ (Fintype.card ι * t)| ≤
      (t : ℝ) ^ 2 / (Fintype.card Ω₀ : ℝ) := by classical
  let _ := Fintype.ofFinite H
  let L₁ : List ι := [j₀]; let L₂ : List ι := L_rest ++ [j₀]
  let W₁ := WalkFamily H L₁; let Y := Fin t → Cube ι Ω₀; let s_rest : Finset ι := L_rest.toFinset
  let B₁ : Finset W₁ := Finset.univ.filter fun γ₁ ↦
    ¬ Function.Injective fun r : Fin t ↦ fun k : {i : ι // i ∈ L₁} ↦ walkPerm H L₁ γ₁ (x r) k.val
  let B₂ : Finset Y := Finset.univ.filter fun y ↦
    ¬ Function.Injective fun r : Fin t ↦ fun i : s_rest ↦ y r i.val
  have hL₂_nodup : L₂.Nodup := List.nodup_append.mpr ⟨h_nodup, List.nodup_singleton j₀,
    fun _ ha _ hb ↦ by rw [List.mem_singleton.mp hb]; rintro rfl; exact hj₀ ha⟩
  have hL₂_mem (i : ι) : i ∈ L₂ := by by_cases hi : i = j₀ <;> simp [L₂, hi, h_mem]
  have hs_card : s_rest.card = Fintype.card ι - 1 := card_toFinset_of_ne_mem j₀ L_rest hj₀ h_mem
  simp_rw [cubeWalkProb_eq_walkProbAux]
  rw [show [j₀] ++ L_rest ++ [j₀] = L₁ ++ L₂ from List.append_assoc [j₀] L_rest [j₀]]
  refine (tvDist_walkProbAux_append_of_sub H htrans L₁ L₂ hL₂_nodup hL₂_mem x
    (B₁ := B₁) (B₂ := B₂) (B₃ := ∅)
    (c₁ := t ^ 2) (c₂ := t ^ 2) (c₃ := 0) (Nat.mul_pos (by decide) Fintype.card_pos)
    (fun γ₁ y h1 h2 _ ↦ by
      simp only [B₁, B₂, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h1 h2
      let x₁ : Y := embAct ι Ω₀ t (walkPerm H L₁ γ₁) x
      exact isHybridSeparating_of_hybridStepAux x₁ y ∅ L₂ x₁ (fun _ _ ↦ by simp)
        (hybridStepAux_append x₁ y L_rest [j₀] ∅
          (hybridStepAux_of_pair x₁ y {j₀} ∅ (fun _ _ heq ↦ h1 (funext fun ⟨i, hi⟩ ↦
            List.mem_singleton.mp hi ▸ congrFun (congrArg Prod.fst heq)
              ⟨j₀, Finset.mem_singleton_self j₀⟩))
            L_rest ∅ (fun _ hj ↦ ⟨fun hm ↦ hj₀ (Finset.mem_singleton.mp hm ▸ hj), by simp⟩)
            (Finset.disjoint_empty_right _) (Finset.Subset.refl _))
          ⟨fun _ _ heq ↦ h2 (funext fun ⟨i, hi⟩ ↦ by
            have hiL : i ∈ L_rest := by simpa [s_rest] using hi
            simpa [s_rest, hiL] using congrFun heq ⟨i, fun h ↦ hj₀ (h ▸ hiL)⟩), trivial⟩))
    (by simpa [L₁] using card_not_sep_walk_le H htrans L₁ (List.nodup_singleton j₀) x)
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2
      (Nat.le_self_pow (by omega) (Fintype.card Ω₀)))).trans
        (hs_card ▸ card_uniform_not_sep_le (ι := ι) (Ω₀ := Ω₀) t s_rest))
    (by simp)).trans_eq (by push_cast; ring)

/-- General `(|ι| + 1)`-step one-pass return walk TV bound `≤ t^2 / K` on `Fin t ↪ (ι → Ω₀)`. -/
theorem tvDist_cubeReturnWalkInjProb_le {ι : Type w} {Ω₀ : Type u} [Fintype ι] [DecidableEq ι]
    (hι : 2 ≤ Fintype.card ι) [Fintype Ω₀] [Nonempty Ω₀] {H : Subgroup (_root_.Equiv.Perm Ω₀)}
    (htrans : ∀ a b : Ω₀, ∃ h ∈ H, h a = b) (j₀ : ι) (L_rest : List ι) (h_nodup : L_rest.Nodup)
    (hj₀ : j₀ ∉ L_rest) (h_mem : ∀ i : ι, i ≠ j₀ → i ∈ L_rest) {t : ℕ}
    (x : Fin t ↪ (ι → Ω₀)) :
    (1 / 2 : ℝ) * ∑ y : Fin t ↪ (ι → Ω₀),
        |cubeWalkInjProb H ([j₀] ++ L_rest ++ [j₀]) x y -
          1 / (Fintype.card (Fin t ↪ (ι → Ω₀)) : ℝ)| ≤
      (t : ℝ) ^ 2 / (Fintype.card Ω₀ : ℝ) :=
  (tvDist_cubeWalkInjProb_le_tvDist_cubeWalkProb H _ x).trans
    (tvDist_cubeReturnWalkProb_le hι htrans j₀ L_rest h_nodup hj₀ h_mem x)

/-- General three-block two-pass TV mixing bound `≤ 3 t^2 / (2 K^m)` on `Fin t → (ι → Ω₀)`. -/
theorem tvDist_cubeThreeBlockWalkProb_le {ι : Type w} {Ω₀ : Type u} [Fintype ι] [DecidableEq ι]
    [Fintype Ω₀] [Nonempty Ω₀] {H : Subgroup (_root_.Equiv.Perm Ω₀)}
    (htrans : ∀ a b : Ω₀, ∃ h ∈ H, h a = b) (A B C : List ι)
    (h_nodup : (A ++ B ++ C).Nodup) (h_mem : ∀ i : ι, i ∈ A ++ B ++ C)
    {m : ℕ} (hmAB : m ≤ A.length + B.length) (hmBC : m ≤ B.length + C.length)
    (hmCA : m ≤ C.length + A.length) {t : ℕ} (x : Fin t ↪ (ι → Ω₀)) :
    (1 / 2 : ℝ) * ∑ y : Fin t → (ι → Ω₀),
        |cubeWalkProb H (A ++ B ++ C ++ A ++ B) x y -
          1 / (Fintype.card Ω₀ : ℝ) ^ (Fintype.card ι * t)| ≤
      3 * (t : ℝ) ^ 2 / (2 * (Fintype.card Ω₀ : ℝ) ^ m) := by classical
  let _ := Fintype.ofFinite H; have hAB_nodup := h_nodup.of_append_left
  have hABC_disj := (List.nodup_append.mp h_nodup).2.2
  have hAB_disj : List.Disjoint A B :=
    fun _ ha hb ↦ (List.nodup_append.mp hAB_nodup).2.2 _ ha _ hb rfl
  have hB_nodup := hAB_nodup.of_append_right; have hC_nodup := (List.nodup_append.mp h_nodup).2.1
  have hAC_disj : List.Disjoint A C :=
    fun _ ha hc ↦ hABC_disj _ (List.mem_append_left B ha) _ hc rfl
  have hBC_disj : List.Disjoint B C :=
    fun _ hb hc ↦ hABC_disj _ (List.mem_append_right A hb) _ hc rfl
  let L₁ := A ++ B; let L₂ := C ++ A ++ B
  have hCA_nodup : (C ++ A).Nodup := List.nodup_append.mpr
    ⟨hC_nodup, hAB_nodup.of_append_left, fun _ hc _ ha h ↦ hAC_disj ha (h ▸ hc)⟩
  have hL₂_nodup : L₂.Nodup := List.nodup_append.mpr ⟨hCA_nodup, hB_nodup, fun _ hi _ hb h ↦
    (List.mem_append.mp hi).elim (fun hc ↦ hBC_disj hb (h ▸ hc)) (fun ha ↦ hAB_disj ha (h ▸ hb))⟩
  have hL₂_mem (i : ι) : i ∈ L₂ := by
    have hi := h_mem i; simp only [L₂, List.mem_append] at hi ⊢; tauto
  let W₁ := WalkFamily H L₁; let Y := Fin t → Cube ι Ω₀
  let s_CA := (C ++ A).toFinset; let s_B := B.toFinset; let s_C := C.toFinset
  let midProj (p : W₁ × Y) (r : Fin t) : (s_B → Ω₀) × (s_C → Ω₀) :=
    (fun i ↦ walkPerm H L₁ p.1 (x r) i.val, fun i ↦ p.2 r i.val)
  let B₁ : Finset W₁ := Finset.univ.filter fun γ₁ ↦
    ¬ Function.Injective fun r : Fin t ↦ fun k : {i : ι // i ∈ L₁} ↦ walkPerm H L₁ γ₁ (x r) k.val
  let B₂ : Finset Y := Finset.univ.filter fun y ↦
    ¬ Function.Injective fun r : Fin t ↦ fun i : s_CA ↦ y r i.val
  let B₃ : Finset (W₁ × Y) := Finset.univ.filter fun p ↦ ¬ Function.Injective (midProj p)
  have hK : 0 < Fintype.card Ω₀ := Fintype.card_pos
  have hb₃ : 2 * (Fintype.card Ω₀) ^ m * B₃.card ≤
      t ^ 2 * (Fintype.card W₁ * Fintype.card Y) := by
    rw [← Fintype.card_prod]; refine two_mul_card_not_injective_le midProj fun {r₁ r₂} hne ↦ ?_
    let BW : Finset W₁ := Finset.univ.filter fun γ₁ ↦
      ∀ i ∈ B, walkPerm H L₁ γ₁ (x r₁) i = walkPerm H L₁ γ₁ (x r₂) i
    let BY : Finset Y := Finset.univ.filter fun y ↦ ∀ i ∈ s_C, y r₁ i = y r₂ i
    rw [show ((Finset.univ : Finset (W₁ × Y)).filter fun p ↦ midProj p r₁ = midProj p r₂) =
        BW ×ˢ BY from Finset.ext fun ⟨γ₁, y⟩ ↦ by
      simp [midProj, BW, BY, s_B, s_C, funext_iff, Prod.mk.injEq, Subtype.forall,
        List.mem_toFinset], Finset.card_product, Fintype.card_prod]
    have hbY : (Fintype.card Ω₀) ^ C.length * BY.card = Fintype.card Y := by
      simpa [Y, BY, s_C, List.toFinset_card_of_nodup hC_nodup] using
        card_uniform_pair_collision (ι := ι) (Ω₀ := Ω₀) hne s_C
    refine (Nat.mul_le_mul_right _ (by simpa [pow_add] using Nat.pow_le_pow_right hK hmBC)).trans ?_
    rw [mul_mul_mul_comm, hbY]
    exact Nat.mul_le_mul_right _
      (card_pair_collision_walk_append_right H htrans A B hB_nodup (x.injective.ne hne))
  simp_rw [cubeWalkProb_eq_walkProbAux]
  rw [show A ++ B ++ C ++ A ++ B = L₁ ++ L₂ by simp [L₁, L₂, List.append_assoc]]
  refine (tvDist_walkProbAux_append_of_sub H htrans L₁ L₂ hL₂_nodup hL₂_mem x
    (B₁ := B₁) (B₂ := B₂) (B₃ := B₃) (c₁ := t ^ 2) (c₂ := t ^ 2) (c₃ := t ^ 2)
    (Nat.mul_pos (by decide) (Nat.pow_pos hK))
    (fun γ₁ y h1 h2 h3 ↦ by
      simp only [B₁, B₂, B₃, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h1 h2 h3
      exact threeBlock_isHybridSeparating A B C hAB_disj hAC_disj hBC_disj
        (fun _ _ heq ↦ h1 (funext fun ⟨i, hi⟩ ↦ congrFun heq ⟨i, List.mem_toFinset.mpr hi⟩))
        h2 h3)
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2
      (Nat.pow_le_pow_right hK (hmAB.trans_eq (List.length_append.symm))))).trans
      (card_not_sep_walk_le H htrans L₁ hAB_nodup x))
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hK
      (by simpa only [s_CA, List.toFinset_card_of_nodup hCA_nodup, List.length_append]
        using hmCA)))).trans (card_uniform_not_sep_le (ι := ι) (Ω₀ := Ω₀) t s_CA))
    hb₃).trans_eq ?_
  push_cast; ring

/-- General three-block two-pass TV mixing bound `≤ 3 t^2 / (2 K^m)` on `Fin t ↪ (ι → Ω₀)`. -/
theorem tvDist_cubeThreeBlockWalkInjProb_le {ι : Type w} {Ω₀ : Type u} [Fintype ι] [DecidableEq ι]
    [Fintype Ω₀] [Nonempty Ω₀] {H : Subgroup (_root_.Equiv.Perm Ω₀)}
    (htrans : ∀ a b : Ω₀, ∃ h ∈ H, h a = b) (A B C : List ι)
    (h_nodup : (A ++ B ++ C).Nodup) (h_mem : ∀ i : ι, i ∈ A ++ B ++ C)
    {m : ℕ} (hmAB : m ≤ A.length + B.length) (hmBC : m ≤ B.length + C.length)
    (hmCA : m ≤ C.length + A.length) {t : ℕ} (x : Fin t ↪ (ι → Ω₀)) :
    (1 / 2 : ℝ) * ∑ y : Fin t ↪ (ι → Ω₀),
        |cubeWalkInjProb H (A ++ B ++ C ++ A ++ B) x y -
          1 / (Fintype.card (Fin t ↪ (ι → Ω₀)) : ℝ)| ≤
      3 * (t : ℝ) ^ 2 / (2 * (Fintype.card Ω₀ : ℝ) ^ m) :=
  (tvDist_cubeWalkInjProb_le_tvDist_cubeWalkProb H _ x).trans
    (tvDist_cubeThreeBlockWalkProb_le htrans A B C h_nodup h_mem hmAB hmBC hmCA x)

/-- Matrix representation of `PaperLib.Equiv.Perm.cubeWalkAvg` in terms of `cubeWalkInjProb`. -/
theorem cubeWalkAvg_apply {ι : Type w} {Ω₀ : Type u} [Fintype ι] [DecidableEq ι] [Fintype Ω₀]
    (H : Subgroup (_root_.Equiv.Perm Ω₀)) (t : ℕ) (L : List ι)
    (v : EuclideanSpace ℂ (Fin t ↪ (ι → Ω₀))) (x : Fin t ↪ (ι → Ω₀)) :
    cubeWalkAvg H t L v x =
      ∑ y : Fin t ↪ (ι → Ω₀), (cubeWalkInjProb H L x y : ℂ) * v y := by classical
  let _ : Fintype (SubWalk H L) := Fintype.ofFinite _
  dsimp only [cubeWalkAvg]
  rw [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, Nat.card_eq_fintype_card]
  simp_rw [show ∀ g,
      (ContRepresentation.ofPerm (embAct ι Ω₀ t) ((cubeWalkPerm H L g)⁻¹) v).ofLp x =
        v.ofLp (embAct ι Ω₀ t (cubeWalkPerm H L g) x) from fun g ↦ by
      rw [ContRepresentation.ofPerm_apply_apply, map_inv, inv_inv]]
  rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (SubWalk H L)))
    (t := (Finset.univ : Finset (Fin t ↪ (ι → Ω₀))))
    (g := fun g ↦ embAct ι Ω₀ t (cubeWalkPerm H L g) x) (fun _ _ ↦ Finset.mem_univ _),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_congr rfl fun _ hg ↦ by rw [(Finset.mem_filter.mp hg).2], Finset.sum_const,
    nsmul_eq_mul, cubeWalkInjProb, ncard_setOf_eq_card, Nat.card_eq_fintype_card,
    Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast, div_eq_inv_mul,
    mul_assoc]

/-- Schur contraction for `cubeWalkAvg` along `L.reverse ++ L` on mean-zero vectors. -/
theorem norm_cubeWalkAvg_reverse_append_le {ι : Type w} {Ω₀ : Type u} [Fintype ι] [DecidableEq ι]
    [Fintype Ω₀] {H : Subgroup (_root_.Equiv.Perm Ω₀)} (L : List ι) {t : ℕ} {ε : ℝ}
    (hε_nn : 0 ≤ ε) (htv : ∀ z : Fin t ↪ (ι → Ω₀), (1 / 2 : ℝ) * ∑ y : Fin t ↪ (ι → Ω₀),
      |cubeWalkInjProb H L z y - 1 / (Fintype.card (Fin t ↪ (ι → Ω₀)) : ℝ)| ≤ ε)
    {v : EuclideanSpace ℂ (Fin t ↪ (ι → Ω₀))}
    (hv_orth : v ∈ (ContRepresentation.ofPerm (embeddingPermHom (Fin t) (ι → Ω₀))).invariantsᗮ) :
    ‖cubeWalkAvg H t (L.reverse ++ L) v‖ ≤ (2 * ε) * ‖v‖ := by classical
  let X := Fin t ↪ (ι → Ω₀)
  rcases isEmpty_or_nonempty X with _ | ⟨_⟩
  · rw [Subsingleton.elim (cubeWalkAvg H t (L.reverse ++ L) v) 0, Subsingleton.elim v 0]; simp
  · have hv_sum : (∑ y : X, v y) = 0 := by
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] using
        (Submodule.mem_orthogonal _ _).mp hv_orth (WithLp.toLp 2 fun _ : X ↦ (1 : ℂ))
          fun g ↦ by ext x; rw [ContRepresentation.ofPerm_apply_apply]
    let uX : ℝ := 1 / (Fintype.card X : ℝ); let w := cubeWalkAvg H t (L.reverse ++ L) v
    let Δ (x y : X) : ℝ := |cubeWalkInjProb H (L.reverse ++ L) x y - uX|
    have hrow (x : X) : (∑ y : X, Δ x y) ≤ 2 * ε := by
      have hsum1 := sum_cubeWalkInjProb_eq_one H L.reverse x
      calc ∑ y : X, Δ x y
          ≤ ∑ y : X, ∑ z : X,
              cubeWalkInjProb H L.reverse x z * |cubeWalkInjProb H L z y - uX| :=
            Finset.sum_le_sum fun y _ ↦ by
              dsimp only [Δ]; conv_lhs => rw [cubeWalkInjProb_append,
                show uX = ∑ z : X, cubeWalkInjProb H L.reverse x z * uX by
                  rw [← Finset.sum_mul, hsum1, one_mul], ← Finset.sum_sub_distrib]
              refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun z _ ↦ ?_)
              rw [← mul_sub, abs_mul, abs_of_nonneg (cubeWalkInjProb_nonneg H L.reverse x z)]
        _ ≤ 2 * ε := by
            rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
            refine (Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
              (show (∑ y : X, |cubeWalkInjProb H L z y - uX|) ≤ 2 * ε by
                have hz := htv z; dsimp only [uX, X] at *; linarith)
              (cubeWalkInjProb_nonneg H L.reverse x z)).trans ?_
            rw [← Finset.sum_mul, hsum1, one_mul]
    have hpt_sq (x : X) : ‖w x‖ ^ 2 ≤ (2 * ε) * ∑ y : X, Δ x y * ‖v y‖ ^ 2 := by
      have hnorm_le : ‖w x‖ ≤ ∑ y : X, Δ x y * ‖v y‖ := by
        rw [show w x = ∑ y : X, ((cubeWalkInjProb H (L.reverse ++ L) x y - uX : ℝ) : ℂ) * v y by
          rw [cubeWalkAvg_apply]; simp_rw [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib,
            ← Finset.mul_sum, hv_sum, mul_zero, sub_zero]; rfl]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs])
      have hcs : (∑ y : X, Δ x y * ‖v y‖) ^ 2 ≤
          (∑ y : X, Δ x y) * ∑ y : X, Δ x y * ‖v y‖ ^ 2 := by
        simp_rw [show ∀ y : X, Δ x y * ‖v y‖ = Real.sqrt (Δ x y) * (Real.sqrt (Δ x y) * ‖v y‖)
          from fun y ↦ by rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]]
        exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun y ↦ Real.sqrt (Δ x y))
          (fun y ↦ Real.sqrt (Δ x y) * ‖v y‖)).trans_eq (congrArg₂ (· * ·)
          (Finset.sum_congr rfl fun _ _ ↦ Real.sq_sqrt (abs_nonneg _))
          (Finset.sum_congr rfl fun _ _ ↦ by rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]))
      exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans (hcs.trans
        (mul_le_mul_of_nonneg_right (hrow x) (Finset.sum_nonneg fun _ _ ↦ by positivity)))
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [EuclideanSpace.norm_sq_eq w]
    calc ∑ x : X, ‖w x‖ ^ 2
        ≤ ∑ x : X, (2 * ε) * ∑ y : X, Δ x y * ‖v y‖ ^ 2 := Finset.sum_le_sum fun x _ ↦ hpt_sq x
      _ ≤ (2 * ε) * ∑ y : X, (2 * ε) * ‖v y‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ ?_) (by positivity)
          rw [← Finset.sum_mul, show (∑ x : X, Δ x y) = ∑ x : X, Δ y x from
            Finset.sum_congr rfl fun x _ ↦ by
              dsimp only [Δ]
              rw [← cubeWalkInjProb_reverse_eq H (L.reverse ++ L) x y,
                List.reverse_append, List.reverse_reverse]]
          exact mul_le_mul_of_nonneg_right (hrow y) (sq_nonneg _)
      _ = (2 * ε * ‖v‖) ^ 2 := by rw [← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq v]; ring

/-- Telescoping displacement bound `‖cubeWalkAvg H t L v - v‖ ≤ L.length * δ * ‖v‖`. -/
theorem norm_cubeWalkAvg_sub_le {ι : Type w} {Ω₀ : Type u} [Fintype ι] [DecidableEq ι]
    [Fintype Ω₀] {H : Subgroup (_root_.Equiv.Perm Ω₀)} (t : ℕ) (L : List ι) {δ : ℝ}
    {v : EuclideanSpace ℂ (Fin t ↪ (ι → Ω₀))}
    (hδ : ∀ j ∈ L, ∀ g ∈ cubeCoordSubgroup H j,
      ‖ContRepresentation.ofPerm (embeddingPermHom (Fin t) (ι → Ω₀)) g v - v‖ ≤ δ * ‖v‖) :
    ‖cubeWalkAvg H t L v - v‖ ≤ (L.length : ℝ) * δ * ‖v‖ := by classical
  let _ : Fintype (SubWalk H L) := Fintype.ofFinite _
  let π := ContRepresentation.ofPerm (embAct ι Ω₀ t)
  have hc_pos : (0 : ℝ) < Fintype.card (SubWalk H L) := Nat.cast_pos.mpr Fintype.card_pos
  dsimp only [cubeWalkAvg]; rw [Nat.card_eq_fintype_card]
  rw [show ((Fintype.card (SubWalk H L) : ℂ)⁻¹) • ∑ g : SubWalk H L,
        π ((cubeWalkPerm H L g)⁻¹) v - v =
      ((Fintype.card (SubWalk H L) : ℂ)⁻¹) •
        ∑ g : SubWalk H L, (π ((cubeWalkPerm H L g)⁻¹) v - v) by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_sub,
      inv_smul_smul₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)],
    norm_smul, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun g _ ↦ norm_cubeWalkPerm_sub_le H t L hδ g)) (by positivity)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hc_pos.ne']

/-- General Hilbert contraction for any schedule `L : List ι` with uniform TV distance `ε < 1/2`:
`‖v‖ ≤ (2 * L.length / (1 - 2 * ε)) * δ * ‖v‖`. -/
theorem norm_le_of_cubeWalkInjProb_tvDist {ι : Type w} {Ω₀ : Type u} [Fintype ι] [DecidableEq ι]
    [Fintype Ω₀] {H : Subgroup (_root_.Equiv.Perm Ω₀)} {t : ℕ} (L : List ι) {ε : ℝ}
    (hε_nn : 0 ≤ ε) (hε_lt : ε < 1 / 2)
    (htv : ∀ z : Fin t ↪ (ι → Ω₀), (1 / 2 : ℝ) * ∑ y : Fin t ↪ (ι → Ω₀),
      |cubeWalkInjProb H L z y - 1 / (Fintype.card (Fin t ↪ (ι → Ω₀)) : ℝ)| ≤ ε)
    {v : EuclideanSpace ℂ (Fin t ↪ (ι → Ω₀))}
    (hv_orth : v ∈ (ContRepresentation.ofPerm (embeddingPermHom (Fin t) (ι → Ω₀))).invariantsᗮ)
    {δ : ℝ} (hδ : ∀ j ∈ L, ∀ g ∈ cubeCoordSubgroup H j,
      ‖ContRepresentation.ofPerm (embeddingPermHom (Fin t) (ι → Ω₀)) g v - v‖ ≤ δ * ‖v‖) :
    ‖v‖ ≤ (2 * (L.length : ℝ) / (1 - 2 * ε)) * δ * ‖v‖ := by
  have hS_norm := norm_cubeWalkAvg_reverse_append_le L hε_nn htv hv_orth
  have hS_sub := norm_cubeWalkAvg_sub_le t (L.reverse ++ L) (δ := δ) fun j hj ↦
    hδ j (by simpa [List.mem_append, List.mem_reverse] using hj)
  rw [List.length_append, List.length_reverse, ← two_mul, Nat.cast_mul, Nat.cast_ofNat] at hS_sub
  have htri : ‖v‖ ≤ ‖cubeWalkAvg H t (L.reverse ++ L) v‖ +
      ‖cubeWalkAvg H t (L.reverse ++ L) v - v‖ := by
    simpa only [sub_sub_cancel] using
      norm_sub_le (cubeWalkAvg H t (L.reverse ++ L) v) (cubeWalkAvg H t (L.reverse ++ L) v - v)
  have hpos : 0 < 1 - 2 * ε := by linarith
  refine le_of_mul_le_mul_left ?_ hpos
  calc (1 - 2 * ε) * ‖v‖ ≤ 2 * (L.length : ℝ) * δ * ‖v‖ := by linarith
    _ = (1 - 2 * ε) * ((2 * (L.length : ℝ) / (1 - 2 * ε)) * δ * ‖v‖) := by field_simp [hpos.ne']

/-- General linear-regime Hilbert contraction (`4 t^2 ≤ K`) via the `(|ι| + 1)`-step return
schedule (`2 ≤ Fintype.card ι`), giving constant `4 * (|ι| + 1)`. -/
theorem norm_le_of_cubeReturnWalk_almostInvariant {ι : Type w} {Ω₀ : Type u} [Fintype ι]
    [DecidableEq ι] (hι : 2 ≤ Fintype.card ι) [Fintype Ω₀] [Nonempty Ω₀]
    {H : Subgroup (_root_.Equiv.Perm Ω₀)} (htrans : ∀ a b : Ω₀, ∃ h ∈ H, h a = b)
    (j₀ : ι) (L_rest : List ι) (h_nodup : L_rest.Nodup) (hj₀ : j₀ ∉ L_rest)
    (h_mem : ∀ i : ι, i ≠ j₀ → i ∈ L_rest) {t : ℕ} (htK : 4 * t ^ 2 ≤ Fintype.card Ω₀)
    {v : EuclideanSpace ℂ (Fin t ↪ (ι → Ω₀))}
    (hv_orth : v ∈ (ContRepresentation.ofPerm (embeddingPermHom (Fin t) (ι → Ω₀))).invariantsᗮ)
    {δ : ℝ} (hδ : ∀ g ∈ ⋃ j : ι, (cubeCoordSubgroup H j : _root_.Set (_root_.Equiv.Perm (ι → Ω₀))),
      ‖ContRepresentation.ofPerm (embeddingPermHom (Fin t) (ι → Ω₀)) g v - v‖ ≤ δ * ‖v‖) :
    ‖v‖ ≤ (4 * ((Fintype.card ι : ℝ) + 1)) * δ * ‖v‖ := by
  let L := [j₀] ++ L_rest ++ [j₀]
  have hlen : L.length = Fintype.card ι + 1 := by
    have hc := List.toFinset_card_of_nodup h_nodup ▸ card_toFinset_of_ne_mem j₀ L_rest hj₀ h_mem
    simp only [L, List.length_append, List.length_singleton]; omega
  refine (norm_le_of_cubeWalkInjProb_tvDist L (ε := 1 / 4) (by norm_num) (by norm_num)
    (fun z ↦ (tvDist_cubeReturnWalkInjProb_le hι htrans j₀ L_rest h_nodup hj₀ h_mem z).trans (by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos) (by norm_num),
        mul_comm _ 4, one_mul]
      exact mod_cast htK))
    hv_orth (fun j _ g hg ↦ hδ g (_root_.Set.mem_iUnion.mpr ⟨j, hg⟩))).trans_eq ?_
  rw [hlen]; push_cast; ring

/-- General three-block Hilbert contraction (`15 t^2 ≤ K^m`) along `A ++ B ++ C ++ A ++ B`. -/
theorem norm_le_of_cubeThreeBlockWalk_almostInvariant {ι : Type w} {Ω₀ : Type u} [Fintype ι]
    [DecidableEq ι] [Fintype Ω₀] [Nonempty Ω₀] {H : Subgroup (_root_.Equiv.Perm Ω₀)}
    (htrans : ∀ a b : Ω₀, ∃ h ∈ H, h a = b) (A B C : List ι) (h_nodup : (A ++ B ++ C).Nodup)
    (h_mem : ∀ i : ι, i ∈ A ++ B ++ C) {m : ℕ} (hmAB : m ≤ A.length + B.length)
    (hmBC : m ≤ B.length + C.length) (hmCA : m ≤ C.length + A.length)
    {t : ℕ} (htK : 15 * t ^ 2 ≤ Fintype.card Ω₀ ^ m)
    {v : EuclideanSpace ℂ (Fin t ↪ (ι → Ω₀))}
    (hv_orth : v ∈ (ContRepresentation.ofPerm (embeddingPermHom (Fin t) (ι → Ω₀))).invariantsᗮ)
    {δ : ℝ} (hδ : ∀ g ∈ ⋃ j : ι, (cubeCoordSubgroup H j : _root_.Set (_root_.Equiv.Perm (ι → Ω₀))),
      ‖ContRepresentation.ofPerm (embeddingPermHom (Fin t) (ι → Ω₀)) g v - v‖ ≤ δ * ‖v‖) :
    ‖v‖ ≤ ((5 / 2 : ℝ) * ((A ++ B ++ C ++ A ++ B).length : ℝ)) * δ * ‖v‖ :=
  (norm_le_of_cubeWalkInjProb_tvDist (A ++ B ++ C ++ A ++ B) (ε := 1 / 10)
    (by norm_num) (by norm_num)
    (fun z ↦ (tvDist_cubeThreeBlockWalkInjProb_le htrans A B C h_nodup h_mem hmAB hmBC hmCA z).trans
      (by
        have hK_pos : (0 : ℝ) < Fintype.card Ω₀ := Nat.cast_pos.mpr Fintype.card_pos
        rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
        calc 3 * (t : ℝ) ^ 2 * 10 = 2 * (15 * (t : ℝ) ^ 2) := by ring
          _ ≤ 2 * (Fintype.card Ω₀ : ℝ) ^ m := by gcongr; exact mod_cast htK))
    hv_orth (fun j _ g hg ↦ hδ g (_root_.Set.mem_iUnion.mpr ⟨j, hg⟩))).trans_eq (by ring)

/-- Transition probability `p^{(7)}_x(y)` on `(Fin 6 → Ω₀)^t` along `[0, 1, 2, 3, 4, 5, 0]`. -/
@[expose] noncomputable def cubeSevenStepProb {Ω₀ : Type u} (H : Subgroup (_root_.Equiv.Perm Ω₀))
    {t : ℕ} (x : Fin t ↪ (Fin 6 → Ω₀)) (y : Fin t → (Fin 6 → Ω₀)) : ℝ :=
  cubeWalkProb H [(0 : Fin 6), 1, 2, 3, 4, 5, 0] x y

/-- Transition probability `p^{(7)}_x(y)` on `Fin t ↪ (Fin 6 → Ω₀)`. -/
@[expose] noncomputable def cubeSevenStepInjProb {Ω₀ : Type u} (H : Subgroup (_root_.Equiv.Perm Ω₀))
    {t : ℕ} (x y : Fin t ↪ (Fin 6 → Ω₀)) : ℝ :=
  cubeWalkInjProb H [(0 : Fin 6), 1, 2, 3, 4, 5, 0] x y

/-- Total-variation bound `≤ 2 t^2 / K` for the `7`-step walk on `(Fin 6 → Ω₀)^t`. -/
theorem tvDist_cubeSevenStepProb_le {Ω₀ : Type u} [Fintype Ω₀] [Nonempty Ω₀]
    {H : Subgroup (_root_.Equiv.Perm Ω₀)} (htrans : ∀ a b : Ω₀, ∃ h ∈ H, h a = b)
    {t : ℕ} (x : Fin t ↪ (Fin 6 → Ω₀)) :
    (1 / 2 : ℝ) * ∑ y : Fin t → (Fin 6 → Ω₀),
        |cubeSevenStepProb H x y - 1 / (Fintype.card Ω₀ : ℝ) ^ (6 * t)| ≤
      2 * (t : ℝ) ^ 2 / (Fintype.card Ω₀ : ℝ) := by
  have htv := tvDist_cubeReturnWalkProb_le (ι := Fin 6) (by decide) htrans
    (0 : Fin 6) [(1 : Fin 6), 2, 3, 4, 5] (by decide) (by decide) (by decide) x
  rw [Fintype.card_fin] at htv
  exact htv.trans (div_le_div_of_nonneg_right (by linarith [sq_nonneg (t : ℝ)]) (Nat.cast_nonneg _))

/-- Total-variation bound `≤ 2 t^2 / K` for the `7`-step walk on `Fin t ↪ (Fin 6 → Ω₀)`. -/
theorem tvDist_cubeSevenStepInjProb_le {Ω₀ : Type u} [Fintype Ω₀] [Nonempty Ω₀]
    {H : Subgroup (_root_.Equiv.Perm Ω₀)} (htrans : ∀ a b : Ω₀, ∃ h ∈ H, h a = b)
    {t : ℕ} (x : Fin t ↪ (Fin 6 → Ω₀)) :
    (1 / 2 : ℝ) * ∑ y : Fin t ↪ (Fin 6 → Ω₀),
        |cubeSevenStepInjProb H x y - 1 / (Fintype.card (Fin t ↪ (Fin 6 → Ω₀)) : ℝ)| ≤
      2 * (t : ℝ) ^ 2 / (Fintype.card Ω₀ : ℝ) :=
  (tvDist_cubeWalkInjProb_le_tvDist_cubeWalkProb H _ x).trans
    (by simpa [cubeSevenStepProb, Fintype.card_fin] using tvDist_cubeSevenStepProb_le htrans x)

/-- Transition probability `p^{(10)}_x(y)` on `(Fin 6 → Ω₀)^t` along `[0..5, 0..3]`. -/
@[expose] noncomputable def cubeTenStepProb {Ω₀ : Type u} (H : Subgroup (_root_.Equiv.Perm Ω₀))
    {t : ℕ} (x : Fin t ↪ (Fin 6 → Ω₀)) (y : Fin t → (Fin 6 → Ω₀)) : ℝ :=
  cubeWalkProb H [(0 : Fin 6), 1, 2, 3, 4, 5, 0, 1, 2, 3] x y

/-- Transition probability `p^{(10)}_x(y)` on `Fin t ↪ (Fin 6 → Ω₀)` along `[0..5, 0..3]`. -/
@[expose] noncomputable def cubeTenStepInjProb {Ω₀ : Type u} (H : Subgroup (_root_.Equiv.Perm Ω₀))
    {t : ℕ} (x y : Fin t ↪ (Fin 6 → Ω₀)) : ℝ :=
  cubeWalkInjProb H [(0 : Fin 6), 1, 2, 3, 4, 5, 0, 1, 2, 3] x y

/-- Total-variation bound `≤ 2 t^2 / K^4` for the `10`-step walk on `(Fin 6 → Ω₀)^t`. -/
theorem tvDist_cubeTenStepProb_le {Ω₀ : Type u} [Fintype Ω₀] [Nonempty Ω₀]
    {H : Subgroup (_root_.Equiv.Perm Ω₀)} (htrans : ∀ a b : Ω₀, ∃ h ∈ H, h a = b)
    {t : ℕ} (x : Fin t ↪ (Fin 6 → Ω₀)) :
    (1 / 2 : ℝ) * ∑ y : Fin t → (Fin 6 → Ω₀),
        |cubeTenStepProb H x y - 1 / (Fintype.card Ω₀ : ℝ) ^ (6 * t)| ≤
      2 * (t : ℝ) ^ 2 / (Fintype.card Ω₀ : ℝ) ^ 4 := by
  have htv := tvDist_cubeThreeBlockWalkProb_le htrans [(0 : Fin 6), 1] [(2 : Fin 6), 3]
    [(4 : Fin 6), 5] (by decide) (by decide) (m := 4) (by decide) (by decide) (by decide) x
  rw [Fintype.card_fin] at htv; refine htv.trans ?_
  have hK4 : (0 : ℝ) < (Fintype.card Ω₀ : ℝ) ^ 4 := by positivity
  rw [div_le_div_iff₀ (by positivity) hK4]; nlinarith [sq_nonneg (t : ℝ)]

/-- Total-variation bound `≤ 2 t^2 / K^4` for the `10`-step walk on `Fin t ↪ (Fin 6 → Ω₀)`. -/
theorem tvDist_cubeTenStepInjProb_le {Ω₀ : Type u} [Fintype Ω₀] [Nonempty Ω₀]
    {H : Subgroup (_root_.Equiv.Perm Ω₀)} (htrans : ∀ a b : Ω₀, ∃ h ∈ H, h a = b)
    {t : ℕ} (x : Fin t ↪ (Fin 6 → Ω₀)) :
    (1 / 2 : ℝ) * ∑ y : Fin t ↪ (Fin 6 → Ω₀),
        |cubeTenStepInjProb H x y - 1 / (Fintype.card (Fin t ↪ (Fin 6 → Ω₀)) : ℝ)| ≤
      2 * (t : ℝ) ^ 2 / (Fintype.card Ω₀ : ℝ) ^ 4 :=
  (tvDist_cubeWalkInjProb_le_tvDist_cubeWalkProb H _ x).trans
    (by simpa [cubeTenStepProb, Fintype.card_fin] using tvDist_cubeTenStepProb_le htrans x)

/-- Hilbert contraction (`4 t^2 ≤ K`): mean-zero `v` with displacement `≤ δ ‖v‖` on `⋃ j, Γ_j`
satisfies `‖v‖ ≤ 28 δ ‖v‖`. -/
theorem norm_le_mul_of_cubeCoordSubgroup_almostInvariant_of_linear {Ω₀ : Type u} [Fintype Ω₀]
    [Nonempty Ω₀] {H : Subgroup (_root_.Equiv.Perm Ω₀)} (htrans : ∀ a b : Ω₀, ∃ h ∈ H, h a = b)
    {t : ℕ} (htK : 4 * t ^ 2 ≤ Fintype.card Ω₀)
    {v : EuclideanSpace ℂ (Fin t ↪ (Fin 6 → Ω₀))}
    (hv_orth : v ∈ (ContRepresentation.ofPerm (embeddingPermHom (Fin t) (Fin 6 → Ω₀))).invariantsᗮ)
    {δ : ℝ} (hδ : ∀ g ∈ ⋃ j : Fin 6,
        (cubeCoordSubgroup H j : _root_.Set (_root_.Equiv.Perm (Fin 6 → Ω₀))),
      ‖ContRepresentation.ofPerm (embeddingPermHom (Fin t) (Fin 6 → Ω₀)) g v - v‖ ≤ δ * ‖v‖) :
    ‖v‖ ≤ 28 * δ * ‖v‖ := by
  have h := norm_le_of_cubeReturnWalk_almostInvariant (ι := Fin 6) (by decide) htrans
    (0 : Fin 6) [(1 : Fin 6), 2, 3, 4, 5] (by decide) (by decide) (by decide) htK hv_orth hδ
  rw [Fintype.card_fin] at h; norm_num at h; exact h

/-- Hilbert contraction (`20 t^2 ≤ K^4`): mean-zero `v` with displacement `≤ δ ‖v‖` on `⋃ j, Γ_j`
satisfies `‖v‖ ≤ 25 δ ‖v‖`. -/
theorem norm_le_mul_of_cubeCoordSubgroup_almostInvariant {Ω₀ : Type u} [Fintype Ω₀] [Nonempty Ω₀]
    {H : Subgroup (_root_.Equiv.Perm Ω₀)} (htrans : ∀ a b : Ω₀, ∃ h ∈ H, h a = b)
    {t : ℕ} (htK : 20 * t ^ 2 ≤ Fintype.card Ω₀ ^ 4)
    {v : EuclideanSpace ℂ (Fin t ↪ (Fin 6 → Ω₀))}
    (hv_orth : v ∈ (ContRepresentation.ofPerm (embeddingPermHom (Fin t) (Fin 6 → Ω₀))).invariantsᗮ)
    {δ : ℝ} (hδ : ∀ g ∈ ⋃ j : Fin 6,
        (cubeCoordSubgroup H j : _root_.Set (_root_.Equiv.Perm (Fin 6 → Ω₀))),
      ‖ContRepresentation.ofPerm (embeddingPermHom (Fin t) (Fin 6 → Ω₀)) g v - v‖ ≤ δ * ‖v‖) :
    ‖v‖ ≤ 25 * δ * ‖v‖ :=
  (norm_le_of_cubeThreeBlockWalk_almostInvariant htrans [(0 : Fin 6), 1] [(2 : Fin 6), 3]
    [(4 : Fin 6), 5] (by decide) (by decide) (m := 4) (by decide) (by decide) (by decide)
    (by omega) hv_orth hδ).trans_eq (by norm_num)

end

end Equiv.Perm

end PaperLib
