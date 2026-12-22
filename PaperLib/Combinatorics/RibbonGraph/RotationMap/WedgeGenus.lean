module

public import PaperLib.Combinatorics.GraphMinor.GridForcing.RibbonGenus
public import PaperLib.Combinatorics.SimpleGraph.OnePointUnion.Basic

import PaperLib.Combinatorics.RibbonGraph.Contraction
import PaperLib.GroupTheory.Perm.FirstReturn.Basic
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Cut-Vertex Additivity of Orientable Graph Genus for One-Point Unions

This module proves the Battle–Harary–Kodama–Youngs (1962) cut-vertex additivity theorem for the
combinatorial orientable genus `SimpleGraph.graphGenus` under one-point unions:

1. **Edgeless genus**: `SimpleGraph.graphGenus_eq_zero_of_isEmpty_dart` shows that every finite
   simple graph with no darts has `graphGenus = 0`.
2. **One-point union additivity**: `SimpleGraph.graphGenus_onePointUnionPair` establishes
   `(onePointUnionPair G₁ G₂ x₁ x₂).graphGenus = G₁.graphGenus + G₂.graphGenus` for all finite
   simple graphs `G₁`, `G₂`. For connected graphs, the upper bound splices optimal rotation
   systems by a vertex-dart swap at the cut vertex, while the lower bound applies first-return
   cycle counting on dart exits together with vertex-cycle merging at the cut vertex; the general
   finite case then follows by separating connected components disjoint from the basepoints via
   `SimpleGraph.graphGenus_sum`.

## Main declarations

* `SimpleGraph.graphGenus_eq_zero_of_isEmpty_dart`
* `SimpleGraph.graphGenus_onePointUnionPair`

## References

* Christian Millichap, Fabian Salinas, *Embedding Grid Graphs on Surfaces*, arXiv:2104.12270
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Equiv Equiv.Perm MulAction TauCeti

namespace SimpleGraph

/-! ### 1. Rotation Genus Helpers for Connected and Edgeless Graphs -/

section GenusHelpers

/-- Any finite simple graph with no darts (equivalently, no edges) has orientable combinatorial
genus `0`. -/
theorem graphGenus_eq_zero_of_isEmpty_dart {V : Type*} [Finite V] {H : SimpleGraph V}
    (hempty : IsEmpty H.Dart) : H.graphGenus = 0 := by
  have hrot : IsGraphRotation H 1 := fun d ↦ hempty.elim d
  have hrg : rotationGenus H 1 = 0 := by
    let hfinD : Fintype H.Dart := Fintype.ofIsEmpty
    have h2 := two_mul_rotationGenus H 1
    have hcard : Nat.card (orbitRel.Quotient
        (Subgroup.closure ({1, dartSymmPerm H} : Set (Perm H.Dart))) H.Dart) = 0 := by
      have hq : IsEmpty (orbitRel.Quotient
          (Subgroup.closure ({1, dartSymmPerm H} : Set (Perm H.Dart))) H.Dart) :=
        ⟨fun q ↦ Quotient.inductionOn q fun d ↦ hempty.elim d⟩
      exact Nat.card_eq_zero.mpr (Or.inl hq)
    have hχ : dartEulerChar (1 : Perm H.Dart) (dartSymmPerm H) = 0 := by
      rw [dartEulerChar_eq_sum_sub_card, orbitCount_def, orbitCount_def, orbitCount_def]
      have hq : ∀ σ : Perm H.Dart, Nat.card (Quotient (SameCycle.setoid σ)) = 0 := fun σ ↦
        Nat.card_eq_zero.mpr (Or.inl ⟨fun q ↦ Quotient.inductionOn q fun d ↦ hempty.elim d⟩)
      rw [hq, hq, hq, Fintype.card_eq_zero]; rfl
    omega
  exact Nat.eq_zero_of_le_zero ((graphGenus_le_rotationGenus hrot).trans (le_of_eq hrg))

private lemma dartFst_surjective_of_connected {V : Type*} {H : SimpleGraph V}
    (hconn : H.Connected) (hd : Nonempty H.Dart) :
    Function.Surjective (fun d : H.Dart ↦ d.fst) := fun v ↦ by
  obtain ⟨d₀⟩ := hd
  by_cases hv : v = d₀.fst
  · exact ⟨d₀, hv.symm⟩
  · obtain ⟨p⟩ := hconn.preconnected v d₀.fst
    cases p with
    | nil => exact (hv rfl).elim
    | @cons _ w _ hvw _ => exact ⟨⟨(v, w), hvw⟩, rfl⟩

private lemma orbitCount_isGraphRotation_of_connected {V : Type*} {H : SimpleGraph V}
    (hconn : H.Connected) (hd : Nonempty H.Dart) {ρ : Perm H.Dart} (hρ : IsGraphRotation H ρ) :
    orbitCount ρ = Nat.card V := by
  let φ : Quotient (SameCycle.setoid ρ) → V :=
    Quotient.lift (fun d : H.Dart ↦ d.fst) fun d₁ d₂ h ↦ (hρ d₁ d₂).mp h
  have hbij : Function.Bijective φ :=
    ⟨fun q₁ q₂ h ↦ Quotient.inductionOn₂ q₁ q₂ (fun d₁ d₂ h ↦
        Quotient.sound ((hρ d₁ d₂).mpr h)) h,
     fun v ↦ let ⟨d, hd⟩ := dartFst_surjective_of_connected hconn hd v; ⟨Quotient.mk _ d, hd⟩⟩
  rw [orbitCount_def, Nat.card_congr (Equiv.ofBijective φ hbij)]

private lemma two_mul_rotationGenus_of_connected {V : Type*} [Finite V] {H : SimpleGraph V}
    [Fintype H.Dart] (hconn : H.Connected) (hd : Nonempty H.Dart) {ρ : Perm H.Dart}
    (hρ : IsGraphRotation H ρ) :
    2 * (rotationGenus H ρ : ℤ) =
      2 - (Nat.card V : ℤ) + (involutionEdgeCount (dartSymmPerm H) : ℤ) -
        (orbitCount (dartSymmPerm H * ρ) : ℤ) := by
  have horb : Nat.card (orbitRel.Quotient
      (Subgroup.closure ({ρ, dartSymmPerm H} : Set (Perm H.Dart))) H.Dart) = 1 :=
    @TauCeti.MulAction.card_orbitRelQuotient_eq_one
      (Subgroup.closure {ρ, dartSymmPerm H}) H.Dart _ _ hd
      (isPretransitive_closure_of_connected hconn hρ)
  have htwo := two_mul_rotationGenus H ρ
  have hV := orbitCount_isGraphRotation_of_connected hconn hd hρ
  rw [horb, dartEulerChar_def, hV] at htwo
  omega

private lemma exists_dart_fst_eq_of_connected_nontrivial {V : Type*} {H : SimpleGraph V}
    (hconn : H.Connected) [Nontrivial V] (x : V) :
    ∃ d : H.Dart, d.fst = x := by
  obtain ⟨y, hy⟩ := exists_ne x
  obtain ⟨p⟩ := hconn.preconnected x y
  cases p with
  | nil => exact (hy rfl).elim
  | @cons _ w _ hxw _ => exact ⟨⟨(x, w), hxw⟩, rfl⟩

end GenusHelpers

/-! ### 2. Permutation Merging and First-Return Cycle Counting -/

section PermMergingAndFirstReturn

private lemma sameCycle_permCongr_iff {X Y : Type*} (e : X ≃ Y) (σ : Perm X) (a b : Y) :
    (e.permCongr σ).SameCycle a b ↔ σ.SameCycle (e.symm a) (e.symm b) := by
  have hpow : ∀ k : ℤ, ((e.permCongr σ) ^ k) a = e ((σ ^ k) (e.symm a)) := fun k ↦ by
    have h := map_zpow e.permCongrHom σ k
    change ((e.permCongr σ) ^ k) a = _
    rw [← Equiv.permCongrHom_coe, ← h, Equiv.permCongrHom_coe, Equiv.permCongr_apply]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, e.injective (by simpa [← hpow k] using hk)⟩,
    fun ⟨k, hk⟩ ↦ ⟨k, by rw [hpow k, hk, Equiv.apply_symm_apply]⟩⟩

private lemma orbitCount_le_orbitCount_prod_mul_add_length {X : Type*} [Finite X] [DecidableEq X]
    (σ : Perm X) {L : List (Perm X)} (hL : ∀ g ∈ L, g.IsSwap) :
    orbitCount σ ≤ orbitCount (L.prod * σ) + L.length := by
  induction L with
  | nil => simp
  | cons g L ih =>
    obtain ⟨a, b, _, hgab⟩ := hL g (by simp)
    have h1 := Equiv.Perm.orbitCount_le_orbitCount_swap_mul_add_one (L.prod * σ) a b
    have h2 := ih (fun h hh ↦ hL h (by simp [hh]))
    simp only [List.prod_cons, hgab, mul_assoc, List.length_cons] at h1 ⊢
    omega

private lemma prop_swap_iff {X : Type*} [DecidableEq X] (p : X → Prop) {a b : X}
    (ha : p a) (hb : p b) (x : X) : p (Equiv.swap a b x) ↔ p x := by
  by_cases hxa : x = a
  · simp [hxa, ha, hb]
  · by_cases hxb : x = b
    · simp [hxb, ha, hb]
    · simp [Equiv.swap_apply_of_ne_of_ne hxa hxb]

private lemma prod_apply_eq_of_not_prop {X : Type*} [DecidableEq X] (p : X → Prop)
    {L : List (Perm X)} (hL : ∀ g ∈ L, ∃ a b : X, p a ∧ p b ∧ g = Equiv.swap a b)
    {x : X} (hx : ¬ p x) : L.prod x = x := by
  induction L with
  | nil => rfl
  | cons g L ih =>
    obtain ⟨a, b, ha, hb, rfl⟩ := hL g (by simp)
    simp only [List.prod_cons, Perm.mul_apply, ih (fun h hh ↦ hL h (by simp [hh]))]
    exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hx (h ▸ ha)) (fun h ↦ hx (h ▸ hb))

private lemma sameCycle_prod_mul_of_not_prop {X : Type*} [DecidableEq X] {p : X → Prop}
    {π : Perm X} (hp : ∀ x, p (π x) ↔ p x) {L : List (Perm X)}
    (hL : ∀ g ∈ L, ∃ a b : X, p a ∧ p b ∧ g = Equiv.swap a b) {x y : X} (hx : ¬ p x) :
    (L.prod * π).SameCycle x y ↔ π.SameCycle x y := by
  have hinv_p : ∀ z, ¬ p z → (L.prod)⁻¹ z = z := fun z hz ↦
    L.prod.injective (by simp [prod_apply_eq_of_not_prop p hL hz])
  have hpow : ∀ k : ℤ, ((L.prod * π) ^ k) x = (π ^ k) x ∧ ¬ p ((π ^ k) x) := fun k ↦ by
    refine Int.induction_on k ⟨rfl, hx⟩ ?_ ?_
    · intro n ih
      rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, zpow_add, zpow_one, Perm.mul_apply,
        Perm.mul_apply, ih.1]
      have hnot : ¬ p (π ((π ^ (n : ℤ)) x)) := fun h ↦ ih.2 ((hp _).mp h)
      exact ⟨prod_apply_eq_of_not_prop p hL hnot, hnot⟩
    · intro n ih
      rw [sub_eq_add_neg, add_comm (-(n : ℤ)) (-1), zpow_add, zpow_neg_one, zpow_add, zpow_neg_one,
        Perm.mul_apply, Perm.mul_apply, ih.1, mul_inv_rev, Perm.mul_apply, hinv_p _ ih.2]
      exact ⟨rfl, fun h ↦ ih.2 (by simpa using (hp (π⁻¹ ((π ^ (-(n : ℤ))) x))).mpr h)⟩
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, (hpow k).1.symm.trans hk⟩, fun ⟨k, hk⟩ ↦ ⟨k, (hpow k).1.trans hk⟩⟩

private lemma firstReturn_eq_subtypePerm_of_invariant {α : Type*} [Finite α] (σ : Perm α)
    (p : α → Prop) [DecidablePred p] (hp : ∀ x, p (σ x) ↔ p x) :
    σ.firstReturn p = σ.subtypePerm hp := by
  ext x; exact congrArg Subtype.val (σ.firstReturn_apply_of_apply p ((hp x.val).mpr x.property))

private lemma subtypePerm_sameCycle_iff {X : Type*} [Finite X] {p : X → Prop} {π : Perm X}
    (hp : ∀ x, p (π x) ↔ p x) (u v : {x : X // p x}) :
    (π.subtypePerm hp).SameCycle u v ↔ π.SameCycle u.val v.val := by
  classical
  rw [← firstReturn_eq_subtypePerm_of_invariant π p hp, sameCycle_firstReturn_iff]

private lemma exists_swap_list_isSingleCycleOn_of_invariant {X : Type*} [Finite X] [DecidableEq X]
    (π : Perm X) (p : X → Prop) (hp : ∀ x, p (π x) ↔ p x) (hne : ∃ x₀, p x₀) :
    ∃ (L : List (Perm X)),
      (∀ g ∈ L, ∃ a b : X, p a ∧ p b ∧ a ≠ b ∧ g = Equiv.swap a b) ∧
      L.length + 1 = orbitCount (π.subtypePerm hp) ∧
      (∀ x, p ((L.prod * π) x) ↔ p x) ∧
      (∀ a b, p a → p b → (L.prod * π).SameCycle a b) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  have _ : Nonempty {x : X // p x} := ⟨⟨x₀, hx₀⟩⟩
  suffices h : ∀ (n : ℕ) (π : Perm X) (hp : ∀ x, p (π x) ↔ p x),
      orbitCount (π.subtypePerm hp) = n + 1 →
      ∃ (L : List (Perm X)),
        (∀ g ∈ L, ∃ a b : X, p a ∧ p b ∧ a ≠ b ∧ g = Equiv.swap a b) ∧
        L.length = n ∧ (∀ x, p ((L.prod * π) x) ↔ p x) ∧
        (∀ a b, p a → p b → (L.prod * π).SameCycle a b) by
    have hpos : 0 < orbitCount (π.subtypePerm hp) := Perm.orbitCount_pos _
    obtain ⟨L, hL, hlen, hinv, hcyc⟩ := h (orbitCount (π.subtypePerm hp) - 1) π hp (by omega)
    exact ⟨L, hL, by omega, hinv, hcyc⟩
  intro n
  induction n with
  | zero =>
    intro π hp hcnt
    refine ⟨[], fun _ hm ↦ (List.not_mem_nil hm).elim, rfl, hp, fun a b ha hb ↦ ?_⟩
    exact (subtypePerm_sameCycle_iff hp ⟨a, ha⟩ ⟨b, hb⟩).mp
      (orbitCount_le_one_iff.mp (by omega : orbitCount (π.subtypePerm hp) ≤ 1) ⟨a, ha⟩ ⟨b, hb⟩)
  | succ n ih =>
    intro π hp hcnt
    have hnot : ¬ orbitCount (π.subtypePerm hp) ≤ 1 := by omega
    rw [orbitCount_le_one_iff] at hnot
    push Not at hnot
    obtain ⟨u, v, huv⟩ := hnot
    have hne_uv : u.val ≠ v.val := fun heq ↦ huv (Subtype.ext heq ▸ SameCycle.refl _ _)
    let π₁ : Perm X := Equiv.swap u.val v.val * π
    have hp₁ : ∀ x, p (π₁ x) ↔ p x :=
        fun x ↦ (prop_swap_iff p u.property v.property (π x)).trans (hp x)
    have hsub : π₁.subtypePerm hp₁ = Equiv.swap u v * π.subtypePerm hp := by
      ext ⟨w, hw⟩; dsimp [Perm.subtypePerm, Perm.mul_apply, π₁]
      simp only [Equiv.swap_apply_def]; split_ifs with h1 h2 <;> simp_all [Subtype.ext_iff]
    have hcnt₁ : orbitCount (π₁.subtypePerm hp₁) = n + 1 := by
      have hmerge := TauCeti.orbitCount_swap_mul_add_one_of_not_sameCycle huv
      rw [← hsub] at hmerge; omega
    obtain ⟨L', hL', hlen', hinv', hcyc'⟩ := ih π₁ hp₁ hcnt₁
    refine ⟨L' ++ [Equiv.swap u.val v.val], fun g hg ↦ ?_, by simp [hlen'], ?_, ?_⟩
    · rcases List.mem_append.mp hg with hg | hg
      · exact hL' g hg
      · rw [List.mem_singleton.mp hg]; exact ⟨u.val, v.val, u.property, v.property, hne_uv, rfl⟩
    · simpa [List.prod_append, mul_assoc, π₁] using hinv'
    · intro a b ha hb; simpa [List.prod_append, mul_assoc, π₁] using hcyc' a b ha hb

private lemma orbitCount_eq_orbitCount_firstReturn_add {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Perm α) (p : α → Prop) [DecidablePred p] :
    orbitCount σ = orbitCount (σ.firstReturn p) +
      (σ.orbitsFinset.filter fun O ↦ ∀ x ∈ O, ¬ p x).card := by
  classical
  let S₁ := σ.orbitsFinset.filter fun O ↦ ∃ x ∈ O, p x
  let S₂ := σ.orbitsFinset.filter fun O ↦ ∀ x ∈ O, ¬ p x
  have hpart : σ.orbitsFinset.card = S₁.card + S₂.card := by
    have h := Finset.card_filter_add_card_filter_not (s := σ.orbitsFinset) (fun O ↦ ∃ x ∈ O, p x)
    have hS₂ : σ.orbitsFinset.filter (fun O ↦ ¬ ∃ x ∈ O, p x) = S₂ := by ext O; simp [S₂]
    rw [hS₂] at h; exact h.symm
  have hS₁ : S₁.card = (σ.firstReturn p).orbitsFinset.card := by
    refine Finset.card_bij (fun O _ ↦ O.subtype p) ?_ ?_ ?_
    · intro O hO
      simp only [S₁, Finset.mem_filter, mem_orbitsFinset] at hO
      obtain ⟨⟨y, rfl⟩, x, hx, hpx⟩ := hO
      rw [permOrbit_eq_permOrbit_iff.mpr (mem_permOrbit.mp hx), mem_orbitsFinset]
      refine ⟨⟨x, hpx⟩, ?_⟩
      ext z; simp [Finset.mem_subtype, mem_permOrbit, sameCycle_firstReturn_iff]
    · intro O₁ hO₁ O₂ hO₂ hsub
      simp only [S₁, Finset.mem_filter, mem_orbitsFinset] at hO₁ hO₂
      obtain ⟨⟨y₁, rfl⟩, x₁, hx₁, hpx₁⟩ := hO₁
      obtain ⟨⟨y₂, rfl⟩, -, -, -⟩ := hO₂
      have hx₁_sub : ⟨x₁, hpx₁⟩ ∈ (σ.permOrbit y₁).subtype p := Finset.mem_subtype.mpr hx₁
      rw [hsub, Finset.mem_subtype] at hx₁_sub
      exact (permOrbit_eq_permOrbit_iff.mpr (mem_permOrbit.mp hx₁)).trans
        (permOrbit_eq_permOrbit_iff.mpr (mem_permOrbit.mp hx₁_sub)).symm
    · intro O' hO'
      rw [mem_orbitsFinset] at hO'
      obtain ⟨⟨x, hpx⟩, rfl⟩ := hO'
      refine ⟨σ.permOrbit x, Finset.mem_filter.mpr
        ⟨permOrbit_mem_orbitsFinset σ x, x, self_mem_permOrbit σ x, hpx⟩, ?_⟩
      ext z; simp [Finset.mem_subtype, mem_permOrbit, sameCycle_firstReturn_iff]
  rw [← card_orbitsFinset, hpart, hS₁, card_orbitsFinset]

end PermMergingAndFirstReturn

/-! ### 3. Exit Bijection and First-Return Cycle Identity on Disjoint Sums -/

section SumFirstReturn

variable {D₁ D₂ : Type*}

private def sumInlVal : ∀ x : D₁ ⊕ D₂, x.isLeft → D₁
  | Sum.inl a, _ => a

private def sumInrVal : ∀ x : D₁ ⊕ D₂, x.isRight → D₂
  | Sum.inr b, _ => b

@[simp] private lemma inl_sumInlVal : ∀ (x : D₁ ⊕ D₂) (hx : x.isLeft),
    Sum.inl (sumInlVal x hx) = x
  | Sum.inl _, _ => rfl

@[simp] private lemma inr_sumInrVal : ∀ (x : D₁ ⊕ D₂) (hx : x.isRight),
    Sum.inr (sumInrVal x hx) = x
  | Sum.inr _, _ => rfl

private def isLeftEquiv (D₁ D₂ : Type*) : {x : D₁ ⊕ D₂ // x.isLeft} ≃ D₁ where
  toFun x := sumInlVal x.val x.property
  invFun a := ⟨Sum.inl a, rfl⟩
  left_inv x := Subtype.ext (inl_sumInlVal x.val x.property)
  right_inv _ := rfl

private def isRightEquiv (D₁ D₂ : Type*) : {x : D₁ ⊕ D₂ // x.isRight} ≃ D₂ where
  toFun x := sumInrVal x.val x.property
  invFun b := ⟨Sum.inr b, rfl⟩
  left_inv x := Subtype.ext (inr_sumInrVal x.val x.property)
  right_inv _ := rfl

private lemma isLeft_eq_true_iff_not_isRight (x : D₁ ⊕ D₂) :
    (x.isLeft = true) ↔ ¬ (x.isRight = true) := by cases x <;> simp

private lemma isRight_eq_true_iff_not_isLeft (x : D₁ ⊕ D₂) :
    (x.isRight = true) ↔ ¬ (x.isLeft = true) := by cases x <;> simp

section FiniteSum

variable [Finite D₁] [Finite D₂]

private noncomputable def leftReturn (τ : Perm (D₁ ⊕ D₂)) : Perm D₁ :=
  (isLeftEquiv D₁ D₂).permCongr (τ.firstReturn (fun x : D₁ ⊕ D₂ ↦ x.isLeft))

private noncomputable def rightReturn (φ : Perm (D₁ ⊕ D₂)) : Perm D₂ :=
  (isRightEquiv D₁ D₂).permCongr (φ.firstReturn (fun x : D₁ ⊕ D₂ ↦ x.isRight))

omit [Finite D₁] [Finite D₂] in
private lemma inl_isLeftEquiv (y : {x : D₁ ⊕ D₂ // x.isLeft}) :
    Sum.inl (isLeftEquiv D₁ D₂ y) = y.val := inl_sumInlVal y.val y.property

omit [Finite D₁] [Finite D₂] in
private lemma inr_isRightEquiv (y : {x : D₁ ⊕ D₂ // x.isRight}) :
    Sum.inr (isRightEquiv D₁ D₂ y) = y.val := inr_sumInrVal y.val y.property

omit [Finite D₁] [Finite D₂] in
private lemma isLeftEquiv_symm_apply (a : D₁) :
    (isLeftEquiv D₁ D₂).symm a = ⟨Sum.inl a, rfl⟩ := rfl

omit [Finite D₁] [Finite D₂] in
private lemma isRightEquiv_symm_apply (b : D₂) :
    (isRightEquiv D₁ D₂).symm b = ⟨Sum.inr b, rfl⟩ := rfl

private lemma inl_leftReturn_apply (τ : Perm (D₁ ⊕ D₂)) (a : D₁) :
    Sum.inl (leftReturn τ a) =
      (τ ^ τ.firstReturnTime (fun x : D₁ ⊕ D₂ ↦ x.isLeft) ⟨Sum.inl a, rfl⟩) (Sum.inl a) := by
  rw [leftReturn, Equiv.permCongr_apply, inl_isLeftEquiv, isLeftEquiv_symm_apply]
  exact τ.coe_firstReturn_apply _ _

private lemma inr_rightReturn_apply (φ : Perm (D₁ ⊕ D₂)) (b : D₂) :
    Sum.inr (rightReturn φ b) =
      (φ ^ φ.firstReturnTime (fun x : D₁ ⊕ D₂ ↦ x.isRight) ⟨Sum.inr b, rfl⟩) (Sum.inr b) := by
  rw [rightReturn, Equiv.permCongr_apply, inr_isRightEquiv, isRightEquiv_symm_apply]
  exact φ.coe_firstReturn_apply _ _

private lemma inl_leftReturn_eq_of_isLeft (τ : Perm (D₁ ⊕ D₂)) {a : D₁}
    (ha : (τ (Sum.inl a)).isLeft) : Sum.inl (leftReturn τ a) = τ (Sum.inl a) := by
  have ht := τ.firstReturnTime_eq_one_of_apply (fun x : D₁ ⊕ D₂ ↦ x.isLeft)
    (x := ⟨Sum.inl a, rfl⟩) ha
  simpa [ht] using inl_leftReturn_apply τ a

private lemma inr_rightReturn_eq_of_isRight (φ : Perm (D₁ ⊕ D₂)) {b : D₂}
    (hb : (φ (Sum.inr b)).isRight) : Sum.inr (rightReturn φ b) = φ (Sum.inr b) := by
  have ht := φ.firstReturnTime_eq_one_of_apply (fun x : D₁ ⊕ D₂ ↦ x.isRight)
    (x := ⟨Sum.inr b, rfl⟩) hb
  simpa [ht] using inr_rightReturn_apply φ b

private noncomputable def exitTo (τ : Perm (D₁ ⊕ D₂))
    (a : {a : D₁ // (τ (Sum.inl a)).isRight}) :
    {b : D₂ // (τ (Sum.inr b)).isLeft} := by
  let r := τ.firstReturnTime (fun x : D₁ ⊕ D₂ ↦ x.isLeft) ⟨Sum.inl a.val, rfl⟩
  have hr_pos : 0 < r := τ.firstReturnTime_pos _ _
  have hr_ne1 : r ≠ 1 := fun h1 ↦ (isLeft_eq_true_iff_not_isRight _).mp
    ((τ.firstReturnTime_eq_one_iff
        (fun x : D₁ ⊕ D₂ ↦ x.isLeft) ⟨Sum.inl a.val, rfl⟩).mp h1) a.property
  have hnotL : ¬ ((τ ^ (r - 1)) (Sum.inl a.val)).isLeft :=
    τ.not_prop_pow_apply_of_lt_firstReturnTime (fun x : D₁ ⊕ D₂ ↦ x.isLeft)
      ⟨Sum.inl a.val, rfl⟩ (by omega) (by omega)
  have hR : ((τ ^ (r - 1)) (Sum.inl a.val)).isRight := (isRight_eq_true_iff_not_isLeft _).mpr hnotL
  refine ⟨sumInrVal ((τ ^ (r - 1)) (Sum.inl a.val)) hR, ?_⟩
  rw [inr_sumInrVal, ← Perm.mul_apply, ← pow_succ', show r - 1 + 1 = r by omega]
  exact τ.pow_firstReturnTime_apply_prop (fun x : D₁ ⊕ D₂ ↦ x.isLeft) ⟨Sum.inl a.val, rfl⟩

private lemma tau_inr_exitTo (τ : Perm (D₁ ⊕ D₂)) (a : {a : D₁ // (τ (Sum.inl a)).isRight}) :
    τ (Sum.inr (exitTo τ a).val) = Sum.inl (leftReturn τ a.val) := by
  dsimp [exitTo]
  rw [inr_sumInrVal, ← Perm.mul_apply, ← pow_succ']
  set r := τ.firstReturnTime (fun x : D₁ ⊕ D₂ ↦ x.isLeft) ⟨Sum.inl a.val, rfl⟩
  have hr_ne1 : r ≠ 1 := fun h1 ↦ (isLeft_eq_true_iff_not_isRight _).mp
    ((τ.firstReturnTime_eq_one_iff
        (fun x : D₁ ⊕ D₂ ↦ x.isLeft) ⟨Sum.inl a.val, rfl⟩).mp h1) a.property
  have hr_pos : 0 < r := τ.firstReturnTime_pos _ _
  rw [show r - 1 + 1 = r by omega, ← inl_leftReturn_apply τ a.val]

private noncomputable def exitFrom (τ : Perm (D₁ ⊕ D₂))
    (b : {b : D₂ // (τ (Sum.inr b)).isLeft}) :
    {a : D₁ // (τ (Sum.inl a)).isRight} := by
  let a' : D₁ := sumInlVal (τ (Sum.inr b.val)) b.property
  have hinv_a' : τ⁻¹ (Sum.inl a') = Sum.inr b.val := by
    rw [← (inl_sumInlVal _ b.property).symm]; simp
  let r' := τ⁻¹.firstReturnTime (fun x : D₁ ⊕ D₂ ↦ x.isLeft) ⟨Sum.inl a', rfl⟩
  have hr'_pos : 0 < r' := τ⁻¹.firstReturnTime_pos _ _
  have hr'_ne1 : r' ≠ 1 := fun h1 ↦ by
    have hL := (τ⁻¹.firstReturnTime_eq_one_iff (fun x : D₁ ⊕ D₂ ↦ x.isLeft)
      ⟨Sum.inl a', rfl⟩).mp h1
    rw [hinv_a'] at hL; simp at hL
  have hnotL : ¬ ((τ⁻¹ ^ (r' - 1)) (Sum.inl a')).isLeft :=
    τ⁻¹.not_prop_pow_apply_of_lt_firstReturnTime (fun x : D₁ ⊕ D₂ ↦ x.isLeft)
      ⟨Sum.inl a', rfl⟩ (by omega) (by omega)
  have haL : ((τ⁻¹ ^ r') (Sum.inl a')).isLeft :=
    τ⁻¹.pow_firstReturnTime_apply_prop (fun x : D₁ ⊕ D₂ ↦ x.isLeft) ⟨Sum.inl a', rfl⟩
  refine ⟨sumInlVal ((τ⁻¹ ^ r') (Sum.inl a')) haL, ?_⟩
  rw [inl_sumInlVal]
  have hstep : τ ((τ⁻¹ ^ r') (Sum.inl a')) = (τ⁻¹ ^ (r' - 1)) (Sum.inl a') := by
    have hpow : (τ⁻¹ ^ r') (Sum.inl a') = τ⁻¹ ((τ⁻¹ ^ (r' - 1)) (Sum.inl a')) := by
      rw [← Perm.mul_apply, ← pow_succ', show r' - 1 + 1 = r' by omega]
    rw [hpow]; simp
  rw [hstep]
  exact (isRight_eq_true_iff_not_isLeft _).mpr hnotL

private lemma inl_leftReturn_exitFrom (τ : Perm (D₁ ⊕ D₂))
    (b : {b : D₂ // (τ (Sum.inr b)).isLeft}) :
    Sum.inl (leftReturn τ (exitFrom τ b).val) = τ (Sum.inr b.val) := by
  have h_inv_eq : leftReturn τ⁻¹ (sumInlVal (τ (Sum.inr b.val)) b.property) = (exitFrom τ b).val :=
    Sum.inl.inj (by dsimp [exitFrom]; rw [inl_sumInlVal, inl_leftReturn_apply])
  have hlinv : (leftReturn τ)⁻¹ = leftReturn τ⁻¹ := Equiv.ext fun a ↦
    (leftReturn τ).symm_apply_eq.mpr (by
      rw [leftReturn, leftReturn, Equiv.permCongr_apply, Equiv.permCongr_apply,
        Equiv.symm_apply_apply, ← τ.inv_firstReturn (fun x : D₁ ⊕ D₂ ↦ x.isLeft),
        ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, Equiv.apply_symm_apply])
  have hact : leftReturn τ (exitFrom τ b).val = sumInlVal (τ (Sum.inr b.val)) b.property := by
    rw [← h_inv_eq, ← hlinv]; exact (leftReturn τ).apply_symm_apply _
  rw [hact, inl_sumInlVal]

private noncomputable def exitEquiv (τ : Perm (D₁ ⊕ D₂)) :
    {a : D₁ // (τ (Sum.inl a)).isRight} ≃ {b : D₂ // (τ (Sum.inr b)).isLeft} where
  toFun := exitTo τ
  invFun := exitFrom τ
  left_inv a := Subtype.ext ((leftReturn τ).injective (Sum.inl.inj
    (by rw [inl_leftReturn_exitFrom, tau_inr_exitTo])))
  right_inv b := Subtype.ext (Sum.inr.inj (τ.injective
    (by rw [tau_inr_exitTo, inl_leftReturn_exitFrom])))

private lemma permCongr_firstReturn_exitEquiv (τ : Perm (D₁ ⊕ D₂))
    {α₁ : Perm D₁} {α₂ : Perm D₂} (hα₂ : Function.Involutive α₂) :
    let f₁ : Perm D₁ := α₁ * leftReturn τ
    let φ : Perm (D₁ ⊕ D₂) := Perm.sumCongr α₁ α₂ * τ
    let τ₂ : Perm D₂ := α₂ * rightReturn φ
    (exitEquiv τ).permCongr (f₁.firstReturn (fun a ↦ (τ (Sum.inl a)).isRight)) =
      τ₂.firstReturn (fun b ↦ (τ (Sum.inr b)).isLeft) := by
  intro f₁ φ τ₂
  let X₁ : D₁ → Prop := fun a ↦ (τ (Sum.inl a)).isRight
  let X₂ : D₂ → Prop := fun b ↦ (τ (Sum.inr b)).isLeft
  ext b
  obtain ⟨a, rfl⟩ := (exitEquiv τ).surjective b
  simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  set u : {a : D₁ // X₁ a} := f₁.firstReturn X₁ a
  set s : ℕ := f₁.firstReturnTime X₁ a
  have hs_pos : 0 < s := f₁.firstReturnTime_pos X₁ a
  have hφ_pow : ∀ m : ℕ, 1 ≤ m → m ≤ s →
      (φ ^ m) (Sum.inr (exitEquiv τ a).val) = Sum.inl ((f₁ ^ m) a.val) := fun m hm1 hms ↦ by
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm0
      · simp only [Nat.zero_add, pow_one, φ, Perm.mul_apply]
        change Perm.sumCongr α₁ α₂ (τ (Sum.inr (exitTo τ a).val)) =
            Sum.inl (α₁ (leftReturn τ a.val))
        rw [tau_inr_exitTo]; rfl
      · have hL : (τ (Sum.inl ((f₁ ^ m) a.val))).isLeft := (isLeft_eq_true_iff_not_isRight _).mpr
          (f₁.not_prop_pow_apply_of_lt_firstReturnTime X₁ a hm0 hms)
        rw [pow_succ', Perm.mul_apply, ih hm0 (by omega), pow_succ', Perm.mul_apply]
        change Perm.sumCongr α₁ α₂ (τ (Sum.inl ((f₁ ^ m) a.val))) =
          Sum.inl (α₁ (leftReturn τ ((f₁ ^ m) a.val)))
        rw [← inl_leftReturn_eq_of_isLeft τ hL]; rfl
  have hφ_s : (φ ^ s) (Sum.inr (exitEquiv τ a).val) = Sum.inl u.val := hφ_pow s hs_pos le_rfl
  have huR : (τ (Sum.inl u.val)).isRight := u.property
  have hτu : τ (Sum.inl u.val) = Sum.inr (sumInrVal (τ (Sum.inl u.val)) huR) :=
    (inr_sumInrVal _ huR).symm
  have hφ_s1 : (φ ^ (s + 1)) (Sum.inr (exitEquiv τ a).val) =
      Sum.inr (α₂ (sumInrVal (τ (Sum.inl u.val)) huR)) := by
    rw [pow_succ', Perm.mul_apply, hφ_s]
    change Perm.sumCongr α₁ α₂ (τ (Sum.inl u.val)) = _
    conv_lhs => arg 2; rw [hτu]
    rfl
  have htime_φ : φ.firstReturnTime (fun x : D₁ ⊕ D₂ ↦ x.isRight)
      ⟨Sum.inr (exitEquiv τ a).val, rfl⟩ = s + 1 := by
    rw [firstReturnTime_eq_iff]
    exact ⟨by omega, by rw [hφ_s1]; rfl, fun k hk0 hk ↦ by rw [hφ_pow k hk0 (by omega)]; simp⟩
  have hτ₂_1 : Sum.inr (τ₂ (exitEquiv τ a).val) = τ (Sum.inl u.val) := by
    have hrr := inr_rightReturn_apply φ (exitEquiv τ a).val
    rw [htime_φ, hφ_s1] at hrr
    change Sum.inr (α₂ (rightReturn φ (exitEquiv τ a).val)) = τ (Sum.inl u.val)
    rw [Sum.inr.inj hrr, hα₂ _, inr_sumInrVal]
  set ru := τ.firstReturnTime (fun x : D₁ ⊕ D₂ ↦ x.isLeft) ⟨Sum.inl u.val, rfl⟩
  have hru_pos : 0 < ru := τ.firstReturnTime_pos _ _
  have hru_ne1 : ru ≠ 1 := fun h1 ↦ (isLeft_eq_true_iff_not_isRight _).mp
    ((τ.firstReturnTime_eq_one_iff (fun x : D₁ ⊕ D₂ ↦ x.isLeft) ⟨Sum.inl u.val, rfl⟩).mp h1) huR
  have hτ₂_pow : ∀ j : ℕ, 1 ≤ j → j ≤ ru - 1 →
      Sum.inr ((τ₂ ^ j) (exitEquiv τ a).val) = (τ ^ j) (Sum.inl u.val) := fun j hj1 hjru ↦ by
    induction j with
    | zero => omega
    | succ j ih =>
      rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj0
      · simpa using hτ₂_1
      · have hR : ((τ ^ (j + 1)) (Sum.inl u.val)).isRight := (isRight_eq_true_iff_not_isLeft _).mpr
          (τ.not_prop_pow_apply_of_lt_firstReturnTime (fun x : D₁ ⊕ D₂ ↦ x.isLeft)
            ⟨Sum.inl u.val, rfl⟩ (by omega) (by omega))
        have hstep_τ : τ (Sum.inr ((τ₂ ^ j) (exitEquiv τ a).val)) =
            Sum.inr (sumInrVal ((τ ^ (j + 1)) (Sum.inl u.val)) hR) := by
          rw [ih hj0 (by omega), ← Perm.mul_apply, ← pow_succ', inr_sumInrVal]
        have hφ_j : φ (Sum.inr ((τ₂ ^ j) (exitEquiv τ a).val)) =
            Sum.inr (α₂ (sumInrVal ((τ ^ (j + 1)) (Sum.inl u.val)) hR)) := by
          change Perm.sumCongr α₁ α₂ (τ (Sum.inr ((τ₂ ^ j) (exitEquiv τ a).val))) = _
          rw [hstep_τ]; rfl
        have hrr_j : rightReturn φ ((τ₂ ^ j) (exitEquiv τ a).val) =
            α₂ (sumInrVal ((τ ^ (j + 1)) (Sum.inl u.val)) hR) :=
          Sum.inr.inj (by rw [inr_rightReturn_eq_of_isRight φ (by rw [hφ_j]; rfl), hφ_j])
        rw [pow_succ', Perm.mul_apply]
        change Sum.inr (α₂ (rightReturn φ ((τ₂ ^ j) (exitEquiv τ a).val))) = _
        rw [hrr_j, hα₂ _, inr_sumInrVal]
  have htime_τ₂ : τ₂.firstReturnTime X₂ (exitEquiv τ a) = ru - 1 := by
    rw [firstReturnTime_eq_iff]
    refine ⟨by omega, ?_, fun k hk0 hk ↦ ?_⟩
    · change (τ (Sum.inr ((τ₂ ^ (ru - 1)) (exitEquiv τ a).val))).isLeft = true
      rw [hτ₂_pow (ru - 1) (by omega) le_rfl, ← Perm.mul_apply, ← pow_succ',
        show ru - 1 + 1 = ru by omega]
      exact τ.pow_firstReturnTime_apply_prop (fun x : D₁ ⊕ D₂ ↦ x.isLeft) ⟨Sum.inl u.val, rfl⟩
    · change ¬ (τ (Sum.inr ((τ₂ ^ k) (exitEquiv τ a).val))).isLeft
      rw [hτ₂_pow k hk0 (by omega), ← Perm.mul_apply, ← pow_succ']
      exact τ.not_prop_pow_apply_of_lt_firstReturnTime (fun x : D₁ ⊕ D₂ ↦ x.isLeft)
        ⟨Sum.inl u.val, rfl⟩ (by omega) (by omega)
  apply Sum.inr.inj
  rw [coe_firstReturn_apply, htime_τ₂, hτ₂_pow (ru - 1) (by omega) le_rfl]
  apply τ.injective
  rw [← Perm.mul_apply, ← pow_succ', show ru - 1 + 1 = ru by omega]
  change τ (Sum.inr (exitTo τ u).val) = (τ ^ ru) (Sum.inl u.val)
  exact (tau_inr_exitTo τ u).trans (inl_leftReturn_apply τ u.val)

private lemma orbitCount_firstReturn_sum_eq (τ : Perm (D₁ ⊕ D₂))
    {α₁ : Perm D₁} {α₂ : Perm D₂} (hα₂ : Function.Involutive α₂) :
    let f₁ : Perm D₁ := α₁ * leftReturn τ
    let φ : Perm (D₁ ⊕ D₂) := Perm.sumCongr α₁ α₂ * τ
    let φ₂ : Perm D₂ := rightReturn φ
    let τ₂ : Perm D₂ := α₂ * φ₂
    orbitCount f₁ + orbitCount φ₂ =
      orbitCount φ + orbitCount (τ₂.firstReturn (fun b ↦ (τ (Sum.inr b)).isLeft)) := by
  classical
  let _ : Fintype D₁ := Fintype.ofFinite D₁
  let _ : Fintype D₂ := Fintype.ofFinite D₂
  intro f₁ φ φ₂ τ₂
  let X₁ : D₁ → Prop := fun a ↦ (τ (Sum.inl a)).isRight
  let X₂ : D₂ → Prop := fun b ↦ (τ (Sum.inr b)).isLeft
  have hf₁ := orbitCount_eq_orbitCount_firstReturn_add f₁ X₁
  have hφ := orbitCount_eq_orbitCount_firstReturn_add φ (fun x : D₁ ⊕ D₂ ↦ x.isRight)
  have hφ₂_eq : orbitCount (φ.firstReturn (fun x : D₁ ⊕ D₂ ↦ x.isRight)) = orbitCount φ₂ :=
    (Equiv.orbitCount_permCongr (isRightEquiv D₁ D₂) _).symm
  have hexit_eq : orbitCount (f₁.firstReturn X₁) = orbitCount (τ₂.firstReturn X₂) := by
    rw [← permCongr_firstReturn_exitEquiv τ hα₂, Equiv.orbitCount_permCongr]
  have horb_inl : ∀ a : D₁, (∀ c, f₁.SameCycle a c → ¬ X₁ c) →
      φ.permOrbit (Sum.inl a) = (f₁.permOrbit a).image Sum.inl := fun a ha ↦ by
    have hpow : ∀ k : ℕ, (φ ^ k) (Sum.inl a) = Sum.inl ((f₁ ^ k) a) := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply]
        have hL : (τ (Sum.inl ((f₁ ^ k) a))).isLeft := (isLeft_eq_true_iff_not_isRight _).mpr
          (ha _ ⟨(k : ℤ), by simp⟩)
        change Perm.sumCongr α₁ α₂ (τ (Sum.inl ((f₁ ^ k) a))) =
          Sum.inl (α₁ (leftReturn τ ((f₁ ^ k) a)))
        rw [← inl_leftReturn_eq_of_isLeft τ hL]; rfl
    ext z; simp only [mem_permOrbit, Finset.mem_image]
    exact ⟨fun hz ↦ let ⟨k, hk⟩ := hz.exists_nat_pow_eq
        ⟨(f₁ ^ k) a, ⟨(k : ℤ), by simp⟩, by rw [← hk, hpow]⟩,
      fun ⟨c, hc, hcz⟩ ↦ let ⟨m, hm⟩ := hc.exists_nat_pow_eq
        ⟨(m : ℤ), by rw [zpow_natCast, hpow, hm, hcz]⟩⟩
  have hmiss : (f₁.orbitsFinset.filter fun O ↦ ∀ a ∈ O, ¬ X₁ a).card =
      (φ.orbitsFinset.filter fun O' ↦ ∀ x ∈ O', ¬ x.isRight).card := by
    refine Finset.card_bij (fun O _ ↦ O.image Sum.inl) ?_ ?_ ?_
    · intro O hO; simp only [Finset.mem_filter, mem_orbitsFinset] at hO ⊢
      obtain ⟨⟨a, rfl⟩, ha_miss⟩ := hO
      refine ⟨⟨Sum.inl a, horb_inl a fun c hc ↦ ha_miss c (mem_permOrbit.mpr hc)⟩, ?_⟩
      rintro y hy; obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hy; simp
    · intro O₁ _ O₂ _ heq; ext a; simpa using congrArg (fun S ↦ Sum.inl a ∈ S) heq
    · intro O' hO'; simp only [Finset.mem_filter, mem_orbitsFinset] at hO'
      obtain ⟨⟨x, rfl⟩, hx_miss⟩ := hO'
      have hxL : x.isLeft :=
        (isLeft_eq_true_iff_not_isRight x).mpr (hx_miss x (self_mem_permOrbit φ x))
      obtain ⟨a, rfl⟩ : ∃ a : D₁, Sum.inl a = x := ⟨sumInlVal x hxL, inl_sumInlVal x hxL⟩
      have hmiss_all : ∀ k : ℕ, ¬ X₁ ((f₁ ^ k) a) ∧ (φ ^ k) (Sum.inl a) = Sum.inl ((f₁ ^ k) a) :=
        fun k ↦ by
          induction k with
          | zero =>
            refine ⟨fun hX ↦ ?_, rfl⟩
            have hnotR := hx_miss _ ((φ.apply_mem_permOrbit_iff _ _).mpr (self_mem_permOrbit _ _))
            change ¬ (Perm.sumCongr α₁ α₂ (τ (Sum.inl a))).isRight at hnotR
            rw [← inr_sumInrVal (τ (Sum.inl a)) hX] at hnotR; exact hnotR rfl
          | succ k ih =>
            have hL : (τ (Sum.inl ((f₁ ^ k) a))).isLeft :=
              (isLeft_eq_true_iff_not_isRight _).mpr ih.1
            have hstep_φ : (φ ^ (k + 1)) (Sum.inl a) = Sum.inl ((f₁ ^ (k + 1)) a) := by
              rw [pow_succ', Perm.mul_apply, ih.2, pow_succ', Perm.mul_apply]
              change Perm.sumCongr α₁ α₂ (τ (Sum.inl ((f₁ ^ k) a))) =
                Sum.inl (α₁ (leftReturn τ ((f₁ ^ k) a)))
              rw [← inl_leftReturn_eq_of_isLeft τ hL]; rfl
            refine ⟨fun hX ↦ ?_, hstep_φ⟩
            have hnotR := hx_miss _ (φ.pow_apply_mem_permOrbit (self_mem_permOrbit φ _) (k + 2))
            rw [show k + 2 = (k + 1) + 1 by omega, pow_succ', Perm.mul_apply, hstep_φ] at hnotR
            change ¬ (Perm.sumCongr α₁ α₂ (τ (Sum.inl ((f₁ ^ (k + 1)) a)))).isRight at hnotR
            rw [← inr_sumInrVal (τ (Sum.inl ((f₁ ^ (k + 1)) a))) hX] at hnotR; exact hnotR rfl
      have hmiss_cyc : ∀ c, f₁.SameCycle a c → ¬ X₁ c := fun c hc ↦ by
        obtain ⟨m, hm⟩ := hc.exists_nat_pow_eq; rw [← hm]; exact (hmiss_all m).1
      exact ⟨f₁.permOrbit a, Finset.mem_filter.mpr ⟨permOrbit_mem_orbitsFinset f₁ a,
        fun c hc ↦ hmiss_cyc c (mem_permOrbit.mp hc)⟩, (horb_inl a hmiss_cyc).symm⟩
  dsimp only [X₂] at hexit_eq
  omega

end FiniteSum

end SumFirstReturn

/-! ### 4. Cut-Vertex Additivity for One-Point Unions -/

section OnePointUnionAdditivity

private noncomputable def onePointUnionPairDartEquiv {V₁ V₂ : Type*}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (x₁ : V₁) (x₂ : V₂) :
    (onePointUnionPair G₁ G₂ x₁ x₂).Dart ≃ G₁.Dart ⊕ G₂.Dart := by
  classical
  let φ := onePointUnionPairIso G₁ G₂ x₁ x₂
  refine
    { toFun := fun d ↦
        if h₁ : ∃ a₁ a₂ : V₁, gluingInl φ a₁ = d.fst ∧ gluingInl φ a₂ = d.snd ∧ G₁.Adj a₁ a₂
        then Sum.inl ⟨(h₁.choose, h₁.choose_spec.choose), h₁.choose_spec.choose_spec.2.2⟩
        else
          have h₂ : ∃ b₁ b₂ : V₂,
              gluingInr φ b₁ = d.fst ∧ gluingInr φ b₂ = d.snd ∧ G₂.Adj b₁ b₂ :=
            (glue_adj_def φ d.fst d.snd).mp d.adj |>.resolve_left h₁
          Sum.inr ⟨(h₂.choose, h₂.choose_spec.choose), h₂.choose_spec.choose_spec.2.2⟩
      invFun := fun
        | Sum.inl d₁ =>
          ⟨(gluingInl φ d₁.fst, gluingInl φ d₁.snd), (glue_adj_inl_inl φ d₁.fst d₁.snd).mpr d₁.adj⟩
        | Sum.inr d₂ =>
          ⟨(gluingInr φ d₂.fst, gluingInr φ d₂.snd), (glue_adj_inr_inr φ d₂.fst d₂.snd).mpr d₂.adj⟩
      left_inv := fun d ↦ by
        dsimp only
        split_ifs with h₁
        · exact Dart.ext _ _ (Prod.ext h₁.choose_spec.choose_spec.1 h₁.choose_spec.choose_spec.2.1)
        · set h₂ := (glue_adj_def φ d.fst d.snd).mp d.adj |>.resolve_left h₁
          exact Dart.ext _ _ (Prod.ext h₂.choose_spec.choose_spec.1 h₂.choose_spec.choose_spec.2.1)
      right_inv := fun x ↦ by
        rcases x with d₁ | d₂
        · dsimp only
          have h₁ : ∃ a₁ a₂ : V₁, gluingInl φ a₁ = gluingInl φ d₁.fst ∧
              gluingInl φ a₂ = gluingInl φ d₁.snd ∧ G₁.Adj a₁ a₂ :=
            ⟨d₁.fst, d₁.snd, rfl, rfl, d₁.adj⟩
          simp only [h₁, ↓reduceDIte]
          exact congrArg Sum.inl (Dart.ext _ _ (Prod.ext
            (gluingInl_injective φ h₁.choose_spec.choose_spec.1)
            (gluingInl_injective φ h₁.choose_spec.choose_spec.2.1)))
        · dsimp only
          have hnot : ¬ ∃ a₁ a₂ : V₁, gluingInl φ a₁ = gluingInr φ d₂.fst ∧
              gluingInl φ a₂ = gluingInr φ d₂.snd ∧ G₁.Adj a₁ a₂ := by
            rintro ⟨a₁, a₂, hfst, hsnd, -⟩
            rw [gluingInl_onePointUnionPair_eq_gluingInr_iff] at hfst hsnd
            exact d₂.adj.ne (hfst.2.trans hsnd.2.symm)
          simp only [hnot, ↓reduceDIte]
          set h₂ := (glue_adj_def φ (gluingInr φ d₂.fst) (gluingInr φ d₂.snd)).mp
            ((glue_adj_inr_inr φ d₂.fst d₂.snd).mpr d₂.adj) |>.resolve_left hnot
          exact congrArg Sum.inr (Dart.ext _ _ (Prod.ext
            (gluingInr_injective φ h₂.choose_spec.choose_spec.1)
            (gluingInr_injective φ h₂.choose_spec.choose_spec.2.1))) }

private lemma onePointUnionPairDartEquiv_symm_inl {V₁ V₂ : Type*}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (x₁ : V₁) (x₂ : V₂) (d₁ : G₁.Dart) :
    (onePointUnionPairDartEquiv G₁ G₂ x₁ x₂).symm (Sum.inl d₁) =
      ⟨(gluingInl (onePointUnionPairIso G₁ G₂ x₁ x₂) d₁.fst,
        gluingInl (onePointUnionPairIso G₁ G₂ x₁ x₂) d₁.snd),
        (glue_adj_inl_inl (onePointUnionPairIso G₁ G₂ x₁ x₂) d₁.fst d₁.snd).mpr d₁.adj⟩ := rfl

private lemma onePointUnionPairDartEquiv_symm_inr {V₁ V₂ : Type*}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (x₁ : V₁) (x₂ : V₂) (d₂ : G₂.Dart) :
    (onePointUnionPairDartEquiv G₁ G₂ x₁ x₂).symm (Sum.inr d₂) =
      ⟨(gluingInr (onePointUnionPairIso G₁ G₂ x₁ x₂) d₂.fst,
        gluingInr (onePointUnionPairIso G₁ G₂ x₁ x₂) d₂.snd),
        (glue_adj_inr_inr (onePointUnionPairIso G₁ G₂ x₁ x₂) d₂.fst d₂.snd).mpr d₂.adj⟩ := rfl

private lemma onePointUnionPairDartEquiv_permCongr_symmPerm {V₁ V₂ : Type*}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (x₁ : V₁) (x₂ : V₂) :
    (onePointUnionPairDartEquiv G₁ G₂ x₁ x₂).permCongr
        (dartSymmPerm (onePointUnionPair G₁ G₂ x₁ x₂)) =
      Perm.sumCongr (dartSymmPerm G₁) (dartSymmPerm G₂) := by
  apply Equiv.ext
  rintro (d₁ | d₂) <;>
  · apply (onePointUnionPairDartEquiv G₁ G₂ x₁ x₂).symm.injective
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    exact Dart.ext _ _ rfl

private lemma onePointUnionPairDartEquiv_symm_fst_eq_iff {V₁ V₂ : Type*}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (x₁ : V₁) (x₂ : V₂)
    (y₁ y₂ : G₁.Dart ⊕ G₂.Dart) :
    ((onePointUnionPairDartEquiv G₁ G₂ x₁ x₂).symm y₁).fst =
        ((onePointUnionPairDartEquiv G₁ G₂ x₁ x₂).symm y₂).fst ↔
      match y₁, y₂ with
      | Sum.inl a₁, Sum.inl a₂ => a₁.fst = a₂.fst
      | Sum.inr b₁, Sum.inr b₂ => b₁.fst = b₂.fst
      | Sum.inl a₁, Sum.inr b₂ => a₁.fst = x₁ ∧ b₂.fst = x₂
      | Sum.inr b₁, Sum.inl a₂ => a₂.fst = x₁ ∧ b₁.fst = x₂ := by
  rcases y₁ with a₁ | b₁ <;> rcases y₂ with a₂ | b₂
  · simp [onePointUnionPairDartEquiv_symm_inl]
  · rw [onePointUnionPairDartEquiv_symm_inl, onePointUnionPairDartEquiv_symm_inr]
    change gluingInl _ a₁.fst = gluingInr _ b₂.fst ↔ _
    exact gluingInl_onePointUnionPair_eq_gluingInr_iff G₁ G₂ x₁ x₂ a₁.fst b₂.fst
  · rw [onePointUnionPairDartEquiv_symm_inr, onePointUnionPairDartEquiv_symm_inl]
    change gluingInr _ b₁.fst = gluingInl _ a₂.fst ↔ _
    rw [eq_comm, gluingInl_onePointUnionPair_eq_gluingInr_iff]
  · simp [onePointUnionPairDartEquiv_symm_inr]

private lemma onePointUnionPair_connected {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (h₁ : G₁.Connected) (h₂ : G₂.Connected) (x₁ : V₁) (x₂ : V₂) :
    (onePointUnionPair G₁ G₂ x₁ x₂).Connected := by
  let φ := onePointUnionPairIso G₁ G₂ x₁ x₂
  have _ : Nonempty (GluingVertex φ) := ⟨gluingInl φ x₁⟩
  have hreach : ∀ w : GluingVertex φ, (onePointUnionPair G₁ G₂ x₁ x₂).Reachable
      (gluingInl φ x₁) w := fun w ↦ by
    obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := gluingVertex_eq_inl_or_inr φ w
    · exact (h₁.preconnected x₁ a).map (gluingInlEmb φ).toHom
    · rw [gluingInl_onePointUnionPair_basepoint]
      exact (h₂.preconnected x₂ b).map (gluingInrEmb φ).toHom
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

private lemma mem_periodicPts_of_finite {X : Type*} [Finite X] (σ : Perm X) (x : X) :
    x ∈ Function.periodicPts (σ : X → X) :=
  ⟨orderOf σ, orderOf_pos_iff.mpr (isOfFinOrder_of_finite σ), by
    change (σ ^ orderOf σ) x = x; simp [pow_orderOf_eq_one]⟩

private lemma graphGenus_onePointUnionPair_of_connected {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (h₁ : G₁.Connected) (h₂ : G₂.Connected)
    (x₁ : V₁) (x₂ : V₂) :
    (onePointUnionPair G₁ G₂ x₁ x₂).graphGenus = G₁.graphGenus + G₂.graphGenus := by
  classical
  let φ := onePointUnionPairIso G₁ G₂ x₁ x₂
  let G := onePointUnionPair G₁ G₂ x₁ x₂
  rcases subsingleton_or_nontrivial V₁ with hV₁ | hV₁
  · have hg₁ : G₁.graphGenus = 0 :=
      graphGenus_eq_zero_of_isEmpty_dart ⟨fun d ↦ d.adj.ne (Subsingleton.elim _ _)⟩
    have hiso : G₂ ≃g G :=
      { toFun := gluingInr φ
        invFun := onePointUnionPairLift (fun _ ↦ x₂) id rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun u ↦ by
          obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := gluingVertex_eq_inl_or_inr φ u
          · have ha : a = x₁ := Subsingleton.elim _ _
            rw [ha]; exact (gluingInl_onePointUnionPair_basepoint G₁ G₂ x₁ x₂).symm
          · rfl
        map_rel_iff' := fun {b₁ b₂} ↦ glue_adj_inr_inr φ b₁ b₂ }
    rw [hg₁, zero_add, ← hiso.graphGenus_eq]
  rcases subsingleton_or_nontrivial V₂ with hV₂ | hV₂
  · have hg₂ : G₂.graphGenus = 0 :=
      graphGenus_eq_zero_of_isEmpty_dart ⟨fun d ↦ d.adj.ne (Subsingleton.elim _ _)⟩
    have hiso : G₁ ≃g G :=
      { toFun := gluingInl φ
        invFun := onePointUnionPairLift id (fun _ ↦ x₁) rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun u ↦ by
          obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := gluingVertex_eq_inl_or_inr φ u
          · rfl
          · have hb : b = x₂ := Subsingleton.elim _ _
            rw [hb]; exact gluingInl_onePointUnionPair_basepoint G₁ G₂ x₁ x₂
        map_rel_iff' := fun {a₁ a₂} ↦ glue_adj_inl_inl φ a₁ a₂ }
    rw [hg₂, add_zero, ← hiso.graphGenus_eq]
  obtain ⟨d₁, hd₁⟩ := exists_dart_fst_eq_of_connected_nontrivial h₁ x₁
  obtain ⟨d₂, hd₂⟩ := exists_dart_fst_eq_of_connected_nontrivial h₂ x₂
  have _ : Nonempty G₁.Dart := ⟨d₁⟩
  have _ : Nonempty G₂.Dart := ⟨d₂⟩
  have _ : Finite G₁.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite G₂.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let _ : Fintype G₁.Dart := Fintype.ofFinite G₁.Dart
  let _ : Fintype G₂.Dart := Fintype.ofFinite G₂.Dart
  let e := onePointUnionPairDartEquiv G₁ G₂ x₁ x₂
  have _ : Finite G.Dart := Finite.of_equiv _ e.symm
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  have _ : Nonempty G.Dart := ⟨e.symm (Sum.inl d₁)⟩
  have hGconn : G.Connected := onePointUnionPair_connected h₁ h₂ x₁ x₂
  have hsymm : e.permCongr (dartSymmPerm G) = Perm.sumCongr (dartSymmPerm G₁) (dartSymmPerm G₂) :=
    onePointUnionPairDartEquiv_permCongr_symmPerm G₁ G₂ x₁ x₂
  have hcardV : Nat.card (GluingVertex (onePointUnionPairIso G₁ G₂ x₁ x₂)) + 1 =
      Nat.card V₁ + Nat.card V₂ := by
    let _ : Fintype V₁ := Fintype.ofFinite V₁
    let _ : Fintype V₂ := Fintype.ofFinite V₂
    let _ : Fintype (GluingVertex (onePointUnionPairIso G₁ G₂ x₁ x₂)) := Fintype.ofFinite _
    simpa [Nat.card_eq_fintype_card] using card_gluingVertex_add φ
  have hedge : involutionEdgeCount (dartSymmPerm G) =
      involutionEdgeCount (dartSymmPerm G₁) + involutionEdgeCount (dartSymmPerm G₂) := by
    have hE := two_mul_involutionEdgeCount_of_isPerfectMatching (isPerfectMatching_dartSymmPerm G)
    have hE₁ := two_mul_involutionEdgeCount_of_isPerfectMatching (isPerfectMatching_dartSymmPerm G₁)
    have hE₂ := two_mul_involutionEdgeCount_of_isPerfectMatching (isPerfectMatching_dartSymmPerm G₂)
    have hD : Fintype.card G.Dart = Fintype.card G₁.Dart + Fintype.card G₂.Dart := by
      rw [Fintype.card_congr e, Fintype.card_sum]
    omega
  apply le_antisymm
  · obtain ⟨ρ₁, hρ₁, hg₁⟩ := exists_isGraphRotation_rotationGenus_eq_graphGenus G₁
    obtain ⟨ρ₂, hρ₂, hg₂⟩ := exists_isGraphRotation_rotationGenus_eq_graphGenus G₂
    let σ : Perm (G₁.Dart ⊕ G₂.Dart) := Perm.sumCongr ρ₁ ρ₂
    let ρ₀ : Perm (G₁.Dart ⊕ G₂.Dart) := Equiv.swap (Sum.inl d₁) (Sum.inr d₂) * σ
    let ρ : Perm G.Dart := e.symm.permCongr ρ₀
    have hsc_ab : ρ₀.SameCycle (Sum.inl d₁) (Sum.inr d₂) :=
      TauCeti.sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
        (mem_periodicPts_of_finite σ _) (not_sameCycle_sumCongr_inl_inr ρ₁ ρ₂ d₁ d₂)
    have hy_fst : ∀ y, (σ.SameCycle y (Sum.inl d₁) ∨ σ.SameCycle y (Sum.inr d₂)) →
        match y with | Sum.inl a => a.fst = x₁ | Sum.inr b => b.fst = x₂ := by
      rintro (a | b) (h | h)
      · exact ((hρ₁ a d₁).mp (sameCycle_sumCongr_inl.mp h)).trans hd₁
      · exact (not_sameCycle_sumCongr_inl_inr ρ₁ ρ₂ a d₂ h).elim
      · exact (not_sameCycle_sumCongr_inl_inr ρ₁ ρ₂ d₁ b h.symm).elim
      · exact ((hρ₂ b d₂).mp (sameCycle_sumCongr_inr.mp h)).trans hd₂
    have hrot : IsGraphRotation G ρ := fun u₁ u₂ ↦ by
      obtain ⟨y₁, rfl⟩ := e.symm.surjective u₁
      obtain ⟨y₂, rfl⟩ := e.symm.surjective u₂
      have hsc_e : ρ.SameCycle (e.symm y₁) (e.symm y₂) ↔ ρ₀.SameCycle y₁ y₂ := by
        rw [sameCycle_permCongr_iff]; simp
      rw [hsc_e, onePointUnionPairDartEquiv_symm_fst_eq_iff]
      constructor
      · intro hsc
        rcases hsc.sameCycle_or_of_swap_mul with hσ | ⟨h1, h2⟩
        · rcases y₁ with a₁ | b₁ <;> rcases y₂ with a₂ | b₂
          · exact (hρ₁ a₁ a₂).mp (sameCycle_sumCongr_inl.mp hσ)
          · exact (not_sameCycle_sumCongr_inl_inr ρ₁ ρ₂ a₁ b₂ hσ).elim
          · exact (not_sameCycle_sumCongr_inl_inr ρ₁ ρ₂ a₂ b₁ hσ.symm).elim
          · exact (hρ₂ b₁ b₂).mp (sameCycle_sumCongr_inr.mp hσ)
        · have hy₁ := hy_fst y₁ h1; have hy₂ := hy_fst y₂ h2
          rcases y₁ with a₁ | b₁ <;> rcases y₂ with a₂ | b₂
          · exact hy₁.trans hy₂.symm
          · exact ⟨hy₁, hy₂⟩
          · exact ⟨hy₂, hy₁⟩
          · exact hy₁.trans hy₂.symm
      · rcases y₁ with a₁ | b₁ <;> rcases y₂ with a₂ | b₂
        · exact fun hfst ↦ SameCycle.swap_mul_of_sameCycle hsc_ab
            (sameCycle_sumCongr_inl.mpr ((hρ₁ a₁ a₂).mpr hfst))
        · rintro ⟨h1, h2⟩
          exact ((SameCycle.swap_mul_of_sameCycle hsc_ab (sameCycle_sumCongr_inl.mpr
            ((hρ₁ a₁ d₁).mpr (h1.trans hd₁.symm)))).trans hsc_ab).trans
            (SameCycle.swap_mul_of_sameCycle hsc_ab (sameCycle_sumCongr_inr.mpr
              ((hρ₂ d₂ b₂).mpr (hd₂.trans h2.symm))))
        · rintro ⟨h2, h1⟩
          exact ((SameCycle.swap_mul_of_sameCycle hsc_ab (sameCycle_sumCongr_inr.mpr
            ((hρ₂ b₁ d₂).mpr (h1.trans hd₂.symm)))).trans hsc_ab.symm).trans
            (SameCycle.swap_mul_of_sameCycle hsc_ab (sameCycle_sumCongr_inl.mpr
              ((hρ₁ d₁ a₂).mpr (hd₁.trans h2.symm))))
        · exact fun hfst ↦ SameCycle.swap_mul_of_sameCycle hsc_ab
            (sameCycle_sumCongr_inr.mpr ((hρ₂ b₁ b₂).mpr hfst))
    let α₀ := Perm.sumCongr (dartSymmPerm G₁) (dartSymmPerm G₂)
    have hprod : α₀ * σ = Perm.sumCongr (dartSymmPerm G₁ * ρ₁) (dartSymmPerm G₂ * ρ₂) :=
      Equiv.ext fun x ↦ by cases x <;> rfl
    have hmul_face : α₀ * ρ₀ = Equiv.swap (α₀ (Sum.inl d₁)) (α₀ (Sum.inr d₂)) * (α₀ * σ) :=
      Equiv.ext fun x ↦ α₀.injective.map_swap (Sum.inl d₁) (Sum.inr d₂) (σ x)
    have hnot_face : ¬ (α₀ * σ).SameCycle (α₀ (Sum.inl d₁)) (α₀ (Sum.inr d₂)) := by
      rw [hprod]; exact not_sameCycle_sumCongr_inl_inr _ _ _ _
    have horb_face : orbitCount (dartSymmPerm G * ρ) + 1 =
        orbitCount (dartSymmPerm G₁ * ρ₁) + orbitCount (dartSymmPerm G₂ * ρ₂) := by
      have he_ρ : e.permCongr ρ = ρ₀ := Equiv.ext fun x ↦ by simp [ρ, Equiv.permCongr_apply]
      have hconj : orbitCount (dartSymmPerm G * ρ) = orbitCount (α₀ * ρ₀) := by
        rw [← Equiv.orbitCount_permCongr e, Equiv.permCongr_mul, hsymm, he_ρ]
      rw [hconj, hmul_face, TauCeti.orbitCount_swap_mul_add_one_of_not_sameCycle hnot_face, hprod,
        orbitCount_sumCongr]
    have h2 := two_mul_rotationGenus_of_connected hGconn inferInstance hrot
    have h2₁ := two_mul_rotationGenus_of_connected h₁ inferInstance hρ₁
    have h2₂ := two_mul_rotationGenus_of_connected h₂ inferInstance hρ₂
    have hg₁_le := graphGenus_le_rotationGenus hrot
    dsimp only [G] at hedge horb_face h2 hg₁_le
    omega
  · obtain ⟨ρ, hρ, hgen⟩ := exists_isGraphRotation_rotationGenus_eq_graphGenus G
    let τ : Perm (G₁.Dart ⊕ G₂.Dart) := e.permCongr ρ
    let α₁ := dartSymmPerm G₁
    let α₂ := dartSymmPerm G₂
    let ρ₁ := leftReturn τ
    let φ := Perm.sumCongr α₁ α₂ * τ
    let φ₂ := rightReturn φ
    let ρ₂ := α₂ * φ₂
    have hτ_sc : ∀ y₁ y₂ : G₁.Dart ⊕ G₂.Dart,
        τ.SameCycle y₁ y₂ ↔ (e.symm y₁).fst = (e.symm y₂).fst := fun y₁ y₂ ↦
      (sameCycle_permCongr_iff e ρ y₁ y₂).trans (by simpa using hρ (e.symm y₁) (e.symm y₂))
    have hrot₁ : IsGraphRotation G₁ ρ₁ := fun a₁ a₂ ↦ by
      have hsc1 : ρ₁.SameCycle a₁ a₂ ↔
          (τ.firstReturn (fun x : G₁.Dart ⊕ G₂.Dart ↦ x.isLeft)).SameCycle
            ⟨Sum.inl a₁, rfl⟩ ⟨Sum.inl a₂, rfl⟩ := by
        change ((isLeftEquiv G₁.Dart G₂.Dart).permCongr
          (τ.firstReturn (fun x ↦ x.isLeft))).SameCycle a₁ a₂ ↔ _
        rw [sameCycle_permCongr_iff]; rfl
      rw [hsc1, sameCycle_firstReturn_iff, hτ_sc, onePointUnionPairDartEquiv_symm_fst_eq_iff]
    let X₂ : G₂.Dart → Prop := fun b ↦ (τ (Sum.inr b)).isLeft
    have hstep_right : ∀ c : G₂.Dart, ¬ X₂ c → τ (Sum.inr c) = Sum.inr (ρ₂ c) := fun c hc ↦ by
      have hR : (τ (Sum.inr c)).isRight := (isRight_eq_true_iff_not_isLeft _).mpr hc
      obtain ⟨c', hc'⟩ : ∃ c' : G₂.Dart, τ (Sum.inr c) = Sum.inr c' :=
        ⟨sumInrVal _ hR, (inr_sumInrVal _ hR).symm⟩
      have hφc : φ (Sum.inr c) = Sum.inr (α₂ c') := by
        change Perm.sumCongr α₁ α₂ (τ (Sum.inr c)) = _; rw [hc']; rfl
      have hrr : φ₂ c = α₂ c' :=
        Sum.inr.inj (by rw [inr_rightReturn_eq_of_isRight φ (by rw [hφc]; rfl), hφc])
      have hρ₂c : ρ₂ c = c' := by change α₂ (φ₂ c) = c'; rw [hrr]; exact Dart.symm_symm c'
      rw [hc', hρ₂c]
    have hρ₂_fst : ∀ d : G₂.Dart, (ρ₂ d).fst = d.fst := fun d ↦ by
      set k := φ.firstReturnTime (fun x : G₁.Dart ⊕ G₂.Dart ↦ x.isRight) ⟨Sum.inr d, rfl⟩
      have hk_pos : 0 < k := φ.firstReturnTime_pos _ _
      set y := (φ ^ (k - 1)) (Sum.inr d)
      have hφk : φ y = (φ ^ k) (Sum.inr d) := by
        rw [← Perm.mul_apply, ← pow_succ', show k - 1 + 1 = k by omega]
      have hkR : (φ y).isRight := by
        rw [hφk]
        exact φ.pow_firstReturnTime_apply_prop (fun x : G₁.Dart ⊕ _ ↦ x.isRight) ⟨Sum.inr d, rfl⟩
      have hτyR : (τ y).isRight := by
        cases hτy : τ y with
        | inl a =>
          have : φ y = Sum.inl (α₁ a) := by
            change Perm.sumCongr α₁ α₂ (τ y) = _; rw [hτy]; rfl
          rw [this] at hkR; simp at hkR
        | inr b => simp
      obtain ⟨d', hd'⟩ : ∃ d' : G₂.Dart, τ y = Sum.inr d' :=
        ⟨sumInrVal (τ y) hτyR, (inr_sumInrVal _ hτyR).symm⟩
      have hφy : φ y = Sum.inr (α₂ d') := by
        change Perm.sumCongr α₁ α₂ (τ y) = _; rw [hd']; rfl
      have hφ₂d : φ₂ d = α₂ d' := Sum.inr.inj (by rw [inr_rightReturn_apply φ d, ← hφk, hφy])
      have hρ₂d : ρ₂ d = d' := by change α₂ (φ₂ d) = d'; rw [hφ₂d]; exact Dart.symm_symm d'
      rw [hρ₂d]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk_pos) with hk1 | hk2
      · have hy_eq : y = Sum.inr d := by simp [y, ← hk1]
        rw [hy_eq] at hd'
        have hsc : τ.SameCycle (Sum.inr d) (Sum.inr d') := ⟨1, by simpa using hd'⟩
        rw [hτ_sc, onePointUnionPairDartEquiv_symm_fst_eq_iff] at hsc; exact hsc.symm
      · have hyL : y.isLeft := (isLeft_eq_true_iff_not_isRight y).mpr
          (φ.not_prop_pow_apply_of_lt_firstReturnTime (fun x : G₁.Dart ⊕ G₂.Dart ↦ x.isRight)
            ⟨Sum.inr d, rfl⟩ (by omega) (by omega))
        obtain ⟨a₁, ha₁⟩ : ∃ a₁ : G₁.Dart, y = Sum.inl a₁ :=
          ⟨sumInlVal y hyL, (inl_sumInlVal y hyL).symm⟩
        rw [ha₁] at hd'
        have hsc1 : τ.SameCycle (Sum.inl a₁) (Sum.inr d') := ⟨1, by simpa using hd'⟩
        rw [hτ_sc, onePointUnionPairDartEquiv_symm_fst_eq_iff] at hsc1
        have hφ1_notR : ¬ (φ (Sum.inr d)).isRight := by
          simpa using φ.not_prop_pow_apply_of_lt_firstReturnTime
            (fun x : G₁.Dart ⊕ G₂.Dart ↦ x.isRight) ⟨Sum.inr d, rfl⟩ zero_lt_one hk2
        have hτd_L : (τ (Sum.inr d)).isLeft := (isLeft_eq_true_iff_not_isRight _).mpr fun hR ↦ by
          apply hφ1_notR
          cases hτd : τ (Sum.inr d) with
          | inl a => rw [hτd] at hR; simp at hR
          | inr b => change (Perm.sumCongr α₁ α₂ (τ (Sum.inr d))).isRight; rw [hτd]; rfl
        have hsc2 : τ.SameCycle (Sum.inr d) (Sum.inl (sumInlVal _ hτd_L)) :=
          ⟨1, by simp [inl_sumInlVal]⟩
        rw [hτ_sc, onePointUnionPairDartEquiv_symm_fst_eq_iff] at hsc2
        exact hsc1.2.trans hsc2.2.symm
    have hρ₂_ne : ∀ d b : G₂.Dart, d.fst ≠ x₂ → (ρ₂.SameCycle d b ↔ d.fst = b.fst) :=
      fun d b hne ↦ by
      have hpow_nat : ∀ m : ℕ, (τ ^ m) (Sum.inr d) = Sum.inr ((ρ₂ ^ m) d) := fun m ↦ by
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply]
          have hfst_m : ((ρ₂ ^ m) d).fst = d.fst := by
            clear ih
            induction m with
            | zero => rfl
            | succ m ihm => rw [pow_succ', Perm.mul_apply, hρ₂_fst, ihm]
          refine hstep_right _ fun hL ↦ ?_
          have hsc : τ.SameCycle (Sum.inr ((ρ₂ ^ m) d)) (Sum.inl (sumInlVal _ hL)) :=
            ⟨1, by simp [inl_sumInlVal]⟩
          rw [hτ_sc, onePointUnionPairDartEquiv_symm_fst_eq_iff] at hsc
          exact hne (hfst_m.symm.trans hsc.2)
      constructor
      · intro hsc; obtain ⟨m, hm⟩ := hsc.exists_nat_pow_eq
        have hsc' : τ.SameCycle (Sum.inr d) (Sum.inr b) :=
          ⟨(m : ℤ), by rw [zpow_natCast, hpow_nat, hm]⟩
        rw [hτ_sc, onePointUnionPairDartEquiv_symm_fst_eq_iff] at hsc'; exact hsc'
      · intro hfst
        have hsc' : τ.SameCycle (Sum.inr d) (Sum.inr b) := by
          rw [hτ_sc, onePointUnionPairDartEquiv_symm_fst_eq_iff]; exact hfst
        obtain ⟨m, hm⟩ := hsc'.exists_nat_pow_eq; rw [hpow_nat] at hm
        exact ⟨(m : ℤ), by rw [zpow_natCast, Sum.inr.inj hm]⟩
    let p : G₂.Dart → Prop := fun c ↦ c.fst = x₂
    have hp : ∀ c, p (ρ₂ c) ↔ p c := fun c ↦ by simp [p, hρ₂_fst]
    have hX₂_sub : ∀ b, X₂ b → p b := fun b hb ↦ by
      have hsc : τ.SameCycle (Sum.inr b) (Sum.inl (sumInlVal _ hb)) := ⟨1, by simp [inl_sumInlVal]⟩
      rw [hτ_sc, onePointUnionPairDartEquiv_symm_fst_eq_iff] at hsc; exact hsc.2
    have hX₂_hit : ∀ b, p b → ∃ c, ρ₂.SameCycle b c ∧ X₂ c := fun b hpb ↦ by
      by_contra hno; push Not at hno
      have hpow_nat : ∀ m : ℕ, (τ ^ m) (Sum.inr b) = Sum.inr ((ρ₂ ^ m) b) := fun m ↦ by
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply]
          exact hstep_right _ (hno _ ⟨(m : ℤ), by simp⟩)
      have hsc : τ.SameCycle (Sum.inr b) (Sum.inl d₁) := by
        rw [hτ_sc, onePointUnionPairDartEquiv_symm_fst_eq_iff]; exact ⟨hd₁, hpb⟩
      obtain ⟨m, hm⟩ := hsc.exists_nat_pow_eq; rw [hpow_nat] at hm; exact Sum.inr_ne_inl hm
    have hk₂_eq : orbitCount (ρ₂.firstReturn X₂) = orbitCount (ρ₂.subtypePerm hp) := by
      have h1 := orbitCount_eq_orbitCount_firstReturn_add ρ₂ X₂
      have h2 := orbitCount_eq_orbitCount_firstReturn_add ρ₂ p
      have hfilt : (ρ₂.orbitsFinset.filter fun O ↦ ∀ c ∈ O, ¬ X₂ c) =
          (ρ₂.orbitsFinset.filter fun O ↦ ∀ c ∈ O, ¬ p c) := by
        ext O; simp only [Finset.mem_filter, mem_orbitsFinset]
        refine and_congr_right fun ⟨b, hbO⟩ ↦ ?_
        rw [← hbO]
        exact ⟨fun hno c hbc hpc ↦ let ⟨d, hcd, hXd⟩ := hX₂_hit c hpc
            hno d (mem_permOrbit.mpr ((mem_permOrbit.mp hbc).trans hcd)) hXd,
          fun hno c hbc hXc ↦ hno c hbc (hX₂_sub c hXc)⟩
      rw [hfilt] at h1; rw [← firstReturn_eq_subtypePerm_of_invariant ρ₂ p hp]; omega
    obtain ⟨L, hL, hlen, hinv_p, hcyc_p⟩ :=
      exists_swap_list_isSingleCycleOn_of_invariant ρ₂ p hp ⟨d₂, hd₂⟩
    let ρ₂' : Perm G₂.Dart := L.prod * ρ₂
    have hL_swap_sub : ∀ g ∈ L, ∃ a b : G₂.Dart, p a ∧ p b ∧ g = Equiv.swap a b :=
      fun g hg ↦ let ⟨a, b, ha, hb, _, hgab⟩ := hL g hg; ⟨a, b, ha, hb, hgab⟩
    have hrot₂ : IsGraphRotation G₂ ρ₂' := fun a b ↦ by
      by_cases ha : p a
      · constructor
        · intro ⟨k, hk⟩
          have hpow : ∀ m : ℤ, p ((ρ₂' ^ m) a) ↔ p a := fun m ↦ by
            refine Int.induction_on m Iff.rfl ?_ ?_
            · intro n ih
              rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply]; exact (hinv_p _).trans ih
            · intro n ih
              rw [sub_eq_add_neg, add_comm (-(n : ℤ)) (-1), zpow_add, zpow_neg_one, Perm.mul_apply]
              have hinv' : ∀ y, p (ρ₂'⁻¹ y) ↔ p y := fun y ↦ by
                have h := hinv_p (ρ₂'⁻¹ y)
                change p (ρ₂' (ρ₂'.symm y)) ↔ _ at h
                rw [ρ₂'.apply_symm_apply] at h; exact h.symm
              exact (hinv' _).trans ih
          exact ha.trans ((hk ▸ (hpow k).mpr ha)).symm
        · exact fun hfst ↦ hcyc_p a b ha (hfst.symm.trans ha)
      · rw [sameCycle_prod_mul_of_not_prop hp hL_swap_sub ha, hρ₂_ne a b ha]
    have hmap_conj : ∀ M : List (Perm G₂.Dart),
        (M.map (fun g ↦ α₂ * g * α₂⁻¹)).prod = α₂ * M.prod * α₂⁻¹ := fun M ↦ by
      induction M with
      | nil => simp
      | cons g M ih => rw [List.map_cons, List.prod_cons, ih, List.prod_cons]; group
    let L' := L.map (fun g ↦ α₂ * g * α₂⁻¹)
    have hL'_swap : ∀ g ∈ L', g.IsSwap := fun g' hg' ↦ by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
      obtain ⟨a, b, _, _, hab, rfl⟩ := hL g hg
      refine ⟨α₂ a, α₂ b, fun h ↦ hab (α₂.injective h), Equiv.ext fun x ↦ ?_⟩
      simpa [Perm.mul_apply] using α₂.injective.map_swap a b (α₂⁻¹ x)
    have hface_ineq : orbitCount φ₂ ≤ orbitCount (dartSymmPerm G₂ * ρ₂') + L.length := by
      have hprod : dartSymmPerm G₂ * ρ₂' = L'.prod * φ₂ := by
        change α₂ * (L.prod * (α₂ * φ₂)) = L'.prod * φ₂
        rw [hmap_conj L, show α₂⁻¹ = α₂ from inv_eq_iff_mul_eq_one.mpr (Equiv.ext Dart.symm_symm)]
        group
      rw [hprod, ← List.length_map (fun g ↦ α₂ * g * α₂⁻¹)]
      exact orbitCount_le_orbitCount_prod_mul_add_length φ₂ hL'_swap
    have horb_sum := orbitCount_firstReturn_sum_eq τ (α₁ := α₁) (α₂ := α₂) (fun d ↦ d.symm_symm)
    have hφ_eq : orbitCount φ = orbitCount (dartSymmPerm G * ρ) := by
      have he_ρ : e.permCongr ρ = τ := rfl
      rw [← Equiv.orbitCount_permCongr e, Equiv.permCongr_mul, hsymm, he_ρ]
    have h2 := two_mul_rotationGenus_of_connected hGconn inferInstance hρ
    have h2₁ := two_mul_rotationGenus_of_connected h₁ inferInstance hrot₁
    have h2₂ := two_mul_rotationGenus_of_connected h₂ inferInstance hrot₂
    have hg₁_le := graphGenus_le_rotationGenus hrot₁
    have hg₂_le := graphGenus_le_rotationGenus hrot₂
    dsimp only [G] at hedge h2 hgen hφ_eq
    dsimp only [α₁, α₂, ρ₁, φ, φ₂, ρ₂, X₂] at horb_sum hface_ineq hφ_eq hk₂_eq
    dsimp only [α₁, α₂, ρ₁, φ, φ₂, ρ₂, X₂] at hlen h2₁ h2₂ hg₁_le
    omega

private lemma reachable_induce_connected {V : Type*} (G : SimpleGraph V) (x : V) :
    (G.induce {v : V | G.Reachable x v}).Connected := by
  classical
  let C : Set V := {v : V | G.Reachable x v}
  have _ : Nonempty ↥C := ⟨⟨x, Reachable.refl x⟩⟩
  have hreach_x : ∀ {w : V} (hw : w ∈ C), (G.induce C).Reachable ⟨x, Reachable.refl x⟩ ⟨w, hw⟩ :=
    fun hw ↦ let ⟨p⟩ := hw; ⟨p.induce C fun z hz ↦ (p.takeUntil z hz).reachable⟩
  exact ⟨fun ⟨_, hu⟩ ⟨_, hv⟩ ↦ (hreach_x hu).symm.trans (hreach_x hv)⟩

private noncomputable def reachableSumIso {V : Type*} (G : SimpleGraph V) (x : V) :
    G ≃g (G.induce {v : V | G.Reachable x v}) ⊕g (G.induce {v : V | G.Reachable x v}ᶜ) := by
  classical
  let C : Set V := {v : V | G.Reachable x v}
  exact
    { toFun := fun a ↦ if ha : a ∈ C then Sum.inl ⟨a, ha⟩ else Sum.inr ⟨a, ha⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun a ↦ by by_cases ha : a ∈ C <;> simp [ha]
      right_inv := by
        rintro (⟨a, ha⟩ | ⟨a, ha⟩) <;>
        · dsimp only
          split_ifs with h <;> first | rfl | exact (ha h).elim | exact (h ha).elim
      map_rel_iff' := fun {a b} ↦ by
        dsimp only [Equiv.coe_fn_mk]
        by_cases ha : a ∈ C <;> by_cases hb : b ∈ C <;> simp only [ha, hb, ↓reduceDIte]
        · exact sum_adj_inl
        · exact ⟨fun h ↦ False.elim (not_adj_sum_inl_inr _ _ h),
            fun h ↦ False.elim (hb (ha.trans h.reachable))⟩
        · exact ⟨fun h ↦ False.elim (not_adj_sum_inl_inr _ _ h.symm),
            fun h ↦ False.elim (ha (hb.trans h.symm.reachable))⟩
        · exact sum_adj_inr }

/-- **Battle–Harary–Kodama–Youngs Cut-Vertex Additivity**: the orientable combinatorial genus of
the one-point union `onePointUnionPair G₁ G₂ x₁ x₂` equals `G₁.graphGenus + G₂.graphGenus` for
arbitrary finite simple graphs `G₁` and `G₂`. -/
theorem graphGenus_onePointUnionPair {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (x₁ : V₁) (x₂ : V₂) :
    (onePointUnionPair G₁ G₂ x₁ x₂).graphGenus = G₁.graphGenus + G₂.graphGenus := by
  classical
  let C₁ : Set V₁ := {a : V₁ | G₁.Reachable x₁ a}
  let C₂ : Set V₂ := {b : V₂ | G₂.Reachable x₂ b}
  let x₁C : ↥C₁ := ⟨x₁, Reachable.refl x₁⟩
  let x₂C : ↥C₂ := ⟨x₂, Reachable.refl x₂⟩
  let φ := onePointUnionPairIso G₁ G₂ x₁ x₂
  let φC := onePointUnionPairIso (G₁.induce C₁) (G₂.induce C₂) x₁C x₂C
  let G := onePointUnionPair G₁ G₂ x₁ x₂
  let GC := onePointUnionPair (G₁.induce C₁) (G₂.induce C₂) x₁C x₂C
  let W := GluingVertex φC ⊕ (↥C₁ᶜ ⊕ ↥C₂ᶜ)
  let f₁ : V₁ → W := fun a ↦
    if ha : a ∈ C₁ then Sum.inl (gluingInl φC ⟨a, ha⟩) else Sum.inr (Sum.inl ⟨a, ha⟩)
  let f₂ : V₂ → W := fun b ↦
    if hb : b ∈ C₂ then Sum.inl (gluingInr φC ⟨b, hb⟩) else Sum.inr (Sum.inr ⟨b, hb⟩)
  let toF : GluingVertex φ → W := onePointUnionPairLift f₁ f₂ (by
    have hx₁ : x₁ ∈ C₁ := Reachable.refl x₁
    have hx₂ : x₂ ∈ C₂ := Reachable.refl x₂
    simp only [f₁, f₂, hx₁, hx₂, ↓reduceDIte]
    exact congrArg Sum.inl (gluingInl_onePointUnionPair_basepoint _ _ x₁C x₂C))
  have hadj_inl_inr : ∀ (a : V₁) (b : V₂),
      (GC ⊕g ((G₁.induce C₁ᶜ) ⊕g (G₂.induce C₂ᶜ))).Adj
          (toF (gluingInl φ a)) (toF (gluingInr φ b)) ↔
        G.Adj (gluingInl φ a) (gluingInr φ b) := fun a b ↦ by
    dsimp only [toF, f₁, f₂]
    rw [onePointUnionPairLift_inl, onePointUnionPairLift_inr, onePointUnionPair_adj_inl_inr_iff]
    by_cases h1 : a ∈ C₁ <;> by_cases h2 : b ∈ C₂ <;> simp only [h1, h2, ↓reduceDIte]
    · rw [sum_adj_inl, onePointUnionPair_adj_inl_inr_iff]
      simp [Subtype.ext_iff, x₁C, x₂C]
    · refine ⟨fun h ↦ False.elim (not_adj_sum_inl_inr _ _ h), fun h ↦ ?_⟩
      rcases h with ⟨_, hadj⟩ | ⟨hb, -⟩
      · exact False.elim (h2 hadj.reachable)
      · exact False.elim (h2 (hb ▸ Reachable.refl x₂))
    · refine ⟨fun h ↦ False.elim (not_adj_sum_inl_inr _ _ h.symm), fun h ↦ ?_⟩
      rcases h with ⟨ha, -⟩ | ⟨_, hadj⟩
      · exact False.elim (h1 (ha ▸ Reachable.refl x₁))
      · exact False.elim (h1 hadj.symm.reachable)
    · refine ⟨fun h ↦ False.elim (by rw [sum_adj_inr] at h; exact not_adj_sum_inl_inr _ _ h),
        fun h ↦ ?_⟩
      rcases h with ⟨ha, -⟩ | ⟨hb, -⟩
      · exact False.elim (h1 (ha ▸ Reachable.refl x₁))
      · exact False.elim (h2 (hb ▸ Reachable.refl x₂))
  have hisoG : G ≃g GC ⊕g ((G₁.induce C₁ᶜ) ⊕g (G₂.induce C₂ᶜ)) :=
    { toFun := toF
      invFun := Sum.elim
        (onePointUnionPairLift (fun a ↦ gluingInl φ a.val) (fun b ↦ gluingInr φ b.val)
          (gluingInl_onePointUnionPair_basepoint G₁ G₂ x₁ x₂))
        (Sum.elim (fun a ↦ gluingInl φ a.val) (fun b ↦ gluingInr φ b.val))
      left_inv := fun u ↦ by
        obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := gluingVertex_eq_inl_or_inr φ u
        · dsimp only [toF, f₁]; rw [onePointUnionPairLift_inl]; split_ifs <;> rfl
        · dsimp only [toF, f₂]; rw [onePointUnionPairLift_inr]; split_ifs <;> rfl
      right_inv := by
        rintro (u | (⟨a, ha⟩ | ⟨b, hb⟩))
        · obtain ⟨⟨a, ha⟩, rfl⟩ | ⟨⟨b, hb⟩, rfl⟩ := gluingVertex_eq_inl_or_inr φC u
          · change toF (gluingInl φ a) = _; dsimp only [toF]; rw [onePointUnionPairLift_inl]
            dsimp only [f₁]; rw [dite_eq_left ha]
          · change toF (gluingInr φ b) = _; dsimp only [toF]; rw [onePointUnionPairLift_inr]
            dsimp only [f₂]; rw [dite_eq_left hb]
        · change toF (gluingInl φ a) = _; dsimp only [toF]; rw [onePointUnionPairLift_inl]
          dsimp only [f₁]; rw [dite_eq_right ha]
        · change toF (gluingInr φ b) = _; dsimp only [toF]; rw [onePointUnionPairLift_inr]
          dsimp only [f₂]; rw [dite_eq_right hb]
      map_rel_iff' := fun {u v} ↦ by
        dsimp only [Equiv.coe_fn_mk]
        obtain ⟨a₁, rfl⟩ | ⟨b₁, rfl⟩ := gluingVertex_eq_inl_or_inr φ u <;>
          obtain ⟨a₂, rfl⟩ | ⟨b₂, rfl⟩ := gluingVertex_eq_inl_or_inr φ v
        · dsimp only [toF, f₁]
          rw [onePointUnionPairLift_inl, onePointUnionPairLift_inl, glue_adj_inl_inl]
          by_cases h1 : a₁ ∈ C₁ <;> by_cases h2 : a₂ ∈ C₁ <;> simp only [h1, h2, ↓reduceDIte]
          · exact sum_adj_inl.trans (glue_adj_inl_inl φC ⟨a₁, h1⟩ ⟨a₂, h2⟩)
          · exact ⟨fun h ↦ False.elim (not_adj_sum_inl_inr _ _ h),
              fun h ↦ False.elim (h2 (h1.trans h.reachable))⟩
          · exact ⟨fun h ↦ False.elim (not_adj_sum_inl_inr _ _ h.symm),
              fun h ↦ False.elim (h1 (h2.trans h.symm.reachable))⟩
          · simp
        · exact hadj_inl_inr a₁ b₂
        · rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm (G := G)]; exact hadj_inl_inr a₂ b₁
        · dsimp only [toF, f₂]
          rw [onePointUnionPairLift_inr, onePointUnionPairLift_inr, glue_adj_inr_inr]
          by_cases h1 : b₁ ∈ C₂ <;> by_cases h2 : b₂ ∈ C₂ <;> simp only [h1, h2, ↓reduceDIte]
          · exact sum_adj_inl.trans (glue_adj_inr_inr φC ⟨b₁, h1⟩ ⟨b₂, h2⟩)
          · exact ⟨fun h ↦ False.elim (not_adj_sum_inl_inr _ _ h),
              fun h ↦ False.elim (h2 (h1.trans h.reachable))⟩
          · exact ⟨fun h ↦ False.elim (not_adj_sum_inl_inr _ _ h.symm),
              fun h ↦ False.elim (h1 (h2.trans h.symm.reachable))⟩
          · simp }
  have hc₁ : (G₁.induce C₁).Connected := reachable_induce_connected G₁ x₁
  have hc₂ : (G₂.induce C₂).Connected := reachable_induce_connected G₂ x₂
  have hmain := graphGenus_onePointUnionPair_of_connected hc₁ hc₂ x₁C x₂C
  have hg₁ : G₁.graphGenus = (G₁.induce C₁).graphGenus + (G₁.induce C₁ᶜ).graphGenus := by
    rw [(reachableSumIso G₁ x₁).graphGenus_eq, graphGenus_sum]
  have hg₂ : G₂.graphGenus = (G₂.induce C₂).graphGenus + (G₂.induce C₂ᶜ).graphGenus := by
    rw [(reachableSumIso G₂ x₂).graphGenus_eq, graphGenus_sum]
  have hgG : G.graphGenus =
      GC.graphGenus + ((G₁.induce C₁ᶜ).graphGenus + (G₂.induce C₂ᶜ).graphGenus) := by
    rw [hisoG.graphGenus_eq, graphGenus_sum, graphGenus_sum]
  dsimp only [G, GC] at hgG hmain
  omega

end OnePointUnionAdditivity

end SimpleGraph

end
