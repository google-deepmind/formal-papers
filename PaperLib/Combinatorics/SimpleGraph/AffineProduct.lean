/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.BoxProductAut
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Cartesian Primality and Affine Cartesian-Product Criterion

This module builds on canonical Cartesian primality (`SimpleGraph.IsCartesianPrime` from
`PaperLib.Combinatorics.SimpleGraph.BoxProductAut`), proves the affine Cartesian-product
criterion characterizing when a finite connected graph with a local 2-partition of incident edges
and an injective torsion-free abelian valuation decomposes as a Cartesian box product, and records
prime-order primality and factorization witnesses.

## Main declarations

- Primality lemmas: `SimpleGraph.not_isCartesianPrime_boxProd`,
  `SimpleGraph.isCartesianPrime_of_prime_card`.
- Criterion: `SimpleGraph.exists_iso_boxProd_of_affineParallelogram`,
  `SimpleGraph.not_isCartesianPrime_of_affineParallelogram`.
- Witnesses: `SimpleGraph.isCartesianPrime_top_fin_two`,
  `SimpleGraph.isCartesianPrime_top_fin_three`, `SimpleGraph.isCartesianPrime_pathGraph_three`,
  `SimpleGraph.cycleGraphFourIsoBoxProdTopFinTwo`.

## References

* Yuanming Luo, Hao Hu, *Reconstruction and Symmetry of Two-Token Graphs*, arXiv:2610.14135
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Cartesian-Prime Simple Graph Lemmas -/

section IsCartesianPrime

universe u v w

/-- A Cartesian box product of two nontrivial simple graphs is never Cartesian-prime. -/
theorem not_isCartesianPrime_boxProd {A : Type u} {B : Type v} {GA : SimpleGraph A}
    {GB : SimpleGraph B} (hA : Nontrivial A) (hB : Nontrivial B) :
    ¬ (GA □ GB).IsCartesianPrime := fun h ↦
  (h.subsingleton_or_subsingleton GA GB Iso.refl).elim (not_subsingleton A) (not_subsingleton B)

/-- Every finite simple graph with a prime number of vertices is Cartesian-prime. -/
theorem isCartesianPrime_of_prime_card {V : Type u} {G : SimpleGraph V}
    (hp : (Nat.card V).Prime) : G.IsCartesianPrime := by
  refine isCartesianPrime_iff.mpr ⟨?_, fun {A B} GA GB ⟨ψ⟩ ↦ ?_⟩
  · by_contra hnot; rw [not_nontrivial_iff_subsingleton] at hnot
    rcases isEmpty_or_nonempty V with hV | hV
    · exact absurd hp.one_lt (by simp)
    · exact absurd hp.one_lt (by simp [Nat.card_unique])
  · have hcard : Nat.card A * Nat.card B = Nat.card V := by
      rw [← Nat.card_prod, ← Nat.card_congr ψ.toEquiv]
    rcases hp.eq_one_or_self_of_dvd _ ⟨_, hcard.symm⟩ with hA | hA
    · exact Or.inl (Nat.card_eq_one_iff_unique.mp hA).1
    · rw [hA] at hcard
      exact Or.inr (Nat.card_eq_one_iff_unique.mp
        (mul_left_cancel₀ hp.ne_zero (hcard.trans (mul_one _).symm))).1

end IsCartesianPrime

/-! ### 2. Affine Cartesian-Product Criterion -/

section AffineParallelogram

universe u

section Helpers

variable {V : Type u} {Γ : SimpleGraph V}

private abbrev LocalRel (Γ : SimpleGraph V) := ∀ v : V, Γ.neighborSet v → Γ.neighborSet v → Prop

private lemma bool_eq_not_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

private def IsTwoClass (r : LocalRel Γ) : Prop :=
  (∀ v, Equivalence (r v)) ∧ (∀ v (a b c : Γ.neighborSet v), r v a b ∨ r v a c ∨ r v b c)

private def IsPara (r : LocalRel Γ) {Λ : Type*} [AddCommGroup Λ] (F : V → Λ) : Prop :=
  ∀ (v : V) (x y : Γ.neighborSet v), ¬ r v x y →
    ∃ (z : V) (hx : Γ.Adj x.val z) (hy : Γ.Adj y.val z), z ≠ v ∧
      ¬ r x.val ⟨v, x.property.symm⟩ ⟨z, hx⟩ ∧ ¬ r z ⟨x.val, hx.symm⟩ ⟨y.val, hy.symm⟩ ∧
      ¬ r y.val ⟨z, hy⟩ ⟨v, y.property.symm⟩ ∧ F v + F z = F x.val + F y.val

private def IsLocalColor (r : LocalRel Γ) (v : V) (χ : Γ.neighborSet v → Bool) : Prop :=
  ∀ x y : Γ.neighborSet v, r v x y ↔ χ x = χ y

private lemma color_eq_not_of_not_rel {r : LocalRel Γ} {v : V} {χ : Γ.neighborSet v → Bool}
    (hχ : IsLocalColor r v χ) {x y : Γ.neighborSet v} (hxy : ¬ r v x y) : χ y = !χ x :=
  bool_eq_not_of_ne (fun h ↦ hxy ((hχ x y).mpr h.symm))

private noncomputable def localColor (r : LocalRel Γ) {v : V} (a : Γ.neighborSet v)
    (c : Bool) (y : Γ.neighborSet v) : Bool := by
  classical
  exact if r v a y then c else !c

private lemma localColor_self {r : LocalRel Γ} (hr : IsTwoClass r) {v : V}
    (a : Γ.neighborSet v) (c : Bool) : localColor r a c a = c := by
  classical
  simp [localColor, (hr.1 v).refl]

private lemma isLocalColor_localColor {r : LocalRel Γ} (hr : IsTwoClass r) {v : V}
    (a : Γ.neighborSet v) (c : Bool) : IsLocalColor r v (localColor r a c) := by
  classical
  intro x y; simp only [localColor]
  by_cases hax : r v a x <;> by_cases hay : r v a y <;> simp only [hax, hay, ↓reduceIte]
  · exact ⟨fun _ ↦ trivial, fun _ ↦ (hr.1 v).trans ((hr.1 v).symm hax) hay⟩
  · exact ⟨fun h ↦ absurd ((hr.1 v).trans hax h) hay, by cases c <;> simp⟩
  · exact ⟨fun h ↦ absurd ((hr.1 v).trans hay ((hr.1 v).symm h)) hax, by cases c <;> simp⟩
  · exact ⟨fun _ ↦ trivial, fun _ ↦ by
      rcases hr.2 v a x y with h | h | h <;> [exact (hax h).elim; exact (hay h).elim; exact h]⟩

private lemma isLocalColor_eq_of_exists_eq {r : LocalRel Γ} {v : V}
    {χ₁ χ₂ : Γ.neighborSet v → Bool} (h₁ : IsLocalColor r v χ₁) (h₂ : IsLocalColor r v χ₂)
    {x₀ : Γ.neighborSet v} (hx : χ₁ x₀ = χ₂ x₀) : χ₁ = χ₂ := by
  ext y; by_cases hxy : r v x₀ y
  · rw [← (h₁ x₀ y).mp hxy, ← (h₂ x₀ y).mp hxy, hx]
  · rw [color_eq_not_of_not_rel h₁ hxy, color_eq_not_of_not_rel h₂ hxy, hx]

private noncomputable def transportWalk (r : LocalRel Γ) :
    ∀ {u v : V}, Γ.Walk u v → (Γ.neighborSet u → Bool) → (Γ.neighborSet v → Bool)
  | _, _, .nil, χ => χ
  | _, _, .cons (v := w) h q, χ => transportWalk r q (localColor r ⟨_, h.symm⟩ (χ ⟨w, h⟩))

private lemma transportWalk_append (r : LocalRel Γ) {u w v : V} (p : Γ.Walk u w)
    (q : Γ.Walk w v) (χ : Γ.neighborSet u → Bool) :
    transportWalk r (p.append q) χ = transportWalk r q (transportWalk r p χ) := by
  induction p with | nil => rfl | cons _ _ ih => exact ih q _

private lemma isLocalColor_transportWalk {r : LocalRel Γ} (hr : IsTwoClass r) {u v : V}
    (p : Γ.Walk u v) {χ : Γ.neighborSet u → Bool} (hχ : IsLocalColor r u χ) :
    IsLocalColor r v (transportWalk r p χ) := by
  induction p with | nil => exact hχ | cons _ _ ih => exact ih (isLocalColor_localColor hr _ _)

private lemma transportWalk_reverse {r : LocalRel Γ} (hr : IsTwoClass r) {u v : V}
    (p : Γ.Walk u v) {χ : Γ.neighborSet u → Bool} (hχ : IsLocalColor r u χ) :
    transportWalk r p.reverse (transportWalk r p χ) = χ := by
  induction p with | nil => rfl | cons h _ ih =>
    simp only [Walk.reverse_cons, transportWalk_append, transportWalk]
    rw [ih (isLocalColor_localColor hr ⟨_, h.symm⟩ _)]
    exact isLocalColor_eq_of_exists_eq (isLocalColor_localColor hr ⟨_, h⟩ _) hχ (x₀ := ⟨_, h⟩)
      (by rw [localColor_self hr ⟨_, h⟩, localColor_self hr ⟨_, h.symm⟩])

private noncomputable def stepColors (r : LocalRel Γ) :
    ∀ {u v : V}, Γ.Walk u v → (Γ.neighborSet u → Bool) → List Bool
  | _, _, .nil, _ => []
  | _, _, .cons (v := w) h q, χ =>
    χ ⟨w, h⟩ :: stepColors r q (localColor r ⟨_, h.symm⟩ (χ ⟨w, h⟩))

private def boolInversions : List Bool → ℕ
  | [] => 0
  | false :: t => boolInversions t
  | true :: t => t.count false + boolInversions t

private lemma split_of_boolInversions_eq_zero (r : LocalRel Γ) :
    ∀ {u v : V} (p : Γ.Walk u v) (χ : Γ.neighborSet u → Bool),
      boolInversions (stepColors r p χ) = 0 →
      ∃ (m : V) (pR : Γ.Walk u m) (pB : Γ.Walk m v),
        (∀ b ∈ stepColors r pR χ, b = false) ∧
        (∀ b ∈ stepColors r pB (transportWalk r pR χ), b = true) ∧
        transportWalk r pB (transportWalk r pR χ) = transportWalk r p χ
  | u, _, .nil, χ, _ => ⟨u, .nil, .nil, by simp [stepColors], by simp [stepColors], rfl⟩
  | u, _, .cons (v := w) h q, χ, hinv => by
    cases hc : χ ⟨w, h⟩
    · obtain ⟨m, qR, qB, hR, hB, htr⟩ := split_of_boolInversions_eq_zero r q
        (localColor r ⟨_, h.symm⟩ (χ ⟨w, h⟩))
        (by simpa [stepColors, hc, boolInversions] using hinv)
      exact ⟨m, .cons h qR, qB, by simpa [stepColors, hc] using hR, hB, htr⟩
    · have hcnt : (stepColors r q (localColor r ⟨_, h.symm⟩ (χ ⟨w, h⟩))).count false = 0 :=
        Nat.eq_zero_of_add_eq_zero_right (by simpa [stepColors, hc, boolInversions] using hinv)
      have htrue : ∀ b ∈ stepColors r q (localColor r ⟨_, h.symm⟩ (χ ⟨w, h⟩)), b = true :=
        fun b hb ↦ by cases b <;> [exact absurd (List.count_pos_iff.mpr hb) (by omega); rfl]
      exact ⟨u, .nil, .cons h q, by simp [stepColors],
        by simpa [stepColors, transportWalk, hc] using htrue, rfl⟩

private lemma step_reduce_inversions {r : LocalRel Γ} (hr : IsTwoClass r)
    {Λ : Type*} [AddCommGroup Λ] {F : V → Λ} (hpara : IsPara r F) :
    ∀ {u v : V} (p : Γ.Walk u v) (χ : Γ.neighborSet u → Bool),
      IsLocalColor r u χ → 0 < boolInversions (stepColors r p χ) →
      ∃ p' : Γ.Walk u v, transportWalk r p' χ = transportWalk r p χ ∧
        (stepColors r p' χ).count false = (stepColors r p χ).count false ∧
        boolInversions (stepColors r p' χ) < boolInversions (stepColors r p χ)
  | _, _, .nil, _, _, hpos => by simp [stepColors, boolInversions] at hpos
  | u, _, .cons (v := x) h₁ q, χ, hχ, hpos => by
    cases hc₁ : χ ⟨x, h₁⟩
    · obtain ⟨q', htr, hcnt, hlt⟩ := step_reduce_inversions hr hpara q
        (localColor r ⟨u, h₁.symm⟩ false) (isLocalColor_localColor hr ⟨u, h₁.symm⟩ _)
        (by simpa [stepColors, hc₁, boolInversions] using hpos)
      exact ⟨.cons h₁ q', by simpa [transportWalk, hc₁] using htr,
        by simp [stepColors, hc₁, hcnt], by simpa [stepColors, hc₁, boolInversions] using hlt⟩
    · match q with
      | .nil => simp [stepColors, hc₁, boolInversions] at hpos
      | .cons (v := w) h₂ q₂ =>
        cases hc₂ : localColor r ⟨u, h₁.symm⟩ true ⟨w, h₂⟩
        · have hnr : ¬ r x ⟨u, h₁.symm⟩ ⟨w, h₂⟩ := fun hr_uw ↦ by
            classical
            simp [localColor, hr_uw] at hc₂
          obtain ⟨y, hyu, hyw, _, hru, hry, hrw, _⟩ := hpara x ⟨u, h₁.symm⟩ ⟨w, h₂⟩ hnr
          have hcy : χ ⟨y, hyu⟩ = false := by simpa [hc₁] using color_eq_not_of_not_rel hχ hru
          have hc₁' : localColor r ⟨u, hyu.symm⟩ false ⟨w, hyw.symm⟩ = true := by
            simpa [localColor_self hr ⟨u, hyu.symm⟩] using
              color_eq_not_of_not_rel (isLocalColor_localColor hr ⟨u, hyu.symm⟩ false) hry
          have hχ₂_eq : localColor r ⟨y, hyw⟩ true = localColor r ⟨x, h₂.symm⟩ false := by
            refine isLocalColor_eq_of_exists_eq (isLocalColor_localColor hr ⟨y, hyw⟩ true)
              (isLocalColor_localColor hr ⟨x, h₂.symm⟩ _) (x₀ := ⟨x, h₂.symm⟩) ?_
            rw [localColor_self hr ⟨x, h₂.symm⟩]
            simpa [localColor_self hr ⟨y, hyw⟩] using
              color_eq_not_of_not_rel (isLocalColor_localColor hr ⟨y, hyw⟩ true) hrw
          refine ⟨.cons hyu (.cons hyw.symm q₂),
            by simp only [transportWalk, hcy, hc₁', hc₁, hc₂, hχ₂_eq],
            by simp [stepColors, hcy, hc₁', hc₁, hc₂, hχ₂_eq], ?_⟩
          simp [stepColors, hcy, hc₁', hc₁, hc₂, hχ₂_eq, boolInversions]
        · obtain ⟨q', htr, hcnt, hlt⟩ := step_reduce_inversions hr hpara (.cons h₂ q₂)
            (localColor r ⟨u, h₁.symm⟩ true) (isLocalColor_localColor hr ⟨u, h₁.symm⟩ true)
            (by simp only [stepColors, hc₁, hc₂, boolInversions, List.count_cons, beq_iff_eq,
              Bool.true_eq_false, ↓reduceIte, Nat.add_zero] at hpos ⊢; omega)
          refine ⟨.cons h₁ q', by simpa [transportWalk, hc₁] using htr,
            by simp [stepColors, hc₁, hcnt], ?_⟩
          simpa [stepColors, hc₁, boolInversions, hcnt] using hlt

private lemma walk_split {r : LocalRel Γ} (hr : IsTwoClass r) {Λ : Type*} [AddCommGroup Λ]
    {F : V → Λ} (hpara : IsPara r F) :
    ∀ (n : ℕ) {u v : V} (p : Γ.Walk u v) (χ : Γ.neighborSet u → Bool),
      IsLocalColor r u χ → boolInversions (stepColors r p χ) = n →
      ∃ (m : V) (pR : Γ.Walk u m) (pB : Γ.Walk m v),
        (∀ b ∈ stepColors r pR χ, b = false) ∧
        (∀ b ∈ stepColors r pB (transportWalk r pR χ), b = true) ∧
        transportWalk r pB (transportWalk r pR χ) = transportWalk r p χ := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro u v p χ hχ hn; cases n with
    | zero => exact split_of_boolInversions_eq_zero r p χ hn
    | succ _ =>
      obtain ⟨p', htr', _, hlt'⟩ := step_reduce_inversions hr hpara p χ hχ (by omega)
      obtain ⟨m, pR, pB, hR, hB, htr⟩ := ih _ (hn ▸ hlt') p' χ hχ rfl
      exact ⟨m, pR, pB, hR, hB, htr.trans htr'⟩

private lemma forward_blue_of_red_walk {r : LocalRel Γ} (hr : IsTwoClass r)
    {Λ : Type*} [AddCommGroup Λ] {F : V → Λ} (hpara : IsPara r F) :
    ∀ {u p : V} (wR : Γ.Walk u p) (χ : Γ.neighborSet u → Bool),
      IsLocalColor r u χ → (∀ c ∈ stepColors r wR χ, c = false) →
      ∀ (b : Γ.neighborSet u), χ b = true →
      ∃ b' : Γ.neighborSet p, transportWalk r wR χ b' = true ∧ F b'.val - F p = F b.val - F u
  | u, _, .nil, χ, _, _, b, hb => ⟨b, hb, rfl⟩
  | u, _, .cons (v := u') h q, χ, hχ, hR, b, hb => by
    have hstep : χ ⟨u', h⟩ = false := hR _ (by simp [stepColors])
    obtain ⟨z, hx, _, _, hru', _, _, hF⟩ := hpara u ⟨u', h⟩ b fun hru ↦ by
      have heq := (hχ ⟨u', h⟩ b).mp hru; rw [hstep, hb] at heq; contradiction
    have hχ' := isLocalColor_localColor hr ⟨u, h.symm⟩ (χ ⟨u', h⟩)
    have hzb : localColor r ⟨u, h.symm⟩ (χ ⟨u', h⟩) ⟨z, hx⟩ = true := by
      simpa [localColor_self hr ⟨u, h.symm⟩, hstep] using color_eq_not_of_not_rel hχ' hru'
    obtain ⟨b', hb'col, hb'F⟩ := forward_blue_of_red_walk hr hpara q _ hχ'
      (fun c hc ↦ hR c (by simp [stepColors, hc])) ⟨z, hx⟩ hzb
    exact ⟨b', hb'col, by rw [hb'F, sub_eq_sub_iff_add_eq_add, add_comm (F z), hF, add_comm]⟩

private lemma backward_red_of_blue_walk {r : LocalRel Γ} (hr : IsTwoClass r)
    {Λ : Type*} [AddCommGroup Λ] {F : V → Λ} (hpara : IsPara r F) :
    ∀ {p v : V} (wB : Γ.Walk p v) (χ : Γ.neighborSet p → Bool),
      IsLocalColor r p χ → (∀ c ∈ stepColors r wB χ, c = true) →
      ∀ (c' : Γ.neighborSet v), transportWalk r wB χ c' = false →
      ∃ c : Γ.neighborSet p, χ c = false ∧ F c.val - F p = F c'.val - F v
  | p, _, .nil, χ, _, _, c', hc' => ⟨c', hc', rfl⟩
  | p, _, .cons (v := p') h q, χ, hχ, hB, c', hc' => by
    have hstep : χ ⟨p', h⟩ = true := hB _ (by simp [stepColors])
    have hχ' := isLocalColor_localColor hr ⟨p, h.symm⟩ (χ ⟨p', h⟩)
    obtain ⟨c₁, hc₁col, hc₁F⟩ := backward_red_of_blue_walk hr hpara q _ hχ'
      (fun c hc ↦ hB c (by simp [stepColors, hc])) c' hc'
    obtain ⟨z, hx, _, _, hrp, _, _, hF⟩ := hpara p' ⟨p, h.symm⟩ c₁ fun hrp ↦ by
      have heq := (hχ' ⟨p, h.symm⟩ c₁).mp hrp
      rw [hstep] at heq hc₁col; rw [localColor_self hr ⟨p, h.symm⟩, hc₁col] at heq; contradiction
    have hcz : χ ⟨z, hx⟩ = false := by simpa [hstep] using color_eq_not_of_not_rel hχ hrp
    exact ⟨⟨z, hx⟩, hcz,
      by rw [← hc₁F, sub_eq_sub_iff_add_eq_add, add_comm (F z), hF, add_comm]⟩

private lemma closed_walk_preserves {r : LocalRel Γ} (hr : IsTwoClass r)
    {Λ : Type*} [AddCommGroup Λ] {F : V → Λ} (hF : Function.Injective F)
    (hpara : IsPara r F) {o : V} {χ₀ : Γ.neighborSet o → Bool} (hχ₀ : IsLocalColor r o χ₀)
    {b₀ : Γ.neighborSet o} (hb₀ : χ₀ b₀ = true) (w : Γ.Walk o o) :
    transportWalk r w χ₀ = χ₀ := by
  by_cases heq : transportWalk r w χ₀ b₀ = χ₀ b₀
  · exact isLocalColor_eq_of_exists_eq (isLocalColor_transportWalk hr w hχ₀) hχ₀ heq
  · have hrev : transportWalk r w χ₀ b₀ = false := bool_eq_not_of_ne (hb₀ ▸ heq)
    obtain ⟨p, wR, wB, hR, hB, htr⟩ :=
      walk_split hr hpara (boolInversions (stepColors r w χ₀)) w χ₀ hχ₀ rfl
    obtain ⟨b_p, hbp_col, hbp_F⟩ := forward_blue_of_red_walk hr hpara wR χ₀ hχ₀ hR b₀ hb₀
    obtain ⟨c_p, hcp_col, hcp_F⟩ := backward_red_of_blue_walk hr hpara wB (transportWalk r wR χ₀)
      (isLocalColor_transportWalk hr wR hχ₀) hB b₀ (by rw [htr, hrev])
    have hveq : b_p = c_p := Subtype.ext (hF (sub_left_inj.mp (hbp_F.trans hcp_F.symm)))
    rw [hveq, hcp_col] at hbp_col; contradiction

private def colorSubgraph (Γ : SimpleGraph V) (color : Γ.edgeSet → Bool) (c : Bool) :
    SimpleGraph V where
  Adj u v := ∃ h : Γ.Adj u v, color ⟨s(u, v), h⟩ = c
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa only [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun v h ↦ Γ.loopless.irrefl v h.1⟩

private lemma eq_of_para_quad {Λ : Type*} [AddCommGroup Λ] {x y z u v w y' : Λ}
    (h₁ : u + v = x + y) (h₂ : w + u = x + z) (h₃ : w + y' = v + z) : y = y' :=
  add_left_cancel (add_left_cancel (show w + (x + y) = w + (x + y') by
    rw [← h₁, ← add_assoc, h₂, add_assoc, add_comm z v, ← h₃]; abel))

private lemma para_add_trans {Λ : Type*} [AddCommGroup Λ] {a b c d e f : Λ}
    (h₁ : a + b = c + d) (h₂ : c + e = f + b) : a + e = f + d :=
  add_right_cancel (b := b + c) <| by
    calc a + e + (b + c) = (a + b) + (c + e) := by abel
      _ = (c + d) + (f + b) := by rw [h₁, h₂]
      _ = f + d + (b + c) := by abel

private lemma rectStep {r : LocalRel Γ} {color : Γ.edgeSet → Bool}
    (hcol : ∀ (v : V) (x y : Γ.neighborSet v),
      r v x y ↔ color ⟨s(v, x.val), x.property⟩ = color ⟨s(v, y.val), y.property⟩)
    {Λ : Type*} [AddCommGroup Λ] {F : V → Λ} (hpara : IsPara r F) (c : Bool) :
    ∀ {s a s' : V}, (colorSubgraph Γ color c).Walk s a → (colorSubgraph Γ color (!c)).Adj s s' →
      ∃ a' : V, (colorSubgraph Γ color (!c)).Adj a a' ∧
        (colorSubgraph Γ color c).Reachable s' a' ∧ F s + F a' = F a + F s'
  | s, _, s', .nil, hb => ⟨s', hb, .refl s', rfl⟩
  | s, a, s', .cons (v := u) h q, hb => by
    have hnr : ¬ r s ⟨u, h.1⟩ ⟨s', hb.1⟩ := fun hr ↦ by
      have heq := (hcol s ⟨u, h.1⟩ ⟨s', hb.1⟩).mp hr; rw [h.2, hb.2] at heq
      cases c <;> simp at heq
    obtain ⟨u', hx, hy, _, hru, _, hrs', hF₁⟩ := hpara s ⟨u, h.1⟩ ⟨s', hb.1⟩ hnr
    have hcol_uu' : color ⟨s(u, u'), hx⟩ = !c := by
      rw [← show color ⟨s(u, s), h.1.symm⟩ = c from by simpa only [Sym2.eq_swap] using h.2]
      exact bool_eq_not_of_ne fun heq ↦ hru ((hcol u ⟨s, h.1.symm⟩ ⟨u', hx⟩).mpr heq.symm)
    have hcol_s'u' : color ⟨s(s', u'), hy⟩ = c := by
      have hne : color ⟨s(s', u'), hy⟩ ≠ !c := by
        rw [← show color ⟨s(s', s), hb.1.symm⟩ = !c from by simpa only [Sym2.eq_swap] using hb.2]
        exact fun heq ↦ hrs' ((hcol s' ⟨u', hy⟩ ⟨s, hb.1.symm⟩).mpr heq)
      simpa only [Bool.not_not] using bool_eq_not_of_ne hne
    obtain ⟨a', ha'adj, ha'reach, hF₂⟩ := rectStep hcol hpara c q ⟨hx, hcol_uu'⟩
    have hs'u' : (colorSubgraph Γ color c).Adj s' u' := ⟨hy, hcol_s'u'⟩
    exact ⟨a', ha'adj, hs'u'.reachable.trans ha'reach, para_add_trans hF₁ hF₂⟩

private lemma rectFill {r : LocalRel Γ} {color : Γ.edgeSet → Bool}
    (hcol : ∀ (v : V) (x y : Γ.neighborSet v),
      r v x y ↔ color ⟨s(v, x.val), x.property⟩ = color ⟨s(v, y.val), y.property⟩)
    {Λ : Type*} [AddCommGroup Λ] {F : V → Λ} (hpara : IsPara r F) :
    ∀ {s b a : V},
      (colorSubgraph Γ color true).Walk s b → (colorSubgraph Γ color false).Reachable s a →
      ∃ z : V, (colorSubgraph Γ color true).Reachable a z ∧
        (colorSubgraph Γ color false).Reachable b z ∧ F s + F z = F a + F b
  | s, _, a, .nil, hR => ⟨a, .refl a, hR, add_comm _ _⟩
  | s, b, a, .cons (v := s') hb q, ⟨wR⟩ => by
    obtain ⟨a', ha'adj, ha'reach, hF₁⟩ := rectStep hcol hpara false wR hb
    obtain ⟨z, hza', hzb, hF₂⟩ := rectFill hcol hpara q ha'reach
    exact ⟨z, ha'adj.reachable.trans hza', hzb, (para_add_trans (hF₁.trans (add_comm _ _))
      (hF₂.trans (add_comm _ _))).trans (add_comm _ _)⟩

private lemma inter_subsingleton [Finite V] {r : LocalRel Γ} {color : Γ.edgeSet → Bool}
    (hcol : ∀ (v : V) (x y : Γ.neighborSet v),
      r v x y ↔ color ⟨s(v, x.val), x.property⟩ = color ⟨s(v, y.val), y.property⟩)
    {Λ : Type*} [AddCommGroup Λ] [IsAddTorsionFree Λ]
    {F : V → Λ} (hF : Function.Injective F) (hpara : IsPara r F) {x y : V}
    (hR : (colorSubgraph Γ color false).Reachable x y)
    (hB : (colorSubgraph Γ color true).Reachable x y) : x = y := by
  by_contra hne
  have seq : ∀ n : ℕ, ∃ z : V, (colorSubgraph Γ color false).Reachable x z ∧
      (colorSubgraph Γ color true).Reachable x z ∧ F z - F x = n • (F y - F x) := by
    intro n; induction n with
    | zero => exact ⟨x, .refl x, .refl x, by simp⟩
    | succ _ ih =>
      obtain ⟨z_k, hRk, ⟨wB⟩, hFk⟩ := ih
      obtain ⟨z', hBz', hRz', hFsum⟩ := rectFill hcol hpara wB hR
      refine ⟨z', hRk.trans hRz', hB.trans hBz', ?_⟩
      rw [show F z' - F x = (F y - F x) + (F z_k - F x) from by
        rw [sub_eq_iff_eq_add, eq_sub_of_add_eq' hFsum]; abel, hFk, succ_nsmul']
  let g : ℕ → V := fun n ↦ (seq n).choose
  have hg_F : ∀ k : ℕ, F (g k) - F x = k • (F y - F x) := fun k ↦ (seq k).choose_spec.2.2
  have hg_inj : Function.Injective g := fun m n hmn ↦ by
    by_contra hne_mn
    wlog hlt : m < n generalizing m n
    · exact this n m hmn.symm (Ne.symm hne_mn) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne_mn))
    have hsum : (n - m) • (F y - F x) + m • (F y - F x) = n • (F y - F x) := by
      rw [← add_nsmul, Nat.sub_add_cancel hlt.le]
    rw [← hg_F m, ← hg_F n, hmn] at hsum
    have hdiff : (n - m) • (F y - F x) = (n - m) • (0 : Λ) := by
      rw [nsmul_zero]; exact add_eq_right.mp hsum
    exact hne (hF (sub_eq_zero.mp (eq_of_nsmul_eq_nsmul_of_addCommute
      (Nat.sub_ne_zero_of_lt hlt) (AddCommute.zero_right _) hdiff)).symm)
  have _ : Infinite V := Infinite.of_injective g hg_inj; exact not_finite V

private lemma boxProd_unique_chordless_square {A : Type u} {B : Type u}
    {GA : SimpleGraph A} {GB : SimpleGraph B} {a a' : A} {b b' : B}
    (ha : GA.Adj a a') (hb : GB.Adj b b') :
    ¬ (GA □ GB).Adj (a', b) (a, b') ∧
    (∃! z : A × B, z ≠ (a, b) ∧ (GA □ GB).Adj (a', b) z ∧ (GA □ GB).Adj (a, b') z) ∧
    (∀ z : A × B, (GA □ GB).Adj (a', b) z → (GA □ GB).Adj (a, b') z → z ≠ (a, b) →
      ¬ (GA □ GB).Adj (a, b) z ∧ z = (a', b')) := by
  have uniq : ∀ z : A × B,
      z ≠ (a, b) → (GA □ GB).Adj (a', b) z → (GA □ GB).Adj (a, b') z → z = (a', b') := by
    rintro ⟨a'', b''⟩ hne (⟨_, hb₁⟩ | ⟨_, ha₁⟩) (⟨_, hb₂⟩ | ⟨_, ha₂⟩)
    · exact (hb.ne (hb₁.trans hb₂.symm)).elim
    · exact (hne (Prod.ext ha₂.symm hb₁.symm)).elim
    · exact Prod.ext ha₁.symm hb₂.symm
    · exact (ha.ne (ha₂.trans ha₁.symm)).elim
  refine ⟨by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> [exact hb.ne h; exact ha.ne h.symm],
    ⟨(a', b'), ⟨fun h ↦ ha.ne (congrArg Prod.fst h).symm, Or.inr ⟨hb, rfl⟩, Or.inl ⟨ha, rfl⟩⟩,
      fun z ⟨hne, h₁, h₂⟩ ↦ uniq z hne h₁ h₂⟩, fun z h₁ h₂ hne ↦ by
    have hz := uniq z hne h₁ h₂; refine ⟨?_, hz⟩
    rw [hz]; rintro (⟨_, h⟩ | ⟨_, h⟩) <;> [exact hb.ne h; exact ha.ne h]⟩

end Helpers

/-- **Affine Cartesian-Product Criterion**:
Let `Γ` be a finite connected simple graph with a local equivalence relation `r v` partitioning
the incident edges at each vertex `v` into at most two classes, and strictly two classes at some
vertex. Suppose `F : V → Λ` is an injective map into a torsion-free abelian group such that
every pair of incident edges at `v` in different local classes completes to an alternating
parallelogram 4-cycle `(v, x, z, y)` with `F v + F z = F x + F y`.

Then there exist a globally consistent edge 2-coloring `color : Γ.edgeSet → Bool`, connected
nontrivial factor graphs `GA` and `GB`, and an isomorphism `ψ : GA □ GB ≃g Γ` identifying `r`
with equality of edge colors, matching factor directions to the two color classes, and
realizing the unique chordless-square property for edges of different colors. -/
theorem exists_iso_boxProd_of_affineParallelogram
    {V : Type u} {Γ : SimpleGraph V} [Finite V] (hconn : Γ.Connected)
    (r : ∀ v : V, Γ.neighborSet v → Γ.neighborSet v → Prop)
    (hr_equiv : ∀ v, Equivalence (r v))
    (hr_two : ∀ v (a b c : Γ.neighborSet v), r v a b ∨ r v a c ∨ r v b c)
    (hr_nontriv : ∃ (v : V) (a b : Γ.neighborSet v), ¬ r v a b)
    {Λ : Type*} [AddCommGroup Λ] [IsAddTorsionFree Λ]
    (F : V → Λ) (hF : Function.Injective F)
    (hr_para : ∀ (v : V) (x y : Γ.neighborSet v), ¬ r v x y →
      ∃ (z : V) (hx : Γ.Adj x.val z) (hy : Γ.Adj y.val z), z ≠ v ∧
        ¬ r x.val ⟨v, x.property.symm⟩ ⟨z, hx⟩ ∧ ¬ r z ⟨x.val, hx.symm⟩ ⟨y.val, hy.symm⟩ ∧
        ¬ r y.val ⟨z, hy⟩ ⟨v, y.property.symm⟩ ∧ F v + F z = F x.val + F y.val) :
    ∃ (color : Γ.edgeSet → Bool) (A B : Type u)
      (GA : SimpleGraph A) (GB : SimpleGraph B) (ψ : GA □ GB ≃g Γ),
      (GA.Connected ∧ Nontrivial A ∧ GB.Connected ∧ Nontrivial B) ∧
      (∀ (v : V) (x y : Γ.neighborSet v),
        r v x y ↔ color ⟨s(v, x.val), x.property⟩ = color ⟨s(v, y.val), y.property⟩) ∧
      (∀ e : (GA □ GB).edgeSet,
        (color (ψ.mapEdgeSet e) = false ↔
          ∃ a₁ a₂ b, GA.Adj a₁ a₂ ∧ e.val = s((a₁, b), (a₂, b))) ∧
        (color (ψ.mapEdgeSet e) = true ↔
          ∃ a b₁ b₂, GB.Adj b₁ b₂ ∧ e.val = s((a, b₁), (a, b₂)))) ∧
      (∀ (v : V) (x y : Γ.neighborSet v), ¬ r v x y →
        ¬ Γ.Adj x.val y.val ∧ (∃! z : V, z ≠ v ∧ Γ.Adj x.val z ∧ Γ.Adj y.val z) ∧
        (∀ (z : V) (hx : Γ.Adj x.val z) (hy : Γ.Adj y.val z), z ≠ v →
          ¬ Γ.Adj v z ∧ color ⟨s(v, x.val), x.property⟩ = color ⟨s(y.val, z), hy⟩ ∧
          color ⟨s(v, y.val), y.property⟩ = color ⟨s(x.val, z), hx⟩)) := by
  classical
  have hr : IsTwoClass r := ⟨hr_equiv, hr_two⟩
  obtain ⟨o, a₀, b₀, hnr₀⟩ := hr_nontriv
  let χ₀ : Γ.neighborSet o → Bool := localColor r a₀ false
  have hχ₀ : IsLocalColor r o χ₀ := isLocalColor_localColor hr a₀ false
  have ha₀_col : χ₀ a₀ = false := localColor_self hr a₀ false
  have hb₀_col : χ₀ b₀ = true := by simpa [ha₀_col] using color_eq_not_of_not_rel hχ₀ hnr₀
  let wBase : ∀ v : V, Γ.Walk o v := fun v ↦ (hconn o v).some
  let vertexColor : ∀ v : V, Γ.neighborSet v → Bool := fun v ↦ transportWalk r (wBase v) χ₀
  have h_vc_indep : ∀ {v : V} (w : Γ.Walk o v), transportWalk r w χ₀ = vertexColor v :=
    fun {v} w ↦ by
      have hclosed := closed_walk_preserves hr hF hr_para hχ₀ hb₀_col (w.append (wBase v).reverse)
      rw [transportWalk_append] at hclosed
      have hrev :=
        transportWalk_reverse hr (wBase v).reverse (isLocalColor_transportWalk hr w hχ₀)
      rw [Walk.reverse_reverse] at hrev
      simpa only [hrev] using congrArg (transportWalk r (wBase v)) hclosed
  have h_vc_adj : ∀ {u v : V} (h : Γ.Adj u v),
      vertexColor u ⟨v, h⟩ = vertexColor v ⟨u, h.symm⟩ := fun {u v} h ↦ by
    have hpt := congrFun (h_vc_indep ((wBase u).append (.cons h .nil))) ⟨u, h.symm⟩
    rw [transportWalk_append, transportWalk, transportWalk, localColor_self hr ⟨u, h.symm⟩] at hpt
    simpa only [vertexColor] using hpt
  let adjColor : V → V → Bool := fun u v ↦ if h : Γ.Adj u v then vertexColor u ⟨v, h⟩ else false
  have adjColor_symm : ∀ u v : V, adjColor u v = adjColor v u := fun u v ↦ by
    by_cases huv : Γ.Adj u v
    · simp only [adjColor, huv, huv.symm, ↓reduceDIte]; exact h_vc_adj huv
    · simp only [adjColor, huv, show ¬ Γ.Adj v u from fun h ↦ huv h.symm, ↓reduceDIte]
  let color : Γ.edgeSet → Bool := fun e ↦ Sym2.lift ⟨adjColor, adjColor_symm⟩ e.val
  have color_mk : ∀ {u v : V} (h : Γ.Adj u v), color ⟨s(u, v), h⟩ = vertexColor u ⟨v, h⟩ :=
    fun h ↦ by simp [color, adjColor, h]
  have hcol : ∀ (v : V) (x y : Γ.neighborSet v),
      r v x y ↔ color ⟨s(v, x.val), x.property⟩ = color ⟨s(v, y.val), y.property⟩ := fun v x y ↦ by
    rw [color_mk x.property, color_mk y.property]; exact isLocalColor_transportWalk hr
        (wBase v) hχ₀ x y
  let G_R := colorSubgraph Γ color false
  let G_B := colorSubgraph Γ color true
  let A_comp := G_R.connectedComponentMk o
  let B_comp := G_B.connectedComponentMk o
  let GA := A_comp.toSimpleGraph
  let GB := B_comp.toSimpleGraph
  have hA_nontriv : Nontrivial A_comp :=
    ⟨⟨⟨o, (ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩,
      ⟨a₀.val, (ConnectedComponent.mem_supp_iff _ _).mpr
        (ConnectedComponent.connectedComponentMk_eq_of_adj (G := G_R)
          ⟨a₀.property, by rw [color_mk a₀.property, ← h_vc_indep .nil]; exact ha₀_col⟩).symm⟩,
      fun h ↦ a₀.property.ne (congrArg Subtype.val h)⟩⟩
  have hB_nontriv : Nontrivial B_comp :=
    ⟨⟨⟨o, (ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩,
      ⟨b₀.val, (ConnectedComponent.mem_supp_iff _ _).mpr
        (ConnectedComponent.connectedComponentMk_eq_of_adj (G := G_B)
          ⟨b₀.property, by rw [color_mk b₀.property, ← h_vc_indep .nil]; exact hb₀_col⟩).symm⟩,
      fun h ↦ b₀.property.ne (congrArg Subtype.val h)⟩⟩
  have p_exists : ∀ x : A_comp × B_comp, ∃ z : V,
      G_B.Reachable x.1.val z ∧ G_R.Reachable x.2.val z ∧ F o + F z = F x.1.val + F x.2.val := by
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact rectFill hcol hr_para
      (ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff B_comp b).mp hb)).symm.some
      (ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff A_comp a).mp ha)).symm
  let p : A_comp × B_comp → V := fun x ↦ (p_exists x).choose
  have hp_B : ∀ a b, G_B.Reachable a.val (p (a, b)) := fun a b ↦ (p_exists (a, b)).choose_spec.1
  have hp_R : ∀ a b, G_R.Reachable b.val (p (a, b)) := fun a b ↦ (p_exists (a, b)).choose_spec.2.1
  have hp_F : ∀ a b, F o + F (p (a, b)) = F a.val + F b.val :=
    fun a b ↦ (p_exists (a, b)).choose_spec.2.2
  have hp_inj : Function.Injective p := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
    have haR : G_R.Reachable a₁.val a₂.val :=
      (ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp a₁.property)).trans
        (ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp a₂.property)).symm
    have hbB : G_B.Reachable b₁.val b₂.val :=
      (ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp b₁.property)).trans
        (ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp b₂.property)).symm
    exact Prod.ext
      (Subtype.ext (inter_subsingleton hcol hF hr_para haR
        ((hp_B a₁ b₁).trans (heq ▸ (hp_B a₂ b₂).symm))))
      (Subtype.ext (inter_subsingleton hcol hF hr_para
        ((hp_R a₁ b₁).trans (heq ▸ (hp_R a₂ b₂).symm)) hbB))
  have hp_left : ∀ {a a' : A_comp} (b : B_comp),
      GA.Adj a a' → G_R.Adj (p (a, b)) (p (a', b)) := fun {a a'} b haa' ↦ by
    obtain ⟨z, hzR, _, hFz⟩ := rectStep hcol hr_para true (hp_B a b).some haa'
    rwa [← hF (eq_of_para_quad hFz.symm (hp_F a b) (hp_F a' b))]
  have hp_right : ∀ (a : A_comp) {b b' : B_comp},
      GB.Adj b b' → G_B.Adj (p (a, b)) (p (a, b')) := fun a {b b'} hbb' ↦ by
    obtain ⟨z, hzB, _, hFz⟩ := rectStep hcol hr_para false (hp_R a b).some hbb'
    rwa [← hF (eq_of_para_quad hFz.symm ((hp_F a b).trans (add_comm _ _))
      ((hp_F a b').trans (add_comm _ _)))]
  have hp_pull : ∀ (x : A_comp × B_comp) (z' : V),
      Γ.Adj (p x) z' → ∃ y : A_comp × B_comp, (GA □ GB).Adj x y ∧ p y = z' := by
    rintro ⟨a, b⟩ z' hxz'
    rcases hcol_case : color ⟨s(p (a, b), z'), hxz'⟩ with _ | _
    · obtain ⟨a', ha'R, _, hFa'⟩ :=
        rectStep hcol hr_para true (hp_B a b).symm.some ⟨hxz', hcol_case⟩
      exact ⟨(⟨a', ConnectedComponent.mem_supp_of_adj_mem_supp A_comp a.property ha'R⟩, b),
        Or.inl ⟨ha'R, rfl⟩, (hF (eq_of_para_quad hFa' (hp_F a b) (hp_F _ b))).symm⟩
    · obtain ⟨b', hb'B, _, hFb'⟩ :=
        rectStep hcol hr_para false (hp_R a b).symm.some ⟨hxz', hcol_case⟩
      exact ⟨(a, ⟨b', ConnectedComponent.mem_supp_of_adj_mem_supp B_comp b.property hb'B⟩),
        Or.inr ⟨hb'B, rfl⟩, (hF (eq_of_para_quad hFb'
          ((hp_F a b).trans (add_comm _ _)) ((hp_F a _).trans (add_comm _ _)))).symm⟩
  have hp_surj : Function.Surjective p := by
    have hpo : p (⟨o, (ConnectedComponent.mem_supp_iff A_comp o).mpr rfl⟩,
        ⟨o, (ConnectedComponent.mem_supp_iff B_comp o).mpr rfl⟩) = o :=
      hF (add_left_cancel (hp_F _ _))
    have walk_range : ∀ {u v : V}, Γ.Walk u v → u ∈ Set.range p → v ∈ Set.range p := by
      intro u v w hu; induction w with | nil => exact hu | cons h _ ih =>
        obtain ⟨x, rfl⟩ := hu; obtain ⟨y, _, hy⟩ := hp_pull x _ h; exact ih ⟨y, hy⟩
    exact fun v ↦ walk_range (hconn o v).some ⟨_, hpo⟩
  let ψ : GA □ GB ≃g Γ :=
    { toEquiv := Equiv.ofBijective p ⟨hp_inj, hp_surj⟩
      map_rel_iff' := fun {x y} ↦ by
        change Γ.Adj (p x) (p y) ↔ (GA □ GB).Adj x y
        refine ⟨fun hxy ↦ ?_, ?_⟩
        · obtain ⟨y', hy', hpy'⟩ := hp_pull x (p y) hxy; rwa [← hp_inj hpy']
        · rintro (⟨ha, hb⟩ | ⟨hb, ha⟩)
          · rw [← Prod.mk.eta (p := x), ← Prod.mk.eta (p := y), hb]; exact (hp_left y.2 ha).1
          · rw [← Prod.mk.eta (p := x), ← Prod.mk.eta (p := y), ha]; exact (hp_right y.1 hb).1 }
  have hmap_eq : ∀ {u w : A_comp × B_comp} {u' w' : V} (hu : ψ u = u') (hw : ψ w = w')
      (h : (GA □ GB).Adj u w) (h' : Γ.Adj u' w'), ψ.mapEdgeSet ⟨s(u, w), h⟩ = ⟨s(u', w'), h'⟩ :=
    fun hu hw _ _ ↦ Subtype.ext (by simp [hu, hw])
  have h_edge_col : ∀ e : (GA □ GB).edgeSet,
      (color (ψ.mapEdgeSet e) = false ↔ ∃ a₁ a₂ b, GA.Adj a₁ a₂ ∧ e.val = s((a₁, b), (a₂, b))) ∧
      (color (ψ.mapEdgeSet e) = true ↔ ∃ a b₁ b₂, GB.Adj b₁ b₂ ∧ e.val = s((a, b₁), (a, b₂))) := by
    rintro ⟨e, he⟩; induction e using Sym2.ind with | mk x y =>
      rcases (id he : (GA □ GB).Adj x y) with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · have hy : y = (y.1, x.2) := Prod.ext rfl hb.symm
        have hred := hp_left x.2 ha
        have hce : color (ψ.mapEdgeSet ⟨s(x, y), he⟩) = false := by
          rw [hmap_eq rfl (by change p y = p (y.1, x.2); rw [hy]) he hred.1]; exact hred.2
        refine ⟨⟨fun _ ↦ ⟨x.1, y.1, x.2, ha, by rw [← hy]⟩, fun _ ↦ hce⟩,
          ⟨fun ht ↦ by rw [hce] at ht; contradiction, fun ⟨_, _, _, _, heq⟩ ↦ by
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd rfl ha.ne⟩⟩
      · have hy : y = (x.1, y.2) := Prod.ext ha.symm rfl
        have hblue := hp_right x.1 hb
        have hce : color (ψ.mapEdgeSet ⟨s(x, y), he⟩) = true := by
          rw [hmap_eq rfl (by change p y = p (x.1, y.2); rw [hy]) he hblue.1]; exact hblue.2
        refine ⟨⟨fun hf ↦ by rw [hce] at hf; contradiction, fun ⟨_, _, _, _, heq⟩ ↦ by
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd rfl hb.ne⟩,
          ⟨fun _ ↦ ⟨x.1, x.2, y.2, hb, by rw [← hy]⟩, fun _ ↦ hce⟩⟩
  have h_square_ft : ∀ (v : V) (x y : Γ.neighborSet v),
      color ⟨s(v, x.val), x.property⟩ = false → color ⟨s(v, y.val), y.property⟩ = true →
      ¬ Γ.Adj x.val y.val ∧ (∃! z : V, z ≠ v ∧ Γ.Adj x.val z ∧ Γ.Adj y.val z) ∧
      (∀ (z : V) (hx : Γ.Adj x.val z) (hy : Γ.Adj y.val z), z ≠ v →
        ¬ Γ.Adj v z ∧ color ⟨s(v, x.val), x.property⟩ = color ⟨s(y.val, z), hy⟩ ∧
        color ⟨s(v, y.val), y.property⟩ = color ⟨s(x.val, z), hx⟩) := by
    intro v x y hcx hcy
    obtain ⟨ab, hab_eq⟩ := ψ.surjective v
    obtain ⟨ax, hax_eq⟩ := ψ.surjective x.val; obtain ⟨ay, hay_eq⟩ := ψ.surjective y.val
    have hx_adj : (GA □ GB).Adj ab ax := ψ.map_adj_iff.mp (by rw [hab_eq, hax_eq]; exact x.property)
    have hy_adj : (GA □ GB).Adj ab ay := ψ.map_adj_iff.mp (by rw [hab_eq, hay_eq]; exact y.property)
    obtain ⟨a₁, a₂, _, ha₁₂, hse₁⟩ := (h_edge_col ⟨s(ab, ax), hx_adj⟩).1.mp
      (by rw [hmap_eq hab_eq hax_eq hx_adj x.property, hcx])
    obtain ⟨_, b₁, b₂, hb₁₂, hse₂⟩ := (h_edge_col ⟨s(ab, ay), hy_adj⟩).2.mp
      (by rw [hmap_eq hab_eq hay_eq hy_adj y.property, hcy])
    obtain ⟨a', ha', rfl⟩ : ∃ a' : A_comp, GA.Adj ab.1 a' ∧ ax = (a', ab.2) := by
      rcases Sym2.eq_iff.mp hse₁ with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ <;>
        [exact ⟨a₂, ha₁₂, rfl⟩; exact ⟨a₁, ha₁₂.symm, rfl⟩]
    obtain ⟨b', hb', rfl⟩ : ∃ b' : B_comp, GB.Adj ab.2 b' ∧ ay = (ab.1, b') := by
      rcases Sym2.eq_iff.mp hse₂ with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ <;>
        [exact ⟨b₂, hb₁₂, rfl⟩; exact ⟨b₁, hb₁₂.symm, rfl⟩]
    obtain ⟨hnonadj, ⟨z₀, hz₀, hz₀_uniq⟩, hspec⟩ := boxProd_unique_chordless_square ha' hb'
    refine ⟨fun hadj ↦ hnonadj (ψ.map_adj_iff.mp (by rw [hax_eq, hay_eq]; exact hadj)),
      ⟨ψ z₀, ⟨fun heq ↦ hz₀.1 (ψ.injective (heq.trans hab_eq.symm)),
        by rw [← hax_eq]; exact ψ.map_adj_iff.mpr hz₀.2.1,
        by rw [← hay_eq]; exact ψ.map_adj_iff.mpr hz₀.2.2⟩, fun z ⟨hz_ne, hxz, hyz⟩ ↦ by
        obtain ⟨w, rfl⟩ := ψ.surjective z
        exact congrArg ψ (hz₀_uniq w ⟨fun heq ↦ hz_ne (heq ▸ hab_eq),
          ψ.map_adj_iff.mp (by rw [hax_eq]; exact hxz),
          ψ.map_adj_iff.mp (by rw [hay_eq]; exact hyz)⟩)⟩,
      fun z hx hy hzne ↦ by
        obtain ⟨w, rfl⟩ := ψ.surjective z
        have hyz_adj : (GA □ GB).Adj (ab.1, b') w := ψ.map_adj_iff.mp (by rw [hay_eq]; exact hy)
        have hxz_adj : (GA □ GB).Adj (a', ab.2) w := ψ.map_adj_iff.mp (by rw [hax_eq]; exact hx)
        obtain ⟨hnv, hw⟩ := hspec w hxz_adj hyz_adj (fun heq ↦ hzne (heq ▸ hab_eq))
        have hcyz : color ⟨s(y.val, ψ w), hy⟩ = false := by
          rw [← hmap_eq hay_eq rfl hyz_adj hy]
          exact (h_edge_col ⟨s((ab.1, b'), w), hyz_adj⟩).1.mpr ⟨ab.1, a', b', ha', by simp [hw]⟩
        have hcxz : color ⟨s(x.val, ψ w), hx⟩ = true := by
          rw [← hmap_eq hax_eq rfl hxz_adj hx]
          exact (h_edge_col ⟨s((a', ab.2), w), hxz_adj⟩).2.mpr ⟨a', ab.2, b', hb', by simp [hw]⟩
        exact ⟨fun hadj ↦ hnv (ψ.map_adj_iff.mp (by rw [hab_eq]; exact hadj)),
          hcx.trans hcyz.symm, hcy.trans hcxz.symm⟩⟩
  refine ⟨color, A_comp, B_comp, GA, GB, ψ,
    ⟨A_comp.connected_toSimpleGraph, hA_nontriv, B_comp.connected_toSimpleGraph, hB_nontriv⟩,
    hcol, h_edge_col, fun v x y hnr ↦ ?_⟩
  have hne_col : color ⟨s(v, x.val), x.property⟩ ≠ color ⟨s(v, y.val), y.property⟩ :=
    fun heq ↦ hnr ((hcol v x y).mpr heq)
  rcases Bool.dichotomy (color ⟨s(v, x.val), x.property⟩) with hcx | hcx <;>
    rcases Bool.dichotomy (color ⟨s(v, y.val), y.property⟩) with hcy | hcy <;>
    try exact absurd (hcx.trans hcy.symm) hne_col
  · exact h_square_ft v x y hcx hcy
  · obtain ⟨hnon, ⟨z₀, hz₀, hz₀_uniq⟩, hspec⟩ := h_square_ft v y x hcy hcx
    exact ⟨fun hadj ↦ hnon hadj.symm,
      ⟨z₀, ⟨hz₀.1, hz₀.2.2, hz₀.2.1⟩, fun z ⟨h₁, h₂, h₃⟩ ↦ hz₀_uniq z ⟨h₁, h₃, h₂⟩⟩,
      fun z hx hy hzne ↦
        ⟨(hspec z hy hx hzne).1, (hspec z hy hx hzne).2.2, (hspec z hy hx hzne).2.1⟩⟩

/-- Under the hypotheses of `SimpleGraph.exists_iso_boxProd_of_affineParallelogram`, `Γ`
is not Cartesian-prime. -/
theorem not_isCartesianPrime_of_affineParallelogram
    {V : Type u} {Γ : SimpleGraph V} [Finite V] (hconn : Γ.Connected)
    (r : ∀ v : V, Γ.neighborSet v → Γ.neighborSet v → Prop)
    (hr_equiv : ∀ v, Equivalence (r v))
    (hr_two : ∀ v (a b c : Γ.neighborSet v), r v a b ∨ r v a c ∨ r v b c)
    (hr_nontriv : ∃ (v : V) (a b : Γ.neighborSet v), ¬ r v a b)
    {Λ : Type*} [AddCommGroup Λ] [IsAddTorsionFree Λ]
    (F : V → Λ) (hF : Function.Injective F)
    (hr_para : ∀ (v : V) (x y : Γ.neighborSet v), ¬ r v x y →
      ∃ (z : V) (hx : Γ.Adj x.val z) (hy : Γ.Adj y.val z), z ≠ v ∧
        ¬ r x.val ⟨v, x.property.symm⟩ ⟨z, hx⟩ ∧ ¬ r z ⟨x.val, hx.symm⟩ ⟨y.val, hy.symm⟩ ∧
        ¬ r y.val ⟨z, hy⟩ ⟨v, y.property.symm⟩ ∧ F v + F z = F x.val + F y.val) :
    ¬ Γ.IsCartesianPrime := by
  obtain ⟨_, _, _, _, _, ψ, ⟨_, hA, _, hB⟩, _⟩ :=
    exists_iso_boxProd_of_affineParallelogram hconn r hr_equiv hr_two hr_nontriv F hF hr_para
  exact fun hprime ↦
    not_isCartesianPrime_boxProd hA hB ((Iso.isCartesianPrime_iff ψ.symm).mp hprime)

end AffineParallelogram

/-! ### 3. Canonical Primality and `C_4` Witnesses -/

section Witnesses

/-- The complete graph `K_2` is Cartesian-prime. -/
theorem isCartesianPrime_top_fin_two : (⊤ : SimpleGraph (Fin 2)).IsCartesianPrime :=
  isCartesianPrime_of_prime_card (by simp [Nat.prime_two])

/-- The complete graph `K_3` is Cartesian-prime. -/
theorem isCartesianPrime_top_fin_three : (⊤ : SimpleGraph (Fin 3)).IsCartesianPrime :=
  isCartesianPrime_of_prime_card (by simp [Nat.prime_three])

/-- The 3-vertex path graph `P_3` is Cartesian-prime. -/
theorem isCartesianPrime_pathGraph_three : (pathGraph 3).IsCartesianPrime :=
  isCartesianPrime_of_prime_card (by simp [Nat.prime_three])

/-- Explicit graph isomorphism `cycleGraph 4 ≃g (⊤ : SimpleGraph (Fin 2)) □ ⊤`. -/
def cycleGraphFourIsoBoxProdTopFinTwo :
    cycleGraph 4 ≃g (⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 2)) where
  toFun | 0 => (0, 0) | 1 => (1, 0) | 2 => (1, 1) | 3 => (0, 1)
  invFun | (0, 0) => 0 | (1, 0) => 1 | (1, 1) => 2 | (0, 1) => 3
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by rcases x with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl
  map_rel_iff' {x y} := by
    fin_cases x <;> fin_cases y <;> simp only [boxProd_adj, top_adj, cycleGraph_adj] <;> decide

/-- Definitional vertex evaluation of `cycleGraphFourIsoBoxProdTopFinTwo`. -/
lemma cycleGraphFourIsoBoxProdTopFinTwo_apply (x : Fin 4) :
    cycleGraphFourIsoBoxProdTopFinTwo x =
      match x with | 0 => (0, 0) | 1 => (1, 0) | 2 => (1, 1) | 3 => (0, 1) := by
  fin_cases x <;> rfl

@[simp] lemma cycleGraphFourIsoBoxProdTopFinTwo_apply_zero :
    cycleGraphFourIsoBoxProdTopFinTwo 0 = (0, 0) := by
  dsimp [cycleGraphFourIsoBoxProdTopFinTwo]

@[simp] lemma cycleGraphFourIsoBoxProdTopFinTwo_apply_one :
    cycleGraphFourIsoBoxProdTopFinTwo 1 = (1, 0) := by
  dsimp [cycleGraphFourIsoBoxProdTopFinTwo]

@[simp] lemma cycleGraphFourIsoBoxProdTopFinTwo_apply_two :
    cycleGraphFourIsoBoxProdTopFinTwo 2 = (1, 1) := by
  dsimp [cycleGraphFourIsoBoxProdTopFinTwo]

@[simp] lemma cycleGraphFourIsoBoxProdTopFinTwo_apply_three :
    cycleGraphFourIsoBoxProdTopFinTwo 3 = (0, 1) := by
  dsimp [cycleGraphFourIsoBoxProdTopFinTwo]

@[simp] lemma cycleGraphFourIsoBoxProdTopFinTwo_symm_apply_zero_zero :
    cycleGraphFourIsoBoxProdTopFinTwo.symm (0, 0) = 0 := by
  dsimp [cycleGraphFourIsoBoxProdTopFinTwo]

@[simp] lemma cycleGraphFourIsoBoxProdTopFinTwo_symm_apply_one_zero :
    cycleGraphFourIsoBoxProdTopFinTwo.symm (1, 0) = 1 := by
  dsimp [cycleGraphFourIsoBoxProdTopFinTwo]

@[simp] lemma cycleGraphFourIsoBoxProdTopFinTwo_symm_apply_one_one :
    cycleGraphFourIsoBoxProdTopFinTwo.symm (1, 1) = 2 := by
  dsimp [cycleGraphFourIsoBoxProdTopFinTwo]

@[simp] lemma cycleGraphFourIsoBoxProdTopFinTwo_symm_apply_zero_one :
    cycleGraphFourIsoBoxProdTopFinTwo.symm (0, 1) = 3 := by
  dsimp [cycleGraphFourIsoBoxProdTopFinTwo]

end Witnesses

end SimpleGraph
