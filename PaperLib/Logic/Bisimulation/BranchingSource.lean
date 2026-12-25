/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
module

/- Source paper attribution (adapted work):
H. Geuvers and B. Jacobs, Relating Apartness and Bisimulation, §3,
https://doi.org/10.46298/lmcs-17(3:15)2021 (CC BY 4.0).
J. Rot, S. Junges and H. Beohar, Relating Apartness and Branching Bisimulation Games, §3,
https://arxiv.org/abs/2411.02977v1 (CC BY 4.0; https://creativecommons.org/licenses/by/4.0/).
This is an independently written Lean comparison of the transfer rules, not a paper transcription.
-/

public import PaperLib.Logic.Bisimulation.Branching

/-!
# Immediate and postponed silent matches in branching bisimulation

`IsBranchingBisimulation` uses the optional final transition of Rot, Junges and Beohar (2024,
Definition 5). It can postpone a silent stutter until after a nonempty silent path. In the
branching transfer of van Glabbeek and Weijland (1996, Definition 1.4), a silent stutter must
match at the *starting* state. The latter's optional trailing silent suffix on a real match
can always be taken empty. Geuvers and Jacobs (2021, §3) use this immediate transfer as well.

These are not the same predicates on symmetric relations. A three-state path below separates
the witness predicates. We prove that the greatest bisimilarity and least apartness in the
existing library nevertheless agree with those defined using immediate matches.

The immediate transfer predicates and comparison theorems are in
`PaperLib.Logic.Bisimulation`. The silent-path and composition lemmas extend
`SetRel.IsBranchingBisimulation`, and transitivity extends `SetRel.BranchingBisim`.

References: van Glabbeek and Weijland, *Branching time and abstraction in bisimulation semantics*,
doi:10.1145/233551.233556; Geuvers and Jacobs, *Relating Apartness and Bisimulation* (2021),
doi:10.46298/lmcs-17(3:15)2021 (CC BY 4.0); Rot, Junges and Beohar, *Relating Apartness and
Branching Bisimulation Games* (2024), arXiv:2411.02977v1 (CC BY 4.0).
-/

public section

universe u v

namespace SetRel

variable {X : Type u} {A : Type v} {T : A → SetRel X X} {τ : A} {R : SetRel X X}

/-- Lift a silent path through an optional-final-transition branching witness. Each matched
optional silent step is either real or has equal endpoints. -/
theorem IsBranchingBisimulation.follow_tauStar (hR : IsBranchingBisimulation T τ R)
    {x y u : X} (hxy : (x, y) ∈ R) (hpath : (x, u) ∈ tauStar T τ) :
    ∃ v, (y, v) ∈ tauStar T τ ∧ (u, v) ∈ R := by
  rw [mem_tauStar_iff] at hpath
  induction hpath with
  | refl => exact ⟨y, tauStar_refl T τ y, hxy⟩
  | tail _ hstep ih =>
    obtain ⟨v, hyv, huv⟩ := ih
    obtain ⟨v₀, v₁, hv₀, hv₁, _, hvrel⟩ := hR.step huv hstep
    rcases mem_optStep_iff.mp hv₁ with hreal | ⟨_, heq⟩
    · exact ⟨v₁, tauStar_tail (tauStar_trans hyv hv₀) hreal, hvrel⟩
    · subst v₁
      exact ⟨v₀, tauStar_trans hyv hv₀, hvrel⟩

/-- The self-composite of an optional-final-transition witness again satisfies that transfer.
This claim is deliberately not made about an arbitrary immediate-stutter witness. -/
theorem IsBranchingBisimulation.self_comp (hR : IsBranchingBisimulation T τ R) :
    IsBranchingBisimulation T τ (R ○ R) := by
  refine ⟨⟨?_⟩, ?_⟩
  · rintro x z ⟨y, hxy, hyz⟩
    exact ⟨y, hR.symm hyz, hR.symm hxy⟩
  · rintro x z ⟨y, hxy, hyz⟩ α x' hx
    obtain ⟨u, v, hyu, huv, hxu, hxv⟩ := hR.step hxy hx
    obtain ⟨w, hzw, huw⟩ := hR.follow_tauStar hyz hyu
    rcases mem_optStep_iff.mp huv with hreal | ⟨hα, heq⟩
    · obtain ⟨w', w'', hw', hw'', huw', hvw''⟩ := hR.step huw hreal
      exact ⟨w', w'', tauStar_trans hzw hw', hw'', ⟨u, hxu, huw'⟩, ⟨v, hxv, hvw''⟩⟩
    · subst v α
      exact ⟨w, w, hzw, mem_optStep_tau_refl T τ w, ⟨u, hxu, huw⟩, ⟨u, hxv, huw⟩⟩

/-- Greatest optional branching bisimilarity is transitive, by closing its self-composite. -/
@[trans]
theorem BranchingBisim.trans {x y z : X} (hxy : BranchingBisim T τ x y)
    (hyz : BranchingBisim T τ y z) : BranchingBisim T τ x z :=
  (isBranchingBisimulation_branchingBisimRel T τ).self_comp.subset_branchingBisimRel
    (show (x, z) ∈ branchingBisimRel T τ ○ branchingBisimRel T τ from ⟨y, hxy, hyz⟩)

end SetRel

namespace PaperLib.Logic.Bisimulation

open _root_.SetRel

variable {X : Type u} {A : Type v} {T : A → SetRel X X} {τ : A} {R : SetRel X X}

/-- The forward immediate-stutter transfer. Applying it also to the converse gives the two
directions in Geuvers–Jacobs without requiring the original witness to be symmetric. -/
@[expose]
def HasImmediateBranchingTransfer (T : A → SetRel X X) (τ : A) (R : SetRel X X) : Prop :=
  ∀ x y, (x, y) ∈ R → ∀ α x', (x, x') ∈ T α →
    (α = τ ∧ (x', y) ∈ R) ∨
      ∃ y' y'', (y, y') ∈ tauStar T τ ∧ (y', y'') ∈ T α ∧ (x, y') ∈ R ∧ (x', y'') ∈ R

/-- The immediate-stutter branching transfer on a symmetric relation: a silent action may
be absorbed at the starting state, or it must be matched by a real action after silent steps. -/
@[expose]
def IsImmediateBranchingBisimulation (T : A → SetRel X X) (τ : A) (R : SetRel X X) : Prop :=
  R.IsSymm ∧ HasImmediateBranchingTransfer T τ R

/-- The trailing silent path in the real-action clause of van Glabbeek–Weijland Definition 1.4
does not change the predicate on a fixed relation. The root-membership condition for pointed
systems is separate from this transfer on their state space. -/
theorem isImmediateBranchingBisimulation_iff_with_suffix :
    IsImmediateBranchingBisimulation T τ R ↔
      R.IsSymm ∧ ∀ x y, (x, y) ∈ R → ∀ α x', (x, x') ∈ T α →
        (α = τ ∧ (x', y) ∈ R) ∨ ∃ u v w, (y, u) ∈ tauStar T τ ∧
          (u, v) ∈ T α ∧ (v, w) ∈ tauStar T τ ∧ (x, u) ∈ R ∧ (x', v) ∈ R ∧ (x', w) ∈ R := by
  constructor
  · rintro ⟨hs, h⟩
    refine ⟨hs, fun x y hxy α x' hx ↦ ?_⟩
    rcases h x y hxy α x' hx with h | ⟨u, v, hpath, hstep, hu, hv⟩
    · exact Or.inl h
    · exact Or.inr ⟨u, v, v, hpath, hstep, tauStar_refl T τ v, hu, hv, hv⟩
  · rintro ⟨hs, h⟩
    refine ⟨hs, fun x y hxy α x' hx ↦ ?_⟩
    rcases h x y hxy α x' hx with h | ⟨u, v, _, hpath, hstep, _, hu, hv, _⟩
    · exact Or.inl h
    · exact Or.inr ⟨u, v, hpath, hstep, hu, hv⟩

/-- An immediate match is also an optional-final-transition match on the very same witness. -/
theorem IsImmediateBranchingBisimulation.isBranchingBisimulation
    (hR : IsImmediateBranchingBisimulation T τ R) : IsBranchingBisimulation T τ R := by
  refine ⟨hR.1, fun x y hxy α x' hx ↦ ?_⟩
  rcases hR.2 x y hxy α x' hx with ⟨hα, h⟩ | ⟨u, v, hpath, hstep, hu, hv⟩
  · subst α
    exact ⟨y, y, tauStar_refl T τ y, mem_optStep_tau_refl T τ y, hxy, h⟩
  · exact ⟨u, v, hpath, mem_optStep_of_step τ hstep, hu, hv⟩

/-- At the greatest witness, a postponed stutter can always be replaced by an immediate one:
the two left endpoints are both equivalent to its right endpoint. -/
theorem isImmediateBranchingBisimulation_branchingBisimRel (T : A → SetRel X X) (τ : A) :
    IsImmediateBranchingBisimulation T τ (branchingBisimRel T τ) := by
  refine ⟨(isBranchingBisimulation_branchingBisimRel T τ).1, fun x y hxy α x' hx ↦ ?_⟩
  obtain ⟨u, v, hyu, huv, hxu, hxv⟩ := BranchingBisim.step hxy hx
  rcases mem_optStep_iff.mp huv with hreal | ⟨hα, heq⟩
  · exact Or.inr ⟨u, v, hyu, hreal, hxu, hxv⟩
  · subst v
    exact Or.inl ⟨hα, hxv.trans (hxu.symm.trans hxy)⟩

/-- The published greatest branching bisimilarity is precisely the greatest immediate-stutter
bisimulation, on any state space and for any set of labels. -/
theorem isGreatest_isImmediateBranchingBisimulation (T : A → SetRel X X) (τ : A) :
    IsGreatest {R : SetRel X X | IsImmediateBranchingBisimulation T τ R} (branchingBisimRel T τ) :=
  ⟨isImmediateBranchingBisimulation_branchingBisimRel T τ,
    fun _ hR ↦ hR.isBranchingBisimulation.subset_branchingBisimRel⟩

/-- Equivalence of the two state-level notions, with the two designated roots left explicit.
The reverse implication is not asserting that a given optional witness is immediate. -/
theorem branchingBisim_iff_exists_immediate {x y : X} :
    BranchingBisim T τ x y ↔ ∃ R : SetRel X X, IsImmediateBranchingBisimulation T τ R ∧
      (x, y) ∈ R :=
  ⟨fun h ↦ ⟨branchingBisimRel T τ, isImmediateBranchingBisimulation_branchingBisimRel T τ, h⟩,
    fun ⟨R, hR, hxy⟩ ↦ ⟨R, hR.isBranchingBisimulation, hxy⟩⟩

/-- A not-necessarily-symmetric witness satisfying both directional immediate transfers can
be symmetrized without losing a designated pair or changing the transition system. -/
theorem isImmediateBranchingBisimulation_symmetrize
    (h : HasImmediateBranchingTransfer T τ R) (hi : HasImmediateBranchingTransfer T τ R.inv) :
    IsImmediateBranchingBisimulation T τ (R ∪ R.inv) := by
  refine ⟨⟨fun _ _ hxy ↦ hxy.elim Or.inr Or.inl⟩, ?_⟩
  rintro x y (hxy | hxy) α x' hx
  · rcases h x y hxy α x' hx with ⟨hτ, h'⟩ | ⟨u, v, hu, hv, hxu, hxv⟩
    · exact Or.inl ⟨hτ, Or.inl h'⟩
    · exact Or.inr ⟨u, v, hu, hv, Or.inl hxu, Or.inl hxv⟩
  · rcases hi x y hxy α x' hx with ⟨hτ, h'⟩ | ⟨u, v, hu, hv, hxu, hxv⟩
    · exact Or.inl ⟨hτ, Or.inr h'⟩
    · exact Or.inr ⟨u, v, hu, hv, Or.inr hxu, Or.inr hxv⟩

/-- Geuvers–Jacobs's two-direction presentation yields the same branching bisimilarity for
the designated pair, even when its particular witness relation is not symmetric. -/
theorem branchingBisim_iff_exists_twoSided_immediate {x y : X} :
    BranchingBisim T τ x y ↔ ∃ R : SetRel X X, HasImmediateBranchingTransfer T τ R ∧
      HasImmediateBranchingTransfer T τ R.inv ∧ (x, y) ∈ R := by
  constructor
  · intro h
    obtain ⟨R, hR, hxy⟩ := branchingBisim_iff_exists_immediate.mp h
    have heq : R.inv = R := by
      ext ⟨u, v⟩
      exact ⟨fun h ↦ hR.1.symm v u h, fun h ↦ hR.1.symm u v h⟩
    exact ⟨R, hR.2, heq.symm ▸ hR.2, hxy⟩
  · rintro ⟨R, hR, hi, hxy⟩
    exact branchingBisim_iff_exists_immediate.mpr
      ⟨R ∪ R.inv, isImmediateBranchingBisimulation_symmetrize hR hi, Or.inl hxy⟩

/-- The symmetric immediate-stutter apartness rules of Geuvers–Jacobs: for a silent challenge
one must exclude the immediate reply as well as every real matching step. For a visible
challenge there is no immediate reply to exclude. -/
@[expose]
def IsImmediateBranchingApartness (T : A → SetRel X X) (τ : A) (Q : SetRel X X) : Prop :=
  Q.IsSymm ∧ ∀ x y α x', (x, x') ∈ T α → (α = τ → (x', y) ∈ Q) →
    (∀ u v, (y, u) ∈ tauStar T τ → (u, v) ∈ T α → (x, u) ∈ Q ∨ (x', v) ∈ Q) → (x, y) ∈ Q

/-- Immediate branching apartness and immediate branching bisimulation are dual on relations. -/
theorem isImmediateBranchingApartness_compl_iff (T : A → SetRel X X) (τ : A) (R : SetRel X X) :
    IsImmediateBranchingApartness T τ Rᶜ ↔ IsImmediateBranchingBisimulation T τ R := by
  constructor
  · rintro ⟨hs, hclose⟩
    refine ⟨⟨fun x y hxy ↦ by_contra fun hyx ↦ (hs.symm y x hyx) hxy⟩,
      fun x y hxy α x' hx ↦ ?_⟩
    by_cases hi : α = τ ∧ (x', y) ∈ R
    · exact Or.inl hi
    right
    by_contra hn
    apply hclose x y α x' hx (fun hα h ↦ hi ⟨hα, h⟩) _ hxy
    intro u v hyu huv
    by_cases hxu : (x, u) ∈ R
    · exact Or.inr fun hxv ↦ hn ⟨u, v, hyu, huv, hxu, hxv⟩
    · exact Or.inl hxu
  · rintro ⟨hs, hstep⟩
    refine ⟨⟨fun x y hxy hyx ↦ hxy (hs.symm y x hyx)⟩,
      fun x y α x' hx hi hall hxy ↦ ?_⟩
    rcases hstep x y hxy α x' hx with ⟨hα, h⟩ | ⟨u, v, hyu, huv, hxu, hxv⟩
    · exact hi hα h
    · exact (hall u v hyu huv).elim (fun h ↦ h hxu) (fun h ↦ h hxv)

/-- The library's least branching apartness is also the least apartness given by the
immediate-stutter rules, despite the different individual witnesses. -/
theorem isLeast_isImmediateBranchingApartness (T : A → SetRel X X) (τ : A) :
    IsLeast {Q : SetRel X X | IsImmediateBranchingApartness T τ Q} (branchingApartRel T τ) := by
  constructor
  · change IsImmediateBranchingApartness T τ (branchingApartRel T τ)
    rw [branchingApartRel_eq_compl_branchingBisimRel]
    exact (isImmediateBranchingApartness_compl_iff T τ _).mpr
      (isImmediateBranchingBisimulation_branchingBisimRel T τ)
  · rintro Q hQ ⟨x, y⟩ hxy
    by_contra hn
    have h' : IsImmediateBranchingBisimulation T τ Qᶜ :=
      (isImmediateBranchingApartness_compl_iff T τ Qᶜ).mp (by simpa using hQ)
    exact (branchingApart_iff_not_branchingBisim.mp hxy) ⟨Qᶜ, h'.isBranchingBisimulation, hn⟩

/-- The designated states are branching apart exactly when every immediate-rule apartness
witness contains them, as in the state-level clause of Geuvers–Jacobs Definition 3.6. -/
theorem branchingApart_iff_forall_immediate {x y : X} :
    BranchingApart T τ x y ↔
      ∀ Q : SetRel X X, IsImmediateBranchingApartness T τ Q → (x, y) ∈ Q :=
  ⟨fun h _ hQ ↦ (isLeast_isImmediateBranchingApartness T τ).2 hQ h,
    fun h ↦ h _ (isLeast_isImmediateBranchingApartness T τ).1⟩

/-- On a three-state silent path, some optional witnesses are not immediate. The very same
example separates the two apartness predicates by taking complements. This does not
separate any pair of states with respect to their greatest bisimilarities. -/
theorem exists_branching_witness_not_immediate :
    ∃ (T : Unit → SetRel (Option Bool) (Option Bool)) (R : SetRel (Option Bool) (Option Bool)),
      IsBranchingBisimulation T () R ∧ ¬ IsImmediateBranchingBisimulation T () R ∧
      IsBranchingApartness T () Rᶜ ∧ ¬ IsImmediateBranchingApartness T () Rᶜ := by
  let a : Option Bool := none
  let b : Option Bool := some false
  let c : Option Bool := some true
  let T : Unit → SetRel (Option Bool) (Option Bool) := fun _ ↦ {(a, b), (b, c)}
  let R : SetRel (Option Bool) (Option Bool) :=
    {p | p.1 = c ∨ p.2 = c ∨ (p.1 = a ∧ p.2 = a)}
  have hto (y : Option Bool) : (y, c) ∈ tauStar T () := by
    cases y with
    | none => exact tauStar_tail (tauStar_single (show (a, b) ∈ T () from Or.inl rfl)) (Or.inr rfl)
    | some v =>
      cases v with
      | false => exact tauStar_single (Or.inr rfl)
      | true => exact tauStar_refl T () c
  have hopt : IsBranchingBisimulation T () R := by
    refine ⟨⟨?_⟩, fun x y _ α x' _ ↦ ?_⟩
    · rintro x y (hx | hy | ⟨hx, hy⟩)
      · exact Or.inr (Or.inl hx)
      · exact Or.inl hy
      · exact Or.inr (Or.inr ⟨hy, hx⟩)
    · cases α
      exact ⟨c, c, hto y, mem_optStep_tau_refl T () c, Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩
  have hbad : ¬ IsImmediateBranchingBisimulation T () R := by
    intro hs
    have haa : (a, a) ∈ R := Or.inr (Or.inr ⟨rfl, rfl⟩)
    have hab : (a, b) ∈ T () := Or.inl rfl
    rcases hs.2 a a haa () b hab with ⟨_, h⟩ | ⟨p, q, _, hpq, hp, hq⟩
    · simp [R, a, b, c] at h
    · have hh : (p = a ∧ q = b) ∨ (p = b ∧ q = c) := by simpa [T] using hpq
      rcases hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [R, a, b, c] at hq
      · simp [R, a, b, c] at hp
  exact ⟨T, R, hopt, hbad, (isBranchingApartness_compl_iff_isBranchingBisimulation T () R).mpr hopt,
    fun h ↦ hbad ((isImmediateBranchingApartness_compl_iff T () R).mp h)⟩

end PaperLib.Logic.Bisimulation
