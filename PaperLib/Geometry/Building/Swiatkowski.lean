module

public import PaperLib.Geometry.Building.ApartmentExtension
public import PaperLib.GroupTheory.Coxeter.TitsCone
public import PaperLib.GroupTheory.GeometricGroupTheory.Biautomatic

import PaperLib.GroupTheory.Coxeter.InfiniteDihedral
import TauCeti.GroupTheory.Perm.Coxeter

/-!
# Biautomaticity of Uniform Lattices on Buildings (Świątkowski's Theorem)

Let `cs : CoxeterSystem M W` be a Coxeter system over a finite index set `B`, and let
`(C, δ)` be a nonempty Weyl-distance building of type `(W, S)` admitting a uniform building lattice
`Γ` (`cs.IsUniformBuildingLattice δ Γ`). This module formalizes Świątkowski's theorem
(`Swiatkowski_2006, Thm 6.7`): every regular, geodesic, diagram-automorphism-invariant biautomatic
language `L : Language B` for `(W, S)` transfers to a biautomatic structure on `Γ` over the finite
symmetric generating set `Σ₀ = {g : Γ | cs.chamberDist δ x₀ (g • x₀) ≤ 2 * D₀ + 1}`.

## Main declarations

* `CoxeterSystem.swiatkowskiOrbRep`, `CoxeterSystem.swiatkowskiOrbRadius`,
  `CoxeterSystem.swiatkowskiGenSet`: orbit representatives, maximum base distance `D₀`, and the
  finite symmetric generating set `Σ₀` of `Γ`.
* `CoxeterSystem.finite_swiatkowskiGenSet`,
  `CoxeterSystem.wordLength_le_of_swiatkowskiGenSet`: finiteness, symmetric generation, and
  word-length bound for `Σ₀`.
* `CoxeterSystem.swiatkowskiWordFSA`: the finite word-labeled finite state automaton `M_Γ` tracking
  `(d_DFA, orb_q, θ_cur, done)` over `Σ₀`.
* `CoxeterSystem.isBiautomaticStructure_swiatkowski`,
  `CoxeterSystem.isBiautomatic_of_isUniformBuildingLattice_of_diagramAut_invariant`:
  Świątkowski's biautomaticity transfer theorem for uniform building lattices.
* `CoxeterSystem.swiatkowski_rankOneThickDist_witness`,
  `CoxeterSystem.swiatkowski_infiniteDihedral_witness`: thick finite and infinite thin non-vacuity
  witnesses.

## References

* Damian Osajda, Piotr Przytycki, *Coxeter groups are biautomatic*, arXiv:2206.07804 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

namespace CoxeterSystem

section SwiatkowskiSetup

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {C : Type*}

/-- The symmetric subset `{g : Γ | cs.chamberDist δ x₀ (g • x₀) ≤ 2 * D₀ + 1}` of `Γ` used as
the generating set in Świątkowski's biautomaticity theorem. -/
def swiatkowskiGenSet (δ : C → C → W) (Γ : Type*) [Group Γ] [MulAction Γ C]
    (x₀ : C) (D₀ : ℕ) : Set Γ :=
  {g : Γ | cs.chamberDist δ x₀ (g • x₀) ≤ 2 * D₀ + 1}

/-- Definitional unfolding of `CoxeterSystem.swiatkowskiGenSet`. -/
theorem swiatkowskiGenSet_def (δ : C → C → W) (Γ : Type*) [Group Γ] [MulAction Γ C]
    (x₀ : C) (D₀ : ℕ) :
    cs.swiatkowskiGenSet δ Γ x₀ D₀ =
      {g : Γ | cs.chamberDist δ x₀ (g • x₀) ≤ 2 * D₀ + 1} := (rfl)

/-- Membership characterization of `CoxeterSystem.swiatkowskiGenSet`. -/
@[simp, grind =]
theorem mem_swiatkowskiGenSet {δ : C → C → W} {Γ : Type*} [Group Γ] [MulAction Γ C]
    {x₀ : C} {D₀ : ℕ} {g : Γ} :
    g ∈ cs.swiatkowskiGenSet δ Γ x₀ D₀ ↔ cs.chamberDist δ x₀ (g • x₀) ≤ 2 * D₀ + 1 := Iff.rfl

/-- Chosen orbit representative in each `Γ`-orbit of `C`, fixing `x₀` for its own orbit. -/
noncomputable def swiatkowskiOrbRep (Γ : Type*) [Group Γ] (C : Type*) [MulAction Γ C]
    (x₀ : C) (q : MulAction.orbitRel.Quotient Γ C) : C := by
  classical
  exact if q = Quotient.mk (MulAction.orbitRel Γ C) x₀ then x₀
    else (Quotient.exists_rep q).choose

/-- Orbit-membership property of `CoxeterSystem.swiatkowskiOrbRep`. -/
theorem mk_swiatkowskiOrbRep (Γ : Type*) [Group Γ] (C : Type*) [MulAction Γ C]
    (x₀ : C) (q : MulAction.orbitRel.Quotient Γ C) :
    Quotient.mk (MulAction.orbitRel Γ C) (swiatkowskiOrbRep Γ C x₀ q) = q := by
  classical
  dsimp only [swiatkowskiOrbRep]
  split_ifs with h
  · exact h.symm
  · exact (Quotient.exists_rep q).choose_spec

/-- At the orbit of the base chamber `x₀`, `swiatkowskiOrbRep` equals `x₀`. -/
@[simp]
theorem swiatkowskiOrbRep_self (Γ : Type*) [Group Γ] (C : Type*) [MulAction Γ C] (x₀ : C) :
    swiatkowskiOrbRep Γ C x₀ (Quotient.mk (MulAction.orbitRel Γ C) x₀) = x₀ := by
  classical
  simp [swiatkowskiOrbRep]

/-- Maximum chamber distance from `x₀` to the chosen orbit representatives `swiatkowskiOrbRep`
under a cocompact action. -/
noncomputable def swiatkowskiOrbRadius {Γ : Type*} [Group Γ] (C : Type*) [MulAction Γ C]
    (δ : C → C → W) (x₀ : C) [Finite (MulAction.orbitRel.Quotient Γ C)] : ℕ := by
  let _ : Fintype (MulAction.orbitRel.Quotient Γ C) :=
    Fintype.ofFinite (MulAction.orbitRel.Quotient Γ C)
  exact Finset.univ.sup fun q : MulAction.orbitRel.Quotient Γ C ↦
    cs.chamberDist δ x₀ (swiatkowskiOrbRep Γ C x₀ q)

/-- Every orbit representative lies within `cs.swiatkowskiOrbRadius` of `x₀`. -/
theorem chamberDist_swiatkowskiOrbRep_le {Γ : Type*} [Group Γ] {C : Type*} [MulAction Γ C]
    (δ : C → C → W) (x₀ : C) [Finite (MulAction.orbitRel.Quotient Γ C)]
    (q : MulAction.orbitRel.Quotient Γ C) :
    cs.chamberDist δ x₀ (swiatkowskiOrbRep Γ C x₀ q) ≤
      cs.swiatkowskiOrbRadius (Γ := Γ) C δ x₀ := by
  let _ : Fintype (MulAction.orbitRel.Quotient Γ C) :=
    Fintype.ofFinite (MulAction.orbitRel.Quotient Γ C)
  exact Finset.le_sup (f := fun r ↦ cs.chamberDist δ x₀ (swiatkowskiOrbRep Γ C x₀ r))
    (Finset.mem_univ q)

/-- The generating set `cs.swiatkowskiGenSet` is finite for any uniform building lattice of finite
rank `B`. -/
theorem finite_swiatkowskiGenSet {δ : C → C → W} [cs.IsWeylBuilding δ] [Finite B]
    {Γ : Type*} [Group Γ] [MulAction Γ C] (hΓ : cs.IsUniformBuildingLattice δ Γ)
    (x₀ : C) (D₀ : ℕ) : (cs.swiatkowskiGenSet δ Γ x₀ D₀).Finite := by
  classical
  let Ball : Set C := {y : C | cs.chamberDist δ x₀ y ≤ 2 * D₀ + 1}
  have hBall : Ball.Finite := hΓ.finite_chamberBall x₀ (2 * D₀ + 1)
  have hsub : cs.swiatkowskiGenSet δ Γ x₀ D₀ ⊆
      ⋃ y ∈ Ball, {g : Γ | g • x₀ = y} := fun g hg ↦
    Set.mem_iUnion₂.mpr ⟨g • x₀, hg, rfl⟩
  refine (hBall.biUnion fun y _ ↦ ?_).subset hsub
  by_cases hne : ({g : Γ | g • x₀ = y} : Set Γ).Nonempty
  · obtain ⟨g₀, hg₀⟩ := hne
    have heq : {g : Γ | g • x₀ = y} = (fun h : Γ ↦ g₀ * h) '' {h : Γ | h • x₀ = x₀} := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · intro hg
        refine ⟨g₀⁻¹ * g, ?_, by simp⟩
        rw [mul_smul, hg, ← hg₀, inv_smul_smul]
      · rintro ⟨h, hh, rfl⟩
        rw [mul_smul, hh, hg₀]
    rw [heq]
    exact (hΓ.finite_stabilizer x₀).image _
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    exact Set.finite_empty

/-- Any chamber stabilizer element belongs to `cs.swiatkowskiGenSet`. -/
theorem mem_swiatkowskiGenSet_of_smul_eq {δ : C → C → W} [cs.IsWeylBuilding δ]
    {Γ : Type*} [Group Γ] [MulAction Γ C] {x₀ : C} (D₀ : ℕ) {h : Γ} (hh : h • x₀ = x₀) :
    h ∈ cs.swiatkowskiGenSet δ Γ x₀ D₀ := by
  rw [mem_swiatkowskiGenSet, hh, cs.chamberDist_self]
  omega

private lemma factor_gallery_of_isStrictGalleryChain {δ : C → C → W} [cs.IsWeylBuilding δ]
    {Γ : Type*} [Group Γ] [MulAction Γ C] (hΓ : cs.IsUniformBuildingLattice δ Γ)
    (x₀ : C) (γ : Γ) {ω : List B} {p : List C}
    (hp : cs.IsStrictGalleryChain δ ω x₀ (γ • x₀) p) :
    let _ : Finite (MulAction.orbitRel.Quotient Γ C) := (cs.isUniformBuildingLattice_iff.mp hΓ).2.1
    let D₀ := cs.swiatkowskiOrbRadius (Γ := Γ) C δ x₀
    let genSet := cs.swiatkowskiGenSet δ Γ x₀ D₀
    ∃ gs : List Γ, gs.length = ω.length ∧ (∀ g ∈ gs, g ∈ genSet) ∧ gs.prod • x₀ = γ • x₀ ∧
      ∀ k : ℕ, cs.chamberDist δ ((gs.take k).prod • x₀) (p.getD k (γ • x₀)) ≤ D₀ := by
  let _ : Finite (MulAction.orbitRel.Quotient Γ C) := (cs.isUniformBuildingLattice_iff.mp hΓ).2.1
  let D₀ := cs.swiatkowskiOrbRadius (Γ := Γ) C δ x₀
  let genSet := cs.swiatkowskiGenSet δ Γ x₀ D₀
  let orbOf : C → MulAction.orbitRel.Quotient Γ C := Quotient.mk (MulAction.orbitRel Γ C)
  have hrep : ∀ c : C, ∃ g : Γ, g • swiatkowskiOrbRep Γ C x₀ (orbOf c) = c := fun c ↦ by
    have hrel : (MulAction.orbitRel Γ C) c (swiatkowskiOrbRep Γ C x₀ (orbOf c)) :=
      Quotient.exact (mk_swiatkowskiOrbRep Γ C x₀ (orbOf c)).symm
    exact hrel
  have hp_len : p.length = ω.length + 1 := by
    have haux : ∀ (ω₀ : List B) (c₀ : C) (p₀ : List C),
        cs.IsStrictGalleryChain δ ω₀ c₀ (γ • x₀) p₀ → p₀.length = ω₀.length + 1 := by
      intro ω₀
      induction ω₀ with
      | nil =>
        intro c₀ p₀ hp₀
        rcases (cs.isStrictGalleryChain_nil _ _ _ _).mp hp₀ with ⟨rfl, -⟩
        rfl
      | cons i ω ih =>
        intro c₀ p₀ hp₀
        rcases (cs.isStrictGalleryChain_cons _ _ _ _ _ _).mp hp₀ with ⟨z, q, rfl, -, hq⟩
        simp [ih z q hq]
    exact haux ω x₀ p hp
  have hp_head : p.getD 0 (γ • x₀) = x₀ := by
    cases ω with
    | nil =>
      rcases (cs.isStrictGalleryChain_nil _ _ _ _).mp hp with ⟨rfl, h⟩
      rw [List.getD_cons_zero]
    | cons i ω =>
      rcases (cs.isStrictGalleryChain_cons _ _ _ _ _ _).mp hp with ⟨z, q, rfl, -, -⟩; rfl
  have hp_last : p.getD ω.length (γ • x₀) = γ • x₀ := by
    have haux : ∀ (ω₀ : List B) (c₀ : C) (p₀ : List C),
        cs.IsStrictGalleryChain δ ω₀ c₀ (γ • x₀) p₀ → p₀.getD ω₀.length (γ • x₀) = γ • x₀ := by
      intro ω₀
      induction ω₀ with
      | nil =>
        intro c₀ p₀ hp₀
        rcases (cs.isStrictGalleryChain_nil _ _ _ _).mp hp₀ with ⟨rfl, h⟩
        simp only [List.length_nil, List.getD_cons_zero, h]
      | cons i ω ih =>
        intro c₀ p₀ hp₀
        rcases (cs.isStrictGalleryChain_cons _ _ _ _ _ _).mp hp₀ with ⟨z, q, rfl, -, hq⟩
        simpa using ih z q hq
    exact haux ω x₀ p hp
  have hp_adj : ∀ k (hk : k < ω.length),
      cs.chamberDist δ (p.getD k (γ • x₀)) (p.getD (k + 1) (γ • x₀)) = 1 := by
    have haux : ∀ (ω₀ : List B) (c₀ : C) (p₀ : List C),
        cs.IsStrictGalleryChain δ ω₀ c₀ (γ • x₀) p₀ →
        ∀ k (hk : k < ω₀.length),
          cs.chamberDist δ (p₀.getD k (γ • x₀)) (p₀.getD (k + 1) (γ • x₀)) = 1 := by
      intro ω₀
      induction ω₀ with
      | nil => intro c₀ p₀ _ k hk; simp at hk
      | cons i ω ih =>
        intro c₀ p₀ hp₀ k hk
        rcases (cs.isStrictGalleryChain_cons _ _ _ _ _ _).mp hp₀ with ⟨z, q, rfl, hxz, hq⟩
        cases k with
        | zero =>
          have hq0 : q.getD 0 (γ • x₀) = z := by
            cases ω with
            | nil => rcases (cs.isStrictGalleryChain_nil _ _ _ _).mp hq with ⟨rfl, rfl⟩; rfl
            | cons j ω' =>
              rcases (cs.isStrictGalleryChain_cons _ _ _ _ _ _).mp hq with ⟨_, _, rfl, -, -⟩; rfl
          simp only [List.getD_cons_zero, List.getD_cons_succ]
          rw [hq0, cs.chamberDist_def, cs.simpleAdj_iff.mp hxz, cs.length_simple]
        | succ k =>
          simpa using ih z q hq k (by simpa using hk)
    exact haux ω x₀ p hp
  let seq : ℕ → Γ := fun k ↦
    if k = 0 then 1
    else if k = ω.length then γ
    else (hrep (p.getD k (γ • x₀))).choose
  have hseq_smul : ∀ k : ℕ, k ≤ ω.length →
      seq k • swiatkowskiOrbRep Γ C x₀ (orbOf (p.getD k (γ • x₀))) = p.getD k (γ • x₀) := by
    intro k hk
    dsimp only [seq]
    split_ifs with h0 hlen
    · subst h0; rw [hp_head]; simp [orbOf]
    · subst hlen; rw [hp_last]; simp [orbOf]
    · exact (hrep (p.getD k (γ • x₀))).choose_spec
  let gs : List Γ := (List.range ω.length).map fun k ↦ (seq k)⁻¹ * seq (k + 1)
  have hgs_len : gs.length = ω.length := by simp [gs]
  have hprod_take : ∀ k : ℕ, k ≤ ω.length → (gs.take k).prod = seq k := by
    intro k hk
    induction k with
    | zero => simp [seq]
    | succ k ih =>
      have hk' : k ≤ ω.length := by omega
      have hklt : k < gs.length := by rw [hgs_len]; omega
      rw [List.take_succ_eq_append_getElem hklt, List.prod_append, List.prod_singleton, ih hk']
      have hget : gs[k]'hklt = (seq k)⁻¹ * seq (k + 1) := by simp [gs]
      rw [hget, mul_inv_cancel_left]
  have hact := (cs.isUniformBuildingLattice_iff.mp hΓ).1
  refine ⟨gs, hgs_len, fun g hg ↦ ?_, ?_, fun k ↦ ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
    rw [List.mem_range] at hk
    rw [mem_swiatkowskiGenSet]
    have h1 := cs.chamberDist_triangle δ ((seq k) • x₀) (p.getD k (γ • x₀))
      ((seq (k + 1)) • x₀)
    have h2 := cs.chamberDist_triangle δ (p.getD k (γ • x₀)) (p.getD (k + 1) (γ • x₀))
      ((seq (k + 1)) • x₀)
    have ha : cs.chamberDist δ (seq k • x₀) (p.getD k (γ • x₀)) ≤ D₀ := by
      have h := (hact (seq k)).chamberDist_eq x₀ (swiatkowskiOrbRep Γ C x₀
        (orbOf (p.getD k (γ • x₀))))
      simp only [MulAction.toPerm_apply] at h
      rw [← hseq_smul k (by omega), h]
      exact cs.chamberDist_swiatkowskiOrbRep_le (Γ := Γ) δ x₀ _
    have hb : cs.chamberDist δ (p.getD (k + 1) (γ • x₀)) (seq (k + 1) • x₀) ≤ D₀ := by
      have h := (hact (seq (k + 1))).chamberDist_eq
        (swiatkowskiOrbRep Γ C x₀ (orbOf (p.getD (k + 1) (γ • x₀)))) x₀
      simp only [MulAction.toPerm_apply] at h
      rw [← hseq_smul (k + 1) (by omega), h, cs.chamberDist_comm]
      exact cs.chamberDist_swiatkowskiOrbRep_le (Γ := Γ) δ x₀ _
    have hc : cs.chamberDist δ (p.getD k (γ • x₀)) (p.getD (k + 1) (γ • x₀)) = 1 :=
      hp_adj k hk
    have hinv : cs.chamberDist δ x₀ (((seq k)⁻¹ * seq (k + 1)) • x₀) =
        cs.chamberDist δ (seq k • x₀) (seq (k + 1) • x₀) := by
      have h := (hact (seq k)).chamberDist_eq x₀ (((seq k)⁻¹ * seq (k + 1)) • x₀)
      simp only [MulAction.toPerm_apply, ← mul_smul] at h
      rw [← h]
      simp
    rw [hinv]
    omega
  · have htake_all : gs.take ω.length = gs := List.take_of_length_le (le_of_eq hgs_len)
    have hfull : gs.prod = seq ω.length := by
      rw [← htake_all]
      exact hprod_take ω.length le_rfl
    rw [hfull]
    by_cases h0 : ω.length = 0
    · simp only [seq, h0, ↓reduceIte, one_smul]
      exact hp_head.symm.trans ((congrArg (fun k ↦ p.getD k (γ • x₀)) h0.symm).trans hp_last)
    · simp [seq, h0]
  · by_cases hk : k ≤ ω.length
    · have h := (hact (seq k)).chamberDist_eq x₀
        (swiatkowskiOrbRep Γ C x₀ (orbOf (p.getD k (γ • x₀))))
      simp only [MulAction.toPerm_apply] at h
      rw [hprod_take k hk, ← hseq_smul k hk, h]
      exact cs.chamberDist_swiatkowskiOrbRep_le (Γ := Γ) δ x₀ _
    · have hge : gs.length ≤ k := by omega
      rw [List.take_of_length_le hge]
      have htake_all : gs.take ω.length = gs := List.take_of_length_le (le_of_eq hgs_len)
      have hfull : gs.prod = seq ω.length := by
        rw [← htake_all]
        exact hprod_take ω.length le_rfl
      rw [hfull]
      have hget : p.getD k (γ • x₀) = γ • x₀ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
      have heq_γ : seq ω.length • x₀ = γ • x₀ := by
        by_cases h0 : ω.length = 0
        · simp only [seq, h0, ↓reduceIte, one_smul]
          exact hp_head.symm.trans ((congrArg (fun k ↦ p.getD k (γ • x₀)) h0.symm).trans hp_last)
        · simp [seq, h0]
      rw [hget, heq_γ, cs.chamberDist_self]
      exact Nat.zero_le D₀

/-- Generation and word-length bound for `cs.swiatkowskiGenSet`:
`cs.swiatkowskiGenSet δ Γ x₀ D₀` is a symmetric generating set of `Γ` satisfying
`Group.wordLength genSet γ ≤ cs.chamberDist δ x₀ (γ • x₀) + 1`. -/
theorem wordLength_le_of_swiatkowskiGenSet {δ : C → C → W} [cs.IsWeylBuilding δ]
    {Γ : Type*} [Group Γ] [MulAction Γ C] (hΓ : cs.IsUniformBuildingLattice δ Γ)
    (x₀ : C) (γ : Γ) :
    let _ : Finite (MulAction.orbitRel.Quotient Γ C) := (cs.isUniformBuildingLattice_iff.mp hΓ).2.1
    let D₀ := cs.swiatkowskiOrbRadius (Γ := Γ) C δ x₀
    let genSet := cs.swiatkowskiGenSet δ Γ x₀ D₀
    Group.IsSymmetricGeneratingSet genSet ∧
      Group.wordLength genSet γ ≤ cs.chamberDist δ x₀ (γ • x₀) + 1 := by
  let _ : Finite (MulAction.orbitRel.Quotient Γ C) := (cs.isUniformBuildingLattice_iff.mp hΓ).2.1
  let D₀ := cs.swiatkowskiOrbRadius (Γ := Γ) C δ x₀
  let genSet := cs.swiatkowskiGenSet δ Γ x₀ D₀
  have hsymm_set : ∀ g ∈ genSet, g⁻¹ ∈ genSet := fun g hg ↦ by
    rw [mem_swiatkowskiGenSet] at hg ⊢
    have h := ((cs.isUniformBuildingLattice_iff.mp hΓ).1 g).chamberDist_eq (g⁻¹ • x₀) x₀
    simp only [MulAction.toPerm_apply, smul_inv_smul] at h
    rw [cs.chamberDist_comm, ← h]
    exact hg
  have hinv_eq : genSet⁻¹ = genSet := Set.ext fun g ↦
    ⟨fun hg ↦ inv_inv g ▸ hsymm_set g⁻¹ hg, fun hg ↦ hsymm_set g hg⟩
  have hword_fac : ∀ γ₀ : Γ, ∃ gs : List Γ, gs.length = cs.chamberDist δ x₀ (γ₀ • x₀) ∧
      (∀ g ∈ gs, g ∈ genSet) ∧ gs.prod • x₀ = γ₀ • x₀ := fun γ₀ ↦ by
    obtain ⟨ω, hω, hprod⟩ := cs.exists_isReduced (δ x₀ (γ₀ • x₀))
    obtain ⟨p, hp⟩ := cs.exists_strictGalleryChain_of_isReduced hω hprod.symm
    obtain ⟨gs, hglen, hgs_mem, hgs_smul, -⟩ :=
      cs.factor_gallery_of_isStrictGalleryChain hΓ x₀ γ₀ hp
    exact ⟨gs, hglen.trans (by rw [cs.chamberDist_def, hprod, hω.eq]), hgs_mem, hgs_smul⟩
  have hgen : Subgroup.closure genSet = ⊤ := by
    rw [eq_top_iff]
    intro γ₀ _
    obtain ⟨gs, -, hgs_mem, hgs_smul⟩ := hword_fac γ₀
    set h := gs.prod⁻¹ * γ₀
    have hh : h • x₀ = x₀ := by
      rw [show h = gs.prod⁻¹ * γ₀ from rfl, mul_smul, ← hgs_smul, inv_smul_smul]
    have hhGen : h ∈ genSet := cs.mem_swiatkowskiGenSet_of_smul_eq D₀ hh
    have hgs_cl : gs.prod ∈ Subgroup.closure genSet :=
      Subgroup.list_prod_mem _ fun g hg ↦ Subgroup.subset_closure (hgs_mem g hg)
    have heq : gs.prod * h = γ₀ := by simp [h]
    rw [← heq]
    exact mul_mem hgs_cl (Subgroup.subset_closure hhGen)
  have hsymmGen : Group.IsSymmetricGeneratingSet genSet :=
    Group.isSymmetricGeneratingSet_iff.mpr ⟨hinv_eq, hgen⟩
  refine ⟨hsymmGen, ?_⟩
  obtain ⟨gs, hglen, hgs_mem, hgs_smul⟩ := hword_fac γ
  set h := gs.prod⁻¹ * γ
  have hh : h • x₀ = x₀ := by
    rw [show h = gs.prod⁻¹ * γ from rfl, mul_smul, ← hgs_smul, inv_smul_smul]
  have hhGen : h ∈ genSet := cs.mem_swiatkowskiGenSet_of_smul_eq D₀ hh
  have hword : Monoid.IsWordOver genSet (gs ++ [h]) γ := by
    refine ⟨fun a ha ↦ ?_, by simp [h]⟩
    rcases List.mem_append.mp ha with ha | ha
    · exact hgs_mem a ha
    · rw [List.mem_singleton.mp ha]
      exact hhGen
  have hle := Group.wordLength_eq_setWordLength_of_symm hinv_eq γ ▸
    Monoid.setWordLength_le_length hword
  simpa [hglen] using hle

end SwiatkowskiSetup

/-! ### 2. Świątkowski's WordFSA and Biautomaticity Transfer Theorem -/

section SwiatkowskiTheorem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {C : Type*}

/-- State space of Świątkowski's word-labeled finite state automaton tracking DFA state,
orbit class, accumulated diagram automorphism, and terminal stabilizer flag. -/
abbrev SwiatkowskiState (σ_L : Type*) (Q : Type*) (B : Type*) :=
  σ_L × Q × Equiv.Perm B × Bool

/-- Explicit `Language.WordFSA` realizing Świątkowski's lifted language over the finite generating
set `genSet = cs.swiatkowskiGenSet δ Γ x₀ D₀`. -/
noncomputable def swiatkowskiWordFSA {δ : C → C → W}
    {Γ : Type*} [Group Γ] [MulAction Γ C] (hΓ : cs.IsUniformBuildingLattice δ Γ)
    (x₀ : C) {σ_L : Type*} (D_L : DFA B σ_L) :
    let _ : Finite (MulAction.orbitRel.Quotient Γ C) := (cs.isUniformBuildingLattice_iff.mp hΓ).2.1
    let D₀ := cs.swiatkowskiOrbRadius (Γ := Γ) C δ x₀
    let genSet := cs.swiatkowskiGenSet δ Γ x₀ D₀
    Language.WordFSA genSet (SwiatkowskiState σ_L (MulAction.orbitRel.Quotient Γ C) B) :=
  let _ : Finite (MulAction.orbitRel.Quotient Γ C) := (cs.isUniformBuildingLattice_iff.mp hΓ).2.1
  let D₀ := cs.swiatkowskiOrbRadius (Γ := Γ) C δ x₀
  let genSet := cs.swiatkowskiGenSet δ Γ x₀ D₀
  let q₀ : MulAction.orbitRel.Quotient Γ C := Quotient.mk (MulAction.orbitRel Γ C) x₀
  { edgeLabel := fun s s' ↦
      {u : List genSet | ∃ g : genSet, u = [g] ∧
        ((s.2.2.2 = false ∧ s'.2.2.2 = false ∧
          s'.2.2.1 = (((cs.isUniformBuildingLattice_iff.mp hΓ).1 g.val).diagramEquiv).trans
              s.2.2.1 ∧
          ∃ j : B,
            δ (swiatkowskiOrbRep Γ C x₀ s.2.1) (g.val • swiatkowskiOrbRep Γ C x₀ s'.2.1) =
              cs.simple j ∧
            s'.1 = D_L.step s.1 (s.2.2.1 j)) ∨
        (s.2.2.2 = false ∧ s'.2.2.2 = true ∧
          s.2.1 = q₀ ∧ s'.2.1 = q₀ ∧
          s.1 ∈ D_L.accept ∧ s'.1 = s.1 ∧ s'.2.2.1 = s.2.2.1 ∧
          g.val • x₀ = x₀))}
    start := (D_L.start, q₀, Equiv.refl B, false)
    accept := {s | s.1 ∈ D_L.accept ∧ s.2.1 = q₀ ∧ s.2.2.2 = true} }

private lemma diagramEquiv_mul {δ : C → C → W} [cs.IsWeylBuilding δ] [Nonempty C]
    {Γ : Type*} [Group Γ] [MulAction Γ C] (hΓ : cs.IsUniformBuildingLattice δ Γ) (g₁ g₂ : Γ) :
    ((cs.isUniformBuildingLattice_iff.mp hΓ).1 (g₁ * g₂)).diagramEquiv =
      ((cs.isUniformBuildingLattice_iff.mp hΓ).1 g₂).diagramEquiv.trans
        ((cs.isUniformBuildingLattice_iff.mp hΓ).1 g₁).diagramEquiv := by
  have hact := (cs.isUniformBuildingLattice_iff.mp hΓ).1
  refine IsBuildingAut.unique_diagramAut (cs := cs) (δ := δ) (hact (g₁ * g₂)).map_dist
    (hθ₂ := (hact g₂).isDiagramAutomorphism_diagramEquiv.trans
      (hact g₁).isDiagramAutomorphism_diagramEquiv) fun x y ↦ ?_
  have h1 := (hact g₁).map_dist (g₂ • x) (g₂ • y)
  have h2 := (hact g₂).map_dist x y
  simp only [MulAction.toPerm_apply] at h1 h2 ⊢
  rw [mul_smul, mul_smul, h1, h2]
  exact cs.diagramAut_apply_diagramAut _ _ _ _ _ (δ x y)

private lemma diagramEquiv_one {δ : C → C → W} [cs.IsWeylBuilding δ] [Nonempty C]
    {Γ : Type*} [Group Γ] [MulAction Γ C] (hΓ : cs.IsUniformBuildingLattice δ Γ) :
    ((cs.isUniformBuildingLattice_iff.mp hΓ).1 (1 : Γ)).diagramEquiv = Equiv.refl B :=
  IsBuildingAut.unique_diagramAut (cs := cs) (δ := δ)
    ((cs.isUniformBuildingLattice_iff.mp hΓ).1 (1 : Γ)).map_dist
    (hθ₂ := M.isDiagramAutomorphism_refl) fun x y ↦ by simp

private lemma acceptsFrom_swiatkowskiWordFSA_false {δ : C → C → W} [cs.IsWeylBuilding δ]
    [Nonempty C] {Γ : Type*} [Group Γ] [MulAction Γ C] (hΓ : cs.IsUniformBuildingLattice δ Γ)
    (x₀ : C) {σ_L : Type*} (D_L : DFA B σ_L) :
    let _ : Finite (MulAction.orbitRel.Quotient Γ C) := (cs.isUniformBuildingLattice_iff.mp hΓ).2.1
    let D₀ := cs.swiatkowskiOrbRadius (Γ := Γ) C δ x₀
    ∀ {w : List (cs.swiatkowskiGenSet δ Γ x₀ D₀)}
      {s₁ s₂ : SwiatkowskiState σ_L (MulAction.orbitRel.Quotient Γ C) B},
      s₁.2.2.2 = false → s₂.2.2.2 = false →
      (cs.swiatkowskiWordFSA hΓ x₀ D_L).AcceptsFrom s₁ s₂ w →
      ∀ (γ₁ : Γ), s₁.2.2.1 = ((cs.isUniformBuildingLattice_iff.mp hΓ).1 γ₁).diagramEquiv →
      ∃ (v : List B) (p : List C),
        v.length = w.length ∧
        s₂.1 = D_L.evalFrom s₁.1 v ∧
        s₂.2.2.1 =
          ((cs.isUniformBuildingLattice_iff.mp hΓ).1 (γ₁ * (w.map Subtype.val).prod)).diagramEquiv ∧
        cs.IsStrictGalleryChain δ v (γ₁ • swiatkowskiOrbRep Γ C x₀ s₁.2.1)
          ((γ₁ * (w.map Subtype.val).prod) • swiatkowskiOrbRep Γ C x₀ s₂.2.1) p ∧
        ∀ k : ℕ, k ≤ w.length →
          cs.chamberDist δ ((γ₁ * ((w.take k).map Subtype.val).prod) • x₀)
            (p.getD k ((γ₁ * (w.map Subtype.val).prod) • swiatkowskiOrbRep Γ C x₀ s₂.2.1)) ≤
            D₀ := by
  have hact := (cs.isUniformBuildingLattice_iff.mp hΓ).1
  intro _ D₀ w s₁ s₂ hs₁ hs₂ hacc
  induction hacc with
  | nil a =>
    intro γ₁ hθ₁
    refine ⟨[], [γ₁ • swiatkowskiOrbRep Γ C x₀ a.2.1], rfl, rfl, by simpa using hθ₁,
      (cs.isStrictGalleryChain_nil _ _ _ _).mpr ⟨rfl, by simp⟩, fun k hk ↦ ?_⟩
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    have h := (hact γ₁).chamberDist_eq x₀ (swiatkowskiOrbRep Γ C x₀ a.2.1)
    simp only [MulAction.toPerm_apply] at h
    simpa [h] using cs.chamberDist_swiatkowskiOrbRep_le (Γ := Γ) δ x₀ a.2.1
  | @cons a b c u v hu hv ih =>
    intro γ₁ hθ₁
    rcases hu with ⟨g, rfl, hstep | hterm⟩
    · have hb_false : b.2.2.2 = false := hstep.2.1
      have hθb : b.2.2.1 = (hact (γ₁ * g.val)).diagramEquiv := by
        rw [hstep.2.2.1, hθ₁, cs.diagramEquiv_mul hΓ γ₁ g.val]
      obtain ⟨j, hdist_step, hd_step⟩ := hstep.2.2.2
      obtain ⟨v', p', hvlen, heval', hθc, hp', hbound'⟩ := ih hb_false hs₂ (γ₁ * g.val) hθb
      refine ⟨a.2.2.1 j :: v', (γ₁ • swiatkowskiOrbRep Γ C x₀ a.2.1) :: p',
        by simp [hvlen], ?_, ?_, ?_, fun k hk ↦ ?_⟩
      · simp [DFA.evalFrom_cons, ← hd_step, heval']
      · simpa [mul_assoc] using hθc
      · refine (cs.isStrictGalleryChain_cons _ _ _ _ _ _).mpr
          ⟨(γ₁ * g.val) • swiatkowskiOrbRep Γ C x₀ b.2.1, p', rfl, ?_, ?_⟩
        · have hmap := (hact γ₁).map_dist (swiatkowskiOrbRep Γ C x₀ a.2.1)
            (g.val • swiatkowskiOrbRep Γ C x₀ b.2.1)
          simp only [MulAction.toPerm_apply] at hmap
          rw [cs.simpleAdj_iff, mul_smul, hmap, hdist_step, cs.diagramAut_simple, hθ₁]
        · simpa [mul_assoc] using hp'
      · cases k with
        | zero =>
          have h := (hact γ₁).chamberDist_eq x₀ (swiatkowskiOrbRep Γ C x₀ a.2.1)
          simp only [MulAction.toPerm_apply] at h
          simpa [h] using cs.chamberDist_swiatkowskiOrbRep_le (Γ := Γ) δ x₀ a.2.1
        | succ k =>
          have hk' : k ≤ v.length := by simpa using hk
          have hbk := hbound' k hk'
          simpa [List.take_succ_cons, mul_assoc] using hbk
    · exfalso
      have hb_true : b.2.2.2 = true := hterm.2.1
      have hnot_true : ∀ {s t : SwiatkowskiState σ_L (MulAction.orbitRel.Quotient Γ C) B}
          {x : List _}, (cs.swiatkowskiWordFSA hΓ x₀ D_L).AcceptsFrom s t x →
          s.2.2.2 = true → t.2.2.2 = true := by
        intro s t x hx hs_true
        induction hx with
        | nil _ => exact hs_true
        | cons hxy _ _ =>
          rcases hxy with ⟨_, _, h1 | h2⟩
          · exact absurd hs_true (by simp [h1.1])
          · exact absurd hs_true (by simp [h2.1])
      have hc_true := hnot_true hv hb_true
      rw [hs₂] at hc_true
      exact Bool.false_ne_true hc_true

private lemma acceptsFrom_swiatkowskiWordFSA_true {δ : C → C → W}
    {Γ : Type*} [Group Γ] [MulAction Γ C] (hΓ : cs.IsUniformBuildingLattice δ Γ)
    (x₀ : C) {σ_L : Type*} (D_L : DFA B σ_L) :
    let _ : Finite (MulAction.orbitRel.Quotient Γ C) := (cs.isUniformBuildingLattice_iff.mp hΓ).2.1
    let D₀ := cs.swiatkowskiOrbRadius (Γ := Γ) C δ x₀
    ∀ {w : List (cs.swiatkowskiGenSet δ Γ x₀ D₀)}
      {s₁ s₂ : SwiatkowskiState σ_L (MulAction.orbitRel.Quotient Γ C) B},
      s₁.2.2.2 = false → s₂.2.2.2 = true →
      (cs.swiatkowskiWordFSA hΓ x₀ D_L).AcceptsFrom s₁ s₂ w →
      ∃ (gs : List (cs.swiatkowskiGenSet δ Γ x₀ D₀))
        (h : cs.swiatkowskiGenSet δ Γ x₀ D₀)
        (s_mid : SwiatkowskiState σ_L (MulAction.orbitRel.Quotient Γ C) B),
        w = gs ++ [h] ∧ s_mid.2.2.2 = false ∧ s_mid.1 = s₂.1 ∧
        s_mid.2.1 = Quotient.mk (MulAction.orbitRel Γ C) x₀ ∧
        s_mid.1 ∈ D_L.accept ∧ h.val • x₀ = x₀ ∧ s₂.2.1 = s_mid.2.1 ∧
        (cs.swiatkowskiWordFSA hΓ x₀ D_L).AcceptsFrom s₁ s_mid gs := by
  intro _ D₀ w s₁ s₂ hs₁ hs₂ hacc
  induction hacc with
  | nil a => exact absurd hs₂ (by simp [hs₁])
  | @cons a b c u v hu hv ih =>
    rcases hu with ⟨g, rfl, hstep | hterm⟩
    · obtain ⟨gs, h, s_mid, rfl, hmid_f, hmid1, hmid2, hacc_mid, hh, hc2, hgs⟩ :=
        ih hstep.2.1 hs₂
      refine ⟨g :: gs, h, s_mid, rfl, hmid_f, hmid1, hmid2, hacc_mid, hh, hc2, ?_⟩
      exact Language.WordFSA.AcceptsFrom.cons
        (show [g] ∈ (cs.swiatkowskiWordFSA hΓ x₀ D_L).edgeLabel a b from ⟨g, rfl, Or.inl hstep⟩)
        hgs
    · have hb_true : b.2.2.2 = true := hterm.2.1
      cases hv with
      | nil =>
        exact ⟨[], g, a, by simp, hterm.1, hterm.2.2.2.2.2.1.symm, hterm.2.2.1,
          hterm.2.2.2.2.1, hterm.2.2.2.2.2.2.2, hterm.2.2.2.1.trans hterm.2.2.1.symm,
          Language.WordFSA.AcceptsFrom.nil a⟩
      | cons hxy _ =>
        rcases hxy with ⟨_, _, h1 | h2⟩
        · exact absurd hb_true (by simp [h1.1])
        · exact absurd hb_true (by simp [h2.1])

private lemma wordFSA_accepts_gallery_iff {δ : C → C → W} [cs.IsWeylBuilding δ] [Nonempty C]
    {Γ : Type*} [Group Γ] [MulAction Γ C] (hΓ : cs.IsUniformBuildingLattice δ Γ)
    (x₀ : C) {L : Language B} (hL_geod : ∀ v ∈ L, cs.IsReduced v)
    {σ_L : Type*} (D_L : DFA B σ_L) (hDL : D_L.accepts = L) :
    let _ : Finite (MulAction.orbitRel.Quotient Γ C) := (cs.isUniformBuildingLattice_iff.mp hΓ).2.1
    let D₀ := cs.swiatkowskiOrbRadius (Γ := Γ) C δ x₀
    ∀ (w : List (cs.swiatkowskiGenSet δ Γ x₀ D₀)),
      w ∈ (cs.swiatkowskiWordFSA hΓ x₀ D_L).accepts →
      let γ := (w.map Subtype.val).prod
      ∃ (v : List B) (p : List C),
        v ∈ L ∧ w.length = cs.chamberDist δ x₀ (γ • x₀) + 1 ∧
        cs.IsStrictGalleryChain δ v x₀ (γ • x₀) p ∧
        ∀ k : ℕ, cs.chamberDist δ (((w.take k).map Subtype.val).prod • x₀)
          (p.getD k (γ • x₀)) ≤ D₀ := by
  intro _ D₀ w hw
  rw [Language.WordFSA.mem_accepts_iff] at hw
  obtain ⟨s_acc, hs_acc, hacc⟩ := hw
  obtain ⟨gs, h, s_mid, rfl, hmid_f, _, hmid_q, hmid_D, hh, _, hgs⟩ :=
    cs.acceptsFrom_swiatkowskiWordFSA_true hΓ x₀ D_L rfl hs_acc.2.2 hacc
  obtain ⟨v, p, hvlen, heval, -, hp, hbound⟩ :=
    cs.acceptsFrom_swiatkowskiWordFSA_false hΓ x₀ D_L rfl hmid_f hgs 1
      (cs.diagramEquiv_one hΓ).symm
  dsimp only [swiatkowskiWordFSA] at heval hp
  have hvL : v ∈ L := by
    rw [← hDL, DFA.mem_accepts, DFA.eval, ← heval]
    exact hmid_D
  have hprod_eq : ((gs ++ [h]).map Subtype.val).prod • x₀ = (gs.map Subtype.val).prod • x₀ := by
    simp [mul_smul, hh]
  have hstart : swiatkowskiOrbRep Γ C x₀ (Quotient.mk (MulAction.orbitRel Γ C) x₀) = x₀ :=
    swiatkowskiOrbRep_self Γ C x₀
  have hend : (1 * (gs.map Subtype.val).prod) • swiatkowskiOrbRep Γ C x₀ s_mid.2.1 =
      ((gs ++ [h]).map Subtype.val).prod • x₀ := by
    rw [one_mul, hmid_q, swiatkowskiOrbRep_self, ← hprod_eq]
  have hp' : cs.IsStrictGalleryChain δ v x₀ (((gs ++ [h]).map Subtype.val).prod • x₀) p := by
    rw [hstart, one_smul, hend] at hp
    exact hp
  have hv_red : cs.IsReduced v := hL_geod v hvL
  have hdist : v.length = cs.chamberDist δ x₀ (((gs ++ [h]).map Subtype.val).prod • x₀) :=
    (cs.chamberDist_eq_length_of_isStrictGalleryChain_of_isReduced hv_red hp').symm
  refine ⟨v, p, hvL, by rw [List.length_append, List.length_singleton, ← hvlen, hdist],
    hp', fun k ↦ ?_⟩
  by_cases hk : k ≤ gs.length
  · have htake : (gs ++ [h]).take k = gs.take k := List.take_append_of_le_length hk
    have hbd := hbound k hk
    rw [hend, one_mul] at hbd
    dsimp only [D₀]
    rw [htake]
    exact hbd
  · have hge : (gs ++ [h]).length ≤ k := by simp; omega
    rw [List.take_of_length_le hge]
    have hget : p.getD k (((gs ++ [h]).map Subtype.val).prod • x₀) =
        ((gs ++ [h]).map Subtype.val).prod • x₀ := by
      have hplen : p.length = v.length + 1 := by
        have hlen_Aux : ∀ (v₀ : List B) (c₀ : C) (p₀ : List C),
            cs.IsStrictGalleryChain δ v₀ c₀ (((gs ++ [h]).map Subtype.val).prod • x₀) p₀ →
            p₀.length = v₀.length + 1 := by
          intro v₀
          induction v₀ with
          | nil =>
            intro c₀ p₀ hp₀
            rcases (cs.isStrictGalleryChain_nil _ _ _ _).mp hp₀ with ⟨rfl, -⟩
            rfl
          | cons i v' ihv =>
            intro c₀ p₀ hp₀
            rcases (cs.isStrictGalleryChain_cons _ _ _ _ _ _).mp hp₀ with ⟨z, q, rfl, -, htail⟩
            simp [ihv z q htail]
        exact hlen_Aux v x₀ p hp'
      have hpk : p.length ≤ k := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hpk, Option.getD_none]
    rw [hget, cs.chamberDist_self]
    exact Nat.zero_le _

private lemma wordFSA_accepts_of_isStrictGalleryChain {δ : C → C → W} [cs.IsWeylBuilding δ]
    [Nonempty C] {Γ : Type*} [Group Γ] [MulAction Γ C] (hΓ : cs.IsUniformBuildingLattice δ Γ)
    (x₀ : C) {L : Language B} {σ_L : Type*} (D_L : DFA B σ_L) (hDL : D_L.accepts = L)
    (γ : Γ) {v : List B} (hvL : v ∈ L) {p : List C}
    (hp : cs.IsStrictGalleryChain δ v x₀ (γ • x₀) p) :
    ∃ w ∈ (cs.swiatkowskiWordFSA hΓ x₀ D_L).accepts,
      (w.map Subtype.val).prod = γ := by
  have hact := (cs.isUniformBuildingLattice_iff.mp hΓ).1
  let _ : Finite (MulAction.orbitRel.Quotient Γ C) := (cs.isUniformBuildingLattice_iff.mp hΓ).2.1
  let D₀ := cs.swiatkowskiOrbRadius (Γ := Γ) C δ x₀
  let genSet := cs.swiatkowskiGenSet δ Γ x₀ D₀
  let orbOf : C → MulAction.orbitRel.Quotient Γ C := Quotient.mk (MulAction.orbitRel Γ C)
  let q₀ : MulAction.orbitRel.Quotient Γ C := orbOf x₀
  have hrep : ∀ c : C, ∃ g : Γ, g • swiatkowskiOrbRep Γ C x₀ (orbOf c) = c := fun c ↦
    Quotient.exact (mk_swiatkowskiOrbRep Γ C x₀ (orbOf c)).symm
  have hbuild : ∀ (k : ℕ) (γ₁ : Γ) (c₁ : C) (v' : List B) (p' : List C) (d₁ : σ_L),
      γ₁ • swiatkowskiOrbRep Γ C x₀ (orbOf c₁) = c₁ →
      v'.length = k →
      cs.IsStrictGalleryChain δ v' c₁ (γ • x₀) p' →
      D_L.evalFrom d₁ v' ∈ D_L.accept →
      ∃ (gs : List genSet) (s_end : SwiatkowskiState σ_L (MulAction.orbitRel.Quotient Γ C) B),
        s_end.1 = D_L.evalFrom d₁ v' ∧ s_end.2.1 = q₀ ∧ s_end.2.2.2 = false ∧
        (γ₁ * (gs.map Subtype.val).prod) • x₀ = γ • x₀ ∧
        (cs.swiatkowskiWordFSA hΓ x₀ D_L).AcceptsFrom
          (d₁, orbOf c₁, (hact γ₁).diagramEquiv, false) s_end gs := by
    intro k
    induction k with
    | zero =>
      intro γ₁ c₁ v' p' d₁ hc₁ hvlen hp' hacc_D
      obtain rfl : v' = [] := List.eq_nil_of_length_eq_zero hvlen
      rcases (cs.isStrictGalleryChain_nil _ _ _ _).mp hp' with ⟨_, hce⟩
      have horb : orbOf c₁ = q₀ := by
        rw [hce]
        exact Quotient.sound ⟨γ, rfl⟩
      have heq_s : γ₁ • x₀ = γ • x₀ := by
        rw [← hce, ← hc₁, horb, swiatkowskiOrbRep_self]
      refine ⟨[], (d₁, orbOf c₁, (hact γ₁).diagramEquiv, false),
        rfl, horb, rfl, by simpa using heq_s, Language.WordFSA.AcceptsFrom.nil _⟩
    | succ k ih =>
      intro γ₁ c₁ v' p' d₁ hc₁ hvlen hp' hacc_D
      cases v' with
      | nil => simp at hvlen
      | cons j v'' =>
        rcases (cs.isStrictGalleryChain_cons _ _ _ _ _ _).mp hp' with ⟨c₂, p'', rfl, hadj, hp''⟩
        obtain ⟨γ₂, hc₂⟩ := hrep c₂
        let g : Γ := γ₁⁻¹ * γ₂
        have hgGen : g ∈ genSet := by
          rw [mem_swiatkowskiGenSet]
          have h1 := cs.chamberDist_triangle δ (γ₁ • x₀) c₁ (γ₂ • x₀)
          have h2 := cs.chamberDist_triangle δ c₁ c₂ (γ₂ • x₀)
          have ha : cs.chamberDist δ (γ₁ • x₀) c₁ ≤ D₀ := by
            have h := (hact γ₁).chamberDist_eq x₀ (swiatkowskiOrbRep Γ C x₀ (orbOf c₁))
            simp only [MulAction.toPerm_apply] at h
            rw [← hc₁, h]
            exact cs.chamberDist_swiatkowskiOrbRep_le (Γ := Γ) δ x₀ _
          have hb : cs.chamberDist δ c₂ (γ₂ • x₀) ≤ D₀ := by
            have h := (hact γ₂).chamberDist_eq (swiatkowskiOrbRep Γ C x₀ (orbOf c₂)) x₀
            simp only [MulAction.toPerm_apply] at h
            rw [← hc₂, h, cs.chamberDist_comm]
            exact cs.chamberDist_swiatkowskiOrbRep_le (Γ := Γ) δ x₀ _
          have hc : cs.chamberDist δ c₁ c₂ = 1 := by
            simp [cs.chamberDist_def, cs.simpleAdj_iff.mp hadj, cs.length_simple]
          have hinv : cs.chamberDist δ x₀ (g • x₀) =
              cs.chamberDist δ (γ₁ • x₀) (γ₂ • x₀) := by
            have h := (hact γ₁).chamberDist_eq x₀ (g • x₀)
            simp only [MulAction.toPerm_apply, ← mul_smul] at h
            rw [← h]
            simp [g]
          rw [hinv]
          omega
        let gGen : genSet := ⟨g, hgGen⟩
        let θ₁ := (hact γ₁).diagramEquiv
        have hθ₂ : (hact γ₂).diagramEquiv = (hact g).diagramEquiv.trans θ₁ := by
          have hmul : γ₁ * g = γ₂ := by simp [g]
          rw [← hmul, cs.diagramEquiv_mul hΓ γ₁ g]
        have hθ₁_inv : (hact γ₁⁻¹).diagramEquiv = θ₁.symm := by
          have h1 := cs.diagramEquiv_mul hΓ γ₁ γ₁⁻¹
          rw [mul_inv_cancel, cs.diagramEquiv_one hΓ] at h1
          ext x
          exact θ₁.injective (by simpa using Equiv.congr_fun h1.symm x)
        have hadj_rep :
            δ (swiatkowskiOrbRep Γ C x₀ (orbOf c₁))
              (g • swiatkowskiOrbRep Γ C x₀ (orbOf c₂)) = cs.simple (θ₁.symm j) := by
          have hr₁ : swiatkowskiOrbRep Γ C x₀ (orbOf c₁) = γ₁⁻¹ • c₁ :=
            (inv_smul_eq_iff.mpr hc₁.symm).symm
          have hr₂ : g • swiatkowskiOrbRep Γ C x₀ (orbOf c₂) = γ₁⁻¹ • c₂ := by
            rw [mul_smul, hc₂]
          rw [hr₁, hr₂]
          have hmap := (hact γ₁⁻¹).map_dist c₁ c₂
          simp only [MulAction.toPerm_apply] at hmap
          rw [hmap, cs.simpleAdj_iff.mp hadj, cs.diagramAut_simple]
          exact congrArg cs.simple (Equiv.congr_fun hθ₁_inv j)
        have hedge : [gGen] ∈ (cs.swiatkowskiWordFSA hΓ x₀ D_L).edgeLabel
            (d₁, orbOf c₁, θ₁, false)
            (D_L.step d₁ j, orbOf c₂, (hact γ₂).diagramEquiv, false) :=
          ⟨gGen, rfl, Or.inl ⟨rfl, rfl, hθ₂, θ₁.symm j, hadj_rep, by simp⟩⟩
        obtain ⟨gs', s_end, hs1, hs2, hs3, hprod', hacc'⟩ :=
          ih γ₂ c₂ v'' p'' (D_L.step d₁ j) hc₂ (by simpa using hvlen) hp''
            (by simpa [DFA.evalFrom_cons] using hacc_D)
        refine ⟨gGen :: gs', s_end, hs1, hs2, hs3, ?_,
          Language.WordFSA.AcceptsFrom.cons hedge hacc'⟩
        dsimp only [gGen]
        simpa [g, ← mul_assoc] using hprod'
  have hc₀ : (1 : Γ) • swiatkowskiOrbRep Γ C x₀ q₀ = x₀ := by
    simp [q₀, orbOf, swiatkowskiOrbRep_self]
  have heval_v : D_L.evalFrom D_L.start v ∈ D_L.accept := by
    rw [← DFA.eval, ← DFA.mem_accepts, hDL]
    exact hvL
  obtain ⟨gs, s_end, hs1, hs2, hs3, hgs_smul, hgs_acc⟩ :=
    hbuild v.length 1 x₀ v p D_L.start hc₀ rfl hp heval_v
  simp only [one_mul] at hgs_smul
  set h : Γ := (gs.map Subtype.val).prod⁻¹ * γ
  have hh : h • x₀ = x₀ := by
    rw [show h = (gs.map Subtype.val).prod⁻¹ * γ from rfl, mul_smul, ← hgs_smul, inv_smul_smul]
  let hGen : genSet := ⟨h, cs.mem_swiatkowskiGenSet_of_smul_eq D₀ hh⟩
  let s_acc : SwiatkowskiState σ_L (MulAction.orbitRel.Quotient Γ C) B :=
    (s_end.1, q₀, s_end.2.2.1, true)
  have hedge_term : [hGen] ∈ (cs.swiatkowskiWordFSA hΓ x₀ D_L).edgeLabel s_end s_acc :=
    ⟨hGen, rfl, Or.inr ⟨hs3, rfl, hs2, rfl, hs1 ▸ heval_v, rfl, rfl, hh⟩⟩
  refine ⟨gs ++ [hGen], ?_, by dsimp only [hGen]; simp [h]⟩
  rw [Language.WordFSA.mem_accepts_iff]
  refine ⟨s_acc, ⟨hs1 ▸ heval_v, rfl, rfl⟩, ?_⟩
  have hstart : (cs.swiatkowskiWordFSA hΓ x₀ D_L).start =
      (D_L.start, orbOf x₀, (hact (1 : Γ)).diagramEquiv, false) := by
    simp [swiatkowskiWordFSA, orbOf, cs.diagramEquiv_one hΓ]
  rw [hstart]
  exact hgs_acc.snoc hedge_term

private lemma chamberDist_getD_le_of_eq_end {δ : C → C → W} [cs.IsWeylBuilding δ]
    {L : Language B} (hL_geod : ∀ v ∈ L, cs.IsReduced v)
    (hL_surj : ∀ w : W, ∃ v ∈ L, cs.wordProd v = w)
    {K₁ : ℕ}
    (hL_right : ∀ (s : B) (w w' : W), w' = w * cs.simple s →
      ∀ v ∈ L, cs.wordProd v = w → ∀ v' ∈ L, cs.wordProd v' = w' →
      ∀ i : ℕ, cs.length ((cs.wordProd (v.take i))⁻¹ * cs.wordProd (v'.take i)) ≤ K₁)
    {x₀ y : C} {v v' : List B} {p p' : List C}
    (hv : v ∈ L) (hv_prod : cs.wordProd v = δ x₀ y) (hp : cs.IsStrictGalleryChain δ v x₀ y p)
    (hv' : v' ∈ L) (hv'_prod : cs.wordProd v' = δ x₀ y) (hp' : cs.IsStrictGalleryChain δ v' x₀ y p')
    (i : ℕ) :
    cs.chamberDist δ (p.getD i y) (p'.getD i y) ≤ 2 * K₁ := by
  by_cases hw1 : δ x₀ y = 1
  · have hv0 : v = [] := List.eq_nil_of_length_eq_zero
      (by rw [← (hL_geod v hv).eq, hv_prod, hw1, cs.length_one])
    have hv'0 : v' = [] := List.eq_nil_of_length_eq_zero
      (by rw [← (hL_geod v' hv').eq, hv'_prod, hw1, cs.length_one])
    subst hv0 hv'0
    rcases (cs.isStrictGalleryChain_nil _ _ _ _).mp hp with ⟨rfl, hy⟩
    rcases (cs.isStrictGalleryChain_nil _ _ _ _).mp hp' with ⟨rfl, -⟩
    simp [hy]
  · obtain ⟨s, hs⟩ := cs.exists_rightDescent_of_ne_one hw1
    let w₀ := δ x₀ y * cs.simple s
    have hw_eq : δ x₀ y = w₀ * cs.simple s := by
      simp [w₀, mul_assoc, cs.simple_mul_simple_self]
    obtain ⟨α, hα, hα1, hαy⟩ := cs.exists_isApartment_mem_pair (δ := δ) x₀ y
    have hα' := cs.isWeylIsometry_iff.mp hα
    let y₀ := α w₀
    have hy₀_dist : δ x₀ y₀ = w₀ := by
      rw [← hα1]; simpa [y₀] using hα' 1 w₀
    have hy₀y : cs.SimpleAdj δ s y₀ y := by
      rw [cs.simpleAdj_iff, ← hαy]
      have h1 := hα' w₀ (δ x₀ y)
      simpa [y₀, w₀, mul_assoc] using h1
    obtain ⟨v₀, hv₀, hv₀_prod⟩ := hL_surj w₀
    obtain ⟨p₀, hp₀⟩ :=
      cs.exists_strictGalleryChain_of_isReduced (hL_geod v₀ hv₀) (hv₀_prod.trans hy₀_dist.symm)
    have hstep : δ x₀ y = δ x₀ y₀ * cs.simple s := by rw [hy₀_dist, hw_eq]
    have hd1 := cs.chamberDist_getD_eq_of_isStrictGalleryChain_right_step
      hy₀y hstep (hL_geod v₀ hv₀) hp₀ (hL_geod v hv) hp i
    have hd2 := cs.chamberDist_getD_eq_of_isStrictGalleryChain_right_step
      hy₀y hstep (hL_geod v₀ hv₀) hp₀ (hL_geod v' hv') hp' i
    have hb1 := hL_right s (δ x₀ y₀) (δ x₀ y) hstep v₀ hv₀ (hv₀_prod.trans hy₀_dist.symm)
      v hv hv_prod i
    have hb2 := hL_right s (δ x₀ y₀) (δ x₀ y) hstep v₀ hv₀ (hv₀_prod.trans hy₀_dist.symm)
      v' hv' hv'_prod i
    have htri := cs.chamberDist_triangle δ (p.getD i y) (p₀.getD i y₀) (p'.getD i y)
    rw [cs.chamberDist_comm δ (p.getD i y) (p₀.getD i y₀)] at htri
    omega

private lemma chamberDist_getD_le_of_simpleAdj_right {δ : C → C → W} [cs.IsWeylBuilding δ]
    {L : Language B} (hL_geod : ∀ v ∈ L, cs.IsReduced v)
    (hL_surj : ∀ w : W, ∃ v ∈ L, cs.wordProd v = w)
    {K₁ : ℕ}
    (hL_right : ∀ (s : B) (w w' : W), w' = w * cs.simple s →
      ∀ v ∈ L, cs.wordProd v = w → ∀ v' ∈ L, cs.wordProd v' = w' →
      ∀ i : ℕ, cs.length ((cs.wordProd (v.take i))⁻¹ * cs.wordProd (v'.take i)) ≤ K₁)
    {s : B} {x₀ y y' : C} (hyy' : cs.SimpleAdj δ s y y')
    {v v' : List B} {p p' : List C}
    (hv : v ∈ L) (hv_prod : cs.wordProd v = δ x₀ y) (hp : cs.IsStrictGalleryChain δ v x₀ y p)
    (hv' : v' ∈ L) (hv'_prod : cs.wordProd v' = δ x₀ y')
    (hp' : cs.IsStrictGalleryChain δ v' x₀ y' p') (i : ℕ) :
    cs.chamberDist δ (p.getD i y) (p'.getD i y') ≤ 2 * K₁ := by
  rcases IsWeylBuilding.dist_step_right (cs := cs) (x := x₀) (cs.simpleAdj_iff.mp hyy')
      with hmul | heq
  · rw [cs.chamberDist_getD_eq_of_isStrictGalleryChain_right_step
      hyy' hmul (hL_geod v hv) hp (hL_geod v' hv') hp' i]
    have hd := hL_right s (δ x₀ y) (δ x₀ y') hmul v hv hv_prod v' hv' hv'_prod i
    omega
  · let z := cs.residueGateProj δ {s} y x₀
    obtain ⟨v'', hv'', hv''_prod⟩ := hL_surj (δ x₀ z)
    have htri := cs.chamberDist_getD_le_of_isStrictGalleryChain_right_panel
      hyy' heq (hL_geod v hv) hp (hL_geod v' hv') hp' (hL_geod v'' hv'') hv''_prod i
    have hz_eq : δ x₀ z = δ x₀ y * cs.simple s := by
      have hrd : cs.IsRightDescent (δ x₀ y) s := by
        by_contra hnd
        have hm := IsWeylBuilding.dist_step_right_of_not_isRightDescent (cs := cs) hnd
          (cs.simpleAdj_iff.mp hyy')
        rw [heq] at hm
        exact cs.simple_ne_one s (mul_left_cancel (a := δ x₀ y) (by simpa using hm.symm))
      have hz_mem : z ∈ cs.panel δ s y := by
        rw [← cs.buildingResidue_singleton]
        exact cs.residueGateProj_mem_buildingResidue δ {s} y x₀
      have hmin_z : cs.IsMinimalCosetRep {s} (δ x₀ z) :=
        cs.isMinimalCosetRep_dist_residueGateProj δ {s} y x₀
      have hzy : cs.SimpleAdj δ s y z := by
        rcases cs.mem_panel_iff.mp hz_mem with h1 | hs
        · exfalso
          have hzy_eq : y = z := (IsWeylBuilding.dist_eq_one_iff (cs := cs) y z).mp h1
          exact (cs.isMinimalCosetRep_iff.mp (hzy_eq ▸ hmin_z)) s (Set.mem_singleton s) hrd
        · exact cs.simpleAdj_iff.mpr hs
      have hgate := cs.isGate_residueGateProj δ {s} y x₀
      rw [hgate.dist_eq (cs.self_mem_buildingResidue δ {s} y),
        cs.simpleAdj_iff.mp hzy.symm, cs.simple_mul_simple_cancel_right]
    have hz_eq' : δ x₀ z = δ x₀ y' * cs.simple s := by rwa [heq]
    have hd1 := hL_right s (δ x₀ y) (δ x₀ z) hz_eq v hv hv_prod v'' hv'' hv''_prod i
    have hd2 := hL_right s (δ x₀ y') (δ x₀ z) hz_eq' v' hv' hv'_prod v'' hv'' hv''_prod i
    omega

private lemma chamberDist_getD_le_right {δ : C → C → W} [cs.IsWeylBuilding δ]
    {L : Language B} (hL_geod : ∀ v ∈ L, cs.IsReduced v)
    (hL_surj : ∀ w : W, ∃ v ∈ L, cs.wordProd v = w)
    {K₁ : ℕ}
    (hL_right : ∀ (s : B) (w w' : W), w' = w * cs.simple s →
      ∀ v ∈ L, cs.wordProd v = w → ∀ v' ∈ L, cs.wordProd v' = w' →
      ∀ i : ℕ, cs.length ((cs.wordProd (v.take i))⁻¹ * cs.wordProd (v'.take i)) ≤ K₁)
    (x₀ : C) (n : ℕ) :
    ∀ {y y' : C} {v v' : List B} {p p' : List C},
      cs.chamberDist δ y y' ≤ n →
      v ∈ L → cs.wordProd v = δ x₀ y → cs.IsStrictGalleryChain δ v x₀ y p →
      v' ∈ L → cs.wordProd v' = δ x₀ y' → cs.IsStrictGalleryChain δ v' x₀ y' p' →
      ∀ i : ℕ, cs.chamberDist δ (p.getD i y) (p'.getD i y') ≤ max 1 n * (2 * K₁) := by
  induction n with
  | zero =>
    intro y y' v v' p p' hdist hv hv_prod hp hv' hv'_prod hp' i
    have hyy' : y = y' := by
      have h0 : cs.chamberDist δ y y' = 0 := by omega
      rw [cs.chamberDist_def] at h0
      exact (IsWeylBuilding.dist_eq_one_iff (cs := cs) y y').mp
        (cs.length_eq_zero_iff.mp h0)
    subst hyy'
    simpa using cs.chamberDist_getD_le_of_eq_end hL_geod hL_surj hL_right
      hv hv_prod hp hv' hv'_prod hp' i
  | succ n ih =>
    intro y y' v v' p p' hdist hv hv_prod hp hv' hv'_prod hp' i
    by_cases hle : cs.chamberDist δ y y' ≤ n
    · have h1 := ih hle hv hv_prod hp hv' hv'_prod hp' i
      have hmax : max 1 n ≤ max 1 (n + 1) := by omega
      exact h1.trans (Nat.mul_le_mul_right _ hmax)
    · have hlen : cs.chamberDist δ y y' = n + 1 := by omega
      obtain ⟨ω, hω, hprod⟩ := cs.exists_isReduced (δ y y')
      have hωlen : ω.length = n + 1 := by
        rw [← hω.eq, ← hprod, ← cs.chamberDist_def, hlen]
      have hω_ne : ω ≠ [] := fun h ↦ by simp [h] at hωlen
      let ω' := ω.dropLast
      let s := ω.getLast hω_ne
      have hω_eq : ω = ω' ++ [s] := (List.dropLast_append_getLast hω_ne).symm
      obtain ⟨γ, hγ⟩ := cs.exists_strictGalleryChain_of_isReduced hω hprod.symm
      rw [hω_eq] at hγ
      obtain ⟨y_mid, γ₁, tail₂, -, hγ₁, hγ₂⟩ := cs.isStrictGalleryChain_append_iff.mp hγ
      rcases (cs.isStrictGalleryChain_cons δ s [] y_mid y' (y_mid :: tail₂)).mp hγ₂ with
        ⟨u, γ₂', -, hmid_adj, hnil⟩
      rcases (cs.isStrictGalleryChain_nil δ u y' γ₂').mp hnil with ⟨-, rfl⟩
      have hω'len : ω'.length = n := by
        have h1 := congrArg List.length hω_eq
        simp only [List.length_append, List.length_singleton] at h1
        omega
      have hymid_dist : cs.chamberDist δ y y_mid ≤ n :=
        (cs.chamberDist_le_length_of_isGalleryChain hγ₁.isGalleryChain).trans_eq hω'len
      cases n with
      | zero =>
        have hy_eq : y_mid = y := by
          have h0 : cs.chamberDist δ y y_mid = 0 := by omega
          rw [cs.chamberDist_def] at h0
          exact ((IsWeylBuilding.dist_eq_one_iff (cs := cs) y y_mid).mp
            (cs.length_eq_zero_iff.mp h0)).symm
        subst hy_eq
        simpa using cs.chamberDist_getD_le_of_simpleAdj_right hL_geod hL_surj hL_right
          hmid_adj hv hv_prod hp hv' hv'_prod hp' i
      | succ n =>
        obtain ⟨vm, hvm, hvm_prod⟩ := hL_surj (δ x₀ y_mid)
        obtain ⟨pm, hpm⟩ := cs.exists_strictGalleryChain_of_isReduced (hL_geod vm hvm) hvm_prod
        have hd1 := ih hymid_dist hv hv_prod hp hvm hvm_prod hpm i
        have hd2 := cs.chamberDist_getD_le_of_simpleAdj_right hL_geod hL_surj hL_right
          hmid_adj hvm hvm_prod hpm hv' hv'_prod hp' i
        have htri := cs.chamberDist_triangle δ (p.getD i y) (pm.getD i y_mid) (p'.getD i u)
        have harith : max 1 (n + 1) * (2 * K₁) + 2 * K₁ ≤ max 1 (n + 1 + 1) * (2 * K₁) := by
          have : max 1 (n + 1) + 1 ≤ max 1 (n + 1 + 1) := by omega
          calc
            max 1 (n + 1) * (2 * K₁) + 2 * K₁ = (max 1 (n + 1) + 1) * (2 * K₁) := by ring
            _ ≤ max 1 (n + 1 + 1) * (2 * K₁) := Nat.mul_le_mul_right _ this
        exact htri.trans ((Nat.add_le_add hd1 hd2).trans harith)

private lemma getD_eq_apply_of_isWeylIsometry_aux {δ : C → C → W} [cs.IsWeylBuilding δ]
    {α : W → C} (hα : cs.IsWeylIsometry δ α) {u v : W} {ω : List B} {p : List C}
    (hω : cs.IsReduced ω) (hp : cs.IsStrictGalleryChain δ ω (α u) (α v) p) (i : ℕ) :
    p.getD i (α v) = α (u * cs.wordProd (ω.take i)) := by
  have hα' := cs.isWeylIsometry_iff.mp hα
  have hprod : cs.wordProd ω = δ (α u) (α v) :=
    (cs.dist_eq_wordProd_of_isStrictGalleryChain_of_isReduced hω hp).symm
  have hv_eq : u * cs.wordProd ω = v := by rw [hprod, hα' u v, mul_inv_cancel_left]
  have hex : ∀ τ : List B, ∀ w : W, ∃ γ : List C,
      cs.IsStrictGalleryChain δ τ (α w) (α (w * cs.wordProd τ)) γ ∧
      ∀ k : ℕ, γ.getD k (α (w * cs.wordProd τ)) = α (w * cs.wordProd (τ.take k)) := by
    intro τ
    induction τ with
    | nil =>
      intro w
      refine ⟨[α w], (cs.isStrictGalleryChain_nil _ _ _ _).mpr ⟨rfl, by simp⟩, fun k ↦ ?_⟩
      cases k <;> simp
    | cons a τ ih =>
      intro w
      obtain ⟨γ', hγ', hget'⟩ := ih (w * cs.simple a)
      refine ⟨α w :: γ', (cs.isStrictGalleryChain_cons _ _ _ _ _ _).mpr
        ⟨α (w * cs.simple a), γ', rfl, ?_, ?_⟩, fun k ↦ ?_⟩
      · rw [cs.simpleAdj_iff, hα' w (w * cs.simple a), inv_mul_cancel_left]
      · simpa [cs.wordProd_cons, mul_assoc] using hγ'
      · cases k with
        | zero => simp
        | succ k =>
          simpa [List.take_succ_cons, cs.wordProd_cons, mul_assoc] using hget' k
  obtain ⟨γ, hγ, hget⟩ := hex ω u
  have hγ' : cs.IsStrictGalleryChain δ ω (α u) (α v) γ := hv_eq ▸ hγ
  have hp_eq : p = γ := (cs.existsUnique_strictGalleryChain_of_isReduced hω hprod).unique hp hγ'
  rw [hp_eq, ← hv_eq]
  exact hget i

private lemma chamberDist_getD_le_of_eq_start {δ : C → C → W} [cs.IsWeylBuilding δ]
    {L : Language B} (hL_geod : ∀ v ∈ L, cs.IsReduced v)
    (hL_surj : ∀ w : W, ∃ v ∈ L, cs.wordProd v = w)
    {K₂ : ℕ}
    (hL_left : ∀ (s : B) (w w' : W), w' = cs.simple s * w →
      ∀ v ∈ L, cs.wordProd v = w → ∀ v' ∈ L, cs.wordProd v' = w' →
      ∀ i : ℕ, cs.length ((cs.wordProd (v.take i))⁻¹ * cs.simple s * cs.wordProd (v'.take i)) ≤ K₂)
    {x₀ y : C} {v v' : List B} {p p' : List C}
    (hv : v ∈ L) (hv_prod : cs.wordProd v = δ x₀ y) (hp : cs.IsStrictGalleryChain δ v x₀ y p)
    (hv' : v' ∈ L) (hv'_prod : cs.wordProd v' = δ x₀ y) (hp' : cs.IsStrictGalleryChain δ v' x₀ y p')
    (i : ℕ) :
    cs.chamberDist δ (p.getD i y) (p'.getD i y) ≤ 2 * K₂ := by
  obtain ⟨α, hα, hα1, hαy⟩ := cs.exists_isApartment_mem_pair (δ := δ) x₀ y
  have h1 : p.getD i y = α (cs.wordProd (v.take i)) := by
    have hp_rw : cs.IsStrictGalleryChain δ v (α 1) (α (δ x₀ y)) p := by rwa [hα1, hαy]
    simpa [hαy, one_mul] using cs.getD_eq_apply_of_isWeylIsometry_aux hα (hL_geod v hv) hp_rw i
  have h2 : p'.getD i y = α (cs.wordProd (v'.take i)) := by
    have hp'_rw : cs.IsStrictGalleryChain δ v' (α 1) (α (δ x₀ y)) p' := by rwa [hα1, hαy]
    simpa [hαy, one_mul] using cs.getD_eq_apply_of_isWeylIsometry_aux hα (hL_geod v' hv') hp'_rw i
  rw [h1, h2, hα.chamberDist_eq]
  by_cases hw1 : δ x₀ y = 1
  · have hv0 : v = [] := List.eq_nil_of_length_eq_zero
      (by rw [← (hL_geod v hv).eq, hv_prod, hw1, cs.length_one])
    have hv'0 : v' = [] := List.eq_nil_of_length_eq_zero
      (by rw [← (hL_geod v' hv').eq, hv'_prod, hw1, cs.length_one])
    simp [hv0, hv'0]
  · obtain ⟨s, hs⟩ := cs.exists_leftDescent_of_ne_one hw1
    let w₀ := cs.simple s * δ x₀ y
    have hw_eq : δ x₀ y = cs.simple s * w₀ := by
      simp [w₀, ← mul_assoc, cs.simple_mul_simple_self]
    obtain ⟨v₀, hv₀, hv₀_prod⟩ := hL_surj w₀
    have hd1 := hL_left s w₀ (δ x₀ y) hw_eq v₀ hv₀ hv₀_prod v hv hv_prod i
    have hd2 := hL_left s w₀ (δ x₀ y) hw_eq v₀ hv₀ hv₀_prod v' hv' hv'_prod i
    have hsplit : (cs.wordProd (v.take i))⁻¹ * cs.wordProd (v'.take i) =
        ((cs.wordProd (v₀.take i))⁻¹ * cs.simple s * cs.wordProd (v.take i))⁻¹ *
          ((cs.wordProd (v₀.take i))⁻¹ * cs.simple s * cs.wordProd (v'.take i)) := by
      simp [mul_assoc, cs.inv_simple]
    rw [hsplit]
    have htri := cs.length_mul_le
      ((cs.wordProd (v₀.take i))⁻¹ * cs.simple s * cs.wordProd (v.take i))⁻¹
      ((cs.wordProd (v₀.take i))⁻¹ * cs.simple s * cs.wordProd (v'.take i))
    rw [cs.length_inv] at htri
    omega

private lemma chamberDist_getD_le_of_simpleAdj_left {δ : C → C → W} [cs.IsWeylBuilding δ]
    {L : Language B} (hL_geod : ∀ v ∈ L, cs.IsReduced v)
    (hL_surj : ∀ w : W, ∃ v ∈ L, cs.wordProd v = w)
    {K₂ : ℕ}
    (hL_left : ∀ (s : B) (w w' : W), w' = cs.simple s * w →
      ∀ v ∈ L, cs.wordProd v = w → ∀ v' ∈ L, cs.wordProd v' = w' →
      ∀ i : ℕ, cs.length ((cs.wordProd (v.take i))⁻¹ * cs.simple s * cs.wordProd (v'.take i)) ≤ K₂)
    {s : B} {x x' y : C} (hxx' : cs.SimpleAdj δ s x x')
    {v v' : List B} {p p' : List C}
    (hv : v ∈ L) (hv_prod : cs.wordProd v = δ x y) (hp : cs.IsStrictGalleryChain δ v x y p)
    (hv' : v' ∈ L) (hv'_prod : cs.wordProd v' = δ x' y) (hp' : cs.IsStrictGalleryChain δ v' x' y p')
    (i : ℕ) :
    cs.chamberDist δ (p.getD i y) (p'.getD i y) ≤ 2 * K₂ := by
  rcases cs.dist_step_left (z := y) (cs.simpleAdj_iff.mp hxx'.symm) with hmul | heq
  · rw [cs.chamberDist_getD_eq_of_isStrictGalleryChain_left_step
      hxx' hmul (hL_geod v hv) hp (hL_geod v' hv') hp' i]
    have hd := hL_left s (δ x y) (δ x' y) hmul v hv hv_prod v' hv' hv'_prod i
    omega
  · let z := cs.residueGateProj δ {s} x y
    obtain ⟨v'', hv'', hv''_prod⟩ := hL_surj (δ z y)
    have htri := cs.chamberDist_getD_le_of_isStrictGalleryChain_left_panel
      hxx' heq (hL_geod v hv) hp (hL_geod v' hv') hp' (hL_geod v'' hv'') hv''_prod i
    have hz_eq : δ x y = cs.simple s * δ z y := by
      have hz_mem : z ∈ cs.panel δ s x := by
        rw [← cs.buildingResidue_singleton]
        exact cs.residueGateProj_mem_buildingResidue δ {s} x y
      have hgate := cs.isGate_residueGateProj δ {s} x y
      have hxz : cs.SimpleAdj δ s x z := by
        rcases cs.mem_panel_iff.mp hz_mem with h1 | hs
        · exfalso
          have hxz_eq : x = z := (IsWeylBuilding.dist_eq_one_iff (cs := cs) x z).mp h1
          have hx'_mem : x' ∈ cs.buildingResidue δ {s} x := by
            rw [cs.buildingResidue_singleton]
            exact cs.mem_panel_iff.mpr (Or.inr (cs.simpleAdj_iff.mp hxx'))
          have hgate' : δ y x' = δ y z * δ z x' := hgate.dist_eq hx'_mem
          rw [← hxz_eq, cs.dist_symm δ x' y, cs.dist_symm δ x y, heq,
            cs.simpleAdj_iff.mp hxx'] at hgate'
          exact cs.simple_ne_one s (mul_left_cancel (a := (δ x y)⁻¹) (by simpa using hgate'.symm))
        · exact cs.simpleAdj_iff.mpr hs
      have hgate_x := hgate.dist_eq (cs.self_mem_buildingResidue δ {s} x)
      have hinv := congrArg Inv.inv hgate_x
      rw [mul_inv_rev, ← cs.dist_symm δ y x, ← cs.dist_symm δ y z, ← cs.dist_symm δ z x,
        cs.simpleAdj_iff.mp hxz] at hinv
      exact hinv
    have hz_eq' : δ x' y = cs.simple s * δ z y := by rwa [heq]
    have hd1 := hL_left s (δ z y) (δ x y) hz_eq v'' hv'' hv''_prod v hv hv_prod i
    have hd2 := hL_left s (δ z y) (δ x' y) hz_eq' v'' hv'' hv''_prod v' hv' hv'_prod i
    have hinv1 : cs.length ((cs.wordProd (v.take i))⁻¹ * cs.simple s * cs.wordProd (v''.take i)) =
        cs.length ((cs.wordProd (v''.take i))⁻¹ * cs.simple s * cs.wordProd (v.take i)) := by
      rw [← cs.length_inv]
      congr 1
      simp [mul_assoc, cs.inv_simple]
    have hinv2 : cs.length ((cs.wordProd (v'.take i))⁻¹ * cs.simple s * cs.wordProd (v''.take i)) =
        cs.length ((cs.wordProd (v''.take i))⁻¹ * cs.simple s * cs.wordProd (v'.take i)) := by
      rw [← cs.length_inv]
      congr 1
      simp [mul_assoc, cs.inv_simple]
    rw [hinv1, hinv2] at htri
    omega

private lemma chamberDist_getD_le_left {δ : C → C → W} [cs.IsWeylBuilding δ]
    {L : Language B} (hL_geod : ∀ v ∈ L, cs.IsReduced v)
    (hL_surj : ∀ w : W, ∃ v ∈ L, cs.wordProd v = w)
    {K₂ : ℕ}
    (hL_left : ∀ (s : B) (w w' : W), w' = cs.simple s * w →
      ∀ v ∈ L, cs.wordProd v = w → ∀ v' ∈ L, cs.wordProd v' = w' →
      ∀ i : ℕ, cs.length ((cs.wordProd (v.take i))⁻¹ * cs.simple s * cs.wordProd (v'.take i)) ≤ K₂)
    (y : C) (n : ℕ) :
    ∀ {x x' : C} {v v' : List B} {p p' : List C},
      cs.chamberDist δ x x' ≤ n →
      v ∈ L → cs.wordProd v = δ x y → cs.IsStrictGalleryChain δ v x y p →
      v' ∈ L → cs.wordProd v' = δ x' y → cs.IsStrictGalleryChain δ v' x' y p' →
      ∀ i : ℕ, cs.chamberDist δ (p.getD i y) (p'.getD i y) ≤ max 1 n * (2 * K₂) := by
  induction n with
  | zero =>
    intro x x' v v' p p' hdist hv hv_prod hp hv' hv'_prod hp' i
    have hxx' : x = x' := by
      have h0 : cs.chamberDist δ x x' = 0 := by omega
      rw [cs.chamberDist_def] at h0
      exact (IsWeylBuilding.dist_eq_one_iff (cs := cs) x x').mp
        (cs.length_eq_zero_iff.mp h0)
    subst hxx'
    simpa using cs.chamberDist_getD_le_of_eq_start hL_geod hL_surj hL_left
      hv hv_prod hp hv' hv'_prod hp' i
  | succ n ih =>
    intro x x' v v' p p' hdist hv hv_prod hp hv' hv'_prod hp' i
    by_cases hle : cs.chamberDist δ x x' ≤ n
    · have h1 := ih hle hv hv_prod hp hv' hv'_prod hp' i
      have hmax : max 1 n ≤ max 1 (n + 1) := by omega
      exact h1.trans (Nat.mul_le_mul_right _ hmax)
    · have hlen : cs.chamberDist δ x x' = n + 1 := by omega
      obtain ⟨ω, hω, hprod⟩ := cs.exists_isReduced (δ x x')
      have hωlen : ω.length = n + 1 := by
        rw [← hω.eq, ← hprod, ← cs.chamberDist_def, hlen]
      have hω_ne : ω ≠ [] := fun h ↦ by simp [h] at hωlen
      let ω' := ω.dropLast
      let s := ω.getLast hω_ne
      have hω_eq : ω = ω' ++ [s] := (List.dropLast_append_getLast hω_ne).symm
      obtain ⟨γ, hγ⟩ := cs.exists_strictGalleryChain_of_isReduced hω hprod.symm
      rw [hω_eq] at hγ
      obtain ⟨x_mid, γ₁, tail₂, -, hγ₁, hγ₂⟩ := cs.isStrictGalleryChain_append_iff.mp hγ
      rcases (cs.isStrictGalleryChain_cons δ s [] x_mid x' (x_mid :: tail₂)).mp hγ₂ with
        ⟨u, γ₂', -, hmid_adj, hnil⟩
      rcases (cs.isStrictGalleryChain_nil δ u x' γ₂').mp hnil with ⟨-, rfl⟩
      have hω'len : ω'.length = n := by
        have h1 := congrArg List.length hω_eq
        simp only [List.length_append, List.length_singleton] at h1
        omega
      have hxmid_dist : cs.chamberDist δ x x_mid ≤ n :=
        (cs.chamberDist_le_length_of_isGalleryChain hγ₁.isGalleryChain).trans_eq hω'len
      cases n with
      | zero =>
        have hx_eq : x_mid = x := by
          have h0 : cs.chamberDist δ x x_mid = 0 := by omega
          rw [cs.chamberDist_def] at h0
          exact ((IsWeylBuilding.dist_eq_one_iff (cs := cs) x x_mid).mp
            (cs.length_eq_zero_iff.mp h0)).symm
        subst hx_eq
        simpa using cs.chamberDist_getD_le_of_simpleAdj_left hL_geod hL_surj hL_left
          hmid_adj hv hv_prod hp hv' hv'_prod hp' i
      | succ n =>
        obtain ⟨vm, hvm, hvm_prod⟩ := hL_surj (δ x_mid y)
        obtain ⟨pm, hpm⟩ := cs.exists_strictGalleryChain_of_isReduced (hL_geod vm hvm) hvm_prod
        have hd1 := ih hxmid_dist hv hv_prod hp hvm hvm_prod hpm i
        have hd2 := cs.chamberDist_getD_le_of_simpleAdj_left hL_geod hL_surj hL_left
          hmid_adj hvm hvm_prod hpm hv' hv'_prod hp' i
        have htri := cs.chamberDist_triangle δ (p.getD i y) (pm.getD i y) (p'.getD i y)
        have harith : max 1 (n + 1) * (2 * K₂) + 2 * K₂ ≤ max 1 (n + 1 + 1) * (2 * K₂) := by
          have : max 1 (n + 1) + 1 ≤ max 1 (n + 1 + 1) := by omega
          calc
            max 1 (n + 1) * (2 * K₂) + 2 * K₂ = (max 1 (n + 1) + 1) * (2 * K₂) := by ring
            _ ≤ max 1 (n + 1 + 1) * (2 * K₂) := Nat.mul_le_mul_right _ this
        exact htri.trans ((Nat.add_le_add hd1 hd2).trans harith)

/-- **Świątkowski's Biautomaticity Transfer Theorem (Explicit Structure)**: if `(C, δ)` is a
nonempty Weyl-distance building of finite rank `B`, `Γ` is a uniform building lattice on `(C, δ)`,
and `L` is a regular, geodesic, surjective, diagram-automorphism-invariant biautomatic language for
`(W, S)` with fellow-traveller constants `K₁, K₂`, then `cs.swiatkowskiWordFSA hΓ x₀ D_L`
defines a biautomatic structure on `Γ` over `genSet = cs.swiatkowskiGenSet δ Γ x₀ D₀` with constants
`2 * D₀ + (2 * D₀ + 1) * (2 * K₁) + 1` and `2 * D₀ + (2 * D₀ + 1) * (2 * K₂) + 1`. -/
theorem isBiautomaticStructure_swiatkowski {δ : C → C → W} [cs.IsWeylBuilding δ] [Nonempty C]
    [Finite B] {Γ : Type*} [Group Γ] [MulAction Γ C] (hΓ : cs.IsUniformBuildingLattice δ Γ)
    (x₀ : C) {L : Language B}
    (hL_geod : ∀ v ∈ L, cs.IsReduced v)
    (hL_surj : ∀ w : W, ∃ v ∈ L, cs.wordProd v = w)
    (hL_aut : ∀ (θ : Equiv.Perm B), M.IsDiagramAutomorphism θ → ∀ v ∈ L, v.map θ ∈ L)
    {K₁ K₂ : ℕ}
    (hL_right : ∀ (s : B) (w w' : W), w' = w * cs.simple s →
      ∀ v ∈ L, cs.wordProd v = w → ∀ v' ∈ L, cs.wordProd v' = w' →
      ∀ i : ℕ, cs.length ((cs.wordProd (v.take i))⁻¹ * cs.wordProd (v'.take i)) ≤ K₁)
    (hL_left : ∀ (s : B) (w w' : W), w' = cs.simple s * w →
      ∀ v ∈ L, cs.wordProd v = w → ∀ v' ∈ L, cs.wordProd v' = w' →
      ∀ i : ℕ, cs.length ((cs.wordProd (v.take i))⁻¹ * cs.simple s * cs.wordProd (v'.take i)) ≤ K₂)
    {σ_L : Type*} [Finite σ_L] (D_L : DFA B σ_L) (hDL : D_L.accepts = L) :
    let _ : Finite (MulAction.orbitRel.Quotient Γ C) := (cs.isUniformBuildingLattice_iff.mp hΓ).2.1
    let D₀ := cs.swiatkowskiOrbRadius (Γ := Γ) C δ x₀
    let genSet := cs.swiatkowskiGenSet δ Γ x₀ D₀
    Group.IsBiautomaticStructure genSet (cs.swiatkowskiWordFSA hΓ x₀ D_L).accepts
      (2 * D₀ + (2 * D₀ + 1) * (2 * K₁) + 1)
      (2 * D₀ + (2 * D₀ + 1) * (2 * K₂) + 1) := by
  have hact := (cs.isUniformBuildingLattice_iff.mp hΓ).1
  let _ : Finite (MulAction.orbitRel.Quotient Γ C) := (cs.isUniformBuildingLattice_iff.mp hΓ).2.1
  let D₀ := cs.swiatkowskiOrbRadius (Γ := Γ) C δ x₀
  let genSet := cs.swiatkowskiGenSet δ Γ x₀ D₀
  have hgenSet_fin : genSet.Finite := cs.finite_swiatkowskiGenSet hΓ x₀ D₀
  have _ : Finite genSet := hgenSet_fin.to_subtype
  have _ : Finite (SwiatkowskiState σ_L (MulAction.orbitRel.Quotient Γ C) B) := inferInstance
  refine ⟨hgenSet_fin, (cs.wordLength_le_of_swiatkowskiGenSet hΓ x₀ 1).1, ?_, ?_, ?_, ?_, ?_⟩
  · refine (cs.swiatkowskiWordFSA hΓ x₀ D_L).isRegular_accepts fun s s' ↦ ?_
    have hsub : (cs.swiatkowskiWordFSA hΓ x₀ D_L).edgeLabel s s' ⊆
        Set.range (fun g : genSet ↦ [g]) := by
      rintro u ⟨g, rfl, -⟩
      exact ⟨g, rfl⟩
    exact (Set.finite_range _).subset hsub
  · intro γ
    obtain ⟨v, hvL, hv_prod⟩ := hL_surj (δ x₀ (γ • x₀))
    obtain ⟨p, hp⟩ := cs.exists_strictGalleryChain_of_isReduced (hL_geod v hvL) hv_prod
    exact cs.wordFSA_accepts_of_isStrictGalleryChain hΓ x₀ D_L hDL γ hvL hp
  · intro γ
    let n := cs.chamberDist δ x₀ (γ • x₀) + 1
    have hsub : {w ∈ (cs.swiatkowskiWordFSA hΓ x₀ D_L).accepts |
        (w.map Subtype.val).prod = γ} ⊆
        Set.range (List.ofFn : (Fin n → genSet) → List genSet) := by
      rintro w ⟨hw, rfl⟩
      obtain ⟨_, _, _, hlen, -, -⟩ := cs.wordFSA_accepts_gallery_iff hΓ x₀ hL_geod D_L hDL w hw
      refine ⟨fun k : Fin n ↦ w[k.val]'(by omega), ?_⟩
      exact List.ext_getElem (by simpa [n] using hlen.symm)
        fun i hi1 hi2 ↦ by rw [List.getElem_ofFn]
    exact (Set.finite_range _).subset hsub
  · intro σ γ γ' hγ' w hw hwg w' hw' hw'g i
    obtain ⟨v, p, hvL, -, hp, hb⟩ := cs.wordFSA_accepts_gallery_iff hΓ x₀ hL_geod D_L hDL w hw
    obtain ⟨v', p', hv'L, -, hp', hb'⟩ :=
      cs.wordFSA_accepts_gallery_iff hΓ x₀ hL_geod D_L hDL w' hw'
    rw [hwg] at hp hb
    rw [hw'g] at hp' hb'
    let u := ((w.take i).map Subtype.val).prod
    let u' := ((w'.take i).map Subtype.val).prod
    have hwl := (cs.wordLength_le_of_swiatkowskiGenSet hΓ x₀ (u⁻¹ * u')).2
    have hdist_u : cs.chamberDist δ x₀ ((u⁻¹ * u') • x₀) = cs.chamberDist δ (u • x₀) (u' • x₀) := by
      rw [mul_smul, ← (hact u).chamberDist_eq]
      simp only [MulAction.toPerm_apply, smul_inv_smul]
    have ht1 := cs.chamberDist_triangle δ (u • x₀) (p.getD i (γ • x₀)) (u' • x₀)
    have ht2 := cs.chamberDist_triangle δ (p.getD i (γ • x₀)) (p'.getD i (γ' • x₀)) (u' • x₀)
    have hb2 : cs.chamberDist δ (p'.getD i (γ' • x₀)) (u' • x₀) ≤ D₀ := by
      rw [cs.chamberDist_comm]; exact hb' i
    have hv_prod : cs.wordProd v = δ x₀ (γ • x₀) :=
      (cs.dist_eq_wordProd_of_isStrictGalleryChain_of_isReduced (hL_geod v hvL) hp).symm
    have hv'_prod : cs.wordProd v' = δ x₀ (γ' • x₀) :=
      (cs.dist_eq_wordProd_of_isStrictGalleryChain_of_isReduced (hL_geod v' hv'L) hp').symm
    have hdist_yy' : cs.chamberDist δ (γ • x₀) (γ' • x₀) ≤ 2 * D₀ + 1 := by
      have h := (hact γ).chamberDist_eq x₀ (σ.val • x₀)
      simp only [MulAction.toPerm_apply] at h
      rw [hγ', mul_smul, h]
      exact σ.property
    have hgal := cs.chamberDist_getD_le_right hL_geod hL_surj hL_right x₀ (2 * D₀ + 1)
      hdist_yy' hvL hv_prod hp hv'L hv'_prod hp' i
    have hmax : max 1 (2 * D₀ + 1) = 2 * D₀ + 1 := by omega
    rw [hmax] at hgal
    have hb1 := hb i
    dsimp only [D₀, genSet, u, u'] at hdist_u ht1 ht2 hb1 hb2 hwl hgal ⊢
    omega
  · intro σ γ γ' hγ' w hw hwg w' hw' hw'g i
    obtain ⟨v, p, hvL, -, hp, hb⟩ := cs.wordFSA_accepts_gallery_iff hΓ x₀ hL_geod D_L hDL w hw
    obtain ⟨v', p', hv'L, -, hp', hb'⟩ :=
      cs.wordFSA_accepts_gallery_iff hΓ x₀ hL_geod D_L hDL w' hw'
    rw [hwg] at hp hb
    rw [hw'g] at hp' hb'
    let u := ((w.take i).map Subtype.val).prod
    let u' := ((w'.take i).map Subtype.val).prod
    have hassoc : u⁻¹ * σ.val⁻¹ * u' = (σ.val * u)⁻¹ * u' := by simp [mul_assoc]
    rw [hassoc]
    have hwl := (cs.wordLength_le_of_swiatkowskiGenSet hΓ x₀ ((σ.val * u)⁻¹ * u')).2
    have hdist_u : cs.chamberDist δ x₀ (((σ.val * u)⁻¹ * u') • x₀) =
        cs.chamberDist δ (σ.val • (u • x₀)) (u' • x₀) := by
      rw [mul_smul, ← (hact (σ.val * u)).chamberDist_eq]
      simp only [MulAction.toPerm_apply, smul_inv_smul, mul_smul]
    have ht1 := cs.chamberDist_triangle δ (σ.val • (u • x₀)) (σ.val • p.getD i (γ • x₀)) (u' • x₀)
    have ht2 := cs.chamberDist_triangle δ (σ.val • p.getD i (γ • x₀)) (p'.getD i (γ' • x₀))
        (u' • x₀)
    have hb1 : cs.chamberDist δ (σ.val • (u • x₀)) (σ.val • p.getD i (γ • x₀)) ≤ D₀ := by
      have h := (hact σ.val).chamberDist_eq (u • x₀) (p.getD i (γ • x₀))
      simp only [MulAction.toPerm_apply] at h
      rw [h]
      exact hb i
    have hb2 : cs.chamberDist δ (p'.getD i (γ' • x₀)) (u' • x₀) ≤ D₀ := by
      rw [cs.chamberDist_comm]; exact hb' i
    let θ := (hact σ.val).diagramEquiv
    have hvθL : v.map θ ∈ L := hL_aut θ (hact σ.val).isDiagramAutomorphism_diagramEquiv v hvL
    let q := p.map fun c ↦ σ.val • c
    have hq_gal : cs.IsStrictGalleryChain δ (v.map θ) (σ.val • x₀) (γ' • x₀) q := by
      have hq0 : cs.IsStrictGalleryChain δ (v.map θ) (σ.val • x₀) (σ.val • (γ • x₀)) q := by
        have hlen_Aux : ∀ (v₀ : List B) (c₀ : C) (p₀ : List C),
            cs.IsStrictGalleryChain δ v₀ c₀ (γ • x₀) p₀ →
            cs.IsStrictGalleryChain δ (v₀.map θ) (σ.val • c₀) (σ.val • (γ • x₀))
              (p₀.map fun c ↦ σ.val • c) := by
          intro v₀
          induction v₀ with
          | nil =>
            intro c₀ p₀ hp₀
            rcases (cs.isStrictGalleryChain_nil _ _ _ _).mp hp₀ with ⟨rfl, rfl⟩
            exact (cs.isStrictGalleryChain_nil _ _ _ _).mpr ⟨rfl, rfl⟩
          | cons j v'' ihv =>
            intro c₀ p₀ hp₀
            rcases (cs.isStrictGalleryChain_cons _ _ _ _ _ _).mp hp₀ with ⟨z, tail, rfl, hxz, htail⟩
            refine (cs.isStrictGalleryChain_cons _ _ _ _ _ _).mpr ⟨σ.val • z, tail.map (σ.val • ·),
              rfl, ?_, ihv z tail htail⟩
            have hmap := (hact σ.val).map_dist c₀ z
            simp only [MulAction.toPerm_apply] at hmap
            rw [cs.simpleAdj_iff, hmap, cs.simpleAdj_iff.mp hxz, cs.diagramAut_simple]
        exact hlen_Aux v x₀ p hp
      rwa [← mul_smul, ← hγ'] at hq0
    have hq_getD : q.getD i (γ' • x₀) = σ.val • p.getD i (γ • x₀) := by
      have hplen : p.length = v.length + 1 := by
        have hlen_Aux : ∀ (v₀ : List B) (c₀ : C) (p₀ : List C),
            cs.IsStrictGalleryChain δ v₀ c₀ (γ • x₀) p₀ → p₀.length = v₀.length + 1 := by
          intro v₀
          induction v₀ with
          | nil =>
            intro c₀ p₀ hp₀
            rcases (cs.isStrictGalleryChain_nil _ _ _ _).mp hp₀ with ⟨rfl, -⟩
            rfl
          | cons j v'' ihv =>
            intro c₀ p₀ hp₀
            rcases (cs.isStrictGalleryChain_cons _ _ _ _ _ _).mp hp₀ with ⟨z, tail, rfl, -, htail⟩
            simp [ihv z tail htail]
        exact hlen_Aux v x₀ p hp
      by_cases hi : i < p.length
      · simp [q, List.getD_eq_getElem?_getD, hi]
      · have hge : p.length ≤ i := by omega
        have h1 : p.getD i (γ • x₀) = γ • x₀ := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none]
        have h2 : q.getD i (γ' • x₀) = γ' • x₀ := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [q, hge]),
            Option.getD_none]
        rw [h1, h2, ← mul_smul, ← hγ']
    have hvθ_prod : cs.wordProd (v.map θ) = δ (σ.val • x₀) (γ' • x₀) :=
      (cs.dist_eq_wordProd_of_isStrictGalleryChain_of_isReduced (hL_geod _ hvθL) hq_gal).symm
    have hv'_prod : cs.wordProd v' = δ x₀ (γ' • x₀) :=
      (cs.dist_eq_wordProd_of_isStrictGalleryChain_of_isReduced (hL_geod v' hv'L) hp').symm
    have hdist_xx' : cs.chamberDist δ (σ.val • x₀) x₀ ≤ 2 * D₀ + 1 := by
      rw [cs.chamberDist_comm]; exact σ.property
    have hgal := cs.chamberDist_getD_le_left hL_geod hL_surj hL_left (γ' • x₀) (2 * D₀ + 1)
      hdist_xx' hvθL hvθ_prod hq_gal hv'L hv'_prod hp' i
    rw [hq_getD] at hgal
    have hmax : max 1 (2 * D₀ + 1) = 2 * D₀ + 1 := by omega
    rw [hmax] at hgal
    dsimp only [D₀, genSet, u, u'] at hdist_u ht1 ht2 hb1 hb2 hwl hgal ⊢
    omega

/-- **Świątkowski's Biautomaticity Transfer Theorem (`Swiatkowski_2006, Thm 6.7`)**: every uniform
building lattice `Γ` on a nonempty Weyl-distance building `(C, δ)` of finite rank `B` is
biautomatic whenever `(W, S)` admits a regular, geodesic, surjective, diagram-automorphism-invariant
biautomatic language `L`. -/
theorem isBiautomatic_of_isUniformBuildingLattice_of_diagramAut_invariant
    {δ : C → C → W} [cs.IsWeylBuilding δ] [Nonempty C] [Finite B]
    {Γ : Type*} [Group Γ] [MulAction Γ C] (hΓ : cs.IsUniformBuildingLattice δ Γ)
    {L : Language B} (hL_reg : L.IsRegular)
    (hL_geod : ∀ v ∈ L, cs.IsReduced v)
    (hL_surj : ∀ w : W, ∃ v ∈ L, cs.wordProd v = w)
    (hL_aut : ∀ (θ : Equiv.Perm B), M.IsDiagramAutomorphism θ → ∀ v ∈ L, v.map θ ∈ L)
    {K₁ K₂ : ℕ}
    (hL_right : ∀ (s : B) (w w' : W), w' = w * cs.simple s →
      ∀ v ∈ L, cs.wordProd v = w → ∀ v' ∈ L, cs.wordProd v' = w' →
      ∀ i : ℕ, cs.length ((cs.wordProd (v.take i))⁻¹ * cs.wordProd (v'.take i)) ≤ K₁)
    (hL_left : ∀ (s : B) (w w' : W), w' = cs.simple s * w →
      ∀ v ∈ L, cs.wordProd v = w → ∀ v' ∈ L, cs.wordProd v' = w' →
      ∀ i : ℕ,
        cs.length ((cs.wordProd (v.take i))⁻¹ * cs.simple s * cs.wordProd (v'.take i)) ≤ K₂) :
    Group.IsBiautomatic Γ := by
  obtain ⟨x₀⟩ := ‹Nonempty C›
  obtain ⟨σ_L, hfin, D_L, hDL⟩ := hL_reg
  let _ : Fintype σ_L := hfin
  let _ : Finite (MulAction.orbitRel.Quotient Γ C) := (cs.isUniformBuildingLattice_iff.mp hΓ).2.1
  let D₀ := cs.swiatkowskiOrbRadius (Γ := Γ) C δ x₀
  let genSet := cs.swiatkowskiGenSet δ Γ x₀ D₀
  exact ⟨genSet, (cs.swiatkowskiWordFSA hΓ x₀ D_L).accepts,
    2 * D₀ + (2 * D₀ + 1) * (2 * K₁) + 1,
    2 * D₀ + (2 * D₀ + 1) * (2 * K₂) + 1,
    cs.isBiautomaticStructure_swiatkowski hΓ x₀ hL_geod hL_surj hL_aut hL_right hL_left D_L hDL⟩

/-- **Thick non-vacuity witness**: applying Świątkowski's transfer theorem to `Equiv.Perm (Fin 3)`
acting on the rank-one thick building `(Fin 3, rankOneThickDist)` proves `Equiv.Perm (Fin 3)` is
biautomatic. -/
theorem swiatkowski_rankOneThickDist_witness :
    Group.IsBiautomatic (Equiv.Perm (Fin 3)) := by
  let cs := TauCeti.permCoxeterSystem 2
  let L : Language (Fin 1) := {v | v.length ≤ 1}
  let D : DFA (Fin 1) (Fin 3) :=
    { step := fun q _ ↦
        match q with
        | ⟨0, _⟩ => ⟨1, by omega⟩
        | ⟨1, _⟩ => ⟨2, by omega⟩
        | ⟨2, _⟩ => ⟨2, by omega⟩
      start := ⟨0, by omega⟩
      accept := {⟨0, by omega⟩, ⟨1, by omega⟩} }
  have htrap : ∀ w : List (Fin 1), D.evalFrom ⟨2, by omega⟩ w = ⟨2, by omega⟩ := by
    intro w; induction w with
    | nil => rfl
    | cons _ _ ih => exact ih
  have hDL : D.accepts = L := by
    ext v
    rw [DFA.mem_accepts, DFA.eval]
    change D.evalFrom ⟨0, by omega⟩ v ∈
      ({⟨0, by omega⟩, ⟨1, by omega⟩} : Set (Fin 3)) ↔ v.length ≤ 1
    cases v with
    | nil => simp [D]
    | cons a v =>
      cases v with
      | nil => simp [D]
      | cons b v =>
        have h2 : D.evalFrom ⟨0, by omega⟩ (a :: b :: v) = ⟨2, by omega⟩ := by
          rw [DFA.evalFrom_cons, DFA.evalFrom_cons]; exact htrap v
        rw [h2]; simp
  refine cs.isBiautomatic_of_isUniformBuildingLattice_of_diagramAut_invariant
    CoxeterSystem.isUniformBuildingLattice_rankOneThickDist
    ⟨Fin 3, inferInstance, D, hDL⟩ ?_ ?_ ?_ (K₁ := 2) (K₂ := 3) ?_ ?_
  · intro v hv
    have hvlen : v.length ≤ 1 := hv
    cases v with
    | nil => rw [IsReduced, cs.wordProd_nil, cs.length_one]; rfl
    | cons a v =>
      cases v with
      | nil => rw [IsReduced, cs.wordProd_singleton, cs.length_simple]; rfl
      | cons _ _ => simp at hvlen
  · intro w
    let a : Fin (2 - 1) := ⟨0, by omega⟩
    have huniv : ({1, cs.simple a} : Finset (Equiv.Perm (Fin 2))) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_pair (cs.simple_ne_one a).symm]
      decide
    have hw_mem : w ∈ ({1, cs.simple a} : Finset (Equiv.Perm (Fin 2))) := by
      rw [huniv]; exact Finset.mem_univ w
    rcases Finset.mem_insert.mp hw_mem with rfl | h1
    · exact ⟨[], by change ([] : List (Fin 1)).length ≤ 1; simp, by rw [cs.wordProd_nil]⟩
    · rw [Finset.mem_singleton] at h1
      exact ⟨[a], by change ([a] : List (Fin 1)).length ≤ 1; simp,
        by rw [cs.wordProd_singleton, h1]⟩
  · intro θ _ v hv
    change (v.map θ).length ≤ 1
    have hvlen : v.length ≤ 1 := hv
    simpa using hvlen
  · intro s w w' _ v hv _ v' hv' _ i
    have hvlen : v.length ≤ 1 := hv
    have hv'len : v'.length ≤ 1 := hv'
    have h1 : cs.length (cs.wordProd (v.take i)) ≤ 1 :=
      (cs.length_wordProd_le _).trans (by simp; omega)
    have h2 : cs.length (cs.wordProd (v'.take i)) ≤ 1 :=
      (cs.length_wordProd_le _).trans (by simp; omega)
    have htri := cs.length_mul_le (cs.wordProd (v.take i))⁻¹ (cs.wordProd (v'.take i))
    rw [cs.length_inv] at htri
    omega
  · intro s w w' _ v hv _ v' hv' _ i
    have hvlen : v.length ≤ 1 := hv
    have hv'len : v'.length ≤ 1 := hv'
    have h1 : cs.length (cs.wordProd (v.take i)) ≤ 1 :=
      (cs.length_wordProd_le _).trans (by simp; omega)
    have h2 : cs.length (cs.wordProd (v'.take i)) ≤ 1 :=
      (cs.length_wordProd_le _).trans (by simp; omega)
    have ht1 := cs.length_mul_le ((cs.wordProd (v.take i))⁻¹ * cs.simple s)
      (cs.wordProd (v'.take i))
    have ht2 := cs.length_mul_le (cs.wordProd (v.take i))⁻¹ (cs.simple s)
    rw [cs.length_inv, cs.length_simple] at ht2
    omega

/-- **Infinite thin building witness**: for any infinite dihedral Coxeter system
`cs : CoxeterSystem CoxeterMatrix.infiniteDihedral W`, any regular, geodesic, surjective,
diagram-automorphism-invariant biautomatic language transfers along the thin Coxeter building
`(W, cs.thinDist)` to a biautomatic structure on `W`. -/
theorem swiatkowski_infiniteDihedral_witness
    (cs : CoxeterSystem CoxeterMatrix.infiniteDihedral W)
    {L : Language (Fin 2)} (hL_reg : L.IsRegular)
    (hL_geod : ∀ v ∈ L, cs.IsReduced v)
    (hL_surj : ∀ w : W, ∃ v ∈ L, cs.wordProd v = w)
    (hL_aut : ∀ (θ : Equiv.Perm (Fin 2)),
      CoxeterMatrix.IsDiagramAutomorphism CoxeterMatrix.infiniteDihedral θ →
        ∀ v ∈ L, v.map θ ∈ L)
    {K₁ K₂ : ℕ}
    (hL_right : ∀ (s : Fin 2) (w w' : W), w' = w * cs.simple s →
      ∀ v ∈ L, cs.wordProd v = w → ∀ v' ∈ L, cs.wordProd v' = w' →
      ∀ i : ℕ, cs.length ((cs.wordProd (v.take i))⁻¹ * cs.wordProd (v'.take i)) ≤ K₁)
    (hL_left : ∀ (s : Fin 2) (w w' : W), w' = cs.simple s * w →
      ∀ v ∈ L, cs.wordProd v = w → ∀ v' ∈ L, cs.wordProd v' = w' →
      ∀ i : ℕ,
        cs.length ((cs.wordProd (v.take i))⁻¹ * cs.simple s * cs.wordProd (v'.take i)) ≤ K₂) :
    Group.IsBiautomatic W :=
  cs.isBiautomatic_of_isUniformBuildingLattice_of_diagramAut_invariant
    cs.isUniformBuildingLattice_thinDist hL_reg hL_geod hL_surj hL_aut hL_right hL_left

end SwiatkowskiTheorem

end CoxeterSystem
