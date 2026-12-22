module

public import PaperLib.GroupTheory.RightAngledArtin.OuterAut.Basic

import PaperLib.GroupTheory.RightAngledArtin.Centralizer
import PaperLib.GroupTheory.RightAngledArtin.ConjugacyInvariance
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Wade--Brück Finite-Index Criterion and Quotient Structure of Pure Symmetric Outer Automorphisms

For a simple graph `Γ : SimpleGraph V` on an arbitrary vertex type `V`, this module proves the
Wade--Brück finite-index criterion and exact quotient semidirect product theorem for the pure
symmetric outer automorphism group `PSO(A(Γ)) ≤ Out(A(Γ))` (Wade--Brück, *Glasgow Math. J.* 65
(2023), 573--581, Appendix A), strictly under standard Lean axioms directly from Servatius's
centralizer theorem (`PaperLib.GroupTheory.RightAngledArtin.Centralizer`), block decomposition,
cyclically reduced normal forms, and conjugacy invariance.

Specifically, for a finite simple graph `Γ`:
- `HasNoTransvections Γ` holds iff `∀ v w : V, Γ.neighborSet v ⊆ closedStar Γ w → v = w`.
- Under `HasNoTransvections Γ`, every automorphism of `A(Γ)` factors as an element of the signed
  graph-automorphism semidirect product `(ℤ/2ℤ)^V ⋊ Aut(Γ)` times a pure symmetric automorphism
  (`aut_eq_mul_pureSymmetricAutSubgroup`).
- Consequently, `PSA(A(Γ)) ⊴ Aut(A(Γ))`, `PSO(A(Γ)) ⊴ Out(A(Γ))`, the quotient
  `Out(A(Γ)) ⧸ PSO(A(Γ))` is canonically isomorphic to `(ℤ/2ℤ)^V ⋊ Aut(Γ)`
  (`quotientPureSymmetricOuterEquivSemidirect`), simplifying to `(ℤ/2ℤ)^V` when `Aut(Γ)` is
  trivial (`quotientPureSymmetricOuterEquivZModOfSubsingletonAut`), and
  `[Out(A(Γ)) : PSO(A(Γ))] = 2 ^ Nat.card V * Nat.card (Γ ≃g Γ) < ∞`.
- Conversely, for an arbitrary (possibly infinite) graph `Γ`, any transvection pair `u ≠ v` with
  `Γ.neighborSet u ⊆ closedStar Γ v` yields infinitely many distinct cosets of `PSO(A(Γ))`
  (`not_finiteIndex_pureSymmetricOuterSubgroup_of_exists_transvection`).
- Combining both directions yields `finiteIndex_pureSymmetricOuterSubgroup_iff_hasNoTransvections`.
- Finally, the countably infinite disjoint union of `5`-cycles `infiniteC5Union` on `ℕ × ZMod 5`
  has no transvections yet `[Out(A(Γ)) : PSO(A(Γ))] = ∞`, proving sharpness of finiteness.

## Main declarations

- `SimpleGraph.RightAngledArtinGroup.HasNoTransvections`,
  `SimpleGraph.RightAngledArtinGroup.hasNoTransvections_def`,
  `SimpleGraph.RightAngledArtinGroup.hasNoTransvections_iff`,
  `SimpleGraph.RightAngledArtinGroup.HasNoTransvections.congr`: the no-transvections predicate and
  isomorphism invariance.
- `SimpleGraph.RightAngledArtinGroup.aut_eq_mul_pureSymmetricAutSubgroup`,
  `SimpleGraph.RightAngledArtinGroup.normal_pureSymmetricAutSubgroup_of_hasNoTransvections`,
  `SimpleGraph.RightAngledArtinGroup.normal_pureSymmetricOuterSubgroup_of_hasNoTransvections`:
  semidirect-product factorization and normality of `PSA(A(Γ))` and `PSO(A(Γ))`.
- `SimpleGraph.RightAngledArtinGroup.quotientPureSymmetricOuterEquivSemidirect`,
  `SimpleGraph.RightAngledArtinGroup.quotientPureSymmetricOuterEquivZModOfSubsingletonAut`,
  `SimpleGraph.RightAngledArtinGroup.index_pureSymmetricOuterSubgroup_of_hasNoTransvections`,
  `SimpleGraph.RightAngledArtinGroup.index_pureSymmetricOuterSubgroup_of_subsingleton_aut`,
  `SimpleGraph.RightAngledArtinGroup.finiteIndex_pureSymmetricOuterSubgroup_of_hasNoTransvections`:
  exact quotient isomorphisms and index formulas under `HasNoTransvections Γ`.
- `SimpleGraph.RightAngledArtinGroup.\
  not_finiteIndex_pureSymmetricOuterSubgroup_of_exists_transvection`,
  `SimpleGraph.RightAngledArtinGroup.\
  index_pureSymmetricOuterSubgroup_eq_zero_of_exists_transvection`,
  `SimpleGraph.RightAngledArtinGroup.finiteIndex_pureSymmetricOuterSubgroup_iff_hasNoTransvections`:
  transvection infinite-index converse and finite-index characterization.
- `SimpleGraph.RightAngledArtinGroup.infiniteC5Union`,
  `SimpleGraph.RightAngledArtinGroup.hasNoTransvections_infiniteC5Union`,
  `SimpleGraph.RightAngledArtinGroup.not_finiteIndex_pureSymmetricOuterSubgroup_infiniteC5Union`:
  sharpness counterexample showing finiteness of `V` is necessary.

## References

* Manuel Wiedmer, *Right-angled Artin groups as finite-index subgroups of their outer
  automorphism groups*, arXiv:2209.02033 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace SimpleGraph

namespace RightAngledArtinGroup

section NoTransvections

variable {V : Type*}

/-- A simple graph `Γ` has no transvections if no vertex link is contained in another vertex's
closed star: `∀ v w, lk(v) ⊆ st(w) → v = w`. -/
@[expose] def HasNoTransvections (Γ : SimpleGraph V) : Prop :=
  ∀ v w : V, Γ.neighborSet v ⊆ closedStar Γ w → v = w

/-- Definitional unfolding of `SimpleGraph.RightAngledArtinGroup.HasNoTransvections`. -/
theorem hasNoTransvections_def (Γ : SimpleGraph V) :
    HasNoTransvections Γ = ∀ v w : V, Γ.neighborSet v ⊆ closedStar Γ w → v = w := rfl

/-- Characterization of `SimpleGraph.RightAngledArtinGroup.HasNoTransvections`. -/
@[simp, grind =]
theorem hasNoTransvections_iff {Γ : SimpleGraph V} :
    HasNoTransvections Γ ↔ ∀ v w : V, Γ.neighborSet v ⊆ closedStar Γ w → v = w := Iff.rfl

/-- `HasNoTransvections` is invariant under graph isomorphisms. -/
theorem HasNoTransvections.congr {W : Type*} {Γ : SimpleGraph V} {Δ : SimpleGraph W}
    (hΓ : HasNoTransvections Γ) (e : Γ ≃g Δ) : HasNoTransvections Δ := by
  intro v w hsub
  have hsub' : Γ.neighborSet (e.symm v) ⊆ closedStar Γ (e.symm w) := by
    intro u hu
    have h1 : Δ.Adj v (e u) := by
      simpa [e.apply_symm_apply] using (e.map_rel_iff (a := e.symm v) (b := u)).mpr hu
    rcases mem_closedStar_iff.mp (hsub h1) with hEq | hadj
    · exact mem_closedStar_iff.mpr (Or.inl (by simpa using congrArg e.symm hEq))
    · refine mem_closedStar_iff.mpr (Or.inr ?_)
      have h2 := (e.symm.map_rel_iff (a := w) (b := e u)).mpr hadj
      simpa using h2
  have hEq := hΓ (e.symm v) (e.symm w) hsub'
  exact e.symm.injective hEq

end NoTransvections

section WadeBruckDecomposition

variable {V : Type*}

/-! ### Step 1: Center of the centralizer of a vertex generator -/

private lemma universalVerts_induce_neighborSet_eq_empty {Γ : SimpleGraph V}
    (hΓ : HasNoTransvections Γ) (v : V) :
    (Γ.induce (Γ.neighborSet v)).universalVerts = ∅ := by
  ext ⟨w, hw⟩
  simp only [Set.mem_empty_iff_false, iff_false]
  intro huniv
  have hsub : Γ.neighborSet v ⊆ closedStar Γ w := by
    intro u hu
    by_cases huw : u = w
    · exact mem_closedStar_iff.mpr (Or.inl huw)
    · have hne : (⟨w, hw⟩ : Γ.neighborSet v) ≠ ⟨u, hu⟩ := fun h ↦
        huw (congrArg Subtype.val h).symm
      exact mem_closedStar_iff.mpr (Or.inr (huniv hne))
  have hvw : v = w := hΓ v w hsub
  exact Γ.loopless.irrefl v (hvw ▸ hw)

private lemma mem_center_centralizer_raagGen_iff {Γ : SimpleGraph V}
    (hΓ : HasNoTransvections Γ) (v : V)
    (y : Subgroup.centralizer ({Γ.raagGen v} : Set Γ.RightAngledArtinGroup)) :
    y ∈ Subgroup.center (Subgroup.centralizer ({Γ.raagGen v} : Set Γ.RightAngledArtinGroup)) ↔
      y ∈ Subgroup.zpowers (⟨Γ.raagGen v,
        Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩ :
          Subgroup.centralizer ({Γ.raagGen v} : Set Γ.RightAngledArtinGroup)) := by
  let S : Set Γ.RightAngledArtinGroup := {Γ.raagGen v}
  let g₀ : Subgroup.centralizer S := ⟨Γ.raagGen v, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩
  let e := (MulEquiv.subgroupCongr (by simp [S] :
      Subgroup.centralizer S = Subgroup.centralizer ({Γ.raagGen v ^ (1 : ℤ)} : Set _))).trans
    (centralizerRaagGenZpowEquivProd (Γ := Γ) (w := v) Int.one_ne_zero)
  have he_g₀ : e g₀ = (.ofAdd 1, 1) :=
    centralizerRaagGenZpowEquivProd_raagGen_self (Γ := Γ) (w := v) Int.one_ne_zero
  have hZbot : Subgroup.center (Γ.induce (Γ.neighborSet v)).RightAngledArtinGroup = ⊥ :=
    center_eq_bot_iff.mpr (universalVerts_induce_neighborSet_eq_empty hΓ v)
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · have hpair : e y ∈ Subgroup.center
        (Multiplicative ℤ × (Γ.induce (Γ.neighborSet v)).RightAngledArtinGroup) := by
      rw [Subgroup.mem_center_iff]
      intro p
      have h := Subgroup.mem_center_iff.mp hy (e.symm p)
      simpa using congrArg e h
    have hsnd : (e y).2 ∈ Subgroup.center (Γ.induce (Γ.neighborSet v)).RightAngledArtinGroup := by
      rw [Subgroup.mem_center_iff]
      intro c
      have h := Subgroup.mem_center_iff.mp hpair (1, c)
      exact congrArg Prod.snd h
    rw [hZbot, Subgroup.mem_bot] at hsnd
    refine Subgroup.mem_zpowers_iff.mpr ⟨(e y).1.toAdd, ?_⟩
    apply e.injective
    rw [map_zpow, he_g₀]
    ext
    · simp
    · simp [hsnd]
  · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    rw [Subgroup.mem_center_iff]
    intro x
    apply e.injective
    rw [map_mul, map_mul, map_zpow, he_g₀]
    apply Prod.ext
    · exact mul_comm _ _
    · simp

/-! ### Step 2: Cyclically reduced conjugates of `φ(v)` are single root blocks -/

private lemma center_centralizer_conj_aut {Γ : SimpleGraph V}
    (hΓ : HasNoTransvections Γ) (φ : MulAut Γ.RightAngledArtinGroup) (v : V)
    (h : Γ.RightAngledArtinGroup) :
    let x := h⁻¹ * φ (Γ.raagGen v) * h
    ∀ y : Subgroup.centralizer ({x} : Set Γ.RightAngledArtinGroup),
      y ∈ Subgroup.center (Subgroup.centralizer ({x} : Set Γ.RightAngledArtinGroup)) ↔
        y ∈ Subgroup.zpowers (⟨x, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩ :
          Subgroup.centralizer ({x} : Set Γ.RightAngledArtinGroup)) := by
  intro x y
  let e : Subgroup.centralizer ({Γ.raagGen v} : Set Γ.RightAngledArtinGroup) ≃*
      Subgroup.centralizer ({x} : Set Γ.RightAngledArtinGroup) :=
    { toFun := fun z ↦ ⟨h⁻¹ * φ z.val * h, Subgroup.mem_centralizer_singleton_iff.mpr <| by
        have hz := congrArg φ (Subgroup.mem_centralizer_singleton_iff.mp z.property)
        simp only [map_mul] at hz
        calc h⁻¹ * φ z.val * h * (h⁻¹ * φ (Γ.raagGen v) * h)
            = h⁻¹ * (φ z.val * φ (Γ.raagGen v)) * h := by group
          _ = h⁻¹ * (φ (Γ.raagGen v) * φ z.val) * h := by rw [hz]
          _ = h⁻¹ * φ (Γ.raagGen v) * h * (h⁻¹ * φ z.val * h) := by group⟩
      invFun := fun z ↦ ⟨φ.symm (h * z.val * h⁻¹), Subgroup.mem_centralizer_singleton_iff.mpr <| by
        have hz := Subgroup.mem_centralizer_singleton_iff.mp z.property
        have h1 : h * z.val * h⁻¹ * φ (Γ.raagGen v) = φ (Γ.raagGen v) * (h * z.val * h⁻¹) := by
          have h2 := congrArg (fun a ↦ h * a * h⁻¹) hz
          simpa [x, mul_assoc] using h2
        simpa [commute_iff_eq, map_mul] using congrArg φ.symm h1⟩
      left_inv := fun z ↦ Subtype.ext (by simp [mul_assoc])
      right_inv := fun z ↦ Subtype.ext (by simp [mul_assoc])
      map_mul' := fun z₁ z₂ ↦ Subtype.ext (by simp [map_mul, mul_assoc]) }
  have he_gen : e ⟨Γ.raagGen v, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩ =
      ⟨x, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩ := rfl
  have hmem_iff : y ∈ Subgroup.center _ ↔ e.symm y ∈ Subgroup.center _ := by
    simp only [Subgroup.mem_center_iff]
    refine ⟨fun hy z ↦ ?_, fun hy z ↦ ?_⟩
    · simpa using congrArg e.symm (hy (e z))
    · simpa using congrArg e (hy (e.symm z))
  rw [hmem_iff, mem_center_centralizer_raagGen_iff hΓ v (e.symm y)]
  simp only [Subgroup.mem_zpowers_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩
  · have h1 := congrArg e hk
    simpa [map_zpow, he_gen] using h1
  · apply e.injective
    simpa [map_zpow, he_gen] using hk

private lemma single_block_of_center_centralizer_eq_zpowers {Γ : SimpleGraph V}
    {x : Γ.RightAngledArtinGroup} (hx_cyc : IsCyclicallyReduced Γ x) (hx_ne : x ≠ 1)
    (hZ : ∀ y : Subgroup.centralizer ({x} : Set Γ.RightAngledArtinGroup),
      y ∈ Subgroup.center (Subgroup.centralizer ({x} : Set Γ.RightAngledArtinGroup)) ↔
        y ∈ Subgroup.zpowers (⟨x, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩ :
          Subgroup.centralizer ({x} : Set Γ.RightAngledArtinGroup))) :
    IsRootElement Γ x ∧ ((Γᶜ).induce (support x : Set V)).Connected := by
  classical
  obtain ⟨ℓ, b, t, ht_pos, _, hb_root, hb_conn, hb_disj, hb_supp, hb_adj, hb_comm, hx_eq⟩ :=
    blockDecomposition_of_isCyclicallyReduced hx_cyc
  have hℓ_ne : ℓ ≠ 0 := by
    intro h0
    subst h0
    rw [List.finRange_zero, List.map_nil, List.prod_nil] at hx_eq
    exact hx_ne hx_eq
  have ht_ne : ∀ i, (t i : ℤ) ≠ 0 := fun i ↦ Int.natCast_ne_zero.mpr (by have := ht_pos i; omega)
  have hx_eq_zpow : x = ((List.finRange ℓ).map (fun i ↦ b i ^ (t i : ℤ))).prod := by
    simpa [zpow_natCast] using hx_eq
  let e := centralizerEquivProd hx_cyc ht_ne hb_root hb_conn hb_disj hb_supp hb_adj hb_comm
    hx_eq_zpow
  let tVec : Fin ℓ → Multiplicative ℤ := fun i ↦ Multiplicative.ofAdd (t i : ℤ)
  have he_x : e ⟨x, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩ = (tVec, 1) := by
    apply e.symm.injective
    rw [MulEquiv.symm_apply_apply]
    apply Subtype.ext
    rw [centralizerEquivProd_symm_apply]
    simp [tVec, hx_eq_zpow]
  let i₀ : Fin ℓ := ⟨0, Nat.pos_of_ne_zero hℓ_ne⟩
  let m₀ : Fin ℓ → Multiplicative ℤ := fun i ↦ if i = i₀ then Multiplicative.ofAdd 1 else 1
  have hm₀_center : (m₀, (1 : (Γ.induce (centralizerVerts Γ x)).RightAngledArtinGroup)) ∈
      Subgroup.center
        ((Fin ℓ → Multiplicative ℤ) × (Γ.induce (centralizerVerts Γ x)).RightAngledArtinGroup) := by
    rw [Subgroup.mem_center_iff]
    intro p
    ext i
    · exact mul_comm (a := p.1 i) (m₀ i)
    · simp
  have he_symm_center : e.symm (m₀, 1) ∈
      Subgroup.center (Subgroup.centralizer ({x} : Set Γ.RightAngledArtinGroup)) := by
    rw [Subgroup.mem_center_iff]
    intro z
    apply e.injective
    simpa using Subgroup.mem_center_iff.mp hm₀_center (e z)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp ((hZ (e.symm (m₀, 1))).mp he_symm_center)
  have hk_prod := congrArg e hk
  rw [map_zpow, he_x, MulEquiv.apply_symm_apply] at hk_prod
  have hk_fst : ∀ i : Fin ℓ, k * (t i : ℤ) = (m₀ i).toAdd := fun i ↦ by
    have hi := congrArg (fun p : (Fin ℓ → Multiplicative ℤ) × _ ↦ (p.1 i).toAdd) hk_prod
    simpa [tVec] using hi
  have hk_i₀ : k * (t i₀ : ℤ) = 1 := by simpa [m₀] using hk_fst i₀
  have ht_i₀_pos : (1 : ℤ) ≤ (t i₀ : ℤ) := by exact_mod_cast ht_pos i₀
  have ht_i₀ : t i₀ = 1 := by
    have hmul : k * (t i₀ : ℤ) = 1 := hk_i₀
    have hk_pos : 0 < k := by nlinarith
    have hle : (t i₀ : ℤ) ≤ 1 := by nlinarith
    have : (t i₀ : ℤ) = 1 := le_antisymm hle ht_i₀_pos
    exact_mod_cast this
  have hk_one : k = 1 := by rw [ht_i₀] at hk_i₀; simpa using hk_i₀
  have hℓ_one : ℓ = 1 := by
    by_contra hne
    have hlt : 1 < ℓ := by omega
    let i₁ : Fin ℓ := ⟨1, hlt⟩
    have hi₁_ne : i₁ ≠ i₀ := fun h ↦ one_ne_zero (congrArg Fin.val h)
    have h0 := hk_fst i₁
    simp only [m₀, hi₁_ne, ↓reduceIte, toAdd_one, hk_one, one_mul] at h0
    have hpos := ht_pos i₁
    omega
  subst hℓ_one
  have hx_eq_b : x = b i₀ := by
    have h0 : i₀ = 0 := Subsingleton.elim _ _
    rw [h0] at ht_i₀
    rw [hx_eq, h0, List.finRange_succ, List.finRange_zero]
    simp [ht_i₀]
  rw [hx_eq_b]
  exact ⟨hb_root i₀, hb_conn i₀⟩

/-! ### Step 3: Adjacency forces `supp(x_w) ⊆ Z(x_v)` -/

private lemma syllableShuffleEquiv_filter {Γ : SimpleGraph V} (p : Syllable V → Bool)
    {W₁ W₂ : List (Syllable V)} (h : SyllableShuffleEquiv Γ W₁ W₂) :
    SyllableShuffleEquiv Γ (W₁.filter p) (W₂.filter p) := by
  rw [syllableShuffleEquiv_def] at h
  induction h with
  | rel _ _ hstep =>
    cases hstep with
    | swap pre suf s t hadj =>
      simp only [List.filter_append, List.filter_cons]
      cases hs : p s <;> cases ht : p t <;> simp only [↓reduceIte, Bool.false_eq_true]
      · exact SyllableShuffleEquiv.refl _
      · exact SyllableShuffleEquiv.refl _
      · exact SyllableShuffleEquiv.refl _
      · exact SyllableShuffleEquiv.of_step
          (SyllableShuffleStep.swap (pre.filter p) (suf.filter p) s t hadj)
  | refl _ => exact SyllableShuffleEquiv.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma isCyclicallyReducedSyllableWord_append_of_adj {Γ : SimpleGraph V}
    {W₁ W₂ : List (Syllable V)}
    (hW₁ : IsCyclicallyReducedSyllableWord Γ W₁)
    (hW₂ : IsCyclicallyReducedSyllableWord Γ W₂)
    (hadj : ∀ a ∈ W₁, ∀ b ∈ W₂, Γ.Adj a.1 b.1) :
    IsCyclicallyReducedSyllableWord Γ (W₁ ++ W₂) := by
  classical
  have hne : ∀ a ∈ W₁, ∀ b ∈ W₂, a.1 ≠ b.1 := fun a ha b hb ↦ (hadj a ha b hb).ne
  have hred : IsReducedSyllableWord Γ (W₁ ++ W₂) := by
    rw [isReducedSyllableWord_iff]
    intro i j hij hEq
    by_cases hi : i.val < W₁.length <;> by_cases hj : j.val < W₁.length
    · have hi' : (W₁ ++ W₂)[i] = W₁[i.val]'hi := List.getElem_append_left hi
      have hj' : (W₁ ++ W₂)[j] = W₁[j.val]'hj := List.getElem_append_left hj
      rw [hi', hj'] at hEq
      obtain ⟨k, hik, hkj, hna⟩ :=
        isReducedSyllableWord_iff.mp hW₁.isReducedSyllableWord ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij hEq
      refine ⟨⟨k.val, Nat.lt_of_lt_of_le k.isLt (by simp)⟩, hik, hkj, ?_⟩
      simpa [hi', List.getElem_append_left k.isLt] using hna
    · have hi' : (W₁ ++ W₂)[i] = W₁[i.val]'hi := List.getElem_append_left hi
      have hj_ge : W₁.length ≤ j.val := Nat.le_of_not_lt hj
      have hj' : (W₁ ++ W₂)[j] = W₂[j.val - W₁.length]'(by have := j.isLt; simp at this; omega) :=
        List.getElem_append_right hj_ge
      rw [hi', hj'] at hEq
      exact (hne _ (List.getElem_mem hi) _ (List.getElem_mem _) hEq).elim
    · change i.val < j.val at hij
      omega
    · have hi_ge : W₁.length ≤ i.val := Nat.le_of_not_lt hi
      have hj_ge : W₁.length ≤ j.val := Nat.le_of_not_lt hj
      have hi_lt : i.val - W₁.length < W₂.length := by have := i.isLt; simp at this; omega
      have hj_lt : j.val - W₁.length < W₂.length := by have := j.isLt; simp at this; omega
      have hi' : (W₁ ++ W₂)[i] = W₂[i.val - W₁.length]'hi_lt := List.getElem_append_right hi_ge
      have hj' : (W₁ ++ W₂)[j] = W₂[j.val - W₁.length]'hj_lt := List.getElem_append_right hj_ge
      rw [hi', hj'] at hEq
      have hij' : (⟨i.val - W₁.length, hi_lt⟩ : Fin W₂.length) < ⟨j.val - W₁.length, hj_lt⟩ := by
        change i.val - W₁.length < j.val - W₁.length; change i.val < j.val at hij; omega
      obtain ⟨k, hik, hkj, hna⟩ :=
        isReducedSyllableWord_iff.mp hW₂.isReducedSyllableWord _ _ hij' hEq
      have hk_len : W₁.length + k.val < (W₁ ++ W₂).length := by simp
      refine ⟨⟨W₁.length + k.val, hk_len⟩, ?_, ?_, ?_⟩
      · change i.val < W₁.length + k.val; change i.val - W₁.length < k.val at hik; omega
      · change W₁.length + k.val < j.val; change k.val < j.val - W₁.length at hkj; omega
      · have hk' : (W₁ ++ W₂)[W₁.length + k.val]'hk_len = W₂[k.val]'k.isLt := by
          rw [List.getElem_append_right (Nat.le_add_right _ _)]; simp
        simpa [hi', hk'] using hna
  rw [isCyclicallyReducedSyllableWord_iff]
  refine ⟨hred, fun W' hsh s t M hW' hst ↦ ?_⟩
  let p : Syllable V → Bool := fun x ↦ decide (∃ a ∈ W₁, a.1 = x.1)
  have hW₁_f : W₁.filter p = W₁ :=
    List.filter_eq_self.mpr fun a ha ↦ by
      simp only [p, decide_eq_true_eq]
      exact ⟨a, ha, rfl⟩
  have hW₂_f : W₂.filter p = [] :=
    List.filter_eq_nil_iff.mpr fun b hb ↦ by
      simp only [p, decide_eq_true_eq, not_exists, not_and]
      intro a ha hab
      exact hne a ha b hb hab
  have hW₁_nf : W₁.filter (fun x ↦ !p x) = [] :=
    List.filter_eq_nil_iff.mpr fun a ha ↦ by
      simp only [p, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, not_not]
      exact ⟨a, ha, rfl⟩
  have hW₂_nf : W₂.filter (fun x ↦ !p x) = W₂ :=
    List.filter_eq_self.mpr fun b hb ↦ by
      simp only [p, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, not_exists,
        not_and]
      intro a ha hab
      exact hne a ha b hb hab
  have hps_eq : p s = p t := by simp only [p, hst]
  cases hps : p s
  · have hpt : p t = false := hps_eq.symm.trans hps
    have hsh2 : SyllableShuffleEquiv Γ W₂ (W'.filter fun x ↦ !p x) := by
      have h := syllableShuffleEquiv_filter (fun x ↦ !p x) hsh
      simpa [List.filter_append, hW₁_nf, hW₂_nf] using h
    have hfilt : W'.filter (fun x ↦ !p x) = s :: (M.filter fun x ↦ !p x) ++ [t] := by
      rw [hW', List.cons_append, List.filter_cons, List.filter_append, List.filter_cons,
        List.filter_nil]
      simp [hps, hpt]
    exact (isCyclicallyReducedSyllableWord_iff.mp hW₂).2 _ hsh2 s t _ hfilt hst
  · have hpt : p t = true := hps_eq.symm.trans hps
    have hsh1 : SyllableShuffleEquiv Γ W₁ (W'.filter p) := by
      have h := syllableShuffleEquiv_filter p hsh
      simpa [List.filter_append, hW₁_f, hW₂_f] using h
    have hfilt : W'.filter p = s :: M.filter p ++ [t] := by
      rw [hW', List.cons_append, List.filter_cons, List.filter_append, List.filter_cons,
        List.filter_nil]
      simp [hps, hpt]
    exact (isCyclicallyReducedSyllableWord_iff.mp hW₁).2 _ hsh1 s t _ hfilt hst

private def liftSyllable (U : Set V) : Syllable U → Syllable V :=
  fun s ↦ (s.1.val, s.2)

private lemma evalSyllableWord_map_liftSyllable {Γ : SimpleGraph V} (U : Set V)
    (W : List (Syllable U)) :
    evalSyllableWord Γ (W.map (liftSyllable U)) =
      induceHom Γ U (evalSyllableWord (Γ.induce U) W) := by
  induction W with
  | nil => simp
  | cons s W ih => simp [liftSyllable, ih]

private lemma syllableShuffleStep_lift {Γ : SimpleGraph V} (U : Set V)
    {A B : List (Syllable V)} (h : SyllableShuffleStep Γ A B) :
    ∀ W : List (Syllable U), A = W.map (liftSyllable U) →
      ∃ W' : List (Syllable U), SyllableShuffleStep (Γ.induce U) W W' ∧
        B = W'.map (liftSyllable U) := by
  cases h with
  | swap pre suf s t hadj =>
    intro W hW
    obtain ⟨pre₀, rest, rfl, hpre, hrest⟩ := List.map_eq_append_iff.mp hW.symm
    obtain ⟨s₀, rest₁, rfl, hs₀, hrest₁⟩ := List.map_eq_cons_iff.mp hrest
    obtain ⟨t₀, suf₀, rfl, ht₀, hsuf⟩ := List.map_eq_cons_iff.mp hrest₁
    have hadj₀ : (Γ.induce U).Adj s₀.1 t₀.1 := by
      change Γ.Adj s₀.1.val t₀.1.val
      have hs1 : s₀.1.val = s.1 := congrArg Prod.fst hs₀
      have ht1 : t₀.1.val = t.1 := congrArg Prod.fst ht₀
      rwa [hs1, ht1]
    refine ⟨pre₀ ++ t₀ :: s₀ :: suf₀, SyllableShuffleStep.swap pre₀ suf₀ s₀ t₀ hadj₀, ?_⟩
    simp [hpre, hs₀, ht₀, hsuf]

private lemma syllableShuffleEquiv_lift {Γ : SimpleGraph V} (U : Set V)
    {A B : List (Syllable V)} (h : SyllableShuffleEquiv Γ A B) :
    (∀ W : List (Syllable U), A = W.map (liftSyllable U) →
      ∃ W' : List (Syllable U), SyllableShuffleEquiv (Γ.induce U) W W' ∧
        B = W'.map (liftSyllable U)) ∧
    (∀ W : List (Syllable U), B = W.map (liftSyllable U) →
      ∃ W' : List (Syllable U), SyllableShuffleEquiv (Γ.induce U) W W' ∧
        A = W'.map (liftSyllable U)) := by
  rw [syllableShuffleEquiv_def] at h
  induction h with
  | rel X Y hstep =>
    have hstep_symm : SyllableShuffleStep Γ Y X := by
      cases hstep with
      | swap pre suf s t hadj => exact SyllableShuffleStep.swap pre suf t s hadj.symm
    refine ⟨fun W hW ↦ ?_, fun W hW ↦ ?_⟩
    · obtain ⟨W', hW', hmap⟩ := syllableShuffleStep_lift U hstep W hW
      exact ⟨W', SyllableShuffleEquiv.of_step hW', hmap⟩
    · obtain ⟨W', hW', hmap⟩ := syllableShuffleStep_lift U hstep_symm W hW
      exact ⟨W', SyllableShuffleEquiv.of_step hW', hmap⟩
  | refl _ =>
    exact ⟨fun W hW ↦ ⟨W, .refl _, hW⟩, fun W hW ↦ ⟨W, .refl _, hW⟩⟩
  | symm _ _ _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ _ _ _ ih₁ ih₂ =>
    refine ⟨fun W hW ↦ ?_, fun W hW ↦ ?_⟩
    · obtain ⟨W₁, h₁, hmap₁⟩ := ih₁.1 W hW
      obtain ⟨W₂, h₂, hmap₂⟩ := ih₂.1 W₁ hmap₁
      exact ⟨W₂, h₁.trans h₂, hmap₂⟩
    · obtain ⟨W₁, h₁, hmap₁⟩ := ih₂.2 W hW
      obtain ⟨W₂, h₂, hmap₂⟩ := ih₁.2 W₁ hmap₁
      exact ⟨W₂, h₁.trans h₂, hmap₂⟩

private lemma isCyclicallyReducedSyllableWord_map_liftSyllable {Γ : SimpleGraph V} (U : Set V)
    {W : List (Syllable U)} (hW : IsCyclicallyReducedSyllableWord (Γ.induce U) W) :
    IsCyclicallyReducedSyllableWord Γ (W.map (liftSyllable U)) := by
  rw [isCyclicallyReducedSyllableWord_iff]
  refine ⟨?_, ?_⟩
  · rw [isReducedSyllableWord_iff]
    intro i j hij hEq
    have hlen : (W.map (liftSyllable U)).length = W.length := List.length_map _
    have hi : i.val < W.length := hlen ▸ i.isLt
    have hj : j.val < W.length := hlen ▸ j.isLt
    have hEq₀ : (W[i.val]'hi).1 = (W[j.val]'hj).1 := by
      apply Subtype.ext
      simpa [liftSyllable] using hEq
    obtain ⟨k, hik, hkj, hna⟩ :=
      isReducedSyllableWord_iff.mp hW.isReducedSyllableWord ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij hEq₀
    refine ⟨⟨k.val, hlen.symm ▸ k.isLt⟩, hik, hkj, ?_⟩
    simpa [liftSyllable] using hna
  · intro W' hsh s t M hW' hst
    obtain ⟨W₀', hsh₀, hmap⟩ := (syllableShuffleEquiv_lift U hsh).1 W rfl
    have hmap' : W₀'.map (liftSyllable U) = s :: (M ++ [t]) := by
      simpa [List.cons_append] using hmap.symm.trans hW'
    obtain ⟨s₀, rest₀, rfl, hs₀, hrest₀⟩ := List.map_eq_cons_iff.mp hmap'
    obtain ⟨M₀, tail₀, rfl, hM₀, htail₀⟩ := List.map_eq_append_iff.mp hrest₀
    obtain ⟨t₀, nil₀, rfl, ht₀, hnil₀⟩ := List.map_eq_cons_iff.mp htail₀
    have hnil : nil₀ = [] := List.map_eq_nil_iff.mp hnil₀
    subst hnil
    have hst₀ : s₀.1 = t₀.1 := by
      apply Subtype.ext
      have hs1 : s₀.1.val = s.1 := congrArg Prod.fst hs₀
      have ht1 : t₀.1.val = t.1 := congrArg Prod.fst ht₀
      exact hs1.trans (hst.trans ht1.symm)
    exact (isCyclicallyReducedSyllableWord_iff.mp hW).2 _ hsh₀ s₀ t₀ M₀ rfl hst₀

private lemma not_connected_compl_induce_union_of_adj {Γ : SimpleGraph V}
    {S₁ S₂ : Set V} (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty)
    (hadj : ∀ u ∈ S₁, ∀ v ∈ S₂, Γ.Adj u v) :
    ¬ ((Γᶜ).induce (S₁ ∪ S₂)).Connected := by
  intro hconn
  obtain ⟨u₁, hu₁⟩ := hS₁
  obtain ⟨u₂, hu₂⟩ := hS₂
  have hdisj : ∀ u ∈ S₁, u ∉ S₂ := fun u hu₁' hu₂' ↦ Γ.loopless.irrefl u (hadj u hu₁' u hu₂')
  have hreach : ((Γᶜ).induce (S₁ ∪ S₂)).Reachable
      ⟨u₁, Or.inl hu₁⟩ ⟨u₂, Or.inr hu₂⟩ := hconn.preconnected _ _
  obtain ⟨p⟩ := hreach
  have hstay : ∀ {a b : (S₁ ∪ S₂ : Set V)},
      ((Γᶜ).induce (S₁ ∪ S₂)).Walk a b → a.val ∈ S₁ → b.val ∈ S₁ := by
    intro a b w
    induction w with
    | nil => exact id
    | @cons x y z hxy _ ih =>
      intro hx
      rcases y.property with hy₁ | hy₂
      · exact ih hy₁
      · exact (hxy.2 (hadj x.val hx y.val hy₂)).elim
  exact hdisj u₂ (hstay p hu₁) hu₂

private lemma support_subset_centralizerVerts_of_adj {Γ : SimpleGraph V}
    (φ : MulAut Γ.RightAngledArtinGroup) {v w : V} (hvw : Γ.Adj v w)
    {h_v h_w : Γ.RightAngledArtinGroup}
    (hx_v_cyc : IsCyclicallyReduced Γ (h_v⁻¹ * φ (Γ.raagGen v) * h_v))
    (hx_v_root : IsRootElement Γ (h_v⁻¹ * φ (Γ.raagGen v) * h_v))
    (hx_v_conn : ((Γᶜ).induce (support (h_v⁻¹ * φ (Γ.raagGen v) * h_v) : Set V)).Connected)
    (hx_w_cyc : IsCyclicallyReduced Γ (h_w⁻¹ * φ (Γ.raagGen w) * h_w))
    (hx_w_conn : ((Γᶜ).induce (support (h_w⁻¹ * φ (Γ.raagGen w) * h_w) : Set V)).Connected) :
    (support (h_w⁻¹ * φ (Γ.raagGen w) * h_w) : Set V) ⊆
      centralizerVerts Γ (h_v⁻¹ * φ (Γ.raagGen v) * h_v) := by
  classical
  set x_v := h_v⁻¹ * φ (Γ.raagGen v) * h_v with hx_v_def
  set x_w := h_w⁻¹ * φ (Γ.raagGen w) * h_w with hx_w_def
  set y := h_v⁻¹ * φ (Γ.raagGen w) * h_v with hy_def
  have hy_mem : y ∈ Subgroup.centralizer ({x_v} : Set Γ.RightAngledArtinGroup) := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    have hcomm := (Γ.commute_raagGen_of_adj hvw).map φ
    calc y * x_v = h_v⁻¹ * (φ (Γ.raagGen w) * φ (Γ.raagGen v)) * h_v := by
          rw [hy_def, hx_v_def]; group
      _ = h_v⁻¹ * (φ (Γ.raagGen v) * φ (Γ.raagGen w)) * h_v := by rw [hcomm.eq]
      _ = x_v * y := by rw [hy_def, hx_v_def]; group
  let e := centralizerEquivProd (ℓ := 1) (b := fun _ ↦ x_v) (t := fun _ ↦ 1) hx_v_cyc
    (fun _ ↦ one_ne_zero) (fun _ ↦ hx_v_root) (fun _ ↦ hx_v_conn)
    (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim) (by ext; simp)
    (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)
    (fun _ _ ↦ Commute.refl x_v) (by simp)
  obtain ⟨⟨m_vec, z⟩, hmz⟩ := e.symm.surjective ⟨y, hy_mem⟩
  let m : ℤ := (m_vec 0).toAdd
  have hy_eq : y = x_v ^ m * induceHom Γ (centralizerVerts Γ x_v) z := by
    have hval := congrArg Subtype.val hmz
    rw [centralizerEquivProd_symm_apply, List.finRange_succ, List.finRange_zero] at hval
    simpa [m] using hval.symm
  have hz_ne : z ≠ 1 := by
    intro hz1
    rw [hz1, map_one, mul_one] at hy_eq
    have hphi : φ (Γ.raagGen w) = φ (Γ.raagGen v ^ m) := by
      have h1 : h_v⁻¹ * φ (Γ.raagGen w) * h_v = h_v⁻¹ * φ (Γ.raagGen v ^ m) * h_v := by
        calc h_v⁻¹ * φ (Γ.raagGen w) * h_v = y := rfl
          _ = x_v ^ m := hy_eq
          _ = (MulAut.conj h_v⁻¹ (φ (Γ.raagGen v))) ^ m := by
                rw [hx_v_def, MulAut.conj_apply, inv_inv]
          _ = h_v⁻¹ * φ (Γ.raagGen v) ^ m * h_v := by
                rw [← map_zpow, MulAut.conj_apply, inv_inv]
          _ = h_v⁻¹ * φ (Γ.raagGen v ^ m) * h_v := by rw [map_zpow]
      have h2 := congrArg (fun g ↦ h_v * g * h_v⁻¹) h1
      simpa [mul_assoc] using h2
    have hgen : Γ.raagGen w = Γ.raagGen v ^ m := φ.injective hphi
    have hf := congrArg (fun g ↦ (Γ.toFinsuppInt g).toAdd w) hgen
    simp only [toFinsuppInt_raagGen, map_zpow, toAdd_ofAdd, toAdd_zpow, Finsupp.single_eq_same,
      smul_apply, smul_eq_mul, Finsupp.single_eq_of_ne hvw.ne', mul_zero] at hf
    exact one_ne_zero hf
  obtain ⟨c₀, hz₀_cyc⟩ := exists_conj_isCyclicallyReduced (Γ.induce (centralizerVerts Γ x_v)) z
  let z₀ := c₀⁻¹ * z * c₀
  let c := induceHom Γ (centralizerVerts Γ x_v) c₀
  let z₁ := induceHom Γ (centralizerVerts Γ x_v) z₀
  have hcomm_c : Commute c x_v := by
    refine commute_of_support_adj fun u hu u' hu' ↦ ?_
    have hc_supp : (support c : Set V) ⊆ centralizerVerts Γ x_v :=
      mem_parabolicSubgroup_iff_support_subset.mp (mem_parabolicSubgroup_def.mpr ⟨c₀, rfl⟩)
    exact (mem_centralizerVerts_iff.mp (hc_supp hu) u' hu').symm
  have hconj_y : c⁻¹ * y * c = x_v ^ m * z₁ := by
    have h1 : c⁻¹ * x_v ^ m * c = x_v ^ m := by
      have hc : c⁻¹ * x_v ^ m = x_v ^ m * c⁻¹ := (hcomm_c.zpow_right m).inv_left.eq
      rw [hc, mul_assoc, inv_mul_cancel, mul_one]
    have h2 : c⁻¹ * induceHom Γ (centralizerVerts Γ x_v) z * c = z₁ := by
      simp [c, z₁, z₀, map_mul, map_inv]
    calc c⁻¹ * y * c
        = (c⁻¹ * x_v ^ m * c) * (c⁻¹ * induceHom Γ (centralizerVerts Γ x_v) z * c) := by
            rw [hy_eq]; group
      _ = x_v ^ m * z₁ := by rw [h1, h2]
  have hconj_xw : IsConj x_w (x_v ^ m * z₁) := by
    rw [← hconj_y, isConj_iff]
    refine ⟨c⁻¹ * h_v⁻¹ * h_w, ?_⟩
    simp only [x_w, y, mul_inv_rev, inv_inv]
    group
  obtain ⟨W₀, hW₀_cyc, hW₀_eval⟩ := isCyclicallyReduced_iff.mp hz₀_cyc
  let W₂ := W₀.map (liftSyllable (centralizerVerts Γ x_v))
  have hW₂_cyc : IsCyclicallyReducedSyllableWord Γ W₂ :=
    isCyclicallyReducedSyllableWord_map_liftSyllable _ hW₀_cyc
  have hW₂_eval : evalSyllableWord Γ W₂ = z₁ := by
    rw [evalSyllableWord_map_liftSyllable, hW₀_eval]
  have hz₁_cyc : IsCyclicallyReduced Γ z₁ := isCyclicallyReduced_iff.mpr ⟨W₂, hW₂_cyc, hW₂_eval⟩
  have hz₁_supp_sub : (support z₁ : Set V) ⊆ centralizerVerts Γ x_v :=
    mem_parabolicSubgroup_iff_support_subset.mp (mem_parabolicSubgroup_def.mpr ⟨z₀, rfl⟩)
  have hm_zero : m = 0 := by
    by_contra hm_ne
    have hx_vm_cyc : IsCyclicallyReduced Γ (x_v ^ m) := hx_v_cyc.zpow m
    obtain ⟨W₁, hW₁_cyc, hW₁_eval⟩ := isCyclicallyReduced_iff.mp hx_vm_cyc
    have hS₁_eq : support (x_v ^ m) = support x_v := hx_v_cyc.support_zpow hm_ne
    have hadj_W : ∀ a ∈ W₁, ∀ b ∈ W₂, Γ.Adj a.1 b.1 := by
      intro a ha b hb
      have ha_supp : a.1 ∈ support x_v := by
        rw [← hS₁_eq, ← hW₁_eval,
          mem_support_evalSyllableWord_of_isReducedSyllableWord hW₁_cyc.isReducedSyllableWord]
        exact ⟨a, ha, rfl⟩
      have hb_supp : b.1 ∈ support z₁ := by
        rw [← hW₂_eval,
          mem_support_evalSyllableWord_of_isReducedSyllableWord hW₂_cyc.isReducedSyllableWord]
        exact ⟨b, hb, rfl⟩
      exact mem_centralizerVerts_iff.mp (hz₁_supp_sub hb_supp) a.1 ha_supp
    have hW₁₂_cyc : IsCyclicallyReducedSyllableWord Γ (W₁ ++ W₂) :=
      isCyclicallyReducedSyllableWord_append_of_adj hW₁_cyc hW₂_cyc hadj_W
    have hW₁₂_eval : evalSyllableWord Γ (W₁ ++ W₂) = x_v ^ m * z₁ := by
      rw [evalSyllableWord_append, hW₁_eval, hW₂_eval]
    have hprod_cyc : IsCyclicallyReduced Γ (x_v ^ m * z₁) :=
      isCyclicallyReduced_iff.mpr ⟨W₁ ++ W₂, hW₁₂_cyc, hW₁₂_eval⟩
    have hsupp_prod :
        (support (x_v ^ m * z₁) : Set V) = (support x_v : Set V) ∪ (support z₁ : Set V) := by
      ext u
      simp only [Finset.mem_coe, Set.mem_union]
      rw [← hW₁₂_eval,
        mem_support_evalSyllableWord_of_isReducedSyllableWord hW₁₂_cyc.isReducedSyllableWord,
        ← hS₁_eq, ← hW₁_eval, ← hW₂_eval,
        mem_support_evalSyllableWord_of_isReducedSyllableWord hW₁_cyc.isReducedSyllableWord,
        mem_support_evalSyllableWord_of_isReducedSyllableWord hW₂_cyc.isReducedSyllableWord]
      simp only [List.mem_append]
      exact ⟨fun ⟨s, hs, hsu⟩ ↦ hs.elim (fun h1 ↦ Or.inl ⟨s, h1, hsu⟩)
        (fun h2 ↦ Or.inr ⟨s, h2, hsu⟩),
        fun h ↦ h.elim (fun ⟨s, h1, hsu⟩ ↦ ⟨s, Or.inl h1, hsu⟩)
          (fun ⟨s, h2, hsu⟩ ↦ ⟨s, Or.inr h2, hsu⟩)⟩
    have hsupp_xw : (support x_w : Set V) = (support x_v : Set V) ∪ (support z₁ : Set V) := by
      rw [hx_w_cyc.support_eq_of_isConj hprod_cyc hconj_xw, hsupp_prod]
    have hS₁_ne : (support x_v : Set V).Nonempty :=
      Finset.coe_nonempty.mpr <|
        Finset.ne_empty_iff_nonempty.mp fun h ↦ hx_v_root.ne_one (support_eq_empty_iff.mp h)
    have hz₁_ne : z₁ ≠ 1 := by
      intro h1
      have hz₀_one : z₀ = 1 :=
        (retractHom_induceHom_apply Γ (centralizerVerts Γ x_v) z₀).symm.trans
          (by rw [show induceHom Γ (centralizerVerts Γ x_v) z₀ = 1 from h1, map_one])
      have hz_one : z = 1 := by
        have h := congrArg (fun g ↦ c₀ * g * c₀⁻¹) hz₀_one
        simpa [z₀, mul_assoc] using h
      exact hz_ne hz_one
    have hS₂_ne : (support z₁ : Set V).Nonempty :=
      Finset.coe_nonempty.mpr <|
        Finset.ne_empty_iff_nonempty.mp fun h ↦ hz₁_ne (support_eq_empty_iff.mp h)
    have hadj_S : ∀ u ∈ (support x_v : Set V), ∀ u' ∈ (support z₁ : Set V), Γ.Adj u u' :=
      fun u hu u' hu' ↦ mem_centralizerVerts_iff.mp (hz₁_supp_sub hu') u hu
    rw [hsupp_xw] at hx_w_conn
    exact not_connected_compl_induce_union_of_adj hS₁_ne hS₂_ne hadj_S hx_w_conn
  rw [hm_zero, zpow_zero, one_mul] at hconj_xw
  have hsupp_eq : support x_w = support z₁ := hx_w_cyc.support_eq_of_isConj hz₁_cyc hconj_xw
  rw [hsupp_eq]
  exact hz₁_supp_sub

/-! ### Step 4: Bijection `σ : Equiv.Perm V` with `σ v ∈ support (x v)` -/

private lemma toFinsuppInt_induceHom_eq_zero_of_notMem {Γ : SimpleGraph V} {U : Set V}
    {u : V} (hu : u ∉ U) (y : (Γ.induce U).RightAngledArtinGroup) :
    (Γ.toFinsuppInt (induceHom Γ U y)).toAdd u = 0 := by
  let f : (Γ.induce U).RightAngledArtinGroup →* Multiplicative ℤ :=
    { toFun := fun z ↦ Multiplicative.ofAdd ((Γ.toFinsuppInt (induceHom Γ U z)).toAdd u)
      map_one' := by simp
      map_mul' := fun a b ↦ Multiplicative.toAdd.injective (by simp [map_mul]) }
  have h1 : f = 1 := (Γ.induce U).raag_hom_ext fun w ↦ Multiplicative.toAdd.injective <| by
    have hwu : w.val ≠ u := fun hEq ↦ hu (hEq ▸ w.property)
    simp [f, induceHom_raagGen, toFinsuppInt_raagGen, Finsupp.single_eq_of_ne hwu.symm]
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h1 y)

private lemma mem_support_of_toFinsuppInt_ne_zero {Γ : SimpleGraph V}
    {g : Γ.RightAngledArtinGroup} {u : V} (h : (Γ.toFinsuppInt g).toAdd u ≠ 0) :
    u ∈ support g := by
  by_contra hu
  have hsub : (support g : Set V) ⊆ {u}ᶜ := fun w hw hwu ↦ hu (hwu ▸ Finset.mem_coe.mp hw)
  obtain ⟨y, rfl⟩ :=
    mem_parabolicSubgroup_def.mp (mem_parabolicSubgroup_iff_support_subset.mpr hsub)
  exact h (toFinsuppInt_induceHom_eq_zero_of_notMem (by simp) y)

private lemma toFinsuppInt_aut_apply_eq_sum [Fintype V] {Γ : SimpleGraph V}
    (φ : MulAut Γ.RightAngledArtinGroup) (g : Γ.RightAngledArtinGroup) (u : V) :
    (Γ.toFinsuppInt (φ g)).toAdd u =
      ∑ w : V, (Γ.toFinsuppInt (φ (Γ.raagGen w))).toAdd u * (Γ.toFinsuppInt g).toAdd w := by
  let lhs : Γ.RightAngledArtinGroup →* Multiplicative ℤ :=
    { toFun := fun x ↦ Multiplicative.ofAdd ((Γ.toFinsuppInt (φ x)).toAdd u)
      map_one' := by simp
      map_mul' := fun a b ↦ Multiplicative.toAdd.injective (by simp [map_mul]) }
  let rhs : Γ.RightAngledArtinGroup →* Multiplicative ℤ :=
    { toFun := fun x ↦ Multiplicative.ofAdd
        (∑ w : V, (Γ.toFinsuppInt (φ (Γ.raagGen w))).toAdd u * (Γ.toFinsuppInt x).toAdd w)
      map_one' := by simp
      map_mul' := fun a b ↦ Multiplicative.toAdd.injective (by
        simp only [toAdd_ofAdd, toAdd_mul, map_mul, FunLike.coe_add, Pi.add_apply, mul_add,
          Finset.sum_add_distrib]) }
  have heq : lhs = rhs := Γ.raag_hom_ext fun v ↦ Multiplicative.toAdd.injective <| by
    classical
    simp only [lhs, rhs, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, toFinsuppInt_raagGen,
      Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun heq g)

private lemma exists_perm_mem_support [Finite V] {Γ : SimpleGraph V}
    (φ : MulAut Γ.RightAngledArtinGroup) {x : V → Γ.RightAngledArtinGroup}
    (hconj : ∀ v, IsConj (φ (Γ.raagGen v)) (x v)) :
    ∃ σ : Equiv.Perm V, ∀ v : V, σ v ∈ support (x v) := by
  classical
  have := Fintype.ofFinite V
  let mat : MulAut Γ.RightAngledArtinGroup → Matrix V V ℤ :=
    fun ψ ↦ Matrix.of fun u v ↦ (Γ.toFinsuppInt (ψ (Γ.raagGen v))).toAdd u
  have hmul : mat φ * mat φ.symm = 1 := by
    ext u v
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∑ w : V, mat φ u w * mat φ.symm w v =
        (Γ.toFinsuppInt (φ (φ.symm (Γ.raagGen v)))).toAdd u :=
      (toFinsuppInt_aut_apply_eq_sum φ (φ.symm (Γ.raagGen v)) u).symm
    rw [hsum, MulEquiv.apply_symm_apply, toFinsuppInt_raagGen, toAdd_ofAdd]
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv]
  have hdet_ne : (mat φ).det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1
    exact zero_ne_one h1
  rw [Matrix.det_apply] at hdet_ne
  obtain ⟨σ, _, hσ_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet_ne
  have hprod_ne : ∏ v : V, mat φ (σ v) v ≠ 0 := fun h0 ↦ hσ_ne (by simp [h0])
  refine ⟨σ, fun v ↦ ?_⟩
  have hcoord_ne : mat φ (σ v) v ≠ 0 := fun h0 ↦
    hprod_ne (Finset.prod_eq_zero (Finset.mem_univ v) h0)
  obtain ⟨c, hc⟩ := isConj_iff.mp (hconj v)
  have hfin_eq : Γ.toFinsuppInt (x v) = Γ.toFinsuppInt (φ (Γ.raagGen v)) := by
    rw [← hc, map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]
  exact mem_support_of_toFinsuppInt_ne_zero (by simpa [mat, hfin_eq] using hcoord_ne)

/-! ### Step 5: Promoting `σ : Equiv.Perm V` to a graph automorphism `Γ ≃g Γ` -/

private def graphIsoOfPermAdj [Finite V] {Γ : SimpleGraph V} (σ : Equiv.Perm V)
    (hadj : ∀ v w : V, Γ.Adj v w → Γ.Adj (σ v) (σ w)) : Γ ≃g Γ where
  toEquiv := σ
  map_rel_iff' := by
    intro v w
    refine ⟨fun h ↦ ?_, hadj v w⟩
    have hfin : IsOfFinOrder σ := isOfFinOrder_of_finite σ
    have hpos : 0 < orderOf σ := orderOf_pos_iff.mpr hfin
    have hpow : ∀ (n : ℕ) (a b : V), Γ.Adj a b → Γ.Adj ((σ ^ n) a) ((σ ^ n) b) := by
      intro n
      induction n with
      | zero => intro a b hab; simpa using hab
      | succ n ih =>
        intro a b hab
        have hstep := hadj _ _ (ih a b hab)
        simpa [pow_succ', Equiv.Perm.mul_apply] using hstep
    have hback := hpow (orderOf σ - 1) (σ v) (σ w) h
    have hcancel : ∀ u : V, (σ ^ (orderOf σ - 1)) (σ u) = u := fun u ↦ by
      have h1 : σ ^ (orderOf σ - 1) * σ = 1 := by
        rw [← pow_succ, Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
      simpa [Equiv.Perm.mul_apply] using DFunLike.congr_fun h1 u
    simpa [hcancel] using hback

/-! ### Step 6: Singleton support, root sign, and factorization `Aut(A(Γ)) = im(Ψ) · PSA(A(Γ))` -/

private lemma mem_zpowers_of_support_subset_singleton {Γ : SimpleGraph V}
    {g : Γ.RightAngledArtinGroup} {u : V} (hsub : (support g : Set V) ⊆ {u}) :
    ∃ k : ℤ, g = Γ.raagGen u ^ k := by
  obtain ⟨y, rfl⟩ :=
    mem_parabolicSubgroup_def.mp (mem_parabolicSubgroup_iff_support_subset.mpr hsub)
  let f : (Γ.induce ({u} : Set V)).RightAngledArtinGroup →* Multiplicative ℤ :=
    (Γ.induce ({u} : Set V)).raagLift (fun _ ↦ Multiplicative.ofAdd (1 : ℤ))
      (fun _ ↦ Commute.all _ _)
  let rhs : (Γ.induce ({u} : Set V)).RightAngledArtinGroup →* Γ.RightAngledArtinGroup :=
    { toFun := fun z ↦ Γ.raagGen u ^ (f z).toAdd
      map_one' := by simp
      map_mul' := fun a b ↦ by simp [map_mul, zpow_add] }
  have heq : induceHom Γ {u} = rhs := (Γ.induce ({u} : Set V)).raag_hom_ext fun w ↦ by
    simp only [induceHom_raagGen, rhs, f, MonoidHom.coe_mk, OneHom.coe_mk,
      SimpleGraph.raagLift_raagGen, toAdd_ofAdd, zpow_one]
    rw [Set.mem_singleton_iff.mp w.property]
  exact ⟨(f y).toAdd, DFunLike.congr_fun heq y⟩

/-- **Wade--Brück Factorization**: when `V` is finite and `Γ` has no transvections, every
automorphism `φ` of `A(Γ)` factors as `inversionGraphAutHom Γ x * ψ` with
`x : InversionGraphAutSemidirect Γ` and `ψ ∈ pureSymmetricAutSubgroup Γ`. -/
theorem aut_eq_mul_pureSymmetricAutSubgroup {Γ : SimpleGraph V} [Finite V]
    (hΓ : HasNoTransvections Γ) (φ : MulAut Γ.RightAngledArtinGroup) :
    ∃ x : InversionGraphAutSemidirect Γ, ∃ ψ ∈ pureSymmetricAutSubgroup Γ,
      φ = inversionGraphAutHom Γ x * ψ := by
  classical
  -- Step 2: choose cyclically reduced conjugates `x v = (h v)⁻¹ * φ (raagGen v) * h v`
  have hchoose : ∀ v : V, ∃ h : Γ.RightAngledArtinGroup,
      IsCyclicallyReduced Γ (h⁻¹ * φ (Γ.raagGen v) * h) :=
    fun v ↦ exists_conj_isCyclicallyReduced Γ (φ (Γ.raagGen v))
  let h : V → Γ.RightAngledArtinGroup := fun v ↦ Classical.choose (hchoose v)
  let x : V → Γ.RightAngledArtinGroup := fun v ↦ (h v)⁻¹ * φ (Γ.raagGen v) * h v
  have hx_cyc : ∀ v, IsCyclicallyReduced Γ (x v) := fun v ↦ Classical.choose_spec (hchoose v)
  have hx_ne : ∀ v, x v ≠ 1 := fun v h1 ↦ by
    have h2 : φ (Γ.raagGen v) = 1 := by
      have h3 := congrArg (fun g ↦ h v * g * (h v)⁻¹) h1
      simpa [x, mul_assoc] using h3
    have h3 : Γ.raagGen v = 1 := φ.injective (h2.trans (map_one φ).symm)
    have h4 := congrArg (fun g ↦ (Γ.toFinsuppInt g).toAdd v) h3
    simp at h4
  have hx_block : ∀ v, IsRootElement Γ (x v) ∧ ((Γᶜ).induce (support (x v) : Set V)).Connected :=
    fun v ↦ single_block_of_center_centralizer_eq_zpowers (hx_cyc v) (hx_ne v)
      (center_centralizer_conj_aut hΓ φ v (h v))
  -- Step 3: adjacency forces `support (x w) ⊆ centralizerVerts Γ (x v)`
  have hadj_supp : ∀ {v w : V}, Γ.Adj v w → (support (x w) : Set V) ⊆ centralizerVerts Γ (x v) :=
    fun {v w} hvw ↦ support_subset_centralizerVerts_of_adj φ hvw (hx_cyc v) (hx_block v).1
      (hx_block v).2 (hx_cyc w) (hx_block w).2
  -- Step 4: bijection `σ : Equiv.Perm V` with `σ v ∈ support (x v)`
  have hconj_x : ∀ v, IsConj (φ (Γ.raagGen v)) (x v) := fun v ↦
    isConj_iff.mpr ⟨(h v)⁻¹, by simp [x]⟩
  obtain ⟨σ, hσ_mem⟩ := exists_perm_mem_support φ hconj_x
  -- Step 5: promote `σ` to `σ_iso : Γ ≃g Γ`
  have hσ_adj : ∀ v w : V, Γ.Adj v w → Γ.Adj (σ v) (σ w) := fun v w hvw ↦
    mem_centralizerVerts_iff.mp (hadj_supp hvw (Finset.mem_coe.mpr (hσ_mem w))) (σ v) (hσ_mem v)
  let σ_iso : Γ ≃g Γ := graphIsoOfPermAdj σ hσ_adj
  -- Step 6: `support (x v) = {σ_iso v}` and `x v = (Γ.raagGen (σ_iso v))^(±1)`
  have hsupp_sing : ∀ v : V, (support (x v) : Set V) ⊆ {σ_iso v} := by
    intro v s hs
    rw [Set.mem_singleton_iff]
    have hlk_sub : Γ.neighborSet (σ_iso v) ⊆ closedStar Γ s := by
      intro u hu
      let w := σ_iso.symm u
      have hvw : Γ.Adj v w :=
        (σ_iso.map_rel_iff (a := v) (b := w)).mp (by simpa [w] using hu)
      have hu_mem : u ∈ support (x w) := by
        simpa [w, σ_iso, graphIsoOfPermAdj] using hσ_mem w
      have hsu : Γ.Adj s u :=
        mem_centralizerVerts_iff.mp (hadj_supp hvw (Finset.mem_coe.mpr hu_mem)) s
          (Finset.mem_coe.mp hs)
      exact mem_closedStar_iff.mpr (Or.inr hsu)
    exact (hΓ (σ_iso v) s hlk_sub).symm
  have hx_pm : ∀ v : V, x v = Γ.raagGen (σ_iso v) ∨ x v = (Γ.raagGen (σ_iso v))⁻¹ := by
    intro v
    obtain ⟨k, hk⟩ := mem_zpowers_of_support_subset_singleton (hsupp_sing v)
    rcases (hx_block v).1.zpow_eq_one_or_neg_one hk with rfl | rfl
    · exact Or.inl (by simpa using hk)
    · exact Or.inr (by simpa using hk)
  let ε : Multiplicative (V → ZMod 2) :=
    Multiplicative.ofAdd (fun u ↦ if x (σ_iso.symm u) = Γ.raagGen u then 0 else 1)
  let τ : MulAut Γ.RightAngledArtinGroup := inversionGraphAutHom Γ ⟨ε, σ_iso⟩
  have hτ_gen : ∀ v : V, τ (Γ.raagGen v) = x v := fun v ↦ by
    change inversionGraphAutHom Γ ⟨ε, σ_iso⟩ (Γ.raagGen v) = x v
    rw [inversionGraphAutHom_raagGen]
    simp only [ε, toAdd_ofAdd, σ_iso.symm_apply_apply]
    by_cases hpos : x v = Γ.raagGen (σ_iso v)
    · simp [hpos]
    · have hneg : x v = (Γ.raagGen (σ_iso v))⁻¹ := (hx_pm v).resolve_left hpos
      have h10 : (1 : ZMod 2) ≠ 0 := one_ne_zero
      rw [ite_eq_right_iff.mpr (fun hEq ↦ (hpos hEq).elim),
        ite_eq_right_iff.mpr (fun hEq ↦ (h10 hEq).elim), hneg]
  refine ⟨⟨ε, σ_iso⟩, τ⁻¹ * φ, ?_, by change φ = τ * (τ⁻¹ * φ); group⟩
  intro v
  refine ⟨τ.symm (h v), ?_⟩
  have hphi_v : φ (Γ.raagGen v) = h v * τ (Γ.raagGen v) * (h v)⁻¹ := by
    rw [hτ_gen v]; simp only [x]; group
  change τ.symm (φ (Γ.raagGen v)) = _
  rw [hphi_v, map_mul, map_mul, map_inv, MulEquiv.symm_apply_apply]

end WadeBruckDecomposition

section QuotientAndIndex

variable {V : Type*}

/-- Under `HasNoTransvections Γ` for finite `V`, `PSA(A(Γ))` is normal in `Aut(A(Γ))`. -/
theorem normal_pureSymmetricAutSubgroup_of_hasNoTransvections {Γ : SimpleGraph V} [Finite V]
    (hΓ : HasNoTransvections Γ) : (pureSymmetricAutSubgroup Γ).Normal := by
  refine ⟨fun ψ hψ φ ↦ ?_⟩
  obtain ⟨x, ψ₀, hψ₀, rfl⟩ := aut_eq_mul_pureSymmetricAutSubgroup hΓ φ
  have hx_norm : inversionGraphAutHom Γ x ∈
      Subgroup.normalizer (pureSymmetricAutSubgroup Γ : Set (MulAut Γ.RightAngledArtinGroup)) := by
    rw [inversionGraphAutHom_def]
    exact Subgroup.mul_mem _
      (inversionAction_mem_normalizer_pureSymmetricAutSubgroup Γ x.left)
      (graphAutHom_mem_normalizer_pureSymmetricAutSubgroup Γ x.right)
  have hψ₀_norm : ψ₀ ∈
      Subgroup.normalizer (pureSymmetricAutSubgroup Γ : Set (MulAut Γ.RightAngledArtinGroup)) :=
    Subgroup.le_normalizer hψ₀
  exact (Subgroup.mem_normalizer_iff.mp (Subgroup.mul_mem _ hx_norm hψ₀_norm) ψ).mp hψ

/-- Under `HasNoTransvections Γ` for finite `V`, `PSO(A(Γ))` is normal in `Out(A(Γ))`. -/
theorem normal_pureSymmetricOuterSubgroup_of_hasNoTransvections {Γ : SimpleGraph V} [Finite V]
    (hΓ : HasNoTransvections Γ) : (pureSymmetricOuterSubgroup Γ).Normal := by
  have := normal_pureSymmetricAutSubgroup_of_hasNoTransvections hΓ
  rw [pureSymmetricOuterSubgroup_def]
  exact Subgroup.Normal.map inferInstance _ (MulAut.outAutMk_surjective _)

private lemma bijective_quotientMk_comp_inversionGraphAutOutHom {Γ : SimpleGraph V} [Finite V]
    (hΓ : HasNoTransvections Γ) [Subgroup.Normal (pureSymmetricOuterSubgroup Γ)] :
    Function.Bijective
      ((QuotientGroup.mk' (pureSymmetricOuterSubgroup Γ)).comp (inversionGraphAutOutHom Γ)) := by
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_one]
    intro x hx
    rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hx
    have hmem : inversionGraphAutOutHom Γ x ∈
        (inversionGraphAutOutHom Γ).range ⊓ pureSymmetricOuterSubgroup Γ := ⟨⟨x, rfl⟩, hx⟩
    rw [disjoint_range_inversionGraphAutOutHom_pureSymmetricOuterSubgroup, Subgroup.mem_bot] at hmem
    exact inversionGraphAutOutHom_injective Γ (hmem.trans (map_one _).symm)
  · intro q
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨φ, rfl⟩ := MulAut.outAutMk_surjective _ y
    obtain ⟨x, ψ, hψ, rfl⟩ := aut_eq_mul_pureSymmetricAutSubgroup hΓ φ
    refine ⟨x, ?_⟩
    rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq, map_mul,
      ← inversionGraphAutOutHom_apply, inv_mul_cancel_left]
    exact outAutMk_mem_pureSymmetricOuterSubgroup_iff.mpr hψ

/-- **Wade--Brück Quotient Semidirect Product Isomorphism**: for finite `V` and `Γ` with no
transvections, `Out(A(Γ)) ⧸ PSO(A(Γ)) ≃* (ℤ/2ℤ)^V ⋊ Aut(Γ)`. -/
def quotientPureSymmetricOuterEquivSemidirect {Γ : SimpleGraph V} [Finite V]
    (hΓ : HasNoTransvections Γ) [Subgroup.Normal (pureSymmetricOuterSubgroup Γ)] :
    (MulAut.OutAut Γ.RightAngledArtinGroup ⧸ pureSymmetricOuterSubgroup Γ) ≃*
      InversionGraphAutSemidirect Γ :=
  (MulEquiv.ofBijective _ (bijective_quotientMk_comp_inversionGraphAutOutHom hΓ)).symm

/-- Inverse evaluation formula for `quotientPureSymmetricOuterEquivSemidirect`. -/
@[simp, grind =]
theorem quotientPureSymmetricOuterEquivSemidirect_symm_apply {Γ : SimpleGraph V} [Finite V]
    (hΓ : HasNoTransvections Γ) [Subgroup.Normal (pureSymmetricOuterSubgroup Γ)]
    (x : InversionGraphAutSemidirect Γ) :
    (quotientPureSymmetricOuterEquivSemidirect hΓ).symm x =
      QuotientGroup.mk (inversionGraphAutOutHom Γ x) := by
  rfl

/-- Evaluating `quotientPureSymmetricOuterEquivSemidirect` on a coset represented by
`inversionGraphAutOutHom Γ x`. -/
theorem quotientPureSymmetricOuterEquivSemidirect_mk_inversionGraphAutOutHom
    {Γ : SimpleGraph V} [Finite V] (hΓ : HasNoTransvections Γ)
    [Subgroup.Normal (pureSymmetricOuterSubgroup Γ)] (x : InversionGraphAutSemidirect Γ) :
    quotientPureSymmetricOuterEquivSemidirect hΓ
      (QuotientGroup.mk (inversionGraphAutOutHom Γ x)) = x := by
  rw [← quotientPureSymmetricOuterEquivSemidirect_symm_apply hΓ x]
  exact (quotientPureSymmetricOuterEquivSemidirect hΓ).apply_symm_apply x

private def semidirectEquivZModOfSubsingleton {Γ : SimpleGraph V}
    (hAut : Subsingleton (Γ ≃g Γ)) :
    InversionGraphAutSemidirect Γ ≃* Multiplicative (V → ZMod 2) where
  toFun x := x.left
  invFun ε := ⟨ε, 1⟩
  left_inv x := SemidirectProduct.ext rfl (Subsingleton.elim _ _)
  right_inv _ := rfl
  map_mul' x y := by
    change x.left * graphAutZModAction Γ x.right y.left = x.left * y.left
    rw [Subsingleton.elim x.right 1, map_one, MulAut.one_apply]

/-- When `Γ` is finite, has no transvections, and has trivial graph automorphism group,
`Out(A(Γ)) ⧸ PSO(A(Γ)) ≃* (ℤ/2ℤ)^V`. -/
def quotientPureSymmetricOuterEquivZModOfSubsingletonAut {Γ : SimpleGraph V} [Finite V]
    (hΓ : HasNoTransvections Γ) (hAut : Subsingleton (Γ ≃g Γ))
    [Subgroup.Normal (pureSymmetricOuterSubgroup Γ)] :
    (MulAut.OutAut Γ.RightAngledArtinGroup ⧸ pureSymmetricOuterSubgroup Γ) ≃*
      Multiplicative (V → ZMod 2) :=
  (quotientPureSymmetricOuterEquivSemidirect hΓ).trans (semidirectEquivZModOfSubsingleton hAut)

/-- Inverse evaluation formula for `quotientPureSymmetricOuterEquivZModOfSubsingletonAut`. -/
@[simp, grind =]
theorem quotientPureSymmetricOuterEquivZModOfSubsingletonAut_symm_apply
    {Γ : SimpleGraph V} [Finite V] (hΓ : HasNoTransvections Γ) (hAut : Subsingleton (Γ ≃g Γ))
    [Subgroup.Normal (pureSymmetricOuterSubgroup Γ)] (ε : Multiplicative (V → ZMod 2)) :
    (quotientPureSymmetricOuterEquivZModOfSubsingletonAut hΓ hAut).symm ε =
      QuotientGroup.mk (MulAut.outAutMk Γ.RightAngledArtinGroup (Γ.inversionAction ε)) := by
  change QuotientGroup.mk (inversionGraphAutOutHom Γ ⟨ε, 1⟩) = _
  rw [inversionGraphAutOutHom_apply, inversionGraphAutHom_def]
  simp

private lemma finite_graphIso [Finite V] (Γ : SimpleGraph V) : Finite (Γ ≃g Γ) :=
  Finite.of_injective (fun σ : Γ ≃g Γ ↦ σ.toEquiv) fun σ₁ σ₂ h ↦ by ext v; exact Equiv.congr_fun h v

/-- **Exact Index Formula**: for finite `V` and `Γ` with no transvections,
`[Out(A(Γ)) : PSO(A(Γ))] = 2 ^ Nat.card V * Nat.card (Γ ≃g Γ)`. -/
theorem index_pureSymmetricOuterSubgroup_of_hasNoTransvections {Γ : SimpleGraph V} [Finite V]
    (hΓ : HasNoTransvections Γ) :
    (pureSymmetricOuterSubgroup Γ).index = 2 ^ Nat.card V * Nat.card (Γ ≃g Γ) := by
  have := normal_pureSymmetricOuterSubgroup_of_hasNoTransvections hΓ
  have := finite_graphIso Γ
  rw [Subgroup.index_eq_card,
    Nat.card_congr (quotientPureSymmetricOuterEquivSemidirect hΓ).toEquiv]
  let eProd : InversionGraphAutSemidirect Γ ≃ (V → ZMod 2) × (Γ ≃g Γ) :=
    { toFun := fun x ↦ (x.left.toAdd, x.right)
      invFun := fun p ↦ ⟨Multiplicative.ofAdd p.1, p.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr eProd, Nat.card_prod, Nat.card_fun, Nat.card_zmod]

/-- When `Γ` is finite, has no transvections, and has trivial graph automorphism group,
`[Out(A(Γ)) : PSO(A(Γ))] = 2 ^ Nat.card V`. -/
theorem index_pureSymmetricOuterSubgroup_of_subsingleton_aut {Γ : SimpleGraph V} [Finite V]
    (hΓ : HasNoTransvections Γ) (hAut : Subsingleton (Γ ≃g Γ)) :
    (pureSymmetricOuterSubgroup Γ).index = 2 ^ Nat.card V := by
  rw [index_pureSymmetricOuterSubgroup_of_hasNoTransvections hΓ]
  have hcard : Nat.card (Γ ≃g Γ) = 1 :=
    @Nat.card_unique (Γ ≃g Γ) ⟨1⟩ hAut
  rw [hcard, mul_one]

/-- Under `HasNoTransvections Γ` for finite `V`, `PSO(A(Γ))` has finite index in `Out(A(Γ))`. -/
theorem finiteIndex_pureSymmetricOuterSubgroup_of_hasNoTransvections {Γ : SimpleGraph V} [Finite V]
    (hΓ : HasNoTransvections Γ) : (pureSymmetricOuterSubgroup Γ).FiniteIndex := by
  have := finite_graphIso Γ
  rw [Subgroup.finiteIndex_iff, index_pureSymmetricOuterSubgroup_of_hasNoTransvections hΓ]
  have hpos : 0 < Nat.card (Γ ≃g Γ) := Nat.card_pos_iff.mpr ⟨⟨1⟩, inferInstance⟩
  exact Nat.mul_ne_zero (pow_ne_zero _ (by decide)) hpos.ne'

end QuotientAndIndex

section TransvectionInfiniteIndex

variable {V : Type*}

private lemma leftTransvection_zpow_raagGen_right {Γ : SimpleGraph V} {u v : V}
    (huv : u ≠ v) (hsub : Γ.neighborSet u ⊆ closedStar Γ v) (n : ℤ) :
    ((leftTransvection Γ huv hsub) ^ n) (Γ.raagGen v) = Γ.raagGen v := by
  let T := leftTransvection Γ huv hsub
  change (T ^ n) (Γ.raagGen v) = Γ.raagGen v
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, MulAut.mul_apply, leftTransvection_raagGen_of_ne Γ huv hsub huv.symm, ih]
  | pred k ih =>
    rw [zpow_sub_one, MulAut.mul_apply]
    change (T ^ (- (k : ℤ))) (T.symm (Γ.raagGen v)) = Γ.raagGen v
    rw [leftTransvection_symm_raagGen_of_ne Γ huv hsub huv.symm, ih]

private lemma leftTransvection_zpow_raagGen_left {Γ : SimpleGraph V} {u v : V}
    (huv : u ≠ v) (hsub : Γ.neighborSet u ⊆ closedStar Γ v) (n : ℤ) :
    ((leftTransvection Γ huv hsub) ^ n) (Γ.raagGen u) = Γ.raagGen v ^ n * Γ.raagGen u := by
  let T := leftTransvection Γ huv hsub
  change (T ^ n) (Γ.raagGen u) = Γ.raagGen v ^ n * Γ.raagGen u
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, MulAut.mul_apply, leftTransvection_raagGen_self, map_mul,
      leftTransvection_zpow_raagGen_right huv hsub k, ih, ← mul_assoc, ← zpow_one_add, add_comm]
  | pred k ih =>
    rw [zpow_sub_one, MulAut.mul_apply]
    change (T ^ (-(k : ℤ))) (T.symm (Γ.raagGen u)) = Γ.raagGen v ^ (-(k : ℤ) - 1) * Γ.raagGen u
    rw [leftTransvection_symm_raagGen_self, map_mul, map_inv,
      leftTransvection_zpow_raagGen_right huv hsub _, ih, ← mul_assoc, ← zpow_neg_one, ← zpow_add]
    congr 2
    ring

/-- **Converse (Infinite Index from a Transvection)**: for an arbitrary (possibly infinite) simple
graph `Γ`, if there exist distinct vertices `u ≠ v` with `Γ.neighborSet u ⊆ closedStar Γ v`, then
`PSO(A(Γ))` does not have finite index in `Out(A(Γ))`. -/
theorem not_finiteIndex_pureSymmetricOuterSubgroup_of_exists_transvection {Γ : SimpleGraph V}
    {u v : V} (huv : u ≠ v) (hsub : Γ.neighborSet u ⊆ closedStar Γ v) :
    ¬ (pureSymmetricOuterSubgroup Γ).FiniteIndex := by
  rw [finiteIndex_pureSymmetricOuterSubgroup_iff]
  intro hfi
  let T := leftTransvection Γ huv hsub
  have hinj : Function.Injective
      (fun n : ℤ ↦ (QuotientGroup.mk (T ^ n) :
        MulAut Γ.RightAngledArtinGroup ⧸ pureSymmetricAutSubgroup Γ)) := by
    intro m n hmn
    have hmem : T ^ (n - m) ∈ pureSymmetricAutSubgroup Γ := by
      have h1 := QuotientGroup.eq.mp hmn
      rwa [← zpow_neg, ← zpow_add, neg_add_eq_sub] at h1
    have hker := pureSymmetricAutSubgroup_le_ker_abelianizationRepr Γ hmem
    rw [MonoidHom.mem_ker] at hker
    have hgen := DFunLike.congr_fun (congrArg (fun α : MulAut _ ↦ α) hker)
      (Multiplicative.ofAdd (Finsupp.single u (1 : ℤ)))
    rw [abelianizationRepr_apply_ofAdd_single, leftTransvection_zpow_raagGen_left huv hsub] at hgen
    have hcoord := congrArg (fun a : Multiplicative (V →₀ ℤ) ↦ a.toAdd v) hgen
    simp only [map_mul, map_zpow, toFinsuppInt_raagGen, toAdd_mul, toAdd_zpow, toAdd_ofAdd,
      FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne huv.symm, mul_one, add_zero, MulAut.one_apply] at hcoord
    omega
  have hfin : Finite (MulAut Γ.RightAngledArtinGroup ⧸ pureSymmetricAutSubgroup Γ) :=
    Subgroup.finite_quotient_of_finiteIndex
  have := Finite.of_injective _ hinj
  exact not_finite ℤ

/-- Under a transvection pair `u ≠ v` with `Γ.neighborSet u ⊆ closedStar Γ v`, the Mathlib
subgroup index `(pureSymmetricOuterSubgroup Γ).index` equals `0` (infinite index). -/
theorem index_pureSymmetricOuterSubgroup_eq_zero_of_exists_transvection {Γ : SimpleGraph V}
    {u v : V} (huv : u ≠ v) (hsub : Γ.neighborSet u ⊆ closedStar Γ v) :
    (pureSymmetricOuterSubgroup Γ).index = 0 := by
  by_contra hne
  exact not_finiteIndex_pureSymmetricOuterSubgroup_of_exists_transvection huv hsub
    (Subgroup.finiteIndex_iff.mpr hne)

/-- **Wade--Brück Finite-Index Characterization**: for a finite simple graph `Γ`, `PSO(A(Γ))` has
finite index in `Out(A(Γ))` if and only if `Γ` has no transvections. -/
theorem finiteIndex_pureSymmetricOuterSubgroup_iff_hasNoTransvections [Finite V]
    (Γ : SimpleGraph V) :
    (pureSymmetricOuterSubgroup Γ).FiniteIndex ↔ HasNoTransvections Γ := by
  refine ⟨fun hfi v w hsub ↦ ?_, finiteIndex_pureSymmetricOuterSubgroup_of_hasNoTransvections⟩
  by_contra hne
  exact not_finiteIndex_pureSymmetricOuterSubgroup_of_exists_transvection hne hsub hfi

end TransvectionInfiniteIndex

section Sharpness

/-- The countably infinite disjoint union `⨆_{m ∈ ℕ} C_5` of `5`-cycles on `ℕ × ZMod 5`, where
`(m, i)` and `(n, j)` are adjacent iff `m = n` and `j - i ∈ {1, -1}` in `ZMod 5`. -/
def infiniteC5Union : SimpleGraph (ℕ × ZMod 5) where
  Adj x y := x.1 = y.1 ∧ (y.2 - x.2 = 1 ∨ y.2 - x.2 = -1)
  symm := ⟨fun x y ⟨hmn, h⟩ ↦
    ⟨hmn.symm, h.elim (fun h1 ↦ Or.inr (by linear_combination -h1))
      (fun h1 ↦ Or.inl (by linear_combination -h1))⟩⟩
  loopless := ⟨fun ⟨m, i⟩ h ↦ by
    rcases h.2 with h1 | h1 <;> simp only [sub_self] at h1
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)⟩

/-- Definitional unfolding of adjacency in `SimpleGraph.RightAngledArtinGroup.infiniteC5Union`. -/
theorem infiniteC5Union_def :
    infiniteC5Union.Adj = fun x y ↦ x.1 = y.1 ∧ (y.2 - x.2 = 1 ∨ y.2 - x.2 = -1) := by
  rfl

/-- Adjacency characterization for `SimpleGraph.RightAngledArtinGroup.infiniteC5Union`. -/
@[simp, grind =]
theorem infiniteC5Union_adj {x y : ℕ × ZMod 5} :
    infiniteC5Union.Adj x y ↔ x.1 = y.1 ∧ (y.2 - x.2 = 1 ∨ y.2 - x.2 = -1) := by
  rfl

/-- `infiniteC5Union` has no transvections. -/
theorem hasNoTransvections_infiniteC5Union : HasNoTransvections infiniteC5Union := by
  rintro ⟨m, i⟩ ⟨n, j⟩ hsub
  have hplus : (m, i + 1) ∈ infiniteC5Union.neighborSet (m, i) := by
    simp [infiniteC5Union_adj]
  have hminus : (m, i - 1) ∈ infiniteC5Union.neighborSet (m, i) := by
    simp [infiniteC5Union_adj]
  have hp := mem_closedStar_iff.mp (hsub hplus)
  have hm := mem_closedStar_iff.mp (hsub hminus)
  have hmn : m = n := by
    rcases hp with hEq | hadj
    · exact congrArg Prod.fst hEq
    · exact hadj.1.symm
  subst hmn
  have hd_plus : (i + 1 - j = 0) ∨ (i + 1 - j = 1) ∨ (i + 1 - j = -1) := by
    rcases hp with hEq | hadj
    · left; have hj : i + 1 = j := congrArg Prod.snd hEq; rw [hj, sub_self]
    · right; exact hadj.2
  have hd_minus : (i - 1 - j = 0) ∨ (i - 1 - j = 1) ∨ (i - 1 - j = -1) := by
    rcases hm with hEq | hadj
    · left; have hj : i - 1 = j := congrArg Prod.snd hEq; rw [hj, sub_self]
    · right; exact hadj.2
  have hji : j - i = 0 := by
    have hkey : ∀ d : ZMod 5,
        (1 - d = 0 ∨ 1 - d = 1 ∨ 1 - d = -1) →
        (-1 - d = 0 ∨ -1 - d = 1 ∨ -1 - d = -1) → d = 0 := by
      decide
    refine hkey (j - i) ?_ ?_
    · have : 1 - (j - i) = i + 1 - j := by ring
      rwa [this]
    · have : -1 - (j - i) = i - 1 - j := by ring
      rwa [this]
  have hij : i = j := (sub_eq_zero.mp hji).symm
  exact Prod.ext rfl hij

/-- **Sharpness of Finiteness**: `PSO(A(infiniteC5Union))` does not have finite index in
`Out(A(infiniteC5Union))`, even though `infiniteC5Union` has no transvections. -/
theorem not_finiteIndex_pureSymmetricOuterSubgroup_infiniteC5Union :
    ¬ (pureSymmetricOuterSubgroup infiniteC5Union).FiniteIndex := by
  classical
  intro hfi
  let ε : ℕ → Multiplicative ((ℕ × ZMod 5) → ZMod 2) :=
    fun k ↦ Multiplicative.ofAdd (fun p ↦ if p.1 = k then 1 else 0)
  have hinj : Function.Injective
      (fun k : ℕ ↦ (QuotientGroup.mk (inversionGraphAutOutHom infiniteC5Union ⟨ε k, 1⟩) :
        MulAut.OutAut infiniteC5Union.RightAngledArtinGroup ⧸
          pureSymmetricOuterSubgroup infiniteC5Union)) := by
    intro k₁ k₂ hk
    have hmem : inversionGraphAutOutHom infiniteC5Union (⟨ε k₁, 1⟩⁻¹ * ⟨ε k₂, 1⟩) ∈
        pureSymmetricOuterSubgroup infiniteC5Union := by
      rw [map_mul, map_inv]
      exact QuotientGroup.eq.mp hk
    have hbot : inversionGraphAutOutHom infiniteC5Union (⟨ε k₁, 1⟩⁻¹ * ⟨ε k₂, 1⟩) ∈
        (inversionGraphAutOutHom infiniteC5Union).range ⊓
          pureSymmetricOuterSubgroup infiniteC5Union := ⟨⟨_, rfl⟩, hmem⟩
    rw [disjoint_range_inversionGraphAutOutHom_pureSymmetricOuterSubgroup, Subgroup.mem_bot] at hbot
    have hx : (⟨ε k₁, 1⟩ : InversionGraphAutSemidirect infiniteC5Union)⁻¹ * ⟨ε k₂, 1⟩ = 1 :=
      inversionGraphAutOutHom_injective infiniteC5Union (hbot.trans (map_one _).symm)
    have hε : ε k₁ = ε k₂ := congrArg SemidirectProduct.left (inv_mul_eq_one.mp hx)
    have hval := congrArg (fun a : Multiplicative ((ℕ × ZMod 5) → ZMod 2) ↦ a.toAdd (k₁, 0)) hε
    simp only [ε, toAdd_ofAdd, ↓reduceIte] at hval
    by_contra hne
    simp [hne] at hval
  have hfin : Finite (MulAut.OutAut infiniteC5Union.RightAngledArtinGroup ⧸
      pureSymmetricOuterSubgroup infiniteC5Union) :=
    Subgroup.finite_quotient_of_finiteIndex
  have := Finite.of_injective _ hinj
  exact not_finite ℕ

/-- The Mathlib index of `PSO(A(infiniteC5Union))` in `Out(A(infiniteC5Union))` equals `0`. -/
theorem index_pureSymmetricOuterSubgroup_infiniteC5Union :
    (pureSymmetricOuterSubgroup infiniteC5Union).index = 0 := by
  by_contra hne
  exact not_finiteIndex_pureSymmetricOuterSubgroup_infiniteC5Union
    (Subgroup.finiteIndex_iff.mpr hne)

end Sharpness

end RightAngledArtinGroup

end SimpleGraph

end
