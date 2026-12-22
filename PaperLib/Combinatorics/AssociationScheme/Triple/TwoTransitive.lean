module

public import PaperLib.Combinatorics.AssociationScheme.Triple.Defs
public import Mathlib.Algebra.Group.Action.Prod
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases

/-!
# Association Schemes on Triples from Doubly Transitive Group Actions

Constructs association schemes on triples (ASTs) from doubly transitive group actions,
establishing the Mesner--Bhattacharya (1990) orbit characterization, valency formula via
two-point stabilizers, and explicit examples on `Fin 3` and `Fin 2`:

* Compatibility of the diagonal group action on $\Omega \times \Omega \times \Omega$ with the
  right $S_3$-action `permuteTriple`, and the `SubMulAction` `distinctTriples` of triples with
  pairwise distinct coordinates.
* The two-point stabilizer `twoPointStab G u v` (`fixingSubgroup G {u, v}`) and the bijection
  between $(x, y)$-fibers of $G$-orbits on triples and $G_{u,v}$-orbits on
  $\Omega \setminus \{u, v\}$ (both on $\Omega$ and on
  `SubMulAction.ofFixingSubgroup G {u, v}`).
* `valency_eq_natCard_orbit_twoPointStab` and `valency_eq_natCard_orbit_subMulAction`: valency
  formula $n_i = |G_{u,v} \cdot z|$ for any $G$-orbit relation $R_i = G \cdot (u, v, z)$ of an
  AST with $u \ne v$.
* `isTripleAssociationScheme_of_twoTransitive_orbits` and
  `isTripleAssociationScheme_of_twoTransitive_pairwiseDisjoint`: general theorems showing that any
  partition of $\Omega^3$ ($|\Omega| \ge 3$) whose degenerate classes are $R_0, R_1, R_2, R_3$ and
  whose remaining classes $R_4, \dots, R_m$ ($m \ge 4$) are single $G$-orbits of pairwise-distinct
  triples under a doubly transitive group $G$ forms an AST.
* `twoTransitiveNumClasses` and `twoTransitiveRel`: canonical AST induced by any doubly transitive
  action on a finite set $\Omega$ with $|\Omega| \ge 3$, together with
  `twoTransitiveNumClasses_eq_add_three` and `twoTransitiveNumClasses_add_one_eq_add_four`
  identifying the class count and total relation count with the number of $G_{u,v}$-orbits on
  $\Omega \setminus \{u, v\}$ plus $3$ and $4$ respectively.
* Explicit example via `Equiv.Perm (Fin 3)` and sharpness at $|\Omega| = 2$ via
  `Equiv.Perm (Fin 2)`.

## Main declarations

* `AssociationScheme.Triple.tripleAt_smul`, `AssociationScheme.Triple.smul_triple`,
  `AssociationScheme.Triple.smul_permuteTriple`,
  `AssociationScheme.Triple.image_permuteTriple_orbit`,
  `AssociationScheme.Triple.distinctTriples`: diagonal group action on triples and compatibility
  with `permuteTriple`.
* `AssociationScheme.Triple.twoPointStab`, `AssociationScheme.Triple.mem_twoPointStab_iff`,
  `AssociationScheme.Triple.mem_orbit_triple_iff_mem_orbit_twoPointStab`,
  `AssociationScheme.Triple.fiberOrbitEquiv`,
  `AssociationScheme.Triple.fiberOrbitSubMulActionEquiv`: two-point stabilizer and orbit-fiber
  bijections.
* `AssociationScheme.Triple.valency_eq_natCard_orbit_twoPointStab`,
  `AssociationScheme.Triple.valency_eq_natCard_orbit_subMulAction`,
  `AssociationScheme.Triple.isTripleAssociationScheme_of_twoTransitive_orbits`,
  `AssociationScheme.Triple.isTripleAssociationScheme_of_twoTransitive_pairwiseDisjoint`:
  Mesner--Bhattacharya valency formula and AST criterion for doubly transitive orbit partitions.
* `AssociationScheme.Triple.twoTransitiveNumClasses`, `AssociationScheme.Triple.twoTransitiveRel`,
  `AssociationScheme.Triple.isTripleAssociationScheme_twoTransitiveRel`,
  `AssociationScheme.Triple.distinctTriplesOrbitQuotientEquiv`,
  `AssociationScheme.Triple.twoTransitiveNumClasses_eq_add_three`,
  `AssociationScheme.Triple.twoTransitiveNumClasses_add_one_eq_add_four`,
  `AssociationScheme.Triple.twoTransitiveNumClasses_eq_four_of_three_pretransitive`: canonical
  orbit AST and class-count formula.
* `AssociationScheme.Triple.twoTransitiveNumClasses_perm_finThree`,
  `AssociationScheme.Triple.isTripleAssociationScheme_twoTransitiveRel_perm_finThree`,
  `AssociationScheme.Triple.exists_twoTransitive_isTripleAssociationScheme`,
  `AssociationScheme.Triple.perm_finTwo_twoTransitive_not_isTripleAssociationScheme`: examples on
  `Fin 3` and sharpness at $|\Omega| = 2$.

## References

* Jose Maria P. Balmaceda, Dom Vito A. Briones, Joris N. Buloron, *Association Scheme on Triples
  from the Unitary Group*, arXiv:2511.01604 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace AssociationScheme.Triple

section DiagonalAction

/-- Coordinate lookup commutes with scalar multiplication on `Ω × Ω × Ω`. -/
@[simp] lemma tripleAt_smul {G Ω : Type*} [SMul G Ω] (g : G) (t : Ω × Ω × Ω) (k : Fin 3) :
    tripleAt (g • t) k = g • tripleAt t k := by
  rcases t with ⟨x, y, z⟩
  fin_cases k <;> simp

/-- Explicit coordinatewise formula for the diagonal action on `Ω × Ω × Ω`. -/
lemma smul_triple {G Ω : Type*} [SMul G Ω] (g : G) (x y z : Ω) :
    g • (x, y, z) = (g • x, g • y, g • z) := rfl

/-- The diagonal action on triples commutes with coordinate permutation `permuteTriple`. -/
@[simp] lemma smul_permuteTriple {G Ω : Type*} [SMul G Ω] (g : G)
    (σ : Equiv.Perm (Fin 3)) (t : Ω × Ω × Ω) :
    g • permuteTriple σ t = permuteTriple σ (g • t) := by
  apply tripleAt_injective
  ext k
  simp

/-- Coordinate permutation maps a $G$-orbit on triples onto the $G$-orbit of the permuted
triple. -/
@[simp] lemma image_permuteTriple_orbit {G Ω : Type*} [Group G] [MulAction G Ω]
    (σ : Equiv.Perm (Fin 3)) (t : Ω × Ω × Ω) :
    permuteTriple σ '' MulAction.orbit G t = MulAction.orbit G (permuteTriple σ t) := by
  ext s
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨g, smul_permuteTriple g σ t⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g • t, MulAction.mem_orbit t g, (smul_permuteTriple g σ t).symm⟩

/-- The $G$-invariant subaction of triples in $\Omega^3$ with pairwise distinct coordinates. -/
def distinctTriples (G Ω : Type*) [Group G] [MulAction G Ω] : SubMulAction G (Ω × Ω × Ω) where
  carrier := {t : Ω × Ω × Ω | t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2}
  smul_mem' g _ ht :=
    ⟨(MulAction.injective g).ne ht.1,
     (MulAction.injective g).ne ht.2.1,
     (MulAction.injective g).ne ht.2.2⟩

lemma distinctTriples_def (G Ω : Type*) [Group G] [MulAction G Ω] :
    (distinctTriples G Ω).carrier =
      {t : Ω × Ω × Ω | t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2} := by rfl

@[simp, grind =] lemma mem_distinctTriples_iff {G Ω : Type*} [Group G] [MulAction G Ω]
    {t : Ω × Ω × Ω} :
    t ∈ distinctTriples G Ω ↔ t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 :=
  Iff.rfl

private lemma pairwise_ne_permuteTriple {Ω : Type*} {σ : Equiv.Perm (Fin 3)} {t : Ω × Ω × Ω}
    (h12 : t.1 ≠ t.2.1) (h23 : t.2.1 ≠ t.2.2) (h13 : t.1 ≠ t.2.2) :
    (permuteTriple σ t).1 ≠ (permuteTriple σ t).2.1 ∧
      (permuteTriple σ t).2.1 ≠ (permuteTriple σ t).2.2 ∧
      (permuteTriple σ t).1 ≠ (permuteTriple σ t).2.2 := by
  have hinj : Function.Injective (tripleAt t) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h' : tripleAt (permuteTriple σ t) 0 = tripleAt (permuteTriple σ t) 1 := by
      simpa [tripleAt_zero, tripleAt_one] using h
    rw [tripleAt_permuteTriple, tripleAt_permuteTriple] at h'
    exact absurd (σ.injective (hinj h')) (by decide)
  · intro h
    have h' : tripleAt (permuteTriple σ t) 1 = tripleAt (permuteTriple σ t) 2 := by
      simpa [tripleAt_one, tripleAt_two] using h
    rw [tripleAt_permuteTriple, tripleAt_permuteTriple] at h'
    exact absurd (σ.injective (hinj h')) (by decide)
  · intro h
    have h' : tripleAt (permuteTriple σ t) 0 = tripleAt (permuteTriple σ t) 2 := by
      simpa [tripleAt_zero, tripleAt_two] using h
    rw [tripleAt_permuteTriple, tripleAt_permuteTriple] at h'
    exact absurd (σ.injective (hinj h')) (by decide)

end DiagonalAction

section TwoPointStabilizer

/-- The two-point stabilizer $G_{u, v} = \{g \in G \mid g \cdot u = u \land g \cdot v = v\}$ of a
pair $(u, v)$ in $\Omega$. -/
abbrev twoPointStab (G : Type*) {Ω : Type*} [Group G] [MulAction G Ω] (u v : Ω) : Subgroup G :=
  fixingSubgroup G ({u, v} : Set Ω)

lemma twoPointStab_def (G : Type*) {Ω : Type*} [Group G] [MulAction G Ω] (u v : Ω) :
    twoPointStab G u v = fixingSubgroup G ({u, v} : Set Ω) := rfl

lemma mem_twoPointStab_iff {G Ω : Type*} [Group G] [MulAction G Ω]
    {u v : Ω} {g : G} : g ∈ twoPointStab G u v ↔ g • u = u ∧ g • v = v := by
  simp [twoPointStab, mem_fixingSubgroup_iff]

/-- Membership in `SubMulAction.ofFixingSubgroup G {u, v}` means avoiding `u` and `v`. -/
private lemma mem_ofFixingSubgroup_pair_iff {G Ω : Type*} [Group G] [MulAction G Ω] {u v x : Ω} :
    x ∈ SubMulAction.ofFixingSubgroup G ({u, v} : Set Ω) ↔ x ≠ u ∧ x ≠ v := by
  rw [SubMulAction.mem_ofFixingSubgroup_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]

/-- A triple $(u, v, w)$ lies in the $G$-orbit of $(u, v, z)$ if and only if $w$ lies in the
$G_{u, v}$-orbit of $z$. -/
lemma mem_orbit_triple_iff_mem_orbit_twoPointStab {G Ω : Type*} [Group G] [MulAction G Ω]
    {u v z w : Ω} :
    (u, v, w) ∈ MulAction.orbit G (u, v, z) ↔ w ∈ MulAction.orbit (twoPointStab G u v) z := by
  constructor
  · rintro ⟨g, hg⟩
    simp only [Prod.smul_mk, Prod.mk.injEq] at hg
    exact ⟨⟨g, mem_twoPointStab_iff.mpr ⟨hg.1, hg.2.1⟩⟩, hg.2.2⟩
  · rintro ⟨⟨g, hg⟩, rfl⟩
    obtain ⟨hgu, hgv⟩ := mem_twoPointStab_iff.mp hg
    exact ⟨g, by simp [Prod.smul_mk, hgu, hgv]⟩

/-- Orbits of `twoPointStab G u v` inside `SubMulAction.ofFixingSubgroup G {u, v}` agree with
the corresponding orbits in `Ω`. -/
lemma mem_orbit_twoPointStab_subMulAction_iff {G Ω : Type*} [Group G] [MulAction G Ω] {u v : Ω}
    (w₁ w₂ : SubMulAction.ofFixingSubgroup G ({u, v} : Set Ω)) :
    w₁ ∈ MulAction.orbit (twoPointStab G u v) w₂ ↔
      (w₁ : Ω) ∈ MulAction.orbit (twoPointStab G u v) (w₂ : Ω) := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h, rfl⟩
  · rintro ⟨h, hw⟩
    exact ⟨h, Subtype.ext hw⟩

/-- Specialization of `mem_orbit_triple_iff_mem_orbit_twoPointStab` to elements of
`SubMulAction.ofFixingSubgroup G {u, v}`. -/
lemma mem_orbit_triple_subMulAction_iff {G Ω : Type*} [Group G] [MulAction G Ω] {u v : Ω}
    (w₁ w₂ : SubMulAction.ofFixingSubgroup G ({u, v} : Set Ω)) :
    (u, v, (w₁ : Ω)) ∈ MulAction.orbit G (u, v, (w₂ : Ω)) ↔
      w₁ ∈ MulAction.orbit (twoPointStab G u v) w₂ :=
  mem_orbit_triple_iff_mem_orbit_twoPointStab.trans
    (mem_orbit_twoPointStab_subMulAction_iff w₁ w₂).symm

/-- Cardinality of a `twoPointStab G u v`-orbit in `SubMulAction.ofFixingSubgroup G {u, v}`
equals the cardinality of the ambient orbit in `Ω`. -/
lemma natCard_orbit_twoPointStab_eq_subMulAction {G Ω : Type*} [Group G] [MulAction G Ω]
    {u v : Ω} (w : SubMulAction.ofFixingSubgroup G ({u, v} : Set Ω)) :
    Nat.card (MulAction.orbit (twoPointStab G u v) w) =
      Nat.card (MulAction.orbit (twoPointStab G u v) (w : Ω)) := by
  refine Nat.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x.val, (mem_orbit_twoPointStab_subMulAction_iff x w).mp hx⟩
      invFun := fun ⟨y, hy⟩ ↦
        have hy_mem : y ∈ SubMulAction.ofFixingSubgroup G ({u, v} : Set Ω) := by
          obtain ⟨h, rfl⟩ := hy
          exact SubMulAction.smul_mem _ h w.property
        ⟨⟨y, hy_mem⟩, (mem_orbit_twoPointStab_subMulAction_iff ⟨y, hy_mem⟩ w).mpr hy⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext rfl }

/-- Given `g • x = u` and `g • y = v`, multiplication by `g` gives a bijection between the
`(x, y)`-fiber `{w | (x, y, w) ∈ G • (u, v, z)}` and `MulAction.orbit (twoPointStab G u v) z`. -/
def fiberOrbitEquiv {G Ω : Type*} [Group G] [MulAction G Ω] {u v z x y : Ω} (g : G)
    (hgx : g • x = u) (hgy : g • y = v) :
    {w : Ω // (x, y, w) ∈ MulAction.orbit G (u, v, z)} ≃
      MulAction.orbit (twoPointStab G u v) z where
  toFun w := by
    refine ⟨g • w.val, mem_orbit_triple_iff_mem_orbit_twoPointStab.mp ?_⟩
    obtain ⟨k, hk⟩ := MulAction.mem_orbit_iff.mp w.property
    refine ⟨g * k, ?_⟩
    change (g * k) • (u, v, z) = (u, v, g • w.val)
    rw [mul_smul, hk, smul_triple, hgx, hgy]
  invFun w' := by
    refine ⟨g⁻¹ • w'.val, ?_⟩
    obtain ⟨k, hk⟩ := MulAction.mem_orbit_iff.mp
      (mem_orbit_triple_iff_mem_orbit_twoPointStab.mpr w'.property)
    refine ⟨g⁻¹ * k, ?_⟩
    change (g⁻¹ * k) • (u, v, z) = (x, y, g⁻¹ • w'.val)
    rw [mul_smul, hk, smul_triple, inv_smul_eq_iff.mpr hgx.symm, inv_smul_eq_iff.mpr hgy.symm]
  left_inv w := Subtype.ext (inv_smul_smul g w.val)
  right_inv w' := Subtype.ext (smul_inv_smul g w'.val)

@[simp] lemma fiberOrbitEquiv_apply {G Ω : Type*} [Group G] [MulAction G Ω] {u v z x y : Ω}
    (g : G) (hgx : g • x = u) (hgy : g • y = v)
    (w : {w : Ω // (x, y, w) ∈ MulAction.orbit G (u, v, z)}) :
    ((fiberOrbitEquiv g hgx hgy w : MulAction.orbit (twoPointStab G u v) z) : Ω) = g • w.val := by
  rfl

/-- Subtype-valued version of `fiberOrbitEquiv` onto
`MulAction.orbit (twoPointStab G u v) w₀` inside `SubMulAction.ofFixingSubgroup G {u, v}`. -/
def fiberOrbitSubMulActionEquiv {G Ω : Type*} [Group G] [MulAction G Ω] {u v x y : Ω}
    (w₀ : SubMulAction.ofFixingSubgroup G ({u, v} : Set Ω)) (g : G) (hgx : g • x = u)
    (hgy : g • y = v) :
    {w : Ω // (x, y, w) ∈ MulAction.orbit G (u, v, (w₀ : Ω))} ≃
      MulAction.orbit (twoPointStab G u v) w₀ where
  toFun w :=
    have hmem : g • w.val ∈ MulAction.orbit (twoPointStab G u v) (w₀ : Ω) :=
      (fiberOrbitEquiv g hgx hgy w).property
    have hw_mem : g • w.val ∈ SubMulAction.ofFixingSubgroup G ({u, v} : Set Ω) := by
      obtain ⟨h, hh⟩ := hmem
      rw [← hh]
      exact SubMulAction.smul_mem _ h w₀.property
    ⟨⟨g • w.val, hw_mem⟩, (mem_orbit_twoPointStab_subMulAction_iff ⟨g • w.val, hw_mem⟩ w₀).mpr hmem⟩
  invFun w' :=
    have hmem : (w'.val : Ω) ∈ MulAction.orbit (twoPointStab G u v) (w₀ : Ω) :=
      (mem_orbit_twoPointStab_subMulAction_iff w'.val w₀).mp w'.property
    (fiberOrbitEquiv g hgx hgy).symm ⟨w'.val.val, hmem⟩
  left_inv w := Subtype.ext (inv_smul_smul g w.val)
  right_inv w' := Subtype.ext (Subtype.ext (smul_inv_smul g w'.val.val))

@[simp] lemma fiberOrbitSubMulActionEquiv_apply {G Ω : Type*} [Group G] [MulAction G Ω]
    {u v x y : Ω} (w₀ : SubMulAction.ofFixingSubgroup G ({u, v} : Set Ω)) (g : G)
    (hgx : g • x = u) (hgy : g • y = v)
    (w : {w : Ω // (x, y, w) ∈ MulAction.orbit G (u, v, (w₀ : Ω))}) :
    ((fiberOrbitSubMulActionEquiv w₀ g hgx hgy w :
      MulAction.orbit (twoPointStab G u v) w₀) : Ω) = g • w.val := by
  rfl

/-- Under a doubly transitive action, every pairwise-distinct triple `(x, y, z)` lies in the
$G$-orbit of `(u, v, w)` for some $w \in \Omega \setminus \{u, v\}$. -/
lemma exists_mem_orbit_of_pairwise_ne {G Ω : Type*} [Group G] [MulAction G Ω]
    [MulAction.IsMultiplyPretransitive G Ω 2] {u v x y z : Ω} (huv : u ≠ v) (hxy : x ≠ y)
    (hyz : y ≠ z) (hxz : x ≠ z) :
    ∃ w : SubMulAction.ofFixingSubgroup G ({u, v} : Set Ω),
      (x, y, z) ∈ MulAction.orbit G (u, v, (w : Ω)) := by
  obtain ⟨g, hgx, hgy⟩ := MulAction.is_two_pretransitive_iff.mp ‹_› hxy huv
  have hzu : g • z ≠ u := fun h ↦ hxz (MulAction.injective g (hgx.trans h.symm))
  have hzv : g • z ≠ v := fun h ↦ hyz (MulAction.injective g (hgy.trans h.symm))
  refine ⟨⟨g • z, mem_ofFixingSubgroup_pair_iff.mpr ⟨hzu, hzv⟩⟩, g⁻¹, ?_⟩
  simp only [smul_triple]
  exact Prod.ext (inv_smul_eq_iff.mpr hgx.symm)
    (Prod.ext (inv_smul_eq_iff.mpr hgy.symm) (inv_smul_smul g z))

/-- Under a doubly transitive action, the cardinality of the `(x, y)`-fiber (`x ≠ y`) of
`MulAction.orbit G (u, v, z)` (`u ≠ v`) equals `Nat.card (MulAction.orbit (twoPointStab G u v) z)`.
-/
lemma natCard_fiber_orbit_eq_natCard_orbit_twoPointStab {G Ω : Type*} [Group G] [MulAction G Ω]
    [MulAction.IsMultiplyPretransitive G Ω 2] {u v z x y : Ω} (huv : u ≠ v) (hxy : x ≠ y) :
    Nat.card {w : Ω // (x, y, w) ∈ MulAction.orbit G (u, v, z)} =
      Nat.card (MulAction.orbit (twoPointStab G u v) z) := by
  obtain ⟨g, hgx, hgy⟩ := MulAction.is_two_pretransitive_iff.mp ‹_› hxy huv
  exact Nat.card_congr (fiberOrbitEquiv g hgx hgy)

end TwoPointStabilizer

section TwoTransitiveAST

/-- Mesner--Bhattacharya valency formula: if a relation $R_i$ of an AST equals a single $G$-orbit
$G \cdot (u, v, z)$ with $u \ne v$, then its valency $n_i$ equals the size of the
$G_{u, v}$-orbit of $z$. -/
theorem valency_eq_natCard_orbit_twoPointStab {G Ω : Type*} [Group G] [MulAction G Ω] {m : ℕ}
    {R : Fin (m + 1) → Set (Ω × Ω × Ω)} (hR : IsTripleAssociationScheme R) {i : Fin (m + 1)}
    {u v z : Ω} (huv : u ≠ v) (hRi : R i = MulAction.orbit G (u, v, z)) :
    valency R i = Nat.card (MulAction.orbit (twoPointStab G u v) z) := by
  rw [hR.valency_eq_natCard i huv, hRi]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_orbit_triple_iff_mem_orbit_twoPointStab)

/-- Variant of `valency_eq_natCard_orbit_twoPointStab` stated on
`SubMulAction.ofFixingSubgroup G {u, v}`. -/
theorem valency_eq_natCard_orbit_subMulAction {G Ω : Type*} [Group G] [MulAction G Ω] {m : ℕ}
    {R : Fin (m + 1) → Set (Ω × Ω × Ω)} (hR : IsTripleAssociationScheme R) {i : Fin (m + 1)}
    {u v : Ω} (huv : u ≠ v) (w : SubMulAction.ofFixingSubgroup G ({u, v} : Set Ω))
    (hRi : R i = MulAction.orbit G (u, v, (w : Ω))) :
    valency R i = Nat.card (MulAction.orbit (twoPointStab G u v) w) := by
  rw [valency_eq_natCard_orbit_twoPointStab hR huv hRi, natCard_orbit_twoPointStab_eq_subMulAction]

/-- Mesner--Bhattacharya valency formula given `(u, v, z) ∈ R i` ($u \ne v$) for any AST relation
$R_i$ that is a single $G$-orbit. -/
theorem valency_eq_natCard_orbit_twoPointStab_of_mem {G Ω : Type*} [Group G] [MulAction G Ω]
    {m : ℕ} {R : Fin (m + 1) → Set (Ω × Ω × Ω)} (hR : IsTripleAssociationScheme R)
    {i : Fin (m + 1)} {u v z : Ω} (huv : u ≠ v) (hmem : (u, v, z) ∈ R i)
    (horb : ∃ t : Ω × Ω × Ω, R i = MulAction.orbit G t) :
    valency R i = Nat.card (MulAction.orbit (twoPointStab G u v) z) := by
  obtain ⟨t, ht⟩ := horb
  have hmem' : (u, v, z) ∈ MulAction.orbit G t := ht ▸ hmem
  exact valency_eq_natCard_orbit_twoPointStab hR huv
    (ht.trans (MulAction.orbit_eq_iff.mpr hmem').symm)

private lemma exists_smul_degenerate_of_twoTransitive {G Ω : Type*} [Group G] [MulAction G Ω]
    [MulAction.IsMultiplyPretransitive G Ω 2] {m : ℕ} {R : Fin (m + 1) → Set (Ω × Ω × Ω)}
    (hm : 4 ≤ m) (h0 : R 0 = {t : Ω × Ω × Ω | t.1 = t.2.1 ∧ t.2.1 = t.2.2})
    (h1 : R 1 = {t : Ω × Ω × Ω | t.2.1 = t.2.2 ∧ t.1 ≠ t.2.1})
    (h2 : R 2 = {t : Ω × Ω × Ω | t.1 = t.2.2 ∧ t.1 ≠ t.2.1})
    (h3 : R 3 = {t : Ω × Ω × Ω | t.1 = t.2.1 ∧ t.1 ≠ t.2.2})
    {l : Fin (m + 1)} (hl : l.val < 4) {t₀ t : Ω × Ω × Ω} (ht₀ : t₀ ∈ R l) (ht : t ∈ R l) :
    ∃ g : G, g • t₀ = t := by
  have : MulAction.IsPretransitive G Ω := MulAction.isPretransitive_of_is_two_pretransitive
  have hfin1 : (1 : Fin (m + 1)).val = 1 := Nat.mod_eq_of_lt (show 1 < m + 1 by omega)
  have hfin2 : (2 : Fin (m + 1)).val = 2 := Nat.mod_eq_of_lt (show 2 < m + 1 by omega)
  have hfin3 : (3 : Fin (m + 1)).val = 3 := Nat.mod_eq_of_lt (show 3 < m + 1 by omega)
  rcases t₀ with ⟨x₀, y₀, z₀⟩; rcases t with ⟨x, y, z⟩
  rcases l with ⟨lval, hlval⟩
  dsimp only at hl
  have hcases : lval = 0 ∨ lval = 1 ∨ lval = 2 ∨ lval = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · have hl0 : (⟨0, hlval⟩ : Fin (m + 1)) = 0 := rfl
    rw [hl0, h0] at ht₀ ht
    rcases ht₀ with ⟨h10, h20⟩; rcases ht with ⟨h1t, h2t⟩
    dsimp only at h10 h20 h1t h2t; subst y₀; subst z₀; subst y; subst z
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x₀ x
    exact ⟨g, by simp [hg]⟩
  · have hl1 : (⟨1, hlval⟩ : Fin (m + 1)) = 1 := Fin.ext hfin1.symm
    rw [hl1, h1] at ht₀ ht
    rcases ht₀ with ⟨h20, hne0⟩; rcases ht with ⟨h2t, hnet⟩
    dsimp only at h20 hne0 h2t hnet; subst z₀; subst z
    obtain ⟨g, hg1, hg2⟩ := MulAction.is_two_pretransitive_iff.mp ‹_› hne0 hnet
    exact ⟨g, by simp [hg1, hg2]⟩
  · have hl2 : (⟨2, hlval⟩ : Fin (m + 1)) = 2 := Fin.ext hfin2.symm
    rw [hl2, h2] at ht₀ ht
    rcases ht₀ with ⟨h10, hne0⟩; rcases ht with ⟨h1t, hnet⟩
    dsimp only at h10 hne0 h1t hnet; subst z₀; subst z
    obtain ⟨g, hg1, hg2⟩ := MulAction.is_two_pretransitive_iff.mp ‹_› hne0 hnet
    exact ⟨g, by simp [hg1, hg2]⟩
  · have hl3 : (⟨3, hlval⟩ : Fin (m + 1)) = 3 := Fin.ext hfin3.symm
    rw [hl3, h3] at ht₀ ht
    rcases ht₀ with ⟨h10, hne0⟩; rcases ht with ⟨h1t, hnet⟩
    dsimp only at h10 hne0 h1t hnet; subst y₀; subst y
    obtain ⟨g, hg1, hg2⟩ := MulAction.is_two_pretransitive_iff.mp ‹_› hne0 hnet
    exact ⟨g, by simp [hg1, hg2]⟩

private lemma trivialSchemeRel_eq_of_lt_four {Ω : Type*} {m : ℕ} (hm : 4 ≤ m)
    {R : Fin (m + 1) → Set (Ω × Ω × Ω)}
    (h0 : R 0 = {t : Ω × Ω × Ω | t.1 = t.2.1 ∧ t.2.1 = t.2.2})
    (h1 : R 1 = {t : Ω × Ω × Ω | t.2.1 = t.2.2 ∧ t.1 ≠ t.2.1})
    (h2 : R 2 = {t : Ω × Ω × Ω | t.1 = t.2.2 ∧ t.1 ≠ t.2.1})
    (h3 : R 3 = {t : Ω × Ω × Ω | t.1 = t.2.1 ∧ t.1 ≠ t.2.2})
    (s : Fin 5) (hs4 : s.val < 4) (hs : s.val < m + 1) :
    trivialSchemeRel Ω s = R ⟨s.val, hs⟩ := by
  have hfin1 : (1 : Fin (m + 1)).val = 1 := Nat.mod_eq_of_lt (show 1 < m + 1 by omega)
  have hfin2 : (2 : Fin (m + 1)).val = 2 := Nat.mod_eq_of_lt (show 2 < m + 1 by omega)
  have hfin3 : (3 : Fin (m + 1)).val = 3 := Nat.mod_eq_of_lt (show 3 < m + 1 by omega)
  fin_cases s <;> dsimp only
  · rw [show (⟨0, by decide⟩ : Fin 5) = 0 from rfl, trivialSchemeRel_zero]
    exact h0.symm
  · rw [show (⟨1, by decide⟩ : Fin 5) = 1 from rfl, trivialSchemeRel_one,
      show (⟨1, hs⟩ : Fin (m + 1)) = 1 from Fin.ext hfin1.symm]
    exact h1.symm
  · rw [show (⟨2, by decide⟩ : Fin 5) = 2 from rfl, trivialSchemeRel_two,
      show (⟨2, hs⟩ : Fin (m + 1)) = 2 from Fin.ext hfin2.symm]
    exact h2.symm
  · rw [show (⟨3, by decide⟩ : Fin 5) = 3 from rfl, trivialSchemeRel_three,
      show (⟨3, hs⟩ : Fin (m + 1)) = 3 from Fin.ext hfin3.symm]
    exact h3.symm
  · exact absurd hs4 (by decide)

/-- General Mesner--Bhattacharya theorem: if a doubly transitive group $G$ acts on a finite set
$\Omega$ with $|\Omega| \ge 3$, and a partition $(R_0, \dots, R_m)$ ($m \ge 4$) of $\Omega^3$
has the four canonical degenerate relations $R_0, R_1, R_2, R_3$ and each nontrivial relation $R_i$
($i \ge 4$) equal to a single $G$-orbit of a pairwise-distinct triple, then $R$ is an association
scheme on triples. -/
theorem isTripleAssociationScheme_of_twoTransitive_orbits {G Ω : Type*} [Group G] [MulAction G Ω]
    [MulAction.IsMultiplyPretransitive G Ω 2] (hΩ : 3 ≤ Nat.card Ω) {m : ℕ} (hm : 4 ≤ m)
    {R : Fin (m + 1) → Set (Ω × Ω × Ω)} (huniq : ∀ x y z : Ω, ∃! i : Fin (m + 1), (x, y, z) ∈ R i)
    (horb : ∀ i : Fin (m + 1), 4 ≤ i.val →
      ∃ t : Ω × Ω × Ω, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 ∧ R i = MulAction.orbit G t)
    (h0 : R 0 = {t : Ω × Ω × Ω | t.1 = t.2.1 ∧ t.2.1 = t.2.2})
    (h1 : R 1 = {t : Ω × Ω × Ω | t.2.1 = t.2.2 ∧ t.1 ≠ t.2.1})
    (h2 : R 2 = {t : Ω × Ω × Ω | t.1 = t.2.2 ∧ t.1 ≠ t.2.1})
    (h3 : R 3 = {t : Ω × Ω × Ω | t.1 = t.2.1 ∧ t.1 ≠ t.2.2}) :
    IsTripleAssociationScheme R := by
  have htriv := isTripleAssociationScheme_trivialSchemeRel hΩ
  obtain ⟨a, b, _, hab, _, _⟩ := htriv.exists_triple_ne
  have hfin1 : (1 : Fin (m + 1)).val = 1 := Nat.mod_eq_of_lt (show 1 < m + 1 by omega)
  have hfin2 : (2 : Fin (m + 1)).val = 2 := Nat.mod_eq_of_lt (show 2 < m + 1 by omega)
  have hfin3 : (3 : Fin (m + 1)).val = 3 := Nat.mod_eq_of_lt (show 3 < m + 1 by omega)
  have hnonempty : ∀ i : Fin (m + 1), (R i).Nonempty := by
    intro i
    rcases lt_or_ge i.val 4 with hi | hi
    · rcases i with ⟨ival, hival⟩; dsimp only at hi
      have hcases : ival = 0 ∨ ival = 1 ∨ ival = 2 ∨ ival = 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · exact ⟨(a, a, a), by
          rw [show (⟨0, hival⟩ : Fin (m + 1)) = 0 from rfl, h0]; exact ⟨rfl, rfl⟩⟩
      · exact ⟨(a, b, b), by
          rw [show (⟨1, hival⟩ : Fin (m + 1)) = 1 from Fin.ext hfin1.symm, h1]; exact ⟨rfl, hab⟩⟩
      · exact ⟨(a, b, a), by
          rw [show (⟨2, hival⟩ : Fin (m + 1)) = 2 from Fin.ext hfin2.symm, h2]; exact ⟨rfl, hab⟩⟩
      · exact ⟨(a, a, b), by
          rw [show (⟨3, hival⟩ : Fin (m + 1)) = 3 from Fin.ext hfin3.symm, h3]; exact ⟨rfl, hab⟩⟩
    · obtain ⟨t, _, _, _, ht⟩ := horb i hi
      exact ⟨t, ht ▸ MulAction.mem_orbit_self t⟩
  have hinv : ∀ (r : Fin (m + 1)) (g : G) (t : Ω × Ω × Ω), t ∈ R r → g • t ∈ R r := by
    intro r g t ht
    rcases lt_or_ge r.val 4 with hr | hr
    · rcases r with ⟨rval, hrval⟩; dsimp only at hr
      have hcases : rval = 0 ∨ rval = 1 ∨ rval = 2 ∨ rval = 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · have hr0 : (⟨0, hrval⟩ : Fin (m + 1)) = 0 := rfl
        rw [hr0, h0] at ht ⊢; exact ⟨congrArg (g • ·) ht.1, congrArg (g • ·) ht.2⟩
      · have hr1 : (⟨1, hrval⟩ : Fin (m + 1)) = 1 := Fin.ext hfin1.symm
        rw [hr1, h1] at ht ⊢; exact ⟨congrArg (g • ·) ht.1, (MulAction.injective g).ne ht.2⟩
      · have hr2 : (⟨2, hrval⟩ : Fin (m + 1)) = 2 := Fin.ext hfin2.symm
        rw [hr2, h2] at ht ⊢; exact ⟨congrArg (g • ·) ht.1, (MulAction.injective g).ne ht.2⟩
      · have hr3 : (⟨3, hrval⟩ : Fin (m + 1)) = 3 := Fin.ext hfin3.symm
        rw [hr3, h3] at ht ⊢; exact ⟨congrArg (g • ·) ht.1, (MulAction.injective g).ne ht.2⟩
    · obtain ⟨t₀, _, _, _, hrt⟩ := horb r hr
      rw [hrt] at ht ⊢
      exact MulAction.mem_orbit_trans (MulAction.mem_orbit t g) ht
  refine isTripleAssociationScheme_iff.mpr
    ⟨hm, hΩ, hnonempty, huniq, fun i ↦ ?_, fun i j k l ↦ ?_, fun i σ ↦ ?_, h0, h1, h2, h3⟩
  · refine ⟨Nat.card {w : Ω // (a, b, w) ∈ R i}, fun x y hxy ↦ ?_⟩
    obtain ⟨g, hgx, hgy⟩ := MulAction.is_two_pretransitive_iff.mp ‹_› hxy hab
    refine Nat.card_congr
      { toFun := fun ⟨w, hw⟩ ↦ ⟨g • w, by
          have hmem := hinv i g (x, y, w) hw
          rwa [smul_triple, hgx, hgy] at hmem⟩
        invFun := fun ⟨w', hw'⟩ ↦ ⟨g⁻¹ • w', by
          have hmem := hinv i g⁻¹ (a, b, w') hw'
          rwa [smul_triple, inv_smul_eq_iff.mpr hgx.symm, inv_smul_eq_iff.mpr hgy.symm] at hmem⟩
        left_inv := fun ⟨w, _⟩ ↦ Subtype.ext (inv_smul_smul g w)
        right_inv := fun ⟨w', _⟩ ↦ Subtype.ext (smul_inv_smul g w') }
  · obtain ⟨⟨x₀, y₀, z₀⟩, hmem₀⟩ := hnonempty l
    refine ⟨Nat.card (commonSet R i j k x₀ y₀ z₀), fun x y z hxyz ↦ ?_⟩
    have hsmul : ∃ g : G, g • (x₀, y₀, z₀) = (x, y, z) := by
      rcases lt_or_ge l.val 4 with hl | hl
      · exact exists_smul_degenerate_of_twoTransitive hm h0 h1 h2 h3 hl hmem₀ hxyz
      · obtain ⟨t₀, _, _, _, hlt⟩ := horb l hl
        rw [hlt] at hmem₀ hxyz
        exact MulAction.mem_orbit_trans hxyz (MulAction.mem_orbit_symm.mp hmem₀)
    obtain ⟨g, hg⟩ := hsmul
    simp only [smul_triple, Prod.mk.injEq] at hg
    rcases hg with ⟨hgx, hgy, hgz⟩
    refine (Nat.card_congr
      { toFun := fun ⟨w, hw⟩ ↦ ⟨g • w, by
          simp only [mem_commonSet_iff] at hw ⊢
          refine ⟨?_, ?_, ?_⟩
          · have := hinv i g (w, y₀, z₀) hw.1; rwa [smul_triple, hgy, hgz] at this
          · have := hinv j g (x₀, w, z₀) hw.2.1; rwa [smul_triple, hgx, hgz] at this
          · have := hinv k g (x₀, y₀, w) hw.2.2; rwa [smul_triple, hgx, hgy] at this⟩
        invFun := fun ⟨w', hw'⟩ ↦ ⟨g⁻¹ • w', by
          simp only [mem_commonSet_iff] at hw' ⊢
          have hx' : g⁻¹ • x = x₀ := inv_smul_eq_iff.mpr hgx.symm
          have hy' : g⁻¹ • y = y₀ := inv_smul_eq_iff.mpr hgy.symm
          have hz' : g⁻¹ • z = z₀ := inv_smul_eq_iff.mpr hgz.symm
          refine ⟨?_, ?_, ?_⟩
          · have := hinv i g⁻¹ (w', y, z) hw'.1; rwa [smul_triple, hy', hz'] at this
          · have := hinv j g⁻¹ (x, w', z) hw'.2.1; rwa [smul_triple, hx', hz'] at this
          · have := hinv k g⁻¹ (x, y, w') hw'.2.2; rwa [smul_triple, hx', hy'] at this⟩
        left_inv := fun ⟨w, _⟩ ↦ Subtype.ext (inv_smul_smul g w)
        right_inv := fun ⟨w', _⟩ ↦ Subtype.ext (smul_inv_smul g w') }).symm
  · rcases lt_or_ge i.val 4 with hi | hi
    · obtain ⟨k, hk⟩ := htriv.exists_permuteTriple ⟨i.val, by omega⟩ σ
      have hk4 : k.val < 4 := by
        by_contra! hge
        have hk4eq : k = 4 := Fin.ext (show k.val = 4 by have := k.isLt; omega)
        subst hk4eq
        obtain ⟨t₀, ht₀⟩ := htriv.nonempty ⟨i.val, by omega⟩
        have hperm_mem : permuteTriple σ t₀ ∈ trivialSchemeRel Ω 4 := by
          rw [hk]; exact Set.mem_image_of_mem _ ht₀
        have hne := htriv.pairwise_ne_of_four_le (by decide) hperm_mem
        have ht₀_ne : ¬ (t₀.1 ≠ t₀.2.1 ∧ t₀.2.1 ≠ t₀.2.2 ∧ t₀.1 ≠ t₀.2.2) := fun hc ↦ by
          have h4 := htriv.four_le_of_pairwise_ne ht₀ hc.1 hc.2.1 hc.2.2
          change 4 ≤ i.val at h4
          omega
        have ht₀_eq := pairwise_ne_permuteTriple (σ := σ⁻¹) hne.1 hne.2.1 hne.2.2
        rw [permuteTriple_symm_apply] at ht₀_eq
        exact ht₀_ne ht₀_eq
      refine ⟨⟨k.val, by omega⟩, ?_⟩
      rw [← trivialSchemeRel_eq_of_lt_four hm h0 h1 h2 h3 k hk4 (by omega), hk,
        trivialSchemeRel_eq_of_lt_four hm h0 h1 h2 h3 ⟨i.val, by omega⟩ hi i.isLt]
    · obtain ⟨t, h12, h23, h13, hit⟩ := horb i hi
      have hne' := pairwise_ne_permuteTriple (σ := σ) h12 h23 h13
      obtain ⟨j, hjmem, _⟩ := huniq (permuteTriple σ t).1 (permuteTriple σ t).2.1
        (permuteTriple σ t).2.2
      have hj4 : 4 ≤ j.val := by
        by_contra! hjlt
        rcases j with ⟨jval, hjval⟩; dsimp only at hjlt
        have hcases : jval = 0 ∨ jval = 1 ∨ jval = 2 ∨ jval = 3 := by omega
        rcases hcases with rfl | rfl | rfl | rfl
        · have hj0 : (⟨0, hjval⟩ : Fin (m + 1)) = 0 := rfl
          rw [hj0, h0] at hjmem; exact hne'.1 hjmem.1
        · have hj1 : (⟨1, hjval⟩ : Fin (m + 1)) = 1 := Fin.ext hfin1.symm
          rw [hj1, h1] at hjmem; exact hne'.2.1 hjmem.1
        · have hj2 : (⟨2, hjval⟩ : Fin (m + 1)) = 2 := Fin.ext hfin2.symm
          rw [hj2, h2] at hjmem; exact hne'.2.2 hjmem.1
        · have hj3 : (⟨3, hjval⟩ : Fin (m + 1)) = 3 := Fin.ext hfin3.symm
          rw [hj3, h3] at hjmem; exact hne'.1 hjmem.1
      obtain ⟨t', _, _, _, hjt'⟩ := horb j hj4
      refine ⟨j, ?_⟩
      rw [hit, image_permuteTriple_orbit, hjt']
      rw [hjt'] at hjmem
      exact (MulAction.orbit_eq_iff.mpr hjmem).symm

/-- Variant of `isTripleAssociationScheme_of_twoTransitive_orbits` taking pairwise disjointness
and covering on pairwise-distinct triples instead of `∀ x y z, ∃! i, (x, y, z) ∈ R i`. -/
theorem isTripleAssociationScheme_of_twoTransitive_pairwiseDisjoint {G Ω : Type*} [Group G]
    [MulAction G Ω] [MulAction.IsMultiplyPretransitive G Ω 2] (hΩ : 3 ≤ Nat.card Ω)
    {m : ℕ} (hm : 4 ≤ m) {R : Fin (m + 1) → Set (Ω × Ω × Ω)}
    (hdisj : ∀ i j : Fin (m + 1), 4 ≤ i.val → 4 ≤ j.val → i ≠ j → Disjoint (R i) (R j))
    (hcov : ∀ t : Ω × Ω × Ω, t.1 ≠ t.2.1 → t.2.1 ≠ t.2.2 → t.1 ≠ t.2.2 →
      ∃ i : Fin (m + 1), 4 ≤ i.val ∧ t ∈ R i)
    (horb : ∀ i : Fin (m + 1), 4 ≤ i.val →
      ∃ t : Ω × Ω × Ω, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 ∧ R i = MulAction.orbit G t)
    (h0 : R 0 = {t : Ω × Ω × Ω | t.1 = t.2.1 ∧ t.2.1 = t.2.2})
    (h1 : R 1 = {t : Ω × Ω × Ω | t.2.1 = t.2.2 ∧ t.1 ≠ t.2.1})
    (h2 : R 2 = {t : Ω × Ω × Ω | t.1 = t.2.2 ∧ t.1 ≠ t.2.1})
    (h3 : R 3 = {t : Ω × Ω × Ω | t.1 = t.2.1 ∧ t.1 ≠ t.2.2}) :
    IsTripleAssociationScheme R := by
  have htriv := isTripleAssociationScheme_trivialSchemeRel hΩ
  have hnotdeg : ∀ {i : Fin (m + 1)} {t : Ω × Ω × Ω},
      4 ≤ i.val → t ∈ R i → t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 := by
    intro i t hi ht
    obtain ⟨t₀, h12, h23, h13, hrt⟩ := horb i hi
    obtain ⟨g, rfl⟩ := hrt ▸ ht
    exact ⟨(MulAction.injective g).ne h12,
      (MulAction.injective g).ne h23, (MulAction.injective g).ne h13⟩
  refine isTripleAssociationScheme_of_twoTransitive_orbits hΩ hm (fun x y z ↦ ?_) horb
    h0 h1 h2 h3
  obtain ⟨k, hkmem, hkuniq⟩ := htriv.existsUnique x y z
  rcases lt_or_ge k.val 4 with hklt | hkge
  · refine ⟨⟨k.val, by omega⟩,
      (trivialSchemeRel_eq_of_lt_four hm h0 h1 h2 h3 k hklt (by omega)) ▸ hkmem, fun j hj ↦ ?_⟩
    rcases lt_or_ge j.val 4 with hjlt | hjge
    · have hjmem : (x, y, z) ∈ trivialSchemeRel Ω ⟨j.val, by omega⟩ := by
        rw [trivialSchemeRel_eq_of_lt_four hm h0 h1 h2 h3 ⟨j.val, by omega⟩ hjlt j.isLt]; exact hj
      have hjeq := hkuniq ⟨j.val, by omega⟩ hjmem
      exact Fin.ext (congrArg (Fin.val (n := 5)) hjeq)
    · obtain ⟨h12, h23, h13⟩ := hnotdeg hjge hj
      exact absurd (htriv.four_le_of_pairwise_ne hkmem h12 h23 h13) (by omega)
  · have hkeq : k = 4 := Fin.ext (show k.val = 4 by have := k.isLt; omega)
    obtain ⟨h12, h23, h13⟩ := htriv.pairwise_ne_of_four_le (hkeq ▸ by decide) hkmem
    obtain ⟨i, hi, himem⟩ := hcov (x, y, z) h12 h23 h13
    refine ⟨i, himem, fun j hj ↦ ?_⟩
    rcases lt_or_ge j.val 4 with hjlt | hjge
    · have hjmem : (x, y, z) ∈ trivialSchemeRel Ω ⟨j.val, by omega⟩ := by
        rw [trivialSchemeRel_eq_of_lt_four hm h0 h1 h2 h3 ⟨j.val, by omega⟩ hjlt j.isLt]; exact hj
      have hjeq := hkuniq ⟨j.val, by omega⟩ hjmem
      rw [hkeq] at hjeq
      have hjval : j.val = 4 := congrArg (Fin.val (n := 5)) hjeq
      omega
    · by_contra hne
      exact (hdisj j i hjge hi hne).le_bot ⟨hj, himem⟩

end TwoTransitiveAST

section CanonicalOrbitScheme

/-- Number of non-diagonal classes ($m = N + 3$) of the canonical AST associated with a group
action of `G` on `Ω`, where $N$ is the number of $G$-orbits on pairwise-distinct triples. -/
noncomputable def twoTransitiveNumClasses (G Ω : Type*) [Group G] [MulAction G Ω] : ℕ :=
  Nat.card (MulAction.orbitRel.Quotient G (distinctTriples G Ω)) + 3

lemma twoTransitiveNumClasses_def (G Ω : Type*) [Group G] [MulAction G Ω] :
    twoTransitiveNumClasses G Ω =
      Nat.card (MulAction.orbitRel.Quotient G (distinctTriples G Ω)) + 3 := by
  rfl

private noncomputable def orbitQuotientOfNat (G Ω : Type*) [Group G] [MulAction G Ω]
    (k : ℕ) (hk : k < Nat.card (MulAction.orbitRel.Quotient G (distinctTriples G Ω))) :
    MulAction.orbitRel.Quotient G (distinctTriples G Ω) :=
  let _ : Finite (MulAction.orbitRel.Quotient G (distinctTriples G Ω)) :=
    Nat.finite_of_card_ne_zero (by omega)
  (Finite.equivFinOfCardEq
    (rfl : Nat.card (MulAction.orbitRel.Quotient G (distinctTriples G Ω)) = _)).symm ⟨k, hk⟩

private lemma orbitQuotientOfNat_surjective {G Ω : Type*} [Group G] [MulAction G Ω]
    (hfin : Finite (MulAction.orbitRel.Quotient G (distinctTriples G Ω)))
    (q : MulAction.orbitRel.Quotient G (distinctTriples G Ω)) :
    ∃ (k : ℕ) (hk : k < Nat.card (MulAction.orbitRel.Quotient G (distinctTriples G Ω))),
      orbitQuotientOfNat G Ω k hk = q := by
  let e := Finite.equivFinOfCardEq
    (rfl : Nat.card (MulAction.orbitRel.Quotient G (distinctTriples G Ω)) = _)
  refine ⟨(e q).val, (e q).isLt, ?_⟩
  simp only [orbitQuotientOfNat, Fin.eta]
  exact Equiv.symm_apply_apply e q

private lemma orbitQuotientOfNat_injective {G Ω : Type*} [Group G] [MulAction G Ω]
    {k₁ k₂ : ℕ} (hk₁ : k₁ < Nat.card (MulAction.orbitRel.Quotient G (distinctTriples G Ω)))
    (hk₂ : k₂ < Nat.card (MulAction.orbitRel.Quotient G (distinctTriples G Ω)))
    (heq : orbitQuotientOfNat G Ω k₁ hk₁ = orbitQuotientOfNat G Ω k₂ hk₂) : k₁ = k₂ := by
  let _ : Finite (MulAction.orbitRel.Quotient G (distinctTriples G Ω)) :=
    Nat.finite_of_card_ne_zero (by omega)
  let e := Finite.equivFinOfCardEq
    (rfl : Nat.card (MulAction.orbitRel.Quotient G (distinctTriples G Ω)) = _)
  exact congrArg Fin.val (e.symm.injective heq)

private noncomputable def twoTransitiveRelAux (G Ω : Type*) [Group G] [MulAction G Ω]
    (n : ℕ) : Set (Ω × Ω × Ω) :=
  if n = 0 then {t : Ω × Ω × Ω | t.1 = t.2.1 ∧ t.2.1 = t.2.2}
  else if n = 1 then {t : Ω × Ω × Ω | t.2.1 = t.2.2 ∧ t.1 ≠ t.2.1}
  else if n = 2 then {t : Ω × Ω × Ω | t.1 = t.2.2 ∧ t.1 ≠ t.2.1}
  else if n = 3 then {t : Ω × Ω × Ω | t.1 = t.2.1 ∧ t.1 ≠ t.2.2}
  else if hk : n - 4 < Nat.card (MulAction.orbitRel.Quotient G (distinctTriples G Ω)) then
    MulAction.orbit G (orbitQuotientOfNat G Ω (n - 4) hk).out.val
  else ∅

/-- Canonical ternary relation family `twoTransitiveRel G Ω` partitioned into the four degenerate
strata $R_0, R_1, R_2, R_3$ and the $G$-orbits on pairwise-distinct triples. -/
noncomputable def twoTransitiveRel (G Ω : Type*) [Group G] [MulAction G Ω] :
    Fin (twoTransitiveNumClasses G Ω + 1) → Set (Ω × Ω × Ω) :=
  fun i ↦ twoTransitiveRelAux G Ω i.val

@[simp] lemma twoTransitiveRel_zero (G Ω : Type*) [Group G] [MulAction G Ω] :
    twoTransitiveRel G Ω 0 = {t : Ω × Ω × Ω | t.1 = t.2.1 ∧ t.2.1 = t.2.2} := by
  dsimp only [twoTransitiveRel, twoTransitiveRelAux]
  rw [Fin.val_zero]
  simp

@[simp] lemma twoTransitiveRel_one (G Ω : Type*) [Group G] [MulAction G Ω] :
    twoTransitiveRel G Ω 1 = {t : Ω × Ω × Ω | t.2.1 = t.2.2 ∧ t.1 ≠ t.2.1} := by
  have h1 : (1 : Fin (twoTransitiveNumClasses G Ω + 1)).val = 1 :=
    Nat.mod_eq_of_lt (show 1 < twoTransitiveNumClasses G Ω + 1 by
      rw [twoTransitiveNumClasses_def]; omega)
  dsimp only [twoTransitiveRel, twoTransitiveRelAux]
  rw [h1]
  simp

@[simp] lemma twoTransitiveRel_two (G Ω : Type*) [Group G] [MulAction G Ω] :
    twoTransitiveRel G Ω 2 = {t : Ω × Ω × Ω | t.1 = t.2.2 ∧ t.1 ≠ t.2.1} := by
  have h2 : (2 : Fin (twoTransitiveNumClasses G Ω + 1)).val = 2 :=
    Nat.mod_eq_of_lt (show 2 < twoTransitiveNumClasses G Ω + 1 by
      rw [twoTransitiveNumClasses_def]; omega)
  dsimp only [twoTransitiveRel, twoTransitiveRelAux]
  rw [h2]
  simp

@[simp] lemma twoTransitiveRel_three (G Ω : Type*) [Group G] [MulAction G Ω] :
    twoTransitiveRel G Ω 3 = {t : Ω × Ω × Ω | t.1 = t.2.1 ∧ t.1 ≠ t.2.2} := by
  have h3 : (3 : Fin (twoTransitiveNumClasses G Ω + 1)).val = 3 :=
    Nat.mod_eq_of_lt (show 3 < twoTransitiveNumClasses G Ω + 1 by
      rw [twoTransitiveNumClasses_def]; omega)
  dsimp only [twoTransitiveRel, twoTransitiveRelAux]
  rw [h3]
  simp

private lemma twoTransitiveRel_eq_orbit_of_four_le {G Ω : Type*} [Group G] [MulAction G Ω]
    {i : Fin (twoTransitiveNumClasses G Ω + 1)} (hi : 4 ≤ i.val) :
    twoTransitiveRel G Ω i =
      MulAction.orbit G (orbitQuotientOfNat G Ω (i.val - 4) (by
        have hlt := Nat.lt_of_lt_of_eq i.isLt (by rw [twoTransitiveNumClasses_def])
        omega)).out.val := by
  have hk : i.val - 4 < Nat.card (MulAction.orbitRel.Quotient G (distinctTriples G Ω)) := by
    have hlt := Nat.lt_of_lt_of_eq i.isLt (by rw [twoTransitiveNumClasses_def])
    omega
  dsimp only [twoTransitiveRel, twoTransitiveRelAux]
  split_ifs <;> first | omega | rfl

/-- Every nontrivial relation `twoTransitiveRel G Ω i` ($i \ge 4$) is the $G$-orbit of a
pairwise-distinct triple. -/
lemma twoTransitiveRel_of_four_le {G Ω : Type*} [Group G] [MulAction G Ω]
    (i : Fin (twoTransitiveNumClasses G Ω + 1)) (hi : 4 ≤ i.val) :
    ∃ t : Ω × Ω × Ω, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 ∧
      twoTransitiveRel G Ω i = MulAction.orbit G t := by
  have hk : i.val - 4 < Nat.card (MulAction.orbitRel.Quotient G (distinctTriples G Ω)) := by
    have hlt := Nat.lt_of_lt_of_eq i.isLt (by rw [twoTransitiveNumClasses_def])
    omega
  let t₀ := (orbitQuotientOfNat G Ω (i.val - 4) hk).out
  obtain ⟨h12, h23, h13⟩ := mem_distinctTriples_iff.mp t₀.property
  exact ⟨t₀.val, h12, h23, h13, twoTransitiveRel_eq_orbit_of_four_le hi⟩

/-- When $|\Omega| \ge 3$, `twoTransitiveNumClasses G Ω ≥ 4`. -/
lemma four_le_twoTransitiveNumClasses {G Ω : Type*} [Group G] [MulAction G Ω]
    (hΩ : 3 ≤ Nat.card Ω) : 4 ≤ twoTransitiveNumClasses G Ω := by
  have : Finite Ω := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨a, b, c, hab, hbc, hac⟩ :=
    (isTripleAssociationScheme_trivialSchemeRel hΩ).exists_triple_ne
  have hne : Nonempty (MulAction.orbitRel.Quotient G (distinctTriples G Ω)) :=
    ⟨Quotient.mk'' ⟨(a, b, c), mem_distinctTriples_iff.mpr ⟨hab, hbc, hac⟩⟩⟩
  have hpos : 0 < Nat.card (MulAction.orbitRel.Quotient G (distinctTriples G Ω)) := Nat.card_pos
  rw [twoTransitiveNumClasses_def]
  omega

/-- Every doubly transitive group action on a finite set $\Omega$ with $|\Omega| \ge 3$ defines
an association scheme on triples via `twoTransitiveRel G Ω`. -/
theorem isTripleAssociationScheme_twoTransitiveRel {G Ω : Type*} [Group G] [MulAction G Ω]
    [MulAction.IsMultiplyPretransitive G Ω 2] (hΩ : 3 ≤ Nat.card Ω) :
    IsTripleAssociationScheme (twoTransitiveRel G Ω) := by
  have : Finite Ω := Nat.finite_of_card_ne_zero (by omega)
  have hm : 4 ≤ twoTransitiveNumClasses G Ω := four_le_twoTransitiveNumClasses hΩ
  have hfinQ : Finite (MulAction.orbitRel.Quotient G (distinctTriples G Ω)) := inferInstance
  refine isTripleAssociationScheme_of_twoTransitive_pairwiseDisjoint hΩ hm ?_ ?_
    twoTransitiveRel_of_four_le (twoTransitiveRel_zero G Ω) (twoTransitiveRel_one G Ω)
    (twoTransitiveRel_two G Ω) (twoTransitiveRel_three G Ω)
  · intro i j hi hj hne
    rw [Set.disjoint_left]
    intro t hti htj
    have hki : i.val - 4 < Nat.card (MulAction.orbitRel.Quotient G (distinctTriples G Ω)) := by
      have hlt := Nat.lt_of_lt_of_eq i.isLt (by rw [twoTransitiveNumClasses_def]); omega
    have hkj : j.val - 4 < Nat.card (MulAction.orbitRel.Quotient G (distinctTriples G Ω)) := by
      have hlt := Nat.lt_of_lt_of_eq j.isLt (by rw [twoTransitiveNumClasses_def]); omega
    rw [twoTransitiveRel_eq_orbit_of_four_le hi] at hti
    rw [twoTransitiveRel_eq_orbit_of_four_le hj] at htj
    obtain ⟨g₁, hg₁⟩ := MulAction.mem_orbit_iff.mp hti
    obtain ⟨g₂, hg₂⟩ := MulAction.mem_orbit_iff.mp htj
    have horb : (orbitQuotientOfNat G Ω (i.val - 4) hki).out ∈
        MulAction.orbit G (orbitQuotientOfNat G Ω (j.val - 4) hkj).out := by
      refine ⟨g₁⁻¹ * g₂, Subtype.ext ?_⟩
      change (g₁⁻¹ * g₂) • (orbitQuotientOfNat G Ω (j.val - 4) hkj).out.val =
        (orbitQuotientOfNat G Ω (i.val - 4) hki).out.val
      rw [mul_smul, hg₂, ← hg₁, inv_smul_smul]
    have hq : orbitQuotientOfNat G Ω (i.val - 4) hki =
        orbitQuotientOfNat G Ω (j.val - 4) hkj := by
      rw [← Quotient.out_eq' (orbitQuotientOfNat G Ω (i.val - 4) hki),
          ← Quotient.out_eq' (orbitQuotientOfNat G Ω (j.val - 4) hkj)]
      exact Quotient.sound horb
    have hval : i.val - 4 = j.val - 4 := orbitQuotientOfNat_injective hki hkj hq
    exact hne (Fin.ext (by omega))
  · intro t h12 h23 h13
    let t' : distinctTriples G Ω := ⟨t, mem_distinctTriples_iff.mpr ⟨h12, h23, h13⟩⟩
    obtain ⟨k, hk, hqk⟩ := orbitQuotientOfNat_surjective hfinQ (Quotient.mk'' t')
    have hlt : k + 4 < twoTransitiveNumClasses G Ω + 1 := by
      rw [twoTransitiveNumClasses_def]; omega
    let i : Fin (twoTransitiveNumClasses G Ω + 1) := ⟨k + 4, hlt⟩
    refine ⟨i, by simp [i], ?_⟩
    have hq' : (Quotient.mk'' t' : MulAction.orbitRel.Quotient G (distinctTriples G Ω)) =
        Quotient.mk'' (orbitQuotientOfNat G Ω k hk).out := by
      rw [hqk, Quotient.out_eq']
    obtain ⟨g, hg⟩ := Quotient.exact hq'
    have hmem : t ∈ MulAction.orbit G (orbitQuotientOfNat G Ω k hk).out.val :=
      ⟨g, congrArg Subtype.val hg⟩
    rw [twoTransitiveRel_eq_orbit_of_four_le (by simp [i])]
    simpa [i] using hmem

/-- Valency of any nontrivial relation `twoTransitiveRel G Ω i` ($i \ge 4$) containing `(u, v, z)`
equals `Nat.card (MulAction.orbit (twoPointStab G u v) z)`. -/
theorem valency_twoTransitiveRel {G Ω : Type*} [Group G] [MulAction G Ω]
    [MulAction.IsMultiplyPretransitive G Ω 2] (hΩ : 3 ≤ Nat.card Ω)
    {i : Fin (twoTransitiveNumClasses G Ω + 1)} (hi : 4 ≤ i.val) {u v z : Ω}
    (hmem : (u, v, z) ∈ twoTransitiveRel G Ω i) :
    valency (twoTransitiveRel G Ω) i = Nat.card (MulAction.orbit (twoPointStab G u v) z) := by
  have hR := isTripleAssociationScheme_twoTransitiveRel (G := G) (Ω := Ω) hΩ
  have huv : u ≠ v := (hR.pairwise_ne_of_four_le hi hmem).1
  obtain ⟨t, _, _, _, ht⟩ := twoTransitiveRel_of_four_le i hi
  exact valency_eq_natCard_orbit_twoPointStab_of_mem hR huv hmem ⟨t, ht⟩

private noncomputable def canonicalThird {G Ω : Type*} [Group G] [MulAction G Ω]
    [MulAction.IsMultiplyPretransitive G Ω 2] {u v : Ω} (huv : u ≠ v) (t : distinctTriples G Ω) :
    SubMulAction.ofFixingSubgroup G ({u, v} : Set Ω) :=
  let h := mem_distinctTriples_iff.mp t.property
  (exists_mem_orbit_of_pairwise_ne (G := G) huv h.1 h.2.1 h.2.2).choose

private lemma canonicalThird_spec {G Ω : Type*} [Group G] [MulAction G Ω]
    [MulAction.IsMultiplyPretransitive G Ω 2] {u v : Ω} (huv : u ≠ v) (t : distinctTriples G Ω) :
    t.val ∈ MulAction.orbit G (u, v, (canonicalThird huv t : Ω)) :=
  let h := mem_distinctTriples_iff.mp t.property
  (exists_mem_orbit_of_pairwise_ne (G := G) huv h.1 h.2.1 h.2.2).choose_spec

/-- Canonical equivalence between $G$-orbits on pairwise-distinct triples and $G_{u, v}$-orbits
on `SubMulAction.ofFixingSubgroup G {u, v}` for any doubly transitive group action and any
distinct pair $u \ne v$. -/
noncomputable def distinctTriplesOrbitQuotientEquiv {G Ω : Type*} [Group G] [MulAction G Ω]
    [MulAction.IsMultiplyPretransitive G Ω 2] {u v : Ω} (huv : u ≠ v) :
    MulAction.orbitRel.Quotient G (distinctTriples G Ω) ≃
      MulAction.orbitRel.Quotient (twoPointStab G u v)
        (SubMulAction.ofFixingSubgroup G ({u, v} : Set Ω)) where
  toFun := Quotient.lift (fun t ↦ Quotient.mk'' (canonicalThird huv t))
    (fun t₁ t₂ ht ↦ by
      apply Quotient.sound
      obtain ⟨g, rfl⟩ := ht
      obtain ⟨k₁, hk₁⟩ := MulAction.mem_orbit_iff.mp (canonicalThird_spec huv (g • t₂))
      obtain ⟨k₂, hk₂⟩ := MulAction.mem_orbit_iff.mp (canonicalThird_spec huv t₂)
      have hk₁' : k₁ • (u, v, (canonicalThird huv (g • t₂) : Ω)) = g • t₂.val := hk₁
      have hk₂' : k₂ • (u, v, (canonicalThird huv t₂ : Ω)) = t₂.val := hk₂
      have hmem : (u, v, (canonicalThird huv (g • t₂) : Ω)) ∈
          MulAction.orbit G (u, v, (canonicalThird huv t₂ : Ω)) := by
        refine ⟨k₁⁻¹ * g * k₂, ?_⟩
        change (k₁⁻¹ * g * k₂) • (u, v, (canonicalThird huv t₂ : Ω)) =
          (u, v, (canonicalThird huv (g • t₂) : Ω))
        rw [mul_smul, mul_smul, hk₂', ← hk₁', inv_smul_smul]
      exact (mem_orbit_triple_subMulAction_iff _ _).mp hmem)
  invFun := Quotient.lift
    (fun w ↦ Quotient.mk'' ⟨(u, v, (w : Ω)), mem_distinctTriples_iff.mpr ⟨huv,
      (mem_ofFixingSubgroup_pair_iff.mp w.property).2.symm,
      (mem_ofFixingSubgroup_pair_iff.mp w.property).1.symm⟩⟩)
    (fun w₁ w₂ hw ↦ by
      apply Quotient.sound
      obtain ⟨h, rfl⟩ := hw
      refine ⟨(h : G), Subtype.ext ?_⟩
      obtain ⟨hu, hv⟩ := mem_twoPointStab_iff.mp h.property
      change (h : G) • (u, v, (w₂ : Ω)) = (u, v, ((h • w₂ : _) : Ω))
      rw [smul_triple, hu, hv]
      rfl)
  left_inv q := by
    induction q using Quotient.inductionOn with | h t =>
    apply Quotient.sound
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (canonicalThird_spec huv t)
    exact ⟨g⁻¹, Subtype.ext (inv_smul_eq_iff.mpr hg.symm)⟩
  right_inv q := by
    induction q using Quotient.inductionOn with | h w =>
    apply Quotient.sound
    have hw := mem_ofFixingSubgroup_pair_iff.mp w.property
    let t₀ : distinctTriples G Ω :=
      ⟨(u, v, (w : Ω)), mem_distinctTriples_iff.mpr ⟨huv, hw.2.symm, hw.1.symm⟩⟩
    exact MulAction.mem_orbit_symm.mp
      ((mem_orbit_triple_subMulAction_iff w (canonicalThird huv t₀)).mp
        (canonicalThird_spec huv t₀))

/-- Number of $G$-orbits on pairwise-distinct triples equals the number of $G_{u, v}$-orbits on
`SubMulAction.ofFixingSubgroup G {u, v}` for any distinct $u \ne v$. -/
theorem natCard_orbitQuotient_distinctTriples_eq {G Ω : Type*} [Group G] [MulAction G Ω]
    [MulAction.IsMultiplyPretransitive G Ω 2] {u v : Ω} (huv : u ≠ v) :
    Nat.card (MulAction.orbitRel.Quotient G (distinctTriples G Ω)) =
      Nat.card (MulAction.orbitRel.Quotient (twoPointStab G u v)
        (SubMulAction.ofFixingSubgroup G ({u, v} : Set Ω))) :=
  Nat.card_congr (distinctTriplesOrbitQuotientEquiv huv)

/-- Class count `twoTransitiveNumClasses G Ω` ($m$) equals the number of $G_{u, v}$-orbits on
`SubMulAction.ofFixingSubgroup G {u, v}` plus $3$. -/
theorem twoTransitiveNumClasses_eq_add_three {G Ω : Type*} [Group G] [MulAction G Ω]
    [MulAction.IsMultiplyPretransitive G Ω 2] {u v : Ω} (huv : u ≠ v) :
    twoTransitiveNumClasses G Ω =
      Nat.card (MulAction.orbitRel.Quotient (twoPointStab G u v)
        (SubMulAction.ofFixingSubgroup G ({u, v} : Set Ω))) + 3 := by
  rw [twoTransitiveNumClasses_def, natCard_orbitQuotient_distinctTriples_eq huv]

/-- Total relation count `twoTransitiveNumClasses G Ω + 1` ($m + 1$) equals the number of
$G_{u, v}$-orbits on `SubMulAction.ofFixingSubgroup G {u, v}` plus $4$. -/
theorem twoTransitiveNumClasses_add_one_eq_add_four {G Ω : Type*} [Group G] [MulAction G Ω]
    [MulAction.IsMultiplyPretransitive G Ω 2] {u v : Ω} (huv : u ≠ v) :
    twoTransitiveNumClasses G Ω + 1 =
      Nat.card (MulAction.orbitRel.Quotient (twoPointStab G u v)
        (SubMulAction.ofFixingSubgroup G ({u, v} : Set Ω))) + 4 := by
  rw [twoTransitiveNumClasses_eq_add_three huv]

/-- Existence of an AST on any finite set $\Omega$ ($|\Omega| \ge 3$) admitting a doubly
transitive group action. -/
theorem exists_isTripleAssociationScheme_of_twoTransitive {G Ω : Type*} [Group G] [MulAction G Ω]
    [MulAction.IsMultiplyPretransitive G Ω 2] (hΩ : 3 ≤ Nat.card Ω) :
    ∃ (m : ℕ) (R : Fin (m + 1) → Set (Ω × Ω × Ω)), IsTripleAssociationScheme R :=
  ⟨twoTransitiveNumClasses G Ω, twoTransitiveRel G Ω,
    isTripleAssociationScheme_twoTransitiveRel hΩ⟩

/-- If `G` acts $3$-transitively on $\Omega$ with $|\Omega| \ge 3$, then `G` has a unique orbit on
pairwise-distinct triples, so `twoTransitiveNumClasses G Ω = 4`. -/
theorem twoTransitiveNumClasses_eq_four_of_three_pretransitive {G Ω : Type*} [Group G]
    [MulAction G Ω] [MulAction.IsMultiplyPretransitive G Ω 3] (hΩ : 3 ≤ Nat.card Ω) :
    twoTransitiveNumClasses G Ω = 4 := by
  obtain ⟨a, b, c, hab, hbc, hac⟩ :=
    (isTripleAssociationScheme_trivialSchemeRel hΩ).exists_triple_ne
  let _ : Unique (MulAction.orbitRel.Quotient G (distinctTriples G Ω)) :=
    { default := Quotient.mk'' ⟨(a, b, c), mem_distinctTriples_iff.mpr ⟨hab, hbc, hac⟩⟩
      uniq := fun q ↦ by
        induction q using Quotient.inductionOn with | h t =>
        apply Quotient.sound
        let e₁ : Fin 3 ↪ Ω := ⟨tripleAt (a, b, c), fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> simp_all [hab.symm, hbc.symm, hac.symm]⟩
        let e₂ : Fin 3 ↪ Ω := ⟨tripleAt t.val, fun i j hij ↦ by
          have := mem_distinctTriples_iff.mp t.property
          fin_cases i <;> fin_cases j <;> simp_all⟩
        obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G e₁ e₂
        refine ⟨g, Subtype.ext (tripleAt_injective (funext fun k ↦ ?_))⟩
        have hgk := DFunLike.congr_fun hg k
        change tripleAt (g • (a, b, c)) k = tripleAt t.val k
        rw [tripleAt_smul]
        exact hgk }
  rw [twoTransitiveNumClasses_def, Nat.card_unique]

end CanonicalOrbitScheme

section WitnessesAndSharpness

/-- `Equiv.Perm (Fin 3)` acts doubly transitively on `Fin 3` with
`twoTransitiveNumClasses (Equiv.Perm (Fin 3)) (Fin 3) = 4`. -/
theorem twoTransitiveNumClasses_perm_finThree :
    twoTransitiveNumClasses (Equiv.Perm (Fin 3)) (Fin 3) = 4 := by
  have : MulAction.IsMultiplyPretransitive (Equiv.Perm (Fin 3)) (Fin 3) 3 :=
    Equiv.Perm.isMultiplyPretransitive (Fin 3) 3
  exact twoTransitiveNumClasses_eq_four_of_three_pretransitive (by simp)

/-- `twoTransitiveRel (Equiv.Perm (Fin 3)) (Fin 3)` is a $4$-class ($5$-relation) association
scheme on triples. -/
theorem isTripleAssociationScheme_twoTransitiveRel_perm_finThree :
    IsTripleAssociationScheme (twoTransitiveRel (Equiv.Perm (Fin 3)) (Fin 3)) := by
  have : MulAction.IsMultiplyPretransitive (Equiv.Perm (Fin 3)) (Fin 3) 2 :=
    Equiv.Perm.isMultiplyPretransitive (Fin 3) 2
  exact isTripleAssociationScheme_twoTransitiveRel (by simp)

/-- The action of `Equiv.Perm (Fin 3)` on `Fin 3` yields a $5$-relation ($m = 4$) association
scheme on triples. -/
theorem exists_twoTransitive_isTripleAssociationScheme :
    ∃ (G : Type) (_ : Group G) (Ω : Type) (_ : Finite Ω) (_ : Nontrivial Ω)
      (_ : MulAction G Ω) (_ : MulAction.IsMultiplyPretransitive G Ω 2)
      (m : ℕ) (R : Fin (m + 1) → Set (Ω × Ω × Ω)),
      m = 4 ∧ IsTripleAssociationScheme R :=
  ⟨Equiv.Perm (Fin 3), inferInstance, Fin 3, inferInstance, inferInstance, inferInstance,
    Equiv.Perm.isMultiplyPretransitive (Fin 3) 2,
    twoTransitiveNumClasses (Equiv.Perm (Fin 3)) (Fin 3),
    twoTransitiveRel (Equiv.Perm (Fin 3)) (Fin 3),
    twoTransitiveNumClasses_perm_finThree,
    isTripleAssociationScheme_twoTransitiveRel_perm_finThree⟩

/-- Sharpness of $|\Omega| \ge 3$: `Equiv.Perm (Fin 2)` acts doubly transitively on `Fin 2`, yet
`twoTransitiveNumClasses (Equiv.Perm (Fin 2)) (Fin 2) = 3 < 4` and no ternary relation family on
`Fin 2` can form an association scheme on triples. -/
theorem perm_finTwo_twoTransitive_not_isTripleAssociationScheme :
    MulAction.IsMultiplyPretransitive (Equiv.Perm (Fin 2)) (Fin 2) 2 ∧
      twoTransitiveNumClasses (Equiv.Perm (Fin 2)) (Fin 2) = 3 ∧
      ¬ ∃ (m : ℕ) (R : Fin (m + 1) → Set (Fin 2 × Fin 2 × Fin 2)),
        IsTripleAssociationScheme R := by
  refine ⟨Equiv.Perm.isMultiplyPretransitive (Fin 2) 2, ?_, fun ⟨m, R, hR⟩ ↦ ?_⟩
  · rw [twoTransitiveNumClasses_def]
    have hemp : IsEmpty (distinctTriples (Equiv.Perm (Fin 2)) (Fin 2)) :=
      ⟨fun ⟨⟨a, b, c⟩, hmem⟩ ↦ by
        rw [mem_distinctTriples_iff] at hmem
        rcases hmem with ⟨hab, hbc, hac⟩
        fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all⟩
    have hq : IsEmpty (MulAction.orbitRel.Quotient (Equiv.Perm (Fin 2))
        (distinctTriples (Equiv.Perm (Fin 2)) (Fin 2))) :=
      ⟨fun q ↦ Quotient.inductionOn q hemp.false⟩
    rw [Nat.card_of_isEmpty]
  · have h3 := hR.three_le_card
    simp at h3

end WitnessesAndSharpness

end AssociationScheme.Triple
