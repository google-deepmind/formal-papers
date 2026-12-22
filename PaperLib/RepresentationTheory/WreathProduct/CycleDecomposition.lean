module

public import PaperLib.RepresentationTheory.Tensor.InductionCharacter
public import TauCeti.RepresentationTheory.Symmetric.Partitions

import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
import TauCeti.GroupTheory.Perm.SigmaCongr

/-!
# Ordered Cycle Decompositions and Orbit Cycle Classes of Wreath Products

For a group `G` and a finite index type `ι`, each element `π = (f, σ)` of the permutation wreath
product `TauCeti.WreathProduct G ι = (ι → G) ⋊ Equiv.Perm ι` decomposes `ι` into `⟨σ⟩`-orbits,
carrying at each basepoint `i : ι` the ordered cycle word
`π.cycleWord i = f(σ^{m_i - 1}(i)) ⋯ f(σ(i)) f(i) ∈ G` of length `m_i = |⟨σ⟩ • i|`.

This module develops orbit cycle conjugacy classes, conjugation covariance, ordered cycle
decompositions, and unsigned block-cycle realizations of compositions:

1. **Orbit cycle conjugacy classes and wreath conjugation covariance**:
   expressing `π.cycleWord i` via `(π ^ m_i).left (π.right⁻¹ i)`, proving `⟨π.right⟩`-orbit
   invariance of `ConjClasses.mk (π.cycleWord i)` to descend
   `RepresentationTheory.WreathProduct.cycleClass`, and proving that conjugation `g * π * g⁻¹` in
   `TauCeti.WreathProduct G ι` conjugates `π.cycleWord i` at `g.right i` and preserves `cycleClass`
   along `RepresentationTheory.WreathProduct.conjOrbitEquiv`.
2. **Ordered cycle decompositions**:
   the predicate `RepresentationTheory.WreathProduct.IsCycleOrdering`, its canonical equivalence
   `RepresentationTheory.WreathProduct.cycleOrderingEquiv` with orbit-quotient bijections, existence
   of ordered cycle decompositions, and `RepresentationTheory.WreathProduct.orderedCycleClass`.
3. **Block-cycle realization of compositions**:
   constructing `RepresentationTheory.WreathProduct.compositionPerm` and
   `RepresentationTheory.WreathProduct.compositionCycles`, and proving the realization theorem
   `RepresentationTheory.WreathProduct.exists_trivialColor_of_composition` for any `Composition n`.

## Main declarations

* `RepresentationTheory.WreathProduct.conj_right`,
  `RepresentationTheory.WreathProduct.conjOrbitEquiv`,
  `RepresentationTheory.WreathProduct.cycleWord_eq_pow_left`,
  `RepresentationTheory.WreathProduct.mk_cycleWord_eq_of_mem_orbit`,
  `RepresentationTheory.WreathProduct.cycleClass`,
  `RepresentationTheory.WreathProduct.cycleWord_conj_apply`,
  `RepresentationTheory.WreathProduct.cycleClass_conjOrbitEquiv`: orbit cycle classes and
  conjugation covariance.
* `RepresentationTheory.WreathProduct.IsCycleOrdering`,
  `RepresentationTheory.WreathProduct.cycleOrderingEquiv`,
  `RepresentationTheory.WreathProduct.exists_isCycleOrdering`,
  `RepresentationTheory.WreathProduct.orderedCycleClass`,
  `RepresentationTheory.WreathProduct.orderedCycleClass_eq_mk_cycleWord`: ordered cycle
  decompositions.
* `RepresentationTheory.WreathProduct.compositionPerm`,
  `RepresentationTheory.WreathProduct.compositionCycles`,
  `RepresentationTheory.WreathProduct.parts_partition_compositionPerm`,
  `RepresentationTheory.WreathProduct.isCycleOrdering_compositionCycles`,
  `RepresentationTheory.WreathProduct.exists_trivialColor_of_composition`: realization of
  `Composition n` by unsigned block-cycle permutations with trivial cycle colors.

## References

* Ron M. Adin, Yuval Roichman, *On characters of wreath products*, arXiv:2107.11899 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Function

namespace RepresentationTheory.WreathProduct

/-! ### 1. Orbit cycle conjugacy classes and conjugation covariance -/

section CycleClass

variable {G ι : Type*} [Group G]

private theorem pow_succ_left_pow_apply (π : TauCeti.WreathProduct G ι) (k : ℕ) (i : ι) :
    (π ^ (k + 1)).left ((π.right ^ k) i) =
      ((List.range (k + 1)).reverse.map fun r ↦ π.left ((π.right ^ r) i)).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' π (k + 1), TauCeti.PermutationWreathProduct.mul_left, Equiv.Perm.smul_def]
    have hprev : π.right⁻¹ ((π.right ^ (k + 1)) i) = (π.right ^ k) i := by
      rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
    conv_rhs =>
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.map_cons, List.prod_cons]
    rw [hprev, ih]

/-- Conjugating `π` by `g` in `TauCeti.WreathProduct G ι` conjugates `π.right` by `g.right`. -/
theorem conj_right (g π : TauCeti.WreathProduct G ι) :
    (g * π * g⁻¹).right = g.right * π.right * g.right⁻¹ := by
  simp

private lemma conj_right_zpow_apply (g π : TauCeti.WreathProduct G ι) (z : ℤ) (x : ι) :
    (((g * π * g⁻¹).right ^ z) (g.right x)) = g.right ((π.right ^ z) x) := by
  have hpow : (g * π * g⁻¹).right ^ z = g.right * π.right ^ z * g.right⁻¹ := by
    rw [conj_right, ← MulAut.conj_apply, ← map_zpow, MulAut.conj_apply]
  rw [hpow, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]

/-- The bijection of orbit quotients induced on the top permutation by conjugating `π` by `g` in
`TauCeti.WreathProduct G ι`. -/
def conjOrbitEquiv (g π : TauCeti.WreathProduct G ι) :
    MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) ι ≃
      MulAction.orbitRel.Quotient (Subgroup.zpowers (g * π * g⁻¹).right) ι :=
  Quotient.congr g.right fun x y ↦ by
    simp only [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨⟨_, z, rfl⟩, hzy⟩
      refine ⟨⟨(g * π * g⁻¹).right ^ z, z, rfl⟩, ?_⟩
      exact (conj_right_zpow_apply g π z y).trans (congrArg g.right hzy)
    · rintro ⟨⟨_, z, rfl⟩, hz⟩
      refine ⟨⟨π.right ^ z, z, rfl⟩, g.right.injective ?_⟩
      exact (conj_right_zpow_apply g π z y).symm.trans hz

/-- Applying `conjOrbitEquiv g π` to the orbit of `i` yields the orbit of `g.right i`. -/
@[grind =]
theorem conjOrbitEquiv_mk (g π : TauCeti.WreathProduct G ι) (i : ι) :
    conjOrbitEquiv g π (Quotient.mk'' i) = Quotient.mk'' (g.right i) := (rfl)

/-- Applying `(conjOrbitEquiv g π).symm` to the orbit of `i` yields the orbit of `g.right.symm i`.
-/
@[grind =]
theorem conjOrbitEquiv_symm_mk (g π : TauCeti.WreathProduct G ι) (i : ι) :
    (conjOrbitEquiv g π).symm (Quotient.mk'' i) = Quotient.mk'' (g.right.symm i) := (rfl)

/-- The orbit of `conjOrbitEquiv g π O` is the image of `O.orbit` under `g.right`. -/
theorem orbit_conjOrbitEquiv (g π : TauCeti.WreathProduct G ι)
    (O : MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) ι) :
    (conjOrbitEquiv g π O).orbit = g.right '' O.orbit := by
  induction O using Quotient.inductionOn with
  | _ i =>
    ext y
    simp only [conjOrbitEquiv_mk, MulAction.orbitRel.Quotient.orbit_mk, Set.mem_image,
      MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨⟨_, z, rfl⟩, hzy⟩
      refine ⟨(π.right ^ z) i, ⟨⟨π.right ^ z, z, rfl⟩, rfl⟩, ?_⟩
      exact (conj_right_zpow_apply g π z i).symm.trans hzy
    · rintro ⟨x, ⟨⟨_, z, rfl⟩, hzx⟩, hxy⟩
      refine ⟨⟨(g * π * g⁻¹).right ^ z, z, rfl⟩, ?_⟩
      exact (conj_right_zpow_apply g π z i).trans ((congrArg g.right hzx).trans hxy)

/-- Conjugating `π` by `g` preserves orbit cardinalities along `conjOrbitEquiv g π`. -/
theorem natCard_orbit_conjOrbitEquiv (g π : TauCeti.WreathProduct G ι)
    (O : MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) ι) :
    Nat.card (conjOrbitEquiv g π O).orbit = Nat.card O.orbit := by
  rw [orbit_conjOrbitEquiv]
  exact Nat.card_congr (Equiv.Set.image g.right O.orbit g.right.injective).symm

/-- Evaluating `cycleWord` at any coordinate of `SemidirectProduct.inr σ` yields `1`. -/
@[simp]
theorem cycleWord_inr (σ : Equiv.Perm ι) (i : ι) :
    TauCeti.WreathProduct.cycleWord (SemidirectProduct.inr σ : TauCeti.WreathProduct G ι) i =
      1 := by
  rw [TauCeti.WreathProduct.cycleWord_def]
  apply List.prod_eq_one
  intro x hx
  obtain ⟨r, -, rfl⟩ := List.mem_map.mp hx
  simp

/-- At the identity element `1 : TauCeti.WreathProduct G ι`, every `cycleWord` is `1`. -/
@[simp]
theorem cycleWord_one (i : ι) : (1 : TauCeti.WreathProduct G ι).cycleWord i = 1 :=
  cycleWord_inr (1 : Equiv.Perm ι) i

variable [Finite ι]

/-- On a finite index type `ι`, `π.cycleWord i` equals the `π.right⁻¹ i` base coordinate of
`π ^ |⟨π.right⟩ • i|`. -/
theorem cycleWord_eq_pow_left (π : TauCeti.WreathProduct G ι) (i : ι) :
    π.cycleWord i =
      (π ^ Nat.card (MulAction.orbit (Subgroup.zpowers π.right) i)).left (π.right⁻¹ i) := by
  have hm_pos : 0 < Nat.card (MulAction.orbit (Subgroup.zpowers π.right) i) := by
    have : Nonempty (MulAction.orbit (Subgroup.zpowers π.right) i) :=
      (MulAction.nonempty_orbit i).to_subtype
    exact Nat.card_pos
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
  have hpow := TauCeti.WreathProduct.pow_natCard_orbit_apply π i
  rw [hk, pow_succ', Equiv.Perm.mul_apply] at hpow
  have hinv : (π.right ^ k) i = π.right⁻¹ i :=
    π.right.injective (by rw [hpow, Equiv.Perm.coe_inv, Equiv.apply_symm_apply])
  rw [TauCeti.WreathProduct.cycleWord_def, hk, ← pow_succ_left_pow_apply, hinv]

/-- Points in the same `⟨π.right⟩`-orbit have equal cycle-word conjugacy classes in `ConjClasses G`.
-/
theorem mk_cycleWord_eq_of_mem_orbit (π : TauCeti.WreathProduct G ι) {i j : ι}
    (hij : j ∈ MulAction.orbit (Subgroup.zpowers π.right) i) :
    ConjClasses.mk (π.cycleWord j) = ConjClasses.mk (π.cycleWord i) := by
  have hstep (x : ι) :
      ConjClasses.mk (π.cycleWord (π.right x)) = ConjClasses.mk (π.cycleWord x) := by
    rw [TauCeti.WreathProduct.cycleWord_apply_right]
    exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨π.left x, rfl⟩).symm
  have hpow (m : ℕ) (x : ι) :
      ConjClasses.mk (π.cycleWord ((π.right ^ m) x)) = ConjClasses.mk (π.cycleWord x) := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih]
  obtain ⟨⟨_, z, rfl⟩, rfl⟩ := hij
  change ConjClasses.mk (π.cycleWord ((π.right ^ z) i)) = ConjClasses.mk (π.cycleWord i)
  cases z with
  | ofNat m => exact hpow m i
  | negSucc m =>
    have hinv := hpow (m + 1) ((π.right ^ Int.negSucc m) i)
    have hcancel : (π.right ^ (m + 1)) ((π.right ^ Int.negSucc m) i) = i := by
      rw [← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add]
      have h0 : ((m + 1 : ℕ) : ℤ) + Int.negSucc m = 0 := by omega
      rw [h0, zpow_zero, Equiv.Perm.coe_one, id_eq]
    rwa [hcancel, eq_comm] at hinv

/-- Points in the same `⟨π.right⟩`-orbit have conjugate cycle words in `G`. -/
theorem isConj_cycleWord_of_mem_orbit (π : TauCeti.WreathProduct G ι) {i j : ι}
    (hij : j ∈ MulAction.orbit (Subgroup.zpowers π.right) i) :
    IsConj (π.cycleWord i) (π.cycleWord j) :=
  (ConjClasses.mk_eq_mk_iff_isConj.mp (mk_cycleWord_eq_of_mem_orbit π hij)).symm

/-- Orbit-level cycle conjugacy class of `π : TauCeti.WreathProduct G ι`, descending
`i ↦ ConjClasses.mk (π.cycleWord i)` along `⟨π.right⟩`-orbits. -/
noncomputable def cycleClass (π : TauCeti.WreathProduct G ι) :
    MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) ι → ConjClasses G :=
  Quotient.lift (fun i ↦ ConjClasses.mk (π.cycleWord i)) fun _ _ h ↦
    mk_cycleWord_eq_of_mem_orbit π h

/-- Unfolding identity for `RepresentationTheory.WreathProduct.cycleClass`. -/
theorem cycleClass_def (π : TauCeti.WreathProduct G ι) :
    cycleClass π = Quotient.lift (fun i ↦ ConjClasses.mk (π.cycleWord i))
      (fun _ _ h ↦ mk_cycleWord_eq_of_mem_orbit π h) := (rfl)

/-- Evaluating `cycleClass π` on the orbit of `i` yields `ConjClasses.mk (π.cycleWord i)`. -/
@[simp, grind =]
theorem cycleClass_mk (π : TauCeti.WreathProduct G ι) (i : ι) :
    cycleClass π (Quotient.mk'' i) = ConjClasses.mk (π.cycleWord i) := (rfl)

/-- Evaluating `cycleClass π O` at any `i ∈ O.orbit` yields `ConjClasses.mk (π.cycleWord i)`. -/
theorem cycleClass_eq_of_mem_orbit (π : TauCeti.WreathProduct G ι)
    {O : MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) ι} {i : ι} (hi : i ∈ O.orbit) :
    cycleClass π O = ConjClasses.mk (π.cycleWord i) := by
  rw [← MulAction.orbitRel.Quotient.mem_orbit.mp hi, cycleClass_mk]

/-- Conjugating `π` by `g` in `TauCeti.WreathProduct G ι` and evaluating `cycleWord` at
`g.right i` conjugates `π.cycleWord i` in `G` by `g.left (g.right (π.right⁻¹ i))`. -/
theorem cycleWord_conj_apply (g π : TauCeti.WreathProduct G ι) (i : ι) :
    (g * π * g⁻¹).cycleWord (g.right i) =
      g.left (g.right (π.right⁻¹ i)) * π.cycleWord i *
        (g.left (g.right (π.right⁻¹ i)))⁻¹ := by
  set m := Nat.card (MulAction.orbit (Subgroup.zpowers π.right) i)
  have hm_eq :
      Nat.card (MulAction.orbit (Subgroup.zpowers (g * π * g⁻¹).right) (g.right i)) = m := by
    have hc := natCard_orbit_conjOrbitEquiv g π (Quotient.mk'' i)
    rwa [conjOrbitEquiv_mk, MulAction.orbitRel.Quotient.orbit_mk,
      MulAction.orbitRel.Quotient.orbit_mk] at hc
  have hinv_pt : (g * π * g⁻¹).right⁻¹ (g.right i) = g.right (π.right⁻¹ i) := by
    simp [mul_inv_rev, Equiv.Perm.mul_apply]
  have hconj_pow : (g * π * g⁻¹) ^ m = g * π ^ m * g⁻¹ := by
    rw [← MulAut.conj_apply, ← map_pow, MulAut.conj_apply]
  have hpow_right : (π ^ m).right = π.right ^ m :=
    map_pow (SemidirectProduct.rightHom : TauCeti.WreathProduct G ι →* Equiv.Perm ι) π m
  have hfix_inv : (π.right ^ m)⁻¹ (π.right⁻¹ i) = π.right⁻¹ i := by
    apply (π.right ^ m).injective
    rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
    apply π.right.injective
    have hcomm :
        π.right ((π.right ^ m) (π.right⁻¹ i)) = (π.right ^ m) (π.right (π.right⁻¹ i)) := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ', pow_succ, Equiv.Perm.mul_apply]
    rw [hcomm, Equiv.Perm.coe_inv, Equiv.apply_symm_apply,
      TauCeti.WreathProduct.pow_natCard_orbit_apply]
  rw [cycleWord_eq_pow_left, hm_eq, hinv_pt, hconj_pow, TauCeti.PermutationWreathProduct.mul_left,
    TauCeti.PermutationWreathProduct.mul_left, TauCeti.PermutationWreathProduct.inv_left]
  simp only [SemidirectProduct.mul_right, hpow_right, mul_inv_rev, Equiv.Perm.smul_def,
    Equiv.Perm.mul_apply, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
  have hfix' : ((π.right ^ m).symm : ι → ι) (π.right.symm i) = π.right.symm i := hfix_inv
  rw [hfix', ← Equiv.Perm.coe_inv π.right, ← cycleWord_eq_pow_left]

/-- Conjugating `π` by `g` yields a conjugate cycle word at `g.right i`. -/
theorem isConj_cycleWord_conj (g π : TauCeti.WreathProduct G ι) (i : ι) :
    IsConj (π.cycleWord i) ((g * π * g⁻¹).cycleWord (g.right i)) :=
  isConj_iff.mpr ⟨g.left (g.right (π.right⁻¹ i)), (cycleWord_conj_apply g π i).symm⟩

/-- Conjugating `π` by `g` preserves the conjugacy class of `cycleWord` at `g.right i`. -/
@[simp]
theorem mk_cycleWord_conj_apply (g π : TauCeti.WreathProduct G ι) (i : ι) :
    ConjClasses.mk ((g * π * g⁻¹).cycleWord (g.right i)) = ConjClasses.mk (π.cycleWord i) :=
  ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_cycleWord_conj g π i).symm

/-- Conjugating `π` by `g` preserves `cycleClass` along `conjOrbitEquiv g π`. -/
@[grind =]
theorem cycleClass_conjOrbitEquiv (g π : TauCeti.WreathProduct G ι)
    (O : MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) ι) :
    cycleClass (g * π * g⁻¹) (conjOrbitEquiv g π O) = cycleClass π O := by
  induction O using Quotient.inductionOn with
  | _ i => rw [conjOrbitEquiv_mk, cycleClass_mk, cycleClass_mk, mk_cycleWord_conj_apply]

/-- Evaluating `cycleClass` on any orbit of `SemidirectProduct.inr σ` yields `ConjClasses.mk 1`. -/
@[simp]
theorem cycleClass_inr (σ : Equiv.Perm ι)
    (O : MulAction.orbitRel.Quotient
      (Subgroup.zpowers (SemidirectProduct.inr σ : TauCeti.WreathProduct G ι).right) ι) :
    cycleClass (SemidirectProduct.inr σ : TauCeti.WreathProduct G ι) O = ConjClasses.mk 1 := by
  induction O using Quotient.inductionOn with
  | _ i => rw [cycleClass_mk, cycleWord_inr]

end CycleClass

/-! ### 2. Ordered cycle decompositions (`IsCycleOrdering`, `orderedCycleClass`) -/

section CycleOrdering

variable {G : Type*} [Group G] {n t : ℕ}

/-- An ordered cycle decomposition of `π : TauCeti.WreathProduct G (Fin n)` of length `t` is an
indexed tuple `c : Fin t → Finset (Fin n)` of nonempty pairwise-disjoint finsets covering `Fin n`
such that each `c i` equals the `⟨π.right⟩`-orbit of every `x ∈ c i`. -/
def IsCycleOrdering (π : TauCeti.WreathProduct G (Fin n)) (c : Fin t → Finset (Fin n)) : Prop :=
  (∀ i, (c i).Nonempty) ∧ Pairwise (Disjoint on c) ∧ Finset.univ.biUnion c = Finset.univ ∧
    ∀ i, ∀ x ∈ c i, (c i : Set (Fin n)) = MulAction.orbit (Subgroup.zpowers π.right) x

/-- Unfolding equivalence for `RepresentationTheory.WreathProduct.IsCycleOrdering`. -/
@[simp, grind =]
theorem isCycleOrdering_iff {π : TauCeti.WreathProduct G (Fin n)} {c : Fin t → Finset (Fin n)} :
    IsCycleOrdering π c ↔
      (∀ i, (c i).Nonempty) ∧ Pairwise (Disjoint on c) ∧ Finset.univ.biUnion c = Finset.univ ∧
        ∀ i, ∀ x ∈ c i, (c i : Set (Fin n)) = MulAction.orbit (Subgroup.zpowers π.right) x :=
  Iff.rfl

/-- Every block of an ordered cycle decomposition is nonempty. -/
theorem IsCycleOrdering.nonempty {π : TauCeti.WreathProduct G (Fin n)}
    {c : Fin t → Finset (Fin n)} (hc : IsCycleOrdering π c) (i : Fin t) : (c i).Nonempty :=
  hc.1 i

/-- Distinct blocks of an ordered cycle decomposition are disjoint. -/
theorem IsCycleOrdering.pairwise_disjoint {π : TauCeti.WreathProduct G (Fin n)}
    {c : Fin t → Finset (Fin n)} (hc : IsCycleOrdering π c) : Pairwise (Disjoint on c) :=
  hc.2.1

/-- The blocks of an ordered cycle decomposition cover `Finset.univ`. -/
theorem IsCycleOrdering.biUnion_eq_univ {π : TauCeti.WreathProduct G (Fin n)}
    {c : Fin t → Finset (Fin n)} (hc : IsCycleOrdering π c) :
    Finset.univ.biUnion c = Finset.univ :=
  hc.2.2.1

/-- Coercing `c i` to `Set (Fin n)` recovers the `⟨π.right⟩`-orbit of any `x ∈ c i`. -/
theorem IsCycleOrdering.coe_eq_orbit {π : TauCeti.WreathProduct G (Fin n)}
    {c : Fin t → Finset (Fin n)} (hc : IsCycleOrdering π c) {i : Fin t} {x : Fin n}
    (hx : x ∈ c i) :
    (c i : Set (Fin n)) = MulAction.orbit (Subgroup.zpowers π.right) x :=
  hc.2.2.2 i x hx

/-- `IsCycleOrdering` depends only on the top permutation `π.right`. -/
theorem IsCycleOrdering.congr_right {H : Type*} [Group H] {π₁ : TauCeti.WreathProduct G (Fin n)}
    {π₂ : TauCeti.WreathProduct H (Fin n)} {c : Fin t → Finset (Fin n)} (h : π₁.right = π₂.right) :
    IsCycleOrdering π₁ c ↔ IsCycleOrdering π₂ c := by simp only [IsCycleOrdering]; rw [h]

/-- Every block in an ordered cycle decomposition has positive cardinality. -/
theorem IsCycleOrdering.card_pos {π : TauCeti.WreathProduct G (Fin n)}
    {c : Fin t → Finset (Fin n)} (hc : IsCycleOrdering π c) (i : Fin t) : 0 < (c i).card :=
  Finset.card_pos.mpr (hc.nonempty i)

/-- The cardinalities of the blocks in an ordered cycle decomposition sum to `n`. -/
theorem IsCycleOrdering.sum_card {π : TauCeti.WreathProduct G (Fin n)}
    {c : Fin t → Finset (Fin n)} (hc : IsCycleOrdering π c) : ∑ i : Fin t, (c i).card = n := by
  have hdisj : ((Finset.univ : Finset (Fin t)) : Set (Fin t)).PairwiseDisjoint c :=
    fun _ _ _ _ hij ↦ hc.pairwise_disjoint hij
  rw [← Finset.card_biUnion hdisj, hc.biUnion_eq_univ, Finset.card_fin]

private lemma isCycleOrdering_of_equiv (π : TauCeti.WreathProduct G (Fin n))
    (e : Fin t ≃ MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) (Fin n)) :
    IsCycleOrdering π (fun i ↦ (Set.toFinite (e i).orbit).toFinset) := by
  refine ⟨fun i ↦ (Set.Finite.toFinset_nonempty _).mpr (e i).nonempty_orbit,
    fun i j hij ↦ ?_, ?_, fun i x hx ↦ ?_⟩
  · dsimp only [Function.onFun]
    rw [← Finset.disjoint_coe, Set.Finite.coe_toFinset, Set.Finite.coe_toFinset]
    refine Set.disjoint_left.mpr fun x hxi hxj ↦ hij (e.injective ?_)
    rw [← MulAction.orbitRel.Quotient.mem_orbit.mp hxi,
      ← MulAction.orbitRel.Quotient.mem_orbit.mp hxj]
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Set.Finite.mem_toFinset, iff_true]
    exact ⟨e.symm (Quotient.mk'' x),
      (e.apply_symm_apply _).symm ▸ MulAction.orbitRel.Quotient.mem_orbit.mpr rfl⟩
  · dsimp only at hx ⊢
    rw [Set.Finite.mem_toFinset] at hx
    rw [Set.Finite.coe_toFinset, ← MulAction.orbitRel.Quotient.mem_orbit.mp hx,
      MulAction.orbitRel.Quotient.orbit_mk]

/-- Canonical equivalence between ordered cycle decompositions `{c // IsCycleOrdering π c}` of
length `t` and bijections `Fin t ≃ MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) (Fin n)`.
-/
noncomputable def cycleOrderingEquiv (π : TauCeti.WreathProduct G (Fin n)) :
    {c : Fin t → Finset (Fin n) // IsCycleOrdering π c} ≃
      (Fin t ≃ MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) (Fin n)) where
  toFun hc :=
    Equiv.ofBijective (fun i ↦ Quotient.mk'' (hc.property.nonempty i).choose)
      ⟨fun i j hij ↦ by
        by_contra hne
        let xi := (hc.property.nonempty i).choose
        let xj := (hc.property.nonempty j).choose
        have hxi : xi ∈ hc.val i := (hc.property.nonempty i).choose_spec
        have hxj : xj ∈ hc.val j := (hc.property.nonempty j).choose_spec
        have horb : MulAction.orbit (Subgroup.zpowers π.right) xi =
            MulAction.orbit (Subgroup.zpowers π.right) xj :=
          MulAction.orbit_eq_iff.mpr (Quotient.exact hij)
        have hci_eq : hc.val i = hc.val j := Finset.coe_inj.mp
          ((hc.property.coe_eq_orbit hxi).trans (horb.trans (hc.property.coe_eq_orbit hxj).symm))
        exact Finset.disjoint_left.mp (hc.property.pairwise_disjoint hne) hxi (hci_eq ▸ hxi),
       fun O ↦ by
        obtain ⟨x, hx⟩ := O.nonempty_orbit
        have hx_univ : x ∈ Finset.univ.biUnion hc.val :=
          hc.property.biUnion_eq_univ.symm ▸ Finset.mem_univ x
        obtain ⟨i, -, hxi⟩ := Finset.mem_biUnion.mp hx_univ
        let xi := (hc.property.nonempty i).choose
        have hxi0 : xi ∈ hc.val i := (hc.property.nonempty i).choose_spec
        have hmem : x ∈ MulAction.orbit (Subgroup.zpowers π.right) xi := by
          rw [← hc.property.coe_eq_orbit hxi0]; exact hxi
        exact ⟨i, (Quotient.sound hmem).symm.trans (MulAction.orbitRel.Quotient.mem_orbit.mp hx)⟩⟩
  invFun e := ⟨fun i ↦ (Set.toFinite (e i).orbit).toFinset, isCycleOrdering_of_equiv π e⟩
  left_inv := fun ⟨c, hc⟩ ↦ by
    apply Subtype.ext; funext i
    let xi := (hc.nonempty i).choose
    have hxi : xi ∈ c i := (hc.nonempty i).choose_spec
    rw [← Finset.coe_inj, Set.Finite.coe_toFinset]
    exact (MulAction.orbitRel.Quotient.orbit_mk xi).trans (hc.coe_eq_orbit hxi).symm
  right_inv e := by
    ext i
    have hspec := ((isCycleOrdering_of_equiv π e).nonempty i).choose_spec
    rw [Set.Finite.mem_toFinset] at hspec
    exact MulAction.orbitRel.Quotient.mem_orbit.mp hspec

/-- Applying `cycleOrderingEquiv π ⟨c, hc⟩` at `i` sends any `x ∈ c i` to `Quotient.mk'' x`. -/
theorem cycleOrderingEquiv_apply_eq_mk {π : TauCeti.WreathProduct G (Fin n)}
    {c : Fin t → Finset (Fin n)} (hc : IsCycleOrdering π c) {i : Fin t} {x : Fin n}
    (hx : x ∈ c i) :
    cycleOrderingEquiv π ⟨c, hc⟩ i = Quotient.mk'' x := by
  let x₀ := (hc.nonempty i).choose
  have hx₀ : x₀ ∈ c i := (hc.nonempty i).choose_spec
  have hmem : x ∈ MulAction.orbit (Subgroup.zpowers π.right) x₀ := by
    rw [← hc.coe_eq_orbit hx₀]; exact hx
  exact (Quotient.sound hmem).symm

/-- Membership in the `i`-th cycle finset of `(cycleOrderingEquiv π).symm e` coincides with
membership in `(e i).orbit`. -/
@[simp]
theorem mem_cycleOrderingEquiv_symm_iff (π : TauCeti.WreathProduct G (Fin n))
    (e : Fin t ≃ MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) (Fin n))
    (i : Fin t) (x : Fin n) :
    x ∈ ((cycleOrderingEquiv π).symm e).val i ↔ x ∈ (e i).orbit := by simp [cycleOrderingEquiv]

/-- The `i`-th cycle finset of `(cycleOrderingEquiv π).symm e` has cardinality
`Nat.card (e i).orbit`. -/
@[simp]
theorem card_cycleOrderingEquiv_symm (π : TauCeti.WreathProduct G (Fin n))
    (e : Fin t ≃ MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) (Fin n)) (i : Fin t) :
    (((cycleOrderingEquiv π).symm e).val i).card = Nat.card (e i).orbit := by
  change ((Set.toFinite (e i).orbit).toFinset).card = Nat.card (e i).orbit
  rw [← Set.ncard_eq_toFinset_card, ← Nat.card_coe_set_eq]

/-- Every element `π : TauCeti.WreathProduct G (Fin n)` admits an ordered cycle decomposition. -/
theorem exists_isCycleOrdering (π : TauCeti.WreathProduct G (Fin n)) :
    ∃ (t : ℕ) (c : Fin t → Finset (Fin n)), IsCycleOrdering π c := by
  have : Finite (MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) (Fin n)) :=
    Finite.of_surjective (Quotient.mk'' : Fin n → _) Quotient.mk''_surjective
  let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) (Fin n))
  let e := (Fintype.equivFin (MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) (Fin n))).symm
  exact ⟨_, ((cycleOrderingEquiv π).symm e).val, ((cycleOrderingEquiv π).symm e).property⟩

/-- The `i`-th cycle conjugacy class of `π : TauCeti.WreathProduct G (Fin n)` along an ordered
cycle decomposition `hc : IsCycleOrdering π c`. -/
noncomputable def orderedCycleClass (π : TauCeti.WreathProduct G (Fin n))
    {c : Fin t → Finset (Fin n)} (hc : IsCycleOrdering π c) (i : Fin t) : ConjClasses G :=
  cycleClass π (cycleOrderingEquiv π ⟨c, hc⟩ i)

/-- Unfolding identity for `RepresentationTheory.WreathProduct.orderedCycleClass`. -/
theorem orderedCycleClass_def (π : TauCeti.WreathProduct G (Fin n))
    {c : Fin t → Finset (Fin n)} (hc : IsCycleOrdering π c) (i : Fin t) :
    orderedCycleClass π hc i = cycleClass π (cycleOrderingEquiv π ⟨c, hc⟩ i) := (rfl)

/-- Evaluating `orderedCycleClass π hc i` agrees with `ConjClasses.mk (π.cycleWord x)` for every
`x ∈ c i`. -/
theorem orderedCycleClass_eq_mk_cycleWord (π : TauCeti.WreathProduct G (Fin n))
    {c : Fin t → Finset (Fin n)} (hc : IsCycleOrdering π c) {i : Fin t} {x : Fin n}
    (hx : x ∈ c i) : orderedCycleClass π hc i = ConjClasses.mk (π.cycleWord x) := by
  rw [orderedCycleClass_def, cycleOrderingEquiv_apply_eq_mk hc hx, cycleClass_mk]

end CycleOrdering

/-! ### 3. Block-cycle realization of compositions with trivial cycle colors -/

section CompositionRealization

private lemma finRotate_pow_zero {m : ℕ} (hm : 0 < m) :
    ∀ (r : ℕ) (hr : r < m), (finRotate m ^ r) ⟨0, hm⟩ = ⟨r, hr⟩
  | 0, _ => rfl
  | r + 1, hr => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_pow_zero (Nat.succ_pos k) r (by omega)]
    have hne : (⟨r, by omega⟩ : Fin (k + 1)) ≠ Fin.last k := by
      intro h; have hv := congrArg Fin.val h; simp only [Fin.val_last] at hv; omega
    ext; rw [coe_finRotate_of_ne_last hne]

/-- The permutation of `Fin n` cycling each consecutive block of `μ : Composition n` via
`finRotate`. -/
def compositionPerm {n : ℕ} (μ : Composition n) : Equiv.Perm (Fin n) :=
  μ.blocksFinEquiv.permCongr (Equiv.Perm.sigmaCongrRight fun i ↦ finRotate (μ.blocksFun i))

/-- Definitional unfolding of `RepresentationTheory.WreathProduct.compositionPerm`. -/
theorem compositionPerm_def {n : ℕ} (μ : Composition n) :
    compositionPerm μ =
      μ.blocksFinEquiv.permCongr (Equiv.Perm.sigmaCongrRight fun i ↦ finRotate (μ.blocksFun i)) :=
  (rfl)

/-- The `i`-th consecutive block finset of `μ : Composition n` in `Fin n`. -/
def compositionCycles {n : ℕ} (μ : Composition n) (i : Fin μ.length) : Finset (Fin n) :=
  Finset.univ.map (μ.embedding i).toEmbedding

/-- Membership in `compositionCycles μ i` coincides with `Set.range (μ.embedding i)`. -/
@[simp]
theorem mem_compositionCycles {n : ℕ} (μ : Composition n) (i : Fin μ.length) (x : Fin n) :
    x ∈ compositionCycles μ i ↔ x ∈ Set.range (μ.embedding i) := by simp [compositionCycles]

/-- The cardinality of `compositionCycles μ i` is `μ.blocksFun i`. -/
@[simp]
theorem card_compositionCycles {n : ℕ} (μ : Composition n) (i : Fin μ.length) :
    (compositionCycles μ i).card = μ.blocksFun i := by simp [compositionCycles]

private lemma sum_map_singleton_multiset :
    ∀ l : List ℕ, (l.map fun x ↦ ({x} : Multiset ℕ)).sum = Multiset.ofList l
  | [] => rfl
  | _ :: l => by rw [List.map_cons, List.sum_cons, sum_map_singleton_multiset l]; rfl

/-- The full cycle-length multiset `(compositionPerm μ).partition.parts` equals
`Multiset.ofList μ.blocks`. -/
theorem parts_partition_compositionPerm {n : ℕ} (μ : Composition n) :
    (compositionPerm μ).partition.parts = Multiset.ofList μ.blocks := by
  rw [compositionPerm, Equiv.Perm.parts_partition_permCongr,
    Equiv.Perm.parts_partition_sigmaCongrRight]
  have hrot (i : Fin μ.length) : (finRotate (μ.blocksFun i)).partition.parts = {μ.blocksFun i} :=
    TauCeti.parts_partition_finRotate (Nat.pos_iff_ne_zero.mp (μ.one_le_blocksFun i))
  simp_rw [hrot, Fin.sum_univ_def]
  have hfn : ((List.finRange μ.length).map fun i ↦ ({μ.blocksFun i} : Multiset ℕ)) =
      (μ.blocks.map fun x ↦ ({x} : Multiset ℕ)) := by
    rw [← μ.ofFn_blocksFun, List.ofFn_eq_map, List.map_map]; rfl
  rw [hfn, sum_map_singleton_multiset]

private lemma compositionPerm_pow_embedding_zero {n : ℕ} (μ : Composition n) (i : Fin μ.length)
    (r : ℕ) (hr : r < μ.blocksFun i) :
    (compositionPerm μ ^ r) (μ.embedding i ⟨0, μ.one_le_blocksFun i⟩) = μ.embedding i ⟨r, hr⟩ := by
  have hhom : compositionPerm μ ^ r = μ.blocksFinEquiv.permCongr
      ((Equiv.Perm.sigmaCongrRight fun k ↦ finRotate (μ.blocksFun k)) ^ r) := by
    simpa [compositionPerm] using (map_pow μ.blocksFinEquiv.permCongrHom
      (Equiv.Perm.sigmaCongrRight fun k ↦ finRotate (μ.blocksFun k)) r).symm
  have hsigma (s : ℕ) (p : Σ k : Fin μ.length, Fin (μ.blocksFun k)) :
      ((Equiv.Perm.sigmaCongrRight fun k ↦ finRotate (μ.blocksFun k)) ^ s) p =
        ⟨p.1, (finRotate (μ.blocksFun p.1) ^ s) p.2⟩ := by
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.sigmaCongrRight_apply,
        ← Equiv.Perm.mul_apply, ← pow_succ']
  change (compositionPerm μ ^ r) (μ.blocksFinEquiv ⟨i, ⟨0, μ.one_le_blocksFun i⟩⟩) = _
  rw [hhom, Equiv.permCongr_apply, Equiv.symm_apply_apply, hsigma,
    finRotate_pow_zero (μ.one_le_blocksFun i) r hr]; rfl

/-- For any `π : TauCeti.WreathProduct G (Fin n)` with `π.right = compositionPerm μ`, the block
family `compositionCycles μ` is an ordered cycle decomposition of `π`. -/
theorem isCycleOrdering_compositionCycles {G : Type*} [Group G] {n : ℕ} (μ : Composition n)
    (π : TauCeti.WreathProduct G (Fin n)) (hπ : π.right = compositionPerm μ) :
    IsCycleOrdering π (compositionCycles μ) := by
  refine ⟨fun i ↦ ⟨μ.embedding i ⟨0, μ.one_le_blocksFun i⟩,
      (mem_compositionCycles μ i _).mpr ⟨⟨0, μ.one_le_blocksFun i⟩, rfl⟩⟩,
    fun i j hij ↦ Finset.disjoint_coe.mp (by simpa [compositionCycles] using μ.disjoint_range hij),
    ?_, fun i x hx ↦ ?_⟩
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_compositionCycles, iff_true]
    exact ⟨μ.index x, μ.mem_range_embedding x⟩
  · rw [hπ]
    have h0_to_all : ∀ y ∈ (compositionCycles μ i : Set (Fin n)),
        y ∈ MulAction.orbit (Subgroup.zpowers (compositionPerm μ))
          (μ.embedding i ⟨0, μ.one_le_blocksFun i⟩) := fun y hy ↦ by
      obtain ⟨j, rfl⟩ := (mem_compositionCycles μ i y).mp (Finset.mem_coe.mp hy)
      exact ⟨⟨compositionPerm μ ^ (j : ℕ), Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _⟩,
        compositionPerm_pow_embedding_zero μ i j.val j.isLt⟩
    have hstep (y : Fin n) : y ∈ (compositionCycles μ i : Set (Fin n)) ↔
        compositionPerm μ y ∈ (compositionCycles μ i : Set (Fin n)) := by
      simp only [Finset.mem_coe, mem_compositionCycles, μ.mem_range_embedding_iff']
      obtain ⟨k, j, rfl⟩ : ∃ k j, μ.blocksFinEquiv ⟨k, j⟩ = y :=
        ⟨(μ.blocksFinEquiv.symm y).1, (μ.blocksFinEquiv.symm y).2,
          μ.blocksFinEquiv.apply_symm_apply y⟩
      have h1 : μ.index (μ.blocksFinEquiv ⟨k, j⟩) = k := μ.index_embedding k j
      have h2 : compositionPerm μ (μ.blocksFinEquiv ⟨k, j⟩) =
          μ.blocksFinEquiv ⟨k, finRotate (μ.blocksFun k) j⟩ := by simp [compositionPerm]
      have h3 : μ.index (μ.blocksFinEquiv ⟨k, finRotate (μ.blocksFun k) j⟩) = k :=
        μ.index_embedding k _
      rw [h1, h2, h3]
    have hpow_mem (m : ℕ) (y : Fin n) (hy : y ∈ (compositionCycles μ i : Set (Fin n))) :
        ((compositionPerm μ ^ m) y) ∈ (compositionCycles μ i : Set (Fin n)) := by
      induction m with
      | zero => exact hy
      | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact (hstep _).mp ih
    have hinv_mem (m : ℕ) (y : Fin n) (hy : y ∈ (compositionCycles μ i : Set (Fin n))) :
        (((compositionPerm μ)⁻¹ ^ m) y) ∈ (compositionCycles μ i : Set (Fin n)) := by
      induction m with
      | zero => exact hy
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact (hstep _).mpr (by rwa [Equiv.Perm.coe_inv, Equiv.apply_symm_apply])
    rw [MulAction.orbit_eq_iff.mpr (h0_to_all x hx)]
    refine Set.Subset.antisymm h0_to_all ?_
    rintro _ ⟨⟨_, z, rfl⟩, rfl⟩
    have hx₀ : μ.embedding i ⟨0, μ.one_le_blocksFun i⟩ ∈ (compositionCycles μ i : Set (Fin n)) :=
      Finset.mem_coe.mpr ((mem_compositionCycles μ i _).mpr ⟨⟨0, _⟩, rfl⟩)
    cases z with
    | ofNat m => exact hpow_mem m _ hx₀
    | negSucc m =>
      change ((compositionPerm μ ^ Int.negSucc m) _) ∈ _
      rw [zpow_negSucc, ← inv_pow]; exact hinv_mem (m + 1) _ hx₀

/-- **Trivial-color cycle realization of a composition**: for every `μ : Composition n`, the
unsigned block-cycle permutation `compositionPerm μ` and block family `compositionCycles μ` give an
ordered cycle decomposition of `SemidirectProduct.inr σ : TauCeti.WreathProduct G (Fin n)` with
block sizes `μ.blocksFun`, trivial cycle words `1`, trivial ordered cycle classes
`ConjClasses.mk 1`, and permutation partition parts `Multiset.ofList μ.blocks`. -/
theorem exists_trivialColor_of_composition (G : Type*) [Group G] {n : ℕ} (μ : Composition n) :
    ∃ (σ : Equiv.Perm (Fin n)) (c : Fin μ.length → Finset (Fin n))
      (hc : IsCycleOrdering (SemidirectProduct.inr σ : TauCeti.WreathProduct G (Fin n)) c),
      (∀ i : Fin μ.length, (c i).card = μ.blocksFun i) ∧
      (∀ x : Fin n,
        TauCeti.WreathProduct.cycleWord
          (SemidirectProduct.inr σ : TauCeti.WreathProduct G (Fin n)) x = 1) ∧
      (∀ i : Fin μ.length,
        orderedCycleClass (SemidirectProduct.inr σ : TauCeti.WreathProduct G (Fin n)) hc i =
          ConjClasses.mk 1) ∧
      σ.partition.parts = Multiset.ofList μ.blocks := by
  refine ⟨compositionPerm μ, compositionCycles μ,
    isCycleOrdering_compositionCycles μ _ (SemidirectProduct.right_inr _),
    card_compositionCycles μ, cycleWord_inr (compositionPerm μ),
    fun i ↦ by rw [orderedCycleClass_def, cycleClass_inr],
    parts_partition_compositionPerm μ⟩

end CompositionRealization

end RepresentationTheory.WreathProduct

/-! ### Backward-compatibility shims -/

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
namespace TauCeti.WreathProduct

/-- Compat shim for `RepresentationTheory.WreathProduct.conj_right`. -/
alias conj_right := RepresentationTheory.WreathProduct.conj_right

/-- Compat shim for `RepresentationTheory.WreathProduct.conjOrbitEquiv`. -/
abbrev conjOrbitEquiv {G ι : Type*} [Group G] (g π : TauCeti.WreathProduct G ι) :
    MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) ι ≃
      MulAction.orbitRel.Quotient (Subgroup.zpowers (g * π * g⁻¹).right) ι :=
  RepresentationTheory.WreathProduct.conjOrbitEquiv g π

/-- Compat shim for `RepresentationTheory.WreathProduct.conjOrbitEquiv_mk`. -/
alias conjOrbitEquiv_mk := RepresentationTheory.WreathProduct.conjOrbitEquiv_mk

/-- Compat shim for `RepresentationTheory.WreathProduct.conjOrbitEquiv_symm_mk`. -/
alias conjOrbitEquiv_symm_mk := RepresentationTheory.WreathProduct.conjOrbitEquiv_symm_mk

/-- Compat shim for `RepresentationTheory.WreathProduct.orbit_conjOrbitEquiv`. -/
alias orbit_conjOrbitEquiv := RepresentationTheory.WreathProduct.orbit_conjOrbitEquiv

/-- Compat shim for `RepresentationTheory.WreathProduct.natCard_orbit_conjOrbitEquiv`. -/
alias natCard_orbit_conjOrbitEquiv :=
  RepresentationTheory.WreathProduct.natCard_orbit_conjOrbitEquiv

/-- Compat shim for `RepresentationTheory.WreathProduct.cycleWord_inr`. -/
alias cycleWord_inr := RepresentationTheory.WreathProduct.cycleWord_inr

/-- Compat shim for `RepresentationTheory.WreathProduct.cycleWord_one`. -/
alias cycleWord_one := RepresentationTheory.WreathProduct.cycleWord_one

/-- Compat shim for `RepresentationTheory.WreathProduct.cycleWord_eq_pow_left`. -/
alias cycleWord_eq_pow_left := RepresentationTheory.WreathProduct.cycleWord_eq_pow_left

/-- Compat shim for `RepresentationTheory.WreathProduct.mk_cycleWord_eq_of_mem_orbit`. -/
alias mk_cycleWord_eq_of_mem_orbit :=
  RepresentationTheory.WreathProduct.mk_cycleWord_eq_of_mem_orbit

/-- Compat shim for `RepresentationTheory.WreathProduct.isConj_cycleWord_of_mem_orbit`. -/
alias isConj_cycleWord_of_mem_orbit :=
  RepresentationTheory.WreathProduct.isConj_cycleWord_of_mem_orbit

/-- Compat shim for `RepresentationTheory.WreathProduct.cycleClass`. -/
noncomputable abbrev cycleClass {G ι : Type*} [Group G] [Finite ι]
    (π : TauCeti.WreathProduct G ι) :
    MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) ι → ConjClasses G :=
  RepresentationTheory.WreathProduct.cycleClass π

/-- Compat shim for `RepresentationTheory.WreathProduct.cycleClass_def`. -/
alias cycleClass_def := RepresentationTheory.WreathProduct.cycleClass_def

/-- Compat shim for `RepresentationTheory.WreathProduct.cycleClass_mk`. -/
alias cycleClass_mk := RepresentationTheory.WreathProduct.cycleClass_mk

/-- Compat shim for `RepresentationTheory.WreathProduct.cycleClass_eq_of_mem_orbit`. -/
alias cycleClass_eq_of_mem_orbit := RepresentationTheory.WreathProduct.cycleClass_eq_of_mem_orbit

/-- Compat shim for `RepresentationTheory.WreathProduct.cycleWord_conj_apply`. -/
alias cycleWord_conj_apply := RepresentationTheory.WreathProduct.cycleWord_conj_apply

/-- Compat shim for `RepresentationTheory.WreathProduct.isConj_cycleWord_conj`. -/
alias isConj_cycleWord_conj := RepresentationTheory.WreathProduct.isConj_cycleWord_conj

/-- Compat shim for `RepresentationTheory.WreathProduct.mk_cycleWord_conj_apply`. -/
alias mk_cycleWord_conj_apply := RepresentationTheory.WreathProduct.mk_cycleWord_conj_apply

/-- Compat shim for `RepresentationTheory.WreathProduct.cycleClass_conjOrbitEquiv`. -/
alias cycleClass_conjOrbitEquiv := RepresentationTheory.WreathProduct.cycleClass_conjOrbitEquiv

/-- Compat shim for `RepresentationTheory.WreathProduct.cycleClass_inr`. -/
alias cycleClass_inr := RepresentationTheory.WreathProduct.cycleClass_inr

/-- Compat shim for `RepresentationTheory.WreathProduct.IsCycleOrdering`. -/
abbrev IsCycleOrdering {G : Type*} [Group G] {n t : ℕ}
    (π : TauCeti.WreathProduct G (Fin n)) (c : Fin t → Finset (Fin n)) : Prop :=
  RepresentationTheory.WreathProduct.IsCycleOrdering π c

/-- Compat shim for `RepresentationTheory.WreathProduct.isCycleOrdering_iff`. -/
alias isCycleOrdering_iff := RepresentationTheory.WreathProduct.isCycleOrdering_iff

/-- Compat shim for `RepresentationTheory.WreathProduct.IsCycleOrdering.nonempty`. -/
alias IsCycleOrdering.nonempty := RepresentationTheory.WreathProduct.IsCycleOrdering.nonempty

/-- Compat shim for `RepresentationTheory.WreathProduct.IsCycleOrdering.pairwise_disjoint`. -/
alias IsCycleOrdering.pairwise_disjoint :=
  RepresentationTheory.WreathProduct.IsCycleOrdering.pairwise_disjoint

/-- Compat shim for `RepresentationTheory.WreathProduct.IsCycleOrdering.biUnion_eq_univ`. -/
alias IsCycleOrdering.biUnion_eq_univ :=
  RepresentationTheory.WreathProduct.IsCycleOrdering.biUnion_eq_univ

/-- Compat shim for `RepresentationTheory.WreathProduct.IsCycleOrdering.coe_eq_orbit`. -/
alias IsCycleOrdering.coe_eq_orbit :=
  RepresentationTheory.WreathProduct.IsCycleOrdering.coe_eq_orbit

/-- Compat shim for `RepresentationTheory.WreathProduct.IsCycleOrdering.congr_right`. -/
alias IsCycleOrdering.congr_right :=
  RepresentationTheory.WreathProduct.IsCycleOrdering.congr_right

/-- Compat shim for `RepresentationTheory.WreathProduct.IsCycleOrdering.card_pos`. -/
alias IsCycleOrdering.card_pos := RepresentationTheory.WreathProduct.IsCycleOrdering.card_pos

/-- Compat shim for `RepresentationTheory.WreathProduct.IsCycleOrdering.sum_card`. -/
alias IsCycleOrdering.sum_card := RepresentationTheory.WreathProduct.IsCycleOrdering.sum_card

/-- Compat shim for `RepresentationTheory.WreathProduct.cycleOrderingEquiv`. -/
noncomputable abbrev cycleOrderingEquiv {G : Type*} [Group G] {n t : ℕ}
    (π : TauCeti.WreathProduct G (Fin n)) :
    {c : Fin t → Finset (Fin n) // IsCycleOrdering π c} ≃
      (Fin t ≃ MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) (Fin n)) :=
  RepresentationTheory.WreathProduct.cycleOrderingEquiv π

/-- Compat shim for `RepresentationTheory.WreathProduct.cycleOrderingEquiv_apply_eq_mk`. -/
alias cycleOrderingEquiv_apply_eq_mk :=
  RepresentationTheory.WreathProduct.cycleOrderingEquiv_apply_eq_mk

/-- Compat shim for `RepresentationTheory.WreathProduct.mem_cycleOrderingEquiv_symm_iff`. -/
alias mem_cycleOrderingEquiv_symm_iff :=
  RepresentationTheory.WreathProduct.mem_cycleOrderingEquiv_symm_iff

/-- Compat shim for `RepresentationTheory.WreathProduct.card_cycleOrderingEquiv_symm`. -/
alias card_cycleOrderingEquiv_symm :=
  RepresentationTheory.WreathProduct.card_cycleOrderingEquiv_symm

/-- Compat shim for `RepresentationTheory.WreathProduct.exists_isCycleOrdering`. -/
alias exists_isCycleOrdering := RepresentationTheory.WreathProduct.exists_isCycleOrdering

/-- Compat shim for `RepresentationTheory.WreathProduct.orderedCycleClass`. -/
noncomputable abbrev orderedCycleClass {G : Type*} [Group G] {n t : ℕ}
    (π : TauCeti.WreathProduct G (Fin n)) {c : Fin t → Finset (Fin n)}
    (hc : IsCycleOrdering π c) (i : Fin t) : ConjClasses G :=
  RepresentationTheory.WreathProduct.orderedCycleClass π hc i

/-- Compat shim for `RepresentationTheory.WreathProduct.orderedCycleClass_def`. -/
alias orderedCycleClass_def := RepresentationTheory.WreathProduct.orderedCycleClass_def

/-- Compat shim for `RepresentationTheory.WreathProduct.orderedCycleClass_eq_mk_cycleWord`. -/
alias orderedCycleClass_eq_mk_cycleWord :=
  RepresentationTheory.WreathProduct.orderedCycleClass_eq_mk_cycleWord

/-- Compat shim for `RepresentationTheory.WreathProduct.compositionPerm`. -/
abbrev compositionPerm {n : ℕ} (μ : Composition n) : Equiv.Perm (Fin n) :=
  RepresentationTheory.WreathProduct.compositionPerm μ

/-- Compat shim for `RepresentationTheory.WreathProduct.compositionCycles`. -/
abbrev compositionCycles {n : ℕ} (μ : Composition n) (i : Fin μ.length) : Finset (Fin n) :=
  RepresentationTheory.WreathProduct.compositionCycles μ i

/-- Compat shim for `RepresentationTheory.WreathProduct.mem_compositionCycles`. -/
alias mem_compositionCycles := RepresentationTheory.WreathProduct.mem_compositionCycles

/-- Compat shim for `RepresentationTheory.WreathProduct.card_compositionCycles`. -/
alias card_compositionCycles := RepresentationTheory.WreathProduct.card_compositionCycles

/-- Compat shim for `RepresentationTheory.WreathProduct.parts_partition_compositionPerm`. -/
alias parts_partition_compositionPerm :=
  RepresentationTheory.WreathProduct.parts_partition_compositionPerm

/-- Compat shim for `RepresentationTheory.WreathProduct.isCycleOrdering_compositionCycles`. -/
alias isCycleOrdering_compositionCycles :=
  RepresentationTheory.WreathProduct.isCycleOrdering_compositionCycles

/-- Compat shim for `RepresentationTheory.WreathProduct.exists_trivialColor_of_composition`. -/
alias exists_trivialColor_of_composition :=
  RepresentationTheory.WreathProduct.exists_trivialColor_of_composition

end TauCeti.WreathProduct
