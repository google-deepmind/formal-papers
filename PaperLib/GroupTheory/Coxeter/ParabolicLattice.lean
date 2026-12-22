module

public import TauCeti.GroupTheory.Coxeter.Graph
public import TauCeti.GroupTheory.Perm.Coxeter

import TauCeti.GroupTheory.Coxeter.Restriction

/-!
# Parabolic Support and the Complete Lattice of Standard Parabolic Subgroups

Let `cs : CoxeterSystem M W` be a Coxeter system on a group `W` with simple reflections indexed by
`B`. This module defines the parabolic support `cs.support w` of an element `w : W` and the
simple-reflection index map `cs.simpleIndices H` of a subgroup `H : Subgroup W`, establishes the
characterization of `cs.support w` as the letter set of any reduced word spelling `w`, proves that
`cs.parabolic` and `cs.simpleIndices` form a Galois coinsertion inducing a complete-lattice
embedding `Set B ↪o Subgroup W`, and constructs the internal direct-product multiplication
equivalence `cs.parabolic I × cs.parabolic J ≃* cs.parabolic (I ∪ J)` for disjoint subsets
`I, J : Set B` separated in the Coxeter graph `M.graph`.

## Main declarations

* `CoxeterSystem.support`: the parabolic support `{i : B | ∀ J, w ∈ cs.parabolic J → i ∈ J}` of an
  element `w : W`.
* `CoxeterSystem.simpleIndices`: the generator-index set `{i : B | cs.simple i ∈ H}` of a subgroup
  `H : Subgroup W`.
* `CoxeterSystem.support_eq_setOf_mem_of_isReduced`, `CoxeterSystem.finite_support`,
  `CoxeterSystem.mem_parabolic_iff_support_subset`: reduced-word letter characterization,
  finiteness, and minimal parabolic containment property of `cs.support`.
* `CoxeterSystem.parabolicGaloisCoinsertion` and `CoxeterSystem.parabolicOrderEmbedding`: the
  Galois coinsertion between `cs.parabolic` and `cs.simpleIndices` and the induced order embedding
  `Set B ↪o Subgroup W`.
* `CoxeterSystem.parabolic_sup`, `CoxeterSystem.parabolic_iSup`, `CoxeterSystem.parabolic_sSup`,
  `CoxeterSystem.parabolic_inf`, `CoxeterSystem.parabolic_iInf`, `CoxeterSystem.parabolic_sInf`,
  and `CoxeterSystem.parabolicCompleteLatticeHom`: preservation of binary and arbitrary joins and
  meets by `cs.parabolic`.
* `CoxeterSystem.commute_of_mem_parabolic`, `CoxeterSystem.parabolic_inf_eq_bot_of_disjoint`,
  `CoxeterSystem.parabolicDisjointMulEquiv`, and
  `CoxeterSystem.length_mul_of_mem_parabolic_disjoint`: elementwise commutativity, trivial
  intersection, direct-product group isomorphism, and length additivity for disjoint standard
  parabolic subgroups without crossing Coxeter-graph edges.

## References

* Paolo Sentinelli, *Reflections and quotients in Coxeter groups*, arXiv:2405.10985 (2024)
  (source licensed under CC BY 4.0).
-/

public section

namespace CoxeterSystem

/-! ### Parabolic support and simple-reflection index sets -/

section Support

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The parabolic support of `w : W`: the intersection of all index sets `J : Set B` whose standard
parabolic subgroup `cs.parabolic J` contains `w`. -/
def support (w : W) : Set B :=
  {i : B | ∀ J : Set B, w ∈ cs.parabolic J → i ∈ J}

/-- The set of simple-reflection indices belonging to a subgroup `H : Subgroup W`. -/
def simpleIndices (H : Subgroup W) : Set B :=
  {i : B | cs.simple i ∈ H}

theorem support_def (w : W) :
    cs.support w = {i : B | ∀ J : Set B, w ∈ cs.parabolic J → i ∈ J} := (rfl)

/-- An index `i` lies in `cs.support w` if and only if it belongs to every subset `J` whose
standard parabolic subgroup contains `w`. -/
@[grind =]
theorem mem_support_iff {w : W} {i : B} :
    i ∈ cs.support w ↔ ∀ J : Set B, w ∈ cs.parabolic J → i ∈ J := Iff.rfl

/-- `cs.support w` coincides with the infimum in `Set B` of all subsets `J` satisfying
`w ∈ cs.parabolic J`. -/
theorem support_eq_sInf (w : W) :
    cs.support w = sInf {J : Set B | w ∈ cs.parabolic J} := by
  ext i
  simp [cs.mem_support_iff]

theorem simpleIndices_def (H : Subgroup W) :
    cs.simpleIndices H = {i : B | cs.simple i ∈ H} := (rfl)

@[simp, grind =]
theorem mem_simpleIndices {H : Subgroup W} {i : B} :
    i ∈ cs.simpleIndices H ↔ cs.simple i ∈ H := Iff.rfl

/-- Monotonicity of `cs.simpleIndices` with respect to subgroup inclusion. -/
theorem simpleIndices_mono {H K : Subgroup W} (h : H ≤ K) :
    cs.simpleIndices H ⊆ cs.simpleIndices K :=
  fun _ hi ↦ h hi

@[simp, grind =]
theorem simpleIndices_bot : cs.simpleIndices ⊥ = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun i hi ↦ ?_
  have h1 : cs.simple i = 1 := Subgroup.mem_bot.mp (cs.mem_simpleIndices.mp hi)
  have hlen := congrArg cs.length h1
  simp at hlen

@[simp, grind =]
theorem simpleIndices_top : cs.simpleIndices ⊤ = Set.univ :=
  Set.eq_univ_of_forall fun i ↦ cs.mem_simpleIndices.mpr (Subgroup.mem_top (cs.simple i))

/-- The parabolic support of any word product `cs.wordProd ω` is contained in the letter set of
`ω`. -/
theorem support_wordProd_subset (ω : List B) :
    cs.support (cs.wordProd ω) ⊆ {i : B | i ∈ ω} :=
  fun _ hi ↦ hi {j : B | j ∈ ω} (cs.wordProd_mem_parabolic fun _ hj ↦ hj)

/-- For any reduced word `ω`, `cs.support (cs.wordProd ω)` equals the set of letters appearing in
`ω`. -/
theorem support_eq_setOf_mem_of_isReduced {ω : List B} (hω : cs.IsReduced ω) :
    cs.support (cs.wordProd ω) = {i : B | i ∈ ω} := by
  refine Set.Subset.antisymm (cs.support_wordProd_subset ω) fun i hi J hJ ↦ ?_
  exact cs.simple_mem_parabolic_iff.mp (cs.simple_mem_parabolic_of_isReduced ω hω hJ i hi)

/-- Membership in `cs.support (cs.wordProd ω)` for a reduced word `ω` is membership in `ω`. -/
theorem mem_support_iff_of_isReduced {ω : List B} (hω : cs.IsReduced ω) {i : B} :
    i ∈ cs.support (cs.wordProd ω) ↔ i ∈ ω := by
  rw [cs.support_eq_setOf_mem_of_isReduced hω]
  rfl

/-- Every element of a Coxeter group has finite parabolic support. -/
theorem finite_support (w : W) : (cs.support w).Finite := by
  classical
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  have hset : cs.support (cs.wordProd ω) = (ω.toFinset : Set B) := by
    ext i
    simp [cs.mem_support_iff_of_isReduced hω]
  exact hset ▸ Finset.finite_toSet _

/-- Every element `w : W` lies in the standard parabolic subgroup generated by its own parabolic
support. -/
theorem mem_parabolic_support (w : W) : w ∈ cs.parabolic (cs.support w) := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  exact cs.wordProd_mem_parabolic fun _ hi ↦ (cs.mem_support_iff_of_isReduced hω).mpr hi

/-- An element `w : W` lies in `cs.parabolic J` if and only if its parabolic support is contained
in `J`. -/
theorem mem_parabolic_iff_support_subset {J : Set B} {w : W} :
    w ∈ cs.parabolic J ↔ cs.support w ⊆ J :=
  ⟨fun hw _ hi ↦ hi J hw, fun hsub ↦ cs.parabolic_mono hsub (cs.mem_parabolic_support w)⟩

/-- The parabolic support of the identity element `1 : W` is empty. -/
@[simp, grind =]
theorem support_one : cs.support 1 = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ hi ↦ hi ∅ (one_mem _)

/-- The parabolic support of `w : W` is empty if and only if `w = 1`. -/
@[simp, grind =]
theorem support_eq_empty_iff {w : W} : cs.support w = ∅ ↔ w = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ cs.support_one⟩
  have hw : w ∈ cs.parabolic ∅ := cs.mem_parabolic_iff_support_subset.mpr h.le
  rwa [cs.parabolic_empty, Subgroup.mem_bot] at hw

/-- The parabolic support of `w` is nonempty if and only if `w ≠ 1`. -/
theorem support_nonempty_iff {w : W} : (cs.support w).Nonempty ↔ w ≠ 1 := by
  rw [← Set.ne_empty_iff_nonempty, ne_eq, cs.support_eq_empty_iff]

/-- The parabolic support of a simple reflection `cs.simple i` is the singleton `{i}`. -/
@[simp, grind =]
theorem support_simple (i : B) : cs.support (cs.simple i) = {i} := by
  have hred : cs.IsReduced [i] := by
    rw [IsReduced, cs.wordProd_singleton, cs.length_simple, List.length_singleton]
  simpa [cs.wordProd_singleton] using cs.support_eq_setOf_mem_of_isReduced hred

/-- Group inversion preserves parabolic support. -/
@[simp, grind =]
theorem support_inv (w : W) : cs.support w⁻¹ = cs.support w := by
  ext i
  simp only [cs.mem_support_iff, inv_mem_iff]

/-- Subadditivity of parabolic support under group multiplication. -/
theorem support_mul_subset (u v : W) :
    cs.support (u * v) ⊆ cs.support u ∪ cs.support v := by
  rw [← cs.mem_parabolic_iff_support_subset]
  exact mul_mem
    (cs.parabolic_mono Set.subset_union_left (cs.mem_parabolic_support u))
    (cs.parabolic_mono Set.subset_union_right (cs.mem_parabolic_support v))

/-- The parabolic support of a natural power `w ^ n` is contained in `cs.support w`. -/
theorem support_pow_subset (w : W) (n : ℕ) : cs.support (w ^ n) ⊆ cs.support w :=
  cs.mem_parabolic_iff_support_subset.mp (pow_mem (cs.mem_parabolic_support w) n)

/-- The parabolic support of an integer power `w ^ n` is contained in `cs.support w`. -/
theorem support_zpow_subset (w : W) (n : ℤ) : cs.support (w ^ n) ⊆ cs.support w :=
  cs.mem_parabolic_iff_support_subset.mp (zpow_mem (cs.mem_parabolic_support w) n)

end Support

/-! ### Galois coinsertion and complete lattice structure of standard parabolic subgroups -/

section ParabolicLattice

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The simple-reflection indices lying in `cs.parabolic J` are precisely `J`. -/
@[simp, grind =]
theorem simpleIndices_parabolic (J : Set B) :
    cs.simpleIndices (cs.parabolic J) = J := by
  ext i
  simp

/-- `cs.parabolic` and `cs.simpleIndices` form a Galois connection between `Set B` and
`Subgroup W`. -/
theorem parabolic_gc : GaloisConnection cs.parabolic cs.simpleIndices :=
  fun _ _ ↦ cs.parabolic_le_iff

/-- `cs.parabolic` and `cs.simpleIndices` form a Galois coinsertion between `Set B` and
`Subgroup W`: `cs.parabolic J ≤ H ↔ J ⊆ cs.simpleIndices H` and
`cs.simpleIndices (cs.parabolic J) = J`. -/
def parabolicGaloisCoinsertion : GaloisCoinsertion cs.parabolic cs.simpleIndices where
  choice H _ := cs.simpleIndices H
  gc := cs.parabolic_gc
  u_l_le J := (cs.simpleIndices_parabolic J).le
  choice_eq _ _ := rfl

/-- For every subgroup `H : Subgroup W`, the standard parabolic subgroup on `cs.simpleIndices H` is
the largest standard parabolic subgroup contained in `H`. -/
theorem parabolic_simpleIndices_le (H : Subgroup W) :
    cs.parabolic (cs.simpleIndices H) ≤ H :=
  cs.parabolicGaloisCoinsertion.gc.l_u_le H

/-- Inclusion between standard parabolic subgroups corresponds to inclusion of their index sets. -/
@[grind =]
theorem parabolic_le_parabolic_iff {I J : Set B} :
    cs.parabolic I ≤ cs.parabolic J ↔ I ⊆ J := by
  rw [cs.parabolicGaloisCoinsertion.gc.le_iff_le, cs.simpleIndices_parabolic]

/-- The standard parabolic subgroup map `cs.parabolic : Set B → Subgroup W` is injective. -/
theorem parabolic_injective : Function.Injective cs.parabolic :=
  cs.parabolicGaloisCoinsertion.l_injective

/-- Equality of standard parabolic subgroups is equivalent to equality of their index sets. -/
@[simp, grind =]
theorem parabolic_inj {I J : Set B} :
    cs.parabolic I = cs.parabolic J ↔ I = J :=
  cs.parabolic_injective.eq_iff

/-- The order embedding `Set B ↪o Subgroup W` sending each index set `J` to its standard parabolic
subgroup `cs.parabolic J`. -/
def parabolicOrderEmbedding : Set B ↪o Subgroup W :=
  OrderEmbedding.ofMapLEIff cs.parabolic fun _ _ ↦ cs.parabolic_le_parabolic_iff

theorem parabolicOrderEmbedding_def :
    cs.parabolicOrderEmbedding =
      OrderEmbedding.ofMapLEIff cs.parabolic fun _ _ ↦ cs.parabolic_le_parabolic_iff := (rfl)

@[simp, grind =]
theorem parabolicOrderEmbedding_apply (J : Set B) :
    cs.parabolicOrderEmbedding J = cs.parabolic J := (rfl)

@[simp, grind =]
theorem parabolic_lt_parabolic_iff {I J : Set B} :
    cs.parabolic I < cs.parabolic J ↔ I ⊂ J :=
  cs.parabolicOrderEmbedding.lt_iff_lt

/-- Binary joins of standard parabolic subgroups correspond to unions of index sets. -/
theorem parabolic_sup (I J : Set B) :
    cs.parabolic (I ∪ J) = cs.parabolic I ⊔ cs.parabolic J :=
  cs.parabolicGaloisCoinsertion.gc.l_sup

/-- Indexed joins of standard parabolic subgroups correspond to indexed unions of index sets. -/
theorem parabolic_iSup {ι : Sort*} (J : ι → Set B) :
    cs.parabolic (⋃ a, J a) = ⨆ a, cs.parabolic (J a) :=
  cs.parabolicGaloisCoinsertion.gc.l_iSup

/-- Suprema of families of index sets map to subgroup joins of standard parabolic subgroups. -/
theorem parabolic_sSup (S : Set (Set B)) :
    cs.parabolic (sSup S) = sSup (cs.parabolic '' S) := by
  rw [cs.parabolicGaloisCoinsertion.gc.l_sSup, sSup_image]

/-- Binary intersections of standard parabolic subgroups correspond to intersections of index
sets. -/
theorem parabolic_inf (I J : Set B) :
    cs.parabolic (I ∩ J) = cs.parabolic I ⊓ cs.parabolic J := by
  ext w
  simp [cs.mem_parabolic_iff_support_subset]

/-- Indexed intersections of standard parabolic subgroups correspond to indexed intersections of
index sets. -/
theorem parabolic_iInf {ι : Sort*} (J : ι → Set B) :
    cs.parabolic (⋂ a, J a) = ⨅ a, cs.parabolic (J a) := by
  ext w
  simp [cs.mem_parabolic_iff_support_subset, Subgroup.mem_iInf]

/-- Infima of families of index sets map to subgroup intersections of standard parabolic
subgroups. -/
theorem parabolic_sInf (S : Set (Set B)) :
    cs.parabolic (sInf S) = sInf (cs.parabolic '' S) := by
  ext w
  simp [cs.mem_parabolic_iff_support_subset, Subgroup.mem_sInf]

/-- `cs.parabolic` packaged as a complete-lattice homomorphism `Set B → Subgroup W`. -/
def parabolicCompleteLatticeHom : CompleteLatticeHom (Set B) (Subgroup W) where
  toFun := cs.parabolic
  map_sInf' := cs.parabolic_sInf
  map_sSup' := cs.parabolic_sSup

theorem parabolicCompleteLatticeHom_def :
    (cs.parabolicCompleteLatticeHom : Set B → Subgroup W) = cs.parabolic := (rfl)

@[simp, grind =]
theorem parabolicCompleteLatticeHom_apply (J : Set B) :
    cs.parabolicCompleteLatticeHom J = cs.parabolic J := (rfl)

end ParabolicLattice

/-! ### Commuting disjoint standard parabolic subgroups and direct-product decomposition -/

section DisjointParabolic

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private lemma commute_wordProd_of_not_adj {I J : Set B}
    (hadj : ∀ i ∈ I, ∀ j ∈ J, ¬ M.graph.Adj i j) :
    ∀ {ω₁ ω₂ : List B}, (∀ i ∈ ω₁, i ∈ I) → (∀ j ∈ ω₂, j ∈ J) →
      Commute (cs.wordProd ω₁) (cs.wordProd ω₂)
  | [], _, _, _ => by simp
  | a :: ω₁, ω₂, h₁, h₂ => by
    rw [cs.wordProd_cons]
    refine Commute.mul_left ?_
      (commute_wordProd_of_not_adj hadj
        (fun i hi ↦ h₁ i (List.mem_cons_of_mem a hi)) h₂)
    have haI : a ∈ I := h₁ a List.mem_cons_self
    induction ω₂ with
    | nil => simp
    | cons b ω₂ ih =>
      rw [cs.wordProd_cons]
      exact Commute.mul_right
        (cs.commute_simple_of_not_adj (hadj a haI b (h₂ b List.mem_cons_self)))
        (ih fun j hj ↦ h₂ j (List.mem_cons_of_mem b hj))

/-- Elements of `cs.parabolic I` and `cs.parabolic J` commute whenever no edge of the Coxeter graph
`M.graph` connects `I` to `J`. -/
theorem commute_of_mem_parabolic {I J : Set B}
    (hadj : ∀ i ∈ I, ∀ j ∈ J, ¬ M.graph.Adj i j)
    {u v : W} (hu : u ∈ cs.parabolic I) (hv : v ∈ cs.parabolic J) :
    Commute u v := by
  obtain ⟨ω₁, h₁, rfl⟩ := cs.exists_wordProd_eq_of_mem_parabolic hu
  obtain ⟨ω₂, h₂, rfl⟩ := cs.exists_wordProd_eq_of_mem_parabolic hv
  exact commute_wordProd_of_not_adj cs hadj h₁ h₂

/-- Standard parabolic subgroups on disjoint index sets have trivial intersection. -/
theorem parabolic_inf_eq_bot_of_disjoint {I J : Set B} (hdisj : Disjoint I J) :
    cs.parabolic I ⊓ cs.parabolic J = ⊥ := by
  rw [← cs.parabolic_inf, hdisj.inter_eq, cs.parabolic_empty]

/-- Every element of `cs.parabolic I` is a minimal left coset representative of `cs.parabolic J`
whenever `I` and `J` are disjoint. -/
theorem isMinimalCosetRep_of_mem_parabolic_disjoint {I J : Set B} (hdisj : Disjoint I J)
    {u : W} (hu : u ∈ cs.parabolic I) :
    cs.IsMinimalCosetRep J u := by
  refine cs.isMinimalCosetRep_iff.mpr fun j hjJ hd ↦ ?_
  have hmem : cs.simple j ∈ cs.parabolic I :=
    cs.simple_mem_parabolic_of_isLeftDescent (inv_mem hu) (cs.isLeftDescent_inv_iff.mpr hd)
  exact hdisj.le_bot ⟨cs.simple_mem_parabolic_iff.mp hmem, hjJ⟩

/-- Lengths add across products of elements from disjoint standard parabolic subgroups. -/
theorem length_mul_of_mem_parabolic_disjoint {I J : Set B} (hdisj : Disjoint I J)
    {u v : W} (hu : u ∈ cs.parabolic I) (hv : v ∈ cs.parabolic J) :
    cs.length (u * v) = cs.length u + cs.length v :=
  cs.length_mul_of_isMinimalCosetRep (cs.isMinimalCosetRep_of_mem_parabolic_disjoint hdisj hu) hv

/-- Parabolic support distributes over products of elements from disjoint standard parabolic
subgroups. -/
theorem support_mul_of_mem_parabolic_disjoint {I J : Set B} (hdisj : Disjoint I J)
    {u v : W} (hu : u ∈ cs.parabolic I) (hv : v ∈ cs.parabolic J) :
    cs.support (u * v) = cs.support u ∪ cs.support v := by
  obtain ⟨ω₁, hred₁, -, rfl⟩ := cs.exists_isReduced_wordProd_eq_of_mem_parabolic hu
  obtain ⟨ω₂, hred₂, -, rfl⟩ := cs.exists_isReduced_wordProd_eq_of_mem_parabolic hv
  have hred : cs.IsReduced (ω₁ ++ ω₂) := by
    rw [IsReduced, cs.wordProd_append, cs.length_mul_of_mem_parabolic_disjoint hdisj hu hv,
      hred₁.eq, hred₂.eq, List.length_append]
  rw [← cs.wordProd_append, cs.support_eq_setOf_mem_of_isReduced hred,
    cs.support_eq_setOf_mem_of_isReduced hred₁, cs.support_eq_setOf_mem_of_isReduced hred₂]
  ext i
  simp

private lemma exists_mul_of_wordProd_union {I J : Set B}
    (hadj : ∀ i ∈ I, ∀ j ∈ J, ¬ M.graph.Adj i j) :
    ∀ {ω : List B}, (∀ i ∈ ω, i ∈ I ∪ J) →
      ∃ u ∈ cs.parabolic I, ∃ v ∈ cs.parabolic J, cs.wordProd ω = u * v
  | [], _ => ⟨1, one_mem _, 1, one_mem _, by simp⟩
  | a :: ω, hω => by
    obtain ⟨u, hu, v, hv, hprod⟩ :=
      exists_mul_of_wordProd_union hadj fun i hi ↦ hω i (List.mem_cons_of_mem a hi)
    rw [cs.wordProd_cons, hprod]
    rcases hω a List.mem_cons_self with haI | haJ
    · exact ⟨cs.simple a * u, mul_mem (cs.simple_mem_parabolic haI) hu, v, hv,
        (mul_assoc _ _ _).symm⟩
    · have hcomm : Commute (cs.simple a) u :=
        (cs.commute_of_mem_parabolic hadj hu (cs.simple_mem_parabolic haJ)).symm
      refine ⟨u, hu, cs.simple a * v, mul_mem (cs.simple_mem_parabolic haJ) hv, ?_⟩
      rw [← mul_assoc, hcomm.eq, mul_assoc]

private lemma exists_mul_of_mem_parabolic_union {I J : Set B}
    (hadj : ∀ i ∈ I, ∀ j ∈ J, ¬ M.graph.Adj i j)
    {w : W} (hw : w ∈ cs.parabolic (I ∪ J)) :
    ∃ u ∈ cs.parabolic I, ∃ v ∈ cs.parabolic J, w = u * v := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_wordProd_eq_of_mem_parabolic hw
  exact exists_mul_of_wordProd_union cs hadj hω

private lemma minimalCosetRep_eq_left_of_mul_disjoint {I J : Set B} (hdisj : Disjoint I J)
    {u v : W} (hu : u ∈ cs.parabolic I) (hv : v ∈ cs.parabolic J) :
    cs.minimalCosetRep J (u * v) = u := by
  symm
  refine cs.eq_minimalCosetRep_iff.mpr
    ⟨cs.isMinimalCosetRep_of_mem_parabolic_disjoint hdisj hu, ?_⟩
  simpa [mul_assoc] using inv_mem hv

/-- When `I` and `J` are disjoint with no crossing Coxeter-graph edges, the minimal coset
representative modulo `cs.parabolic J` of any element `w ∈ cs.parabolic (I ∪ J)` lies in
`cs.parabolic I`. -/
theorem minimalCosetRep_mem_parabolic_of_mem_union {I J : Set B} (hdisj : Disjoint I J)
    (hadj : ∀ i ∈ I, ∀ j ∈ J, ¬ M.graph.Adj i j)
    {w : W} (hw : w ∈ cs.parabolic (I ∪ J)) :
    cs.minimalCosetRep J w ∈ cs.parabolic I := by
  obtain ⟨u, hu, v, hv, rfl⟩ := exists_mul_of_mem_parabolic_union cs hadj hw
  rwa [minimalCosetRep_eq_left_of_mul_disjoint cs hdisj hu hv]

/-- For disjoint subsets `I, J : Set B` with no Coxeter-graph edges between `I` and `J`, group
multiplication `(u, v) ↦ u * v` is a multiplicative isomorphism
`cs.parabolic I × cs.parabolic J ≃* cs.parabolic (I ∪ J)`. -/
noncomputable def parabolicDisjointMulEquiv {I J : Set B} (hdisj : Disjoint I J)
    (hadj : ∀ i ∈ I, ∀ j ∈ J, ¬ M.graph.Adj i j) :
    cs.parabolic I × cs.parabolic J ≃* cs.parabolic (I ∪ J) where
  toFun p := ⟨p.1.val * p.2.val,
    mul_mem (cs.parabolic_mono Set.subset_union_left p.1.property)
      (cs.parabolic_mono Set.subset_union_right p.2.property)⟩
  invFun w :=
    (⟨cs.minimalCosetRep J w.val,
      cs.minimalCosetRep_mem_parabolic_of_mem_union hdisj hadj w.property⟩,
     ⟨cs.minimalCosetRep I w.val,
      cs.minimalCosetRep_mem_parabolic_of_mem_union hdisj.symm
        (fun _ hj _ hi h ↦ hadj _ hi _ hj h.symm)
        (Set.union_comm I J ▸ w.property)⟩)
  left_inv := fun ⟨u, v⟩ ↦ by
    have h1 := minimalCosetRep_eq_left_of_mul_disjoint cs hdisj u.property v.property
    have hcomm := (cs.commute_of_mem_parabolic hadj u.property v.property).eq
    have h2 : cs.minimalCosetRep I (u.val * v.val) = v.val := by
      rw [hcomm]
      exact minimalCosetRep_eq_left_of_mul_disjoint cs hdisj.symm v.property u.property
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  right_inv := fun ⟨w, hw⟩ ↦ by
    obtain ⟨u, hu, v, hv, rfl⟩ := exists_mul_of_mem_parabolic_union cs hadj hw
    have h1 := minimalCosetRep_eq_left_of_mul_disjoint cs hdisj hu hv
    have hcomm := (cs.commute_of_mem_parabolic hadj hu hv).eq
    have h2 : cs.minimalCosetRep I (u * v) = v := by
      rw [hcomm]
      exact minimalCosetRep_eq_left_of_mul_disjoint cs hdisj.symm hv hu
    exact Subtype.ext (by dsimp only; rw [h1, h2])
  map_mul' := fun ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ ↦ Subtype.ext <| by
    dsimp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul]
    have hcomm := (cs.commute_of_mem_parabolic hadj u₂.property v₁.property).eq
    calc (u₁.val * u₂.val) * (v₁.val * v₂.val)
        = u₁.val * (u₂.val * v₁.val) * v₂.val := by simp only [mul_assoc]
      _ = u₁.val * (v₁.val * u₂.val) * v₂.val := by rw [hcomm]
      _ = (u₁.val * v₁.val) * (u₂.val * v₂.val) := by simp only [mul_assoc]

@[simp, grind =]
theorem parabolicDisjointMulEquiv_apply {I J : Set B} (hdisj : Disjoint I J)
    (hadj : ∀ i ∈ I, ∀ j ∈ J, ¬ M.graph.Adj i j)
    (p : cs.parabolic I × cs.parabolic J) :
    (cs.parabolicDisjointMulEquiv hdisj hadj p : W) = p.1.val * p.2.val := (rfl)

/-- Explicit formula for the inverse of `CoxeterSystem.parabolicDisjointMulEquiv` in terms of
minimal coset representatives. -/
theorem parabolicDisjointMulEquiv_symm_apply {I J : Set B} (hdisj : Disjoint I J)
    (hadj : ∀ i ∈ I, ∀ j ∈ J, ¬ M.graph.Adj i j)
    (w : cs.parabolic (I ∪ J)) :
    (cs.parabolicDisjointMulEquiv hdisj hadj).symm w =
      (⟨cs.minimalCosetRep J w.val,
        cs.minimalCosetRep_mem_parabolic_of_mem_union hdisj hadj w.property⟩,
       ⟨cs.minimalCosetRep I w.val,
        cs.minimalCosetRep_mem_parabolic_of_mem_union hdisj.symm
          (fun _ hj _ hi h ↦ hadj _ hi _ hj h.symm)
          (Set.union_comm I J ▸ w.property)⟩) := (rfl)

@[simp, grind =]
theorem fst_parabolicDisjointMulEquiv_symm_apply {I J : Set B} (hdisj : Disjoint I J)
    (hadj : ∀ i ∈ I, ∀ j ∈ J, ¬ M.graph.Adj i j)
    (w : cs.parabolic (I ∪ J)) :
    (((cs.parabolicDisjointMulEquiv hdisj hadj).symm w).1 : W) =
      cs.minimalCosetRep J w.val := (rfl)

@[simp, grind =]
theorem snd_parabolicDisjointMulEquiv_symm_apply {I J : Set B} (hdisj : Disjoint I J)
    (hadj : ∀ i ∈ I, ∀ j ∈ J, ¬ M.graph.Adj i j)
    (w : cs.parabolic (I ∪ J)) :
    (((cs.parabolicDisjointMulEquiv hdisj hadj).symm w).2 : W) =
      cs.minimalCosetRep I w.val := (rfl)

end DisjointParabolic

/-! ### Non-vacuity and separation witnesses on `Equiv.Perm (Fin 4)` -/

section NonVacuity

/-- On the nontrivial symmetric group `Equiv.Perm (Fin 4)` equipped with
`TauCeti.permCoxeterSystem 4` (type `A₃` on `Fin 3`), the non-adjacent disjoint singleton sets
`{0}` and `{2}` yield commuting nontrivial parabolic subgroups with direct-product decomposition
`cs.parabolic {0} × cs.parabolic {2} ≃* cs.parabolic ({0} ∪ {2})`, support `{0, 2}`, and additive
length `2`, whereas the adjacent disjoint singleton sets `{0}` and `{1}` still satisfy trivial
intersection and length additivity while failing to commute. -/
theorem exists_disjoint_commute_and_not_commute_permCoxeterSystem :
    let cs := TauCeti.permCoxeterSystem 4
    ∃ I J K : Set (Fin 3),
      Nontrivial (Equiv.Perm (Fin 4)) ∧
      Disjoint I J ∧
      (∀ i ∈ I, ∀ j ∈ J, ¬ (CoxeterMatrix.A 3).graph.Adj i j) ∧
      (∃ u ∈ cs.parabolic I, ∃ v ∈ cs.parabolic J,
        u ≠ 1 ∧ v ≠ 1 ∧ Commute u v ∧
        cs.support (u * v) = I ∪ J ∧ cs.length (u * v) = 2) ∧
      Disjoint I K ∧
      cs.parabolic I ⊓ cs.parabolic K = ⊥ ∧
      (∃ u ∈ cs.parabolic I, ∃ w ∈ cs.parabolic K, ¬ Commute u w) := by
  let cs := TauCeti.permCoxeterSystem 4
  let i0 : Fin 3 := 0
  let i1 : Fin 3 := 1
  let i2 : Fin 3 := 2
  have hdisj02 : Disjoint ({i0} : Set (Fin 3)) {i2} := by
    simp [i0, i2]
  have hdisj01 : Disjoint ({i0} : Set (Fin 3)) {i1} := by
    simp [i0, i1]
  have hadj02 : ∀ i ∈ ({i0} : Set (Fin 3)), ∀ j ∈ ({i2} : Set (Fin 3)),
      ¬ (CoxeterMatrix.A 3).graph.Adj i j := by
    rintro i rfl j rfl
    rw [CoxeterMatrix.graph_adj, not_and]
    intro _
    exact not_not.mpr (TauCeti.coxeterMatrixA_eq_two (Or.inl (by decide)))
  have hs0_ne : cs.simple i0 ≠ 1 := fun h ↦ by
    have := congrArg cs.length h
    simp at this
  have hs2_ne : cs.simple i2 ≠ 1 := fun h ↦ by
    have := congrArg cs.length h
    simp at this
  have hs0_mem : cs.simple i0 ∈ cs.parabolic {i0} :=
    cs.simple_mem_parabolic (Set.mem_singleton i0)
  have hs1_mem : cs.simple i1 ∈ cs.parabolic {i1} :=
    cs.simple_mem_parabolic (Set.mem_singleton i1)
  have hs2_mem : cs.simple i2 ∈ cs.parabolic {i2} :=
    cs.simple_mem_parabolic (Set.mem_singleton i2)
  have hcomm02 : Commute (cs.simple i0) (cs.simple i2) :=
    cs.commute_of_mem_parabolic hadj02 hs0_mem hs2_mem
  have hsupp02 : cs.support (cs.simple i0 * cs.simple i2) = {i0} ∪ {i2} := by
    rw [cs.support_mul_of_mem_parabolic_disjoint hdisj02 hs0_mem hs2_mem,
      cs.support_simple, cs.support_simple]
  have hlen02 : cs.length (cs.simple i0 * cs.simple i2) = 2 := by
    rw [cs.length_mul_of_mem_parabolic_disjoint hdisj02 hs0_mem hs2_mem,
      cs.length_simple, cs.length_simple]
  have hnot_comm01 : ¬ Commute (cs.simple i0) (cs.simple i1) := fun hcomm ↦ by
    have hsq : (cs.simple i0 * cs.simple i1) ^ 2 = 1 := by
      rw [sq, mul_assoc, ← mul_assoc (cs.simple i1), ← hcomm.eq, mul_assoc,
        cs.simple_mul_simple_self, mul_one, cs.simple_mul_simple_self]
    have hdvd : orderOf (cs.simple i0 * cs.simple i1) ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
    rw [cs.orderOf_simple_mul_simple,
      TauCeti.coxeterMatrixA_eq_three (Or.inl (by decide))] at hdvd
    omega
  refine ⟨{i0}, {i2}, {i1}, inferInstance, hdisj02, hadj02,
    ⟨cs.simple i0, hs0_mem, cs.simple i2, hs2_mem, hs0_ne, hs2_ne, hcomm02, hsupp02, hlen02⟩,
    hdisj01, cs.parabolic_inf_eq_bot_of_disjoint hdisj01,
    ⟨cs.simple i0, hs0_mem, cs.simple i1, hs1_mem, hnot_comm01⟩⟩

end NonVacuity

end CoxeterSystem
