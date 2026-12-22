module

public import PaperLib.GroupTheory.Factorization.Basic
public import PaperLib.GroupTheory.FiniteSimpleGroup.Basic

import PaperLib.GroupTheory.Index.NormalCore
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import TauCeti.GroupTheory.Solvable.Basic
import TauCeti.GroupTheory.Solvable.Composition.Length
import TauCeti.GroupTheory.Solvable.Composition.Series
import TauCeti.GroupTheory.Solvable.DerivedLength
import TauCeti.GroupTheory.Solvable.Radical

/-!
# Minimal Subgroup Indices and Core-Free Group Factorizations

Foundations (under standard Lean axioms) for
`PaperLib.GroupTheory.FiniteSimpleGroup.FactorizationIndex`:

1. **Minimal proper and solvable subgroup indices**: `Group.minimalProperIndex` and
   `Group.minimalSolvableIndex`, their order bounds, solvability characterization, and isomorphism
   invariance.
2. **Core-free group factorizations**: `Subgroup.IsCoreFreeFactorization`, symmetry and isomorphism
   invariance, almost simple socle and simple group characterizations, prime-index permutation
   rotation helpers, and separating witnesses on $\mathrm{Sym}(5)$ and $A_5$.

## Main declarations

- `Group.minimalProperIndex`, `Group.minimalSolvableIndex`,
  `Group.minimalSolvableIndex_eq_one_of_isSolvable`,
  `Group.exists_isSolvable_index_eq_minimalSolvableIndex`,
  `Group.minimalProperIndex_le_minimalSolvableIndex`, `MulEquiv.minimalProperIndex_eq`,
  `MulEquiv.minimalSolvableIndex_eq`.
- `Subgroup.IsCoreFreeFactorization`, `Subgroup.isCoreFreeFactorization_comm`,
  `MulEquiv.isCoreFreeFactorization_map_iff`,
  `Subgroup.IsAlmostSimpleSocle.isCoreFreeFactorization_iff`,
  `Subgroup.isCoreFreeFactorization_perm_fin_five_witness`,
  `Subgroup.isCoreFreeFactorization_alternatingGroup_fin_five_witness`,
  `Subgroup.not_isCoreFreeFactorization_alternating_swap_fin_five`.
-/

@[expose] public section

/-! ### 1. Minimal Proper and Solvable Subgroup Indices -/

section MinimalIndices

private lemma index_map_mulEquiv {G G' : Type*} [Group G] [Group G'] (e : G ≃* G')
    (H : Subgroup G) : (H.map e.toMonoidHom).index = H.index := by
  rw [← Subgroup.index_comap_of_surjective (f := e.toMonoidHom) _ e.surjective,
    Subgroup.comap_map_eq_self_of_injective (f := e.toMonoidHom) e.injective]

private lemma map_mulEquiv_lt_top_iff {G G' : Type*} [Group G] [Group G'] (e : G ≃* G')
    (H : Subgroup G) : H.map e.toMonoidHom < ⊤ ↔ H < ⊤ := by
  simp only [lt_top_iff_ne_top, not_iff_not]
  refine ⟨fun htop ↦ ?_, fun htop ↦ htop ▸ Subgroup.map_top_of_surjective _ e.surjective⟩
  rw [← Subgroup.comap_map_eq_self_of_injective (f := e.toMonoidHom) e.injective H, htop,
    Subgroup.comap_top]

/-- The *minimal proper subgroup index* of $G$: least positive index $[G : H]$ among $H < \top$. -/
noncomputable def Group.minimalProperIndex (G : Type*) [Group G] : ℕ :=
  sInf {n : ℕ | 0 < n ∧ ∃ H : Subgroup G, H < ⊤ ∧ H.index = n}

/-- Definitional equality unfolding `Group.minimalProperIndex`. -/
theorem Group.minimalProperIndex_def (G : Type*) [Group G] :
    Group.minimalProperIndex G =
      sInf {n : ℕ | 0 < n ∧ ∃ H : Subgroup G, H < ⊤ ∧ H.index = n} := rfl

/-- On a subsingleton group, `Group.minimalProperIndex` defaults to `0` (empty infimum). -/
@[simp] theorem Group.minimalProperIndex_eq_zero_of_subsingleton (G : Type*) [Group G]
    [Subsingleton G] : Group.minimalProperIndex G = 0 := by
  rw [Group.minimalProperIndex_def]
  have he : {n : ℕ | 0 < n ∧ ∃ H : Subgroup G, H < ⊤ ∧ H.index = n} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨_, H, hlt, _⟩ ↦ hlt.ne (Subsingleton.elim H ⊤)
  rw [he, Nat.sInf_empty]

/-- Every finite-index proper subgroup $H < G$ has index at least `Group.minimalProperIndex G`. -/
theorem Group.minimalProperIndex_le_index {G : Type*} [Group G] {H : Subgroup G} [H.FiniteIndex]
    (hH : H < ⊤) : Group.minimalProperIndex G ≤ H.index :=
  Nat.sInf_le ⟨Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero, H, hH, rfl⟩

/-- Every nontrivial finite group admits a proper subgroup attaining `Group.minimalProperIndex G`.
-/
theorem Group.exists_lt_top_index_eq_minimalProperIndex (G : Type*) [Group G] [Finite G]
    [Nontrivial G] : ∃ H : Subgroup G, H < ⊤ ∧ H.index = Group.minimalProperIndex G := by
  let S : Set ℕ := {n : ℕ | 0 < n ∧ ∃ H : Subgroup G, H < ⊤ ∧ H.index = n}
  exact (Nat.sInf_mem (s := S) ⟨(⊥ : Subgroup G).index, Nat.card_pos, ⊥, bot_lt_top, rfl⟩).2

/-- Every nontrivial finite group satisfies `2 ≤ Group.minimalProperIndex G`. -/
theorem Group.two_le_minimalProperIndex (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    2 ≤ Group.minimalProperIndex G := by
  obtain ⟨H, hlt, hidx⟩ := Group.exists_lt_top_index_eq_minimalProperIndex G
  have hpos : 0 < H.index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have hne1 : H.index ≠ 1 := fun h1 ↦ hlt.ne (Subgroup.index_eq_one.mp h1)
  omega

/-- Isomorphism invariance of `Group.minimalProperIndex`. -/
theorem MulEquiv.minimalProperIndex_eq {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') :
    Group.minimalProperIndex G = Group.minimalProperIndex G' := by
  rw [Group.minimalProperIndex_def, Group.minimalProperIndex_def]; congr 1; ext n
  exact ⟨fun ⟨hn, H, hlt, hidx⟩ ↦
      ⟨hn, H.map e.toMonoidHom, (map_mulEquiv_lt_top_iff e H).mpr hlt,
        (index_map_mulEquiv e H).trans hidx⟩,
    fun ⟨hn, H', hlt', hidx'⟩ ↦
      ⟨hn, H'.map e.symm.toMonoidHom, (map_mulEquiv_lt_top_iff e.symm H').mpr hlt',
        (index_map_mulEquiv e.symm H').trans hidx'⟩⟩

/-- Witness: the prime-order group $\mathbb{Z}/2\mathbb{Z}$ has minimal proper index $2$. -/
theorem Group.minimalProperIndex_multiplicative_zmod_two :
    Group.minimalProperIndex (Multiplicative (ZMod 2)) = 2 := by
  have := Group.isPrimeCyclicSimple_multiplicative_zmod_two.isSimpleGroup.toNontrivial
  have h2 := Group.two_le_minimalProperIndex (Multiplicative (ZMod 2))
  have hle := Group.minimalProperIndex_le_index
    (bot_lt_top : (⊥ : Subgroup (Multiplicative (ZMod 2))) < ⊤)
  rw [Subgroup.index_bot, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hle; omega

/-- The *minimal solvable-subgroup index* of $G$: least positive index $[G : R]$ among solvable
subgroups $R \le G$. -/
noncomputable def Group.minimalSolvableIndex (G : Type*) [Group G] : ℕ :=
  sInf {n : ℕ | 0 < n ∧ ∃ R : Subgroup G, Group.IsSolvable R ∧ R.index = n}

/-- Definitional equality unfolding `Group.minimalSolvableIndex`. -/
theorem Group.minimalSolvableIndex_def (G : Type*) [Group G] :
    Group.minimalSolvableIndex G =
      sInf {n : ℕ | 0 < n ∧ ∃ R : Subgroup G, Group.IsSolvable R ∧ R.index = n} := rfl

/-- Every solvable group has `Group.minimalSolvableIndex G = 1`. -/
@[simp, grind =] theorem Group.minimalSolvableIndex_eq_one_of_isSolvable (G : Type*) [Group G]
    [Group.IsSolvable G] : Group.minimalSolvableIndex G = 1 := by
  let S : Set ℕ := {n : ℕ | 0 < n ∧ ∃ R : Subgroup G, Group.IsSolvable R ∧ R.index = n}
  have hmem : 1 ∈ S := ⟨Nat.zero_lt_one, ⊤, inferInstance, Subgroup.index_top⟩
  exact le_antisymm (Nat.sInf_le hmem) (Nat.sInf_mem (s := S) ⟨1, hmem⟩).1

/-- Every finite-index solvable subgroup $R \le G$ has index at least
`Group.minimalSolvableIndex G`. -/
theorem Group.minimalSolvableIndex_le_index {G : Type*} [Group G] {R : Subgroup G}
    [R.FiniteIndex] [hR : Group.IsSolvable R] : Group.minimalSolvableIndex G ≤ R.index :=
  Nat.sInf_le ⟨Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero, R, hR, rfl⟩

/-- Every finite group admits a solvable subgroup attaining `Group.minimalSolvableIndex G`. -/
theorem Group.exists_isSolvable_index_eq_minimalSolvableIndex (G : Type*) [Group G] [Finite G] :
    ∃ R : Subgroup G, Group.IsSolvable R ∧ R.index = Group.minimalSolvableIndex G := by
  let S : Set ℕ := {n : ℕ | 0 < n ∧ ∃ R : Subgroup G, Group.IsSolvable R ∧ R.index = n}
  exact (Nat.sInf_mem (s := S) ⟨(⊥ : Subgroup G).index, Nat.card_pos, ⊥, inferInstance, rfl⟩).2

/-- Every finite group has strictly positive `Group.minimalSolvableIndex G`. -/
theorem Group.minimalSolvableIndex_pos (G : Type*) [Group G] [Finite G] :
    0 < Group.minimalSolvableIndex G :=
  let ⟨_, _, hidx⟩ := Group.exists_isSolvable_index_eq_minimalSolvableIndex G
  hidx ▸ Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero

/-- A finite group $G$ is solvable iff `Group.minimalSolvableIndex G = 1`. -/
theorem Group.minimalSolvableIndex_eq_one_iff (G : Type*) [Group G] [Finite G] :
    Group.minimalSolvableIndex G = 1 ↔ Group.IsSolvable G := by
  refine ⟨fun h1 ↦ ?_, fun _ ↦ Group.minimalSolvableIndex_eq_one_of_isSolvable G⟩
  obtain ⟨R, hR, hidx⟩ := Group.exists_isSolvable_index_eq_minimalSolvableIndex G
  exact Subgroup.topEquiv.isSolvable_congr.mp (Subgroup.index_eq_one.mp (hidx.trans h1) ▸ hR)

/-- For every non-solvable finite group $G$,
`Group.minimalProperIndex G ≤ Group.minimalSolvableIndex G`. -/
theorem Group.minimalProperIndex_le_minimalSolvableIndex {G : Type*} [Group G] [Finite G]
    (hns : ¬ Group.IsSolvable G) : Group.minimalProperIndex G ≤ Group.minimalSolvableIndex G := by
  obtain ⟨R, hR, hidx⟩ := Group.exists_isSolvable_index_eq_minimalSolvableIndex G
  exact hidx ▸ Group.minimalProperIndex_le_index (lt_top_iff_ne_top.mpr fun htop ↦
    hns (Subgroup.topEquiv.isSolvable_congr.mp (htop ▸ hR)))

/-- Isomorphism invariance of `Group.minimalSolvableIndex`. -/
theorem MulEquiv.minimalSolvableIndex_eq {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') :
    Group.minimalSolvableIndex G = Group.minimalSolvableIndex G' := by
  rw [Group.minimalSolvableIndex_def, Group.minimalSolvableIndex_def]; congr 1; ext n
  exact ⟨fun ⟨hn, R, hR, hidx⟩ ↦
      ⟨hn, R.map e.toMonoidHom, (e.subgroupMap R).isSolvable_congr.mp hR,
        (index_map_mulEquiv e R).trans hidx⟩,
    fun ⟨hn, R', hR', hidx'⟩ ↦
      ⟨hn, R'.map e.symm.toMonoidHom, (e.symm.subgroupMap R').isSolvable_congr.mp hR',
        (index_map_mulEquiv e.symm R').trans hidx'⟩⟩

end MinimalIndices

/-! ### 2. Core-Free Group Factorizations -/

section CoreFreeFactorization
variable {G G' : Type*} [Group G] [Group G'] {A B : Subgroup G}

/-- Two subgroups $A, B \le G$ form a *core-free factorization* of $G$ if $G = AB$ and both
factors are proper with trivial normal core. -/
def Subgroup.IsCoreFreeFactorization (A B : Subgroup G) : Prop :=
  A.IsFactorization B ∧ A.normalCore = ⊥ ∧ B.normalCore = ⊥ ∧ A ≠ ⊤ ∧ B ≠ ⊤

/-- Characterization unfolding `Subgroup.IsCoreFreeFactorization`. -/
@[grind =] theorem Subgroup.isCoreFreeFactorization_iff :
    A.IsCoreFreeFactorization B ↔
      A.IsFactorization B ∧ A.normalCore = ⊥ ∧ B.normalCore = ⊥ ∧ A ≠ ⊤ ∧ B ≠ ⊤ := Iff.rfl

/-- Underlying factorization `A.IsFactorization B` of a core-free factorization. -/
theorem Subgroup.IsCoreFreeFactorization.isFactorization (h : A.IsCoreFreeFactorization B) :
    A.IsFactorization B := h.1

/-- Triviality of the left normal core `A.normalCore = ⊥`. -/
theorem Subgroup.IsCoreFreeFactorization.normalCore_left (h : A.IsCoreFreeFactorization B) :
    A.normalCore = ⊥ := h.2.1

/-- Triviality of the right normal core `B.normalCore = ⊥`. -/
theorem Subgroup.IsCoreFreeFactorization.normalCore_right (h : A.IsCoreFreeFactorization B) :
    B.normalCore = ⊥ := h.2.2.1

/-- Properness `A ≠ ⊤` of the left factor in a core-free factorization. -/
theorem Subgroup.IsCoreFreeFactorization.ne_top_left (h : A.IsCoreFreeFactorization B) :
    A ≠ ⊤ := h.2.2.2.1

/-- Properness `B ≠ ⊤` of the right factor in a core-free factorization. -/
theorem Subgroup.IsCoreFreeFactorization.ne_top_right (h : A.IsCoreFreeFactorization B) :
    B ≠ ⊤ := h.2.2.2.2

/-- Strict properness `A < ⊤` of the left factor in a core-free factorization. -/
theorem Subgroup.IsCoreFreeFactorization.lt_top_left (h : A.IsCoreFreeFactorization B) :
    A < ⊤ := lt_top_iff_ne_top.mpr h.ne_top_left

/-- Strict properness `B < ⊤` of the right factor in a core-free factorization. -/
theorem Subgroup.IsCoreFreeFactorization.lt_top_right (h : A.IsCoreFreeFactorization B) :
    B < ⊤ := lt_top_iff_ne_top.mpr h.ne_top_right

/-- Any group admitting a core-free factorization is nontrivial. -/
theorem Subgroup.IsCoreFreeFactorization.nontrivial (h : A.IsCoreFreeFactorization B) :
    Nontrivial G := by
  by_contra hnt; have := not_nontrivial_iff_subsingleton.mp hnt
  exact h.ne_top_left (Subsingleton.elim A ⊤)

/-- Symmetry of `Subgroup.IsCoreFreeFactorization`. -/
theorem Subgroup.IsCoreFreeFactorization.symm (h : A.IsCoreFreeFactorization B) :
    B.IsCoreFreeFactorization A := ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.2, h.2.2.2.1⟩

/-- Commutativity equivalence for `Subgroup.IsCoreFreeFactorization`. -/
theorem Subgroup.isCoreFreeFactorization_comm :
    A.IsCoreFreeFactorization B ↔ B.IsCoreFreeFactorization A :=
  ⟨Subgroup.IsCoreFreeFactorization.symm, Subgroup.IsCoreFreeFactorization.symm⟩

/-- `⊤` cannot be the left factor of a core-free factorization. -/
theorem Subgroup.not_isCoreFreeFactorization_top_left (B : Subgroup G) :
    ¬ (⊤ : Subgroup G).IsCoreFreeFactorization B := fun h ↦ h.ne_top_left rfl

/-- `⊤` cannot be the right factor of a core-free factorization. -/
theorem Subgroup.not_isCoreFreeFactorization_top_right (A : Subgroup G) :
    ¬ A.IsCoreFreeFactorization ⊤ := fun h ↦ h.ne_top_right rfl

/-- `⊥` cannot be the left factor of a core-free factorization. -/
theorem Subgroup.not_isCoreFreeFactorization_bot_left (B : Subgroup G) :
    ¬ (⊥ : Subgroup G).IsCoreFreeFactorization B := fun h ↦
  h.ne_top_right (Subgroup.isFactorization_bot_left.mp h.isFactorization)

/-- `⊥` cannot be the right factor of a core-free factorization. -/
theorem Subgroup.not_isCoreFreeFactorization_bot_right (A : Subgroup G) :
    ¬ A.IsCoreFreeFactorization ⊥ := fun h ↦
  h.ne_top_left (Subgroup.isFactorization_bot_right.mp h.isFactorization)

private lemma normalCore_map_mulEquiv (e : G ≃* G') (H : Subgroup G) :
    (H.map e.toMonoidHom).normalCore = H.normalCore.map e.toMonoidHom := by
  refine le_antisymm ?_ ?_
  · have : ((H.map e.toMonoidHom).normalCore.comap e.toMonoidHom).Normal :=
      (H.map e.toMonoidHom).normalCore_normal.comap e.toMonoidHom
    have hle : (H.map e.toMonoidHom).normalCore.comap e.toMonoidHom ≤ H := by
      have h0 := Subgroup.comap_mono (f := e.toMonoidHom) (H.map e.toMonoidHom).normalCore_le
      rwa [Subgroup.comap_map_eq_self_of_injective (f := e.toMonoidHom) e.injective H] at h0
    calc (H.map e.toMonoidHom).normalCore
        = ((H.map e.toMonoidHom).normalCore.comap e.toMonoidHom).map e.toMonoidHom :=
          (Subgroup.map_comap_eq_self_of_surjective e.surjective _).symm
      _ ≤ H.normalCore.map e.toMonoidHom :=
          Subgroup.map_mono (Subgroup.normal_le_normalCore.mpr hle)
  · have : (H.normalCore.map e.toMonoidHom).Normal := e.normal_map_iff.mpr H.normalCore_normal
    exact Subgroup.normal_le_normalCore.mpr (Subgroup.map_mono H.normalCore_le)

/-- Transport of a core-free factorization along a group isomorphism `e : G ≃* G'`. -/
theorem Subgroup.IsCoreFreeFactorization.map_mulEquiv (h : A.IsCoreFreeFactorization B)
    (e : G ≃* G') : (A.map e.toMonoidHom).IsCoreFreeFactorization (B.map e.toMonoidHom) :=
  ⟨(Subgroup.isFactorization_map_mulEquiv_iff e).mpr h.1,
    by rw [normalCore_map_mulEquiv, h.2.1, Subgroup.map_bot],
    by rw [normalCore_map_mulEquiv, h.2.2.1, Subgroup.map_bot],
    ((map_mulEquiv_lt_top_iff e A).mpr h.lt_top_left).ne,
    ((map_mulEquiv_lt_top_iff e B).mpr h.lt_top_right).ne⟩

/-- Isomorphism invariance of `Subgroup.IsCoreFreeFactorization`. -/
theorem MulEquiv.isCoreFreeFactorization_map_iff (e : G ≃* G') :
    (A.map e.toMonoidHom).IsCoreFreeFactorization (B.map e.toMonoidHom) ↔
      A.IsCoreFreeFactorization B := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_mulEquiv e⟩
  have hsymm := h.map_mulEquiv e.symm
  have hA : (A.map e.toMonoidHom).map e.symm.toMonoidHom = A := by ext x; simp
  have hB : (B.map e.toMonoidHom).map e.symm.toMonoidHom = B := by ext x; simp
  rwa [hA, hB] at hsymm

/-- In an almost simple group with socle $S$, $H$ is core-free iff $S \not\le H$. -/
theorem Subgroup.IsAlmostSimpleSocle.normalCore_eq_bot_iff_not_le {S : Subgroup G}
    (hS : S.IsAlmostSimpleSocle) (H : Subgroup G) : H.normalCore = ⊥ ↔ ¬ S ≤ H := by
  have := hS.normal
  refine ⟨fun hc hSH ↦ hS.isMinimalNormal.ne_bot
      (le_bot_iff.mp (hc ▸ Subgroup.normal_le_normalCore.mpr hSH)), fun hnot ↦ ?_⟩
  by_contra hne; exact hnot ((hS.le_of_normal_of_ne_bot hne).trans H.normalCore_le)

/-- In an almost simple group with socle $S$, `A.IsCoreFreeFactorization B` iff $G = AB$ and
$S \not\le A, B$. -/
theorem Subgroup.IsAlmostSimpleSocle.isCoreFreeFactorization_iff {S : Subgroup G}
    (hS : S.IsAlmostSimpleSocle) :
    A.IsCoreFreeFactorization B ↔ A.IsFactorization B ∧ ¬ S ≤ A ∧ ¬ S ≤ B := by
  rw [Subgroup.isCoreFreeFactorization_iff, hS.normalCore_eq_bot_iff_not_le A,
    hS.normalCore_eq_bot_iff_not_le B]
  exact ⟨fun ⟨h1, h2, h3, _, _⟩ ↦ ⟨h1, h2, h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3, fun h ↦ h2 (h ▸ le_top), fun h ↦ h3 (h ▸ le_top)⟩⟩

/-- In a simple group, a core-free factorization reduces to a proper factorization
$G = AB$ ($A, B \ne \top$). -/
theorem Subgroup.isCoreFreeFactorization_iff_of_isSimpleGroup [IsSimpleGroup G] :
    A.IsCoreFreeFactorization B ↔ A.IsFactorization B ∧ A ≠ ⊤ ∧ B ≠ ⊤ := by
  rw [Subgroup.isCoreFreeFactorization_iff]
  refine ⟨fun ⟨h1, _, _, h4, h5⟩ ↦ ⟨h1, h4, h5⟩, fun ⟨h1, h4, h5⟩ ↦ ⟨h1, ?_, ?_, h4, h5⟩⟩
  · exact A.normalCore_normal.eq_bot_or_eq_top.resolve_right fun htop ↦
      h4 (top_le_iff.mp (htop ▸ A.normalCore_le))
  · exact B.normalCore_normal.eq_bot_or_eq_top.resolve_right fun htop ↦
      h5 (top_le_iff.mp (htop ▸ B.normalCore_le))

/-! #### Uniform permutation-group & prime-index factorization helpers -/

section PermRotationFactorization

/-- A finite simple group acting transitively on `Fin n` with prime $n$ and a cyclic subgroup
of order $n$ (with $n^2 \nmid |G|$ and $n < |G|$) admits a core-free point-stabilizer
factorization $G = G_{x_0} \cdot \langle g \rangle$. -/
theorem Subgroup.isCoreFreeFactorization_stabilizer_zpowers_of_prime_index
    [Finite G] [IsSimpleGroup G] {n : ℕ} [MulAction G (Fin n)]
    [MulAction.IsPretransitive G (Fin n)] (g : G) (x₀ : Fin n) (hn : n.Prime)
    (hord : orderOf g = n) (hndvd : ¬ n * n ∣ Nat.card G) (hgt : n < Nat.card G) :
    (MulAction.stabilizer G x₀).IsCoreFreeFactorization (Subgroup.zpowers g) := by
  let A := MulAction.stabilizer G x₀; let B := Subgroup.zpowers g
  have hA_idx : A.index = n := by
    rw [Subgroup.index_eq_card]
    change Nat.card (G ⧸ MulAction.stabilizer G x₀) = n
    rw [← Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G x₀),
      MulAction.orbit_eq_univ G x₀, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_fin]
  have hA_mul : Nat.card ↥A * n = Nat.card G := hA_idx ▸ Subgroup.card_mul_index A
  have hB_card : Nat.card ↥B = n := by rw [Nat.card_zpowers, hord]
  have hA_ndvd : ¬ n ∣ Nat.card ↥A := fun ⟨k, hk⟩ ↦ hndvd ⟨k, by rw [← hA_mul, hk]; ring⟩
  have hinf : A ⊓ B = ⊥ := by
    rcases hn.eq_one_or_self_of_dvd _ (hB_card ▸ Subgroup.card_dvd_of_le inf_le_right) with h1 | h
    · exact (Subgroup.card_eq_one (H := A ⊓ B)).mp h1
    · exact (hA_ndvd (h ▸ Subgroup.card_dvd_of_le inf_le_left)).elim
  have hfact : A.IsFactorization B := by
    have hinj := Subgroup.mul_injective_of_disjoint (disjoint_iff.mpr hinf)
    obtain ⟨e⟩ := Finite.card_eq.mp (by rw [Nat.card_prod, hB_card, hA_mul] :
      Nat.card (A × B) = Nat.card G)
    have hsurj := Finite.injective_iff_surjective.mp (e.symm.injective.comp hinj)
    rw [Subgroup.isFactorization_iff_exists_mul_eq]
    intro x; obtain ⟨⟨a, b⟩, hab⟩ := hsurj (e.symm x)
    exact ⟨a.val, a.property, b.val, b.property, e.symm.injective hab⟩
  change A.IsCoreFreeFactorization B
  exact Subgroup.isCoreFreeFactorization_iff_of_isSimpleGroup.mpr ⟨hfact,
    fun h ↦ hn.ne_one (by rw [← hA_idx, h, Subgroup.index_top]),
    fun h ↦ by rw [h, Subgroup.card_top] at hB_card; omega⟩

/-- For $n \ge 2$, the cyclic rotation group $\langle \mathrm{finRotate}\, n \rangle$ acts
transitively on `Fin n`. -/
theorem Equiv.Perm.isPretransitive_zpowers_finRotate {n : ℕ} (hn : 2 ≤ n) :
    MulAction.IsPretransitive (Subgroup.zpowers (finRotate n)) (Fin n) := by
  have hcyc := isCycle_finRotate_of_le hn
  have hsupp := supportFinset_finRotate_of_le hn
  refine ⟨fun x y ↦ ?_⟩
  have hx : finRotate n x ≠ x := mem_supportFinset_iff.mp (hsupp.symm ▸ Finset.mem_univ x)
  have hy : finRotate n y ≠ y := mem_supportFinset_iff.mp (hsupp.symm ▸ Finset.mem_univ y)
  obtain ⟨k, hk⟩ := hcyc.sameCycle hx hy
  exact ⟨⟨(finRotate n) ^ k, Subgroup.zpow_mem_zpowers (finRotate n) k⟩, hk⟩

private lemma isFactorization_stabilizer_zpowers_finRotate {n : ℕ} (hn : 2 ≤ n) :
    (MulAction.stabilizer (Equiv.Perm (Fin n)) (⟨0, by omega⟩ : Fin n)).IsFactorization
      (Subgroup.zpowers (finRotate n)) := by
  rw [Subgroup.isFactorization_comm, Subgroup.isFactorization_iff_exists_mul_eq]
  intro σ
  obtain ⟨⟨b, hb⟩, hby⟩ := (Equiv.Perm.isPretransitive_zpowers_finRotate hn).exists_smul_eq
    (⟨0, by omega⟩ : Fin n) (σ ⟨0, by omega⟩)
  refine ⟨b, hb, b⁻¹ * σ, ?_, mul_inv_cancel_left b σ⟩
  change (b⁻¹ * σ) ⟨0, by omega⟩ = ⟨0, by omega⟩
  rw [Equiv.Perm.mul_apply, ← hby]; exact b.symm_apply_apply _

private lemma orderOf_finRotate_eq {n : ℕ} (hn : 2 ≤ n) : orderOf (finRotate n) = n := by
  rw [(isCycle_finRotate_of_le hn).orderOf, supportFinset_finRotate_of_le hn, Finset.card_univ,
    Fintype.card_fin]

/-- For $n \ge 2$, the cyclic subgroup generated by `finRotate n` has cardinality $n$. -/
theorem Equiv.Perm.card_zpowers_finRotate {n : ℕ} (hn : 2 ≤ n) :
    Nat.card ↥(Subgroup.zpowers (finRotate n)) = n := by
  rw [Nat.card_zpowers, orderOf_finRotate_eq hn]

private lemma card_alternatingGroup_fin_gt {n : ℕ} (hn : 5 ≤ n) :
    n < Nat.card (alternatingGroup (Fin n)) := by
  have h2n : 2 * n < n.factorial := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [Nat.factorial_succ]; nlinarith
  have : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, Fin.ne_of_val_ne Nat.zero_ne_one⟩⟩
  have hmul : 2 * Nat.card (alternatingGroup (Fin n)) = n.factorial := by
    have := Subgroup.card_mul_index (alternatingGroup (Fin n))
    rw [alternatingGroup.index_eq_two, mul_comm, Nat.card_perm, Nat.card_fin] at this; exact this
  omega

/-- For $n \ge 5$, $\mathrm{Sym}(n) = \mathrm{Stab}(0) \cdot \langle \mathrm{finRotate}\, n \rangle$
is a core-free factorization. -/
theorem Equiv.Perm.isCoreFreeFactorization_stabilizer_zpowers_finRotate {n : ℕ} (hn : 5 ≤ n) :
    (MulAction.stabilizer (Equiv.Perm (Fin n)) (⟨0, by omega⟩ : Fin n)).IsCoreFreeFactorization
      (Subgroup.zpowers (finRotate n)) := by
  have hcard : 5 ≤ Nat.card (Fin n) := by rw [Nat.card_fin]; exact hn
  have hnot_stab : ¬ alternatingGroup (Fin n) ≤
      MulAction.stabilizer (Equiv.Perm (Fin n)) (⟨0, by omega⟩ : Fin n) := by
    intro hle
    let f0 : Fin n := ⟨0, by omega⟩
    let f1 : Fin n := ⟨1, by omega⟩; let f2 : Fin n := ⟨2, by omega⟩
    have h01 : f0 ≠ f1 := Fin.ne_of_val_ne Nat.zero_ne_one
    have h02 : f0 ≠ f2 := Fin.ne_of_val_ne (show (0 : ℕ) ≠ 2 by decide)
    have h12 : f1 ≠ f2 := Fin.ne_of_val_ne (show (1 : ℕ) ≠ 2 by decide)
    let c : Equiv.Perm (Fin n) := Equiv.swap f0 f1 * Equiv.swap f1 f2
    have hcA : c ∈ alternatingGroup (Fin n) := by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul,
        Equiv.Perm.sign_swap h01, Equiv.Perm.sign_swap h12]; decide
    have hfix : c f0 = f0 := hle hcA
    have h0 : c f0 = f1 := by
      simp only [c, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h01 h02,
        Equiv.swap_apply_left]
    exact h01 (hfix.symm.trans h0)
  have hnot_rot : ¬ alternatingGroup (Fin n) ≤ Subgroup.zpowers (finRotate n) := fun hle ↦ by
    have hle_card := Subgroup.card_le_of_le hle
    rw [Equiv.Perm.card_zpowers_finRotate (by omega)] at hle_card
    exact absurd hle_card (not_le_of_gt (card_alternatingGroup_fin_gt hn))
  have hcore (H : Subgroup (Equiv.Perm (Fin n))) (hnot : ¬ alternatingGroup (Fin n) ≤ H) :
      H.normalCore = ⊥ := by
    by_contra hne
    exact hnot ((Equiv.Perm.alternatingGroup_le_of_normal hcard
      ((Subgroup.nontrivial_iff_ne_bot _).mpr hne)).trans H.normalCore_le)
  exact ⟨isFactorization_stabilizer_zpowers_finRotate (by omega), hcore _ hnot_stab,
    hcore _ hnot_rot, fun h ↦ hnot_stab (h ▸ le_top), fun h ↦ hnot_rot (h ▸ le_top)⟩

private lemma finRotate_mem_alternatingGroup_of_odd {n : ℕ} (hodd : Odd n) :
    finRotate n ∈ alternatingGroup (Fin n) := by
  rw [Equiv.Perm.mem_alternatingGroup, sign_finRotate]; obtain ⟨k, rfl⟩ := hodd; simp [pow_mul]

private lemma isSolvable_stabilizer_perm_fin_five :
    Group.IsSolvable ↥(MulAction.stabilizer (Equiv.Perm (Fin 5)) (0 : Fin 5)) := by
  let eFin : {x : Fin 5 // x ≠ 0} ≃ Fin 4 :=
    { toFun := fun x ↦ ⟨x.val.val - 1, by have := x.val.isLt; have := x.property; omega⟩
      invFun := fun y ↦ ⟨⟨y.val + 1, by omega⟩, Fin.ne_of_val_ne (show y.val + 1 ≠ 0 by omega)⟩
      left_inv := fun ⟨⟨k, hk⟩, hne⟩ ↦ Subtype.ext (Fin.ext (by
        dsimp; have : k ≠ 0 := fun h0 ↦ hne (Fin.ext h0); omega))
      right_inv := fun ⟨k, hk⟩ ↦ Fin.ext (by dsimp) }
  let e : Equiv.Perm {x : Fin 5 // x ≠ 0} ≃* Equiv.Perm (Fin 4) :=
    MulEquiv.mk (Equiv.permCongr eFin) (fun _ _ ↦ Equiv.permCongr_mul _ _ _)
  let φ : ↥(MulAction.stabilizer (Equiv.Perm (Fin 5)) (0 : Fin 5)) →*
      Equiv.Perm {x : Fin 5 // x ≠ 0} :=
    { toFun := fun ⟨σ, hσ⟩ ↦
        have hσ' : σ 0 = 0 := hσ
        { toFun := fun ⟨x, hx⟩ ↦ ⟨σ x, fun h0 ↦ hx (σ.injective (h0.trans hσ'.symm))⟩
          invFun := fun ⟨x, hx⟩ ↦ ⟨σ.symm x, fun h0 ↦ hx (by
            have := congrArg σ h0; rwa [σ.apply_symm_apply, hσ'] at this)⟩
          left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (σ.symm_apply_apply x)
          right_inv := fun ⟨x, _⟩ ↦ Subtype.ext (σ.apply_symm_apply x) }
      map_one' := by ext ⟨x, _⟩; rfl
      map_mul' := fun _ _ ↦ by ext ⟨x, _⟩; rfl }
  have hφ_inj : Function.Injective φ := fun ⟨σ, hσ⟩ ⟨τ, hτ⟩ h ↦ Subtype.ext <| Equiv.ext fun x ↦ by
    by_cases hx : x = 0
    · subst hx; exact hσ.trans hτ.symm
    · exact congrArg Subtype.val (Equiv.congr_fun h ⟨x, hx⟩)
  have : Group.IsSolvable (Equiv.Perm (Fin 4)) := Equiv.Perm.isSolvable (by simp)
  exact Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom.comp φ)
    (e.injective.comp hφ_inj)

/-- The alternating group $A_5$ has cardinality $60$. -/
theorem Equiv.Perm.natCard_alternatingGroup_fin_five :
    Nat.card (alternatingGroup (Fin 5)) = 60 := by
  have hmul := Subgroup.card_mul_index (alternatingGroup (Fin 5))
  rw [alternatingGroup.index_eq_two, Nat.card_perm, Nat.card_fin] at hmul
  have h5 : (5 : ℕ).factorial = 120 := by decide
  rw [h5] at hmul; omega

/-- The alternating group $A_5$ acts transitively on `Fin 5`. -/
theorem Equiv.Perm.isPretransitive_alternatingGroup_fin_five :
    MulAction.IsPretransitive (alternatingGroup (Fin 5)) (Fin 5) := by
  have hrot : Subgroup.zpowers (finRotate 5) ≤ alternatingGroup (Fin 5) :=
    Subgroup.zpowers_le_of_mem (finRotate_mem_alternatingGroup_of_odd ⟨2, rfl⟩)
  exact ⟨fun x y ↦ let ⟨⟨b, hb⟩, hby⟩ :=
    (Equiv.Perm.isPretransitive_zpowers_finRotate (n := 5) (by decide)).exists_smul_eq x y
    ⟨⟨b, hrot hb⟩, hby⟩⟩

/-- Positive witness: $\mathrm{Sym}(5) = S_4 \cdot C_5$ with both factors solvable. -/
theorem Subgroup.isCoreFreeFactorization_perm_fin_five_witness :
    let A := MulAction.stabilizer (Equiv.Perm (Fin 5)) (0 : Fin 5)
    let B := Subgroup.zpowers (finRotate 5)
    A.IsCoreFreeFactorization B ∧ Group.IsSolvable A ∧ Group.IsSolvable B :=
  ⟨Equiv.Perm.isCoreFreeFactorization_stabilizer_zpowers_finRotate le_rfl,
    isSolvable_stabilizer_perm_fin_five, inferInstance⟩

/-- Positive witness: $A_5 = A_4 \cdot C_5$ with both factors solvable. -/
theorem Subgroup.isCoreFreeFactorization_alternatingGroup_fin_five_witness :
    let A := (MulAction.stabilizer (Equiv.Perm (Fin 5)) (0 : Fin 5)).subgroupOf
      (alternatingGroup (Fin 5))
    let B := (Subgroup.zpowers (finRotate 5)).subgroupOf (alternatingGroup (Fin 5))
    A.IsCoreFreeFactorization B ∧ Group.IsSolvable A ∧ Group.IsSolvable B := by
  intro A B
  have hrot_mem := finRotate_mem_alternatingGroup_of_odd (n := 5) ⟨2, rfl⟩
  have hrot_le : Subgroup.zpowers (finRotate 5) ≤ alternatingGroup (Fin 5) :=
    Subgroup.zpowers_le_of_mem hrot_mem
  have := Equiv.Perm.isPretransitive_alternatingGroup_fin_five
  let g : alternatingGroup (Fin 5) := ⟨finRotate 5, hrot_mem⟩
  have hA_eq : A = MulAction.stabilizer (alternatingGroup (Fin 5)) (0 : Fin 5) := by
    ext ⟨_, _⟩; rfl
  have hB_eq : B = Subgroup.zpowers g := by
    ext ⟨σ, hσ⟩
    simp only [B, Subgroup.mem_subgroupOf, Subgroup.mem_zpowers_iff, Subtype.ext_iff, g,
      Subgroup.coe_zpow]
  have hcf : A.IsCoreFreeFactorization B := by
    rw [hA_eq, hB_eq]
    exact Subgroup.isCoreFreeFactorization_stabilizer_zpowers_of_prime_index g (0 : Fin 5)
      (by decide)
      (by rw [Subgroup.orderOf_mk, orderOf_finRotate_eq (by decide)])
      (by rw [Equiv.Perm.natCard_alternatingGroup_fin_five]; decide)
      (by rw [Equiv.Perm.natCard_alternatingGroup_fin_five]; decide)
  have hA_solv : Group.IsSolvable A := by
    have := isSolvable_stabilizer_perm_fin_five
    let ι : ↥A →* ↥(MulAction.stabilizer (Equiv.Perm (Fin 5)) (0 : Fin 5)) :=
      { toFun := fun x ↦ ⟨x.val.val, x.property⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    exact Group.isSolvable_of_isSolvable_injective (f := ι) fun x y h ↦
      Subtype.ext (Subtype.ext (congrArg
        (fun z : ↥(MulAction.stabilizer (Equiv.Perm (Fin 5)) (0 : Fin 5)) ↦ z.val) h))
  exact ⟨hcf, hA_solv, (Subgroup.subgroupOfEquivOfLe hrot_le).isSolvable_congr.mpr inferInstance⟩

/-- Negative witness: $A_5 \cdot \langle (0\,1) \rangle = \mathrm{Sym}(5)$ is proper but not
core-free since $A_5 \trianglelefteq \mathrm{Sym}(5)$. -/
theorem Subgroup.not_isCoreFreeFactorization_alternating_swap_fin_five :
    let A := alternatingGroup (Fin 5)
    let B := Subgroup.zpowers (Equiv.swap (0 : Fin 5) 1)
    A.IsFactorization B ∧ A ≠ ⊤ ∧ B ≠ ⊤ ∧ ¬ A.IsCoreFreeFactorization B := by
  intro A B
  have hswap_not : Equiv.swap (0 : Fin 5) 1 ∉ A := by
    rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap (by decide)]; decide
  have hfact : A.IsFactorization B := by
    rw [Subgroup.isFactorization_iff_exists_mul_eq]; intro σ
    by_cases hσ : σ ∈ A
    · exact ⟨σ, hσ, 1, B.one_mem, mul_one σ⟩
    · refine ⟨σ * Equiv.swap 0 1, ?_, Equiv.swap 0 1, Subgroup.mem_zpowers _,
        by rw [mul_assoc, Equiv.swap_mul_self, mul_one]⟩
      rw [Equiv.Perm.mem_alternatingGroup] at hσ ⊢
      rw [map_mul, Equiv.Perm.sign_swap (by decide)]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
      · exact (hσ h1).elim
      · rw [hm1]; decide
  refine ⟨hfact, fun htop ↦ hswap_not (htop ▸ Subgroup.mem_top _), fun htop ↦ ?_, fun hcf ↦ ?_⟩
  · have hcard : Nat.card ↥B = 2 := by
      rw [Nat.card_zpowers,
        orderOf_eq_prime (p := 2) (hp := ⟨Nat.prime_two⟩) (by decide) (by decide)]
    rw [htop, Subgroup.card_top, Nat.card_perm, Nat.card_fin] at hcard
    have h5 : (5 : ℕ).factorial = 120 := by decide
    omega
  · have hbot := hcf.normalCore_left
    rw [Subgroup.normal_iff_normalCore_eq_self.mp inferInstance] at hbot
    exact Subgroup.isAlmostSimpleSocle_alternatingGroup_fin_five.isMinimalNormal.ne_bot hbot

end PermRotationFactorization
end CoreFreeFactorization
