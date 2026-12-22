module

public import PaperLib.GroupTheory.Thompson.ArityPrefixSubst
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Finite-Order Elements, Cyclic Rotations, and Non-Embeddability of $T_2$ into $T_n$

This module develops the torsion and finite-order theory for the generalized Thompson groups
$F_n \le T_n \le V_n$ acting on the $n$-ary Cantor space `ℕ → ι` over a finite linearly ordered
discrete alphabet `ι`:

1. **Tree-permutation monoid embedding and cyclic shifts** (`ThompsonGroupVn.treePerm`,
   `ThompsonGroupVn.cyclicPerm`): the monoid homomorphism
   `Equiv.Perm (Fin T.numLeaves) →* ThompsonGroupVn ι`, injectivity and `orderOf` preservation for
   nontrivial `ι`, membership criteria in `thompsonTn ι` and `thompsonFn ι`, and cyclic shifts
   `cyclicPerm` with explicit powers, order, and divisibility `orderOf σ ∣ m` for
   `ThompsonGroupV.IsCyclicEquiv σ`.
2. **Characterization of finite-order elements in $V_n$, $T_n$, and $F_n$**
   (`ThompsonGroupVn.isOfFinOrder_iff_exists_treePerm`,
   `ThompsonGroupVn.isOfFinOrder_iff_exists_sameTreePair_of_mem_thompsonTn`,
   `ThompsonGroupVn.eq_one_of_mem_thompsonFn_of_isOfFinOrder`,
   `ThompsonGroupVn.orderOf_dvd_numLeaves_of_mem_thompsonTn`,
   `ThompsonGroupVn.orderOf_dvd_numInternal_mul_sub_add_one`): every finite-order element of
   `ThompsonGroupVn ι` (for `2 ≤ Fintype.card ι`) is realized as `treePerm T σ` on an invariant
   tree partition `T : ArityTree ι`, forcing `thompsonFn ι` to be torsion-free and constraining
   torsion orders in `thompsonTn ι` to divide `l * (Fintype.card ι - 1) + 1`.
3. **Canonical right-vine cyclic families and non-embeddability $T_2 \not\hookrightarrow T_n$**
   (`ThompsonGroupVn.allRightCyclic`, `ThompsonGroupVn.allRightCyclicLeft`,
   `ThompsonGroupVn.no_injective_hom_thompsonTn_finTwo_of_three_le_card`,
   `ThompsonGroupVn.no_injective_hom_thompsonTn_finTwo`,
   `ThompsonGroupVn.no_injective_hom_thompsonT`): right- and left-shift cyclic elements of exact
   order `k * (Fintype.card ι - 1) + 1`, proving that no injective homomorphism exists from
   `thompsonTn (Fin 2)` (or `ThompsonGroupV.thompsonT`) into `thompsonTn ι` when
   `3 ≤ Fintype.card ι`.

## References

* Xiaobing Sheng, *Quasi-isometric embeddings from the generalised Thompson's group $T_n$ to
  $T$*, arXiv:1803.00866 (2018) (source licensed under CC BY 4.0).
-/

public section

open Set Function Topology
open PaperLib (ArityTree)
open PaperLib.ArityTree
open scoped Finset

namespace ThompsonGroupVn

/-! ### 1. Tree-permutation monoid embedding and cyclic shifts -/

section TreePerm

variable {ι : Type*} [LinearOrder ι] [Fintype ι] [Nonempty ι]
  [TopologicalSpace ι] [DiscreteTopology ι]

/-- Monoid homomorphism `Equiv.Perm (Fin T.numLeaves) →* ThompsonGroupVn ι` embedding leaf
permutations of `T` into `ThompsonGroupVn ι` via `σ ↦ mkTreePair T T σ`. -/
def treePerm (T : ArityTree ι) : Equiv.Perm (Fin T.numLeaves) →* ThompsonGroupVn ι where
  toFun σ := mkTreePair T T σ
  map_one' := mkTreePair_refl T
  map_mul' τ σ := (mkTreePair_mul_same T T T σ τ).symm

/-- Definitional expansion of `ThompsonGroupVn.treePerm`. -/
theorem treePerm_def (T : ArityTree ι) (σ : Equiv.Perm (Fin T.numLeaves)) :
    treePerm T σ = mkTreePair T T σ := by rfl

/-- Pointwise evaluation formula for `ThompsonGroupVn.treePerm`. -/
theorem treePerm_apply (T : ArityTree ι) (σ : Equiv.Perm (Fin T.numLeaves)) :
    treePerm T σ = mkTreePair T T σ := by rfl

/-- Action of `treePerm T σ` on a sequence prefixed by `T.leafAddr i`. -/
@[simp, grind =] theorem treePerm_smul_prependWord (T : ArityTree ι)
    (σ : Equiv.Perm (Fin T.numLeaves)) (i : Fin T.numLeaves) (w : ℕ → ι) :
    treePerm T σ • PiNat.prependWord (T.leafAddr i) w =
      PiNat.prependWord (T.leafAddr (σ i)) w :=
  mkTreePair_smul_prependWord T T σ i w

/-- Every symmetric tree permutation `treePerm T σ` has finite order in `ThompsonGroupVn ι`. -/
theorem isOfFinOrder_treePerm (T : ArityTree ι) (σ : Equiv.Perm (Fin T.numLeaves)) :
    IsOfFinOrder (treePerm T σ) :=
  (treePerm T).isOfFinOrder (isOfFinOrder_of_finite σ)

section NontrivialTreePerm

variable [Nontrivial ι]

/-- For nontrivial `ι` and every tree `T : ArityTree ι`, `treePerm T` is injective. -/
theorem treePerm_injective (T : ArityTree ι) : Function.Injective (treePerm T) :=
  fun _ _ h ↦ mkTreePair_inj_right.mp h

/-- Injectivity equivalence for `ThompsonGroupVn.treePerm`. -/
@[simp, grind =] theorem treePerm_inj {T : ArityTree ι}
    {σ τ : Equiv.Perm (Fin T.numLeaves)} : treePerm T σ = treePerm T τ ↔ σ = τ :=
  (treePerm_injective T).eq_iff

/-- `treePerm T` preserves element orders for nontrivial `ι`. -/
@[simp] theorem orderOf_treePerm (T : ArityTree ι) (σ : Equiv.Perm (Fin T.numLeaves)) :
    orderOf (treePerm T σ) = orderOf σ :=
  orderOf_injective (treePerm T) (treePerm_injective T) σ

/-- A symmetric tree permutation `treePerm T σ` lies in `thompsonTn ι` iff `σ` is a cyclic
shift (`ThompsonGroupV.IsCyclicEquiv`). -/
@[simp] theorem treePerm_mem_thompsonTn_iff {T : ArityTree ι}
    {σ : Equiv.Perm (Fin T.numLeaves)} :
    treePerm T σ ∈ thompsonTn ι ↔
      ThompsonGroupV.IsCyclicEquiv (σ : Fin T.numLeaves ≃ Fin T.numLeaves) :=
  mkTreePair_mem_thompsonTn_iff

/-- A symmetric tree permutation `treePerm T σ` lies in `thompsonFn ι` iff `σ = 1`. -/
@[simp] theorem treePerm_mem_thompsonFn_iff {T : ArityTree ι}
    {σ : Equiv.Perm (Fin T.numLeaves)} : treePerm T σ ∈ thompsonFn ι ↔ σ = 1 :=
  mkTreePair_mem_thompsonFn_iff.trans ThompsonGroupV.isOrderEquiv_iff_eq_refl

end NontrivialTreePerm

end TreePerm

section CyclicPerm

/-- Canonical cyclic shift permutation on `Fin m` (`0 < m`) sending `i ↦ (i + 1) % m`. -/
def cyclicPerm {m : ℕ} (hm : 0 < m) : Equiv.Perm (Fin m) where
  toFun i := ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩
  invFun j := ⟨(j.val + (m - 1)) % m, Nat.mod_lt _ hm⟩
  left_inv i := Fin.ext (by
    dsimp only; rw [Nat.mod_add_mod, show i.val + 1 + (m - 1) = i.val + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])
  right_inv j := Fin.ext (by
    dsimp only; rw [Nat.mod_add_mod, show j.val + (m - 1) + 1 = j.val + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt])

/-- Definitional expansion of `ThompsonGroupVn.cyclicPerm`. -/
theorem cyclicPerm_def {m : ℕ} (hm : 0 < m) :
    (cyclicPerm hm : Fin m → Fin m) = fun i ↦ ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩ := by rfl

/-- Pointwise evaluation formula for `ThompsonGroupVn.cyclicPerm`. -/
@[simp] theorem cyclicPerm_apply {m : ℕ} (hm : 0 < m) (i : Fin m) :
    cyclicPerm hm i = ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩ := by rfl

/-- Pointwise evaluation formula for `(cyclicPerm hm).symm`. -/
@[simp] theorem cyclicPerm_symm_apply {m : ℕ} (hm : 0 < m) (i : Fin m) :
    (cyclicPerm hm).symm i = ⟨(i.val + (m - 1)) % m, Nat.mod_lt _ hm⟩ := by rfl

/-- Pointwise evaluation formula for `(cyclicPerm hm)⁻¹`. -/
theorem cyclicPerm_inv_apply {m : ℕ} (hm : 0 < m) (i : Fin m) :
    (cyclicPerm hm)⁻¹ i = ⟨(i.val + (m - 1)) % m, Nat.mod_lt _ hm⟩ := by rfl

/-- Explicit power formula `(cyclicPerm hm ^ k) i = (i + k) % m`. -/
@[simp] theorem cyclicPerm_pow_apply {m : ℕ} (hm : 0 < m) (k : ℕ) (i : Fin m) :
    (cyclicPerm hm ^ k) i = ⟨(i.val + k) % m, Nat.mod_lt _ hm⟩ := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, cyclicPerm_apply]
    exact Fin.ext (by dsimp only; rw [Nat.mod_add_mod, add_assoc])

/-- The canonical cyclic shift `cyclicPerm hm` on `Fin m` has exact order `m`. -/
@[simp] theorem orderOf_cyclicPerm {m : ℕ} (hm : 0 < m) : orderOf (cyclicPerm hm) = m := by
  refine (orderOf_eq_iff hm).mpr ⟨Equiv.ext fun i ↦ Fin.ext ?_, fun k hkm hkpos hpow ↦ ?_⟩
  · rw [cyclicPerm_pow_apply]; simpa [Nat.add_mod_right] using Nat.mod_eq_of_lt i.isLt
  · have h0 := congrArg Fin.val (DFunLike.congr_fun hpow ⟨0, hm⟩)
    rw [cyclicPerm_pow_apply] at h0
    simp only [Nat.zero_add, Nat.mod_eq_of_lt hkm, Equiv.Perm.coe_one, id_eq] at h0
    omega

/-- `cyclicPerm hm` is a cyclic-shift bijection (`ThompsonGroupV.IsCyclicEquiv`). -/
@[simp] theorem isCyclicEquiv_cyclicPerm {m : ℕ} (hm : 0 < m) :
    ThompsonGroupV.IsCyclicEquiv (cyclicPerm hm : Fin m ≃ Fin m) :=
  ThompsonGroupV.isCyclicEquiv_iff.mpr ⟨1, fun _ ↦ rfl⟩

/-- A permutation `σ : Equiv.Perm (Fin m)` (`0 < m`) is a cyclic shift iff it is a power of
`cyclicPerm hm`. -/
theorem isCyclicEquiv_iff_exists_pow_cyclicPerm {m : ℕ} (hm : 0 < m)
    (σ : Equiv.Perm (Fin m)) :
    ThompsonGroupV.IsCyclicEquiv (σ : Fin m ≃ Fin m) ↔ ∃ k : ℕ, σ = cyclicPerm hm ^ k := by
  rw [ThompsonGroupV.isCyclicEquiv_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, Equiv.ext fun i ↦ Fin.ext (by rw [hk i, cyclicPerm_pow_apply])⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, fun i ↦ by rw [cyclicPerm_pow_apply]⟩

/-- Every cyclic-shift permutation `σ` of `Fin m` has order dividing `m`. -/
theorem orderOf_dvd_of_isCyclicEquiv {m : ℕ} {σ : Equiv.Perm (Fin m)}
    (hσ : ThompsonGroupV.IsCyclicEquiv (σ : Fin m ≃ Fin m)) : orderOf σ ∣ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact dvd_zero _
  · obtain ⟨k, rfl⟩ := (isCyclicEquiv_iff_exists_pow_cyclicPerm hm σ).mp hσ
    have hm1 : cyclicPerm hm ^ m = 1 := by
      have h := pow_orderOf_eq_one (cyclicPerm hm)
      rwa [orderOf_cyclicPerm hm] at h
    refine orderOf_dvd_iff_pow_eq_one.mpr ?_
    rw [pow_right_comm, hm1, one_pow]

end CyclicPerm

/-! ### 2. Characterization of finite-order elements in $V_n$, $T_n$, and $F_n$ -/

section FiniteOrder

private def treeCones {ι : Type*} [LinearOrder ι] [Fintype ι] (T : ArityTree ι) :
    Set (Set (ℕ → ι)) :=
  {U | ∃ u ∈ T.leaves, PiNat.wordCylinder u = U}

private lemma mem_treeCones_leaf {ι : Type*} [LinearOrder ι] [Fintype ι] :
    treeCones (.leaf : ArityTree ι) = {Set.univ} := by
  ext U; simp [treeCones, eq_comm]

private lemma image_prependWord_wordCylinder {ι : Type*} (u v : List ι) :
    PiNat.prependWord u '' PiNat.wordCylinder v = PiNat.wordCylinder (u ++ v) := by
  rw [← PiNat.range_prependWord, ← PiNat.range_prependWord, ← Set.range_comp]
  exact congrArg Set.range (funext fun x ↦ (PiNat.prependWord_append u v x).symm)

private lemma image_prependWord_inter_wordCylinder {ι : Type*} (a : ι) (u v : List ι) :
    PiNat.prependWord [a] '' (PiNat.wordCylinder u ∩ PiNat.wordCylinder v) =
      PiNat.wordCylinder (a :: u) ∩ PiNat.wordCylinder (a :: v) := by
  rw [Set.image_inter (PiNat.prependWord_injective [a]), image_prependWord_wordCylinder,
    image_prependWord_wordCylinder]; rfl

private lemma mem_treeCones_supTree_iff {ι : Type*} [LinearOrder ι] [Fintype ι] [Nonempty ι]
    (T₁ T₂ : ArityTree ι) (U : Set (ℕ → ι)) :
    U ∈ treeCones (T₁.supTree T₂) ↔
      U.Nonempty ∧ ∃ U₁ ∈ treeCones T₁, ∃ U₂ ∈ treeCones T₂, U = U₁ ∩ U₂ := by
  induction T₁ generalizing T₂ U with
  | leaf =>
    simp only [ArityTree.supTree_leaf_left, mem_treeCones_leaf, Set.mem_singleton_iff,
      exists_eq_left, Set.univ_inter]
    exact ⟨fun ⟨u, hu, hU⟩ ↦ ⟨hU ▸ PiNat.wordCylinder_nonempty u, _, ⟨u, hu, rfl⟩, hU.symm⟩,
      fun ⟨_, _, ⟨u, hu, hU₁⟩, hU₂⟩ ↦ ⟨u, hu, hU₁.trans hU₂.symm⟩⟩
  | node c₁ ih =>
    rcases T₂ with _ | c₂
    · simp only [ArityTree.supTree_leaf_right, mem_treeCones_leaf, Set.mem_singleton_iff,
        exists_eq_left, Set.inter_univ]
      exact ⟨fun ⟨u, hu, hU⟩ ↦ ⟨hU ▸ PiNat.wordCylinder_nonempty u, _, ⟨u, hu, rfl⟩, hU.symm⟩,
        fun ⟨_, _, ⟨u, hu, hU₁⟩, hU₂⟩ ↦ ⟨u, hu, hU₁.trans hU₂.symm⟩⟩
    · constructor
      · rintro ⟨w, hw, rfl⟩
        simp only [ArityTree.supTree_node_node, ArityTree.leaves_node, List.mem_flatMap,
          List.mem_map, ArityTree.mem_orderedAlphabet, true_and] at hw
        obtain ⟨a, w', hw', rfl⟩ := hw
        obtain ⟨_, _, ⟨u₁, hu₁, rfl⟩, _, ⟨u₂, hu₂, rfl⟩, heq⟩ :=
          (ih a (c₂ a) (PiNat.wordCylinder w')).mp ⟨w', hw', rfl⟩
        refine ⟨PiNat.wordCylinder_nonempty _, _, ⟨a :: u₁, by simp [hu₁], rfl⟩,
          _, ⟨a :: u₂, by simp [hu₂], rfl⟩, ?_⟩
        rw [← image_prependWord_inter_wordCylinder, ← heq, image_prependWord_wordCylinder]; rfl
      · rintro ⟨hne, _, ⟨u₁, hu₁, rfl⟩, _, ⟨u₂, hu₂, rfl⟩, rfl⟩
        simp only [ArityTree.leaves_node, List.mem_flatMap, List.mem_map,
          ArityTree.mem_orderedAlphabet, true_and] at hu₁ hu₂
        obtain ⟨a, u₁', hu₁', rfl⟩ := hu₁
        obtain ⟨b, u₂', hu₂', rfl⟩ := hu₂
        obtain rfl : a = b := by
          obtain ⟨x, hx₁, hx₂⟩ := hne
          exact (PiNat.mem_wordCylinder_iff.mp hx₁ 0 (by simp)).symm.trans
            (PiNat.mem_wordCylinder_iff.mp hx₂ 0 (by simp))
        rw [← image_prependWord_inter_wordCylinder] at hne ⊢
        obtain ⟨w', hw', hw'_eq⟩ := (ih a (c₂ a) _).mpr ⟨hne.of_image,
          _, ⟨u₁', hu₁', rfl⟩, _, ⟨u₂', hu₂', rfl⟩, rfl⟩
        refine ⟨a :: w', by simp [hw'], ?_⟩
        rw [← hw'_eq, image_prependWord_wordCylinder]; rfl

private def supTreeList {ι : Type*} : List (ArityTree ι) → ArityTree ι :=
  List.foldr ArityTree.supTree .leaf

private lemma isRefinement_supTreeList {ι : Type*} [LinearOrder ι] [Fintype ι] [Nonempty ι]
    {T : ArityTree ι} {L : List (ArityTree ι)} (hT : T ∈ L) :
    ArityTree.IsRefinement T (supTreeList L) := by
  induction L with
  | nil => simp at hT
  | cons B L ih =>
    rcases List.mem_cons.mp hT with rfl | hT
    · exact ArityTree.isRefinement_supTree_left T (supTreeList L)
    · exact (ih hT).trans (ArityTree.isRefinement_supTree_right B (supTreeList L))

private lemma mem_treeCones_supTreeList_fin {ι : Type*} [LinearOrder ι] [Fintype ι] [Nonempty ι]
    {m : ℕ} (R : Fin m → ArityTree ι) (U : Set (ℕ → ι)) :
    U ∈ treeCones (supTreeList ((List.finRange m).map R)) ↔
      U.Nonempty ∧ ∃ W : Fin m → Set (ℕ → ι), (∀ k, W k ∈ treeCones (R k)) ∧ U = ⋂ k, W k := by
  suffices h : ∀ (l : List (Fin m)) (_hl : l.Nodup),
      U ∈ treeCones (supTreeList (l.map R)) ↔
        U.Nonempty ∧ ∃ W : {k // k ∈ l} → Set (ℕ → ι),
          (∀ k, W k ∈ treeCones (R k.val)) ∧ U = ⋂ k : {k // k ∈ l}, W k by
    rw [h (List.finRange m) (List.nodup_finRange m)]
    refine and_congr_right fun _ ↦ ⟨fun ⟨W, hW, hU⟩ ↦
      ⟨fun k ↦ W ⟨k, List.mem_finRange k⟩, fun k ↦ hW ⟨k, List.mem_finRange k⟩,
        by rw [hU]; ext x; simp⟩,
      fun ⟨W, hW, hU⟩ ↦ ⟨fun k ↦ W k.val, fun k ↦ hW k.val, by rw [hU]; ext x; simp⟩⟩
  intro l hl
  induction l generalizing U with
  | nil =>
    simp only [List.map_nil, supTreeList, List.foldr_nil, mem_treeCones_leaf,
      Set.mem_singleton_iff]
    exact ⟨fun hU ↦ hU ▸ ⟨⟨fun _ ↦ ArityTree.minBranch ι, Set.mem_univ _⟩,
        ⟨fun ⟨_, hk⟩ ↦ False.elim (by simp at hk), fun ⟨_, hk⟩ ↦ False.elim (by simp at hk),
          by ext x; simp⟩⟩,
      fun ⟨_, _, _, hU⟩ ↦ by rw [hU]; ext x; simp⟩
  | cons a l ih =>
    obtain ⟨hal, hnodup⟩ := List.nodup_cons.mp hl
    simp only [List.map_cons, supTreeList, List.foldr_cons]
    rw [mem_treeCones_supTree_iff]
    constructor
    · rintro ⟨hne, U₁, hU₁, U₂, hU₂, rfl⟩
      obtain ⟨_, W', hW', rfl⟩ := (ih U₂ hnodup).mp hU₂
      classical
      refine ⟨hne, fun k ↦ if hk : k.val = a then U₁ else
          W' ⟨k.val, (List.mem_cons.mp k.property).resolve_left hk⟩, fun ⟨b, hb⟩ ↦ ?_, ?_⟩
      · by_cases hk : b = a
        · subst hk; simpa using hU₁
        · simpa [hk] using hW' ⟨b, (List.mem_cons.mp hb).resolve_left hk⟩
      · ext x; simp only [Set.mem_inter_iff, Set.mem_iInter, Subtype.forall, List.mem_cons]
        exact ⟨fun ⟨hx₁, hx₂⟩ b hb ↦ hb.elim (fun h ↦ by simp [h, hx₁])
            (fun h ↦ by have hba : b ≠ a := fun e ↦ hal (e ▸ h); simpa [hba] using hx₂ b h),
          fun hall ↦ ⟨by simpa using hall a (.inl rfl), fun b hb ↦ by
            have hba : b ≠ a := fun e ↦ hal (e ▸ hb); simpa [hba] using hall b (.inr hb)⟩⟩
    · rintro ⟨hne, W, hW, rfl⟩
      refine ⟨hne, W ⟨a, List.mem_cons_self⟩, hW ⟨a, List.mem_cons_self⟩,
        ⋂ k : {k // k ∈ l}, W ⟨k.val, List.mem_cons_of_mem a k.property⟩,
        (ih _ hnodup).mpr ⟨?_, fun k ↦ W ⟨k.val, List.mem_cons_of_mem a k.property⟩,
          fun k ↦ hW ⟨k.val, List.mem_cons_of_mem a k.property⟩, rfl⟩, ?_⟩
      · obtain ⟨x, hx⟩ := hne
        exact ⟨x, Set.mem_iInter.mpr fun k ↦
          Set.mem_iInter.mp hx ⟨k.val, List.mem_cons_of_mem a k.property⟩⟩
      · ext x; simp only [Set.mem_inter_iff, Set.mem_iInter, Subtype.forall, List.mem_cons]
        exact ⟨fun hx ↦ ⟨hx a (.inl rfl), fun b hb ↦ hx b (.inr hb)⟩,
          fun ⟨hxa, hxl⟩ b hb ↦ hb.elim (fun h ↦ h ▸ hxa) (hxl b)⟩

private lemma pow_eq_pow_mod {M : Type*} [Monoid M] {x : M} {m : ℕ} (hx : x ^ m = 1) (n : ℕ) :
    x ^ n = x ^ (n % m) := by
  conv_lhs => rw [← Nat.div_add_mod n m, pow_add, pow_mul, hx, one_pow, one_mul]

variable {ι : Type*} [LinearOrder ι] [Fintype ι] [Nonempty ι]
  [TopologicalSpace ι] [DiscreteTopology ι] [Nontrivial ι]

/-- **Tree-permutation characterization of finite-order elements of $V_n$**: an element
`g : ThompsonGroupVn ι` has finite order in `ThompsonGroupVn ι` if and only if `g = treePerm T σ`
for some tree `T : ArityTree ι` and leaf permutation `σ : Equiv.Perm (Fin T.numLeaves)`. -/
theorem isOfFinOrder_iff_exists_treePerm {g : ThompsonGroupVn ι} :
    IsOfFinOrder g ↔
      ∃ (T : ArityTree ι) (σ : Equiv.Perm (Fin T.numLeaves)), treePerm T σ = g := by
  refine ⟨fun hg ↦ ?_, fun ⟨T, σ, h⟩ ↦ h ▸ isOfFinOrder_treePerm T σ⟩
  obtain ⟨m, hm, hgm⟩ := isOfFinOrder_iff_pow_eq_one.mp hg
  obtain ⟨D₁, R₁, σ₁, rfl⟩ := exists_mkTreePair g
  let g₀ : ThompsonGroupVn ι := mkTreePair D₁ R₁ σ₁
  have hg₀m : g₀ ^ m = 1 := hgm
  let hpow (k : Fin m) := exists_mkTreePair (g₀ ^ k.val)
  let Dpow (k : Fin m) : ArityTree ι := (hpow k).choose
  let Rpow (k : Fin m) : ArityTree ι := (hpow k).choose_spec.choose
  let σpow (k : Fin m) := (hpow k).choose_spec.choose_spec.choose
  have hpow_eq (k : Fin m) : mkTreePair (Dpow k) (Rpow k) (σpow k) = g₀ ^ k.val :=
    (hpow k).choose_spec.choose_spec.choose_spec
  let T₀ : ArityTree ι := D₁.supTree (supTreeList ((List.finRange m).map Dpow))
  have hD₁_T₀ : ArityTree.IsRefinement D₁ T₀ := ArityTree.isRefinement_supTree_left D₁ _
  have hDpow_T₀ (k : Fin m) : ArityTree.IsRefinement (Dpow k) T₀ :=
    (isRefinement_supTreeList (List.mem_map_of_mem (List.mem_finRange k))).trans
      (ArityTree.isRefinement_supTree_right D₁ _)
  let href (k : Fin m) := exists_refinement_treePair (Rpow k) (σpow k) (hDpow_T₀ k)
  let Rimg (k : Fin m) : ArityTree ι := (href k).choose
  let σimg (k : Fin m) : Fin T₀.numLeaves ≃ Fin (Rimg k).numLeaves :=
    (href k).choose_spec.choose_spec.choose
  have hRimg_hom (k : Fin m) :
      treePairHomeomorph T₀ (Rimg k) (σimg k) = ((g₀ ^ k.val : ThompsonGroupVn ι) : _ ≃ₜ _) := by
    rw [(href k).choose_spec.choose_spec.choose_spec.1, ← coe_mkTreePair, hpow_eq]
  have hRimg_zero : Rimg ⟨0, hm⟩ = T₀ := by
    apply range_eq_of_treePairHomeomorph_eq (D := T₀) (σ₁ := σimg ⟨0, hm⟩) (σ₂ := Equiv.refl _)
    rw [hRimg_hom ⟨0, hm⟩, pow_zero, Subgroup.coe_one, treePairHomeomorph_refl]
  let φ : (ℕ → ι) ≃ₜ (ℕ → ι) := (g₀ : (ℕ → ι) ≃ₜ (ℕ → ι))
  have hφ_eq : φ = treePairHomeomorph D₁ R₁ σ₁ := coe_mkTreePair D₁ R₁ σ₁
  have hφm : φ ^ m = 1 := by
    change ((g₀ : (ℕ → ι) ≃ₜ (ℕ → ι)) ^ m) = 1
    rw [← Subgroup.coe_pow, hg₀m, Subgroup.coe_one]
  have hcones_Rimg (k : Fin m) (U : Set (ℕ → ι)) :
      U ∈ treeCones (Rimg k) ↔ ∃ V ∈ treeCones T₀, U = (φ ^ k.val) '' V := by
    have hcoe : (φ ^ k.val : (ℕ → ι) ≃ₜ (ℕ → ι)) = treePairHomeomorph T₀ (Rimg k) (σimg k) := by
      rw [hRimg_hom]; exact (Subgroup.coe_pow (thompsonVnSubgroup ι) g₀ k.val).symm
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨j, rfl⟩ := ArityTree.mem_leaves_iff_exists_leafAddr.mp hv
      refine ⟨PiNat.wordCylinder (T₀.leafAddr ((σimg k).symm j)),
        ⟨_, T₀.leafAddr_mem_leaves _, rfl⟩, ?_⟩
      rw [hcoe, image_treePairHomeomorph_wordCylinder, Equiv.apply_symm_apply]
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      obtain ⟨i, rfl⟩ := ArityTree.mem_leaves_iff_exists_leafAddr.mp hu
      refine ⟨(Rimg k).leafAddr (σimg k i), (Rimg k).leafAddr_mem_leaves _, ?_⟩
      rw [hcoe, image_treePairHomeomorph_wordCylinder]
  let D : ArityTree ι := supTreeList ((List.finRange m).map Rimg)
  have hT₀_D : ArityTree.IsRefinement T₀ D :=
    hRimg_zero ▸ isRefinement_supTreeList (List.mem_map_of_mem (List.mem_finRange ⟨0, hm⟩))
  obtain ⟨Rstar, _, σstar, hstar_hom, _, _, _⟩ :=
    exists_refinement_treePair R₁ σ₁ (hD₁_T₀.trans hT₀_D)
  have hstar_mk : mkTreePair D Rstar σstar = g₀ :=
    Subtype.ext (by rw [coe_mkTreePair, hstar_hom, ← hφ_eq])
  have hsub : Rstar.leaves.toFinset ⊆ D.leaves.toFinset := by
    intro v hv; rw [List.mem_toFinset] at hv ⊢
    obtain ⟨j, rfl⟩ := ArityTree.mem_leaves_iff_exists_leafAddr.mp hv
    let i := σstar.symm j
    have hcone_D : PiNat.wordCylinder (D.leafAddr i) ∈ treeCones D :=
      ⟨D.leafAddr i, D.leafAddr_mem_leaves i, rfl⟩
    obtain ⟨_, W, hW, hW_eq⟩ := (mem_treeCones_supTreeList_fin Rimg _).mp hcone_D
    choose V hV_mem hW_V using fun k ↦ (hcones_Rimg k (W k)).mp (hW k)
    have himg_eq :
        PiNat.wordCylinder (Rstar.leafAddr j) = φ '' PiNat.wordCylinder (D.leafAddr i) := by
      have hj : j = σstar i := (σstar.apply_symm_apply j).symm
      rw [hj, ← image_treePairHomeomorph_wordCylinder D Rstar σstar i, hstar_hom, ← hφ_eq]
    have himg_D : PiNat.wordCylinder (Rstar.leafAddr j) ∈ treeCones D := by
      rw [mem_treeCones_supTreeList_fin]
      refine ⟨PiNat.wordCylinder_nonempty _,
        fun r ↦ (φ ^ r.val) '' V ((cyclicPerm hm).symm r), fun r ↦ (hcones_Rimg r _).mpr
          ⟨_, hV_mem _, rfl⟩, ?_⟩
      rw [himg_eq, hW_eq, Set.image_iInter φ.bijective]
      have hstep (k : Fin m) : φ '' W k = (φ ^ (cyclicPerm hm k).val) '' V k := by
        rw [hW_V k, ← Set.image_comp]
        have hcomp : (φ : (ℕ → ι) → (ℕ → ι)) ∘ (φ ^ k.val : _ ≃ₜ _) =
            ((φ * φ ^ k.val : _ ≃ₜ _) : (ℕ → ι) → (ℕ → ι)) := rfl
        rw [hcomp, ← pow_succ', pow_eq_pow_mod hφm (k.val + 1)]; rfl
      simp_rw [hstep]; ext x; simp only [Set.mem_iInter]
      exact ⟨fun hx r ↦ by simpa only [Equiv.apply_symm_apply] using hx ((cyclicPerm hm).symm r),
        fun hx k ↦ by simpa only [Equiv.symm_apply_apply] using hx (cyclicPerm hm k)⟩
    obtain ⟨u, hu, hu_eq⟩ := himg_D
    have hlen₁ := (PiNat.wordCylinder_subset_wordCylinder_iff.mp hu_eq.subset).length_le
    rwa [← (PiNat.wordCylinder_subset_wordCylinder_iff.mp
      hu_eq.symm.subset).eq_of_length_le hlen₁]
  have hcard : D.leaves.toFinset.card ≤ Rstar.leaves.toFinset.card := by
    rw [D.card_leaves_toFinset, Rstar.card_leaves_toFinset]
    exact (Fintype.card_fin D.numLeaves ▸ Fintype.card_fin Rstar.numLeaves ▸
      Fintype.card_congr σstar).le
  have hRstar_eq : Rstar = D :=
    ArityTree.leaves_toFinset_injective (Finset.eq_of_subset_of_card_le hsub hcard)
  subst hRstar_eq; exact ⟨D, σstar, hstar_mk⟩

/-- **Same-tree cyclic-permutation characterization of finite-order elements of $T_n$**:
an element `g ∈ thompsonTn ι` has finite order iff `g = treePerm T σ` for some `T : ArityTree ι`
and cyclic shift `σ : Equiv.Perm (Fin T.numLeaves)`. -/
theorem isOfFinOrder_iff_exists_sameTreePair_of_mem_thompsonTn {g : ThompsonGroupVn ι}
    (hg : g ∈ thompsonTn ι) :
    IsOfFinOrder g ↔
      ∃ (T : ArityTree ι) (σ : Equiv.Perm (Fin T.numLeaves)),
        ThompsonGroupV.IsCyclicEquiv (σ : Fin T.numLeaves ≃ Fin T.numLeaves) ∧
          treePerm T σ = g := by
  refine ⟨fun hfin ↦ ?_, fun ⟨T, σ, _, h⟩ ↦ h ▸ isOfFinOrder_treePerm T σ⟩
  obtain ⟨T, σ, rfl⟩ := isOfFinOrder_iff_exists_treePerm.mp hfin
  exact ⟨T, σ, treePerm_mem_thompsonTn_iff.mp hg, rfl⟩

/-- **Torsion-freeness of generalized Thompson's group $F_n$**: every finite-order element of
`ThompsonGroupVn ι` lying in `thompsonFn ι` is trivial. -/
theorem eq_one_of_mem_thompsonFn_of_isOfFinOrder {g : ThompsonGroupVn ι}
    (hgF : g ∈ thompsonFn ι) (hg : IsOfFinOrder g) : g = 1 := by
  obtain ⟨T, σ, rfl⟩ := isOfFinOrder_iff_exists_treePerm.mp hg
  obtain rfl : σ = 1 := treePerm_mem_thompsonFn_iff.mp hgF
  exact map_one (treePerm T)

/-- Every finite-order element `g ∈ thompsonTn ι` is a symmetric cyclic tree permutation
`treePerm T σ` whose order divides `T.numLeaves`. -/
theorem exists_treePerm_orderOf_dvd_numLeaves_of_mem_thompsonTn {g : ThompsonGroupVn ι}
    (hgT : g ∈ thompsonTn ι) (hg : IsOfFinOrder g) :
    ∃ (T : ArityTree ι) (σ : Equiv.Perm (Fin T.numLeaves)),
      ThompsonGroupV.IsCyclicEquiv (σ : Fin T.numLeaves ≃ Fin T.numLeaves) ∧
        treePerm T σ = g ∧ orderOf g ∣ T.numLeaves := by
  obtain ⟨T, σ, hσ, rfl⟩ :=
    (isOfFinOrder_iff_exists_sameTreePair_of_mem_thompsonTn hgT).mp hg
  refine ⟨T, σ, hσ, rfl, ?_⟩
  rw [orderOf_treePerm]
  exact orderOf_dvd_of_isCyclicEquiv hσ

/-- The order of any finite-order element `g ∈ thompsonTn ι` divides `T.numLeaves` for some
tree `T : ArityTree ι`. -/
theorem orderOf_dvd_numLeaves_of_mem_thompsonTn {g : ThompsonGroupVn ι}
    (hgT : g ∈ thompsonTn ι) (hg : IsOfFinOrder g) :
    ∃ T : ArityTree ι, orderOf g ∣ T.numLeaves := by
  obtain ⟨T, _, _, _, hdvd⟩ :=
    exists_treePerm_orderOf_dvd_numLeaves_of_mem_thompsonTn hgT hg
  exact ⟨T, hdvd⟩

omit [LinearOrder ι] [TopologicalSpace ι] [DiscreteTopology ι] [Nontrivial ι] in
private lemma numLeaves_eq_numInternal_mul_sub_add_one (T : ArityTree ι) :
    T.numLeaves = T.numInternal * (Fintype.card ι - 1) + 1 := by
  have h := T.numLeaves_add_numInternal
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' (Fintype.card_pos (α := ι))
  rw [hd] at h ⊢; simp only [Nat.add_sub_cancel]; nlinarith

/-- For any finite-order element `g ∈ thompsonTn ι`, `orderOf g` divides
`l * (Fintype.card ι - 1) + 1` for some `l : ℕ`. -/
theorem orderOf_dvd_numInternal_mul_sub_add_one_of_mem {g : ThompsonGroupVn ι}
    (hgT : g ∈ thompsonTn ι) (hg : IsOfFinOrder g) :
    ∃ l : ℕ, orderOf g ∣ l * (Fintype.card ι - 1) + 1 := by
  obtain ⟨T, hT⟩ := orderOf_dvd_numLeaves_of_mem_thompsonTn hgT hg
  exact ⟨T.numInternal, numLeaves_eq_numInternal_mul_sub_add_one T ▸ hT⟩

/-- For any finite-order element `g : thompsonTn ι`, `orderOf g` divides
`l * (Fintype.card ι - 1) + 1` for some `l : ℕ`. -/
theorem orderOf_dvd_numInternal_mul_sub_add_one {g : thompsonTn ι} (hg : IsOfFinOrder g) :
    ∃ l : ℕ, orderOf g ∣ l * (Fintype.card ι - 1) + 1 := by
  have hcoe_fin : IsOfFinOrder (g : ThompsonGroupVn ι) := (thompsonTn ι).subtype.isOfFinOrder hg
  have hord : orderOf g = orderOf (g : ThompsonGroupVn ι) :=
    (orderOf_injective (thompsonTn ι).subtype Subtype.coe_injective g).symm
  rw [hord]
  exact orderOf_dvd_numInternal_mul_sub_add_one_of_mem g.property hcoe_fin

end FiniteOrder

/-! ### 3. Canonical cyclic torsion families and non-embeddability of $T_2$ into $T_n$ -/

section NonEmbeddability

section RightVineTorsion

variable (ι : Type*) [LinearOrder ι] [Fintype ι] [Nonempty ι]
  [TopologicalSpace ι] [DiscreteTopology ι]

/-- Canonical right-shift cyclic element of `thompsonTn ι` on the depth-`k` right-vine tree
`ArityTree.allRightTree ι k`, having exact order `k * (Fintype.card ι - 1) + 1` when
`2 ≤ Fintype.card ι`. -/
def allRightCyclic (k : ℕ) : thompsonTn ι :=
  ⟨treePerm (ArityTree.allRightTree ι k)
      (cyclicPerm (ArityTree.allRightTree ι k).numLeaves_pos),
    mem_thompsonTn_iff.mpr ⟨ArityTree.allRightTree ι k, ArityTree.allRightTree ι k,
      cyclicPerm (ArityTree.allRightTree ι k).numLeaves_pos, isCyclicEquiv_cyclicPerm _,
      (treePerm_def _ _).symm⟩⟩

/-- Definitional expansion of `ThompsonGroupVn.allRightCyclic`. -/
theorem allRightCyclic_def (k : ℕ) :
    allRightCyclic ι k =
      ⟨treePerm (ArityTree.allRightTree ι k)
          (cyclicPerm (ArityTree.allRightTree ι k).numLeaves_pos),
        mem_thompsonTn_iff.mpr ⟨ArityTree.allRightTree ι k, ArityTree.allRightTree ι k,
          cyclicPerm (ArityTree.allRightTree ι k).numLeaves_pos,
          isCyclicEquiv_cyclicPerm _, (treePerm_def _ _).symm⟩⟩ := by rfl

/-- Ambient `ThompsonGroupVn ι` value of `ThompsonGroupVn.allRightCyclic`. -/
@[simp] theorem allRightCyclic_coe (k : ℕ) :
    (allRightCyclic ι k : ThompsonGroupVn ι) =
      treePerm (ArityTree.allRightTree ι k)
        (cyclicPerm (ArityTree.allRightTree ι k).numLeaves_pos) := by rfl

/-- Canonical left-shift cyclic element of `thompsonTn ι` on `ArityTree.allRightTree ι k`,
matching the target-left-shifted leaf labeling `1, 2, ..., 0`. -/
def allRightCyclicLeft (k : ℕ) : thompsonTn ι :=
  ⟨treePerm (ArityTree.allRightTree ι k)
      (cyclicPerm (ArityTree.allRightTree ι k).numLeaves_pos)⁻¹,
    mem_thompsonTn_iff.mpr ⟨ArityTree.allRightTree ι k, ArityTree.allRightTree ι k,
      (cyclicPerm (ArityTree.allRightTree ι k).numLeaves_pos)⁻¹,
      (isCyclicEquiv_cyclicPerm _).symm, (treePerm_def _ _).symm⟩⟩

/-- Definitional expansion of `ThompsonGroupVn.allRightCyclicLeft`. -/
theorem allRightCyclicLeft_def (k : ℕ) :
    allRightCyclicLeft ι k =
      ⟨treePerm (ArityTree.allRightTree ι k)
          (cyclicPerm (ArityTree.allRightTree ι k).numLeaves_pos)⁻¹,
        mem_thompsonTn_iff.mpr ⟨ArityTree.allRightTree ι k, ArityTree.allRightTree ι k,
          (cyclicPerm (ArityTree.allRightTree ι k).numLeaves_pos)⁻¹,
          (isCyclicEquiv_cyclicPerm _).symm, (treePerm_def _ _).symm⟩⟩ := by rfl

/-- Ambient `ThompsonGroupVn ι` value of `ThompsonGroupVn.allRightCyclicLeft`. -/
@[simp] theorem allRightCyclicLeft_coe (k : ℕ) :
    (allRightCyclicLeft ι k : ThompsonGroupVn ι) =
      treePerm (ArityTree.allRightTree ι k)
        (cyclicPerm (ArityTree.allRightTree ι k).numLeaves_pos)⁻¹ := by rfl

/-- `allRightCyclicLeft ι k` is the group inverse of `allRightCyclic ι k`. -/
theorem allRightCyclicLeft_eq_inv (k : ℕ) :
    allRightCyclicLeft ι k = (allRightCyclic ι k)⁻¹ := by
  apply Subtype.ext
  rw [allRightCyclicLeft_coe, Subgroup.coe_inv, allRightCyclic_coe, map_inv]

/-- Every canonical right-vine cyclic element `allRightCyclic ι k` has finite order. -/
theorem isOfFinOrder_allRightCyclic (k : ℕ) : IsOfFinOrder (allRightCyclic ι k) := by
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨(ArityTree.allRightTree ι k).numLeaves,
    (ArityTree.allRightTree ι k).numLeaves_pos, Subtype.ext ?_⟩
  rw [Subgroup.coe_pow, allRightCyclic_coe, Subgroup.coe_one, ← map_pow]
  have hpow : cyclicPerm (ArityTree.allRightTree ι k).numLeaves_pos ^
      (ArityTree.allRightTree ι k).numLeaves = 1 := by
    have h := pow_orderOf_eq_one (cyclicPerm (ArityTree.allRightTree ι k).numLeaves_pos)
    rwa [orderOf_cyclicPerm] at h
  rw [hpow, map_one]

/-- Every canonical left-shift right-vine cyclic element `allRightCyclicLeft ι k` has finite
order. -/
theorem isOfFinOrder_allRightCyclicLeft (k : ℕ) : IsOfFinOrder (allRightCyclicLeft ι k) := by
  rw [allRightCyclicLeft_eq_inv]
  exact (isOfFinOrder_allRightCyclic ι k).inv

section NontrivialOrder

variable [Nontrivial ι]

/-- Exact order of `allRightCyclic ι k` for nontrivial `ι`: `k * (Fintype.card ι - 1) + 1`. -/
@[simp] theorem orderOf_allRightCyclic (k : ℕ) :
    orderOf (allRightCyclic ι k) = k * (Fintype.card ι - 1) + 1 := by
  rw [← orderOf_injective (thompsonTn ι).subtype Subtype.coe_injective (allRightCyclic ι k)]
  change orderOf (allRightCyclic ι k : ThompsonGroupVn ι) = _
  rw [allRightCyclic_coe, orderOf_treePerm, orderOf_cyclicPerm, ArityTree.numLeaves_allRightTree]

/-- Exact order of `allRightCyclicLeft ι k` for nontrivial `ι`:
`k * (Fintype.card ι - 1) + 1`. -/
@[simp] theorem orderOf_allRightCyclicLeft (k : ℕ) :
    orderOf (allRightCyclicLeft ι k) = k * (Fintype.card ι - 1) + 1 := by
  rw [allRightCyclicLeft_eq_inv, orderOf_inv, orderOf_allRightCyclic]

end NontrivialOrder

end RightVineTorsion

/-- **Non-embeddability of $T_2$ into $T_n$ for arbitrary alphabets of size at least $3$**:
if `3 ≤ Fintype.card ι`, there is no injective group homomorphism
`thompsonTn (Fin 2) →* thompsonTn ι`. -/
theorem no_injective_hom_thompsonTn_finTwo_of_three_le_card {ι : Type*}
    [LinearOrder ι] [Fintype ι] [Nonempty ι] [TopologicalSpace ι] [DiscreteTopology ι]
    (hcard : 3 ≤ Fintype.card ι) :
    ¬ ∃ φ : thompsonTn (Fin 2) →* thompsonTn ι, Function.Injective φ := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rintro ⟨φ, hφ⟩
  let k : ℕ := Fintype.card ι - 2
  let g : thompsonTn (Fin 2) := allRightCyclic (Fin 2) k
  have hg_ord : orderOf g = Fintype.card ι - 1 := by
    dsimp [g]; rw [orderOf_allRightCyclic, Fintype.card_fin]; dsimp [k]; omega
  have hφ_fin : IsOfFinOrder (φ g) := φ.isOfFinOrder (isOfFinOrder_allRightCyclic (Fin 2) k)
  obtain ⟨l, hl⟩ := orderOf_dvd_numInternal_mul_sub_add_one hφ_fin
  rw [orderOf_injective φ hφ g, hg_ord] at hl
  have hdvd1 : Fintype.card ι - 1 ∣ 1 :=
    (Nat.dvd_add_right (dvd_mul_left (Fintype.card ι - 1) l)).mp hl
  have heq1 : Fintype.card ι - 1 = 1 := Nat.eq_one_of_dvd_one hdvd1
  omega

/-- **Non-embeddability of $T_2$ into $T_n$ for $n \ge 3$**: for every `n ≥ 3`, there is no
injective group homomorphism `thompsonTn (Fin 2) →* thompsonTn (Fin n)`. -/
theorem no_injective_hom_thompsonTn_finTwo {n : ℕ} [Nonempty (Fin n)] (hn : 3 ≤ n) :
    ¬ ∃ φ : thompsonTn (Fin 2) →* thompsonTn (Fin n), Function.Injective φ :=
  no_injective_hom_thompsonTn_finTwo_of_three_le_card (by simpa using hn)

/-- Canonical group isomorphism identifying `ThompsonGroupVn.thompsonTn (Fin 2)` with
`ThompsonGroupV.thompsonT`. -/
def thompsonTnFinTwoEquivThompsonT : thompsonTn (Fin 2) ≃* ThompsonGroupV.thompsonT :=
  (MulEquiv.subgroupMap finTwoMulEquiv (thompsonTn (Fin 2))).trans <| MulEquiv.subgroupCongr <| by
    ext x
    simp only [Subgroup.mem_map, MonoidHom.coe_ofClass]
    constructor
    · rintro ⟨g, hg, rfl⟩; exact mem_thompsonT_finTwoMulEquiv_iff.mpr hg
    · intro hx
      refine ⟨finTwoMulEquiv.symm x, ?_, finTwoMulEquiv.apply_symm_apply x⟩
      rw [← mem_thompsonT_finTwoMulEquiv_iff, finTwoMulEquiv.apply_symm_apply]; exact hx

/-- Definitional expansion of `ThompsonGroupVn.thompsonTnFinTwoEquivThompsonT`. -/
theorem thompsonTnFinTwoEquivThompsonT_def (g : thompsonTn (Fin 2)) :
    thompsonTnFinTwoEquivThompsonT g =
      ⟨finTwoMulEquiv g.val, mem_thompsonT_finTwoMulEquiv_iff.mpr g.property⟩ := by rfl

/-- Underlying `ThompsonGroupV` formula for `thompsonTnFinTwoEquivThompsonT`. -/
@[simp] theorem coe_thompsonTnFinTwoEquivThompsonT (g : thompsonTn (Fin 2)) :
    (thompsonTnFinTwoEquivThompsonT g : ThompsonGroupV) = finTwoMulEquiv g.val := by rfl

/-- **Non-embeddability of Thompson's group $T$ into $T_n$** for alphabets of size at least
$3$. -/
theorem no_injective_hom_thompsonT_of_three_le_card {ι : Type*}
    [LinearOrder ι] [Fintype ι] [Nonempty ι] [TopologicalSpace ι] [DiscreteTopology ι]
    (hcard : 3 ≤ Fintype.card ι) :
    ¬ ∃ φ : ThompsonGroupV.thompsonT →* thompsonTn ι, Function.Injective φ := by
  rintro ⟨φ, hφ⟩
  exact no_injective_hom_thompsonTn_finTwo_of_three_le_card hcard
    ⟨φ.comp thompsonTnFinTwoEquivThompsonT.toMonoidHom,
      hφ.comp thompsonTnFinTwoEquivThompsonT.injective⟩

/-- **Non-embeddability of Thompson's group $T$ into $T_n$ for $n \ge 3$**. -/
theorem no_injective_hom_thompsonT {n : ℕ} [Nonempty (Fin n)] (hn : 3 ≤ n) :
    ¬ ∃ φ : ThompsonGroupV.thompsonT →* thompsonTn (Fin n), Function.Injective φ :=
  no_injective_hom_thompsonT_of_three_le_card (by simpa using hn)

end NonEmbeddability

end ThompsonGroupVn
