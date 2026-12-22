module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Indexed

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# $\mathrm{GF}(2)$ Simplicial Chain Complex of an Indexed Join

Augmented simplices, $\mathrm{GF}(2)$ chain spaces, dimension formulas, and the mod-$2$ simplicial
boundary complex $(\partial_k)$ on `TauCeti.indexedJoin X` for `X : Fin n → Type*`.

## Main declarations

- `AlgebraicTopology.IndexedJoinSimplex`, `AlgebraicTopology.piEquivIndexedJoinSimplex`,
  `AlgebraicTopology.eraseCoordIndexedJoinSimplex`: augmented $k$-simplices of the indexed join,
  bijection with dependent tuples at $k = n$, and coordinate deletion on top simplices.
- `AlgebraicTopology.IndexedJoinChain`, `AlgebraicTopology.indexedJoinBasisVec`,
  `AlgebraicTopology.liftIndexedJoinChain`, `AlgebraicTopology.finrank_indexedJoinChain_eq_sum`:
  $\mathrm{GF}(2)$ chain spaces, standard basis, universal property, and dimension formulas.
- `AlgebraicTopology.IndexedJoinPrevChain`, `AlgebraicTopology.indexedJoinBoundary`,
  `AlgebraicTopology.indexedJoinBoundary_comp_indexedJoinBoundary`: augmented $\mathrm{GF}(2)$
  boundary homomorphisms satisfying $\partial_m \circ \partial_{m+1} = 0$.

All results are proved under standard Lean axioms.

## References

* Peter Frankl, Janos Pach, *On well-connected sets of strings*, arXiv:2102.10704 (2021) (source
  licensed under CC BY 4.0).
-/

public section

namespace AlgebraicTopology

section IndexedJoinSimplex

variable {n : ℕ} {X : Fin n → Type*} {k : ℕ}

/-- The type of $k$-element augmented simplices of `TauCeti.indexedJoin X` (including `∅`). -/
@[expose]
def IndexedJoinSimplex (X : Fin n → Type*) (k : ℕ) : Type _ :=
  {A : Finset (Σ i : Fin n, X i) // A.card = k ∧ (A = ∅ ∨ A ∈ TauCeti.indexedJoin X)}

/-- A finite vertex set is empty or in `TauCeti.indexedJoin X` iff `Sigma.fst` is injective. -/
theorem mem_indexedJoin_or_eq_empty_iff {A : Finset (Σ i : Fin n, X i)} :
    A = ∅ ∨ A ∈ TauCeti.indexedJoin X ↔ Set.InjOn Sigma.fst (A : Set (Σ i : Fin n, X i)) := by
  rw [TauCeti.mem_indexedJoin_iff]
  rcases A.eq_empty_or_nonempty with rfl | hne <;> simp [*, Finset.Nonempty.ne_empty]

@[ext]
theorem IndexedJoinSimplex.ext {A B : IndexedJoinSimplex X k} (h : A.val = B.val) : A = B :=
  Subtype.ext h

@[simp, grind =]
theorem IndexedJoinSimplex.card_val (A : IndexedJoinSimplex X k) : A.val.card = k := A.property.1

/-- First-coordinate projection is injective on every augmented join simplex. -/
theorem IndexedJoinSimplex.injOn_fst (A : IndexedJoinSimplex X k) :
    Set.InjOn Sigma.fst (A.val : Set (Σ i : Fin n, X i)) :=
      mem_indexedJoin_or_eq_empty_iff.mp A.property.2

/-- Two vertices of an augmented join simplex sharing the same coordinate index are equal. -/
theorem IndexedJoinSimplex.eq_of_fst_eq (A : IndexedJoinSimplex X k) {v w : Σ i : Fin n, X i}
    (hv : v ∈ A.val) (hw : w ∈ A.val) (h : v.1 = w.1) : v = w := A.injOn_fst hv hw h

/-- Every subset of an augmented join simplex is empty or a face of `TauCeti.indexedJoin X`. -/
theorem IndexedJoinSimplex.mem_or_eq_empty_of_subset (A : IndexedJoinSimplex X k)
    {B : Finset (Σ i : Fin n, X i)} (hBA : B ⊆ A.val) : B = ∅ ∨ B ∈ TauCeti.indexedJoin X :=
  mem_indexedJoin_or_eq_empty_iff.mpr (A.injOn_fst.mono (Finset.coe_subset.mpr hBA))

/-- Adjoin a vertex `⟨i, a⟩` over a fresh coordinate `i` to `B : IndexedJoinSimplex X k`. -/
def IndexedJoinSimplex.cons (B : IndexedJoinSimplex X k) (i : Fin n) (a : X i)
    (hi : ∀ v ∈ B.val, v.1 ≠ i) : IndexedJoinSimplex X (k + 1) :=
  ⟨B.val.cons ⟨i, a⟩ (fun hmem ↦ hi ⟨i, a⟩ hmem rfl), by rw [Finset.card_cons, B.card_val],
    mem_indexedJoin_or_eq_empty_iff.mpr fun v hv w hw hfst ↦ by
      simp only [Finset.coe_cons, Set.mem_insert_iff, Finset.mem_coe] at hv hw
      rcases hv with rfl | hv <;> rcases hw with rfl | hw
      · rfl
      · exact absurd hfst.symm (hi w hw)
      · exact absurd hfst (hi v hv)
      · exact B.injOn_fst hv hw hfst⟩

@[simp, grind =]
theorem IndexedJoinSimplex.mem_cons_iff {B : IndexedJoinSimplex X k} {i : Fin n} {a : X i}
    {hi : ∀ v ∈ B.val, v.1 ≠ i} {v : Σ j : Fin n, X j} :
    v ∈ (B.cons i a hi).val ↔ v = ⟨i, a⟩ ∨ v ∈ B.val := by
      rw [IndexedJoinSimplex.cons, Finset.mem_cons]

/-- Each coordinate fiber `X i` meets an augmented join simplex `A` in at most one vertex. -/
theorem ncard_indexedJoin_fiber_le_one (A : IndexedJoinSimplex X k) (i : Fin n) :
    {v ∈ (A.val : Set (Σ j : Fin n, X j)) | v.1 = i}.ncard ≤ 1 := by
  have hfin : {v ∈ (A.val : Set (Σ j : Fin n, X j)) | v.1 = i}.Finite :=
    A.val.finite_toSet.subset fun _ hv ↦ hv.1
  exact (Set.ncard_le_one_iff hfin).mpr fun {_ _} hv hw ↦
    A.injOn_fst hv.1 hw.1 (hv.2.trans hw.2.symm)

/-- Every `k`-element join simplex over `Fin n` satisfies `k ≤ n`. -/
theorem IndexedJoinSimplex.le_of_simplex (A : IndexedJoinSimplex X k) : k ≤ n := by
  classical
  have hcard : (A.val.image Sigma.fst).card = k := by
    rw [Finset.card_image_of_injOn A.injOn_fst, A.card_val]
  simpa [hcard] using Finset.card_le_card (Finset.subset_univ (A.val.image Sigma.fst))

/-- The unique `0`-element join simplex is the empty vertex set. -/
instance instUniqueIndexedJoinSimplexZero (X : Fin n → Type*) :
    Unique (IndexedJoinSimplex X 0) where
  default := ⟨∅, Finset.card_empty, Or.inl rfl⟩
  uniq A := IndexedJoinSimplex.ext (Finset.card_eq_zero.mp A.card_val)

@[simp]
theorem IndexedJoinSimplex.val_eq_empty_of_zero (A : IndexedJoinSimplex X 0) : A.val = ∅ :=
  Finset.card_eq_zero.mp A.card_val

/-- There are no `k`-element join simplices over `Fin n` when `n < k`. -/
theorem isEmpty_indexedJoinSimplex_of_lt (X : Fin n → Type*) (hk : n < k) :
    IsEmpty (IndexedJoinSimplex X k) := ⟨fun A ↦ (not_le_of_gt hk) A.le_of_simplex⟩

/-- When every factor `X i` is finite, `IndexedJoinSimplex X k` is finite. -/
instance instFiniteIndexedJoinSimplex (X : Fin n → Type*) [∀ i, Finite (X i)] (k : ℕ) :
    Finite (IndexedJoinSimplex X k) := by
  classical
  let _ : Fintype (Σ i : Fin n, X i) := Fintype.ofFinite (Σ i : Fin n, X i)
  exact Finite.of_injective Subtype.val Subtype.val_injective

/-- Every top-dimensional join simplex contains a unique vertex over each coordinate `i`. -/
theorem IndexedJoinSimplex.existsUnique_mem_of_top (A : IndexedJoinSimplex X n) (i : Fin n) :
    ∃! a : X i, (⟨i, a⟩ : Σ j : Fin n, X j) ∈ A.val := by
  classical
  have himg : A.val.image Sigma.fst = Finset.univ := Finset.eq_univ_of_card _ (by
    rw [Finset.card_image_of_injOn A.injOn_fst, A.card_val, Fintype.card_fin])
  obtain ⟨⟨j, a⟩, hmem, hji⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_univ i)
  cases hji
  exact ⟨a, hmem, fun b hb ↦ eq_of_heq (Sigma.mk.inj (A.eq_of_fst_eq hb hmem rfl)).2⟩

private theorem injOn_fst_map_univ (x : (i : Fin n) → X i) :
    let S := Finset.univ.map ⟨fun i ↦ (⟨i, x i⟩ : Σ j : Fin n, X j),
      fun _ _ h ↦ (Sigma.mk.inj h).1⟩
    S = ∅ ∨ S ∈ TauCeti.indexedJoin X := by
  refine mem_indexedJoin_or_eq_empty_iff.mpr fun v hv w hw hfst ↦ ?_
  simp only [Finset.mem_coe, Finset.mem_map, Finset.mem_univ, true_and] at hv hw
  obtain ⟨i, rfl⟩ := hv; obtain ⟨j, rfl⟩ := hw; cases hfst; rfl

/-- Canonical equivalence between tuples `(i : Fin n) → X i` and `IndexedJoinSimplex X n`. -/
noncomputable def piEquivIndexedJoinSimplex (X : Fin n → Type*) :
    ((i : Fin n) → X i) ≃ IndexedJoinSimplex X n where
  toFun x := ⟨Finset.univ.map ⟨fun i ↦ ⟨i, x i⟩, fun _ _ h ↦ (Sigma.mk.inj h).1⟩,
    by simp, injOn_fst_map_univ x⟩
  invFun A i := (A.existsUnique_mem_of_top i).choose
  left_inv x := funext fun i ↦ by
    let A : IndexedJoinSimplex X n :=
      ⟨Finset.univ.map ⟨fun j ↦ ⟨j, x j⟩, fun _ _ h ↦ (Sigma.mk.inj h).1⟩,
        by simp, injOn_fst_map_univ x⟩
    exact ((A.existsUnique_mem_of_top i).choose_spec.2 (x i)
      (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)).symm
  right_inv A := IndexedJoinSimplex.ext <| Finset.eq_of_subset_of_card_le (fun v hv ↦ by
    simp only [Finset.mem_map, Finset.mem_univ, true_and] at hv
    obtain ⟨i, rfl⟩ := hv; exact (A.existsUnique_mem_of_top i).choose_spec.1) (by simp [A.card_val])

theorem piEquivIndexedJoinSimplex_apply_val (x : (i : Fin n) → X i) :
    (piEquivIndexedJoinSimplex X x).val =
      Finset.univ.map ⟨fun i ↦ ⟨i, x i⟩, fun _ _ h ↦ (Sigma.mk.inj h).1⟩ := (rfl)

@[simp, grind =]
theorem mem_piEquivIndexedJoinSimplex_iff {x : (i : Fin n) → X i} {v : Σ i : Fin n, X i} :
    v ∈ (piEquivIndexedJoinSimplex X x).val ↔ x v.1 = v.2 := by
  rw [piEquivIndexedJoinSimplex_apply_val]; rcases v with ⟨i, a⟩
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, hj⟩ ↦ by obtain ⟨rfl, h⟩ := Sigma.mk.inj hj; exact eq_of_heq h,
    fun h ↦ h ▸ ⟨i, rfl⟩⟩

@[simp]
theorem piEquivIndexedJoinSimplex_symm_apply_eq {A : IndexedJoinSimplex X n} {i : Fin n}
    {a : X i} : (piEquivIndexedJoinSimplex X).symm A i = a ↔
      (⟨i, a⟩ : Σ j : Fin n, X j) ∈ A.val := by
  nth_rw 2 [← (piEquivIndexedJoinSimplex X).apply_symm_apply A]
  rw [mem_piEquivIndexedJoinSimplex_iff]

/-- The vertex at coordinate `i` recovered via `(piEquivIndexedJoinSimplex X).symm A` lies in
`A`. -/
theorem sigma_mk_symm_mem_indexedJoinSimplex (A : IndexedJoinSimplex X n) (i : Fin n) :
    (⟨i, (piEquivIndexedJoinSimplex X).symm A i⟩ : Σ j : Fin n, X j) ∈ A.val :=
  piEquivIndexedJoinSimplex_symm_apply_eq.mp rfl

end IndexedJoinSimplex

section EraseCoordIndexedJoinSimplex

variable {m : ℕ} {X : Fin (m + 1) → Type*}

/-- The codimension-one join simplex obtained from `x` by deleting its vertex in coordinate `i`. -/
def eraseCoordIndexedJoinSimplex (x : (j : Fin (m + 1)) → X j) (i : Fin (m + 1)) :
    IndexedJoinSimplex X m :=
  ⟨(Finset.univ.erase i).map ⟨fun j ↦ ⟨j, x j⟩, fun _ _ h ↦ (Sigma.mk.inj h).1⟩, by simp,
    mem_indexedJoin_or_eq_empty_iff.mpr fun v hv w hw hfst ↦ by
      simp only [Finset.mem_coe, Finset.mem_map] at hv hw
      obtain ⟨_, _, rfl⟩ := hv; obtain ⟨_, _, rfl⟩ := hw; cases hfst; rfl⟩

theorem eraseCoordIndexedJoinSimplex_def (x : (j : Fin (m + 1)) → X j) (i : Fin (m + 1)) :
    (eraseCoordIndexedJoinSimplex x i).val =
      (Finset.univ.erase i).map ⟨fun j ↦ ⟨j, x j⟩, fun _ _ h ↦ (Sigma.mk.inj h).1⟩ := (rfl)

@[simp, grind =]
theorem mem_eraseCoordIndexedJoinSimplex_iff {x : (j : Fin (m + 1)) → X j} {i : Fin (m + 1)}
    {v : Σ j : Fin (m + 1), X j} :
    v ∈ (eraseCoordIndexedJoinSimplex x i).val ↔ v.1 ≠ i ∧ x v.1 = v.2 := by
  rw [eraseCoordIndexedJoinSimplex_def]; rcases v with ⟨j, a⟩
  simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true]
  exact ⟨fun ⟨k, hk_ne, hk_eq⟩ ↦ by
      obtain ⟨rfl, h⟩ := Sigma.mk.inj hk_eq; exact ⟨hk_ne, eq_of_heq h⟩,
    fun ⟨hj_ne, h⟩ ↦ h ▸ ⟨j, hj_ne, rfl⟩⟩

/-- Deleting coordinate `i` from `x` gives a subset of `piEquivIndexedJoinSimplex X x'` iff `x'`
agrees with `x` away from `i`. -/
@[simp, grind =]
theorem eraseCoordIndexedJoinSimplex_subset_piEquiv_iff {x x' : (j : Fin (m + 1)) → X j}
    {i : Fin (m + 1)} :
    (eraseCoordIndexedJoinSimplex x i).val ⊆ (piEquivIndexedJoinSimplex X x').val ↔
      ∀ j : Fin (m + 1), j ≠ i → x' j = x j :=
  ⟨fun hsub j hj ↦ mem_piEquivIndexedJoinSimplex_iff.mp
      (hsub (mem_eraseCoordIndexedJoinSimplex_iff (v := ⟨j, x j⟩).mpr ⟨hj, rfl⟩)),
    fun hsame v hv ↦ by
      obtain ⟨hne, heq⟩ := mem_eraseCoordIndexedJoinSimplex_iff.mp hv
      exact mem_piEquivIndexedJoinSimplex_iff.mpr ((hsame v.1 hne).trans heq)⟩

/-- For a fixed tuple `x`, `eraseCoordIndexedJoinSimplex x` is injective in `i`. -/
theorem eraseCoordIndexedJoinSimplex_injective (x : (j : Fin (m + 1)) → X j) :
    Function.Injective (eraseCoordIndexedJoinSimplex x) := by
  intro i₁ i₂ h; by_contra hne
  have hmem : (⟨i₂, x i₂⟩ : Σ j : Fin (m + 1), X j) ∈ (eraseCoordIndexedJoinSimplex x i₁).val := by
    simp [Ne.symm hne]
  rw [h, mem_eraseCoordIndexedJoinSimplex_iff] at hmem; exact hmem.1 rfl

/-- Every `m`-element subsimplex `B` of `piEquivIndexedJoinSimplex X x` equals
`eraseCoordIndexedJoinSimplex x i` for a unique `i : Fin (m + 1)`. -/
theorem existsUnique_eraseCoordIndexedJoinSimplex_eq_of_subset {x : (j : Fin (m + 1)) → X j}
    {B : IndexedJoinSimplex X m} (hB : B.val ⊆ (piEquivIndexedJoinSimplex X x).val) :
    ∃! i : Fin (m + 1), B = eraseCoordIndexedJoinSimplex x i := by
  classical
  let J : Finset (Fin (m + 1)) := B.val.image Sigma.fst
  have hJ_card : J.card = m := by rw [Finset.card_image_of_injOn B.injOn_fst, B.card_val]
  have hsdiff : (Finset.univ \ J).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ J), Finset.card_univ, Fintype.card_fin,
      hJ_card]; omega
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hsdiff
  have hB_eq : B = eraseCoordIndexedJoinSimplex x i :=
    IndexedJoinSimplex.ext <| Finset.eq_of_subset_of_card_le (fun v hv ↦
      mem_eraseCoordIndexedJoinSimplex_iff.mpr ⟨fun hvi ↦
        (Finset.mem_sdiff.mp (hi ▸ Finset.mem_singleton_self i)).2
          (hvi ▸ Finset.mem_image_of_mem Sigma.fst hv),
        mem_piEquivIndexedJoinSimplex_iff.mp (hB hv)⟩)
      (by simp [B.card_val])
  exact ⟨i, hB_eq, fun j hj ↦ eraseCoordIndexedJoinSimplex_injective x (hj.symm.trans hB_eq)⟩

/-- An `m`-element join simplex `B` lies in `piEquivIndexedJoinSimplex X x` iff
`B = eraseCoordIndexedJoinSimplex x i` for some `i : Fin (m + 1)`. -/
theorem subset_piEquiv_iff_exists_eraseCoordIndexedJoinSimplex {x : (j : Fin (m + 1)) → X j}
    {B : IndexedJoinSimplex X m} :
    B.val ⊆ (piEquivIndexedJoinSimplex X x).val ↔
      ∃ i : Fin (m + 1), B = eraseCoordIndexedJoinSimplex x i :=
  ⟨fun hB ↦ ⟨(existsUnique_eraseCoordIndexedJoinSimplex_eq_of_subset hB).choose,
      (existsUnique_eraseCoordIndexedJoinSimplex_eq_of_subset hB).choose_spec.1⟩,
    fun ⟨_, h⟩ ↦ h ▸ eraseCoordIndexedJoinSimplex_subset_piEquiv_iff.mpr fun _ _ ↦ rfl⟩

end EraseCoordIndexedJoinSimplex

section IndexedJoinChain

variable {n : ℕ} {X : Fin n → Type*} {k : ℕ}

private lemma zmod2_ne_zero_iff_eq_one {c : ZMod 2} : c ≠ 0 ↔ c = 1 := by
  rcases c with ⟨m, hm⟩
  rcases m with _ | _ | m
  · exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h.symm one_ne_zero⟩
  · exact ⟨fun _ ↦ rfl, fun _ ↦ one_ne_zero⟩
  · exact False.elim (Nat.not_lt_zero m (Nat.lt_of_add_lt_add_right hm))

/-- The $\mathrm{GF}(2)$ vector space of formal chains on $k$-element join simplices. -/
abbrev IndexedJoinChain (X : Fin n → Type*) (k : ℕ) : Type _ := IndexedJoinSimplex X k →₀ ZMod 2

private def evalChainAt (B : IndexedJoinSimplex X k) : IndexedJoinChain X k →ₗ[ZMod 2] ZMod 2 where
  toFun u := u B
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The standard basis vector in `IndexedJoinChain X k` associated with `A`. -/
noncomputable def indexedJoinBasisVec (A : IndexedJoinSimplex X k) : IndexedJoinChain X k :=
  Finsupp.single A 1

theorem indexedJoinBasisVec_def (A : IndexedJoinSimplex X k) :
    indexedJoinBasisVec A = Finsupp.single A 1 := (rfl)

@[simp, grind =]
theorem indexedJoinBasisVec_apply_self (A : IndexedJoinSimplex X k) :
    indexedJoinBasisVec A A = 1 := Finsupp.single_eq_same

theorem indexedJoinBasisVec_apply_of_ne {A B : IndexedJoinSimplex X k} (h : A ≠ B) :
    indexedJoinBasisVec A B = 0 := by classical simp [indexedJoinBasisVec_def, h]

@[simp]
theorem indexedJoinBasisVec_ne_zero (A : IndexedJoinSimplex X k) : indexedJoinBasisVec A ≠ 0 :=
  fun h ↦ one_ne_zero
    (indexedJoinBasisVec_apply_self A ▸ (by rw [h]; rfl : indexedJoinBasisVec A A = 0))

/-- The basis map `indexedJoinBasisVec` is injective. -/
theorem indexedJoinBasisVec_injective :
    Function.Injective (indexedJoinBasisVec (X := X) (k := k)) := by
  intro A B h; by_contra hne
  have h1 : indexedJoinBasisVec A A = indexedJoinBasisVec B A := by rw [h]
  rw [indexedJoinBasisVec_apply_self, indexedJoinBasisVec_apply_of_ne (Ne.symm hne)] at h1
  exact one_ne_zero h1

/-- Every chain in `IndexedJoinChain X k` expands in the basis `indexedJoinBasisVec`. -/
theorem sum_indexedJoinBasisVec (v : IndexedJoinChain X k) :
    v.sum (fun A c ↦ c • indexedJoinBasisVec A) = v := by simp [indexedJoinBasisVec_def]

/-- Extend `f : IndexedJoinSimplex X k → M` linearly over `ZMod 2` to `IndexedJoinChain X k`. -/
noncomputable def liftIndexedJoinChain {M : Type*} [AddCommMonoid M] [Module (ZMod 2) M]
    (f : IndexedJoinSimplex X k → M) : IndexedJoinChain X k →ₗ[ZMod 2] M :=
  Finsupp.linearCombination (ZMod 2) f

theorem liftIndexedJoinChain_def {M : Type*} [AddCommMonoid M] [Module (ZMod 2) M]
    (f : IndexedJoinSimplex X k → M) :
    liftIndexedJoinChain f = Finsupp.linearCombination (ZMod 2) f := (rfl)

@[simp, grind =]
theorem liftIndexedJoinChain_basisVec {M : Type*} [AddCommMonoid M] [Module (ZMod 2) M]
    (f : IndexedJoinSimplex X k → M) (A : IndexedJoinSimplex X k) :
    liftIndexedJoinChain f (indexedJoinBasisVec A) = f A := by
  rw [liftIndexedJoinChain_def, indexedJoinBasisVec_def, Finsupp.linearCombination_single, one_smul]

/-- Two `ZMod 2`-linear maps out of `IndexedJoinChain X k` agree if they agree on the basis. -/
theorem indexedJoinChain_hom_ext {M : Type*} [AddCommMonoid M] [Module (ZMod 2) M]
    {f g : IndexedJoinChain X k →ₗ[ZMod 2] M}
    (h : ∀ A : IndexedJoinSimplex X k, f (indexedJoinBasisVec A) = g (indexedJoinBasisVec A)) :
    f = g := by
  apply Finsupp.lhom_ext; intro A c
  rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul]
  exact congrArg (c • ·) (h A)

/-- When every factor `X i` is finite, `IndexedJoinChain X k` is finite. -/
instance instFiniteIndexedJoinChain (X : Fin n → Type*) [∀ i, Finite (X i)] (k : ℕ) :
    Finite (IndexedJoinChain X k) :=
  Finite.of_equiv (IndexedJoinSimplex X k → ZMod 2) Finsupp.equivFunOnFinite.symm

/-- When every factor `X i` is finite, `IndexedJoinChain X k` is finite-dimensional. -/
instance instModuleFiniteIndexedJoinChain (X : Fin n → Type*) [∀ i, Finite (X i)] (k : ℕ) :
    Module.Finite (ZMod 2) (IndexedJoinChain X k) :=
  Module.Finite.of_basis (Finsupp.basisSingleOne : Module.Basis (IndexedJoinSimplex X k) (ZMod 2) _)

/-- When every factor `X i` is finite, $\dim_{\mathrm{GF}(2)} C_k(X) = |S_k(X)|$. -/
theorem finrank_indexedJoinChain [∀ i, Finite (X i)] :
    Module.finrank (ZMod 2) (IndexedJoinChain X k) = Nat.card (IndexedJoinSimplex X k) := by
  classical
  let _ : Fintype (IndexedJoinSimplex X k) := Fintype.ofFinite (IndexedJoinSimplex X k)
  rw [Module.finrank_eq_card_basis
      (Finsupp.basisSingleOne : Module.Basis (IndexedJoinSimplex X k) (ZMod 2) _),
    Nat.card_eq_fintype_card]

/-- The $\mathrm{GF}(2)$-dimension of `IndexedJoinChain X 0` equals `1`. -/
theorem finrank_indexedJoinChain_zero : Module.finrank (ZMod 2) (IndexedJoinChain X 0) = 1 := by
  rw [Module.finrank_eq_nat_card_basis Finsupp.basisSingleOne, Nat.card_unique]

/-- The number of $k$-element join simplices equals $\sum_{|J|=k} \prod_{j \in J} |X_j|$. -/
theorem natCard_indexedJoinSimplex [∀ i, Fintype (X i)] (k : ℕ) :
    Nat.card (IndexedJoinSimplex X k) =
      ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ j ∈ J, Fintype.card (X j) := by
  classical
  let mkS : (Σ J : (Finset.univ : Finset (Fin n)).powersetCard k, ((j : J.val) → X j.val)) →
      IndexedJoinSimplex X k :=
    fun ⟨⟨J, hJ⟩, f⟩ ↦
      ⟨J.attach.map ⟨fun j ↦ ⟨j.val, f j⟩, fun _ _ h ↦ Subtype.ext (Sigma.mk.inj h).1⟩,
        by rw [Finset.card_map, Finset.card_attach, (Finset.mem_powersetCard.mp hJ).2],
        mem_indexedJoin_or_eq_empty_iff.mpr fun v hv w hw hfst ↦ by
          simp only [Finset.mem_coe, Finset.mem_map, Finset.mem_attach, true_and] at hv hw
          obtain ⟨⟨j₁, hj₁⟩, rfl⟩ := hv; obtain ⟨⟨j₂, hj₂⟩, rfl⟩ := hw; cases hfst; rfl⟩
  have himg : ∀ (J : Finset (Fin n)) (hJ : J ∈ (Finset.univ : Finset (Fin n)).powersetCard k)
      (f : (j : J) → X j.val), (mkS ⟨⟨J, hJ⟩, f⟩).val.image Sigma.fst = J := by
    intro J hJ f; ext i
    simp only [mkS, Finset.mem_image, Finset.mem_map, Finset.mem_attach, true_and]
    exact ⟨by rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact j.property,
      fun hi ↦ ⟨⟨i, f ⟨i, hi⟩⟩, ⟨⟨i, hi⟩, rfl⟩, rfl⟩⟩
  have hbij : Function.Bijective mkS := by
    refine ⟨?_, fun A ↦ ?_⟩
    · rintro ⟨⟨J₁, hJ₁⟩, f₁⟩ ⟨⟨J₂, hJ₂⟩, f₂⟩ heq
      have hJ_eq : J₁ = J₂ := by rw [← himg J₁ hJ₁ f₁, heq, himg J₂ hJ₂ f₂]
      subst hJ_eq; congr 1; funext j
      have hmem : (⟨j.val, f₁ j⟩ : Σ i : Fin n, X i) ∈ (mkS ⟨⟨J₁, hJ₁⟩, f₂⟩).val := by
        rw [← heq]; exact Finset.mem_map.mpr ⟨j, Finset.mem_attach _ j, rfl⟩
      simp only [mkS, Finset.mem_map, Finset.mem_attach, true_and] at hmem
      obtain ⟨j', hj'⟩ := hmem; obtain ⟨hidx, hval⟩ := Sigma.mk.inj hj'
      have hj_eq : j' = j := Subtype.ext hidx
      subst hj_eq; exact (eq_of_heq hval).symm
    · let J : Finset (Fin n) := A.val.image Sigma.fst
      have hJ : J ∈ (Finset.univ : Finset (Fin n)).powersetCard k :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
          rw [Finset.card_image_of_injOn A.injOn_fst, A.card_val]⟩
      have hex : ∀ j : J, ∃ a : X j.val, (⟨j.val, a⟩ : Σ i : Fin n, X i) ∈ A.val := fun ⟨i, hi⟩ ↦ by
        obtain ⟨⟨i', a⟩, hmem, hii'⟩ := Finset.mem_image.mp hi; cases hii'; exact ⟨a, hmem⟩
      refine ⟨⟨⟨J, hJ⟩, fun j ↦ (hex j).choose⟩, IndexedJoinSimplex.ext <|
        Finset.eq_of_subset_of_card_le (fun v hv ↦ by
          simp only [mkS, Finset.mem_map, Finset.mem_attach, true_and] at hv
          obtain ⟨j, rfl⟩ := hv; exact (hex j).choose_spec)
          (by simp [mkS, A.card_val, (Finset.mem_powersetCard.mp hJ).2])⟩
  rw [← Nat.card_congr (Equiv.ofBijective mkS hbij), Nat.card_eq_fintype_card,
    Fintype.card_sigma, ← Finset.sum_attach (Finset.univ.powersetCard k)]
  refine Finset.sum_congr rfl fun ⟨J, _⟩ _ ↦ ?_
  rw [Fintype.card_pi]; exact Finset.prod_coe_sort J (fun j ↦ Fintype.card (X j))

/-- The $\mathrm{GF}(2)$-dimension of `IndexedJoinChain X k` equals
$\sum_{|J|=k} \prod_{j \in J} |X_j|$. -/
theorem finrank_indexedJoinChain_eq_sum [∀ i, Fintype (X i)] (k : ℕ) :
    Module.finrank (ZMod 2) (IndexedJoinChain X k) =
      ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ j ∈ J, Fintype.card (X j) := by
  rw [finrank_indexedJoinChain, natCard_indexedJoinSimplex]

/-- The $\mathrm{GF}(2)$-dimension of `IndexedJoinChain X n` equals $\prod_i |X_i|$. -/
theorem finrank_indexedJoinChain_top [∀ i, Fintype (X i)] :
    Module.finrank (ZMod 2) (IndexedJoinChain X n) = ∏ i : Fin n, Fintype.card (X i) := by
  rw [finrank_indexedJoinChain, ← Nat.card_congr (piEquivIndexedJoinSimplex X),
    Nat.card_eq_fintype_card, Fintype.card_pi]

end IndexedJoinChain

section IndexedJoinBoundary

variable {n : ℕ} {X : Fin n → Type*} {m : ℕ}

/-- Target chain space of $\partial_k$: the zero space at $k = 0$, and `IndexedJoinChain X m` at
$k = m + 1$. -/
@[expose, reducible]
def IndexedJoinPrevChain (X : Fin n → Type*) : ℕ → Type _
  | 0 => PEmpty →₀ ZMod 2
  | m + 1 => IndexedJoinChain X m

/-- Additive group structure on `IndexedJoinPrevChain X k`. -/
noncomputable instance instAddCommGroupIndexedJoinPrevChain (X : Fin n → Type*) :
    (k : ℕ) → AddCommGroup (IndexedJoinPrevChain X k)
  | 0 => inferInstanceAs (AddCommGroup (PEmpty →₀ ZMod 2))
  | m + 1 => inferInstanceAs (AddCommGroup (IndexedJoinChain X m))

/-- $\mathrm{GF}(2)$-module structure on `IndexedJoinPrevChain X k`. -/
noncomputable instance instModuleIndexedJoinPrevChain (X : Fin n → Type*) :
    (k : ℕ) → Module (ZMod 2) (IndexedJoinPrevChain X k)
  | 0 => inferInstanceAs (Module (ZMod 2) (PEmpty →₀ ZMod 2))
  | m + 1 => inferInstanceAs (Module (ZMod 2) (IndexedJoinChain X m))

/-- `IndexedJoinPrevChain X 0` has a unique element (the zero chain). -/
noncomputable instance instUniqueIndexedJoinPrevChainZero (X : Fin n → Type*) :
    Unique (IndexedJoinPrevChain X 0) := inferInstanceAs (Unique (PEmpty →₀ ZMod 2))

/-- When every factor `X i` is finite, `IndexedJoinPrevChain X k` is finite. -/
instance instFiniteIndexedJoinPrevChain (X : Fin n → Type*) [∀ i, Finite (X i)] :
    (k : ℕ) → Finite (IndexedJoinPrevChain X k)
  | 0 => inferInstanceAs (Finite (PEmpty →₀ ZMod 2))
  | m + 1 => inferInstanceAs (Finite (IndexedJoinChain X m))

/-- When every factor `X i` is finite, `IndexedJoinPrevChain X k` is finite-dimensional. -/
instance instModuleFiniteIndexedJoinPrevChain (X : Fin n → Type*) [∀ i, Finite (X i)] :
    (k : ℕ) → Module.Finite (ZMod 2) (IndexedJoinPrevChain X k)
  | 0 => inferInstanceAs (Module.Finite (ZMod 2) (PEmpty →₀ ZMod 2))
  | m + 1 => inferInstanceAs (Module.Finite (ZMod 2) (IndexedJoinChain X m))

/-- The $\mathrm{GF}(2)$-dimension of `IndexedJoinPrevChain X 0` equals `0`. -/
theorem finrank_indexedJoinPrevChain_zero :
    Module.finrank (ZMod 2) (IndexedJoinPrevChain X 0) = 0 := by
  rw [Module.finrank_eq_nat_card_basis
    (Finsupp.basisSingleOne : Module.Basis PEmpty (ZMod 2) (PEmpty →₀ ZMod 2))]; simp

private noncomputable def boundaryOnSimplex (A : IndexedJoinSimplex X (m + 1)) :
    IndexedJoinChain X m :=
  let _ : DecidableEq (Σ i : Fin n, X i) := Classical.decEq _
  ∑ s ∈ (A.val.powersetCard m).attach, indexedJoinBasisVec
    ⟨s.val, (Finset.mem_powersetCard.mp s.property).2,
      A.mem_or_eq_empty_of_subset (Finset.mem_powersetCard.mp s.property).1⟩

/-- The mod-$2$ simplicial boundary homomorphism $\partial_k$, vanishing at $k = 0$ and sending
$e_A$ ($|A| = m + 1$) to $\sum_{B \subset A,\,|B|=m} e_B$. -/
noncomputable def indexedJoinBoundary (X : Fin n → Type*) :
    (k : ℕ) → IndexedJoinChain X k →ₗ[ZMod 2] IndexedJoinPrevChain X k
  | 0 => 0
  | _ + 1 => Finsupp.linearCombination (ZMod 2) boundaryOnSimplex

@[simp, grind =]
theorem indexedJoinBoundary_zero : indexedJoinBoundary X 0 = 0 := (rfl)

theorem indexedJoinBoundary_succ_basisVec_apply_of_subset
    {A : IndexedJoinSimplex X (m + 1)} {B : IndexedJoinSimplex X m} (h : B.val ⊆ A.val) :
    indexedJoinBoundary X (m + 1) (indexedJoinBasisVec A) B = 1 := by
  classical
  rw [indexedJoinBoundary, indexedJoinBasisVec_def, Finsupp.linearCombination_single, one_smul]
  unfold boundaryOnSimplex
  let s₀ : {s // s ∈ A.val.powersetCard m} := ⟨B.val, Finset.mem_powersetCard.mpr ⟨h, B.card_val⟩⟩
  change evalChainAt B _ = 1; rw [map_sum, Finset.sum_eq_single s₀]
  · have hs₀ : (⟨s₀.val, (Finset.mem_powersetCard.mp s₀.property).2,
        A.mem_or_eq_empty_of_subset (Finset.mem_powersetCard.mp s₀.property).1⟩ :
          IndexedJoinSimplex X m) = B := IndexedJoinSimplex.ext rfl
    change indexedJoinBasisVec _ B = 1; rw [hs₀, indexedJoinBasisVec_apply_self]
  · exact fun s _ hs ↦ indexedJoinBasisVec_apply_of_ne fun heq ↦
      hs (Subtype.ext (congrArg (Subtype.val : IndexedJoinSimplex X m → _) heq))
  · exact fun hs₀ ↦ absurd (Finset.mem_attach _ s₀) hs₀

theorem indexedJoinBoundary_succ_basisVec_apply_of_not_subset
    {A : IndexedJoinSimplex X (m + 1)} {B : IndexedJoinSimplex X m} (h : ¬ B.val ⊆ A.val) :
    indexedJoinBoundary X (m + 1) (indexedJoinBasisVec A) B = 0 := by
  classical
  rw [indexedJoinBoundary, indexedJoinBasisVec_def, Finsupp.linearCombination_single, one_smul]
  unfold boundaryOnSimplex; change evalChainAt B _ = 0; rw [map_sum]
  exact Finset.sum_eq_zero fun s _ ↦ indexedJoinBasisVec_apply_of_ne fun heq ↦
    h ((congrArg Subtype.val heq) ▸ (Finset.mem_powersetCard.mp s.property).1)

@[grind =]
theorem indexedJoinBoundary_succ_basisVec_apply_eq_one_iff
    {A : IndexedJoinSimplex X (m + 1)} {B : IndexedJoinSimplex X m} :
    indexedJoinBoundary X (m + 1) (indexedJoinBasisVec A) B = 1 ↔ B.val ⊆ A.val := by
  by_cases h : B.val ⊆ A.val
  · simp [indexedJoinBoundary_succ_basisVec_apply_of_subset h, h]
  · simp [indexedJoinBoundary_succ_basisVec_apply_of_not_subset h, h]

@[grind =]
theorem indexedJoinBoundary_succ_basisVec_apply_eq_zero_iff
    {A : IndexedJoinSimplex X (m + 1)} {B : IndexedJoinSimplex X m} :
    indexedJoinBoundary X (m + 1) (indexedJoinBasisVec A) B = 0 ↔ ¬ B.val ⊆ A.val := by
  by_cases h : B.val ⊆ A.val
  · simp [indexedJoinBoundary_succ_basisVec_apply_of_subset h, h]
  · simp [indexedJoinBoundary_succ_basisVec_apply_of_not_subset h, h]

/-- Any `(m + 1)`-element join simplex contains only finitely many `m`-element subsimplices. -/
theorem finite_indexedJoinSimplex_subset (A : IndexedJoinSimplex X (m + 1)) :
    {B : IndexedJoinSimplex X m | B.val ⊆ A.val}.Finite := by
  classical
  exact ((A.val.powersetCard m).finite_toSet.preimage
    (f := (Subtype.val : IndexedJoinSimplex X m → _)) Subtype.val_injective.injOn).subset
    fun B hB ↦ Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨hB, IndexedJoinSimplex.card_val B⟩)

/-- On a basis vector, `indexedJoinBoundary X (m + 1)` sums `indexedJoinBasisVec B` over all
`m`-element subsimplices `B` of `A`. -/
theorem indexedJoinBoundary_succ_basisVec (A : IndexedJoinSimplex X (m + 1)) :
    indexedJoinBoundary X (m + 1) (indexedJoinBasisVec A) =
      ∑ᶠ B ∈ {B : IndexedJoinSimplex X m | B.val ⊆ A.val}, indexedJoinBasisVec B := by
  classical
  have hfin := finite_indexedJoinSimplex_subset A
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]; ext B
  change indexedJoinBoundary X (m + 1) (indexedJoinBasisVec A) B =
    evalChainAt B (∑ C ∈ hfin.toFinset, indexedJoinBasisVec C)
  rw [map_sum]
  by_cases hBA : B.val ⊆ A.val
  · rw [indexedJoinBoundary_succ_basisVec_apply_of_subset hBA, Finset.sum_eq_single B]
    · exact (indexedJoinBasisVec_apply_self B).symm
    · exact fun C _ hCB ↦ indexedJoinBasisVec_apply_of_ne hCB
    · exact fun hnot ↦ absurd (hfin.mem_toFinset.mpr hBA) hnot
  · rw [indexedJoinBoundary_succ_basisVec_apply_of_not_subset hBA]
    refine (Finset.sum_eq_zero fun C hC ↦ ?_).symm
    exact indexedJoinBasisVec_apply_of_ne fun hCB ↦ hBA (hCB ▸ hfin.mem_toFinset.mp hC)

/-- Pointwise evaluation of $\partial_{m+1}(v)$ at $B$: mod-$2$ count of simplices containing
$B$. -/
theorem indexedJoinBoundary_succ_apply_eq_ncard
    (v : IndexedJoinChain X (m + 1)) (B : IndexedJoinSimplex X m) :
    indexedJoinBoundary X (m + 1) v B =
      ({A : IndexedJoinSimplex X (m + 1) | v A ≠ 0 ∧ B.val ⊆ A.val}.ncard : ZMod 2) := by
  classical
  conv_lhs => rw [← sum_indexedJoinBasisVec v]
  change evalChainAt B
    (indexedJoinBoundary X (m + 1) (v.sum fun A c ↦ c • indexedJoinBasisVec A)) = _
  rw [Finsupp.sum, map_sum, map_sum]
  let S : Finset (IndexedJoinSimplex X (m + 1)) := v.support.filter fun A ↦ B.val ⊆ A.val
  have hset : {A : IndexedJoinSimplex X (m + 1) | v A ≠ 0 ∧ B.val ⊆ A.val} = (S : Set _) := by
    ext A; simp [S]
  rw [hset, Set.ncard_coe_finset, Finset.card_eq_sum_ones, Nat.cast_sum,
    ← Finset.sum_filter_add_sum_filter_not v.support (fun A ↦ B.val ⊆ A.val),
    Finset.sum_eq_zero (s := v.support.filter (fun A ↦ ¬ B.val ⊆ A.val)) (fun A hA ↦ by
      rw [map_smul, map_smul, smul_eq_mul]
      change v A * indexedJoinBoundary X (m + 1) (indexedJoinBasisVec A) B = 0
      rw [indexedJoinBoundary_succ_basisVec_apply_of_not_subset (Finset.mem_filter.mp hA).2,
        mul_zero]), add_zero]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  obtain ⟨hsupp, hsub⟩ := Finset.mem_filter.mp hA
  rw [map_smul, map_smul, smul_eq_mul,
    zmod2_ne_zero_iff_eq_one.mp (Finsupp.mem_support_iff.mp hsupp)]
  change 1 * indexedJoinBoundary X (m + 1) (indexedJoinBasisVec A) B = _
  rw [indexedJoinBoundary_succ_basisVec_apply_of_subset hsub, mul_one, Nat.cast_one]

/-- Composing consecutive simplicial boundary maps over `ZMod 2` yields the zero homomorphism. -/
@[simp]
theorem indexedJoinBoundary_comp_indexedJoinBoundary (X : Fin n → Type*) (m : ℕ) :
    (indexedJoinBoundary X m).comp (indexedJoinBoundary X (m + 1)) = 0 := by
  rcases m with _ | ℓ
  · rw [indexedJoinBoundary_zero, LinearMap.zero_comp]
  · refine indexedJoinChain_hom_ext fun A ↦ Finsupp.ext fun C ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, FunLike.coe_zero, Pi.zero_apply]
    rw [indexedJoinBoundary_succ_apply_eq_ncard]
    have hset :
        {B : IndexedJoinSimplex X (ℓ + 1) |
            indexedJoinBoundary X (ℓ + 2) (indexedJoinBasisVec A) B ≠ 0 ∧ C.val ⊆ B.val} =
          {B : IndexedJoinSimplex X (ℓ + 1) | B.val ⊆ A.val ∧ C.val ⊆ B.val} := by
      ext B; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ne_eq,
        indexedJoinBoundary_succ_basisVec_apply_eq_zero_iff (m := ℓ + 1), not_not]
    rw [hset]
    by_cases hCA : C.val ⊆ A.val
    · classical
      obtain ⟨u, w, huw, hsdiff⟩ := Finset.card_eq_two.mp (show (A.val \ C.val).card = 2 by
        rw [Finset.card_sdiff_of_subset hCA, A.card_val, C.card_val]; omega)
      obtain ⟨huA, huC⟩ := Finset.mem_sdiff.mp (hsdiff ▸ Finset.mem_insert_self u {w})
      obtain ⟨hwA, hwC⟩ := Finset.mem_sdiff.mp
        (hsdiff ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
      let B₁ : IndexedJoinSimplex X (ℓ + 1) :=
        ⟨insert u C.val, by rw [Finset.card_insert_of_notMem huC, C.card_val],
          A.mem_or_eq_empty_of_subset (Finset.insert_subset huA hCA)⟩
      let B₂ : IndexedJoinSimplex X (ℓ + 1) :=
        ⟨insert w C.val, by rw [Finset.card_insert_of_notMem hwC, C.card_val],
          A.mem_or_eq_empty_of_subset (Finset.insert_subset hwA hCA)⟩
      have hB₁₂ : B₁ ≠ B₂ := fun heq ↦ by
        have hu_in : u ∈ insert w C.val := by
          change u ∈ B₂.val; rw [← heq]; exact Finset.mem_insert_self u C.val
        exact (Finset.mem_insert.mp hu_in).elim huw huC
      have hpair : {B : IndexedJoinSimplex X (ℓ + 1) | B.val ⊆ A.val ∧
        C.val ⊆ B.val} = {B₁, B₂} := by
        ext B; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨hBA, hCB⟩ ↦ ?_, fun h ↦ h.elim
          (fun h ↦ h ▸ ⟨Finset.insert_subset huA hCA, Finset.subset_insert u C.val⟩)
          (fun h ↦ h ▸ ⟨Finset.insert_subset hwA hCA, Finset.subset_insert w C.val⟩)⟩
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < (B.val \ C.val).card by
          rw [Finset.card_sdiff_of_subset hCB, B.card_val, C.card_val]; omega)
        obtain ⟨hzB, hzC⟩ := Finset.mem_sdiff.mp hz
        have hB_eq : B.val = insert z C.val := (Finset.eq_of_subset_of_card_le
          (Finset.insert_subset hzB hCB)
          (by rw [Finset.card_insert_of_notMem hzC, C.card_val, B.card_val])).symm
        have hz_sdiff : z ∈ A.val \ C.val := Finset.mem_sdiff.mpr ⟨hBA hzB, hzC⟩
        rw [hsdiff, Finset.mem_insert, Finset.mem_singleton] at hz_sdiff
        exact hz_sdiff.elim (fun h ↦ Or.inl <| IndexedJoinSimplex.ext <| hB_eq.trans (h ▸ rfl))
          (fun h ↦ Or.inr <| IndexedJoinSimplex.ext <| hB_eq.trans (h ▸ rfl))
      rw [hpair, Set.ncard_pair hB₁₂]; exact ZMod.natCast_self 2
    · have hempty : {B : IndexedJoinSimplex X (ℓ + 1) | B.val ⊆ A.val ∧ C.val ⊆ B.val} = ∅ := by
        ext B; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        exact fun hBA hCB ↦ hCA (hCB.trans hBA)
      rw [hempty, Set.ncard_empty, Nat.cast_zero]

/-- Applying consecutive simplicial boundary maps to any `(m + 1)`-chain gives `0`. -/
theorem indexedJoinBoundary_indexedJoinBoundary_apply (m : ℕ) (v : IndexedJoinChain X (m + 1)) :
    indexedJoinBoundary X m (indexedJoinBoundary X (m + 1) v) = 0 :=
  LinearMap.congr_fun (indexedJoinBoundary_comp_indexedJoinBoundary X m) v

/-- The image of `indexedJoinBoundary X (m + 1)` lies in `ker (indexedJoinBoundary X m)`. -/
theorem range_indexedJoinBoundary_le_ker (X : Fin n → Type*) (m : ℕ) :
    LinearMap.range (indexedJoinBoundary X (m + 1)) ≤ LinearMap.ker (indexedJoinBoundary X m) :=
  fun _ ⟨v, hv⟩ ↦ hv ▸ indexedJoinBoundary_indexedJoinBoundary_apply m v

end IndexedJoinBoundary

end AlgebraicTopology
