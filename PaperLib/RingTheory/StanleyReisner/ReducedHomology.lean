module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Order.UpperLower.Principal
public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.Pi

/-!
# Simplicial Links and Augmented Simplicial Homology of Lower Sets

Simplicial links of lower sets `Δ : LowerSet (Set V)`, ordered faces with alternating insertion
signs, augmented simplicial cochain and chain complexes indexed by face cardinality `k : ℕ`
(`k = 0` corresponding to `∅`, i.e. reduced degree `-1`), linear equivalence between categorical
`CochainComplex` cohomology and explicit cycle/coboundary quotients, field-coefficient
chain–cochain duality, degree-`0` ($\widetilde{H}_{-1}$) characterizations, and concrete `Fin 2`
witnesses. All proofs use standard Lean axioms.

## Main declarations

- Links: `LowerSet.link`, `LowerSet.mem_link_iff`, `LowerSet.link_empty`,
  `LowerSet.empty_mem_link_iff`, `LowerSet.link_union`.
- Faces and signs: `LowerSet.OrderedFace`, `LowerSet.insertSign`, `LowerSet.insertSign_sq`,
  `LowerSet.insertSign_comm`.
- Augmented cochain complex: `LowerSet.AugCochain`, `LowerSet.augCoboundary`,
  `LowerSet.augCoboundary_single`, `LowerSet.augCoboundary_apply`,
  `LowerSet.augCoboundary_comp_augCoboundary`, `LowerSet.augCochainComplex`,
  `LowerSet.AugCochainHomology`, `LowerSet.augCochainComplexHomologyEquiv`.
- Augmented chain complex: `LowerSet.AugChain`, `LowerSet.augBoundary`,
  `LowerSet.augBoundary_single`, `LowerSet.augBoundary_comp_augBoundary`,
  `LowerSet.AugChainHomology`.
- Duality, degree `0`, and `Fin 2` witnesses: `LowerSet.augCoboundary_pairing`,
  `LowerSet.finrank_augCochainHomology_eq_finrank_augChainHomology`,
  `LowerSet.nontrivial_augCochainHomology_iff_nontrivial_augChainHomology`,
  `LowerSet.nontrivial_augChainHomology_zero_iff`,
  `LowerSet.nontrivial_augCochainHomology_zero_iff`,
  `LowerSet.finrank_augChainHomology_zero_of_eq_singleton_empty`,
  `LowerSet.subsingleton_augChainHomology_of_card_lt`, and concrete witnesses on `Fin 2`.

## References

* Lizhong Chu, Dancheng Lu, *The $a_0$-invariants of powers of a two-dimensional squarefree
  monomial ideal*, arXiv:2112.04844 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory

universe u v

namespace LowerSet

/-! ### 1. Simplicial links of lower sets -/

section Link

variable {V : Type u}

/-- The simplicial link `lk_Δ(F)` of `Δ : LowerSet (Set V)` at `F : Set V`, consisting of all
subsets `G ⊆ V` disjoint from `F` with `G ∪ F ∈ Δ`. -/
def link (Δ : LowerSet (Set V)) (F : Set V) : LowerSet (Set V) :=
  ⟨{G : Set V | Disjoint G F ∧ G ∪ F ∈ Δ},
    fun _ _ hG' hG ↦ ⟨hG.1.mono_left hG', Δ.lower (Set.union_subset_union_left F hG') hG.2⟩⟩

/-- Definitional formula for `LowerSet.link`. -/
theorem link_def (Δ : LowerSet (Set V)) (F : Set V) :
    Δ.link F =
      ⟨{G : Set V | Disjoint G F ∧ G ∪ F ∈ Δ},
        fun _ _ hG' hG ↦ ⟨hG.1.mono_left hG', Δ.lower (Set.union_subset_union_left F hG') hG.2⟩⟩ :=
  rfl

/-- Membership criterion for `LowerSet.link`: `G ∈ Δ.link F ↔ Disjoint G F ∧ G ∪ F ∈ Δ`. -/
@[simp, grind =]
theorem mem_link_iff (Δ : LowerSet (Set V)) (F G : Set V) :
    G ∈ Δ.link F ↔ Disjoint G F ∧ G ∪ F ∈ Δ := Iff.rfl

/-- The link at the empty set `∅` is `Δ` itself. -/
@[simp]
theorem link_empty (Δ : LowerSet (Set V)) : Δ.link ∅ = Δ := by ext G; simp

/-- The empty set belongs to `Δ.link F` if and only if `F ∈ Δ`. -/
theorem empty_mem_link_iff (Δ : LowerSet (Set V)) (F : Set V) : ∅ ∈ Δ.link F ↔ F ∈ Δ := by simp

/-- Iterated links at disjoint sets `F₁` and `F₂` coincide with the link at `F₁ ∪ F₂`. -/
theorem link_union (Δ : LowerSet (Set V)) {F₁ F₂ : Set V} (h : Disjoint F₁ F₂) :
    (Δ.link F₁).link F₂ = Δ.link (F₁ ∪ F₂) := by
  refine SetLike.ext fun G ↦ ?_
  simp only [mem_link_iff, Set.disjoint_union_left, Set.disjoint_union_right, Set.union_assoc]
  exact ⟨fun ⟨h2, ⟨h1, _⟩, hm⟩ ↦ ⟨⟨h1, h2⟩, by rwa [Set.union_comm F₂ F₁] at hm⟩,
    fun ⟨⟨h1, h2⟩, hm⟩ ↦ ⟨h2, ⟨h1, h.symm⟩, by rwa [Set.union_comm F₁ F₂] at hm⟩⟩

end Link

/-! ### 2. Ordered faces and alternating insertion signs -/

section OrderedFaceAndSign

variable {V : Type u}

/-- The type of `k`-element finite faces of `Δ : LowerSet (Set V)` (representing
`(k - 1)`-dimensional simplices in the augmented complex, with `k = 0` corresponding to `∅`). -/
abbrev OrderedFace (Δ : LowerSet (Set V)) (k : ℕ) : Type u :=
  {σ : Finset V // σ.card = k ∧ (σ : Set V) ∈ Δ}

/-- Alternating sign `(-1)^{|{w ∈ σ | w < v}|}` for inserting `v` into `σ` under `[LinearOrder V]`.
-/
def insertSign [LinearOrder V] (σ : Finset V) (v : V) : ℤ :=
  (-1 : ℤ) ^ (σ.filter (· < v)).card

/-- Definitional formula for `LowerSet.insertSign`. -/
theorem insertSign_def [LinearOrder V] (σ : Finset V) (v : V) :
    insertSign σ v = (-1 : ℤ) ^ (σ.filter (· < v)).card := rfl

/-- Every insertion sign squares to `1`. -/
@[simp, grind =]
theorem insertSign_sq [LinearOrder V] (σ : Finset V) (v : V) :
    insertSign σ v * insertSign σ v = 1 := by
  rw [insertSign_def, ← mul_pow]; simp

private theorem filter_insert_lt_of_lt [LinearOrder V] (σ : Finset V) {u v : V} (hlt : u < v) :
    (insert u σ).filter (· < v) = insert u (σ.filter (· < v)) := by
  ext w; simp only [Finset.mem_filter, Finset.mem_insert]
  exact ⟨fun ⟨hw, hwv⟩ ↦ hw.imp id (fun h ↦ ⟨h, hwv⟩),
    fun hw ↦ hw.elim (fun h ↦ ⟨Or.inl h, h ▸ hlt⟩) (fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩)⟩

private theorem filter_insert_lt_of_le [LinearOrder V] (σ : Finset V) {u v : V} (hle : v ≤ u) :
    (insert u σ).filter (· < v) = σ.filter (· < v) := by
  ext w; simp only [Finset.mem_filter, Finset.mem_insert]
  exact ⟨fun ⟨hw, hwv⟩ ↦ ⟨hw.resolve_left (fun h ↦ not_lt.mpr hle (h ▸ hwv)), hwv⟩,
    fun ⟨hw, hwv⟩ ↦ ⟨Or.inr hw, hwv⟩⟩

/-- Alternating sign law: inserting distinct vertices `u ≠ v` outside `σ` in opposite orders
produces opposite signs. -/
theorem insertSign_comm [LinearOrder V] (σ : Finset V) {u v : V}
    (huv : u ≠ v) (hu : u ∉ σ) (hv : v ∉ σ) :
    insertSign σ u * insertSign (insert u σ) v =
      -(insertSign σ v * insertSign (insert v σ) u) := by
  simp only [insertSign_def]
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · have hu' : u ∉ σ.filter (· < v) := fun h ↦ hu (Finset.mem_filter.mp h).1
    rw [filter_insert_lt_of_lt σ hlt, filter_insert_lt_of_le σ hlt.le,
      Finset.card_insert_of_notMem hu', pow_succ]; ring
  · have hv' : v ∉ σ.filter (· < u) := fun h ↦ hv (Finset.mem_filter.mp h).1
    rw [filter_insert_lt_of_le σ hgt.le, filter_insert_lt_of_lt σ hgt,
      Finset.card_insert_of_notMem hv', pow_succ]; ring

private theorem insertSign_erase_comm [LinearOrder V] (τ : Finset V) {u v : V}
    (hu : u ∈ τ) (hv : v ∈ τ) (huv : u ≠ v) :
    insertSign (τ.erase v) v * insertSign ((τ.erase v).erase u) u =
      -(insertSign (τ.erase u) u * insertSign ((τ.erase u).erase v) v) := by
  let σ : Finset V := (τ.erase v).erase u
  have huσ : u ∉ σ := Finset.notMem_erase u (τ.erase v)
  have hvσ : v ∉ σ := fun h ↦ Finset.notMem_erase v τ (Finset.mem_of_mem_erase h)
  have hiu : insert u σ = τ.erase v := Finset.insert_erase (Finset.mem_erase.mpr ⟨huv, hu⟩)
  have hσeq : σ = (τ.erase u).erase v := Finset.erase_right_comm
  have hiv : insert v σ = τ.erase u := by
    rw [hσeq]; exact Finset.insert_erase (Finset.mem_erase.mpr ⟨huv.symm, hv⟩)
  have hcomm := insertSign_comm σ huv huσ hvσ
  rw [hiu, hiv] at hcomm
  rw [← hσeq, mul_comm (insertSign (τ.erase v) v), mul_comm (insertSign (τ.erase u) u)]
  exact hcomm

private theorem sum_erase_erase_eq_zero [LinearOrder V] {M : Type*} [AddCommGroup M]
    (τ : Finset V) (f : Finset V → M) :
    ∑ v ∈ τ, ∑ u ∈ τ.erase v,
      (insertSign (τ.erase v) v * insertSign ((τ.erase v).erase u) u) •
        f ((τ.erase v).erase u) = 0 := by
  let g : V × V → M := fun p ↦
    (insertSign (τ.erase p.1) p.1 * insertSign ((τ.erase p.1).erase p.2) p.2) •
      f ((τ.erase p.1).erase p.2)
  have hoff : τ.offDiag = (τ ×ˢ τ).filter (fun p ↦ p.1 ≠ p.2) := by
    ext ⟨a, b⟩; simp [Finset.mem_offDiag, and_assoc]
  have hrewrite :
      (∑ v ∈ τ, ∑ u ∈ τ.erase v,
        (insertSign (τ.erase v) v * insertSign ((τ.erase v).erase u) u) •
          f ((τ.erase v).erase u)) = ∑ p ∈ τ.offDiag, g p := by
    rw [hoff, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_congr (Finset.filter_ne' τ v).symm (fun _ _ ↦ rfl), Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases huv : v = u
    · subst huv; simp
    · simp [huv, Ne.symm huv, g]
  rw [hrewrite, ← Finset.sum_filter_add_sum_filter_not τ.offDiag (fun p ↦ p.1 < p.2)]
  have hswap :
      (∑ p ∈ τ.offDiag.filter (fun p ↦ ¬ p.1 < p.2), g p) =
        ∑ p ∈ τ.offDiag.filter (fun p ↦ p.1 < p.2), g p.swap := by
    refine Finset.sum_bij (fun p _ ↦ p.swap) ?_ (fun _ _ _ _ h ↦ Prod.swap_injective h) ?_
      (fun _ _ ↦ by simp)
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
      exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, lt_of_le_of_ne (not_lt.mp hp.2) hp.1.2.2.symm⟩
    · intro q hq; simp only [Finset.mem_filter, Finset.mem_offDiag] at hq
      refine ⟨q.swap, ?_, Prod.swap_swap q⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, Prod.fst_swap, Prod.snd_swap]
      exact ⟨⟨hq.1.2.1, hq.1.1, hq.1.2.2.symm⟩, not_lt.mpr hq.2.le⟩
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_offDiag] at hp
  simp only [g, Prod.fst_swap, Prod.snd_swap]
  rw [insertSign_erase_comm τ hp.1.2.1 hp.1.1 hp.1.2.2.symm,
    Finset.erase_right_comm (a := p.1) (b := p.2), neg_smul, neg_add_cancel]

end OrderedFaceAndSign

/-! ### 3. Augmented simplicial cochain complex -/

noncomputable section AugCochainComplex

variable {V : Type u}

/-- Augmented simplicial `k`-cochains of `Δ` with coefficients in `R`: finitely supported
functions on `k`-element faces of `Δ` (`k = 0` corresponds to the empty face `∅`). -/
abbrev AugCochain (Δ : LowerSet (Set V)) (R : Type v) [Semiring R] (k : ℕ) : Type (max u v) :=
  Δ.OrderedFace k →₀ R

/-- Augmented simplicial coboundary `d^k : C̃^{k-1}(Δ; R) → C̃^k(Δ; R)`, evaluating on a
`(k + 1)`-face `τ` as the alternating sum over codimension-one subfaces `τ.erase v`. -/
def augCoboundary [LinearOrder V] [Fintype V] (Δ : LowerSet (Set V)) (R : Type v) [CommRing R]
    (k : ℕ) : Δ.AugCochain R k →ₗ[R] Δ.AugCochain R (k + 1) where
  toFun x := Finsupp.equivFunOnFinite.symm fun τ ↦
    ∑ v ∈ τ.val.attach,
      (insertSign (τ.val.erase v.val) v.val : R) *
        x ⟨τ.val.erase v.val, (by rw [Finset.card_erase_of_mem v.property, τ.property.1]; simp),
          Δ.lower (Finset.coe_subset.mpr (Finset.erase_subset v.val τ.val)) τ.property.2⟩
  map_add' x₁ x₂ := by ext τ; simp [mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    ext τ
    simp only [Finsupp.coe_equivFunOnFinite_symm, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by ring

/-- Coordinate evaluation formula for `LowerSet.augCoboundary` on a `(k + 1)`-face `τ`. -/
@[simp]
theorem augCoboundary_apply [LinearOrder V] [Fintype V] (Δ : LowerSet (Set V)) (R : Type v)
    [CommRing R] (k : ℕ) (x : Δ.AugCochain R k) (τ : Δ.OrderedFace (k + 1)) :
    Δ.augCoboundary R k x τ =
      ∑ v ∈ τ.val.attach,
        (insertSign (τ.val.erase v.val) v.val : R) *
          x ⟨τ.val.erase v.val, (by rw [Finset.card_erase_of_mem v.property, τ.property.1]; simp),
            Δ.lower (Finset.coe_subset.mpr (Finset.erase_subset v.val τ.val)) τ.property.2⟩ := rfl

/-- Evaluation of `LowerSet.augCoboundary` on a basis cochain `Finsupp.single σ 1`. -/
@[simp]
theorem augCoboundary_single [LinearOrder V] [Fintype V] (Δ : LowerSet (Set V)) (R : Type v)
    [CommRing R] (k : ℕ) [DecidablePred (· ∈ Δ)] (σ : Δ.OrderedFace k) :
    Δ.augCoboundary R k (Finsupp.single σ 1) =
      ∑ v : V,
        if hv : v ∉ σ.val ∧ ((insert v σ.val : Finset V) : Set V) ∈ Δ then
          (insertSign σ.val v : R) •
            Finsupp.single
              ⟨insert v σ.val, by rw [Finset.card_insert_of_notMem hv.1, σ.property.1], hv.2⟩ 1
        else 0 := by
  ext τ
  rw [augCoboundary_apply, sum_apply]
  let t (v : V) : R :=
    (if hv : v ∉ σ.val ∧ ((insert v σ.val : Finset V) : Set V) ∈ Δ then
      (insertSign σ.val v : R) •
        Finsupp.single
          ⟨insert v σ.val, by rw [Finset.card_insert_of_notMem hv.1, σ.property.1], hv.2⟩ (1 : R)
    else 0) τ
  have hsub : (∑ v : V, t v) = ∑ v ∈ τ.val, t v := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun v _ hvτ ↦ ?_).symm
    dsimp only [t]
    split_ifs with hv
    · have hne : τ ≠
      ⟨insert v σ.val, by rw [Finset.card_insert_of_notMem hv.1, σ.property.1], hv.2⟩ :=
        fun heq ↦ hvτ (by rw [congrArg Subtype.val heq]; exact Finset.mem_insert_self v σ.val)
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_eq_of_ne hne,
        mul_zero]
    · rfl
  change _ = ∑ v : V, t v
  rw [hsub, ← Finset.sum_attach τ.val]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  dsimp only [t]
  by_cases hσ : σ.val = τ.val.erase v.val
  · have hvσ : v.val ∉ σ.val := by rw [hσ]; exact Finset.notMem_erase v.val τ.val
    have hins : insert v.val σ.val = τ.val := by rw [hσ]; exact Finset.insert_erase v.property
    have hmem : ((insert v.val σ.val : Finset V) : Set V) ∈ Δ := by rw [hins]; exact τ.property.2
    have hface : (⟨insert v.val σ.val, by rw [Finset.card_insert_of_notMem hvσ, σ.property.1],
      hmem⟩ :
        Δ.OrderedFace (k + 1)) = τ := Subtype.ext hins
    have hσface : σ =
      ⟨τ.val.erase v.val, (by rw [Finset.card_erase_of_mem v.property, τ.property.1]; simp),
        Δ.lower (Finset.coe_subset.mpr (Finset.erase_subset v.val τ.val)) τ.property.2⟩ :=
          Subtype.ext hσ
    split_ifs with hv
    · rw [hface, ← hσface]; simp [hσ]
    · exact (hv ⟨hvσ, hmem⟩).elim
  · have hσne : (⟨τ.val.erase v.val,
        by rw [Finset.card_erase_of_mem v.property, τ.property.1]; simp,
        Δ.lower (Finset.coe_subset.mpr (Finset.erase_subset v.val τ.val)) τ.property.2⟩ :
        Δ.OrderedFace k) ≠ σ := fun h ↦ hσ (congrArg Subtype.val h).symm
    rw [Finsupp.single_eq_of_ne hσne, mul_zero]
    split_ifs with hv
    · have hne : τ ≠
      ⟨insert v.val σ.val, by rw [Finset.card_insert_of_notMem hv.1, σ.property.1], hv.2⟩ :=
        fun heq ↦ by
          have h1 : τ.val.erase v.val = (insert v.val σ.val).erase v.val :=
            congrArg (fun s : Finset V ↦ s.erase v.val) (congrArg Subtype.val heq)
          rw [Finset.erase_insert hv.1] at h1
          exact hσ h1.symm
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_eq_of_ne hne,
        mul_zero]
    · rfl

/-- The augmented simplicial coboundary squares to zero: `d^{k + 1} ∘ d^k = 0`. -/
@[simp]
theorem augCoboundary_comp_augCoboundary [LinearOrder V] [Fintype V] (Δ : LowerSet (Set V))
    (R : Type v) [CommRing R] (k : ℕ) :
    (Δ.augCoboundary R (k + 1)).comp (Δ.augCoboundary R k) = 0 := by
  classical
  apply LinearMap.ext; intro x; ext τ
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, FunLike.coe_zero, Pi.zero_apply,
    augCoboundary_apply]
  let f : Finset V → R := fun σ ↦ if h : σ.card = k ∧ (σ : Set V) ∈ Δ then x ⟨σ, h⟩ else 0
  have hsum :
      (∑ v ∈ τ.val.attach,
        (insertSign (τ.val.erase v.val) v.val : R) *
          ∑ u ∈ (τ.val.erase v.val).attach,
            (insertSign ((τ.val.erase v.val).erase u.val) u.val : R) *
              x ⟨(τ.val.erase v.val).erase u.val,
                (by rw [Finset.card_erase_of_mem u.property, Finset.card_erase_of_mem v.property,
                  τ.property.1]; simp),
                Δ.lower (Finset.coe_subset.mpr
                  ((Finset.erase_subset u.val _).trans
                    (Finset.erase_subset v.val τ.val))) τ.property.2⟩) =
      ∑ v ∈ τ.val, ∑ u ∈ τ.val.erase v,
        (insertSign (τ.val.erase v) v * insertSign ((τ.val.erase v).erase u) u) •
          f ((τ.val.erase v).erase u) := by
    rw [← Finset.sum_attach τ.val]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_attach (τ.val.erase v.val)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hcard : ((τ.val.erase v.val).erase u.val).card = k := by
      rw [Finset.card_erase_of_mem u.property, Finset.card_erase_of_mem v.property,
        τ.property.1]; simp
    have hmem : (((τ.val.erase v.val).erase u.val : Finset V) : Set V) ∈ Δ :=
      Δ.lower (Finset.coe_subset.mpr
        ((Finset.erase_subset u.val _).trans (Finset.erase_subset v.val τ.val))) τ.property.2
    simp only [f, zsmul_eq_mul, Int.cast_mul, mul_assoc]
    split_ifs with h
    · rfl
    · exact (h ⟨hcard, hmem⟩).elim
  rw [hsum]
  exact sum_erase_erase_eq_zero τ.val f

/-- The augmented simplicial cochain complex of `Δ` over `R` in `ModuleCat R`, indexed by `ℕ`
(degree `k` corresponds to `k`-element faces, i.e. reduced cohomological degree `k - 1`). -/
def augCochainComplex [LinearOrder V] [Fintype V] (Δ : LowerSet (Set V))
    (R : Type v) [CommRing R] : CochainComplex (ModuleCat.{max u v} R) ℕ :=
  CochainComplex.of (fun k ↦ ModuleCat.of R (Δ.AugCochain R k))
    (fun k ↦ ModuleCat.ofHom (Δ.augCoboundary R k)) fun k ↦ by
      rw [← ModuleCat.ofHom_comp, Δ.augCoboundary_comp_augCoboundary R k]; rfl

/-- The `k`-th object of `LowerSet.augCochainComplex` is `ModuleCat.of R (Δ.AugCochain R k)`. -/
@[simp]
theorem augCochainComplex_X [LinearOrder V] [Fintype V] (Δ : LowerSet (Set V))
    (R : Type v) [CommRing R] (k : ℕ) :
    (Δ.augCochainComplex R).X k = ModuleCat.of R (Δ.AugCochain R k) := rfl

/-- The differential `(Δ.augCochainComplex R).d k (k + 1)` is `LowerSet.augCoboundary`. -/
@[simp]
theorem augCochainComplex_d [LinearOrder V] [Fintype V] (Δ : LowerSet (Set V))
    (R : Type v) [CommRing R] (k : ℕ) :
    (Δ.augCochainComplex R).d k (k + 1) = ModuleCat.ofHom (Δ.augCoboundary R k) := by
  simp [augCochainComplex, CochainComplex.of_d]

/-- Explicit `R`-module cohomology `H̃^{k-1}(Δ; R)`: `ker(d^0)` in degree `k = 0`, and
`ker(d^{m+1}) / im(d^m)` in degree `k = m + 1`. -/
def AugCochainHomology [LinearOrder V] [Fintype V] (Δ : LowerSet (Set V))
    (R : Type v) [CommRing R] : ℕ → Type (max u v)
  | 0 => LinearMap.ker (Δ.augCoboundary R 0)
  | m + 1 =>
    LinearMap.ker (Δ.augCoboundary R (m + 1)) ⧸
      (LinearMap.range (Δ.augCoboundary R m)).comap
        (LinearMap.ker (Δ.augCoboundary R (m + 1))).subtype

/-- Definitional formula for `LowerSet.AugCochainHomology` in degree `0`. -/
theorem augCochainHomology_zero [LinearOrder V] [Fintype V] (Δ : LowerSet (Set V))
    (R : Type v) [CommRing R] :
    Δ.AugCochainHomology R 0 = LinearMap.ker (Δ.augCoboundary R 0) := rfl

/-- Definitional formula for `LowerSet.AugCochainHomology` in degree `m + 1`. -/
theorem augCochainHomology_succ [LinearOrder V] [Fintype V] (Δ : LowerSet (Set V))
    (R : Type v) [CommRing R] (m : ℕ) :
    Δ.AugCochainHomology R (m + 1) =
      (LinearMap.ker (Δ.augCoboundary R (m + 1)) ⧸
        (LinearMap.range (Δ.augCoboundary R m)).comap
          (LinearMap.ker (Δ.augCoboundary R (m + 1))).subtype) := rfl

/-- `AddCommGroup` structure on `LowerSet.AugCochainHomology`. -/
instance instAddCommGroupAugCochainHomology [LinearOrder V] [Fintype V] (Δ : LowerSet (Set V))
    (R : Type v) [CommRing R] : (k : ℕ) → AddCommGroup (Δ.AugCochainHomology R k)
  | 0 => inferInstanceAs (AddCommGroup (LinearMap.ker (Δ.augCoboundary R 0)))
  | m + 1 => inferInstanceAs (AddCommGroup
      (LinearMap.ker (Δ.augCoboundary R (m + 1)) ⧸
        (LinearMap.range (Δ.augCoboundary R m)).comap
          (LinearMap.ker (Δ.augCoboundary R (m + 1))).subtype))

/-- `R`-module structure on `LowerSet.AugCochainHomology`. -/
instance instModuleAugCochainHomology [LinearOrder V] [Fintype V] (Δ : LowerSet (Set V))
    (R : Type v) [CommRing R] : (k : ℕ) → Module R (Δ.AugCochainHomology R k)
  | 0 => inferInstanceAs (Module R (LinearMap.ker (Δ.augCoboundary R 0)))
  | m + 1 => inferInstanceAs (Module R
      (LinearMap.ker (Δ.augCoboundary R (m + 1)) ⧸
        (LinearMap.range (Δ.augCoboundary R m)).comap
          (LinearMap.ker (Δ.augCoboundary R (m + 1))).subtype))

/-- Canonical `R`-linear equivalence between the `k`-th categorical homology of
`Δ.augCochainComplex R` and the explicit module `Δ.AugCochainHomology R k`. -/
def augCochainComplexHomologyEquiv [LinearOrder V] [Fintype V] (Δ : LowerSet (Set V))
    (R : Type v) [CommRing R] :
    (k : ℕ) → ((Δ.augCochainComplex R).homology k : Type (max u v)) ≃ₗ[R]
      Δ.AugCochainHomology R k
  | 0 =>
    let C := Δ.augCochainComplex R
    let S' := C.sc' 0 0 1
    let e0 : C.homology 0 ≅ S'.moduleCatLeftHomologyData.H :=
      ShortComplex.homologyMapIso (C.isoSc' 0 0 1 (by simp) (by simp)) ≪≫ S'.moduleCatHomologyIso
    have hbot : LinearMap.range S'.moduleCatToCycles = ⊥ := by
      rw [Submodule.eq_bot_iff]; rintro ⟨y, _⟩ ⟨w, hw⟩; apply Subtype.ext; change y = 0
      have h0 : C.d 0 0 = 0 := C.shape 0 0 (by simp)
      have hw' : (C.d 0 0).hom w = y := congrArg Subtype.val hw
      rw [← hw', h0]; rfl
    have hker : S'.g.hom.ker = LinearMap.ker (Δ.augCoboundary R 0) := by
      change LinearMap.ker (C.d 0 1).hom = _; rw [augCochainComplex_d]; rfl
    e0.toLinearEquiv.trans
      ((Submodule.quotEquivOfEqBot _ hbot).trans (LinearEquiv.ofEq _ _ hker))
  | m + 1 =>
    let C := Δ.augCochainComplex R
    let S' := C.sc' m (m + 1) (m + 2)
    let e0 : C.homology (m + 1) ≅ S'.moduleCatLeftHomologyData.H :=
      ShortComplex.homologyMapIso (C.isoSc' m (m + 1) (m + 2) (by simp) (by simp)) ≪≫
        S'.moduleCatHomologyIso
    have hker : S'.g.hom.ker = LinearMap.ker (Δ.augCoboundary R (m + 1)) := by
      change LinearMap.ker (C.d (m + 1) (m + 2)).hom = _; rw [augCochainComplex_d]; rfl
    let fK : (S'.g.hom.ker : Type (max u v)) ≃ₗ[R] LinearMap.ker (Δ.augCoboundary R (m + 1)) :=
      LinearEquiv.ofEq _ _ hker
    e0.toLinearEquiv.trans (Submodule.Quotient.equiv _ _ fK (by
      ext ⟨y, hy⟩
      simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_comap, Submodule.coe_subtype]
      constructor
      · rintro ⟨⟨x, _⟩, ⟨w, hw⟩, hxy⟩
        have hw' : (C.d m (m + 1)).hom w = x := congrArg Subtype.val hw
        rw [augCochainComplex_d] at hw'
        exact ⟨w, hw'.trans (congrArg Subtype.val hxy)⟩
      · rintro ⟨w, hw⟩
        refine ⟨⟨y, by rw [hker]; exact hy⟩, ⟨w, Subtype.ext ?_⟩, Subtype.ext rfl⟩
        change (C.d m (m + 1)).hom w = y; rw [augCochainComplex_d]; exact hw))

end AugCochainComplex

/-! ### 4. Augmented simplicial chain complex -/

noncomputable section AugChainComplex

variable {V : Type u}

/-- Augmented simplicial `k`-chains of `Δ` with coefficients in `R`: finitely supported functions
on `k`-element faces of `Δ` (`k = 0` corresponds to the empty face `∅`). -/
abbrev AugChain (Δ : LowerSet (Set V)) (R : Type v) [Semiring R] (k : ℕ) : Type (max u v) :=
  Δ.OrderedFace k →₀ R

/-- Augmented simplicial boundary `∂_k : C̃_k(Δ; R) → C̃_{k-1}(Δ; R)`, sending each `(k + 1)`-face
`τ` to the alternating sum of its codimension-one faces `τ.erase v`. -/
def augBoundary [LinearOrder V] (Δ : LowerSet (Set V)) (R : Type v) [CommRing R] (k : ℕ) :
    Δ.AugChain R (k + 1) →ₗ[R] Δ.AugChain R k :=
  Finsupp.linearCombination R fun τ : Δ.OrderedFace (k + 1) ↦
    ∑ v ∈ τ.val.attach,
      (insertSign (τ.val.erase v.val) v.val : R) •
        Finsupp.single
          ⟨τ.val.erase v.val, (by rw [Finset.card_erase_of_mem v.property, τ.property.1]; simp),
            Δ.lower (Finset.coe_subset.mpr (Finset.erase_subset v.val τ.val)) τ.property.2⟩ 1

/-- Evaluation of `LowerSet.augBoundary` on a basis chain `Finsupp.single τ 1`. -/
@[simp]
theorem augBoundary_single [LinearOrder V] (Δ : LowerSet (Set V)) (R : Type v) [CommRing R]
    (k : ℕ) (τ : Δ.OrderedFace (k + 1)) :
    Δ.augBoundary R k (Finsupp.single τ 1) =
      ∑ v ∈ τ.val.attach,
        (insertSign (τ.val.erase v.val) v.val : R) •
          Finsupp.single
            ⟨τ.val.erase v.val, (by rw [Finset.card_erase_of_mem v.property, τ.property.1]; simp),
              Δ.lower (Finset.coe_subset.mpr (Finset.erase_subset v.val τ.val)) τ.property.2⟩ 1 :=
                by
  simp [augBoundary]

/-- The augmented simplicial boundary squares to zero: `∂_k ∘ ∂_{k + 1} = 0`. -/
@[simp]
theorem augBoundary_comp_augBoundary [LinearOrder V] (Δ : LowerSet (Set V)) (R : Type v)
    [CommRing R] (k : ℕ) :
    (Δ.augBoundary R k).comp (Δ.augBoundary R (k + 1)) = 0 := by
  classical
  apply Finsupp.lhom_ext'; intro τ; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply,
    augBoundary_single, map_sum, map_smul]
  let f : Finset V → Δ.AugChain R k := fun σ ↦
    if h : σ.card = k ∧ (σ : Set V) ∈ Δ then Finsupp.single ⟨σ, h⟩ 1 else 0
  have hsum :
      (∑ v ∈ τ.val.attach,
        (insertSign (τ.val.erase v.val) v.val : R) •
          ∑ u ∈ (τ.val.erase v.val).attach,
            (insertSign ((τ.val.erase v.val).erase u.val) u.val : R) •
              Finsupp.single
                ⟨(τ.val.erase v.val).erase u.val,
                  (by rw [Finset.card_erase_of_mem u.property, Finset.card_erase_of_mem v.property,
                    τ.property.1]; simp),
                  Δ.lower (Finset.coe_subset.mpr
                    ((Finset.erase_subset u.val _).trans
                      (Finset.erase_subset v.val τ.val))) τ.property.2⟩ 1) =
      ∑ v ∈ τ.val, ∑ u ∈ τ.val.erase v,
        (insertSign (τ.val.erase v) v * insertSign ((τ.val.erase v).erase u) u) •
          f ((τ.val.erase v).erase u) := by
    rw [← Finset.sum_attach τ.val]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.smul_sum, ← Finset.sum_attach (τ.val.erase v.val)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hcard : ((τ.val.erase v.val).erase u.val).card = k := by
      rw [Finset.card_erase_of_mem u.property, Finset.card_erase_of_mem v.property,
        τ.property.1]; simp
    have hmem : (((τ.val.erase v.val).erase u.val : Finset V) : Set V) ∈ Δ :=
      Δ.lower (Finset.coe_subset.mpr
        ((Finset.erase_subset u.val _).trans (Finset.erase_subset v.val τ.val))) τ.property.2
    simp only [f, Int.cast_smul_eq_zsmul R, smul_smul]
    split_ifs with h
    · rfl
    · exact (h ⟨hcard, hmem⟩).elim
  rw [hsum]
  exact sum_erase_erase_eq_zero τ.val f

/-- Explicit `R`-module homology `H̃_{k-1}(Δ; R)`: `C̃_{-1}(Δ; R) / im(∂_0)` in degree `k = 0`,
and `ker(∂_m) / im(∂_{m+1})` in degree `k = m + 1`. -/
def AugChainHomology [LinearOrder V] (Δ : LowerSet (Set V)) (R : Type v) [CommRing R] :
    ℕ → Type (max u v)
  | 0 => Δ.AugChain R 0 ⧸ LinearMap.range (Δ.augBoundary R 0)
  | m + 1 =>
    LinearMap.ker (Δ.augBoundary R m) ⧸
      (LinearMap.range (Δ.augBoundary R (m + 1))).comap
        (LinearMap.ker (Δ.augBoundary R m)).subtype

/-- Definitional formula for `LowerSet.AugChainHomology` in degree `0`. -/
theorem augChainHomology_zero [LinearOrder V] (Δ : LowerSet (Set V)) (R : Type v) [CommRing R] :
    Δ.AugChainHomology R 0 = (Δ.AugChain R 0 ⧸ LinearMap.range (Δ.augBoundary R 0)) := rfl

/-- Definitional formula for `LowerSet.AugChainHomology` in degree `m + 1`. -/
theorem augChainHomology_succ [LinearOrder V] (Δ : LowerSet (Set V)) (R : Type v) [CommRing R]
    (m : ℕ) :
    Δ.AugChainHomology R (m + 1) =
      (LinearMap.ker (Δ.augBoundary R m) ⧸
        (LinearMap.range (Δ.augBoundary R (m + 1))).comap
          (LinearMap.ker (Δ.augBoundary R m)).subtype) := rfl

/-- `AddCommGroup` structure on `LowerSet.AugChainHomology`. -/
instance instAddCommGroupAugChainHomology [LinearOrder V] (Δ : LowerSet (Set V))
    (R : Type v) [CommRing R] : (k : ℕ) → AddCommGroup (Δ.AugChainHomology R k)
  | 0 => inferInstanceAs (AddCommGroup (Δ.AugChain R 0 ⧸ LinearMap.range (Δ.augBoundary R 0)))
  | m + 1 => inferInstanceAs (AddCommGroup
      (LinearMap.ker (Δ.augBoundary R m) ⧸
        (LinearMap.range (Δ.augBoundary R (m + 1))).comap
          (LinearMap.ker (Δ.augBoundary R m)).subtype))

/-- `R`-module structure on `LowerSet.AugChainHomology`. -/
instance instModuleAugChainHomology [LinearOrder V] (Δ : LowerSet (Set V))
    (R : Type v) [CommRing R] : (k : ℕ) → Module R (Δ.AugChainHomology R k)
  | 0 => inferInstanceAs (Module R (Δ.AugChain R 0 ⧸ LinearMap.range (Δ.augBoundary R 0)))
  | m + 1 => inferInstanceAs (Module R
      (LinearMap.ker (Δ.augBoundary R m) ⧸
        (LinearMap.range (Δ.augBoundary R (m + 1))).comap
          (LinearMap.ker (Δ.augBoundary R m)).subtype))

end AugChainComplex

/-! ### 5. Chain–cochain duality and degree-0 (`H̃_{-1}`) characterizations -/

noncomputable section DualityAndDegreeZero

variable {V : Type u}

/-- Exact transpose pairing between `LowerSet.augCoboundary` and `LowerSet.augBoundary` under the
canonical finite-dimensional face dot product. -/
theorem augCoboundary_pairing [LinearOrder V] [Fintype V] (Δ : LowerSet (Set V))
    (R : Type v) [CommRing R] (k : ℕ)
    [Fintype (Δ.OrderedFace k)] [Fintype (Δ.OrderedFace (k + 1))]
    (x : Δ.AugCochain R k) (y : Δ.AugChain R (k + 1)) :
    ∑ σ : Δ.OrderedFace (k + 1), (Δ.augCoboundary R k x) σ * y σ =
      ∑ τ : Δ.OrderedFace k, x τ * (Δ.augBoundary R k y) τ := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y₁ y₂ h₁ h₂ =>
    simp only [FunLike.coe_add, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib, h₁, h₂]
  | single σ c =>
    have hsingle : Finsupp.single σ c = c • Finsupp.single σ 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have hlhs :
        (∑ σ' : Δ.OrderedFace (k + 1), (Δ.augCoboundary R k x) σ' * (Finsupp.single σ c) σ') =
        (Δ.augCoboundary R k x) σ * c := by
      rw [Finset.sum_eq_single σ]
      · simp
      · intro σ' _ hne; rw [Finsupp.single_eq_of_ne hne, mul_zero]
      · simp
    rw [hlhs, hsingle, map_smul, augBoundary_single, augCoboundary_apply, Finset.sum_mul]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, sum_apply,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    let τ₀ : Δ.OrderedFace k :=
      ⟨σ.val.erase v.val, (by rw [Finset.card_erase_of_mem v.property, σ.property.1]; simp),
        Δ.lower (Finset.coe_subset.mpr (Finset.erase_subset v.val σ.val)) σ.property.2⟩
    rw [Finset.sum_eq_single τ₀]
    · simp only [τ₀, Finsupp.single_eq_same, mul_one]; ring
    · intro τ _ hne; rw [Finsupp.single_eq_of_ne hne, mul_zero, mul_zero, mul_zero]
    · simp

private def faceDotEquiv (Δ : LowerSet (Set V)) (K : Type v) [Field K] (m : ℕ)
    [Fintype (Δ.OrderedFace m)] :
    Δ.AugChain K m ≃ₗ[K] Module.Dual K (Δ.AugCochain K m) where
  toFun y :=
    { toFun := fun x ↦ ∑ σ : Δ.OrderedFace m, x σ * y σ
      map_add' := fun _ _ ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [mul_assoc, Finset.mul_sum] }
  invFun φ := Finsupp.equivFunOnFinite.symm fun σ ↦ φ (Finsupp.single σ 1)
  map_add' _ _ := by apply LinearMap.ext; intro x; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c y := by
    apply LinearMap.ext; intro x
    simp only [LinearMap.coe_mk, AddHom.coe_mk, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      LinearMap.smul_apply, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ by ring
  left_inv y := by
    ext σ
    simp only [Finsupp.coe_equivFunOnFinite_symm, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single σ]
    · simp
    · intro τ _ hne; rw [Finsupp.single_eq_of_ne hne, zero_mul]
    · simp
  right_inv φ := by
    apply LinearMap.ext; intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x₁ x₂ h₁ h₂ =>
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add] at h₁ h₂ ⊢
      rw [← h₁, ← h₂]
    | single σ c =>
      have hsingle : Finsupp.single σ c = c • Finsupp.single σ 1 := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Finsupp.coe_equivFunOnFinite_symm]
      rw [Finset.sum_eq_single σ]
      · rw [Finsupp.single_eq_same, hsingle, map_smul, smul_eq_mul]
      · intro τ _ hne; rw [Finsupp.single_eq_of_ne hne, zero_mul]
      · simp

private theorem finrank_range_augCoboundary_eq_finrank_range_augBoundary
    [LinearOrder V] [Fintype V] (Δ : LowerSet (Set V)) (K : Type v) [Field K] (k : ℕ) :
    Module.finrank K (LinearMap.range (Δ.augCoboundary K k)) =
      Module.finrank K (LinearMap.range (Δ.augBoundary K k)) := by
  classical
  have hsq :
      (Δ.augCoboundary K k).dualMap.comp (faceDotEquiv Δ K (k + 1)).toLinearMap =
        (faceDotEquiv Δ K k).toLinearMap.comp (Δ.augBoundary K k) := by
    apply LinearMap.ext; intro y; apply LinearMap.ext; intro x
    simpa [faceDotEquiv, LinearMap.dualMap_apply] using Δ.augCoboundary_pairing K k x y
  have hr1 :
      LinearMap.range ((Δ.augCoboundary K k).dualMap.comp (faceDotEquiv Δ K (k + 1)).toLinearMap) =
        LinearMap.range (Δ.augCoboundary K k).dualMap :=
    LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr (faceDotEquiv Δ K (k + 1)).surjective)
  have hr2 :
      Module.finrank K
          (LinearMap.range ((faceDotEquiv Δ K k).toLinearMap.comp (Δ.augBoundary K k))) =
        Module.finrank K (LinearMap.range (Δ.augBoundary K k)) := by
    rw [LinearMap.range_comp]
    exact (Submodule.equivMapOfInjective _ (faceDotEquiv Δ K k).injective _).symm.finrank_eq
  rw [← LinearMap.finrank_range_dualMap_eq_finrank_range (Δ.augCoboundary K k), ← hr1, hsq, hr2]

private theorem finrank_comap_range_of_comp_eq_zero {K : Type v} [Field K]
    {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    [AddCommGroup M₃] [Module K M₃] (f : M₁ →ₗ[K] M₂) (g : M₂ →ₗ[K] M₃) (h : g.comp f = 0) :
    Module.finrank K ((LinearMap.range f).comap (LinearMap.ker g).subtype) =
      Module.finrank K (LinearMap.range f) :=
  ((Submodule.equivMapOfInjective _ (Submodule.subtype_injective _) _).trans
    (LinearEquiv.ofEq _ _ (by
      rw [Submodule.map_comap_subtype,
        inf_eq_right.mpr (LinearMap.range_le_ker_iff.mpr h)]))).finrank_eq

/-- Over a field `K` on a finite linearly ordered vertex type `V`, augmented simplicial
cohomology and homology have equal dimension in every degree `k`. -/
theorem finrank_augCochainHomology_eq_finrank_augChainHomology
    [LinearOrder V] [Fintype V] (Δ : LowerSet (Set V)) (K : Type v) [Field K] (k : ℕ) :
    Module.finrank K (Δ.AugCochainHomology K k) =
      Module.finrank K (Δ.AugChainHomology K k) := by
  cases k with
  | zero =>
    have hdim : Module.finrank K (Δ.AugCochain K 0) = Module.finrank K (Δ.AugChain K 0) := rfl
    have h1 := LinearMap.finrank_range_add_finrank_ker (Δ.augCoboundary K 0)
    have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.range (Δ.augBoundary K 0))
    have hr := finrank_range_augCoboundary_eq_finrank_range_augBoundary Δ K 0
    change Module.finrank K (LinearMap.ker (Δ.augCoboundary K 0)) =
      Module.finrank K (Δ.AugChain K 0 ⧸ LinearMap.range (Δ.augBoundary K 0))
    omega
  | succ m =>
    have hdim :
        Module.finrank K (Δ.AugCochain K (m + 1)) = Module.finrank K (Δ.AugChain K (m + 1)) := rfl
    have h1 := LinearMap.finrank_range_add_finrank_ker (Δ.augCoboundary K (m + 1))
    have h2 := Submodule.finrank_quotient_add_finrank
      ((LinearMap.range (Δ.augCoboundary K m)).comap
        (LinearMap.ker (Δ.augCoboundary K (m + 1))).subtype)
    have hBco := finrank_comap_range_of_comp_eq_zero _ _ (Δ.augCoboundary_comp_augCoboundary K m)
    have h3 := LinearMap.finrank_range_add_finrank_ker (Δ.augBoundary K m)
    have h4 := Submodule.finrank_quotient_add_finrank
      ((LinearMap.range (Δ.augBoundary K (m + 1))).comap
        (LinearMap.ker (Δ.augBoundary K m)).subtype)
    have hBch := finrank_comap_range_of_comp_eq_zero _ _ (Δ.augBoundary_comp_augBoundary K m)
    have hr0 := finrank_range_augCoboundary_eq_finrank_range_augBoundary Δ K m
    have hr1 := finrank_range_augCoboundary_eq_finrank_range_augBoundary Δ K (m + 1)
    change Module.finrank K (LinearMap.ker (Δ.augCoboundary K (m + 1)) ⧸
        (LinearMap.range (Δ.augCoboundary K m)).comap
          (LinearMap.ker (Δ.augCoboundary K (m + 1))).subtype) =
      Module.finrank K (LinearMap.ker (Δ.augBoundary K m) ⧸
        (LinearMap.range (Δ.augBoundary K (m + 1))).comap
          (LinearMap.ker (Δ.augBoundary K m)).subtype)
    omega

/-- Finite-dimensionality of `LowerSet.AugCochainHomology` over a field on a finite vertex type. -/
instance instFiniteAugCochainHomology [LinearOrder V] [Fintype V] (Δ : LowerSet (Set V))
    (K : Type v) [Field K] : (k : ℕ) → Module.Finite K (Δ.AugCochainHomology K k)
  | 0 => inferInstanceAs (Module.Finite K (LinearMap.ker (Δ.augCoboundary K 0)))
  | m + 1 => inferInstanceAs (Module.Finite K
      (LinearMap.ker (Δ.augCoboundary K (m + 1)) ⧸
        (LinearMap.range (Δ.augCoboundary K m)).comap
          (LinearMap.ker (Δ.augCoboundary K (m + 1))).subtype))

/-- Finite-dimensionality of `LowerSet.AugChainHomology` over a field on a finite vertex type. -/
instance instFiniteAugChainHomology [LinearOrder V] [Finite V] (Δ : LowerSet (Set V))
    (K : Type v) [Field K] : (k : ℕ) → Module.Finite K (Δ.AugChainHomology K k)
  | 0 => by
    let := Fintype.ofFinite V
    exact inferInstanceAs (Module.Finite K (Δ.AugChain K 0 ⧸ LinearMap.range (Δ.augBoundary K 0)))
  | m + 1 => by
    let := Fintype.ofFinite V
    exact inferInstanceAs (Module.Finite K
      (LinearMap.ker (Δ.augBoundary K m) ⧸
        (LinearMap.range (Δ.augBoundary K (m + 1))).comap
          (LinearMap.ker (Δ.augBoundary K m)).subtype))

/-- Over a field `K` on a finite linearly ordered vertex type `V`, augmented simplicial
cohomology in degree `k` is nontrivial iff augmented simplicial homology in degree `k` is. -/
theorem nontrivial_augCochainHomology_iff_nontrivial_augChainHomology
    [LinearOrder V] [Fintype V] (Δ : LowerSet (Set V)) (K : Type v) [Field K] (k : ℕ) :
    Nontrivial (Δ.AugCochainHomology K k) ↔ Nontrivial (Δ.AugChainHomology K k) := by
  rw [← Module.finrank_pos_iff (R := K),
    Δ.finrank_augCochainHomology_eq_finrank_augChainHomology K k,
    Module.finrank_pos_iff (R := K)]

private theorem subsingleton_augChainHomology_of_isEmpty [LinearOrder V] (Δ : LowerSet (Set V))
    (R : Type v) [CommRing R] {k : ℕ} (h : IsEmpty (Δ.OrderedFace k)) :
    Subsingleton (Δ.AugChainHomology R k) := by
  cases k with
  | zero =>
    change Subsingleton (Δ.AugChain R 0 ⧸ LinearMap.range (Δ.augBoundary R 0))
    have : Subsingleton (Δ.AugChain R 0) := inferInstance
    infer_instance
  | succ m =>
    change Subsingleton (LinearMap.ker (Δ.augBoundary R m) ⧸
      (LinearMap.range (Δ.augBoundary R (m + 1))).comap (LinearMap.ker (Δ.augBoundary R m)).subtype)
    have : Subsingleton (Δ.AugChain R (m + 1)) := inferInstance
    infer_instance

private theorem subsingleton_augCochainHomology_of_isEmpty [LinearOrder V] [Fintype V]
    (Δ : LowerSet (Set V)) (R : Type v) [CommRing R] {k : ℕ} (h : IsEmpty (Δ.OrderedFace k)) :
    Subsingleton (Δ.AugCochainHomology R k) := by
  cases k with
  | zero =>
    change Subsingleton (LinearMap.ker (Δ.augCoboundary R 0))
    have : Subsingleton (Δ.AugCochain R 0) := inferInstance
    infer_instance
  | succ m =>
    change Subsingleton (LinearMap.ker (Δ.augCoboundary R (m + 1)) ⧸
      (LinearMap.range (Δ.augCoboundary R m)).comap
        (LinearMap.ker (Δ.augCoboundary R (m + 1))).subtype)
    have : Subsingleton (Δ.AugCochain R (m + 1)) := inferInstance
    infer_instance

private theorem isEmpty_orderedFace_one_of_eq_singleton_empty {Δ : LowerSet (Set V)}
    (hΔ : (Δ : Set (Set V)) = {∅}) : IsEmpty (Δ.OrderedFace 1) :=
  ⟨fun τ ↦ by
    have hτ : τ.val = ∅ := Finset.coe_eq_empty.mp (Set.mem_singleton_iff.mp (hΔ ▸ τ.property.2))
    have hcard := τ.property.1; rw [hτ, Finset.card_empty] at hcard; exact Nat.zero_ne_one hcard⟩

private theorem singleton_attach_eq (v : V) :
    ({v} : Finset V).attach = {⟨v, Finset.mem_singleton_self v⟩} := by
  ext ⟨w, hw⟩
  simp [Finset.mem_singleton.mp hw]

/-- Degree-`0` (`H̃_{-1}`) characterization for augmented chain homology: `Δ.AugChainHomology R 0`
is nontrivial if and only if `Δ` is the empty complex `{∅}`. -/
theorem nontrivial_augChainHomology_zero_iff [LinearOrder V] (Δ : LowerSet (Set V))
    (R : Type v) [CommRing R] [Nontrivial R] :
    Nontrivial (Δ.AugChainHomology R 0) ↔ (Δ : Set (Set V)) = {∅} := by
  constructor
  · intro hnt
    by_cases hmem0 : (∅ : Set V) ∈ Δ
    · ext S; simp only [SetLike.mem_coe, Set.mem_singleton_iff]
      refine ⟨fun hS ↦ ?_, fun h ↦ h ▸ hmem0⟩
      by_contra hne
      obtain ⟨v, hv⟩ := Set.ne_empty_iff_nonempty.mp hne
      have hvΔ : (({v} : Finset V) : Set V) ∈ Δ := by
        rw [Finset.coe_singleton]; exact Δ.lower (Set.singleton_subset_iff.mpr hv) hS
      let τ : Δ.OrderedFace 1 := ⟨{v}, Finset.card_singleton v, hvΔ⟩
      let e₀ : Δ.OrderedFace 0 := ⟨∅, rfl, by simpa using hmem0⟩
      have htop : LinearMap.range (Δ.augBoundary R 0) = ⊤ := by
        rw [eq_top_iff]; intro x _
        have hx : x = x e₀ • Finsupp.single e₀ 1 := by
          ext σ; have hσ : σ = e₀ :=
            Subtype.ext (Finset.card_eq_zero.mp σ.property.1); subst hσ; simp
        rw [hx]
        refine Submodule.smul_mem _ _ ⟨Finsupp.single τ 1, ?_⟩
        rw [augBoundary_single]
        have hface : (⟨({v} : Finset V).erase v,
            (by rw [Finset.card_erase_of_mem (Finset.mem_singleton_self v),
              Finset.card_singleton]),
            Δ.lower (Finset.coe_subset.mpr (Finset.erase_subset v {v})) hvΔ⟩ :
            Δ.OrderedFace 0) = e₀ := Subtype.ext (Finset.erase_singleton v)
        change ∑ w ∈ ({v} : Finset V).attach, _ = _
        rw [singleton_attach_eq v, Finset.sum_singleton, hface]
        simp [insertSign_def, τ]
      have hsub : Subsingleton (Δ.AugChainHomology R 0) := by
        change Subsingleton (Δ.AugChain R 0 ⧸ LinearMap.range (Δ.augBoundary R 0))
        rw [htop]; exact Submodule.Quotient.subsingleton_iff.mpr rfl
      exact not_nontrivial_iff_subsingleton.mpr hsub hnt
    · exact absurd hnt (not_nontrivial_iff_subsingleton.mpr
        (subsingleton_augChainHomology_of_isEmpty Δ R ⟨fun σ ↦ by
          have hσ := σ.property.2
          rw [Finset.card_eq_zero.mp σ.property.1, Finset.coe_empty] at hσ
          exact hmem0 hσ⟩))
  · intro hΔ
    have hmem0 : (∅ : Set V) ∈ Δ := by rw [← SetLike.mem_coe, hΔ]; rfl
    have hempty : IsEmpty (Δ.OrderedFace 1) := isEmpty_orderedFace_one_of_eq_singleton_empty hΔ
    have hbot : LinearMap.range (Δ.augBoundary R 0) = ⊥ := by
      rw [Submodule.eq_bot_iff]; rintro y ⟨x, rfl⟩; rw [Subsingleton.elim x 0, map_zero]
    let e₀ : Δ.OrderedFace 0 := ⟨∅, rfl, by simpa using hmem0⟩
    have hne :
        (Submodule.Quotient.mk (Finsupp.single e₀ (1 : R)) : Δ.AugChainHomology R 0) ≠ 0 := by
      change (Submodule.Quotient.mk (Finsupp.single e₀ (1 : R)) :
        Δ.AugChain R 0 ⧸ LinearMap.range (Δ.augBoundary R 0)) ≠ 0
      rw [Ne, Submodule.Quotient.mk_eq_zero, hbot, Submodule.mem_bot]
      exact Finsupp.single_ne_zero.mpr one_ne_zero
    exact ⟨⟨Submodule.Quotient.mk (Finsupp.single e₀ (1 : R)), 0, hne⟩⟩

/-- Degree-`0` (`H̃^{-1}`) characterization for augmented cochain cohomology:
`Δ.AugCochainHomology R 0` is nontrivial if and only if `Δ` is the empty complex `{∅}`. -/
theorem nontrivial_augCochainHomology_zero_iff [LinearOrder V] [Fintype V] (Δ : LowerSet (Set V))
    (R : Type v) [CommRing R] [Nontrivial R] :
    Nontrivial (Δ.AugCochainHomology R 0) ↔ (Δ : Set (Set V)) = {∅} := by
  constructor
  · intro hnt
    by_cases hmem0 : (∅ : Set V) ∈ Δ
    · ext S; simp only [SetLike.mem_coe, Set.mem_singleton_iff]
      refine ⟨fun hS ↦ ?_, fun h ↦ h ▸ hmem0⟩
      by_contra hne
      obtain ⟨v, hv⟩ := Set.ne_empty_iff_nonempty.mp hne
      have hvΔ : (({v} : Finset V) : Set V) ∈ Δ := by
        rw [Finset.coe_singleton]; exact Δ.lower (Set.singleton_subset_iff.mpr hv) hS
      let τ : Δ.OrderedFace 1 := ⟨{v}, Finset.card_singleton v, hvΔ⟩
      let e₀ : Δ.OrderedFace 0 := ⟨∅, rfl, by simpa using hmem0⟩
      have hsub : Subsingleton (Δ.AugCochainHomology R 0) := by
        refine ⟨fun x y ↦ Subtype.ext ?_⟩
        ext σ; have hσ : σ = e₀ := Subtype.ext (Finset.card_eq_zero.mp σ.property.1); subst hσ
        have eval_eq : ∀ z : Δ.AugCochainHomology R 0, z.val e₀ = 0 := fun z ↦ by
          have hz : Δ.augCoboundary R 0 z.val τ = 0 := by rw [LinearMap.mem_ker.mp z.property]; rfl
          have hface : (⟨({v} : Finset V).erase v,
              (by rw [Finset.card_erase_of_mem (Finset.mem_singleton_self v),
                Finset.card_singleton]),
              Δ.lower (Finset.coe_subset.mpr (Finset.erase_subset v {v})) hvΔ⟩ :
              Δ.OrderedFace 0) = e₀ := Subtype.ext (Finset.erase_singleton v)
          rw [augCoboundary_apply] at hz
          change ∑ w ∈ ({v} : Finset V).attach, _ = 0 at hz
          rw [singleton_attach_eq v, Finset.sum_singleton, hface] at hz
          simpa [insertSign_def, τ] using hz
        rw [eval_eq x, eval_eq y]
      exact not_nontrivial_iff_subsingleton.mpr hsub hnt
    · exact absurd hnt (not_nontrivial_iff_subsingleton.mpr
        (subsingleton_augCochainHomology_of_isEmpty Δ R ⟨fun σ ↦ by
          have hσ := σ.property.2
          rw [Finset.card_eq_zero.mp σ.property.1, Finset.coe_empty] at hσ
          exact hmem0 hσ⟩))
  · intro hΔ
    have hmem0 : (∅ : Set V) ∈ Δ := by rw [← SetLike.mem_coe, hΔ]; rfl
    have hempty : IsEmpty (Δ.OrderedFace 1) := isEmpty_orderedFace_one_of_eq_singleton_empty hΔ
    let e₀ : Δ.OrderedFace 0 := ⟨∅, rfl, by simpa using hmem0⟩
    let z : Δ.AugCochainHomology R 0 :=
      ⟨Finsupp.single e₀ (1 : R), LinearMap.mem_ker.mpr (Subsingleton.elim _ 0)⟩
    exact ⟨⟨z, 0, fun h ↦ Finsupp.single_ne_zero.mpr one_ne_zero (congrArg Subtype.val h)⟩⟩

/-- For the empty complex `{∅}`, the degree-`0` (`H̃_{-1}`) augmented chain homology over a field
`K` has dimension `1`. -/
theorem finrank_augChainHomology_zero_of_eq_singleton_empty
    [LinearOrder V] (Δ : LowerSet (Set V)) (K : Type v) [Field K]
    (hΔ : (Δ : Set (Set V)) = {∅}) :
    Module.finrank K (Δ.AugChainHomology K 0) = 1 := by
  have hmem0 : (∅ : Set V) ∈ Δ := by rw [← SetLike.mem_coe, hΔ]; rfl
  have hempty : IsEmpty (Δ.OrderedFace 1) := isEmpty_orderedFace_one_of_eq_singleton_empty hΔ
  have hbot : LinearMap.range (Δ.augBoundary K 0) = ⊥ := by
    rw [Submodule.eq_bot_iff]; rintro y ⟨x, rfl⟩; rw [Subsingleton.elim x 0, map_zero]
  have : Subsingleton (Δ.OrderedFace 0) :=
    ⟨fun a b ↦ Subtype.ext (by rw [Finset.card_eq_zero.mp a.property.1,
      Finset.card_eq_zero.mp b.property.1])⟩
  let e₀ : Δ.OrderedFace 0 := ⟨∅, rfl, by simpa using hmem0⟩
  let e : Δ.AugChainHomology K 0 ≃ₗ[K] K :=
    (Submodule.quotEquivOfEqBot _ hbot).trans (Finsupp.uniqueLinearEquiv K K e₀)
  rw [e.finrank_eq, Module.finrank_self]

/-- For the empty complex `{∅}`, the degree-`0` (`H̃^{-1}`) augmented cochain cohomology over a
field `K` on a finite vertex type `V` has dimension `1`. -/
theorem finrank_augCochainHomology_zero_of_eq_singleton_empty
    [LinearOrder V] [Fintype V] (Δ : LowerSet (Set V)) (K : Type v) [Field K]
    (hΔ : (Δ : Set (Set V)) = {∅}) :
    Module.finrank K (Δ.AugCochainHomology K 0) = 1 := by
  rw [Δ.finrank_augCochainHomology_eq_finrank_augChainHomology K 0]
  exact Δ.finrank_augChainHomology_zero_of_eq_singleton_empty K hΔ

/-- Augmented simplicial chain homology vanishes in every degree `k` strictly exceeding
`Fintype.card V`. -/
theorem subsingleton_augChainHomology_of_card_lt [LinearOrder V] [Fintype V]
    (Δ : LowerSet (Set V)) (R : Type v) [CommRing R] {k : ℕ} (hk : Fintype.card V < k) :
    Subsingleton (Δ.AugChainHomology R k) :=
  subsingleton_augChainHomology_of_isEmpty Δ R
    ⟨fun σ ↦ by have hle := Finset.card_le_univ σ.val; have hcard := σ.property.1; omega⟩

/-- Augmented simplicial cochain cohomology vanishes in every degree `k` strictly exceeding
`Fintype.card V`. -/
theorem subsingleton_augCochainHomology_of_card_lt [LinearOrder V] [Fintype V]
    (Δ : LowerSet (Set V)) (R : Type v) [CommRing R] {k : ℕ} (hk : Fintype.card V < k) :
    Subsingleton (Δ.AugCochainHomology R k) :=
  subsingleton_augCochainHomology_of_isEmpty Δ R
    ⟨fun σ ↦ by have hle := Finset.card_le_univ σ.val; have hcard := σ.property.1; omega⟩

end DualityAndDegreeZero

/-! ### 6. Concrete witnesses on `Fin 2` -/

noncomputable section Fin2Witnesses

private theorem coe_iic_empty_fin2 :
    ((LowerSet.Iic (∅ : Set (Fin 2)) : LowerSet (Set (Fin 2))) : Set (Set (Fin 2))) = {∅} := by
  ext S; simp [Set.subset_empty_iff]

private theorem coe_top_ne_singleton_empty_fin2 :
    ((⊤ : LowerSet (Set (Fin 2))) : Set (Set (Fin 2))) ≠ {∅} := fun h ↦ by
  have hmem : ({(0 : Fin 2)} : Set (Fin 2)) ∈ ({∅} : Set (Set (Fin 2))) := h ▸ Set.mem_univ _
  exact (Set.singleton_nonempty (0 : Fin 2)).ne_empty (Set.mem_singleton_iff.mp hmem)

/-- The empty complex `{∅}` on `Fin 2` has nontrivial degree-`0` augmented chain homology. -/
theorem nontrivial_augChainHomology_iic_empty_zero (R : Type v) [CommRing R] [Nontrivial R] :
    Nontrivial ((LowerSet.Iic (∅ : Set (Fin 2))).AugChainHomology R 0) :=
  (nontrivial_augChainHomology_zero_iff _ R).mpr coe_iic_empty_fin2

/-- The empty complex `{∅}` on `Fin 2` has nontrivial degree-`0` augmented cochain cohomology. -/
theorem nontrivial_augCochainHomology_iic_empty_zero (R : Type v) [CommRing R] [Nontrivial R] :
    Nontrivial ((LowerSet.Iic (∅ : Set (Fin 2))).AugCochainHomology R 0) :=
  (nontrivial_augCochainHomology_zero_iff _ R).mpr coe_iic_empty_fin2

/-- The empty complex `{∅}` on `Fin 2` has trivial degree-`1` augmented chain homology. -/
theorem subsingleton_augChainHomology_iic_empty_one (R : Type v) [CommRing R] :
    Subsingleton ((LowerSet.Iic (∅ : Set (Fin 2))).AugChainHomology R 1) :=
  subsingleton_augChainHomology_of_isEmpty _ R
    (isEmpty_orderedFace_one_of_eq_singleton_empty coe_iic_empty_fin2)

/-- The empty complex `{∅}` on `Fin 2` has trivial degree-`1` augmented cochain cohomology. -/
theorem subsingleton_augCochainHomology_iic_empty_one (R : Type v) [CommRing R] :
    Subsingleton ((LowerSet.Iic (∅ : Set (Fin 2))).AugCochainHomology R 1) :=
  subsingleton_augCochainHomology_of_isEmpty _ R
    (isEmpty_orderedFace_one_of_eq_singleton_empty coe_iic_empty_fin2)

/-- The void complex `⊥` on `Fin 2` has trivial augmented chain homology in every degree `k`. -/
theorem subsingleton_augChainHomology_bot (R : Type v) [CommRing R] (k : ℕ) :
    Subsingleton ((⊥ : LowerSet (Set (Fin 2))).AugChainHomology R k) :=
  subsingleton_augChainHomology_of_isEmpty _ R ⟨fun σ ↦ σ.property.2⟩

/-- The void complex `⊥` on `Fin 2` has trivial augmented cochain cohomology in every degree `k`.
-/
theorem subsingleton_augCochainHomology_bot (R : Type v) [CommRing R] (k : ℕ) :
    Subsingleton ((⊥ : LowerSet (Set (Fin 2))).AugCochainHomology R k) :=
  subsingleton_augCochainHomology_of_isEmpty _ R ⟨fun σ ↦ σ.property.2⟩

/-- The full `1`-simplex `⊤` on `Fin 2` has trivial degree-`0` augmented chain homology. -/
theorem subsingleton_augChainHomology_top_zero (R : Type v) [CommRing R] [Nontrivial R] :
    Subsingleton ((⊤ : LowerSet (Set (Fin 2))).AugChainHomology R 0) :=
  not_nontrivial_iff_subsingleton.mp
    (mt (nontrivial_augChainHomology_zero_iff _ R).mp coe_top_ne_singleton_empty_fin2)

/-- The full `1`-simplex `⊤` on `Fin 2` has trivial degree-`0` augmented cochain cohomology. -/
theorem subsingleton_augCochainHomology_top_zero (R : Type v) [CommRing R] [Nontrivial R] :
    Subsingleton ((⊤ : LowerSet (Set (Fin 2))).AugCochainHomology R 0) :=
  not_nontrivial_iff_subsingleton.mp
    (mt (nontrivial_augCochainHomology_zero_iff _ R).mp coe_top_ne_singleton_empty_fin2)

end Fin2Witnesses

end LowerSet
