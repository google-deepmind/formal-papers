module

public import PaperLib.Combinatorics.MatroidRelaxation.Basic
public import PaperLib.Combinatorics.MatroidRelaxation.ReducedMatrix
public import PaperLib.Combinatorics.StructuralDecomposition.ThickTeInterlace

/-!
# Canonical Binary-or-Ternary Obstruction Matroids

Constructs the eight canonical excluded minors for binary-or-ternary matroids ($U_{2,5}$,
$U_{3,5}$, $U_{2,4} \oplus F_7$, $U_{2,4} \oplus F_7^*$, $U_{2,4} \oplus_2 F_7$,
$U_{2,4} \oplus_2 F_7^*$, $\mathrm{AG}(3,2)'$, $T_{12}'$), proves their finiteness, ground-set
cardinalities, ranks, and non-membership in `Matroid.IsBinaryOrTernary` unconditionally under
standard Lean axioms, defines `Matroid.IsBinaryTernaryObstruction`, and establishes its
isomorphism invariance, even-ground-size corollaries, and non-vacuity witnesses.

## Main declarations

- **Eight obstructions & basepoint independence**: `unifTwoFourDirectSumFano`,
  `unifTwoFourDirectSumFanoDual`, `unifTwoFourTwoSumFano`, `unifTwoFourTwoSumFanoDual`,
  `twoSumSumIso`, `unifSwapIso`, `fanoMatroid_exists_iso_apply`,
  `twoSumSum_unif_two_four_fanoMatroid_isIso`, `twoSumSum_unif_two_four_fanoMatroid_dual_isIso`,
  `ag32Matrix`, `ag32Matroid`, `ag32PrimeMatroid`, `t12Matrix`, `t12Matroid`, `t12PrimeMatroid`.
- **Invariants & non-membership**: finiteness, `E.ncard`, `rank`, circuit–hyperplanes of
  `ag32Matroid` and `t12Matroid`, `not_isTernary_unif_two_five`,
  `not_isTernary_relax_borderedD2_of_det_eq_two`, and `not_isBinaryOrTernary_*` for all eight.
- **Obstruction predicate & parity corollaries**: `IsBinaryTernaryObstruction`,
  `IsIso.isBinaryTernaryObstruction_iff`,
  `IsBinaryTernaryObstruction.ncard_ground_eq_eight_or_twelve_of_even`,
  `IsBinaryTernaryObstruction.isIso_ag32PrimeMatroid_of_ncard_eq_eight`,
  `IsBinaryTernaryObstruction.isIso_t12PrimeMatroid_of_ncard_eq_twelve`,
  `IsBinaryTernaryObstruction.isIso_ag32Prime_or_t12Prime_of_even`, and
  `exists_isBinaryTernaryObstruction_and_not`.

## References

* Suyoung Choi, Mathieu Vallée, *Complement minimally non-totally unimodular matrices*,
  arXiv:2608.08334 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Function Submodule Matrix

namespace Matroid


/-! ### 1. Shared Helpers for Disjoint Sums, Basepoints, and Reduced Hyperplanes -/

section Helpers

/-- Ground sets of matroids embedded via `Sum.inl` and `Sum.inr` are disjoint. -/
lemma disjoint_mapEmbedding_inl_inr {α β : Type*} (M : Matroid α) (N : Matroid β) :
    Disjoint (M.mapEmbedding (Function.Embedding.inl (β := β))).E
      (N.mapEmbedding (Function.Embedding.inr (α := α))).E :=
  disjoint_left.mpr fun _ ⟨_, _, hx⟩ ⟨_, _, hy⟩ ↦ Sum.inl_ne_inr (hx.trans hy.symm)

private noncomputable def isoMapEmbeddingSelf {α β : Type*} (M : Matroid α) (f : α ↪ β) :
    M.Iso (M.mapEmbedding f) :=
  let g : M.E ≃ (M.mapEmbedding f).E :=
    { toFun := fun x ↦ ⟨f x.val, mem_image_of_mem f x.property⟩
      invFun := fun y ↦ ⟨y.property.choose, y.property.choose_spec.1⟩
      left_inv := fun x ↦ Subtype.ext (f.injective (mem_image_of_mem f x.property).choose_spec.2)
      right_inv := fun y ↦ Subtype.ext y.property.choose_spec.2 }
  Iso.ofForallIndep g fun I ↦ by
    rw [show ((↑) '' (g '' I) : Set β) = f '' ((↑) '' I) by
      ext y
      exact ⟨fun ⟨_, ⟨x, hx, h1⟩, h2⟩ ↦ ⟨x.val, ⟨x, hx, rfl⟩, h2 ▸ h1 ▸ rfl⟩,
        fun ⟨_, ⟨x, hx, h1⟩, h2⟩ ↦ ⟨g x, ⟨x, hx, rfl⟩, h2 ▸ h1 ▸ rfl⟩⟩,
      mapEmbedding_indep_iff, preimage_image_eq _ f.injective,
      and_iff_left (image_subset_range _ _)]

private lemma disjointSum_hasIsoMinor_left {α : Type*} (M N : Matroid α) (h : Disjoint M.E N.E) :
    (M.disjointSum N h).HasIsoMinor M := by
  have hres : M ≤r M.disjointSum N h := by
    have hr := restrict_isRestriction (M.disjointSum N h) M.E
      (disjointSum_ground_eq.symm ▸ subset_union_left)
    rwa [disjointSum_restrict_left] at hr
  obtain ⟨D, -, hEq⟩ := hres.exists_eq_delete
  have hmin : (M.disjointSum N h) ＼ D ≤m M.disjointSum N h := by
    simpa using contract_delete_isMinor (M.disjointSum N h) ∅ D
  exact ⟨(M.disjointSum N h) ＼ D, hmin, hEq ▸ isIso_refl M⟩

private lemma disjointSum_mapEmbedding_hasIsoMinor_left {α β : Type*} (M : Matroid α)
    (N : Matroid β) :
    ((M.mapEmbedding Function.Embedding.inl).disjointSum
      (N.mapEmbedding Function.Embedding.inr)
      (disjoint_mapEmbedding_inl_inr M N)).HasIsoMinor M :=
  (disjointSum_hasIsoMinor_left _ _ _).trans
    (IsIso.hasIsoMinor ⟨(isoMapEmbeddingSelf M _).symm⟩)

private lemma disjointSum_mapEmbedding_hasIsoMinor_right {α β : Type*} (M : Matroid α)
    (N : Matroid β) :
    ((M.mapEmbedding Function.Embedding.inl).disjointSum
      (N.mapEmbedding Function.Embedding.inr)
      (disjoint_mapEmbedding_inl_inr M N)).HasIsoMinor N := by
  rw [disjointSum_comm]
  exact (disjointSum_hasIsoMinor_left _ _ _).trans
    (IsIso.hasIsoMinor ⟨(isoMapEmbeddingSelf N _).symm⟩)

private lemma disjointSum_mapEmbedding_ncard_ground {α β : Type*} (M : Matroid α)
    (N : Matroid β) [M.Finite] [N.Finite] :
    ((M.mapEmbedding Function.Embedding.inl).disjointSum
      (N.mapEmbedding Function.Embedding.inr)
      (disjoint_mapEmbedding_inl_inr M N)).E.ncard = M.E.ncard + N.E.ncard := by
  rw [disjointSum_ground_eq, ncard_union_eq (disjoint_mapEmbedding_inl_inr M N)
      (M.ground_finite.image _) (N.ground_finite.image _),
    mapEmbedding_ground_eq, mapEmbedding_ground_eq,
    ncard_image_of_injective _ (Function.Embedding.inl (β := β)).injective,
    ncard_image_of_injective _ (Function.Embedding.inr (α := α)).injective]

private lemma disjointSum_mapEmbedding_rank {α β : Type*} (M : Matroid α) (N : Matroid β)
    [RankFinite M] [RankFinite N] :
    ((M.mapEmbedding Function.Embedding.inl).disjointSum
      (N.mapEmbedding Function.Embedding.inr)
      (disjoint_mapEmbedding_inl_inr M N)).rank = M.rank + N.rank := by
  have : RankFinite (M.mapEmbedding (Function.Embedding.inl (β := β))) :=
    let ⟨_, hB⟩ := M.exists_isBase; (hB.mapEmbedding _).rankFinite_of_finite (hB.finite.image _)
  have : RankFinite (N.mapEmbedding (Function.Embedding.inr (α := α))) :=
    let ⟨_, hB⟩ := N.exists_isBase; (hB.mapEmbedding _).rankFinite_of_finite (hB.finite.image _)
  rw [disjointSum_rank, ← (isoMapEmbeddingSelf M (Function.Embedding.inl (β := β))).rank_eq,
    ← (isoMapEmbeddingSelf N (Function.Embedding.inr (α := α))).rank_eq]

private lemma unif_two_four_isNonloop (p : Fin 4) : (unif 2 4).IsNonloop p := by
  rw [← indep_singleton, unif_indep_iff, encard_singleton]; decide

private lemma unif_two_four_not_isColoop_zero : ¬ (unif 2 4).IsColoop (0 : Fin 4) := by
  rw [isColoop_iff_forall_mem_isBase]; push Not
  exact ⟨{1, 2}, (unif_isBase_iff (by decide)).mpr (by rw [encard_pair (by decide)]; decide),
    by decide⟩

private lemma fanoMatroid_ncard_ground : fanoMatroid.E.ncard = 7 := by
  rw [fanoMatroid_ground, ncard_univ, Nat.card_fin]

private lemma fanoMatroid_ground_ne_singleton (x : Fin 7) : fanoMatroid.E ≠ {x} := fun hEq ↦ by
  have h1 := congr_arg Set.ncard hEq; rw [fanoMatroid_ncard_ground, ncard_singleton] at h1; omega

private lemma fanoMatroid_isNonloop (x : Fin 7) : fanoMatroid.IsNonloop x := by
  have : fanoMatroid.Connected := fanoMatroid_connected
  exact (not_isLoop_iff (mem_univ x)).mp (fun hL ↦
    fanoMatroid_ground_ne_singleton x hL.eq_singleton_of_connected)

private lemma fanoMatroid_not_isColoop (x : Fin 7) : ¬ fanoMatroid.IsColoop x := by
  have : fanoMatroid.Connected := fanoMatroid_connected
  exact fun hC ↦ fanoMatroid_ground_ne_singleton x hC.eq_singleton_of_connected

private lemma fanoMatroid_dual_isNonloop (x : Fin 7) : fanoMatroid✶.IsNonloop x :=
  (not_isLoop_iff (mem_univ x)).mp
    (by rw [dual_isLoop_iff_isColoop]; exact fanoMatroid_not_isColoop x)

private lemma fanoMatroid_dual_not_isColoop (x : Fin 7) : ¬ fanoMatroid✶.IsColoop x := by
  rw [dual_isColoop_iff_isLoop]; exact (fanoMatroid_isNonloop x).not_isLoop

private lemma fanoMatroid_dual_rank : fanoMatroid✶.rank = 4 := by
  have h := fanoMatroid.rank_add_dual_rank; rw [fanoMatroid_rank, fanoMatroid_ncard_ground] at h
  omega

private lemma IsIso.ncard_ground_eq {α β : Type*} {M : Matroid α} {N : Matroid β}
    (h : M.IsIso N) : M.E.ncard = N.E.ncard := by
  obtain ⟨e⟩ := h; have h1 := e.ncard_image Subset.rfl; rw [e.image_ground] at h1; exact h1.symm

private lemma IsIso.finite_of {α β : Type*} {M : Matroid α} {N : Matroid β}
    (h : M.IsIso N) [N.Finite] : M.Finite :=
  let ⟨e⟩ := h
  have : Finite N.E := N.ground_finite.to_subtype
  ⟨Set.finite_coe_iff.mp (Finite.of_equiv N.E e.toEquiv.symm)⟩

private lemma zmod3_ne_zero_iff (x : ZMod 3) (hx : x ≠ 0) : x = 1 ∨ x = -1 := by
  fin_cases x; exacts [absurd rfl hx, Or.inl rfl, Or.inr rfl]

private lemma reducedVectorMatroid_isHyperplane_of_isCircuit_linearMap
    {K : Type*} [DivisionRing K] {r c : Type*} [Fintype r] [DecidableEq r]
    (A : Matrix r c K) {H : Set (r ⊕ c)} (hC : (reducedVectorMatroid K A).IsCircuit H)
    (hcard : H.ncard = Fintype.card r) (φ : (r → K) →ₗ[K] K)
    (hφ : ∀ e, φ (A.reducedCols.col e) = 0 ↔ e ∈ H) :
    (reducedVectorMatroid K A).IsHyperplane H := by
  rw [isHyperplane_iff_rk_add_one_eq_rank, reducedVectorMatroid_rank]
  refine ⟨isFlat_iff_closure_eq.mpr (Subset.antisymm (fun e he ↦ ?_)
      ((reducedVectorMatroid K A).subset_closure H (subset_univ _))), ?_⟩
  · rw [reducedVectorMatroid_def, mem_vectorMatroid_closure_iff, inter_univ] at he
    exact (hφ e).mp ((span_le (p := LinearMap.ker φ)).mpr (by
      rintro _ ⟨x, hxH, rfl⟩; exact LinearMap.mem_ker.mpr ((hφ x).mpr hxH)) he.2)
  · obtain ⟨y, hyH⟩ := hC.nonempty
    have hind : (reducedVectorMatroid K A).Indep (H \ {y}) := hC.sdiff_singleton_indep hyH
    have hHfin : H.Finite := (hind.finite.insert y).subset (by simp [insert_sdiff_singleton])
    have hcl := ((reducedVectorMatroid K A).mem_closure_sdiff_singleton_iff_closure hyH
      (mem_univ y)).mp (hC.mem_closure_sdiff_singleton_of_mem hyH)
    have hrk : (reducedVectorMatroid K A).rk H = (H \ {y}).ncard := by
      rw [← (reducedVectorMatroid K A).rk_closure_eq H, ← hcl,
        (reducedVectorMatroid K A).rk_closure_eq, hind.rk_eq_ncard]
    have := ncard_sdiff_singleton_add_one hyH hHfin; omega

private lemma linearIndependent_sdiff_of_equiv_option {α K V : Type*} {m : ℕ}
    [DivisionRing K] [AddCommGroup V] [Module K V]
    {S : Set α} {e : α} (he : e ∈ S) (eS : Option (Fin m) ≃ S) (v : α → V)
    (hzero : ∀ d : Option (Fin m) → K, d (eS.symm ⟨e, he⟩) = 0 →
      d none • v (eS none).val + ∑ i : Fin m, d (some i) • v (eS (some i)).val = 0 →
      ∀ o, d o = 0) :
    LinearIndependent K (fun x : (S \ {e} : Set α) ↦ v x.val) := by
  let o₀ : Option (Fin m) := eS.symm ⟨e, he⟩
  let f : {o : Option (Fin m) // o ≠ o₀} ≃ (S \ {e} : Set α) :=
    { toFun := fun ⟨o, ho⟩ ↦ ⟨(eS o).val, (eS o).property, fun hEq ↦ ho <| by
        apply eS.injective; exact Subtype.ext (by simpa [o₀] using hEq)⟩
      invFun := fun ⟨x, hxS, hxe⟩ ↦ ⟨eS.symm ⟨x, hxS⟩, fun hEq ↦ hxe <| by
        have := congr_arg (fun o ↦ (eS o).val) hEq; simpa [o₀] using this⟩
      left_inv := fun ⟨o, _⟩ ↦ Subtype.ext (eS.symm_apply_apply o)
      right_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext (by simp) }
  rw [← linearIndependent_equiv f]
  refine Fintype.linearIndependent_iff.mpr fun c hsum ⟨o, ho⟩ ↦ ?_
  let d : Option (Fin m) → K := fun o' ↦ if h : o' = o₀ then 0 else c ⟨o', h⟩
  have hd_sum : d none • v (eS none).val + ∑ i : Fin m, d (some i) • v (eS (some i)).val = 0 := by
    have h1 : ∑ o' : Option (Fin m), d o' • v (eS o').val = 0 := by
      rw [← hsum, (Finset.sum_subset (Finset.erase_subset o₀ _) fun o' _ ho' ↦ by
        have heq : o' = o₀ := by simpa using ho'
        simp [d, heq]).symm]
      exact Finset.sum_bij (fun o' ho' ↦ ⟨o', (Finset.mem_erase.mp ho').1⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congr_arg Subtype.val h)
        (fun y _ ↦ ⟨y.val, Finset.mem_erase.mpr ⟨y.property, Finset.mem_univ _⟩, rfl⟩)
        (fun o' ho' ↦ by simp [d, f, (Finset.mem_erase.mp ho').1])
    simpa [Fintype.sum_option] using h1
  simpa [d, ho] using hzero d (by simp [d, o₀]) hd_sum o

end Helpers

/-! ### 2. The Uniform Obstructions $U_{2, 5}$ and $U_{3, 5}$ -/

section UniformObstructions

/-- Ground-set cardinality of $U_{2, 5}$. -/
theorem unif_two_five_ncard_ground : (unif 2 5).E.ncard = 5 := by
  rw [unif_ground, ncard_univ, Nat.card_fin]

/-- Ground-set cardinality of $U_{3, 5}$. -/
theorem unif_three_five_ncard_ground : (unif 3 5).E.ncard = 5 := by
  rw [unif_ground, ncard_univ, Nat.card_fin]

/-- Rank of $U_{2, 5}$. -/
theorem unif_two_five_rank : (unif 2 5).rank = 2 := by rw [unif_rank_eq]; decide

/-- Rank of $U_{3, 5}$. -/
theorem unif_three_five_rank : (unif 3 5).rank = 3 := by rw [unif_rank_eq]; decide

/-- Duality between $U_{2, 5}$ and $U_{3, 5}$: `(unif 2 5)✶ = unif 3 5`. -/
theorem unif_two_five_dual_eq : (unif 2 5)✶ = unif 3 5 := unif_dual_eq (by decide)

/-- The five-point line `unif 2 5` ($U_{2, 5}$) is not binary. -/
theorem not_isBinary_unif_two_five : ¬ (unif 2 5).IsBinary :=
  isExcludedMinorOf_isBinary_unif_two_four_and_not_two_five.2.1

/-- The five-point line `unif 2 5` ($U_{2, 5}$) is not ternary: $\mathbb{F}_3^2$ has only four
distinct $1$-dimensional subspaces, so five vectors cannot be pairwise linearly independent. -/
theorem not_isTernary_unif_two_five : ¬ (unif 2 5).IsTernary := fun hT ↦ by
  let e : Fin 2 ⊕ Fin 3 ≃ Fin 5 := finSumFinEquiv
  let M : Matroid (Fin 2 ⊕ Fin 3) := (unif 2 5).mapEquiv e.symm
  have hIso : M.IsIso (unif 2 5) := ⟨(Iso.ofEquiv (rfl : (unif 2 5).mapEquiv e.symm = M)).symm⟩
  have hbase_iff : ∀ B : Set (Fin 2 ⊕ Fin 3), M.IsBase B ↔ B.ncard = 2 := fun B ↦ by
    rw [mapEquiv_isBase_iff, unif_isBase_iff (by decide), ← (Set.toFinite _).cast_ncard_eq,
      Equiv.symm_symm, ncard_image_of_injective _ e.injective]
    exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩
  have hB0 : M.IsBase (Set.range (Sum.inl : Fin 2 → Fin 2 ⊕ Fin 3)) :=
    (hbase_iff _).mpr (by rw [ncard_range_of_injective Sum.inl_injective, Nat.card_fin])
  obtain ⟨A, hMA⟩ :=
    (hIso.isTernary_iff.mpr hT).exists_eq_reducedVectorMatroid (by simp [M]) hB0
  have hAne : ∀ (i : Fin 2) (j : Fin 3), A i j ≠ 0 := fun i j ↦
    (reducedVectorMatroid_isBase_singleExchangeSet_iff A i j).mp
      (hMA ▸ (hbase_iff _).mpr (by rw [ncard_singleExchangeSet, Fintype.card_fin]))
  obtain ⟨j₁, j₂, hjne, hjeq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun j : Fin 3 ↦ decide (A 0 j = A 1 j)) (by decide)
  have h22 : A 0 j₁ * A 1 j₂ - A 0 j₂ * A 1 j₁ = 0 := by
    rcases zmod3_ne_zero_iff (A 0 j₁) (hAne 0 j₁) with h1 | h1 <;>
      rcases zmod3_ne_zero_iff (A 1 j₁) (hAne 1 j₁) with h2 | h2 <;>
      rcases zmod3_ne_zero_iff (A 0 j₂) (hAne 0 j₂) with h3 | h3 <;>
      rcases zmod3_ne_zero_iff (A 1 j₂) (hAne 1 j₂) with h4 | h4 <;>
      (rw [h1, h2, h3, h4] at hjeq ⊢; revert hjeq; decide)
  have hli := (reducedVectorMatroid_indep_iff (ZMod 3) A).mp
    (hMA ▸ ((hbase_iff ({Sum.inr j₁, Sum.inr j₂} : Set _)).mpr
      (ncard_pair fun h ↦ hjne (Sum.inr.inj h))).indep)
  let x₁ : ({Sum.inr j₁, Sum.inr j₂} : Set (Fin 2 ⊕ Fin 3)) := ⟨Sum.inr j₁, by simp⟩
  let x₂ : ({Sum.inr j₁, Sum.inr j₂} : Set (Fin 2 ⊕ Fin 3)) := ⟨Sum.inr j₂, by simp⟩
  have hxne : x₁ ≠ x₂ := fun h ↦ hjne (Sum.inr.inj (congr_arg Subtype.val h))
  let g : ({Sum.inr j₁, Sum.inr j₂} : Set (Fin 2 ⊕ Fin 3)) → ZMod 3 :=
    fun x ↦ if x = x₁ then A 0 j₂ else -A 0 j₁
  have hsum : ∑ x ∈ ({x₁, x₂} : Finset _), g x • A.reducedCols.col x.val = 0 := by
    rw [Finset.sum_pair hxne]; ext i
    simp only [g, ↓reduceIte, hxne.symm, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.col_apply, Pi.zero_apply]
    fin_cases i
    · change A 0 j₂ * A 0 j₁ + -A 0 j₁ * A 0 j₂ = 0; ring
    · change A 0 j₂ * A 1 j₁ + -A 0 j₁ * A 1 j₂ = 0; linear_combination -h22
  have hg1 := linearIndependent_iff'.mp hli {x₁, x₂} g hsum x₁ (by simp)
  exact hAne 0 j₂ (by simpa [g] using hg1)

/-- The five-point line `unif 2 5` ($U_{2, 5}$) is neither binary nor ternary. -/
theorem not_isBinaryOrTernary_unif_two_five : ¬ (unif 2 5).IsBinaryOrTernary :=
  fun h ↦ h.elim not_isBinary_unif_two_five not_isTernary_unif_two_five

/-- The uniform matroid `unif 3 5` ($U_{3, 5}$) is not binary. -/
theorem not_isBinary_unif_three_five : ¬ (unif 3 5).IsBinary := by
  rw [← unif_two_five_dual_eq, isBinary_dual_iff]; exact not_isBinary_unif_two_five

/-- The uniform matroid `unif 3 5` ($U_{3, 5}$) is not ternary. -/
theorem not_isTernary_unif_three_five : ¬ (unif 3 5).IsTernary := by
  rw [← unif_two_five_dual_eq, isTernary_dual_iff]; exact not_isTernary_unif_two_five

/-- The uniform matroid `unif 3 5` ($U_{3, 5}$) is neither binary nor ternary. -/
theorem not_isBinaryOrTernary_unif_three_five : ¬ (unif 3 5).IsBinaryOrTernary := by
  rw [← unif_two_five_dual_eq, isBinaryOrTernary_dual_iff]
  exact not_isBinaryOrTernary_unif_two_five

end UniformObstructions

/-! ### 3. Composite Obstructions ($U_{2,4} \oplus F_7^{(*)}$, $U_{2,4} \oplus_2 F_7^{(*)}$) -/

section CompositeObstructions

/-- Canonical realization of $U_{2, 4} \oplus F_7$ on `Fin 4 ⊕ Fin 7`. -/
noncomputable def unifTwoFourDirectSumFano : Matroid (Fin 4 ⊕ Fin 7) :=
  ((unif 2 4).mapEmbedding Function.Embedding.inl).disjointSum
    (fanoMatroid.mapEmbedding Function.Embedding.inr)
    (disjoint_mapEmbedding_inl_inr (unif 2 4) fanoMatroid)

/-- Unfolded definition of `Matroid.unifTwoFourDirectSumFano`. -/
lemma unifTwoFourDirectSumFano_def : unifTwoFourDirectSumFano =
    ((unif 2 4).mapEmbedding Function.Embedding.inl).disjointSum
      (fanoMatroid.mapEmbedding Function.Embedding.inr)
      (disjoint_mapEmbedding_inl_inr (unif 2 4) fanoMatroid) := rfl

/-- Canonical realization of $U_{2, 4} \oplus F_7^*$ on `Fin 4 ⊕ Fin 7`. -/
noncomputable def unifTwoFourDirectSumFanoDual : Matroid (Fin 4 ⊕ Fin 7) :=
  ((unif 2 4).mapEmbedding Function.Embedding.inl).disjointSum
    (fanoMatroid✶.mapEmbedding Function.Embedding.inr)
    (disjoint_mapEmbedding_inl_inr (unif 2 4) fanoMatroid✶)

/-- Unfolded definition of `Matroid.unifTwoFourDirectSumFanoDual`. -/
lemma unifTwoFourDirectSumFanoDual_def : unifTwoFourDirectSumFanoDual =
    ((unif 2 4).mapEmbedding Function.Embedding.inl).disjointSum
      (fanoMatroid✶.mapEmbedding Function.Embedding.inr)
      (disjoint_mapEmbedding_inl_inr (unif 2 4) fanoMatroid✶) := rfl

/-- Canonical realization of $U_{2, 4} \oplus_2 F_7$ on `Fin 4 ⊕ Fin 7`. -/
noncomputable def unifTwoFourTwoSumFano : Matroid (Fin 4 ⊕ Fin 7) :=
  twoSumSum (unif 2 4) fanoMatroid 0 0

/-- Unfolded definition of `Matroid.unifTwoFourTwoSumFano`. -/
lemma unifTwoFourTwoSumFano_def :
    unifTwoFourTwoSumFano = twoSumSum (unif 2 4) fanoMatroid 0 0 := rfl

/-- Canonical realization of $U_{2, 4} \oplus_2 F_7^*$ on `Fin 4 ⊕ Fin 7`. -/
noncomputable def unifTwoFourTwoSumFanoDual : Matroid (Fin 4 ⊕ Fin 7) :=
  twoSumSum (unif 2 4) fanoMatroid✶ 0 0

/-- Unfolded definition of `Matroid.unifTwoFourTwoSumFanoDual`. -/
lemma unifTwoFourTwoSumFanoDual_def :
    unifTwoFourTwoSumFanoDual = twoSumSum (unif 2 4) fanoMatroid✶ 0 0 := rfl

/-- Finiteness of `unifTwoFourDirectSumFano`. -/
instance instFiniteUnifTwoFourDirectSumFano : unifTwoFourDirectSumFano.Finite :=
  ⟨Set.toFinite _⟩

/-- Finiteness of `unifTwoFourDirectSumFanoDual`. -/
instance instFiniteUnifTwoFourDirectSumFanoDual : unifTwoFourDirectSumFanoDual.Finite :=
  ⟨Set.toFinite _⟩

/-- Finiteness of `unifTwoFourTwoSumFano`. -/
instance instFiniteUnifTwoFourTwoSumFano : unifTwoFourTwoSumFano.Finite := ⟨Set.toFinite _⟩

/-- Finiteness of `unifTwoFourTwoSumFanoDual`. -/
instance instFiniteUnifTwoFourTwoSumFanoDual : unifTwoFourTwoSumFanoDual.Finite :=
  ⟨Set.toFinite _⟩

/-- Ground-set cardinality of $U_{2, 4} \oplus F_7$: `11`. -/
theorem unifTwoFourDirectSumFano_ncard_ground : unifTwoFourDirectSumFano.E.ncard = 11 := by
  rw [unifTwoFourDirectSumFano_def, disjointSum_mapEmbedding_ncard_ground, unif_ground,
    ncard_univ, Nat.card_fin, fanoMatroid_ncard_ground]

/-- Ground-set cardinality of $U_{2, 4} \oplus F_7^*$: `11`. -/
theorem unifTwoFourDirectSumFanoDual_ncard_ground :
    unifTwoFourDirectSumFanoDual.E.ncard = 11 := by
  rw [unifTwoFourDirectSumFanoDual_def, disjointSum_mapEmbedding_ncard_ground, unif_ground,
    ncard_univ, Nat.card_fin, dual_ground, fanoMatroid_ncard_ground]

/-- Rank of $U_{2, 4} \oplus F_7$: `5`. -/
theorem unifTwoFourDirectSumFano_rank : unifTwoFourDirectSumFano.rank = 5 := by
  rw [unifTwoFourDirectSumFano_def, disjointSum_mapEmbedding_rank, unif_rank_eq, fanoMatroid_rank]
  decide

/-- Rank of $U_{2, 4} \oplus F_7^*$: `6`. -/
theorem unifTwoFourDirectSumFanoDual_rank : unifTwoFourDirectSumFanoDual.rank = 6 := by
  rw [unifTwoFourDirectSumFanoDual_def, disjointSum_mapEmbedding_rank, unif_rank_eq,
    fanoMatroid_dual_rank]; decide

/-- Ground-set cardinality of $U_{2, 4} \oplus_2 F_7$: `9`. -/
theorem unifTwoFourTwoSumFano_ncard_ground : unifTwoFourTwoSumFano.E.ncard = 9 := by
  have h := twoSumSum_ncard_ground (N₁ := unif 2 4) (N₂ := fanoMatroid) (p₁ := 0) (p₂ := 0)
    (mem_univ 0) (mem_univ 0)
  rw [← unifTwoFourTwoSumFano_def, unif_ground, ncard_univ, Nat.card_fin,
    fanoMatroid_ncard_ground] at h; omega

/-- Ground-set cardinality of $U_{2, 4} \oplus_2 F_7^*$: `9`. -/
theorem unifTwoFourTwoSumFanoDual_ncard_ground :
    unifTwoFourTwoSumFanoDual.E.ncard = 9 := by
  have h := twoSumSum_ncard_ground (N₁ := unif 2 4) (N₂ := fanoMatroid✶) (p₁ := 0) (p₂ := 0)
    (mem_univ 0) (mem_univ 0)
  rw [← unifTwoFourTwoSumFanoDual_def, unif_ground, ncard_univ, Nat.card_fin, dual_ground,
    fanoMatroid_ncard_ground] at h; omega

/-- Rank of $U_{2, 4} \oplus_2 F_7$: `4`. -/
theorem unifTwoFourTwoSumFano_rank : unifTwoFourTwoSumFano.rank = 4 := by
  have h := twoSumSum_rank (N₁ := unif 2 4) (N₂ := fanoMatroid) (p₁ := 0) (p₂ := 0)
    (unif_two_four_isNonloop 0) (fanoMatroid_isNonloop 0)
    (Or.inl unif_two_four_not_isColoop_zero)
  rw [← unifTwoFourTwoSumFano_def, unif_rank_eq, fanoMatroid_rank] at h; omega

/-- Rank of $U_{2, 4} \oplus_2 F_7^*$: `5`. -/
theorem unifTwoFourTwoSumFanoDual_rank : unifTwoFourTwoSumFanoDual.rank = 5 := by
  have h := twoSumSum_rank (N₁ := unif 2 4) (N₂ := fanoMatroid✶) (p₁ := 0) (p₂ := 0)
    (unif_two_four_isNonloop 0) (fanoMatroid_dual_isNonloop 0)
    (Or.inl unif_two_four_not_isColoop_zero)
  rw [← unifTwoFourTwoSumFanoDual_def, unif_rank_eq, fanoMatroid_dual_rank] at h; omega

/-- $U_{2, 4} \oplus F_7$ is neither binary nor ternary. -/
theorem not_isBinaryOrTernary_unifTwoFourDirectSumFano :
    ¬ unifTwoFourDirectSumFano.IsBinaryOrTernary :=
  not_isBinaryOrTernary_of_hasIsoMinor
    (disjointSum_mapEmbedding_hasIsoMinor_left (unif 2 4) fanoMatroid) not_isBinary_unif_two_four
    (disjointSum_mapEmbedding_hasIsoMinor_right (unif 2 4) fanoMatroid) not_isTernary_fanoMatroid

/-- $U_{2, 4} \oplus F_7^*$ is neither binary nor ternary. -/
theorem not_isBinaryOrTernary_unifTwoFourDirectSumFanoDual :
    ¬ unifTwoFourDirectSumFanoDual.IsBinaryOrTernary :=
  not_isBinaryOrTernary_of_hasIsoMinor
    (disjointSum_mapEmbedding_hasIsoMinor_left (unif 2 4) fanoMatroid✶) not_isBinary_unif_two_four
    (disjointSum_mapEmbedding_hasIsoMinor_right (unif 2 4) fanoMatroid✶)
    not_isTernary_fanoMatroid_dual

/-- $U_{2, 4} \oplus_2 F_7$ is neither binary nor ternary. -/
theorem not_isBinaryOrTernary_unifTwoFourTwoSumFano :
    ¬ unifTwoFourTwoSumFano.IsBinaryOrTernary :=
  not_isBinaryOrTernary_twoSumSum (unif_two_four_isNonloop 0) (fanoMatroid_isNonloop 0)
    unif_two_four_not_isColoop_zero (fanoMatroid_not_isColoop 0)
    not_isBinary_unif_two_four not_isTernary_fanoMatroid

/-- $U_{2, 4} \oplus_2 F_7^*$ is neither binary nor ternary. -/
theorem not_isBinaryOrTernary_unifTwoFourTwoSumFanoDual :
    ¬ unifTwoFourTwoSumFanoDual.IsBinaryOrTernary :=
  not_isBinaryOrTernary_twoSumSum (unif_two_four_isNonloop 0) (fanoMatroid_dual_isNonloop 0)
    unif_two_four_not_isColoop_zero (fanoMatroid_dual_not_isColoop 0)
    not_isBinary_unif_two_four not_isTernary_fanoMatroid_dual

/-- Membership of `Sum.inl x` in the ground set of `twoSumSum M₁ M₂ p₁ p₂`. -/
lemma mem_twoSumSum_ground_inl {α β : Type*} {M₁ : Matroid α} {M₂ : Matroid β}
    {p₁ : α} {p₂ : β} {x : α} :
    Sum.inl x ∈ (twoSumSum M₁ M₂ p₁ p₂).E ↔ x ∈ M₁.E ∧ x ≠ p₁ := by
  rw [twoSumSum_def, delete_ground, parallelConnSum_def, parallelConn_ground, mem_sdiff,
    mem_union, mem_singleton_iff, mapEmbedding_ground_eq, mapEmbedding_ground_eq]
  refine ⟨fun ⟨h, hne⟩ ↦ ⟨h.elim (fun ⟨_, ha, hEq⟩ ↦ Sum.inl.inj hEq ▸ ha) fun ⟨b, _, hb⟩ ↦ ?_,
      fun hEq ↦ hne (congr_arg Sum.inl hEq)⟩,
    fun ⟨hx, hne⟩ ↦ ⟨Or.inl ⟨x, hx, rfl⟩, fun hEq ↦ hne (Sum.inl.inj hEq)⟩⟩
  by_cases hbp : b = p₂
  · subst hbp; rw [parallelConnRightEmb_self] at hb; exact absurd hb.symm hne
  · rw [parallelConnRightEmb_of_ne p₁ hbp] at hb; exact absurd hb Sum.inr_ne_inl

/-- Membership of `Sum.inr y` in the ground set of `twoSumSum M₁ M₂ p₁ p₂`. -/
lemma mem_twoSumSum_ground_inr {α β : Type*} {M₁ : Matroid α} {M₂ : Matroid β}
    {p₁ : α} {p₂ : β} {y : β} :
    Sum.inr y ∈ (twoSumSum M₁ M₂ p₁ p₂).E ↔ y ∈ M₂.E ∧ y ≠ p₂ := by
  rw [twoSumSum_def, delete_ground, parallelConnSum_def, parallelConn_ground, mem_sdiff,
    mem_union, mem_singleton_iff, mapEmbedding_ground_eq, mapEmbedding_ground_eq]
  refine ⟨fun ⟨h, _⟩ ↦ h.elim (fun ⟨_, _, hEq⟩ ↦ absurd hEq Sum.inl_ne_inr) fun ⟨b, hb, hEq⟩ ↦ ?_,
    fun ⟨hy, hne⟩ ↦ ⟨Or.inr ⟨y, hy, parallelConnRightEmb_of_ne p₁ hne⟩, Sum.inr_ne_inl⟩⟩
  by_cases hbp : b = p₂
  · subst hbp; rw [parallelConnRightEmb_self] at hEq; exact absurd hEq Sum.inl_ne_inr
  · rw [parallelConnRightEmb_of_ne p₁ hbp] at hEq; exact Sum.inr.inj hEq ▸ ⟨hb, hbp⟩

private lemma mapEmbedding_indep_image {α β : Type*} (M : Matroid α) (f : α ↪ β) (A : Set α) :
    (M.mapEmbedding f).Indep (f '' A) ↔ M.Indep A := by
  rw [mapEmbedding_indep_iff, preimage_image_eq _ f.injective,
    and_iff_left (image_subset_range _ _)]

private lemma twoSumSum_indep_iff_of_subset {α β : Type*} {M₁ : Matroid α} {M₂ : Matroid β}
    [RankFinite M₁] [RankFinite M₂] {p₁ : α} {p₂ : β}
    (hp₁ : M₁.IsNonloop p₁) (hp₂ : M₂.IsNonloop p₂)
    {I : Set (α ⊕ β)} (hI : I ⊆ (twoSumSum M₁ M₂ p₁ p₂).E) :
    (twoSumSum M₁ M₂ p₁ p₂).Indep I ↔
      M₁.Indep (Sum.inl ⁻¹' I) ∧ M₂.Indep (Sum.inr ⁻¹' I) ∧
        (M₁.Indep (insert p₁ (Sum.inl ⁻¹' I)) ∨ M₂.Indep (insert p₂ (Sum.inr ⁻¹' I))) := by
  have hdisj : Disjoint I {Sum.inl p₁} := disjoint_singleton_right.mpr fun h ↦
    (mem_twoSumSum_ground_inl.mp (hI h)).2 rfl
  have hsubU : I ⊆ (M₁.mapEmbedding Function.Embedding.inl).E ∪
      (M₂.mapEmbedding (parallelConnRightEmb p₁ p₂)).E := hI.trans <| by
    rw [twoSumSum_def, delete_ground, parallelConnSum_def, parallelConn_ground]
    exact sdiff_subset
  have hnl₁ : (M₁.mapEmbedding (Function.Embedding.inl (β := β))).IsNonloop (Sum.inl p₁) := by
    rw [← indep_singleton, show ({Sum.inl p₁} : Set (α ⊕ β)) = Function.Embedding.inl '' {p₁} by
      simp, mapEmbedding_indep_image, indep_singleton]
    exact hp₁
  have hI₁ : I ∩ (M₁.mapEmbedding (Function.Embedding.inl (β := β))).E =
      Function.Embedding.inl '' (Sum.inl ⁻¹' I) := by
    ext z; constructor
    · rintro ⟨hzI, ⟨a, _, rfl⟩⟩; exact ⟨a, hzI, rfl⟩
    · rintro ⟨a, haI, rfl⟩; exact ⟨haI, a, (mem_twoSumSum_ground_inl.mp (hI haI)).1, rfl⟩
  have hI₂ : I ∩ (M₂.mapEmbedding (parallelConnRightEmb p₁ p₂)).E =
      parallelConnRightEmb p₁ p₂ '' (Sum.inr ⁻¹' I) := by
    ext z; constructor
    · rintro ⟨hzI, ⟨b, _, rfl⟩⟩
      by_cases hbp : b = p₂
      · subst hbp; rw [parallelConnRightEmb_self] at hzI
        exact absurd (mem_twoSumSum_ground_inl.mp (hI hzI)).2 (not_not.mpr rfl)
      · rw [parallelConnRightEmb_of_ne p₁ hbp] at hzI ⊢
        exact ⟨b, hzI, parallelConnRightEmb_of_ne p₁ hbp⟩
    · rintro ⟨b, hbI, rfl⟩
      have hb := mem_twoSumSum_ground_inr.mp (hI hbI)
      rw [parallelConnRightEmb_of_ne p₁ hb.2]
      exact ⟨hbI, b, hb.1, parallelConnRightEmb_of_ne p₁ hb.2⟩
  have hIp₁ : insert (Sum.inl p₁) (I ∩ (M₁.mapEmbedding (Function.Embedding.inl (β := β))).E) =
      Function.Embedding.inl '' insert p₁ (Sum.inl ⁻¹' I) := by
    rw [hI₁, image_insert_eq]; rfl
  have hIp₂ : insert (Sum.inl p₁) (I ∩ (M₂.mapEmbedding (parallelConnRightEmb p₁ p₂)).E) =
      parallelConnRightEmb p₁ p₂ '' insert p₂ (Sum.inr ⁻¹' I) := by
    rw [hI₂, image_insert_eq, parallelConnRightEmb_self]
  rw [twoSumSum_def, delete_indep_iff, and_iff_left hdisj, parallelConnSum_def,
    parallelConn_indep_iff (parallelConnSum_inter_ground hp₁.mem_ground hp₂.mem_ground) (.inl hnl₁),
    parallelConnIndep_def, and_iff_right hsubU, hIp₁, hIp₂, hI₁, hI₂,
    mapEmbedding_indep_image, mapEmbedding_indep_image,
    mapEmbedding_indep_image, mapEmbedding_indep_image]

private lemma iso_image_insert {α β : Type*} {M : Matroid α} {N : Matroid β} (e : M.Iso N)
    {p : α} {p' : β} (hp : p ∈ M.E) (hp' : p' ∈ N.E) (he : e.toEquiv ⟨p, hp⟩ = ⟨p', hp'⟩)
    (A : Set α) : e.image (insert p A) = insert p' (e.image A) := by
  ext y; constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rcases hx with rfl | hxA
    · exact Or.inl (congr_arg Subtype.val he)
    · exact Or.inr ⟨e.toEquiv x, ⟨x, hxA, rfl⟩, rfl⟩
  · rintro (rfl | ⟨_, ⟨x, hxA, rfl⟩, rfl⟩)
    · exact ⟨e.toEquiv ⟨p, hp⟩, ⟨⟨p, hp⟩, Or.inl rfl, rfl⟩, congr_arg Subtype.val he⟩
    · exact ⟨e.toEquiv x, ⟨x, Or.inr hxA, rfl⟩, rfl⟩

/-- Functorial matroid isomorphism for `twoSumSum` along basepoint-preserving matroid isomorphisms
`e₁ : M₁.Iso M₁'` and `e₂ : M₂.Iso M₂'`. -/
noncomputable def twoSumSumIso {α β α' β' : Type*}
    {M₁ : Matroid α} {M₂ : Matroid β} {M₁' : Matroid α'} {M₂' : Matroid β'}
    [RankFinite M₁] [RankFinite M₂] [RankFinite M₁'] [RankFinite M₂']
    {p₁ : α} {p₂ : β} {p₁' : α'} {p₂' : β'}
    (e₁ : M₁.Iso M₁') (e₂ : M₂.Iso M₂')
    (hp₁ : M₁.IsNonloop p₁) (hp₂ : M₂.IsNonloop p₂)
    (hp₁' : M₁'.IsNonloop p₁') (hp₂' : M₂'.IsNonloop p₂')
    (he₁ : e₁.toEquiv ⟨p₁, hp₁.mem_ground⟩ = ⟨p₁', hp₁'.mem_ground⟩)
    (he₂ : e₂.toEquiv ⟨p₂, hp₂.mem_ground⟩ = ⟨p₂', hp₂'.mem_ground⟩) :
    (twoSumSum M₁ M₂ p₁ p₂).Iso (twoSumSum M₁' M₂' p₁' p₂') :=
  let g : (twoSumSum M₁ M₂ p₁ p₂).E ≃ (twoSumSum M₁' M₂' p₁' p₂').E :=
    { toFun := fun z ↦ match h : z.val with
        | Sum.inl x =>
          let hx := mem_twoSumSum_ground_inl.mp (h ▸ z.property)
          ⟨Sum.inl (e₁.toEquiv ⟨x, hx.1⟩).val, mem_twoSumSum_ground_inl.mpr
            ⟨(e₁.toEquiv ⟨x, hx.1⟩).property, fun hEq ↦ hx.2 <| congr_arg Subtype.val <|
              e₁.toEquiv.injective (Subtype.ext hEq |>.trans he₁.symm)⟩⟩
        | Sum.inr y =>
          let hy := mem_twoSumSum_ground_inr.mp (h ▸ z.property)
          ⟨Sum.inr (e₂.toEquiv ⟨y, hy.1⟩).val, mem_twoSumSum_ground_inr.mpr
            ⟨(e₂.toEquiv ⟨y, hy.1⟩).property, fun hEq ↦ hy.2 <| congr_arg Subtype.val <|
              e₂.toEquiv.injective (Subtype.ext hEq |>.trans he₂.symm)⟩⟩
      invFun := fun z ↦ match h : z.val with
        | Sum.inl x =>
          let hx := mem_twoSumSum_ground_inl.mp (h ▸ z.property)
          ⟨Sum.inl (e₁.toEquiv.symm ⟨x, hx.1⟩).val, mem_twoSumSum_ground_inl.mpr
            ⟨(e₁.toEquiv.symm ⟨x, hx.1⟩).property, fun hEq ↦ hx.2 <| congr_arg Subtype.val <|
              (e₁.toEquiv.apply_symm_apply ⟨x, hx.1⟩).symm.trans <|
                (congr_arg e₁.toEquiv (Subtype.ext hEq)).trans he₁⟩⟩
        | Sum.inr y =>
          let hy := mem_twoSumSum_ground_inr.mp (h ▸ z.property)
          ⟨Sum.inr (e₂.toEquiv.symm ⟨y, hy.1⟩).val, mem_twoSumSum_ground_inr.mpr
            ⟨(e₂.toEquiv.symm ⟨y, hy.1⟩).property, fun hEq ↦ hy.2 <| congr_arg Subtype.val <|
              (e₂.toEquiv.apply_symm_apply ⟨y, hy.1⟩).symm.trans <|
                (congr_arg e₂.toEquiv (Subtype.ext hEq)).trans he₂⟩⟩
      left_inv := fun ⟨z, hz⟩ ↦ by cases z <;> exact Subtype.ext (by simp)
      right_inv := fun ⟨z, hz⟩ ↦ by cases z <;> exact Subtype.ext (by simp) }
  Iso.ofForallIndep g fun S ↦ by
    set I : Set (α ⊕ β) := (↑) '' S
    set I' : Set (α' ⊕ β') := (↑) '' (g '' S)
    have hIE : I ⊆ (twoSumSum M₁ M₂ p₁ p₂).E := fun _ ⟨z, _, h⟩ ↦ h ▸ z.property
    have hI'E : I' ⊆ (twoSumSum M₁' M₂' p₁' p₂').E := fun _ ⟨z, _, h⟩ ↦ h ▸ z.property
    have hI₁ : Sum.inl ⁻¹' I ⊆ M₁.E := fun _ hx ↦ (mem_twoSumSum_ground_inl.mp (hIE hx)).1
    have hI₂ : Sum.inr ⁻¹' I ⊆ M₂.E := fun _ hy ↦ (mem_twoSumSum_ground_inr.mp (hIE hy)).1
    have himg₁ : Sum.inl ⁻¹' I' = e₁.image (Sum.inl ⁻¹' I) := by
      ext x'; constructor
      · rintro ⟨_, ⟨⟨z, hz⟩, hzS, rfl⟩, hEq⟩
        cases z with
        | inl x =>
          simp only [g, Equiv.coe_fn_mk, Sum.inl.injEq] at hEq
          exact ⟨e₁.toEquiv ⟨x, (mem_twoSumSum_ground_inl.mp hz).1⟩,
            ⟨⟨x, (mem_twoSumSum_ground_inl.mp hz).1⟩, ⟨⟨Sum.inl x, hz⟩, hzS, rfl⟩, rfl⟩, hEq⟩
        | inr y => simp [g] at hEq
      · rintro ⟨_, ⟨⟨x, hx⟩, ⟨⟨z, hz⟩, hzS, hzx⟩, rfl⟩, rfl⟩
        cases z with
        | inl x0 =>
          have hxx : x0 = x := Sum.inl.inj hzx; subst hxx
          exact ⟨g ⟨Sum.inl x0, hz⟩, ⟨⟨Sum.inl x0, hz⟩, hzS, rfl⟩, rfl⟩
        | inr y => exact absurd hzx Sum.inr_ne_inl
    have himg₂ : Sum.inr ⁻¹' I' = e₂.image (Sum.inr ⁻¹' I) := by
      ext y'; constructor
      · rintro ⟨_, ⟨⟨z, hz⟩, hzS, rfl⟩, hEq⟩
        cases z with
        | inl x => simp [g] at hEq
        | inr y =>
          simp only [g, Equiv.coe_fn_mk, Sum.inr.injEq] at hEq
          exact ⟨e₂.toEquiv ⟨y, (mem_twoSumSum_ground_inr.mp hz).1⟩,
            ⟨⟨y, (mem_twoSumSum_ground_inr.mp hz).1⟩, ⟨⟨Sum.inr y, hz⟩, hzS, rfl⟩, rfl⟩, hEq⟩
      · rintro ⟨_, ⟨⟨y, hy⟩, ⟨⟨z, hz⟩, hzS, hzy⟩, rfl⟩, rfl⟩
        cases z with
        | inl x => exact absurd hzy Sum.inl_ne_inr
        | inr y0 =>
          have hyy : y0 = y := Sum.inr.inj hzy; subst hyy
          exact ⟨g ⟨Sum.inr y0, hz⟩, ⟨⟨Sum.inr y0, hz⟩, hzS, rfl⟩, rfl⟩
    rw [twoSumSum_indep_iff_of_subset hp₁ hp₂ hIE, twoSumSum_indep_iff_of_subset hp₁' hp₂' hI'E,
      himg₁, himg₂, ← iso_image_insert e₁ hp₁.mem_ground hp₁'.mem_ground he₁,
      ← iso_image_insert e₂ hp₂.mem_ground hp₂'.mem_ground he₂,
      e₁.indep_image_iff hI₁, e₂.indep_image_iff hI₂,
      e₁.indep_image_iff (insert_subset hp₁.mem_ground hI₁),
      e₂.indep_image_iff (insert_subset hp₂.mem_ground hI₂)]

/-- Automorphism of the uniform matroid `unif k n` swapping elements `p` and `q`. -/
def unifSwapIso (k n : ℕ) (p q : Fin n) : (unif k n).Iso (unif k n) :=
  let g : (unif k n).E ≃ (unif k n).E := (Equiv.swap p q).subtypeEquiv fun _ ↦ Iff.rfl
  Iso.ofForallIndep g fun I ↦ by
    have himg : ((↑) '' (g '' I) : Set (Fin n)) = Equiv.swap p q '' ((↑) '' I) := by
      ext x; constructor
      · rintro ⟨_, ⟨a, haI, rfl⟩, rfl⟩; exact ⟨a.val, ⟨a, haI, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨a, haI, rfl⟩, rfl⟩; exact ⟨g a, ⟨a, haI, rfl⟩, rfl⟩
    rw [himg, unif_indep_iff, unif_indep_iff, (Equiv.swap p q).injective.encard_image]

/-- `unifSwapIso k n p q` maps `p` to `q`. -/
lemma unifSwapIso_apply_left (k n : ℕ) (p q : Fin n) :
    (unifSwapIso k n p q).toEquiv ⟨p, mem_univ p⟩ = ⟨q, mem_univ q⟩ :=
  Subtype.ext (Equiv.swap_apply_left p q)

private def fanoCycleLinEquiv : (Fin 3 → ZMod 2) ≃ₗ[ZMod 2] (Fin 3 → ZMod 2) where
  toFun v := ![v 2, v 0 + v 2, v 1]
  invFun w := ![w 1 + w 0, w 2, w 0]
  map_add' u v := by ext i; fin_cases i <;> simp; ring
  map_smul' c v := by ext i; fin_cases i <;> simp; ring
  left_inv v := by
    ext i; fin_cases i
    · exact (by decide : ∀ a x : ZMod 2, a + x + x = a) (v 0) (v 2)
    · rfl
    · rfl
  right_inv w := by
    ext i; fin_cases i
    · rfl
    · exact (by decide : ∀ a x : ZMod 2, a + x + x = a) (w 1) (w 0)
    · rfl

private def fanoCyclePerm : Fin 7 ≃ Fin 7 where
  toFun := ![1, 2, 3, 4, 6, 0, 5]
  invFun := ![5, 0, 1, 2, 3, 6, 4]
  left_inv := by decide
  right_inv := by decide

private lemma fanoCycleLinEquiv_fanoVec (i : Fin 7) :
    fanoCycleLinEquiv (fanoVec i) = fanoVec (fanoCyclePerm i) := by
  fin_cases i <;> ext j <;> fin_cases j <;> decide

private noncomputable def fanoCycleIso : fanoMatroid.Iso fanoMatroid :=
  let g : fanoMatroid.E ≃ fanoMatroid.E := fanoCyclePerm.subtypeEquiv fun _ ↦ Iff.rfl
  Iso.ofForallIndep g fun I ↦ by
    change (vectorMatroid (ZMod 2) fanoVec Set.univ).Indep ((↑) '' I) ↔
      (vectorMatroid (ZMod 2) fanoVec Set.univ).Indep ((↑) '' (g '' I))
    rw [vectorMatroid_indep_iff, vectorMatroid_indep_iff,
      and_iff_right (subset_univ _), and_iff_right (subset_univ _)]
    have himg : ((↑) '' (g '' I) : Set (Fin 7)) = fanoCyclePerm '' ((↑) '' I) := by
      ext x; constructor
      · rintro ⟨_, ⟨a, haI, rfl⟩, rfl⟩; exact ⟨a.val, ⟨a, haI, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨a, haI, rfl⟩, rfl⟩; exact ⟨g a, ⟨a, haI, rfl⟩, rfl⟩
    let eI : ((↑) '' I : Set (Fin 7)) ≃ ((↑) '' (g '' I) : Set (Fin 7)) :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨fanoCyclePerm x, himg ▸ mem_image_of_mem _ hx⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨fanoCyclePerm.symm y, by
          rw [himg] at hy; rcases hy with ⟨x, hx, rfl⟩; simpa using hx⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (fanoCyclePerm.symm_apply_apply x)
        right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (fanoCyclePerm.apply_symm_apply y) }
    have hcomp : (fanoCycleLinEquiv.toLinearMap ∘ fun x : ((↑) '' I : Set (Fin 7)) ↦
        fanoVec x.val) = (fun y : ((↑) '' (g '' I) : Set (Fin 7)) ↦ fanoVec y.val) ∘ eI := by
      ext x j; exact congr_fun (fanoCycleLinEquiv_fanoVec x.val) j
    rw [← fanoCycleLinEquiv.toLinearMap.linearIndependent_iff_of_injOn
      fanoCycleLinEquiv.injective.injOn, hcomp, linearIndependent_equiv eI]

private noncomputable def fanoCycleIsoPow : ℕ → fanoMatroid.Iso fanoMatroid
  | 0 => Iso.refl fanoMatroid
  | k + 1 => (fanoCycleIsoPow k).trans fanoCycleIso

private lemma fanoCycleIsoPow_apply (k : ℕ) (x : Fin 7) :
    (fanoCycleIsoPow k).toEquiv ⟨x, mem_univ x⟩ = ⟨(fanoCyclePerm^[k]) x, mem_univ _⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [fanoCycleIsoPow, Iso.trans_toEquiv, Equiv.trans_apply, ih,
      Function.iterate_succ_apply']
    rfl

private def fanoOrbitIdx : Fin 7 → ℕ := ![0, 1, 2, 3, 4, 6, 5]

private lemma fanoCyclePerm_iterate_orbitIdx (p : Fin 7) :
    (fanoCyclePerm^[fanoOrbitIdx p]) 0 = p := by
  fin_cases p <;> decide

/-- Transitivity of the automorphism group of the Fano matroid $F_7$: for any `p q : Fin 7`,
there is an automorphism of `fanoMatroid` mapping `p` to `q`. -/
theorem fanoMatroid_exists_iso_apply (p q : Fin 7) :
    ∃ e : fanoMatroid.Iso fanoMatroid, e.toEquiv ⟨p, mem_univ p⟩ = ⟨q, mem_univ q⟩ := by
  refine ⟨(fanoCycleIsoPow (fanoOrbitIdx p)).symm.trans (fanoCycleIsoPow (fanoOrbitIdx q)), ?_⟩
  have hp : (fanoCycleIsoPow (fanoOrbitIdx p)).toEquiv ⟨0, mem_univ 0⟩ = ⟨p, mem_univ p⟩ := by
    rw [fanoCycleIsoPow_apply, fanoCyclePerm_iterate_orbitIdx]
  have hq : (fanoCycleIsoPow (fanoOrbitIdx q)).toEquiv ⟨0, mem_univ 0⟩ = ⟨q, mem_univ q⟩ := by
    rw [fanoCycleIsoPow_apply, fanoCyclePerm_iterate_orbitIdx]
  simp only [Iso.trans_toEquiv, Iso.symm_toEquiv, Equiv.trans_apply]
  rw [← hp, Equiv.symm_apply_apply, hq]

/-- Transitivity of the automorphism group of the dual Fano matroid $F_7^*$: for any `p q : Fin 7`,
there is an automorphism of `fanoMatroid✶` mapping `p` to `q`. -/
theorem fanoMatroid_dual_exists_iso_apply (p q : Fin 7) :
    ∃ e : fanoMatroid✶.Iso fanoMatroid✶, e.toEquiv ⟨p, mem_univ p⟩ = ⟨q, mem_univ q⟩ := by
  obtain ⟨e, he⟩ := fanoMatroid_exists_iso_apply p q
  exact ⟨e.dual, he⟩

/-- Basepoint independence of $U_{2, 4} \oplus_2 F_7$: for every choice of basepoints
`p₁ : Fin 4` and `p₂ : Fin 7`, `twoSumSum (unif 2 4) fanoMatroid p₁ p₂` is isomorphic to
`unifTwoFourTwoSumFano`. -/
theorem twoSumSum_unif_two_four_fanoMatroid_isIso (p₁ : Fin 4) (p₂ : Fin 7) :
    (twoSumSum (unif 2 4) fanoMatroid p₁ p₂).IsIso unifTwoFourTwoSumFano := by
  obtain ⟨e₂, he₂⟩ := fanoMatroid_exists_iso_apply p₂ 0
  exact ⟨twoSumSumIso (unifSwapIso 2 4 p₁ 0) e₂
    (unif_two_four_isNonloop p₁) (fanoMatroid_isNonloop p₂)
    (unif_two_four_isNonloop 0) (fanoMatroid_isNonloop 0)
    (unifSwapIso_apply_left 2 4 p₁ 0) he₂⟩

/-- Basepoint independence of $U_{2, 4} \oplus_2 F_7^*$: for every choice of basepoints
`p₁ : Fin 4` and `p₂ : Fin 7`, `twoSumSum (unif 2 4) fanoMatroid✶ p₁ p₂` is isomorphic to
`unifTwoFourTwoSumFanoDual`. -/
theorem twoSumSum_unif_two_four_fanoMatroid_dual_isIso (p₁ : Fin 4) (p₂ : Fin 7) :
    (twoSumSum (unif 2 4) fanoMatroid✶ p₁ p₂).IsIso unifTwoFourTwoSumFanoDual := by
  obtain ⟨e₂, he₂⟩ := fanoMatroid_dual_exists_iso_apply p₂ 0
  exact ⟨twoSumSumIso (unifSwapIso 2 4 p₁ 0) e₂
    (unif_two_four_isNonloop p₁) (fanoMatroid_dual_isNonloop p₂)
    (unif_two_four_isNonloop 0) (fanoMatroid_dual_isNonloop 0)
    (unifSwapIso_apply_left 2 4 p₁ 0) he₂⟩

end CompositeObstructions

/-! ### 4. Bordered Binary Cores, $\mathrm{AG}(3, 2)'$, and $T_{12}'$ -/

section RelaxedBinaryObstructions

private def borderedCoreBin {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod 2) :=
  Matrix.of fun i j ↦ Fin.cases (Fin.cases 0 (fun _ ↦ 1) j)
    (fun i' ↦ Fin.cases 1 (fun j' ↦ (B i' j' : ZMod 2)) j) i

private lemma borderedCoreBin_zero_zero {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) :
    borderedCoreBin B 0 0 = 0 := rfl

private lemma borderedCoreBin_zero_succ {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) (j : Fin m) :
    borderedCoreBin B 0 j.succ = 1 := rfl

private lemma borderedCoreBin_succ_zero {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) (i : Fin m) :
    borderedCoreBin B i.succ 0 = 1 := rfl

private lemma borderedCoreBin_succ_succ {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) (i j : Fin m) :
    borderedCoreBin B i.succ j.succ = (B i j : ZMod 2) := rfl

private lemma isCircuitHyperplane_singleExchangeSet_borderedCoreBin
    {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) :
    (reducedVectorMatroid (ZMod 2) (borderedCoreBin B)).IsCircuitHyperplane
      (singleExchangeSet (0 : Fin (m + 1)) (0 : Fin (m + 1))) := by
  let A := borderedCoreBin B
  let J := singleExchangeSet (0 : Fin (m + 1)) (0 : Fin (m + 1))
  let eJ : Option (Fin m) ≃ J :=
    { toFun := fun
        | none => ⟨Sum.inr 0, by simp [J]⟩
        | some i => ⟨Sum.inl i.succ, by simp [J]⟩
      invFun := fun ⟨x, hx⟩ ↦ match x with
        | Sum.inl i => some (i.pred ((inl_mem_singleExchangeSet_iff 0 i 0).mp hx))
        | Sum.inr _ => none
      left_inv := fun o ↦ by cases o <;> simp
      right_inv := fun ⟨x, hx⟩ ↦ by
        cases x with
        | inl _ => exact Subtype.ext (by simp)
        | inr j => exact Subtype.ext (by simp [(inr_mem_singleExchangeSet_iff 0 0 j).mp hx]) }
  have hC : (reducedVectorMatroid (ZMod 2) A).IsCircuit J := by
    rw [isCircuit_iff_dep_forall_sdiff_singleton_indep, dep_iff, reducedVectorMatroid_ground,
      and_iff_left (subset_univ J), reducedVectorMatroid_indep_iff]
    refine ⟨fun hli ↦ one_ne_zero (Fintype.linearIndependent_iff.mp
        ((linearIndependent_equiv eJ).mpr hli) (fun _ ↦ 1) (by
          ext k; rw [Finset.sum_apply, Fintype.sum_option, Pi.zero_apply]
          refine Fin.cases (by simp [eJ, A, borderedCoreBin_zero_zero]) (fun i' ↦ ?_) k
          simp only [Function.comp_apply, eJ, Equiv.coe_fn_mk, one_smul,
            Matrix.reducedCols_col_inr, Matrix.reducedCols_col_inl, Matrix.col_apply,
            Pi.single_apply, A, borderedCoreBin_succ_zero]
          rw [Finset.sum_eq_single i'
            (fun x _ hne ↦ by simp [(Fin.succ_injective _).ne hne.symm])
            (fun h ↦ absurd (Finset.mem_univ i') h)]
          simp only [↓reduceIte]; exact (by decide : (1 : ZMod 2) + 1 = 0)) none),
      fun e heJ ↦ (reducedVectorMatroid_indep_iff (ZMod 2) A).mpr <|
        linearIndependent_sdiff_of_equiv_option heJ eJ A.reducedCols.col fun d hd0 hdsum o ↦ ?_⟩
    have hd_none : d none = 0 := by
      cases ho₀ : eJ.symm ⟨e, heJ⟩ with
      | none => rwa [ho₀] at hd0
      | some k₀ =>
        have hdk : d (some k₀) = 0 := by rwa [ho₀] at hd0
        have hk := congr_fun hdsum k₀.succ
        simp only [eJ, Equiv.coe_fn_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
          Pi.zero_apply, Matrix.reducedCols_col_inr, Matrix.reducedCols_col_inl, Matrix.col_apply,
          A, borderedCoreBin_succ_zero, mul_one] at hk
        rw [Finset.sum_eq_single k₀ (fun i _ hne ↦ by simp [(Fin.succ_injective _).ne hne.symm])
          (fun h ↦ absurd (Finset.mem_univ k₀) h)] at hk
        simpa [hdk] using hk
    cases o with
    | none => exact hd_none
    | some i =>
      have hi := congr_fun hdsum i.succ
      simp only [eJ, Equiv.coe_fn_mk, hd_none, zero_smul, zero_add, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.reducedCols_col_inl, Pi.zero_apply] at hi
      rw [Finset.sum_eq_single i (fun k _ hne ↦ by simp [(Fin.succ_injective _).ne hne.symm])
        (fun h ↦ absurd (Finset.mem_univ i) h)] at hi
      simpa using hi
  refine ⟨hC, reducedVectorMatroid_isHyperplane_of_isCircuit_linearMap A hC
    (ncard_singleExchangeSet 0 0)
    (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin (m + 1) ↦ ZMod 2) 0) fun e ↦ ?_⟩
  cases e with
  | inl i =>
    simp only [LinearMap.proj_apply, Matrix.reducedCols_col_inl, Pi.single_apply,
      inl_mem_singleExchangeSet_iff]
    by_cases hi : i = 0 <;> simp [hi, eq_comm]
  | inr j =>
    exact Fin.cases (by simp [A, borderedCoreBin_zero_zero])
      (fun _ ↦ by simp [A, borderedCoreBin_zero_succ]) j

private lemma isCircuitHyperplane_compl_singleExchangeSet_borderedCoreBin
    {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) (hm : (m : ZMod 2) = 1)
    (hrow : ∀ i : Fin m, ∑ j : Fin m, (B i j : ZMod 2) = 0)
    (hcol : ∀ j : Fin m, ∑ i : Fin m, (B i j : ZMod 2) = 0)
    (hker : ∀ v : Fin m → ZMod 2,
      (∀ i : Fin m, ∑ j : Fin m, (B i j : ZMod 2) * v j = 0) → v = 0 ∨ v = fun _ ↦ 1) :
    (reducedVectorMatroid (ZMod 2) (borderedCoreBin B)).IsCircuitHyperplane
      (singleExchangeSet (0 : Fin (m + 1)) (0 : Fin (m + 1)))ᶜ := by
  let A := borderedCoreBin B
  let K : Set (Fin (m + 1) ⊕ Fin (m + 1)) :=
    (singleExchangeSet (0 : Fin (m + 1)) (0 : Fin (m + 1)))ᶜ
  have hKcard : K.ncard = Fintype.card (Fin (m + 1)) := by
    have h1 := ncard_add_ncard_compl (singleExchangeSet (0 : Fin (m + 1)) (0 : Fin (m + 1)))
    rw [ncard_singleExchangeSet, Fintype.card_fin, Nat.card_eq_fintype_card, Fintype.card_sum,
      Fintype.card_fin] at h1
    dsimp only [K]; rw [Fintype.card_fin]; omega
  let eK : Option (Fin m) ≃ K :=
    { toFun := fun
        | none => ⟨Sum.inl 0, by simp [K]⟩
        | some j => ⟨Sum.inr j.succ, by simp [K]⟩
      invFun := fun ⟨x, hx⟩ ↦ match x with
        | Sum.inl _ => none | Sum.inr j => some (j.pred (by simpa [K] using hx))
      left_inv := fun o ↦ by cases o <;> simp
      right_inv := fun ⟨x, hx⟩ ↦ by
        cases x with
        | inl i => exact Subtype.ext (by simp [show i = 0 by simpa [K] using hx])
        | inr _ => exact Subtype.ext (by simp) }
  have hC : (reducedVectorMatroid (ZMod 2) A).IsCircuit K := by
    rw [isCircuit_iff_dep_forall_sdiff_singleton_indep, dep_iff, reducedVectorMatroid_ground,
      and_iff_left (subset_univ K), reducedVectorMatroid_indep_iff]
    refine ⟨fun hli ↦ one_ne_zero (Fintype.linearIndependent_iff.mp
        ((linearIndependent_equiv eK).mpr hli) (fun _ ↦ 1) (by
          ext k; rw [Finset.sum_apply, Fintype.sum_option, Pi.zero_apply]
          refine Fin.cases ?_ (fun i' ↦ by simp [eK, A, borderedCoreBin_succ_succ, hrow i']) k
          simp only [Function.comp_apply, eK, Equiv.coe_fn_mk, one_smul,
            Matrix.reducedCols_col_inl, Matrix.reducedCols_col_inr, Matrix.col_apply,
            Pi.single_apply, ↓reduceIte, A, borderedCoreBin_zero_succ, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hm]
          exact (by decide : (1 : ZMod 2) + 1 = 0)) none),
      fun e heK ↦ (reducedVectorMatroid_indep_iff (ZMod 2) A).mpr <|
        linearIndependent_sdiff_of_equiv_option heK eK A.reducedCols.col fun d hd0 hdsum o ↦ ?_⟩
    have hBv : ∀ i : Fin m, ∑ j : Fin m, (B i j : ZMod 2) * d (some j) = 0 := fun i ↦ by
      have h := congr_fun hdsum i.succ
      simp only [eK, Equiv.coe_fn_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
        Pi.zero_apply, Matrix.reducedCols_col_inl, Pi.single_apply, Fin.succ_ne_zero, ↓reduceIte,
        mul_zero, zero_add, Matrix.reducedCols_col_inr, Matrix.col_apply, A,
        borderedCoreBin_succ_succ] at h
      simpa [mul_comm] using h
    have hv0 : (fun j : Fin m ↦ d (some j)) = 0 :=
      (hker (fun j ↦ d (some j)) hBv).resolve_right fun hv1 ↦ by
        cases ho₀ : eK.symm ⟨e, heK⟩ with
        | none =>
          have hdn : d none = 0 := by rwa [ho₀] at hd0
          have h0 := congr_fun hdsum 0
          simp only [eK, Equiv.coe_fn_mk, hdn, zero_smul, zero_add, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, Matrix.reducedCols_col_inr, Matrix.col_apply, A, borderedCoreBin_zero_succ,
            mul_one, Pi.zero_apply] at h0
          have hsum1 : ∑ j : Fin m, d (some j) = (m : ZMod 2) := by
            have : ∀ j, d (some j) = 1 := fun j ↦ congr_fun hv1 j; simp [this]
          rw [hsum1, hm] at h0; exact one_ne_zero h0
        | some j₀ =>
          exact one_ne_zero ((congr_fun hv1 j₀).symm.trans (by rwa [ho₀] at hd0))
    have hdn0 : d none = 0 := by
      have hsum0 : ∑ j : Fin m, d (some j) * A 0 j.succ = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [congr_fun hv0 j]; simp
      simpa [eK, Matrix.col_apply, hsum0] using congr_fun hdsum 0
    cases o with | none => exact hdn0 | some j => exact congr_fun hv0 j
  let ψ : (Fin (m + 1) → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun w ↦ ∑ i : Fin m, w i.succ
      map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.mul_sum] }
  refine ⟨hC,
    reducedVectorMatroid_isHyperplane_of_isCircuit_linearMap A hC hKcard ψ fun e ↦ ?_⟩
  cases e with
  | inl i =>
    refine Fin.cases (by simp [ψ]) (fun i' ↦ ?_) i
    suffices ψ (A.reducedCols.col (Sum.inl i'.succ)) = 1 by rw [this]; simp
    rw [Matrix.reducedCols_col_inl]
    change ∑ k : Fin m, (Pi.single i'.succ (1 : ZMod 2) : Fin (m + 1) → ZMod 2) k.succ = 1
    rw [Finset.sum_eq_single i' (fun k _ hne ↦ by simp [(Fin.succ_injective _).ne hne])
      (fun h ↦ absurd (Finset.mem_univ i') h)]; simp
  | inr j =>
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · suffices ψ (A.reducedCols.col (Sum.inr 0)) = 1 by rw [this]; simp
      change ∑ i : Fin m, A.reducedCols i.succ (Sum.inr 0) = 1
      simp [A, borderedCoreBin_succ_zero, hm]
    · suffices ψ (A.reducedCols.col (Sum.inr j'.succ)) = 0 by rw [this]; simp
      change ∑ i : Fin m, A.reducedCols i.succ (Sum.inr j'.succ) = 0
      simp [A, borderedCoreBin_succ_succ, hcol j']

/-- **General Non-Ternarity for Bordered Odd-Determinant Relaxations**: if `B` is a binary integer
matrix of determinant `2`, then relaxing `singleExchangeSet 0 0` in the binary reduced vector
matroid of the bordered matrix `D_2(B)` produces a non-ternary matroid. -/
theorem not_isTernary_relax_borderedD2_of_det_eq_two {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : B.IsBinaryMatrix) (hdet : B.det = 2) :
    ¬ ((reducedVectorMatroid (ZMod 2)
      (Matrix.of fun (i j : Fin (m + 1)) ↦
        Fin.cases (Fin.cases 0 (fun _ ↦ 1) j)
          (fun i' ↦ Fin.cases 1 (fun j' ↦ (B i' j' : ZMod 2)) j) i)).relax
      (singleExchangeSet (0 : Fin (m + 1)) (0 : Fin (m + 1)))).IsTernary := fun hT ↦ by
  let A := borderedCoreBin B
  let N := reducedVectorMatroid (ZMod 2) A
  let J := singleExchangeSet (0 : Fin (m + 1)) (0 : Fin (m + 1))
  have hJ : N.IsCircuitHyperplane J := isCircuitHyperplane_singleExchangeSet_borderedCoreBin B
  have hB0 : (N.relax J).IsBase (Set.range (Sum.inl : Fin (m + 1) → _)) :=
    hJ.relax_isBase_of_isBase (reducedVectorMatroid_isBase_range_inl (ZMod 2) A)
  obtain ⟨R, hMR⟩ := hT.exists_eq_reducedVectorMatroid (relax_ground N J) hB0
  change N.relax J = reducedVectorMatroid (ZMod 3) R at hMR
  have ha : R 0 0 ≠ 0 :=
    (reducedVectorMatroid_isBase_singleExchangeSet_iff R 0 0).mp (hMR ▸ hJ.relax_isBase)
  have hmatch : ∀ (k : ℕ) (f g : Fin k ↪ Fin (m + 1)),
      ¬ (Set.range f = {0} ∧ Set.range g = {0}) →
      ((A.submatrix f g).det ≠ 0 ↔ (R.submatrix f g).det ≠ 0) :=
    (reducedVectorMatroid_isBase_iff_of_ne_singleExchangeSet_iff A R 0 0).mp fun X hX ↦ by
      rw [← hMR, hJ.relax_isBase_iff, or_iff_left hX]
  have h1x1 : ∀ (i j : Fin (m + 1)), ¬ (i = 0 ∧ j = 0) → (A i j ≠ 0 ↔ R i j ≠ 0) :=
    fun i j hij ↦ by
      let f : Fin 1 ↪ Fin (m + 1) := ⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩
      let g : Fin 1 ↪ Fin (m + 1) := ⟨fun _ ↦ j, fun a b _ ↦ Subsingleton.elim a b⟩
      have h := hmatch 1 f g fun ⟨hf, hg⟩ ↦
        hij ⟨mem_singleton_iff.mp (hf ▸ mem_range_self (0 : Fin 1)),
          mem_singleton_iff.mp (hg ▸ mem_range_self (0 : Fin 1))⟩
      rw [Matrix.det_fin_one, Matrix.det_fin_one] at h; exact h
  have hs : ∀ i : Fin m, R i.succ 0 ≠ 0 := fun i ↦
    (h1x1 i.succ 0 (by simp)).mp (by simp [A, borderedCoreBin_succ_zero])
  have ht : ∀ j : Fin m, R 0 j.succ ≠ 0 := fun j ↦
    (h1x1 0 j.succ (by simp)).mp (by simp [A, borderedCoreBin_zero_succ])
  have hz3 : ∀ a s t x : ZMod 3, a ≠ 0 → s ≠ 0 → t ≠ 0 → x ≠ 0 →
      a * x - t * s ≠ 0 → x = (-a) * s * t := fun a s t x ha' hs' ht' hx' hne ↦ by
    rcases zmod3_ne_zero_iff a ha' with rfl | rfl <;>
      rcases zmod3_ne_zero_iff s hs' with rfl | rfl <;>
      rcases zmod3_ne_zero_iff t ht' with rfl | rfl <;>
      rcases zmod3_ne_zero_iff x hx' with rfl | rfl <;> simp_all
  let mk2 : Fin m → (Fin 2 ↪ Fin (m + 1)) := fun k ↦ ⟨![0, k.succ], fun a b h ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero k)]⟩
  have hRentry : ∀ i j : Fin m,
      R i.succ j.succ = (-R 0 0) * R i.succ 0 * (B i j : ZMod 3) * R 0 j.succ := fun i j ↦ by
    rcases hB i j with hij | hij
    · have h0 : R i.succ j.succ = 0 := not_ne_iff.mp <|
        (h1x1 i.succ j.succ (by simp)).not.mp (by simp [A, borderedCoreBin_succ_succ, hij])
      simp [h0, hij]
    · have hxne : R i.succ j.succ ≠ 0 :=
        (h1x1 i.succ j.succ (by simp)).mp (by simp [A, borderedCoreBin_succ_succ, hij])
      have hdet2 : (A.submatrix (mk2 i) (mk2 j)).det ≠ 0 := by
        rw [Matrix.det_fin_two]; change A 0 0 * A i.succ j.succ - A 0 j.succ * A i.succ 0 ≠ 0
        simp [A, borderedCoreBin_zero_zero, borderedCoreBin_zero_succ, borderedCoreBin_succ_zero]
      have hdet3 : R 0 0 * R i.succ j.succ - R 0 j.succ * R i.succ 0 ≠ 0 := by
        have h := (hmatch 2 (mk2 i) (mk2 j) fun ⟨hf, _⟩ ↦
          Fin.succ_ne_zero i (mem_singleton_iff.mp (hf ▸ ⟨(1 : Fin 2), rfl⟩))).mp hdet2
        rw [Matrix.det_fin_two] at h; exact h
      rw [hij, Int.cast_one, mul_one]
      exact hz3 (R 0 0) (R i.succ 0) (R 0 j.succ) (R i.succ j.succ) ha (hs i) (ht j) hxne hdet3
  let fsucc : Fin m ↪ Fin (m + 1) := ⟨Fin.succ, Fin.succ_injective m⟩
  have hfne : ¬ (Set.range fsucc = {0} ∧ Set.range fsucc = {0}) := fun ⟨hf, _⟩ ↦ by
    have hm : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp [Matrix.det_fin_zero] at hdet
    exact Fin.succ_ne_zero (⟨0, hm⟩ : Fin m)
      (mem_singleton_iff.mp (hf ▸ mem_range_self (⟨0, hm⟩ : Fin m)))
  have hdetA0 : (A.submatrix fsucc fsucc).det = 0 := by
    rw [show A.submatrix fsucc fsucc = (Int.castRingHom (ZMod 2)).mapMatrix B by
      ext i j; simp [fsucc, A, borderedCoreBin_succ_succ], ← RingHom.map_det, hdet]; decide
  have hdetRne : (R.submatrix fsucc fsucc).det ≠ 0 := by
    rw [show R.submatrix fsucc fsucc = Matrix.diagonal (fun i ↦ (-R 0 0) * R i.succ 0) *
        ((Int.castRingHom (ZMod 3)).mapMatrix B) * Matrix.diagonal (fun j ↦ R 0 j.succ) by
          ext i j; simp [fsucc, Matrix.diagonal_mul, Matrix.mul_diagonal, hRentry i j],
      Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
      ← RingHom.map_det, hdet]
    exact mul_ne_zero (mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ mul_ne_zero (neg_ne_zero.mpr ha) (hs i))
      (by decide)) (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ht j)
  exact ((hmatch m fsucc fsucc hfne).mpr hdetRne) hdetA0

/-- The `4 × 4` binary bordered odd-cycle matrix $D_2(C_3)$ representing $\mathrm{AG}(3, 2)$. -/
def ag32Matrix : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of fun i j ↦ Fin.cases (Fin.cases 0 (fun _ ↦ 1) j)
    (fun i' ↦ Fin.cases 1 (fun j' ↦ (Matrix.oddCycleCoreThree i' j' : ZMod 2)) j) i

/-- Unfolded definition of `Matroid.ag32Matrix`. -/
lemma ag32Matrix_def : ag32Matrix = Matrix.of fun i j ↦ Fin.cases (Fin.cases 0 (fun _ ↦ 1) j)
    (fun i' ↦ Fin.cases 1 (fun j' ↦ (Matrix.oddCycleCoreThree i' j' : ZMod 2)) j) i := rfl

/-- The rank-4 binary affine geometry $\mathrm{AG}(3, 2) = M[I_4 \mid D_2(C_3)]$ on
`Fin 4 ⊕ Fin 4`. -/
def ag32Matroid : Matroid (Fin 4 ⊕ Fin 4) := reducedVectorMatroid (ZMod 2) ag32Matrix

/-- Unfolded definition of `Matroid.ag32Matroid`. -/
lemma ag32Matroid_def : ag32Matroid = reducedVectorMatroid (ZMod 2) ag32Matrix := rfl

/-- The canonical obstruction $\mathrm{AG}(3, 2)'$, obtained from `ag32Matroid` by relaxing
`singleExchangeSet 0 0`. -/
noncomputable def ag32PrimeMatroid : Matroid (Fin 4 ⊕ Fin 4) :=
  ag32Matroid.relax (singleExchangeSet 0 0)

/-- Unfolded definition of `Matroid.ag32PrimeMatroid`. -/
lemma ag32PrimeMatroid_def :
    ag32PrimeMatroid = ag32Matroid.relax (singleExchangeSet 0 0) := rfl

/-- The `6 × 6` binary bordered odd-cycle matrix $D_2(C_5)$ representing $T_{12}$. -/
def t12Matrix : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of fun i j ↦ Fin.cases (Fin.cases 0 (fun _ ↦ 1) j)
    (fun i' ↦ Fin.cases 1 (fun j' ↦ (Matrix.oddCycleCoreFive i' j' : ZMod 2)) j) i

/-- Unfolded definition of `Matroid.t12Matrix`. -/
lemma t12Matrix_def : t12Matrix = Matrix.of fun i j ↦ Fin.cases (Fin.cases 0 (fun _ ↦ 1) j)
    (fun i' ↦ Fin.cases 1 (fun j' ↦ (Matrix.oddCycleCoreFive i' j' : ZMod 2)) j) i := rfl

/-- The rank-6 binary matroid $T_{12} = M[I_6 \mid D_2(C_5)]$ on `Fin 6 ⊕ Fin 6`. -/
def t12Matroid : Matroid (Fin 6 ⊕ Fin 6) := reducedVectorMatroid (ZMod 2) t12Matrix

/-- Unfolded definition of `Matroid.t12Matroid`. -/
lemma t12Matroid_def : t12Matroid = reducedVectorMatroid (ZMod 2) t12Matrix := rfl

/-- The canonical obstruction $T_{12}'$, obtained from `t12Matroid` by relaxing
`singleExchangeSet 0 0`. -/
noncomputable def t12PrimeMatroid : Matroid (Fin 6 ⊕ Fin 6) :=
  t12Matroid.relax (singleExchangeSet 0 0)

/-- Unfolded definition of `Matroid.t12PrimeMatroid`. -/
lemma t12PrimeMatroid_def : t12PrimeMatroid = t12Matroid.relax (singleExchangeSet 0 0) := rfl

/-- Finiteness of `ag32Matroid`. -/
instance instFiniteAg32Matroid : ag32Matroid.Finite := ⟨Set.toFinite _⟩

/-- Finiteness of `ag32PrimeMatroid`. -/
instance instFiniteAg32PrimeMatroid : ag32PrimeMatroid.Finite := ⟨Set.toFinite _⟩

/-- Finiteness of `t12Matroid`. -/
instance instFiniteT12Matroid : t12Matroid.Finite := ⟨Set.toFinite _⟩

/-- Finiteness of `t12PrimeMatroid`. -/
instance instFiniteT12PrimeMatroid : t12PrimeMatroid.Finite := ⟨Set.toFinite _⟩

/-- `singleExchangeSet 0 0` is a circuit–hyperplane of `ag32Matroid`. -/
theorem isCircuitHyperplane_singleExchangeSet_ag32Matroid :
    ag32Matroid.IsCircuitHyperplane (singleExchangeSet (0 : Fin 4) (0 : Fin 4)) :=
  isCircuitHyperplane_singleExchangeSet_borderedCoreBin Matrix.oddCycleCoreThree

/-- `(singleExchangeSet 0 0)ᶜ` is a circuit–hyperplane of `ag32Matroid`. -/
theorem isCircuitHyperplane_compl_singleExchangeSet_ag32Matroid :
    ag32Matroid.IsCircuitHyperplane (singleExchangeSet (0 : Fin 4) (0 : Fin 4))ᶜ :=
  isCircuitHyperplane_compl_singleExchangeSet_borderedCoreBin Matrix.oddCycleCoreThree
    (by decide) (by decide) (by decide) (by decide)

/-- `singleExchangeSet 0 0` is a circuit–hyperplane of `t12Matroid`. -/
theorem isCircuitHyperplane_singleExchangeSet_t12Matroid :
    t12Matroid.IsCircuitHyperplane (singleExchangeSet (0 : Fin 6) (0 : Fin 6)) :=
  isCircuitHyperplane_singleExchangeSet_borderedCoreBin Matrix.oddCycleCoreFive

/-- `(singleExchangeSet 0 0)ᶜ` is a circuit–hyperplane of `t12Matroid`. -/
theorem isCircuitHyperplane_compl_singleExchangeSet_t12Matroid :
    t12Matroid.IsCircuitHyperplane (singleExchangeSet (0 : Fin 6) (0 : Fin 6))ᶜ :=
  isCircuitHyperplane_compl_singleExchangeSet_borderedCoreBin Matrix.oddCycleCoreFive
    (by decide) (by decide) (by decide) (by decide)

/-- Ground-set cardinality of $\mathrm{AG}(3, 2)$: `8`. -/
theorem ag32Matroid_ncard_ground : ag32Matroid.E.ncard = 8 := by
  rw [ag32Matroid_def, reducedVectorMatroid_ncard_ground, Fintype.card_fin]

/-- Ground-set cardinality of $\mathrm{AG}(3, 2)'$: `8`. -/
theorem ag32PrimeMatroid_ncard_ground : ag32PrimeMatroid.E.ncard = 8 := by
  rw [ag32PrimeMatroid_def, relax_ground, ag32Matroid_ncard_ground]

/-- Rank of $\mathrm{AG}(3, 2)$: `4`. -/
theorem ag32Matroid_rank : ag32Matroid.rank = 4 := by
  rw [ag32Matroid_def, reducedVectorMatroid_rank, Fintype.card_fin]

/-- Rank of $\mathrm{AG}(3, 2)'$: `4`. -/
theorem ag32PrimeMatroid_rank : ag32PrimeMatroid.rank = 4 := by
  rw [ag32PrimeMatroid_def, isCircuitHyperplane_singleExchangeSet_ag32Matroid.relax_rank,
    ag32Matroid_rank]

/-- Ground-set cardinality of $T_{12}$: `12`. -/
theorem t12Matroid_ncard_ground : t12Matroid.E.ncard = 12 := by
  rw [t12Matroid_def, reducedVectorMatroid_ncard_ground, Fintype.card_fin]

/-- Ground-set cardinality of $T_{12}'$: `12`. -/
theorem t12PrimeMatroid_ncard_ground : t12PrimeMatroid.E.ncard = 12 := by
  rw [t12PrimeMatroid_def, relax_ground, t12Matroid_ncard_ground]

/-- Rank of $T_{12}$: `6`. -/
theorem t12Matroid_rank : t12Matroid.rank = 6 := by
  rw [t12Matroid_def, reducedVectorMatroid_rank, Fintype.card_fin]

/-- Rank of $T_{12}'$: `6`. -/
theorem t12PrimeMatroid_rank : t12PrimeMatroid.rank = 6 := by
  rw [t12PrimeMatroid_def, isCircuitHyperplane_singleExchangeSet_t12Matroid.relax_rank,
    t12Matroid_rank]

/-- $\mathrm{AG}(3, 2)'$ is not binary. -/
theorem not_isBinary_ag32PrimeMatroid : ¬ ag32PrimeMatroid.IsBinary :=
  relax_not_isBinary_of_disjoint_isCircuitHyperplane
    isCircuitHyperplane_singleExchangeSet_ag32Matroid
    isCircuitHyperplane_compl_singleExchangeSet_ag32Matroid
    disjoint_compl_right (by rw [ag32Matroid_rank]; omega)

/-- $\mathrm{AG}(3, 2)'$ is not ternary. -/
theorem not_isTernary_ag32PrimeMatroid : ¬ ag32PrimeMatroid.IsTernary :=
  not_isTernary_relax_borderedD2_of_det_eq_two Matrix.oddCycleCoreThree
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide) (by rw [Matrix.det_fin_three]; decide)

/-- $\mathrm{AG}(3, 2)'$ is neither binary nor ternary. -/
theorem not_isBinaryOrTernary_ag32PrimeMatroid : ¬ ag32PrimeMatroid.IsBinaryOrTernary :=
  fun h ↦ h.elim not_isBinary_ag32PrimeMatroid not_isTernary_ag32PrimeMatroid

/-- $T_{12}'$ is not binary. -/
theorem not_isBinary_t12PrimeMatroid : ¬ t12PrimeMatroid.IsBinary :=
  relax_not_isBinary_of_disjoint_isCircuitHyperplane
    isCircuitHyperplane_singleExchangeSet_t12Matroid
    isCircuitHyperplane_compl_singleExchangeSet_t12Matroid
    disjoint_compl_right (by rw [t12Matroid_rank]; omega)

/-- $T_{12}'$ is not ternary. -/
theorem not_isTernary_t12PrimeMatroid : ¬ t12PrimeMatroid.IsTernary :=
  not_isTernary_relax_borderedD2_of_det_eq_two Matrix.oddCycleCoreFive
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide)
    (by rw [Matrix.det_succ_row_zero]; decide)

/-- $T_{12}'$ is neither binary nor ternary. -/
theorem not_isBinaryOrTernary_t12PrimeMatroid : ¬ t12PrimeMatroid.IsBinaryOrTernary :=
  fun h ↦ h.elim not_isBinary_t12PrimeMatroid not_isTernary_t12PrimeMatroid

end RelaxedBinaryObstructions

/-! ### 5. The Eight-Obstruction Predicate and Even-Ground-Size Classification -/

section ObstructionPredicate

universe u v

/-- A matroid `M` satisfies `IsBinaryTernaryObstruction` if it is isomorphic to one of the eight
canonical Mayhew–Oporowski–Oxley–Whittle excluded minors for binary-or-ternary matroids. -/
def IsBinaryTernaryObstruction {α : Type*} (M : Matroid α) : Prop :=
  M.IsIso (unif 2 5) ∨ M.IsIso (unif 3 5) ∨
  M.IsIso unifTwoFourDirectSumFano ∨ M.IsIso unifTwoFourDirectSumFanoDual ∨
  M.IsIso unifTwoFourTwoSumFano ∨ M.IsIso unifTwoFourTwoSumFanoDual ∨
  M.IsIso ag32PrimeMatroid ∨ M.IsIso t12PrimeMatroid

/-- Unfolded definition of `Matroid.IsBinaryTernaryObstruction`. -/
theorem isBinaryTernaryObstruction_def {α : Type*} (M : Matroid α) :
    M.IsBinaryTernaryObstruction =
      (M.IsIso (unif 2 5) ∨ M.IsIso (unif 3 5) ∨
       M.IsIso unifTwoFourDirectSumFano ∨ M.IsIso unifTwoFourDirectSumFanoDual ∨
       M.IsIso unifTwoFourTwoSumFano ∨ M.IsIso unifTwoFourTwoSumFanoDual ∨
       M.IsIso ag32PrimeMatroid ∨ M.IsIso t12PrimeMatroid) := rfl

/-- Characterization of `Matroid.IsBinaryTernaryObstruction`. -/
@[simp, grind =]
theorem isBinaryTernaryObstruction_iff {α : Type*} {M : Matroid α} :
    M.IsBinaryTernaryObstruction ↔
      M.IsIso (unif 2 5) ∨ M.IsIso (unif 3 5) ∨
      M.IsIso unifTwoFourDirectSumFano ∨ M.IsIso unifTwoFourDirectSumFanoDual ∨
      M.IsIso unifTwoFourTwoSumFano ∨ M.IsIso unifTwoFourTwoSumFanoDual ∨
      M.IsIso ag32PrimeMatroid ∨ M.IsIso t12PrimeMatroid := Iff.rfl

/-- Isomorphism invariance of `Matroid.IsBinaryTernaryObstruction`. -/
theorem IsIso.isBinaryTernaryObstruction_iff {α : Type u} {β : Type v}
    {M : Matroid α} {N : Matroid β} (h : M.IsIso N) :
    M.IsBinaryTernaryObstruction ↔ N.IsBinaryTernaryObstruction := by
  have hi : ∀ {γ : Type 0} (K : Matroid γ), M.IsIso K ↔ N.IsIso K := fun _ ↦
    ⟨h.symm.trans, h.trans⟩
  rw [isBinaryTernaryObstruction_def M, isBinaryTernaryObstruction_def N]; simp only [hi]

/-- Every binary-or-ternary obstruction matroid is finite. -/
theorem IsBinaryTernaryObstruction.finite {α : Type*} {M : Matroid α}
    (hM : M.IsBinaryTernaryObstruction) : M.Finite := by
  rcases hM with h | h | h | h | h | h | h | h; all_goals exact h.finite_of

/-- No binary-or-ternary obstruction matroid is binary or ternary. -/
theorem IsBinaryTernaryObstruction.not_isBinaryOrTernary {α : Type*} {M : Matroid α}
    (hM : M.IsBinaryTernaryObstruction) : ¬ M.IsBinaryOrTernary := by
  rcases hM with h | h | h | h | h | h | h | h <;> rw [h.isBinaryOrTernary_iff]
  exacts [not_isBinaryOrTernary_unif_two_five, not_isBinaryOrTernary_unif_three_five,
    not_isBinaryOrTernary_unifTwoFourDirectSumFano,
    not_isBinaryOrTernary_unifTwoFourDirectSumFanoDual,
    not_isBinaryOrTernary_unifTwoFourTwoSumFano,
    not_isBinaryOrTernary_unifTwoFourTwoSumFanoDual,
    not_isBinaryOrTernary_ag32PrimeMatroid, not_isBinaryOrTernary_t12PrimeMatroid]

/-- Every binary-or-ternary obstruction matroid has ground-set cardinality in `{5, 8, 9, 11, 12}`.
-/
theorem IsBinaryTernaryObstruction.ncard_ground_mem {α : Type*} {M : Matroid α}
    (hM : M.IsBinaryTernaryObstruction) : M.E.ncard ∈ ({5, 8, 9, 11, 12} : Set ℕ) := by
  rcases hM with h | h | h | h | h | h | h | h <;> rw [h.ncard_ground_eq]
  all_goals simp [unifTwoFourDirectSumFano_ncard_ground,
    unifTwoFourDirectSumFanoDual_ncard_ground, unifTwoFourTwoSumFano_ncard_ground,
    unifTwoFourTwoSumFanoDual_ncard_ground, ag32PrimeMatroid_ncard_ground,
    t12PrimeMatroid_ncard_ground]

/-- An even-ground-size binary-or-ternary obstruction matroid has ground cardinality `8` or `12`. -/
theorem IsBinaryTernaryObstruction.ncard_ground_eq_eight_or_twelve_of_even {α : Type*}
    {M : Matroid α} (hM : M.IsBinaryTernaryObstruction) (heven : Even M.E.ncard) :
    M.E.ncard = 8 ∨ M.E.ncard = 12 := by
  obtain ⟨k, hk⟩ := heven; have hmem := hM.ncard_ground_mem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h | h | h | h | h <;> omega

/-- The unique binary-or-ternary obstruction matroid on `8` elements is $\mathrm{AG}(3, 2)'$. -/
theorem IsBinaryTernaryObstruction.isIso_ag32PrimeMatroid_of_ncard_eq_eight {α : Type*}
    {M : Matroid α} (hM : M.IsBinaryTernaryObstruction) (h8 : M.E.ncard = 8) :
    M.IsIso ag32PrimeMatroid := by
  rcases hM with h | h | h | h | h | h | h | h <;> try exact h
  all_goals have := h.ncard_ground_eq
  all_goals simp [unifTwoFourDirectSumFano_ncard_ground,
    unifTwoFourDirectSumFanoDual_ncard_ground, unifTwoFourTwoSumFano_ncard_ground,
    unifTwoFourTwoSumFanoDual_ncard_ground, t12PrimeMatroid_ncard_ground, h8] at this

/-- The unique binary-or-ternary obstruction matroid on `12` elements is $T_{12}'$. -/
theorem IsBinaryTernaryObstruction.isIso_t12PrimeMatroid_of_ncard_eq_twelve {α : Type*}
    {M : Matroid α} (hM : M.IsBinaryTernaryObstruction) (h12 : M.E.ncard = 12) :
    M.IsIso t12PrimeMatroid := by
  rcases hM with h | h | h | h | h | h | h | h <;> try exact h
  all_goals have := h.ncard_ground_eq
  all_goals simp [unifTwoFourDirectSumFano_ncard_ground,
    unifTwoFourDirectSumFanoDual_ncard_ground, unifTwoFourTwoSumFano_ncard_ground,
    unifTwoFourTwoSumFanoDual_ncard_ground, ag32PrimeMatroid_ncard_ground, h12] at this

/-- Every even-ground-size binary-or-ternary obstruction matroid is isomorphic to
$\mathrm{AG}(3, 2)'$ or $T_{12}'$. -/
theorem IsBinaryTernaryObstruction.isIso_ag32Prime_or_t12Prime_of_even {α : Type*}
    {M : Matroid α} (hM : M.IsBinaryTernaryObstruction) (heven : Even M.E.ncard) :
    M.IsIso ag32PrimeMatroid ∨ M.IsIso t12PrimeMatroid :=
  (hM.ncard_ground_eq_eight_or_twelve_of_even heven).imp
    hM.isIso_ag32PrimeMatroid_of_ncard_eq_eight
    hM.isIso_t12PrimeMatroid_of_ncard_eq_twelve

end ObstructionPredicate

/-! ### 6. Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

/-- Concrete positive witness: `ag32PrimeMatroid` satisfies `IsBinaryTernaryObstruction`. -/
theorem ag32PrimeMatroid_isBinaryTernaryObstruction :
    ag32PrimeMatroid.IsBinaryTernaryObstruction :=
  Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl (isIso_refl _)

/-- Concrete positive witness: `t12PrimeMatroid` satisfies `IsBinaryTernaryObstruction`. -/
theorem t12PrimeMatroid_isBinaryTernaryObstruction :
    t12PrimeMatroid.IsBinaryTernaryObstruction :=
  Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr (isIso_refl _)

/-- Concrete negative witness: `unif 2 4` does not satisfy `IsBinaryTernaryObstruction`. -/
theorem not_isBinaryTernaryObstruction_unif_two_four :
    ¬ (unif 2 4).IsBinaryTernaryObstruction := fun h ↦
  h.not_isBinaryOrTernary isTernary_unif_two_four.isBinaryOrTernary

/-- Non-vacuity and non-tautology witnesses for `Matroid.IsBinaryTernaryObstruction`. -/
theorem exists_isBinaryTernaryObstruction_and_not :
    (∃ M : Matroid (Fin 4 ⊕ Fin 4), M.IsBinaryTernaryObstruction) ∧
      ∃ N : Matroid (Fin 4), ¬ N.IsBinaryTernaryObstruction :=
  ⟨⟨ag32PrimeMatroid, ag32PrimeMatroid_isBinaryTernaryObstruction⟩,
    ⟨unif 2 4, not_isBinaryTernaryObstruction_unif_two_four⟩⟩

end Witnesses

end Matroid
