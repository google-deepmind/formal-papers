module

public import PaperLib.LinearAlgebra.PiTensorProduct.KruskalPermutation
public import PaperLib.LinearAlgebra.TensorProduct.Rank

import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Kruskal's Uniqueness Theorem for General-Rank 3-Way Tensor Decompositions

This module proves Kruskal's 1977 uniqueness theorem for general-$R$ decompositions of 3-way
tensors over arbitrary fields (with standard axioms), establishes the matrix Kruskal-rank and
coordinate-tensor CP-rank bridge, and supplies rational non-vacuity and sharpness witnesses:

1. **Three-slot dual contractions and Kruskal support bounds**:
   `PiTensorProduct.slotTwoContract` (with `reindex` symmetry to
   `PiTensorProduct.slotZeroContract` and `PiTensorProduct.slotOneContract`), the Kruskal-rank
   lower bound on binary `tmulRank`, and `PiTensorProduct.card_support_dual_le_of_kruskal`.
2. **General-$R$ Kruskal uniqueness on `PiTensorProduct`**:
   `PiTensorProduct.isUniqueTensorRankDecomp_of_kruskal`,
   `PiTensorProduct.tensorRank_eq_of_kruskal`, and
   `PiTensorProduct.exists_perm_segreScaleEquiv_of_kruskal` under `2 * R + 2 ≤ k₀ + k₁ + k₂`.
3. **Matrix Kruskal rank and CP-decomposition uniqueness**:
   `Matrix.kRank`, its rank/independence/diagonal/Vandermonde API, `Matrix.tripleCols`,
   `Matrix.cpRank_eq_tensorRank_piFunEquiv`, `Matrix.cpRank_eq_of_kruskal`, and
   `Matrix.kruskal_uniqueness_cpDecomp`.
4. **Concrete rational witnesses**:
   a positive $R = 3$ witness with Kruskal ranks `(3, 3, 2)` and a sharpness witness with
   ordinary matrix ranks `(3, 3, 2)` (`kRank = (3, 3, 1)`) where uniqueness fails.

## Main declarations

- `PiTensorProduct.slotTwoContract`, `PiTensorProduct.slotContractByPerm`,
  `PiTensorProduct.slotContractTransport`, `PiTensorProduct.slotZeroContract`,
  `PiTensorProduct.slotOneContract`,
  `TensorProduct.min_kruskalRank_add_min_kruskalRank_le_card_add_tmulRank`,
  `PiTensorProduct.card_support_dual_le_of_kruskal`.
- `PiTensorProduct.two_le_card_of_kruskal`,
  `PiTensorProduct.exists_equiv_mem_span_of_kruskal`,
  `PiTensorProduct.isUniqueTensorRankDecomp_of_kruskal`,
  `PiTensorProduct.tensorRank_eq_of_kruskal`,
  `PiTensorProduct.exists_perm_segreScaleEquiv_of_kruskal`.
- `Matrix.kRank`, `Matrix.kRank_def`, `Matrix.kRank_le_card`, `Matrix.kRank_le_rank`,
  `Matrix.le_kRank_iff`, `Matrix.kRank_eq_card_iff_linearIndependent`,
  `Matrix.kRank_eq_card_iff_rank_eq_card`, `Matrix.kRank_mul_diagonal`,
  `Matrix.kRank_vandermonde_pow`, `Matrix.tripleCols`,
  `Matrix.cpRank_eq_tensorRank_piFunEquiv`, `Matrix.cpRank_eq_of_kruskal`,
  `Matrix.kruskal_uniqueness_cpDecomp`.
- `Matrix.exists_kruskal_uniqueness_witness_rat`,
  `Matrix.exists_kruskal_rank_sharpness_witness_rat`.

## References

* William T. Redman, *On Koopman Mode Decomposition and Tensor Component Analysis*,
  arXiv:2101.00555 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped TensorProduct

/-! ### 1. Three-slot dual contractions and Kruskal support inequalities -/

namespace PiTensorProduct

section SlotContract

variable (R : Type*) [CommSemiring R] (V : Fin 3 → Type*)
  [∀ j, AddCommMonoid (V j)] [∀ j, Module R (V j)]

private lemma fin3_ne_01 : (0 : Fin 3) ≠ 1 := by decide

private lemma fin3_ne_02 : (0 : Fin 3) ≠ 2 := by decide

private lemma fin3_ne_12 : (1 : Fin 3) ≠ 2 := by decide

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp

/-- Multilinear map underlying `PiTensorProduct.slotTwoContract`, sending `v : ∀ j : Fin 3, V j`
to `f ↦ f (v 2) • (v 0 ⊗ₜ[R] v 1)`. -/
def slotTwoContractMultilinear :
    MultilinearMap (RingHom.id R) V (Module.Dual R (V 2) →ₗ[R] V 0 ⊗[R] V 1) where
  toFun v := (Module.Dual.eval R (V 2) (v 2)).smulRight (v 0 ⊗ₜ[R] v 1)
  map_update_add' v i x y := by
    ext f
    rcases fin3_cases i with rfl | rfl | rfl
    · have h0 : ∀ z : V 0, Function.update v 0 z 0 = z := fun z ↦ Function.update_self 0 z v
      have h1 : ∀ z : V 0, Function.update v 0 z 1 = v 1 :=
        fun z ↦ Function.update_of_ne fin3_ne_01.symm z v
      have h2 : ∀ z : V 0, Function.update v 0 z 2 = v 2 :=
        fun z ↦ Function.update_of_ne fin3_ne_02.symm z v
      simp only [Module.Dual.eval_apply, LinearMap.smulRight_apply, LinearMap.add_apply,
        h0, h1, h2, TensorProduct.add_tmul, smul_add]
    · have h0 : ∀ z : V 1, Function.update v 1 z 0 = v 0 :=
        fun z ↦ Function.update_of_ne fin3_ne_01 z v
      have h1 : ∀ z : V 1, Function.update v 1 z 1 = z := fun z ↦ Function.update_self 1 z v
      have h2 : ∀ z : V 1, Function.update v 1 z 2 = v 2 :=
        fun z ↦ Function.update_of_ne fin3_ne_12.symm z v
      simp only [Module.Dual.eval_apply, LinearMap.smulRight_apply, LinearMap.add_apply,
        h0, h1, h2, TensorProduct.tmul_add, smul_add]
    · have h0 : ∀ z : V 2, Function.update v 2 z 0 = v 0 :=
        fun z ↦ Function.update_of_ne fin3_ne_02 z v
      have h1 : ∀ z : V 2, Function.update v 2 z 1 = v 1 :=
        fun z ↦ Function.update_of_ne fin3_ne_12 z v
      have h2 : ∀ z : V 2, Function.update v 2 z 2 = z := fun z ↦ Function.update_self 2 z v
      simp only [Module.Dual.eval_apply, LinearMap.smulRight_apply, LinearMap.add_apply,
        h0, h1, h2, map_add, add_smul]
  map_update_smul' v i c x := by
    ext f
    rcases fin3_cases i with rfl | rfl | rfl
    · have h0 : ∀ z : V 0, Function.update v 0 z 0 = z := fun z ↦ Function.update_self 0 z v
      have h1 : ∀ z : V 0, Function.update v 0 z 1 = v 1 :=
        fun z ↦ Function.update_of_ne fin3_ne_01.symm z v
      have h2 : ∀ z : V 0, Function.update v 0 z 2 = v 2 :=
        fun z ↦ Function.update_of_ne fin3_ne_02.symm z v
      simp only [Module.Dual.eval_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
        h0, h1, h2, TensorProduct.smul_tmul', RingHom.id_apply]
      rw [smul_comm]
    · have h0 : ∀ z : V 1, Function.update v 1 z 0 = v 0 :=
        fun z ↦ Function.update_of_ne fin3_ne_01 z v
      have h1 : ∀ z : V 1, Function.update v 1 z 1 = z := fun z ↦ Function.update_self 1 z v
      have h2 : ∀ z : V 1, Function.update v 1 z 2 = v 2 :=
        fun z ↦ Function.update_of_ne fin3_ne_12.symm z v
      simp only [Module.Dual.eval_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
        h0, h1, h2, TensorProduct.tmul_smul, RingHom.id_apply]
      rw [smul_comm]
    · have h0 : ∀ z : V 2, Function.update v 2 z 0 = v 0 :=
        fun z ↦ Function.update_of_ne fin3_ne_02 z v
      have h1 : ∀ z : V 2, Function.update v 2 z 1 = v 1 :=
        fun z ↦ Function.update_of_ne fin3_ne_12 z v
      have h2 : ∀ z : V 2, Function.update v 2 z 2 = z := fun z ↦ Function.update_self 2 z v
      simp only [Module.Dual.eval_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
        h0, h1, h2, map_smul, smul_eq_mul, mul_smul, RingHom.id_apply]

/-- Unfolding identity for `PiTensorProduct.slotTwoContractMultilinear`. -/
theorem slotTwoContractMultilinear_def (v : ∀ j : Fin 3, V j) (f : Module.Dual R (V 2)) :
    slotTwoContractMultilinear R V v f = f (v 2) • (v 0 ⊗ₜ[R] v 1) := rfl

/-- Contraction of a 3-slot tensor `T : ⨂[R] j : Fin 3, V j` against a dual functional
`f : Module.Dual R (V 2)` in slot `2`, returning an element of `V 0 ⊗[R] V 1`. -/
noncomputable def slotTwoContract :
    (⨂[R] j : Fin 3, V j) →ₗ[R] Module.Dual R (V 2) →ₗ[R] V 0 ⊗[R] V 1 :=
  PiTensorProduct.lift (slotTwoContractMultilinear R V)

/-- Unfolding identity for `PiTensorProduct.slotTwoContract`. -/
theorem slotTwoContract_def :
    slotTwoContract R V = PiTensorProduct.lift (slotTwoContractMultilinear R V) := rfl

variable {R V}

/-- Action of `PiTensorProduct.slotTwoContract` on a pure tensor `⨂ₜ[R] j, v j`. -/
@[simp, grind =]
theorem slotTwoContract_tprod (v : ∀ j : Fin 3, V j) (f : Module.Dual R (V 2)) :
    slotTwoContract R V (⨂ₜ[R] j, v j) f = f (v 2) • (v 0 ⊗ₜ[R] v 1) := by
  simp [slotTwoContract, slotTwoContractMultilinear_def]

variable (R V) in
/-- Permuted 3-slot contraction obtained by composing `PiTensorProduct.reindex` along
`π : Equiv.Perm (Fin 3)` with `PiTensorProduct.slotTwoContract`. -/
noncomputable def slotContractByPerm (π : Equiv.Perm (Fin 3)) :
    (⨂[R] j : Fin 3, V j) →ₗ[R]
      Module.Dual R (V (π.symm 2)) →ₗ[R] V (π.symm 0) ⊗[R] V (π.symm 1) :=
  (slotTwoContract R (fun j ↦ V (π.symm j))).comp (PiTensorProduct.reindex R V π).toLinearMap

/-- Unfolding identity for `PiTensorProduct.slotContractByPerm`. -/
theorem slotContractByPerm_def (π : Equiv.Perm (Fin 3)) :
    slotContractByPerm R V π =
      (slotTwoContract R (fun j ↦ V (π.symm j))).comp
        (PiTensorProduct.reindex R V π).toLinearMap := rfl

/-- Action of `PiTensorProduct.slotContractByPerm` on a pure tensor `⨂ₜ[R] j, v j`. -/
@[simp, grind =]
theorem slotContractByPerm_tprod (π : Equiv.Perm (Fin 3)) (v : ∀ j : Fin 3, V j)
    (f : Module.Dual R (V (π.symm 2))) :
    slotContractByPerm R V π (⨂ₜ[R] j, v j) f =
      f (v (π.symm 2)) • (v (π.symm 0) ⊗ₜ[R] v (π.symm 1)) := by
  simp [slotContractByPerm]

/-- Canonical linear equivalence transporting slot fiber `V i` to `V j` along `h : i = j`. -/
def slotFiberEquivOfEq {i j : Fin 3} (h : i = j) : V i ≃ₗ[R] V j := by
  subst h; exact LinearEquiv.refl R (V i)

/-- Transported 3-slot contraction along `π : Equiv.Perm (Fin 3)` identifying
`π.symm 0 = i₀`, `π.symm 1 = i₁`, and `π.symm 2 = i₂`. -/
noncomputable def slotContractTransport (π : Equiv.Perm (Fin 3)) (i₀ i₁ i₂ : Fin 3)
    (h0 : π.symm 0 = i₀) (h1 : π.symm 1 = i₁) (h2 : π.symm 2 = i₂) :
    (⨂[R] j : Fin 3, V j) →ₗ[R] Module.Dual R (V i₂) →ₗ[R] V i₀ ⊗[R] V i₁ :=
  let wrap : (Module.Dual R (V (π.symm 2)) →ₗ[R] V (π.symm 0) ⊗[R] V (π.symm 1)) →ₗ[R]
      (Module.Dual R (V i₂) →ₗ[R] V i₀ ⊗[R] V i₁) :=
    { toFun F := (TensorProduct.congr (slotFiberEquivOfEq h0)
        (slotFiberEquivOfEq h1)).toLinearMap ∘ₗ F ∘ₗ (slotFiberEquivOfEq h2).toLinearMap.dualMap
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp }
  wrap.comp (slotContractByPerm R V π)

/-- Action of `PiTensorProduct.slotContractTransport` on a pure tensor `⨂ₜ[R] j, v j`. -/
@[simp, grind =]
theorem slotContractTransport_tprod (π : Equiv.Perm (Fin 3)) (i₀ i₁ i₂ : Fin 3)
    (h0 : π.symm 0 = i₀) (h1 : π.symm 1 = i₁) (h2 : π.symm 2 = i₂)
    (v : ∀ j : Fin 3, V j) (f : Module.Dual R (V i₂)) :
    slotContractTransport π i₀ i₁ i₂ h0 h1 h2 (⨂ₜ[R] j, v j) f =
      f (v i₂) • (v i₀ ⊗ₜ[R] v i₁) := by
  dsimp only [slotContractTransport]
  simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_toLinearMap,
    slotContractByPerm_tprod, LinearMap.dualMap_apply, map_smul, TensorProduct.congr_tmul]
  have hid : ∀ {a b : Fin 3} (hab : a = b),
      slotFiberEquivOfEq (R := R) (V := V) hab (v a) = v b := by
    rintro a _ rfl; rfl
  rw [hid h0, hid h1, hid h2]

variable (R V) in
/-- Contraction of a 3-slot tensor against `f : Module.Dual R (V 0)` in slot `0`, defined via
`Equiv.swap 0 2` symmetry from `PiTensorProduct.slotTwoContract`. -/
noncomputable def slotZeroContract :
    (⨂[R] j : Fin 3, V j) →ₗ[R] Module.Dual R (V 0) →ₗ[R] V 2 ⊗[R] V 1 :=
  slotContractTransport (Equiv.swap (0 : Fin 3) 2) 2 1 0 (by decide) (by decide) (by decide)

/-- Action of `PiTensorProduct.slotZeroContract` on a pure tensor `⨂ₜ[R] j, v j`. -/
@[simp, grind =]
theorem slotZeroContract_tprod (v : ∀ j : Fin 3, V j) (f : Module.Dual R (V 0)) :
    slotZeroContract R V (⨂ₜ[R] j, v j) f = f (v 0) • (v 2 ⊗ₜ[R] v 1) :=
  slotContractTransport_tprod _ 2 1 0 _ _ _ v f

variable (R V) in
/-- Contraction of a 3-slot tensor against `f : Module.Dual R (V 1)` in slot `1`, defined via
`Equiv.swap 1 2` symmetry from `PiTensorProduct.slotTwoContract`. -/
noncomputable def slotOneContract :
    (⨂[R] j : Fin 3, V j) →ₗ[R] Module.Dual R (V 1) →ₗ[R] V 0 ⊗[R] V 2 :=
  slotContractTransport (Equiv.swap (1 : Fin 3) 2) 0 2 1 (by decide) (by decide) (by decide)

/-- Action of `PiTensorProduct.slotOneContract` on a pure tensor `⨂ₜ[R] j, v j`. -/
@[simp, grind =]
theorem slotOneContract_tprod (v : ∀ j : Fin 3, V j) (f : Module.Dual R (V 1)) :
    slotOneContract R V (⨂ₜ[R] j, v j) f = f (v 1) • (v 0 ⊗ₜ[R] v 2) :=
  slotContractTransport_tprod _ 0 2 1 _ _ _ v f

end SlotContract

end PiTensorProduct

namespace TensorProduct

/-- Kruskal-rank lower bound on binary tensor rank: for `u : Fin R → V₁`, `v : Fin R → V₂`, and
`α : Fin R → K` with support `S = {a | α a ≠ 0}`,
`min (kruskalRank K u) S.ncard + min (kruskalRank K v) S.ncard ≤
  S.ncard + tmulRank K V₁ V₂ (∑ a, α a • (u a ⊗ₜ[K] v a))`. -/
theorem min_kruskalRank_add_min_kruskalRank_le_card_add_tmulRank
    {K V₁ V₂ : Type*} [Field K] [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] {R : ℕ}
    (u : Fin R → V₁) (v : Fin R → V₂) (α : Fin R → K) :
    let S : Set (Fin R) := {a : Fin R | α a ≠ 0}
    min (Module.kruskalRank K u) S.ncard + min (Module.kruskalRank K v) S.ncard ≤
      S.ncard + tmulRank K V₁ V₂ (∑ a : Fin R, α a • (u a ⊗ₜ[K] v a)) := by
  classical
  intro S
  let Sf : Finset (Fin R) := Finset.univ.filter fun a ↦ α a ≠ 0
  have hS_coe : (Sf : Set (Fin R)) = S := by ext a; simp [Sf, S]
  have hnc : S.ncard = Sf.card := by rw [← hS_coe, Set.ncard_coe_finset]
  have h0 := Module.min_kruskalRank_card_le_finrank_span (K := K) u Sf
  have h1 := Module.min_kruskalRank_card_le_finrank_span (K := K) v Sf
  have hsylv := finrank_span_add_finrank_span_le_card_add_tmulRank u v α
  change Module.finrank K (Submodule.span K (u '' S)) +
      Module.finrank K (Submodule.span K (v '' S)) ≤
    S.ncard + tmulRank K V₁ V₂ (∑ a : Fin R, α a • (u a ⊗ₜ[K] v a)) at hsylv
  rw [← hS_coe, Set.ncard_coe_finset] at hsylv
  rw [hnc]; omega

end TensorProduct

namespace PiTensorProduct

section KruskalSupportBounds

variable {K : Type*} [Field K] {V : Fin 3 → Type*}
  [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]

/-- Kruskal-rank lower bound on `TensorProduct.tmulRank` of a slot-2 contraction
`slotTwoContract K V (∑ a, ⨂ₜ[K] j, x a j) f`. -/
theorem min_kruskalRank_le_card_add_tmulRank_slotTwoContract {R : ℕ}
    (x : Fin R → ∀ j : Fin 3, V j) (f : Module.Dual K (V 2)) :
    let S : Set (Fin R) := {a : Fin R | f (x a 2) ≠ 0}
    min (Module.kruskalRank K (fun a ↦ x a 0)) S.ncard +
        min (Module.kruskalRank K (fun a ↦ x a 1)) S.ncard ≤
      S.ncard + TensorProduct.tmulRank K (V 0) (V 1)
        (slotTwoContract K V (∑ a : Fin R, ⨂ₜ[K] j, x a j) f) := by
  have hcon : slotTwoContract K V (∑ a : Fin R, ⨂ₜ[K] j, x a j) f =
      ∑ a : Fin R, f (x a 2) • (x a 0 ⊗ₜ[K] x a 1) := by
    simp [map_sum, LinearMap.sum_apply]
  rw [hcon]
  exact TensorProduct.min_kruskalRank_add_min_kruskalRank_le_card_add_tmulRank
    (fun a ↦ x a 0) (fun a ↦ x a 1) (fun a ↦ f (x a 2))

/-- Upper bound on `TensorProduct.tmulRank` of a slot-2 contraction by the support cardinality of
`f` on `fun b ↦ y b 2`. -/
theorem tmulRank_slotTwoContract_le_card_support {r : ℕ}
    (y : Fin r → ∀ j : Fin 3, V j) (f : Module.Dual K (V 2)) :
    TensorProduct.tmulRank K (V 0) (V 1)
        (slotTwoContract K V (∑ b : Fin r, ⨂ₜ[K] j, y b j) f) ≤
      {b : Fin r | f (y b 2) ≠ 0}.ncard := by
  classical
  let Sf : Finset (Fin r) := Finset.univ.filter fun b ↦ f (y b 2) ≠ 0
  have hnc : {b : Fin r | f (y b 2) ≠ 0}.ncard = Sf.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext b; simp [Sf]
  rw [hnc, TensorProduct.tmulRank_le_iff, TensorProduct.hasTmulRankAtMost_iff]
  let e : Fin Sf.card ≃ Sf := (Fintype.equivFinOfCardEq (Fintype.card_coe Sf)).symm
  refine ⟨fun c ↦ f (y (e c).val 2) • y (e c).val 0, fun c ↦ y (e c).val 1, ?_⟩
  simp only [map_sum, LinearMap.sum_apply, slotTwoContract_tprod]
  calc ∑ c : Fin Sf.card, (f (y (e c).val 2) • y (e c).val 0) ⊗ₜ[K] y (e c).val 1
      = ∑ c : Fin Sf.card, f (y (e c).val 2) • (y (e c).val 0 ⊗ₜ[K] y (e c).val 1) :=
        Finset.sum_congr rfl fun c _ ↦ (TensorProduct.smul_tmul' _ _ _).symm
    _ = ∑ b ∈ Sf, f (y b 2) • (y b 0 ⊗ₜ[K] y b 1) := by
        rw [e.sum_comp (fun b : Sf ↦ f (y b.val 2) • (y b.val 0 ⊗ₜ[K] y b.val 1)),
          Finset.sum_coe_sort Sf (fun b : Fin r ↦ f (y b 2) • (y b 0 ⊗ₜ[K] y b 1))]
    _ = ∑ b : Fin r, f (y b 2) • (y b 0 ⊗ₜ[K] y b 1) :=
        Finset.sum_subset (Finset.subset_univ Sf) fun b _ hb ↦ by
          have hb0 : f (y b 2) = 0 := by
            by_contra hne; exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hne⟩)
          simp [hb0]

/-- Support inequality for Kruskal's permutation lemma: if
`∑ b, ⨂ₜ[K] j, y b j = ∑ a, ⨂ₜ[K] j, x a j` and `2 * R + 2 ≤ k₀ + k₁ + k₂`, then every dual
functional `f : Module.Dual K (V 2)` with small support on `fun b ↦ y b 2` has at most as large
a support on `fun a ↦ x a 2`. -/
theorem card_support_dual_le_of_kruskal {R r : ℕ}
    {x : Fin R → ∀ j : Fin 3, V j} {y : Fin r → ∀ j : Fin 3, V j}
    (hsum : ∑ b : Fin r, (⨂ₜ[K] j, y b j) = ∑ a : Fin R, (⨂ₜ[K] j, x a j))
    (hkr : 2 * R + 2 ≤ Module.kruskalRank K (fun a ↦ x a 0) +
      Module.kruskalRank K (fun a ↦ x a 1) + Module.kruskalRank K (fun a ↦ x a 2))
    (f : Module.Dual K (V 2))
    (hf : {b : Fin r | f (y b 2) ≠ 0}.ncard ≤
      R - Module.finrank K (Submodule.span K (Set.range (fun a ↦ x a 2))) + 1) :
    {a : Fin R | f (x a 2) ≠ 0}.ncard ≤ {b : Fin r | f (y b 2) ≠ 0}.ncard := by
  have hlb := min_kruskalRank_le_card_add_tmulRank_slotTwoContract x f
  have hub := tmulRank_slotTwoContract_le_card_support y f
  rw [hsum] at hub
  have hk0_le : Module.kruskalRank K (fun a ↦ x a 0) ≤ R := by
    simpa using Module.kruskalRank_le_card (K := K) (fun a ↦ x a 0)
  have hk1_le : Module.kruskalRank K (fun a ↦ x a 1) ≤ R := by
    simpa using Module.kruskalRank_le_card (K := K) (fun a ↦ x a 1)
  have hk2_le_d2 : Module.kruskalRank K (fun a ↦ x a 2) ≤
      Module.finrank K (Submodule.span K (Set.range (fun a ↦ x a 2))) :=
    Module.kruskalRank_le_finrank_span (fun a ↦ x a 2)
  have hd2_le : Module.finrank K (Submodule.span K (Set.range (fun a ↦ x a 2))) ≤ R := by
    simpa only [Set.finrank, Fintype.card_fin] using
      finrank_range_le_card (R := K) (fun a : Fin R ↦ x a 2)
  have hsx_le : {a : Fin R | f (x a 2) ≠ 0}.ncard ≤ R := by
    simpa using Set.ncard_le_ncard (Set.subset_univ {a : Fin R | f (x a 2) ≠ 0})
      Set.finite_univ
  omega

end KruskalSupportBounds

/-! ### 2. General-$R$ Kruskal uniqueness theorem on `PiTensorProduct` -/

section KruskalUniquenessGeneral

variable {K : Type*} [Field K] {V : Fin 3 → Type*}
  [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]

/-- Consequences of Kruskal's inequality `2 * R + 2 ≤ k₀ + k₁ + k₂`: `2 ≤ R`, every mode has
Kruskal rank at least `2`, and every factor tuple belongs to `PiTensorProduct.NonzeroFactors`. -/
theorem two_le_card_of_kruskal {R : ℕ} {x : Fin R → ∀ j : Fin 3, V j}
    (hkr : 2 * R + 2 ≤ Module.kruskalRank K (fun a ↦ x a 0) +
      Module.kruskalRank K (fun a ↦ x a 1) + Module.kruskalRank K (fun a ↦ x a 2)) :
    2 ≤ R ∧ (∀ j : Fin 3, 2 ≤ Module.kruskalRank K (fun a ↦ x a j)) ∧
      (∀ a : Fin R, x a ∈ NonzeroFactors V) := by
  have hk0 : Module.kruskalRank K (fun a ↦ x a 0) ≤ R := by
    simpa using Module.kruskalRank_le_card (K := K) (fun a ↦ x a 0)
  have hk1 : Module.kruskalRank K (fun a ↦ x a 1) ≤ R := by
    simpa using Module.kruskalRank_le_card (K := K) (fun a ↦ x a 1)
  have hk2 : Module.kruskalRank K (fun a ↦ x a 2) ≤ R := by
    simpa using Module.kruskalRank_le_card (K := K) (fun a ↦ x a 2)
  have hR2 : 2 ≤ R := by omega
  have hne : Nonempty (Fin R) := ⟨⟨0, by omega⟩⟩
  have h2j : ∀ j : Fin 3, 2 ≤ Module.kruskalRank K (fun a ↦ x a j) := fun j ↦ by
    fin_cases j <;> dsimp <;> omega
  have hnz : ∀ a : Fin R, x a ∈ NonzeroFactors V := fun a j ↦ by
    have h1j : 1 ≤ Module.kruskalRank K (fun a ↦ x a j) := Nat.le_trans (by omega) (h2j j)
    exact (Module.one_le_kruskalRank_iff (K := K)).mp h1j a
  exact ⟨hR2, h2j, hnz⟩

private lemma exists_equiv_mem_span_slotTwo_of_kruskal {R r : ℕ} (hr : r ≤ R)
    {x : Fin R → ∀ j : Fin 3, V j} {y : Fin r → ∀ j : Fin 3, V j}
    (hy_nz : ∀ b, y b ∈ NonzeroFactors V)
    (hsum : ∑ b : Fin r, (⨂ₜ[K] j, y b j) = ∑ a : Fin R, (⨂ₜ[K] j, x a j))
    (hkr : 2 * R + 2 ≤ Module.kruskalRank K (fun a ↦ x a 0) +
      Module.kruskalRank K (fun a ↦ x a 1) + Module.kruskalRank K (fun a ↦ x a 2)) :
    r = R ∧ ∃ σ : Fin R ≃ Fin r, ∀ a, x a 2 ∈ Submodule.span K {y (σ a) 2} :=
  Module.exists_equiv_mem_span_of_support_le hr
    (fun a ↦ (two_le_card_of_kruskal hkr).2.2 a 2) (fun b ↦ hy_nz b 2)
    (card_support_dual_le_of_kruskal hsum hkr)

private lemma kruskalRank_idx_eq {R : ℕ} (x : Fin R → ∀ k : Fin 3, V k) {i j : Fin 3}
    (h : i = j) :
    Module.kruskalRank K (fun a ↦ x a i) = Module.kruskalRank K (fun a ↦ x a j) := by
  subst h; rfl

private lemma mem_span_singleton_of_eq_idx {i j : Fin 3} (hij : i = j) {u v : ∀ k, V k}
    (h : u i ∈ Submodule.span K {v i}) : u j ∈ Submodule.span K {v j} := by
  subst hij; exact h

/-- Modewise Kruskal permutation step: under `2 * R + 2 ≤ k₀ + k₁ + k₂`, any competing sum of
`r ≤ R` nonzero pure tensors forces `r = R` and matches every mode `j : Fin 3` up to a
mode-dependent bijection `σ_j` and scaling. -/
theorem exists_equiv_mem_span_of_kruskal {R r : ℕ} (hr : r ≤ R)
    {x : Fin R → ∀ k : Fin 3, V k} {y : Fin r → ∀ k : Fin 3, V k}
    (hy_nz : ∀ b, y b ∈ NonzeroFactors V)
    (hsum : ∑ b : Fin r, (⨂ₜ[K] k, y b k) = ∑ a : Fin R, (⨂ₜ[K] k, x a k))
    (hkr : 2 * R + 2 ≤ Module.kruskalRank K (fun a ↦ x a 0) +
      Module.kruskalRank K (fun a ↦ x a 1) + Module.kruskalRank K (fun a ↦ x a 2))
    (j : Fin 3) :
    r = R ∧ ∃ σ : Fin R ≃ Fin r, ∀ a, x a j ∈ Submodule.span K {y (σ a) j} := by
  let π : Equiv.Perm (Fin 3) := Equiv.swap j 2
  let V' : Fin 3 → Type _ := fun k ↦ V (π.symm k)
  let x' : Fin R → ∀ k : Fin 3, V' k := fun a k ↦ x a (π.symm k)
  let y' : Fin r → ∀ k : Fin 3, V' k := fun b k ↦ y b (π.symm k)
  have hsum' : ∑ b : Fin r, (⨂ₜ[K] k, y' b k) = ∑ a : Fin R, (⨂ₜ[K] k, x' a k) := by
    have hc := congrArg (PiTensorProduct.reindex K V π) hsum
    simpa [map_sum, PiTensorProduct.reindex_tprod, x', y'] using hc
  have hπ2 : π.symm 2 = j := by fin_cases j <;> decide
  have hπ012 : Module.kruskalRank K (fun a ↦ x' a 0) +
      Module.kruskalRank K (fun a ↦ x' a 1) + Module.kruskalRank K (fun a ↦ x' a 2) =
      Module.kruskalRank K (fun a ↦ x a 0) +
      Module.kruskalRank K (fun a ↦ x a 1) + Module.kruskalRank K (fun a ↦ x a 2) := by
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by
      rcases j with ⟨k, hk⟩
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> simp
    rcases hj with rfl | rfl | rfl
    · have hp0 : π.symm 0 = 2 := by decide
      have hp1 : π.symm 1 = 1 := by decide
      have hp2 : π.symm 2 = 0 := by decide
      dsimp only [x']
      rw [kruskalRank_idx_eq x hp0, kruskalRank_idx_eq x hp1, kruskalRank_idx_eq x hp2]; omega
    · have hp0 : π.symm 0 = 0 := by decide
      have hp1 : π.symm 1 = 2 := by decide
      have hp2 : π.symm 2 = 1 := by decide
      dsimp only [x']
      rw [kruskalRank_idx_eq x hp0, kruskalRank_idx_eq x hp1, kruskalRank_idx_eq x hp2]; omega
    · have hp0 : π.symm 0 = 0 := by decide
      have hp1 : π.symm 1 = 1 := by decide
      have hp2 : π.symm 2 = 2 := by decide
      dsimp only [x']
      rw [kruskalRank_idx_eq x hp0, kruskalRank_idx_eq x hp1, kruskalRank_idx_eq x hp2]
  obtain ⟨hr_eq, σ, hσ⟩ := exists_equiv_mem_span_slotTwo_of_kruskal hr
    (fun b k ↦ hy_nz b (π.symm k)) hsum' (hπ012.symm ▸ hkr)
  exact ⟨hr_eq, σ, fun a ↦ mem_span_singleton_of_eq_idx hπ2 (hσ a)⟩

private lemma exists_supset_linearIndepOn_card_eq_finrank_span {W : Type*}
    [AddCommGroup W] [Module K W] {R : ℕ} (u : Fin R → W) {S₀ : Finset (Fin R)}
    (hS₀ : LinearIndepOn K u (S₀ : Set (Fin R))) :
    ∃ B : Finset (Fin R), S₀ ⊆ B ∧ LinearIndepOn K u (B : Set (Fin R)) ∧
      B.card = Module.finrank K (Submodule.span K (Set.range u)) := by
  classical
  let ℱ : Finset (Finset (Fin R)) :=
    Finset.univ.filter fun B ↦ S₀ ⊆ B ∧ LinearIndepOn K u (B : Set (Fin R))
  have hmem : S₀ ∈ ℱ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.rfl, hS₀⟩
  obtain ⟨B, hBmem, hBmax⟩ := Finset.exists_max_image ℱ Finset.card ⟨S₀, hmem⟩
  have hB_prop := (Finset.mem_filter.mp hBmem).2
  have hspan : Submodule.span K (u '' (B : Set (Fin R))) = Submodule.span K (Set.range u) := by
    refine le_antisymm (Submodule.span_mono (Set.image_subset_range _ _)) (Submodule.span_le.mpr ?_)
    rintro _ ⟨a, rfl⟩
    by_cases ha : a ∈ B
    · exact Submodule.subset_span ⟨a, ha, rfl⟩
    · have hnot : ¬ LinearIndepOn K u ((insert a B : Finset (Fin R)) : Set (Fin R)) := by
        intro hli
        have hlt : B.card < (insert a B).card := by rw [Finset.card_insert_of_notMem ha]; omega
        have := hBmax (insert a B) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hB_prop.1.trans (Finset.subset_insert a B), hli⟩)
        omega
      rw [Finset.coe_insert] at hnot
      exact (hB_prop.2.mem_span_iff).mpr (fun hli ↦ absurd hli hnot)
  have hcard : B.card = Module.finrank K (Submodule.span K (u '' (B : Set (Fin R)))) := by
    have hli : LinearIndependent K (fun i : ↥(B : Set (Fin R)) ↦ u i.val) := hB_prop.2
    rw [Set.image_eq_range]
    simpa [Set.finrank] using linearIndependent_iff_card_eq_finrank_span.mp hli
  exact ⟨B, hB_prop.1, hB_prop.2, hspan ▸ hcard⟩

private lemma dualEvalLeft_finset_sum {W₀ W₁ : Type*} [AddCommGroup W₀] [Module K W₀]
    [AddCommGroup W₁] [Module K W₁] {ι : Type*} (T : Finset ι) (g : ι → W₀ ⊗[K] W₁) :
    TensorProduct.dualEvalLeft K W₀ W₁ (∑ a ∈ T, g a) =
      ∑ a ∈ T, TensorProduct.dualEvalLeft K W₀ W₁ (g a) := by
  classical
  induction T using Finset.induction_on with
  | empty => ext φ; simp [TensorProduct.dualEvalLeft_def]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, TensorProduct.dualEvalLeft_add, ih, Finset.sum_insert ha]

private lemma range_dualEvalLeft_sum_finset {W₀ W₁ : Type*} [AddCommGroup W₀] [Module K W₀]
    [AddCommGroup W₁] [Module K W₁] {ι : Type*} (T : Finset ι)
    (u : ι → W₀) (v : ι → W₁) (c : ι → K)
    (hu : LinearIndepOn K u (T : Set ι)) (hc : ∀ a ∈ T, c a ≠ 0) :
    LinearMap.range (TensorProduct.dualEvalLeft K W₀ W₁ (∑ a ∈ T, c a • (u a ⊗ₜ[K] v a))) =
      Submodule.span K (v '' (T : Set ι)) := by
  classical
  let Z := ∑ a ∈ T, c a • (u a ⊗ₜ[K] v a)
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨φ, rfl⟩
    change TensorProduct.dualEvalLeft K W₀ W₁ Z φ ∈ Submodule.span K (v '' (T : Set ι))
    simp only [Z, dualEvalLeft_finset_sum, LinearMap.sum_apply, TensorProduct.dualEvalLeft_smul,
      LinearMap.smul_apply, TensorProduct.dualEvalLeft_tmul, smul_smul]
    exact Submodule.sum_mem _ fun a ha ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨ψ, hψ⟩ := hu.linearIndependent.exists_dual_forall_apply_eq_ite
    have ha' : a ∈ (T : Set ι) := Finset.mem_coe.mpr ha
    refine ⟨(c a)⁻¹ • ψ ⟨a, ha'⟩, ?_⟩
    change TensorProduct.dualEvalLeft K W₀ W₁ Z ((c a)⁻¹ • ψ ⟨a, ha'⟩) = v a
    simp only [Z, dualEvalLeft_finset_sum, LinearMap.sum_apply, TensorProduct.dualEvalLeft_smul,
      LinearMap.smul_apply, TensorProduct.dualEvalLeft_tmul, smul_eq_mul]
    rw [Finset.sum_eq_single a]
    · have hself : ψ ⟨a, ha'⟩ (u a) = 1 := by simpa using hψ ⟨a, ha'⟩ ⟨a, ha'⟩
      rw [hself, mul_one, smul_smul, mul_inv_cancel₀ (hc a ha), one_smul]
    · intro b hb hba
      have hb' : b ∈ (T : Set ι) := Finset.mem_coe.mpr hb
      have hne : (⟨a, ha'⟩ : ↥(T : Set ι)) ≠ ⟨b, hb'⟩ := fun h ↦ hba (congrArg Subtype.val h).symm
      have h0 : ψ ⟨a, ha'⟩ (u b) = 0 := by simpa [hne] using hψ ⟨a, ha'⟩ ⟨b, hb'⟩
      simp [h0]
    · intro hnot; exact absurd ha hnot

private lemma range_dualEvalLeft_comm_sum_finset {W₀ W₁ : Type*} [AddCommGroup W₀] [Module K W₀]
    [AddCommGroup W₁] [Module K W₁] {ι : Type*} (T : Finset ι)
    (u : ι → W₀) (v : ι → W₁) (c : ι → K)
    (hv : LinearIndepOn K v (T : Set ι)) (hc : ∀ a ∈ T, c a ≠ 0) :
    LinearMap.range (TensorProduct.dualEvalLeft K W₁ W₀
      (TensorProduct.comm K W₀ W₁ (∑ a ∈ T, c a • (u a ⊗ₜ[K] v a)))) =
      Submodule.span K (u '' (T : Set ι)) := by
  have hcomm : TensorProduct.comm K W₀ W₁ (∑ a ∈ T, c a • (u a ⊗ₜ[K] v a)) =
      ∑ a ∈ T, c a • (v a ⊗ₜ[K] u a) := by simp [map_sum, map_smul]
  rw [hcomm]
  exact range_dualEvalLeft_sum_finset T v u c hv hc

private lemma exists_nonzero_scalar_of_mem_span_singleton {W : Type*} [AddCommGroup W]
    [Module K W] {u v : W} (hu : u ≠ 0) (h : u ∈ Submodule.span K {v}) :
    ∃ c : K, c ≠ 0 ∧ v = c • u := by
  rcases Submodule.mem_span_singleton.mp h with ⟨d, hd⟩
  have hd0 : d ≠ 0 := fun h0 ↦ hu (by rw [← hd, h0, zero_smul])
  exact ⟨d⁻¹, inv_ne_zero hd0, by rw [← hd, smul_smul, inv_mul_cancel₀ hd0, one_smul]⟩

private lemma linearIndepOn_comp_perm {W : Type*} [AddCommGroup W] [Module K W] {R : ℕ}
    (u : Fin R → W) (T : Finset (Fin R)) (τ : Equiv.Perm (Fin R))
    (h : LinearIndepOn K u ((T.image τ : Finset (Fin R)) : Set (Fin R))) :
    LinearIndepOn K (fun b ↦ u (τ b)) (T : Set (Fin R)) := by
  rw [LinearIndepOn]
  let φ : ↥(T : Set (Fin R)) → ↥((T.image τ : Finset (Fin R)) : Set (Fin R)) :=
    fun b ↦ ⟨τ b.val, Finset.mem_coe.mpr (Finset.mem_image_of_mem τ b.property)⟩
  have hφ : Function.Injective φ := fun _ _ hxy ↦
    Subtype.ext (τ.injective (congrArg Subtype.val hxy))
  exact h.linearIndependent.comp φ hφ

private lemma kruskal_slice_data {R : ℕ} {x y' : Fin R → ∀ j : Fin 3, V j}
    (hkr : 2 * R + 2 ≤ Module.kruskalRank K (fun a ↦ x a 0) +
      Module.kruskalRank K (fun a ↦ x a 1) + Module.kruskalRank K (fun a ↦ x a 2))
    (hsum_y' : ∑ b : Fin R, (⨂ₜ[K] j, y' b j) = ∑ a : Fin R, (⨂ₜ[K] j, x a j))
    {τ₀ τ₁ : Equiv.Perm (Fin R)} {α β lam : Fin R → K}
    (hα : ∀ b, y' b 0 = α b • x (τ₀ b) 0) (hβ : ∀ b, y' b 1 = β b • x (τ₁ b) 1)
    (hlam : ∀ b, y' b 2 = lam b • x b 2) {a₀ b₀ : Fin R} (hab : a₀ ≠ b₀) :
    ∃ (f : Module.Dual K (V 2)) (T : Finset (Fin R)),
      a₀ ∈ T ∧ b₀ ∉ T ∧ f (x a₀ 2) = 1 ∧ (∀ a ∈ T, f (x a 2) ≠ 0) ∧
      T.card + 1 ≤ Module.kruskalRank K (fun a ↦ x a 0) ∧
      T.card + 1 ≤ Module.kruskalRank K (fun a ↦ x a 1) ∧
      ∑ a ∈ T, f (x a 2) • (x a 0 ⊗ₜ[K] x a 1) =
        ∑ b ∈ T, (f (x b 2) * (α b * β b * lam b)) •
          (x (τ₀ b) 0 ⊗ₜ[K] x (τ₁ b) 1) := by
  classical
  have htwo := two_le_card_of_kruskal hkr
  have hpair_li : LinearIndepOn K (fun a ↦ x a 2) (({a₀, b₀} : Finset (Fin R)) : Set (Fin R)) :=
    Module.linearIndepOn_of_card_le_kruskalRank ((Finset.card_pair hab).le.trans (htwo.2.1 2))
  obtain ⟨B, hsubB, hB_li, hB_card⟩ :=
    exists_supset_linearIndepOn_card_eq_finrank_span (fun a ↦ x a 2) hpair_li
  obtain ⟨φ, hφ⟩ := hB_li.linearIndependent.exists_dual_forall_apply_eq_ite
  have ha₀B : a₀ ∈ B := hsubB (by simp)
  have hb₀B : b₀ ∈ B := hsubB (by simp)
  let f : Module.Dual K (V 2) := φ ⟨a₀, ha₀B⟩
  have hfa₀ : f (x a₀ 2) = 1 := by simpa [f] using hφ ⟨a₀, ha₀B⟩ ⟨a₀, ha₀B⟩
  have hfB : ∀ m ∈ B, m ≠ a₀ → f (x m 2) = 0 := fun m hm hne ↦ by
    have hne' : (⟨a₀, ha₀B⟩ : B) ≠ ⟨m, hm⟩ := fun h ↦ hne (congrArg Subtype.val h).symm
    simpa [f, hne'] using hφ ⟨a₀, ha₀B⟩ ⟨m, hm⟩
  let T : Finset (Fin R) := Finset.univ.filter fun a ↦ f (x a 2) ≠ 0
  have ha₀T : a₀ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hfa₀]⟩
  have hb₀T : b₀ ∉ T := fun hmem ↦ (Finset.mem_filter.mp hmem).2 (hfB b₀ hb₀B hab.symm)
  have hT_sub : T ⊆ Finset.univ \ B.erase a₀ := fun a ha ↦ by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun haB ↦ ?_⟩
    exact (Finset.mem_filter.mp ha).2
      (hfB a (Finset.mem_of_mem_erase haB) (Finset.ne_of_mem_erase haB))
  have hT_card_le : T.card ≤ R - B.card + 1 := by
    have hcard_sdiff : (Finset.univ \ B.erase a₀).card = R - (B.card - 1) := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Finset.card_erase_of_mem ha₀B]
    have hB2 : 2 ≤ B.card := (Finset.card_pair hab).symm.trans_le (Finset.card_le_card hsubB)
    have hle := (Finset.card_le_card hT_sub).trans_eq hcard_sdiff
    omega
  have hk0_le : Module.kruskalRank K (fun a ↦ x a 0) ≤ R := by
    simpa using Module.kruskalRank_le_card (K := K) (fun a ↦ x a 0)
  have hk1_le : Module.kruskalRank K (fun a ↦ x a 1) ≤ R := by
    simpa using Module.kruskalRank_le_card (K := K) (fun a ↦ x a 1)
  have hk2_le : Module.kruskalRank K (fun a ↦ x a 2) ≤ B.card :=
    hB_card ▸ Module.kruskalRank_le_finrank_span (fun a ↦ x a 2)
  have hd2_le : B.card ≤ R := by
    rw [hB_card]
    simpa only [Set.finrank, Fintype.card_fin] using
      finrank_range_le_card (R := K) (fun a : Fin R ↦ x a 2)
  have hT0 : T.card + 1 ≤ Module.kruskalRank K (fun a ↦ x a 0) := by omega
  have hT1 : T.card + 1 ≤ Module.kruskalRank K (fun a ↦ x a 1) := by omega
  have hcon := congrArg (fun Z ↦ slotTwoContract K V Z f) hsum_y'
  simp only [map_sum, LinearMap.sum_apply, slotTwoContract_tprod] at hcon
  have hlhs : ∑ a : Fin R, f (x a 2) • (x a 0 ⊗ₜ[K] x a 1) =
      ∑ a ∈ T, f (x a 2) • (x a 0 ⊗ₜ[K] x a 1) :=
    (Finset.sum_subset (Finset.subset_univ T) fun a _ ha ↦ by
      have ha0 : f (x a 2) = 0 := by
        by_contra hne; exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne⟩)
      simp [ha0]).symm
  have hrhs : ∑ b : Fin R, f (y' b 2) • (y' b 0 ⊗ₜ[K] y' b 1) =
      ∑ b ∈ T, (f (x b 2) * (α b * β b * lam b)) • (x (τ₀ b) 0 ⊗ₜ[K] x (τ₁ b) 1) := by
    have hterm : ∀ b : Fin R, f (y' b 2) • (y' b 0 ⊗ₜ[K] y' b 1) =
        (f (x b 2) * (α b * β b * lam b)) • (x (τ₀ b) 0 ⊗ₜ[K] x (τ₁ b) 1) := fun b ↦ by
      rw [hα b, hβ b, hlam b, map_smul, smul_eq_mul, TensorProduct.tmul_smul,
        ← TensorProduct.smul_tmul', smul_smul, smul_smul]
      congr 1; ring
    simp_rw [hterm]
    exact (Finset.sum_subset (Finset.subset_univ T) fun b _ hb ↦ by
      have hb0 : f (x b 2) = 0 := by
        by_contra hne; exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hne⟩)
      simp [hb0]).symm
  exact ⟨f, T, ha₀T, hb₀T, hfa₀, fun a ha ↦ (Finset.mem_filter.mp ha).2, hT0, hT1,
    hlhs.symm.trans (hcon.symm.trans hrhs)⟩

private lemma kruskal_perm_eq_refl_one {R : ℕ} {x y' : Fin R → ∀ j : Fin 3, V j}
    (hkr : 2 * R + 2 ≤ Module.kruskalRank K (fun a ↦ x a 0) +
      Module.kruskalRank K (fun a ↦ x a 1) + Module.kruskalRank K (fun a ↦ x a 2))
    (hsum_y' : ∑ b : Fin R, (⨂ₜ[K] j, y' b j) = ∑ a : Fin R, (⨂ₜ[K] j, x a j))
    {τ₀ τ₁ : Equiv.Perm (Fin R)} {α β lam : Fin R → K}
    (hα_nz : ∀ b, α b ≠ 0) (hβ_nz : ∀ b, β b ≠ 0) (hlam_nz : ∀ b, lam b ≠ 0)
    (hα : ∀ b, y' b 0 = α b • x (τ₀ b) 0) (hβ : ∀ b, y' b 1 = β b • x (τ₁ b) 1)
    (hlam : ∀ b, y' b 2 = lam b • x b 2) :
    τ₁ = Equiv.refl _ := by
  classical
  apply Equiv.ext; intro a₀; by_contra hne
  obtain ⟨f, T, ha₀T, hb₀T, _, hfT, hT0, hT1, heqT⟩ :=
    kruskal_slice_data hkr hsum_y' hα hβ hlam (Ne.symm hne)
  have hliT0 : LinearIndepOn K (fun a ↦ x a 0) (T : Set (Fin R)) :=
    Module.linearIndepOn_of_card_le_kruskalRank (by omega)
  have hliT0_perm : LinearIndepOn K (fun b ↦ x (τ₀ b) 0) (T : Set (Fin R)) :=
    linearIndepOn_comp_perm (fun a ↦ x a 0) T τ₀
      (Module.linearIndepOn_of_card_le_kruskalRank ((Finset.card_image_le).trans (by omega)))
  have hspan_eq : Submodule.span K ((fun b ↦ x (τ₁ b) 1) '' (T : Set (Fin R))) =
      Submodule.span K ((fun a ↦ x a 1) '' (T : Set (Fin R))) := by
    have hc2 : ∀ b ∈ T, f (x b 2) * (α b * β b * lam b) ≠ 0 := fun b hb ↦
      mul_ne_zero (hfT b hb) (mul_ne_zero (mul_ne_zero (hα_nz b) (hβ_nz b)) (hlam_nz b))
    have hr1 := range_dualEvalLeft_sum_finset T (fun a ↦ x a 0) (fun a ↦ x a 1)
      (fun a ↦ f (x a 2)) hliT0 hfT
    have hr2 := range_dualEvalLeft_sum_finset T (fun b ↦ x (τ₀ b) 0) (fun b ↦ x (τ₁ b) 1)
      (fun b ↦ f (x b 2) * (α b * β b * lam b)) hliT0_perm hc2
    rw [← hr2, ← hr1, heqT]
  have hmem_span : x (τ₁ a₀) 1 ∈ Submodule.span K ((fun a ↦ x a 1) '' (T : Set (Fin R))) :=
    hspan_eq ▸ Submodule.subset_span ⟨a₀, ha₀T, rfl⟩
  have hliT1 : LinearIndepOn K (fun a ↦ x a 1) (T : Set (Fin R)) :=
    Module.linearIndepOn_of_card_le_kruskalRank (by omega)
  have hli_ins : LinearIndepOn K (fun a ↦ x a 1)
      ((insert (τ₁ a₀) T : Finset (Fin R)) : Set (Fin R)) :=
    Module.linearIndepOn_of_card_le_kruskalRank ((Finset.card_insert_le _ _).trans hT1)
  exact hb₀T ((hliT1.mem_span_iff).mp hmem_span (by simpa [Finset.coe_insert] using hli_ins))

private lemma kruskal_perm_eq_refl_zero {R : ℕ} {x y' : Fin R → ∀ j : Fin 3, V j}
    (hkr : 2 * R + 2 ≤ Module.kruskalRank K (fun a ↦ x a 0) +
      Module.kruskalRank K (fun a ↦ x a 1) + Module.kruskalRank K (fun a ↦ x a 2))
    (hsum_y' : ∑ b : Fin R, (⨂ₜ[K] j, y' b j) = ∑ a : Fin R, (⨂ₜ[K] j, x a j))
    {τ₀ τ₁ : Equiv.Perm (Fin R)} {α β lam : Fin R → K}
    (hα_nz : ∀ b, α b ≠ 0) (hβ_nz : ∀ b, β b ≠ 0) (hlam_nz : ∀ b, lam b ≠ 0)
    (hα : ∀ b, y' b 0 = α b • x (τ₀ b) 0) (hβ : ∀ b, y' b 1 = β b • x (τ₁ b) 1)
    (hlam : ∀ b, y' b 2 = lam b • x b 2) :
    τ₀ = Equiv.refl _ := by
  classical
  apply Equiv.ext; intro a₀; by_contra hne
  obtain ⟨f, T, ha₀T, hb₀T, _, hfT, hT0, hT1, heqT⟩ :=
    kruskal_slice_data hkr hsum_y' hα hβ hlam (Ne.symm hne)
  have hliT1 : LinearIndepOn K (fun a ↦ x a 1) (T : Set (Fin R)) :=
    Module.linearIndepOn_of_card_le_kruskalRank (by omega)
  have hliT1_perm : LinearIndepOn K (fun b ↦ x (τ₁ b) 1) (T : Set (Fin R)) :=
    linearIndepOn_comp_perm (fun a ↦ x a 1) T τ₁
      (Module.linearIndepOn_of_card_le_kruskalRank ((Finset.card_image_le).trans (by omega)))
  have hspan_eq : Submodule.span K ((fun b ↦ x (τ₀ b) 0) '' (T : Set (Fin R))) =
      Submodule.span K ((fun a ↦ x a 0) '' (T : Set (Fin R))) := by
    have hc2 : ∀ b ∈ T, f (x b 2) * (α b * β b * lam b) ≠ 0 := fun b hb ↦
      mul_ne_zero (hfT b hb) (mul_ne_zero (mul_ne_zero (hα_nz b) (hβ_nz b)) (hlam_nz b))
    have hr1 := range_dualEvalLeft_comm_sum_finset T (fun a ↦ x a 0) (fun a ↦ x a 1)
      (fun a ↦ f (x a 2)) hliT1 hfT
    have hr2 := range_dualEvalLeft_comm_sum_finset T (fun b ↦ x (τ₀ b) 0) (fun b ↦ x (τ₁ b) 1)
      (fun b ↦ f (x b 2) * (α b * β b * lam b)) hliT1_perm hc2
    rw [← hr2, ← hr1, heqT]
  have hmem_span : x (τ₀ a₀) 0 ∈ Submodule.span K ((fun a ↦ x a 0) '' (T : Set (Fin R))) :=
    hspan_eq ▸ Submodule.subset_span ⟨a₀, ha₀T, rfl⟩
  have hliT0 : LinearIndepOn K (fun a ↦ x a 0) (T : Set (Fin R)) :=
    Module.linearIndepOn_of_card_le_kruskalRank (by omega)
  have hli_ins : LinearIndepOn K (fun a ↦ x a 0)
      ((insert (τ₀ a₀) T : Finset (Fin R)) : Set (Fin R)) :=
    Module.linearIndepOn_of_card_le_kruskalRank ((Finset.card_insert_le _ _).trans hT0)
  exact hb₀T ((hliT0.mem_span_iff).mp hmem_span (by simpa [Finset.coe_insert] using hli_ins))

/-- **Kruskal's uniqueness theorem (Kruskal 1977)** over arbitrary fields:
for `x : Fin R → ∀ j : Fin 3, V j`, if
`2 * R + 2 ≤ kruskalRank K (x · 0) + kruskalRank K (x · 1) + kruskalRank K (x · 2)`,
then `a ↦ ⨂ₜ[K] j, x a j` is a unique tensor-rank decomposition of its sum. -/
theorem isUniqueTensorRankDecomp_of_kruskal {R : ℕ} {x : Fin R → ∀ j : Fin 3, V j}
    (hkr : 2 * R + 2 ≤ Module.kruskalRank K (fun a ↦ x a 0) +
      Module.kruskalRank K (fun a ↦ x a 1) + Module.kruskalRank K (fun a ↦ x a 2)) :
    IsUniqueTensorRankDecomp K (fun a ↦ ⨂ₜ[K] j, x a j) := by
  classical
  have htwo := two_le_card_of_kruskal hkr
  refine ⟨fun a ↦ ⟨x a, htwo.2.2 a, rfl⟩, fun r y_ten hr hy_mem hsum ↦ ?_⟩
  have hrR : r ≤ R := by simpa using hr
  choose y hy_nz hy_eq using fun b ↦ mem_puncturedSegreCone_iff.mp (hy_mem b)
  have hsum_y : ∑ b : Fin r, (⨂ₜ[K] j, y b j) = ∑ a : Fin R, (⨂ₜ[K] j, x a j) :=
    (Finset.sum_congr rfl fun b _ ↦ hy_eq b).trans hsum
  obtain ⟨hr_eq, σ₂, hσ₂⟩ := exists_equiv_mem_span_of_kruskal hrR hy_nz hsum_y hkr 2
  subst r
  obtain ⟨_, σ₀, hσ₀⟩ := exists_equiv_mem_span_of_kruskal le_rfl hy_nz hsum_y hkr 0
  obtain ⟨_, σ₁, hσ₁⟩ := exists_equiv_mem_span_of_kruskal le_rfl hy_nz hsum_y hkr 1
  let y' : Fin R → ∀ j : Fin 3, V j := fun b ↦ y (σ₂ b)
  have hsum_y' : ∑ b : Fin R, (⨂ₜ[K] j, y' b j) = ∑ a : Fin R, (⨂ₜ[K] j, x a j) :=
    (σ₂.sum_comp fun b ↦ ⨂ₜ[K] j, y b j).trans hsum_y
  let τ₀ : Equiv.Perm (Fin R) := σ₂.trans σ₀.symm
  let τ₁ : Equiv.Perm (Fin R) := σ₂.trans σ₁.symm
  choose α hα_nz hα_eq using fun b ↦ exists_nonzero_scalar_of_mem_span_singleton
    (htwo.2.2 (τ₀ b) 0) (by simpa [y', τ₀] using hσ₀ (τ₀ b))
  choose β hβ_nz hβ_eq using fun b ↦ exists_nonzero_scalar_of_mem_span_singleton
    (htwo.2.2 (τ₁ b) 1) (by simpa [y', τ₁] using hσ₁ (τ₁ b))
  choose lam hlam_nz hlam_eq using fun b ↦
    exists_nonzero_scalar_of_mem_span_singleton (htwo.2.2 b 2) (hσ₂ b)
  have hτ₀ := kruskal_perm_eq_refl_zero hkr hsum_y' hα_nz hβ_nz hlam_nz hα_eq hβ_eq hlam_eq
  have hτ₁ := kruskal_perm_eq_refl_one hkr hsum_y' hα_nz hβ_nz hlam_nz hα_eq hβ_eq hlam_eq
  have hprod_one : ∀ a₀ : Fin R, α a₀ * β a₀ * lam a₀ = 1 := fun a₀ ↦ by
    obtain ⟨b₀, hab⟩ : ∃ b₀ : Fin R, a₀ ≠ b₀ := by
      let z : Fin R := ⟨0, by omega⟩; let o : Fin R := ⟨1, by omega⟩
      by_cases h0 : a₀ = z
      · exact ⟨o, h0 ▸ fun h ↦ by simp [z, o] at h⟩
      · exact ⟨z, h0⟩
    obtain ⟨f, T, ha₀T, _, hfa₀, _, hT0, _, heqT⟩ :=
      kruskal_slice_data hkr hsum_y' hα_eq hβ_eq hlam_eq hab
    have hliT0 : LinearIndepOn K (fun a ↦ x a 0) (T : Set (Fin R)) :=
      Module.linearIndepOn_of_card_le_kruskalRank (by omega)
    obtain ⟨ψ, hψ⟩ := hliT0.linearIndependent.exists_dual_forall_apply_eq_ite
    have heval := congrArg (fun Z ↦ TensorProduct.dualEvalLeft K (V 0) (V 1) Z (ψ ⟨a₀, ha₀T⟩))
      heqT
    simp only [dualEvalLeft_finset_sum, LinearMap.sum_apply, TensorProduct.dualEvalLeft_smul,
      LinearMap.smul_apply, TensorProduct.dualEvalLeft_tmul, smul_smul, hτ₀, hτ₁,
      Equiv.refl_apply] at heval
    have hsum_single : ∀ c : Fin R → K,
        (∑ a ∈ T, (c a * ψ ⟨a₀, ha₀T⟩ (x a 0)) • x a 1) = c a₀ • x a₀ 1 := fun c ↦ by
      rw [Finset.sum_eq_single a₀]
      · have h1 : ψ ⟨a₀, ha₀T⟩ (x a₀ 0) = 1 := by simpa using hψ ⟨a₀, ha₀T⟩ ⟨a₀, ha₀T⟩
        rw [h1, mul_one]
      · intro a ha ha0
        have hne : (⟨a₀, ha₀T⟩ : T) ≠ ⟨a, ha⟩ := fun h ↦ ha0 (congrArg Subtype.val h).symm
        have h0 : ψ ⟨a₀, ha₀T⟩ (x a 0) = 0 := by simpa [hne] using hψ ⟨a₀, ha₀T⟩ ⟨a, ha⟩
        simp [h0]
      · intro hnot; exact absurd ha₀T hnot
    rw [hsum_single (fun a ↦ f (x a 2)), hsum_single (fun a ↦ f (x a 2) * (α a * β a * lam a)),
      hfa₀, one_mul, one_smul] at heval
    by_contra hne1
    have hsub : (1 - α a₀ * β a₀ * lam a₀) • x a₀ 1 = 0 := by
      rw [sub_smul, one_smul, ← heval, sub_self]
    exact hne1 (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (htwo.2.2 a₀ 1))).symm
  refine ⟨σ₂.symm, fun b ↦ ?_⟩
  rw [← hy_eq b]
  have hy'_eq : ∀ a : Fin R, (⨂ₜ[K] j, y' a j) = ⨂ₜ[K] j, x a j := fun a ↦ by
    let μ : Fin 3 → K := ![α a, β a, lam a]
    have hμ_prod : ∏ j : Fin 3, μ j = 1 := by simp [μ, Fin.prod_univ_three, hprod_one a]
    have hμ_vec : ∀ j : Fin 3, y' a j = μ j • x a j := fun j ↦ by
      fin_cases j
      · simpa [μ, hτ₀] using hα_eq a
      · simpa [μ, hτ₁] using hβ_eq a
      · simpa [μ] using hlam_eq a
    exact SegreScaleEquiv.tprod_eq ⟨μ, hμ_prod, hμ_vec⟩
  simpa [y'] using hy'_eq (σ₂.symm b)

/-- Under Kruskal's condition `2 * R + 2 ≤ k₀ + k₁ + k₂`, the CP tensor rank of
`∑ a : Fin R, ⨂ₜ[K] j, x a j` equals `R`. -/
theorem tensorRank_eq_of_kruskal {R : ℕ} {x : Fin R → ∀ j : Fin 3, V j}
    (hkr : 2 * R + 2 ≤ Module.kruskalRank K (fun a ↦ x a 0) +
      Module.kruskalRank K (fun a ↦ x a 1) + Module.kruskalRank K (fun a ↦ x a 2)) :
    tensorRank K V (∑ a : Fin R, ⨂ₜ[K] j, x a j) = R := by
  simpa using (isUniqueTensorRankDecomp_of_kruskal hkr).tensorRank_eq_card

/-- Factor-tuple Segre-scaling form of Kruskal's uniqueness theorem: for any `r ≤ R` and ANY
competing `y : Fin r → ∀ j : Fin 3, V j` (with no nonzero hypothesis on `y`) satisfying
`∑ b, ⨂ₜ[K] j, y b j = ∑ a, ⨂ₜ[K] j, x a j`, we have `r = R` and an index equivalence
`σ : Fin R ≃ Fin r` together with nonzero scalars `μ : Fin R → Fin 3 → K` satisfying
`∏ j, μ a j = 1`, `SegreScaleEquiv K (y (σ a)) (x a)`, and `y (σ a) j = μ a j • x a j`. -/
theorem exists_perm_segreScaleEquiv_of_kruskal {R r : ℕ} (hr : r ≤ R)
    {x : Fin R → ∀ j : Fin 3, V j} {y : Fin r → ∀ j : Fin 3, V j}
    (hsum : ∑ b : Fin r, (⨂ₜ[K] j, y b j) = ∑ a : Fin R, (⨂ₜ[K] j, x a j))
    (hkr : 2 * R + 2 ≤ Module.kruskalRank K (fun a ↦ x a 0) +
      Module.kruskalRank K (fun a ↦ x a 1) + Module.kruskalRank K (fun a ↦ x a 2)) :
    r = R ∧ ∃ (σ : Fin R ≃ Fin r),
      (∀ a : Fin R, SegreScaleEquiv K (y (σ a)) (x a)) ∧
      ∃ (μ : Fin R → Fin 3 → K),
        (∀ a j, μ a j ≠ 0) ∧ (∀ a, ∏ j : Fin 3, μ a j = 1) ∧
          ∀ a j, y (σ a) j = μ a j • x a j := by
  classical
  have huniq := isUniqueTensorRankDecomp_of_kruskal hkr
  have htwo := two_le_card_of_kruskal hkr
  let S : Finset (Fin r) := Finset.univ.filter fun b ↦ (⨂ₜ[K] j, y b j) ≠ 0
  let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  have hS_le : S.card ≤ R := (Finset.card_le_univ S).trans (by simpa using hr)
  have hyS : ∀ c : Fin S.card, (⨂ₜ[K] j, y (eS c).val j) ∈ puncturedSegreCone K V := fun c ↦ by
    rw [puncturedSegreCone_eq_diff_zero]
    exact ⟨⟨y (eS c).val, rfl⟩, (Finset.mem_filter.mp (eS c).property).2⟩
  have hsumS : ∑ c : Fin S.card, (⨂ₜ[K] j, y (eS c).val j) = ∑ a : Fin R, (⨂ₜ[K] j, x a j) := by
    rw [eS.sum_comp (fun b : S ↦ ⨂ₜ[K] j, y b.val j),
      Finset.sum_coe_sort S (fun b : Fin r ↦ ⨂ₜ[K] j, y b j)]
    refine (Finset.sum_subset (Finset.subset_univ S) fun b _ hb ↦ ?_).trans hsum
    simpa [S] using hb
  obtain ⟨τ, hτ⟩ := huniq.2 S.card (fun c ↦ ⨂ₜ[K] j, y (eS c).val j)
    (by simpa using hS_le) hyS hsumS
  have hS_eq : S.card = R := by simpa using Fintype.card_congr τ
  have hr_eq : r = R := by
    have hle : S.card ≤ r := by simpa using Finset.card_le_univ S
    omega
  have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S (by simp [hS_eq, hr_eq])
  let eS_univ : S ≃ Fin r :=
    { toFun := fun z ↦ z.val
      invFun := fun b ↦ ⟨b, hS_univ ▸ Finset.mem_univ b⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl }
  let eU : Fin R ≃ Fin r := τ.symm.trans (eS.trans eS_univ)
  have heU : ∀ a : Fin R, (⨂ₜ[K] j, y (eU a) j) = ⨂ₜ[K] j, x a j := fun a ↦ by
    have h1 := hτ (τ.symm a)
    simpa [eU, eS_univ] using h1
  have hsegre : ∀ a : Fin R, SegreScaleEquiv K (y (eU a)) (x a) := fun a ↦
    ((tprod_eq_tprod_iff_segreScaleEquiv (htwo.2.2 a)).mp (heU a).symm).symm
  choose μ hμ_prod hμ_eq using fun a ↦ segreScaleEquiv_iff.mp (hsegre a)
  have hμ_nz : ∀ a j, μ a j ≠ 0 := fun a j h0 ↦
    one_ne_zero ((hμ_prod a).symm.trans (Finset.prod_eq_zero (Finset.mem_univ j) h0))
  exact ⟨hr_eq, eU, hsegre, μ, hμ_nz, hμ_prod, hμ_eq⟩

/-- Same-length (`r = R`) specialization of
`PiTensorProduct.exists_perm_segreScaleEquiv_of_kruskal` with `σ : Equiv.Perm (Fin R)`. -/
theorem exists_perm_segreScaleEquiv_of_kruskal_self {R : ℕ}
    {x y : Fin R → ∀ j : Fin 3, V j}
    (hsum : ∑ b : Fin R, (⨂ₜ[K] j, y b j) = ∑ a : Fin R, (⨂ₜ[K] j, x a j))
    (hkr : 2 * R + 2 ≤ Module.kruskalRank K (fun a ↦ x a 0) +
      Module.kruskalRank K (fun a ↦ x a 1) + Module.kruskalRank K (fun a ↦ x a 2)) :
    ∃ (σ : Equiv.Perm (Fin R)),
      (∀ a : Fin R, SegreScaleEquiv K (y (σ a)) (x a)) ∧
      ∃ (μ : Fin R → Fin 3 → K),
        (∀ a j, μ a j ≠ 0) ∧ (∀ a, ∏ j : Fin 3, μ a j = 1) ∧
          ∀ a j, y (σ a) j = μ a j • x a j :=
  (exists_perm_segreScaleEquiv_of_kruskal le_rfl hsum hkr).2

end KruskalUniquenessGeneral

end PiTensorProduct

/-! ### 3. Matrix Kruskal rank and coordinate-tensor CP-decomposition bridge -/

namespace Matrix

section MatrixKRank

/-- The Kruskal rank (k-rank) of a matrix `A : Matrix m n K` over a division ring `K`, defined as
`Module.kruskalRank K A.col`. -/
noncomputable def kRank {m n K : Type*} [DivisionRing K] [Fintype n] (A : Matrix m n K) : ℕ :=
  Module.kruskalRank K A.col

/-- Unfolding definition of `Matrix.kRank`. -/
theorem kRank_def {m n K : Type*} [DivisionRing K] [Fintype n] (A : Matrix m n K) :
    A.kRank = Module.kruskalRank K A.col := rfl

/-- The Kruskal rank of `A : Matrix m n K` is at most the number of columns `Fintype.card n`. -/
theorem kRank_le_card {m n K : Type*} [DivisionRing K] [Fintype n] (A : Matrix m n K) :
    A.kRank ≤ Fintype.card n :=
  Module.kruskalRank_le_card A.col

/-- Over a field `K`, the Kruskal rank of `A : Matrix m n K` is at most its matrix rank
`A.rank`. -/
theorem kRank_le_rank {m n K : Type*} [Field K] [Fintype n] (A : Matrix m n K) :
    A.kRank ≤ A.rank := by
  rw [kRank_def, ← finrank_span_range_col]
  exact Module.kruskalRank_le_finrank_span A.col

/-- Lower-bound characterization of `Matrix.kRank`: `k ≤ A.kRank` iff `k ≤ Fintype.card n` and
every `k`-element subset of columns is `K`-linearly independent. -/
theorem le_kRank_iff {m n K : Type*} [DivisionRing K] [Fintype n] {A : Matrix m n K} {k : ℕ} :
    k ≤ A.kRank ↔
      k ≤ Fintype.card n ∧ ∀ S : Finset n, S.card = k → LinearIndepOn K A.col (S : Set n) :=
  Module.le_kruskalRank_iff

/-- `A.kRank = Fintype.card n` if and only if the columns of `A` are `K`-linearly
independent. -/
theorem kRank_eq_card_iff_linearIndependent {m n K : Type*} [DivisionRing K] [Fintype n]
    {A : Matrix m n K} :
    A.kRank = Fintype.card n ↔ LinearIndependent K A.col :=
  Module.kruskalRank_eq_card_iff_linearIndependent

/-- Over a field `K`, `A.kRank = Fintype.card n` if and only if `A.rank = Fintype.card n`. -/
theorem kRank_eq_card_iff_rank_eq_card {m n K : Type*} [Field K] [Fintype n]
    {A : Matrix m n K} :
    A.kRank = Fintype.card n ↔ A.rank = Fintype.card n := by
  rw [kRank_eq_card_iff_linearIndependent, ← finrank_span_range_col,
    linearIndependent_iff_card_eq_finrank_span, Set.finrank, eq_comm]

/-- Over a nonempty column index type `n`, `1 ≤ A.kRank` iff every column of `A` is nonzero. -/
theorem one_le_kRank_iff {m n K : Type*} [DivisionRing K] [Fintype n] [Nonempty n]
    {A : Matrix m n K} :
    1 ≤ A.kRank ↔ ∀ j : n, A.col j ≠ 0 :=
  Module.one_le_kruskalRank_iff

/-- When `2 ≤ Fintype.card n`, `2 ≤ A.kRank` iff every column of `A` is nonzero and no two
distinct columns are collinear. -/
theorem two_le_kRank_iff {m n K : Type*} [DivisionRing K] [Fintype n] (hn : 2 ≤ Fintype.card n)
    {A : Matrix m n K} :
    2 ≤ A.kRank ↔
      (∀ j : n, A.col j ≠ 0) ∧ ∀ i j : n, i ≠ j → A.col i ∉ Submodule.span K {A.col j} :=
  Module.two_le_kruskalRank_iff hn

/-- Right multiplication by a nonsingular diagonal matrix preserves `Matrix.kRank`. -/
theorem kRank_mul_diagonal {m n K : Type*} [Field K] [Fintype n] [DecidableEq n]
    (A : Matrix m n K) {d : n → K} (hd : ∀ j, d j ≠ 0) :
    (A * diagonal d).kRank = A.kRank := by
  have hcol : (A * diagonal d).col = fun j ↦ ((Units.mk0 (d j) (hd j) : Kˣ) : K) • A.col j := by
    ext j i; simp [mul_diagonal, mul_comm]
  rw [kRank_def, hcol, Module.kruskalRank_smul_units, kRank_def]

/-- Positive-power Vandermonde matrices `Matrix.of fun k r ↦ lam r ^ (k.1 + 1)` with `m` rows and
`R ≤ m` columns have full Kruskal rank `R` whenever `lam : Fin R → K` is injective and nowhere
zero. -/
theorem kRank_vandermonde_pow {m R : ℕ} {K : Type*} [Field K] (hm : R ≤ m)
    {lam : Fin R → K} (hinj : Function.Injective lam) (hnz : ∀ r, lam r ≠ 0) :
    (Matrix.of fun (k : Fin m) (r : Fin R) ↦ lam r ^ (k.val + 1)).kRank = R := by
  let V : Matrix (Fin m) (Fin R) K := Matrix.of fun k r ↦ TauCeti.vandermondeVec m (lam r) k
  have hfac : Matrix.of (fun (k : Fin m) (r : Fin R) ↦ lam r ^ (k.val + 1)) = V * diagonal lam := by
    ext k r; simp [V, TauCeti.vandermondeVec_apply, mul_diagonal, pow_succ]
  have hV_col : V.col = fun r ↦ TauCeti.vandermondeVec m (lam r) := by ext r k; simp [V]
  rw [hfac, kRank_mul_diagonal V hnz, kRank_def, hV_col,
    Module.kruskalRank_vandermondeVec (K := K) (d := m) hinj, Fintype.card_fin, min_eq_right hm]

end MatrixKRank

section CPBridge

/-- Dependent 3-mode factor family `(k : Fin 3) → Fin (![n₀, n₁, n₂] k) → K` extracted from
the `a`-th columns of three factor matrices `A, B, C`. -/
def tripleCols {n₀ n₁ n₂ : ℕ} {R K : Type*}
    (A : Matrix (Fin n₀) R K) (B : Matrix (Fin n₁) R K) (C : Matrix (Fin n₂) R K)
    (a : R) : (k : Fin 3) → Fin (![n₀, n₁, n₂] k) → K
  | 0 => A.col a
  | 1 => B.col a
  | 2 => C.col a

/-- Unfolding definition of `Matrix.tripleCols`. -/
theorem tripleCols_def {n₀ n₁ n₂ : ℕ} {R K : Type*}
    (A : Matrix (Fin n₀) R K) (B : Matrix (Fin n₁) R K) (C : Matrix (Fin n₂) R K)
    (a : R) :
    tripleCols A B C a = fun k : Fin 3 ↦ match k with
      | 0 => A.col a | 1 => B.col a | 2 => C.col a := rfl

@[simp, grind =]
theorem tripleCols_zero {n₀ n₁ n₂ : ℕ} {R K : Type*}
    (A : Matrix (Fin n₀) R K) (B : Matrix (Fin n₁) R K) (C : Matrix (Fin n₂) R K) (a : R) :
    tripleCols A B C a 0 = A.col a := rfl

@[simp, grind =]
theorem tripleCols_one {n₀ n₁ n₂ : ℕ} {R K : Type*}
    (A : Matrix (Fin n₀) R K) (B : Matrix (Fin n₁) R K) (C : Matrix (Fin n₂) R K) (a : R) :
    tripleCols A B C a 1 = B.col a := rfl

@[simp, grind =]
theorem tripleCols_two {n₀ n₁ n₂ : ℕ} {R K : Type*}
    (A : Matrix (Fin n₀) R K) (B : Matrix (Fin n₁) R K) (C : Matrix (Fin n₂) R K) (a : R) :
    tripleCols A B C a 2 = C.col a := rfl

/-- Coordinate entry of `outerProd (tripleCols A B C a)`. -/
@[grind =]
theorem outerProd_tripleCols_apply {n₀ n₁ n₂ : ℕ} {R K : Type*} [CommSemiring K]
    (A : Matrix (Fin n₀) R K) (B : Matrix (Fin n₁) R K) (C : Matrix (Fin n₂) R K)
    (a : R) (p : (k : Fin 3) → Fin (![n₀, n₁, n₂] k)) :
    outerProd (tripleCols A B C a) p = A (p 0) a * B (p 1) a * C (p 2) a := by
  simp only [outerProd_apply, Fin.prod_univ_three, tripleCols_zero, tripleCols_one,
    tripleCols_two, mul_assoc]; rfl

/-- `Matrix.stackedModeMatrix` recovers `A` at mode `0`. -/
@[simp]
theorem stackedModeMatrix_tripleCols_zero {n₀ n₁ n₂ R : ℕ} {K : Type*}
    (A : Matrix (Fin n₀) (Fin R) K) (B : Matrix (Fin n₁) (Fin R) K)
    (C : Matrix (Fin n₂) (Fin R) K) :
    stackedModeMatrix (tripleCols A B C) 0 = A := by ext i a; rfl

/-- `Matrix.stackedModeMatrix` recovers `B` at mode `1`. -/
@[simp]
theorem stackedModeMatrix_tripleCols_one {n₀ n₁ n₂ R : ℕ} {K : Type*}
    (A : Matrix (Fin n₀) (Fin R) K) (B : Matrix (Fin n₁) (Fin R) K)
    (C : Matrix (Fin n₂) (Fin R) K) :
    stackedModeMatrix (tripleCols A B C) 1 = B := by ext i a; rfl

/-- `Matrix.stackedModeMatrix` recovers `C` at mode `2`. -/
@[simp]
theorem stackedModeMatrix_tripleCols_two {n₀ n₁ n₂ R : ℕ} {K : Type*}
    (A : Matrix (Fin n₀) (Fin R) K) (B : Matrix (Fin n₁) (Fin R) K)
    (C : Matrix (Fin n₂) (Fin R) K) :
    stackedModeMatrix (tripleCols A B C) 2 = C := by ext i a; rfl

private lemma outerProd_eq_coordSegreMap {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (u : (k : Fin d) → Fin (n k) → R) :
    outerProd u = PiTensorProduct.coordSegreMap R (fun k ↦ Fin (n k)) u := by
  ext p; rw [outerProd_apply, PiTensorProduct.coordSegreMap_apply]

/-- For positive tensor order `0 < d`, coordinate `Matrix.cpRank` coincides with
`PiTensorProduct.tensorRank` across `(PiTensorProduct.piFunEquiv _).symm`. -/
theorem cpRank_eq_tensorRank_piFunEquiv {d : ℕ} (hd : 0 < d) {n : Fin d → ℕ} {K : Type*}
    [CommSemiring K] (T : ((k : Fin d) → Fin (n k)) → K) :
    cpRank T = PiTensorProduct.tensorRank K (fun k : Fin d ↦ Fin (n k) → K)
      ((PiTensorProduct.piFunEquiv (R := K) (fun k : Fin d ↦ Fin (n k))).symm T) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hiff : ∀ r : ℕ, IsCPDecomp T r ↔
      PiTensorProduct.HasTensorRankAtMost K (fun k : Fin d ↦ Fin (n k) → K) r
        ((PiTensorProduct.piFunEquiv (R := K) (fun k : Fin d ↦ Fin (n k))).symm T) := fun r ↦ by
    rw [isCPDecomp_iff_unweighted hd, PiTensorProduct.hasTensorRankAtMost_iff]
    refine ⟨fun ⟨u, hu⟩ ↦ ⟨u, ?_⟩, fun ⟨u, hu⟩ ↦ ⟨u, ?_⟩⟩
    · rw [hu, map_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by
        rw [outerProd_eq_coordSegreMap, PiTensorProduct.piFunEquiv_symm_coordSegreMap]
    · have h1 := congrArg (PiTensorProduct.piFunEquiv (R := K) (fun k : Fin d ↦ Fin (n k))) hu
      rw [LinearEquiv.apply_symm_apply, map_sum] at h1
      exact h1.symm.trans (Finset.sum_congr rfl fun a _ ↦ by
        rw [PiTensorProduct.piFunEquiv_tprod_eq_coordSegreMap, outerProd_eq_coordSegreMap])
  refine le_antisymm ?_ ?_
  · rw [cpRank_le_iff, hiff, ← PiTensorProduct.tensorRank_le_iff]
  · rw [PiTensorProduct.tensorRank_le_iff, ← hiff, ← cpRank_le_iff]

/-- Under Kruskal's condition `2 * R + 2 ≤ A.kRank + B.kRank + C.kRank`, the coordinate tensor
`∑ a, outerProd (tripleCols A B C a)` has CP rank `R`. -/
theorem cpRank_eq_of_kruskal {n₀ n₁ n₂ R : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n₀) (Fin R) K) (B : Matrix (Fin n₁) (Fin R) K)
    (C : Matrix (Fin n₂) (Fin R) K)
    (hkr : 2 * R + 2 ≤ A.kRank + B.kRank + C.kRank) :
    cpRank (∑ a : Fin R, outerProd (tripleCols A B C a)) = R := by
  let T := ∑ a : Fin R, outerProd (tripleCols A B C a)
  rw [cpRank_eq_tensorRank_piFunEquiv (by omega)]
  have hT : (PiTensorProduct.piFunEquiv (R := K)
      (fun k : Fin 3 ↦ Fin (![n₀, n₁, n₂] k))).symm T =
      ∑ a : Fin R, ⨂ₜ[K] k : Fin 3, tripleCols A B C a k := by
    simp only [T, map_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [outerProd_eq_coordSegreMap, PiTensorProduct.piFunEquiv_symm_coordSegreMap]
  rw [hT]
  exact PiTensorProduct.tensorRank_eq_of_kruskal (K := K) (x := tripleCols A B C) hkr

/-- Equal-dimension `![A.col a, B.col a, C.col a]` variant of `Matrix.cpRank_eq_of_kruskal`. -/
theorem cpRank_vecCons_eq_of_kruskal {m R : ℕ} {K : Type*} [Field K]
    (A B C : Matrix (Fin m) (Fin R) K)
    (hkr : 2 * R + 2 ≤ A.kRank + B.kRank + C.kRank) :
    cpRank (n := fun _ : Fin 3 ↦ m) (∑ a : Fin R, outerProd ![A.col a, B.col a, C.col a]) =
      R := by
  let T := ∑ a : Fin R, outerProd ![A.col a, B.col a, C.col a]
  rw [cpRank_eq_tensorRank_piFunEquiv (by omega)]
  have hT : (PiTensorProduct.piFunEquiv (R := K) (fun _ : Fin 3 ↦ Fin m)).symm T =
      ∑ a : Fin R, ⨂ₜ[K] k : Fin 3, ![A.col a, B.col a, C.col a] k := by
    simp only [T, map_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [outerProd_eq_coordSegreMap (n := fun _ : Fin 3 ↦ m),
        PiTensorProduct.piFunEquiv_symm_coordSegreMap]
  rw [hT]
  exact PiTensorProduct.tensorRank_eq_of_kruskal (K := K)
    (x := fun a ↦ ![A.col a, B.col a, C.col a]) hkr

/-- **Kruskal uniqueness for 3-way CP decompositions**: if `T = ∑ a, outerProd (tripleCols A B C a)`
with `2 * R + 2 ≤ A.kRank + B.kRank + C.kRank`, then `T.cpRank = R` and any competing
decomposition `A', B', C'` with `r ≤ R` columns satisfies `r = R` and agrees with `(A, B, C)` up to
a column permutation `σ : Fin R ≃ Fin r` and column scalings `α a * β a * γ a = 1`. -/
theorem kruskal_uniqueness_cpDecomp {n₀ n₁ n₂ R r : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n₀) (Fin R) K) (B : Matrix (Fin n₁) (Fin R) K)
    (C : Matrix (Fin n₂) (Fin R) K)
    (hkr : 2 * R + 2 ≤ A.kRank + B.kRank + C.kRank)
    (hr : r ≤ R)
    (A' : Matrix (Fin n₀) (Fin r) K) (B' : Matrix (Fin n₁) (Fin r) K)
    (C' : Matrix (Fin n₂) (Fin r) K)
    (heq : ∑ b : Fin r, outerProd (tripleCols A' B' C' b) =
      ∑ a : Fin R, outerProd (tripleCols A B C a)) :
    cpRank (∑ a : Fin R, outerProd (tripleCols A B C a)) = R ∧
      r = R ∧ ∃ (σ : Fin R ≃ Fin r) (α β γ : Fin R → K),
        (∀ a, α a * β a * γ a = 1) ∧
        (∀ a, A'.col (σ a) = α a • A.col a) ∧
        (∀ a, B'.col (σ a) = β a • B.col a) ∧
        (∀ a, C'.col (σ a) = γ a • C.col a) := by
  have hsum : ∑ b : Fin r, (⨂ₜ[K] k : Fin 3, tripleCols A' B' C' b k) =
      ∑ a : Fin R, (⨂ₜ[K] k : Fin 3, tripleCols A B C a k) := by
    apply (PiTensorProduct.piFunEquiv (R := K) (fun k : Fin 3 ↦ Fin (![n₀, n₁, n₂] k))).injective
    simp only [map_sum, PiTensorProduct.piFunEquiv_tprod_eq_coordSegreMap,
      ← outerProd_eq_coordSegreMap]
    exact heq
  obtain ⟨hr_eq, σ, _, μ, _, hμ_prod, hμ_eq⟩ :=
    PiTensorProduct.exists_perm_segreScaleEquiv_of_kruskal hr hsum hkr
  refine ⟨cpRank_eq_of_kruskal A B C hkr, hr_eq, σ,
    fun a ↦ μ a 0, fun a ↦ μ a 1, fun a ↦ μ a 2, fun a ↦ ?_,
    fun a ↦ hμ_eq a 0, fun a ↦ hμ_eq a 1, fun a ↦ hμ_eq a 2⟩
  simpa [Fin.prod_univ_three, ← mul_assoc] using hμ_prod a

/-- Equal-dimension `![A.col r, B.col r, C.col r]` variant of
`Matrix.kruskal_uniqueness_cpDecomp`. -/
theorem kruskal_uniqueness_cpDecomp_vecCons {m R r : ℕ} {K : Type*} [Field K]
    (A B C : Matrix (Fin m) (Fin R) K)
    (hkr : 2 * R + 2 ≤ A.kRank + B.kRank + C.kRank)
    (hr : r ≤ R)
    (A' B' C' : Matrix (Fin m) (Fin r) K)
    (heq : (∑ b : Fin r, outerProd (Θ := fun _ : Fin 3 ↦ Fin m) ![A'.col b, B'.col b, C'.col b]) =
      ∑ a : Fin R, outerProd ![A.col a, B.col a, C.col a]) :
    cpRank (n := fun _ : Fin 3 ↦ m) (∑ a : Fin R, outerProd ![A.col a, B.col a, C.col a]) = R ∧
      r = R ∧ ∃ (σ : Fin R ≃ Fin r) (α β γ : Fin R → K),
        (∀ a, α a * β a * γ a = 1) ∧
        (∀ a, A'.col (σ a) = α a • A.col a) ∧
        (∀ a, B'.col (σ a) = β a • B.col a) ∧
        (∀ a, C'.col (σ a) = γ a • C.col a) := by
  have hsum : ∑ b : Fin r, (⨂ₜ[K] k : Fin 3, ![A'.col b, B'.col b, C'.col b] k) =
      ∑ a : Fin R, (⨂ₜ[K] k : Fin 3, ![A.col a, B.col a, C.col a] k) := by
    apply (PiTensorProduct.piFunEquiv (R := K) (fun _ : Fin 3 ↦ Fin m)).injective
    simp only [map_sum, PiTensorProduct.piFunEquiv_tprod_eq_coordSegreMap,
      ← outerProd_eq_coordSegreMap (n := fun _ : Fin 3 ↦ m)]
    exact heq
  obtain ⟨hr_eq, σ, _, μ, _, hμ_prod, hμ_eq⟩ :=
    PiTensorProduct.exists_perm_segreScaleEquiv_of_kruskal hr hsum hkr
  refine ⟨cpRank_vecCons_eq_of_kruskal A B C hkr, hr_eq, σ,
    fun a ↦ μ a 0, fun a ↦ μ a 1, fun a ↦ μ a 2, fun a ↦ ?_,
    fun a ↦ hμ_eq a 0, fun a ↦ hμ_eq a 1, fun a ↦ hμ_eq a 2⟩
  simpa [Fin.prod_univ_three, ← mul_assoc] using hμ_prod a

end CPBridge

/-! ### 4. Concrete rational non-vacuity and sharpness witnesses -/

section Witnesses

private lemma kRank_one_fin {R : ℕ} {K : Type*} [Field K] :
    (1 : Matrix (Fin R) (Fin R) K).kRank = R := by
  simpa using (kRank_eq_card_iff_rank_eq_card (A := (1 : Matrix (Fin R) (Fin R) K))).mpr
    (by simp)

/-- Positive $R = 3$ witness over `ℚ` with `A.kRank = 3`, `B.kRank = 3`, `C.kRank = 2`
(`3 + 3 + 2 = 8 = 2 * 3 + 2`): `T` has CP rank `3` and a unique tensor-rank decomposition. -/
theorem exists_kruskal_uniqueness_witness_rat :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℚ) (B : Matrix (Fin 3) (Fin 3) ℚ)
      (C : Matrix (Fin 2) (Fin 3) ℚ),
      A.kRank = 3 ∧ B.kRank = 3 ∧ C.kRank = 2 ∧
      cpRank (∑ a : Fin 3, outerProd (tripleCols A B C a)) = 3 ∧
      PiTensorProduct.IsUniqueTensorRankDecomp ℚ
        (fun a : Fin 3 ↦ ⨂ₜ[ℚ] k : Fin 3, tripleCols A B C a k) := by
  let A : Matrix (Fin 3) (Fin 3) ℚ := 1
  let B : Matrix (Fin 3) (Fin 3) ℚ :=
    Matrix.of fun (k : Fin 3) (r : Fin 3) ↦ ((r.val : ℚ) + 1) ^ (k.val + 1)
  let C : Matrix (Fin 2) (Fin 3) ℚ :=
    Matrix.of fun i j ↦ if j = 0 then (if i = 0 then 1 else 0)
      else if j = 1 then (if i = 1 then 1 else 0) else 1
  have hA : A.kRank = 3 := kRank_one_fin
  have hB : B.kRank = 3 := by
    let lam : Fin 3 → ℚ := fun r ↦ (r.val : ℚ) + 1
    have hinj : Function.Injective lam := fun r₁ r₂ h ↦ by
      fin_cases r₁ <;> fin_cases r₂ <;> first | rfl | exact absurd h (by norm_num [lam])
    have hnz : ∀ r, lam r ≠ 0 := fun r ↦ by fin_cases r <;> norm_num [lam]
    exact kRank_vandermonde_pow (m := 3) (R := 3) le_rfl hinj hnz
  have hC_le : C.kRank ≤ 2 :=
    (kRank_le_rank C).trans (by simpa using C.rank_le_card_height)
  have hC_ge : 2 ≤ C.kRank := by
    rw [two_le_kRank_iff (by simp)]
    refine ⟨fun j h0 ↦ ?_, fun i j hij hmem ↦ ?_⟩
    · fin_cases j
      · have := congrFun h0 0; norm_num [C] at this
      · have := congrFun h0 1; norm_num [C] at this
      · have := congrFun h0 0; norm_num [C] at this
    · rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
      have h0 := congrFun hc 0; have h1 := congrFun hc 1
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | simp_all [col_apply, C]
  have hC : C.kRank = 2 := le_antisymm hC_le hC_ge
  have hkr : 2 * 3 + 2 ≤ A.kRank + B.kRank + C.kRank := by omega
  exact ⟨A, B, C, hA, hB, hC, cpRank_eq_of_kruskal A B C hkr,
    PiTensorProduct.isUniqueTensorRankDecomp_of_kruskal hkr⟩

private lemma cpRank_sharpness_tensor_eq_three :
    let C : Matrix (Fin 2) (Fin 3) ℚ :=
      Matrix.of fun i j ↦ if j = 2 then (if i = 1 then 1 else 0) else (if i = 0 then 1 else 0)
    cpRank (∑ a : Fin 3, outerProd (tripleCols (1 : Matrix (Fin 3) (Fin 3) ℚ)
      (1 : Matrix (Fin 3) (Fin 3) ℚ) C a)) = 3 := by
  intro C
  let T := ∑ a : Fin 3, outerProd (tripleCols (1 : Matrix (Fin 3) (Fin 3) ℚ)
    (1 : Matrix (Fin 3) (Fin 3) ℚ) C a)
  refine le_antisymm
    (cpRank_le_of_isCPDecomp ((isCPDecomp_iff_unweighted (by decide)).mpr
      ⟨tripleCols (1 : Matrix (Fin 3) (Fin 3) ℚ) (1 : Matrix (Fin 3) (Fin 3) ℚ) C, rfl⟩)) ?_
  have hunf : (modeUnfold (0 : Fin 3) T).rank = 3 := by
    refine le_antisymm ((modeUnfold (0 : Fin 3) T).rank_le_card_height.trans_eq
      (Fintype.card_fin 3)) ?_
    rw [← finrank_span_range_col]
    let mkCol (a b : ℕ) (ha : a < 3) (hb : b < 2) :
        (x : {j : Fin 3 // j ≠ 0}) → Fin (![3, 3, 2] x.val) :=
      fun ⟨j, hj⟩ ↦ ⟨if j = 1 then a else b, by
        rcases j with ⟨j, hjlt⟩
        match j with
        | 0 => exact absurd rfl hj
        | 1 => exact ha
        | 2 => exact hb
        | _ + 3 => omega⟩
    let cols := ![mkCol 0 0 (by decide) (by decide), mkCol 1 0 (by decide) (by decide),
      mkCol 2 1 (by decide) (by decide)]
    have h1v : ∀ (k : Fin 3) (h : (1 : Fin 3) ≠ 0),
        @Fin.val (![3, 3, 2] 1) (cols k ⟨1, h⟩) = k.val := fun k _ ↦ by
      fin_cases k <;> simp [cols, mkCol]
    have h2v : ∀ (k : Fin 3) (h : (2 : Fin 3) ≠ 0),
        @Fin.val (![3, 3, 2] 2) (cols k ⟨2, h⟩) = if k.val = 2 then 1 else 0 := fun k _ ↦ by
      fin_cases k <;> simp [cols, mkCol]
    have hc : ∀ (i : Fin (![3, 3, 2] 0)) (k : Fin 3),
        (modeUnfold (0 : Fin 3) T).col (cols k) i = if i.val = k.val then 1 else 0 := fun i k ↦ by
      rw [col_apply, modeUnfold_apply]
      have hT_simp : ∀ p, T p =
          outerProd (tripleCols (1 : Matrix (Fin 3) (Fin 3) ℚ)
            (1 : Matrix (Fin 3) (Fin 3) ℚ) C 0) p +
          outerProd (tripleCols (1 : Matrix (Fin 3) (Fin 3) ℚ)
            (1 : Matrix (Fin 3) (Fin 3) ℚ) C 1) p +
          outerProd (tripleCols (1 : Matrix (Fin 3) (Fin 3) ℚ)
            (1 : Matrix (Fin 3) (Fin 3) ℚ) C 2) p :=
        fun p ↦ by simp [T, Fin.sum_univ_three]
      rw [hT_simp]
      have hne2 : (2 : Fin 3) ≠ 0 := by decide
      simp only [outerProd_tripleCols_apply, eq_false hne2, ↓reduceDIte]
      have hone : ∀ x y : Fin 3,
          (1 : Matrix (Fin 3) (Fin 3) ℚ) x y = if x.val = y.val then 1 else 0 :=
        fun x y ↦ by simp [Matrix.one_apply, Fin.ext_iff]
      have hid0 : ∀ (x : Fin (![3, 3, 2] 0)) (y : Fin 3),
          (1 : Matrix (Fin 3) (Fin 3) ℚ) x y = if x.val = y.val then 1 else 0 :=
        fun x y ↦ hone ⟨x.val, x.isLt⟩ y
      have hid1 : ∀ (x : Fin (![3, 3, 2] 1)) (y : Fin 3),
          (1 : Matrix (Fin 3) (Fin 3) ℚ) x y = if x.val = y.val then 1 else 0 :=
        fun x y ↦ hone ⟨x.val, x.isLt⟩ y
      have hC2 : ∀ (x : Fin (![3, 3, 2] 2)) (y : Fin 3),
          C x y = if y.val = 2 then (if x.val = 1 then 1 else 0)
            else (if x.val = 0 then 1 else 0) :=
        fun x y ↦ by
          change (if y = 2 then (if (⟨x.val, x.isLt⟩ : Fin 2) = 1 then 1 else 0)
            else (if (⟨x.val, x.isLt⟩ : Fin 2) = 0 then 1 else 0)) = _
          simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, show ((2 : Fin 3) : ℕ) = 2 from rfl]
      have hv2 : ((2 : Fin 3) : ℕ) = 2 := rfl
      simp only [hid0, hid1, hC2, Fin.val_zero, Fin.val_one, hv2]
      have hiv3 : i.val < 3 := i.isLt
      have hiv : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
      have hkv : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
      rcases hiv with hi | hi | hi <;> rcases hkv with hk | hk | hk <;>
        simp [hi, hk, h1v, h2v]
    have hli : LinearIndependent ℚ (fun k : Fin 3 ↦ (modeUnfold (0 : Fin 3) T).col (cols k)) := by
      rw [Fintype.linearIndependent_iff]; intro g hg k
      have hi := congrFun hg ⟨k.val, k.isLt⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hc] at hi
      have hite : ∀ x : Fin 3, (if k.val = x.val then (1 : ℚ) else 0) = if x = k then 1 else 0 :=
        fun x ↦ if_congr ⟨fun h ↦ (Fin.ext h).symm, fun h ↦ congrArg Fin.val h.symm⟩ rfl rfl
      simp only [hite, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte] at hi
      exact hi
    have hsub : Submodule.span ℚ
        (Set.range (fun k : Fin 3 ↦ (modeUnfold (0 : Fin 3) T).col (cols k))) ≤
        Submodule.span ℚ (Set.range (modeUnfold (0 : Fin 3) T).col) :=
      Submodule.span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨cols k, rfl⟩)
    have hfin := finrank_span_eq_card hli
    rw [Fintype.card_fin] at hfin
    have : FiniteDimensional ℚ
        (Submodule.span ℚ (Set.range (modeUnfold (0 : Fin 3) T).col)) :=
      FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
    exact hfin.symm.trans_le (Submodule.finrank_mono hsub)
  calc 3 = (modeUnfold (0 : Fin 3) T).rank := hunf.symm
    _ ≤ cpRank T := rank_modeUnfold_le_cpRank 0 T

/-- Sharpness witness over `ℚ` at `R = 3`: ordinary matrix ranks satisfy
`A.rank + B.rank + C.rank = 3 + 3 + 2 = 8 = 2 * 3 + 2`, `C` has two equal columns (`C.kRank = 1`),
the tensor has CP rank `3`, and uniqueness fails via an explicit inequivalent decomposition
`(A', B', C')`. -/
theorem exists_kruskal_rank_sharpness_witness_rat :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℚ) (B : Matrix (Fin 3) (Fin 3) ℚ)
      (C : Matrix (Fin 2) (Fin 3) ℚ)
      (A' : Matrix (Fin 3) (Fin 3) ℚ) (B' : Matrix (Fin 3) (Fin 3) ℚ)
      (C' : Matrix (Fin 2) (Fin 3) ℚ),
      A.rank = 3 ∧ B.rank = 3 ∧ C.rank = 2 ∧ C.col 0 = C.col 1 ∧ C.kRank = 1 ∧
      cpRank (∑ a : Fin 3, outerProd (tripleCols A B C a)) = 3 ∧
      (∑ b : Fin 3, outerProd (tripleCols A' B' C' b)) =
        (∑ a : Fin 3, outerProd (tripleCols A B C a)) ∧
      ¬ PiTensorProduct.IsUniqueTensorRankDecomp ℚ
        (fun a : Fin 3 ↦ ⨂ₜ[ℚ] k : Fin 3, tripleCols A B C a k) ∧
      ¬ ∃ (σ : Equiv.Perm (Fin 3)) (α β γ : Fin 3 → ℚ),
        (∀ a, α a * β a * γ a = 1) ∧
        (∀ a, A'.col (σ a) = α a • A.col a) ∧
        (∀ a, B'.col (σ a) = β a • B.col a) ∧
        (∀ a, C'.col (σ a) = γ a • C.col a) := by
  let A : Matrix (Fin 3) (Fin 3) ℚ := 1
  let B : Matrix (Fin 3) (Fin 3) ℚ := 1
  let C : Matrix (Fin 2) (Fin 3) ℚ :=
    Matrix.of fun i j ↦ if j = 2 then (if i = 1 then 1 else 0) else (if i = 0 then 1 else 0)
  let A' : Matrix (Fin 3) (Fin 3) ℚ :=
    Matrix.of fun i j ↦ if j = 0 then (if i = 2 then 0 else 1)
      else if j = 1 then (if i = 1 then 1 else 0) else (if i = 2 then 1 else 0)
  let B' : Matrix (Fin 3) (Fin 3) ℚ :=
    Matrix.of fun i j ↦ if j = 0 then (if i = 0 then 1 else 0)
      else if j = 1 then (if i = 0 then -1 else if i = 1 then 1 else 0)
      else (if i = 2 then 1 else 0)
  let C' : Matrix (Fin 2) (Fin 3) ℚ := C
  have hAr : A.rank = 3 := by simp [A]
  have hBr : B.rank = 3 := by simp [B]
  have hC01 : C.col 0 = C.col 1 := by ext i; fin_cases i <;> simp [C]
  have hCr : C.rank = 2 := by
    refine le_antisymm (by simpa using C.rank_le_card_height) ?_
    rw [← finrank_span_range_col]
    let e : Fin 2 → Fin 3 := ![0, 2]
    have hli : LinearIndependent ℚ (C.col ∘ e) := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have h0 := congrFun hg 0; have h1 := congrFun hg 1
      simp only [Fin.sum_univ_two, Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        col_apply, Pi.zero_apply, e, Matrix.cons_val_zero, Matrix.cons_val_one, C, of_apply]
        at h0 h1
      norm_num at h0 h1; intro k; fin_cases k <;> simp [h0, h1]
    have hsub : Submodule.span ℚ (Set.range (C.col ∘ e)) ≤
        Submodule.span ℚ (Set.range C.col) :=
      Submodule.span_mono (Set.range_comp_subset_range _ _)
    have hfin := finrank_span_eq_card hli
    rw [Fintype.card_fin] at hfin
    have : FiniteDimensional ℚ (Submodule.span ℚ (Set.range C.col)) :=
      FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
    exact hfin.symm.trans_le (Submodule.finrank_mono hsub)
  have hCk : C.kRank = 1 := by
    refine le_antisymm (Nat.le_of_not_lt fun hgt ↦ ?_) ?_
    · have h2 := (two_le_kRank_iff (by simp) (A := C)).mp hgt
      exact h2.2 0 1 (by decide) (hC01 ▸ Submodule.mem_span_singleton_self _)
    · rw [one_le_kRank_iff]; intro j h0; fin_cases j
      · have := congrFun h0 0; simp [C] at this
      · have := congrFun h0 0; simp [C] at this
      · have := congrFun h0 1; simp [C] at this
  let T : ((k : Fin 3) → Fin (![3, 3, 2] k)) → ℚ :=
    ∑ a : Fin 3, outerProd (tripleCols A B C a)
  have hcp : cpRank T = 3 := cpRank_sharpness_tensor_eq_three
  have heq : (∑ b : Fin 3, outerProd (tripleCols A' B' C' b)) = T := by
    ext p
    dsimp only [T]
    simp only [Finset.sum_apply, outerProd_tripleCols_apply, Fin.sum_univ_three]
    have hp0 : p 0 = (0 : Fin 3) ∨ p 0 = (1 : Fin 3) ∨ p 0 = (2 : Fin 3) := by
      rcases p 0 with ⟨k, hk⟩; change k < 3 at hk
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> simp
    have hp1 : p 1 = (0 : Fin 3) ∨ p 1 = (1 : Fin 3) ∨ p 1 = (2 : Fin 3) := by
      rcases p 1 with ⟨k, hk⟩; change k < 3 at hk
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> simp
    have hp2 : p 2 = (0 : Fin 2) ∨ p 2 = (1 : Fin 2) := by
      rcases p 2 with ⟨k, hk⟩; change k < 2 at hk
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp
    rcases hp0 with h0 | h0 | h0 <;> rcases hp1 with h1 | h1 | h1 <;> rcases hp2 with h2 | h2 <;>
      norm_num [A, B, C, A', B', C', h0, h1, h2]
  have hnot_equiv : ¬ ∃ (σ : Equiv.Perm (Fin 3)) (α β γ : Fin 3 → ℚ),
      (∀ a, α a * β a * γ a = 1) ∧
      (∀ a, A'.col (σ a) = α a • A.col a) ∧
      (∀ a, B'.col (σ a) = β a • B.col a) ∧
      (∀ a, C'.col (σ a) = γ a • C.col a) := by
    rintro ⟨σ, α, β, γ, _, hAeq, _, _⟩
    have h0 := hAeq (σ.symm 0)
    rw [σ.apply_symm_apply] at h0
    have e0 := congrFun h0 0; have e1 := congrFun h0 1
    simp only [col_apply, Pi.smul_apply, smul_eq_mul, A', A, of_apply, Matrix.one_apply] at e0 e1
    have hcases : σ.symm 0 = 0 ∨ σ.symm 0 = 1 ∨ σ.symm 0 = 2 := by omega
    rcases hcases with hs | hs | hs <;> rw [hs] at e0 e1
    · norm_num at e1
    · norm_num at e0
    · norm_num at e0
  have hnot_uniq : ¬ PiTensorProduct.IsUniqueTensorRankDecomp ℚ
      (fun a : Fin 3 ↦ ⨂ₜ[ℚ] k : Fin 3, tripleCols A B C a k) := by
    intro huniq
    have hy' : ∀ b : Fin 3,
        (⨂ₜ[ℚ] k : Fin 3, tripleCols A' B' C' b k) ∈
          PiTensorProduct.puncturedSegreCone ℚ (fun k : Fin 3 ↦ Fin (![3, 3, 2] k) → ℚ) := by
      intro b; refine ⟨tripleCols A' B' C' b, fun k hk ↦ ?_, rfl⟩
      rcases k with ⟨k, hklt⟩
      match k with
      | 0 =>
        change A'.col b = 0 at hk
        fin_cases b
        · exact (one_ne_zero : (1 : ℚ) ≠ 0) (by simpa [A'] using congrFun hk 0)
        · exact (one_ne_zero : (1 : ℚ) ≠ 0) (by simpa [A'] using congrFun hk 1)
        · exact (one_ne_zero : (1 : ℚ) ≠ 0) (by simpa [A'] using congrFun hk 2)
      | 1 =>
        change B'.col b = 0 at hk
        fin_cases b
        · exact (one_ne_zero : (1 : ℚ) ≠ 0) (by simpa [B'] using congrFun hk 0)
        · exact (one_ne_zero : (1 : ℚ) ≠ 0) (by simpa [B'] using congrFun hk 1)
        · exact (one_ne_zero : (1 : ℚ) ≠ 0) (by simpa [B'] using congrFun hk 2)
      | 2 =>
        change C'.col b = 0 at hk
        fin_cases b
        · exact (one_ne_zero : (1 : ℚ) ≠ 0) (by simpa [C', C] using congrFun hk 0)
        · exact (one_ne_zero : (1 : ℚ) ≠ 0) (by simpa [C', C] using congrFun hk 0)
        · exact (one_ne_zero : (1 : ℚ) ≠ 0) (by simpa [C', C] using congrFun hk 1)
      | _ + 3 => omega
    have hsum' : ∑ b : Fin 3, (⨂ₜ[ℚ] k : Fin 3, tripleCols A' B' C' b k) =
        ∑ a : Fin 3, (⨂ₜ[ℚ] k : Fin 3, tripleCols A B C a k) := by
      apply (PiTensorProduct.piFunEquiv (R := ℚ) (fun k : Fin 3 ↦ Fin (![3, 3, 2] k))).injective
      simp only [map_sum, PiTensorProduct.piFunEquiv_tprod_eq_coordSegreMap,
        ← outerProd_eq_coordSegreMap]
      exact heq
    obtain ⟨σ, hσ⟩ := huniq.2 3 (fun b ↦ ⨂ₜ[ℚ] k : Fin 3, tripleCols A' B' C' b k)
      (by simp) hy' hsum'
    have hA_nz : ∀ a : Fin 3, tripleCols A B C a ∈
        PiTensorProduct.NonzeroFactors (fun k : Fin 3 ↦ Fin (![3, 3, 2] k) → ℚ) := by
      intro a k hk; rcases k with ⟨k, hklt⟩
      match k with
      | 0 =>
        change A.col a = 0 at hk
        exact (one_ne_zero : (1 : ℚ) ≠ 0) (by simpa [A] using congrFun hk a)
      | 1 =>
        change B.col a = 0 at hk
        exact (one_ne_zero : (1 : ℚ) ≠ 0) (by simpa [B] using congrFun hk a)
      | 2 =>
        change C.col a = 0 at hk
        fin_cases a
        · exact (one_ne_zero : (1 : ℚ) ≠ 0) (by simpa [C] using congrFun hk 0)
        · exact (one_ne_zero : (1 : ℚ) ≠ 0) (by simpa [C] using congrFun hk 0)
        · exact (one_ne_zero : (1 : ℚ) ≠ 0) (by simpa [C] using congrFun hk 1)
      | _ + 3 => omega
    have h0 := hσ 0
    obtain ⟨μ, _, hμ_eq⟩ :=
      ((PiTensorProduct.tprod_eq_tprod_iff_segreScaleEquiv (hA_nz (σ 0))).mp h0.symm).symm
    have hAeq0 := hμ_eq 0
    change A'.col 0 = μ 0 • A.col (σ 0) at hAeq0
    have hA0 := congrFun hAeq0 0
    have hA1 := congrFun hAeq0 1
    simp only [col_apply, Pi.smul_apply, smul_eq_mul, A', A, of_apply, Matrix.one_apply] at hA0 hA1
    have hcases : σ 0 = 0 ∨ σ 0 = 1 ∨ σ 0 = 2 := by omega
    rcases hcases with hs | hs | hs <;> rw [hs] at hA0 hA1
    · norm_num at hA1
    · norm_num at hA0
    · norm_num at hA0
  exact ⟨A, B, C, A', B', C', hAr, hBr, hCr, hC01, hCk, hcp, heq, hnot_uniq, hnot_equiv⟩

end Witnesses

end Matrix
