module

public import PaperLib.LinearAlgebra.Alternating.Wedge
public import TauCeti.LinearAlgebra.ExteriorPower.Decomposable

import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Characteristic-free unshuffle comultiplication and multi-row Laplace determinant duality

For a module `M` over an arbitrary commutative ring `R` and nonnegative integers `p, q : ℕ`, this
module constructs the characteristic-free `(p, q)`-unshuffle coproduct
`exteriorPower.coprod R M p q : ⋀[R]^(p + q) M →ₗ[R] ⋀[R]^p M ⊗[R] ⋀[R]^q M` by descending the
paired wedge product of `exteriorPower.ιMulti R p` and `exteriorPower.ιMulti R q` along
`TensorProduct.mk R (⋀[R]^p M) (⋀[R]^q M)` via `exteriorPower.alternatingMapLinearEquiv`, requiring
no factorial invertibility in `R`.

Evaluating `exteriorPower.coprod` on a pure wedge `v₀ ∧ ⋯ ∧ v_{p+q-1}` sums over `p`-element index
subsets `s : Set.powersetCard (Fin (p + q)) p` weighted by the `(p, q)`-unshuffle permutation sign
`Set.powersetCard.sign s`. We establish functoriality, left and right counitality in degree `0`,
Koszul graded cocommutativity with sign `(-1)^(p * q)`, coassociativity across three blocks, the
binomial wedge resynthesis law `(p + q).choose p • id`, non-vacuity and non-cocommutativity
witnesses on `ℤ × ℤ`, adjointness between exterior multiplication on `M*` and `coprod` on `M`
under the tensor-product determinant pairing `exteriorPower.pairingDualTensor`, the general
`(p, q)`-block column and row Laplace determinant expansions over any commutative ring, and the
coproduct realization of higher interior contraction `exteriorPower.contract` on reflexive modules.

## Main declarations

* `exteriorPower.coprod`, `exteriorPower.coprod_def`, `exteriorPower.coprod_comp_ιMulti`,
  `exteriorPower.coprod_ιMulti`: characteristic-free `(p, q)`-unshuffle comultiplication on
  exterior powers and its explicit subset-unshuffle formula on pure wedges.
* `exteriorPower.map_tensor_coprod`, `exteriorPower.map_tensor_coprod_apply`: functoriality of
  `exteriorPower.coprod` along `R`-linear maps.
* `exteriorPower.lid_map_zeroEquiv_coprod`, `exteriorPower.lid_map_zeroEquiv_coprod_apply`,
  `exteriorPower.rid_map_zeroEquiv_coprod`, `exteriorPower.rid_map_zeroEquiv_coprod_apply`: left
  and right counitality under `exteriorPower.zeroEquiv`.
* `exteriorPower.comm_coprod`, `exteriorPower.comm_coprod_apply`: Koszul graded cocommutativity
  with sign `(-1 : ℤ) ^ (p * q)`.
* `exteriorPower.assoc_coprod`, `exteriorPower.assoc_coprod_apply`: coassociativity of iterated
  unshuffle comultiplications.
* `exteriorPower.lift_wedge_coprod`, `exteriorPower.lift_wedge_coprod_apply`: binomial
  wedge-coproduct composition `TensorProduct.lift (wedge R M p q) ∘ₗ coprod R M p q =
  (p + q).choose p • LinearMap.id`.
* `exteriorPower.coprod_int_prod_ne_zero`, `exteriorPower.comm_coprod_int_prod_ne`: non-vacuity and
  non-cocommutativity witnesses on `ℤ × ℤ`.
* `exteriorPower.pairingDualTensor`, `exteriorPower.pairingDualTensor_def`,
  `exteriorPower.pairingDualTensor_tmul_tmul`,
  `exteriorPower.pairingDual_wedge_eq_pairingDualTensor_coprod`: tensor-product determinant pairing
  and wedge–coproduct adjointness.
* `Matrix.det_eq_sum_powersetCard_columns`, `Matrix.det_eq_sum_powersetCard_rows`: general
  `(p, q)`-block column and row Laplace determinant expansions over arbitrary commutative rings.
* `exteriorPower.contract_eq_coprod`: realization of `exteriorPower.contract` on reflexive modules
  via `exteriorPower.coprod R M p 1`.
-/

@[expose] public section

open scoped TensorProduct
open Equiv

namespace exteriorPower

/-! ### Private combinatorial infrastructure on subset unshuffles and shuffle cosets -/

section Combinatorics

private theorem disjoint_compl_powersetCard {p q : ℕ}
    (s : Set.powersetCard (Fin (p + q)) p) :
    Disjoint s.val
      (Set.powersetCard.compl (m := q) (by simp [Nat.add_comm]) s).val :=
  (Set.powersetCard.disjoint_iff_eq_compl (m := p) (by simp)).2
    ((Set.powersetCard.compl (m := q) (by simp [Nat.add_comm])).symm_apply_apply s).symm

private noncomputable def unshufflePerm {p q : ℕ} (s : Set.powersetCard (Fin (p + q)) p) :
    Perm (Fin p ⊕ Fin q) :=
  finSumFinEquiv.symm.permCongr
    (Set.powersetCard.permOfDisjoint (disjoint_compl_powersetCard s))

private theorem finSumFinEquiv_unshufflePerm_apply {p q : ℕ}
    (s : Set.powersetCard (Fin (p + q)) p) (x : Fin p ⊕ Fin q) :
    finSumFinEquiv (unshufflePerm s x) =
      Sum.elim (Set.powersetCard.ofFinEmbEquiv.symm s)
        (Set.powersetCard.ofFinEmbEquiv.symm
          (Set.powersetCard.compl (by simp [Nat.add_comm]) s)) x := by
  let t : Set.powersetCard (Fin (p + q)) q :=
    Set.powersetCard.compl (by simp [Nat.add_comm]) s
  have hst : Disjoint s.val t.val := disjoint_compl_powersetCard s
  have hu := Set.powersetCard.orderEmbOfFin_permOfDisjoint s t hst (finSumFinEquiv x)
  have hid : ⇑((Set.powersetCard.disjUnion hst).val.orderEmbOfFin
      (Set.powersetCard.disjUnion hst).prop) = id := by
    refine (Finset.orderEmbOfFin_unique (Set.powersetCard.disjUnion hst).prop
      (fun k ↦ ?_) strictMono_id).symm
    have hcard : (Set.powersetCard.disjUnion hst).val.card = Fintype.card (Fin (p + q)) := by
      rw [(Set.powersetCard.disjUnion hst).prop, Fintype.card_fin]
    rw [Finset.eq_univ_of_card _ hcard]
    exact Finset.mem_univ k
  rw [hid, id_eq, finSumFinEquiv.symm_apply_apply,
    ← Set.powersetCard.ofFinEmbEquiv_symm_apply s,
    ← Set.powersetCard.ofFinEmbEquiv_symm_apply t] at hu
  simpa only [unshufflePerm, Equiv.permCongr_apply, Equiv.symm_symm,
    finSumFinEquiv.apply_symm_apply] using hu

private theorem sign_unshufflePerm {p q : ℕ} (s : Set.powersetCard (Fin (p + q)) p) :
    Perm.sign (unshufflePerm s) = Set.powersetCard.sign s := by
  rw [Set.powersetCard.sign_eq_permOfDisjoint_sign
    (by simp) s (Set.powersetCard.compl (m := q) (by simp [Nat.add_comm]) s)
    (disjoint_compl_powersetCard s), unshufflePerm]
  exact Perm.sign_permCongr _ _

private noncomputable def powersetCardOfPerm {p q : ℕ} (σ : Perm (Fin p ⊕ Fin q)) :
    Set.powersetCard (Fin (p + q)) p :=
  Set.powersetCard.ofFinEmb p (Fin (p + q))
    ⟨fun i ↦ finSumFinEquiv (σ (.inl i)),
      fun _ _ h ↦ Sum.inl_injective (σ.injective (finSumFinEquiv.injective h))⟩

private theorem mem_powersetCardOfPerm {p q : ℕ} (σ : Perm (Fin p ⊕ Fin q)) (x : Fin (p + q)) :
    x ∈ powersetCardOfPerm σ ↔ ∃ i : Fin p, finSumFinEquiv (σ (.inl i)) = x := by
  simp only [powersetCardOfPerm, Set.powersetCard.mem_ofFinEmb_iff_mem_range, Set.mem_range]
  rfl

private noncomputable def powersetCardEquivModSumCongr (p q : ℕ) :
    Set.powersetCard (Fin (p + q)) p ≃ Perm.ModSumCongr (Fin p) (Fin q) where
  toFun s := Quotient.mk'' (unshufflePerm s)
  invFun q₀ := Quotient.liftOn' q₀ powersetCardOfPerm fun σ₁ σ₂ hrel ↦ by
    rw [QuotientGroup.leftRel_apply] at hrel
    obtain ⟨⟨sl, sr⟩, h⟩ := hrel
    replace h := inv_mul_eq_iff_eq_mul.mp h.symm
    ext x
    simp only [Set.powersetCard.mem_coe_iff, mem_powersetCardOfPerm]
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨sl⁻¹ i, ?_⟩, fun ⟨i, hi⟩ ↦ ⟨sl i, ?_⟩⟩
    · rw [h]; simpa [Perm.mul_apply, Perm.sumCongrHom_apply] using hi
    · rw [h] at hi; simpa [Perm.mul_apply, Perm.sumCongrHom_apply] using hi
  left_inv s := by
    ext x
    simp only [Quotient.liftOn'_mk'', Set.powersetCard.mem_coe_iff, mem_powersetCardOfPerm,
      finSumFinEquiv_unshufflePerm_apply, Sum.elim_inl,
      ← Set.mem_range, Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem]
  right_inv q₀ := by
    induction q₀ using Quotient.inductionOn with | h σ =>
    apply Quotient.sound'
    rw [QuotientGroup.leftRel_apply]
    let s : Set.powersetCard (Fin (p + q)) p := powersetCardOfPerm σ
    let t : Set.powersetCard (Fin (p + q)) q :=
      Set.powersetCard.compl (m := q) (by simp [Nat.add_comm]) s
    have hmem_s (i : Fin p) : finSumFinEquiv (σ (.inl i)) ∈ s :=
      (mem_powersetCardOfPerm σ _).2 ⟨i, rfl⟩
    have hmem_t (j : Fin q) : finSumFinEquiv (σ (.inr j)) ∈ t := by
      rw [Set.powersetCard.mem_compl, mem_powersetCardOfPerm, not_exists]
      intro i h
      exact Sum.inl_ne_inr (σ.injective (finSumFinEquiv.injective h))
    let f_l : Fin p → Fin p := fun i ↦
      (Set.powersetCard.orderIsoOfFin s).symm ⟨finSumFinEquiv (σ (.inl i)), hmem_s i⟩
    have hf_l : Function.Injective f_l := fun i₁ i₂ h ↦ by
      have h' := congrArg Subtype.val ((Set.powersetCard.orderIsoOfFin s).symm.injective h)
      exact Sum.inl_injective (σ.injective (finSumFinEquiv.injective h'))
    let sl : Perm (Fin p) := Equiv.ofBijective f_l (Finite.injective_iff_bijective.mp hf_l)
    let f_r : Fin q → Fin q := fun j ↦
      (Set.powersetCard.orderIsoOfFin t).symm ⟨finSumFinEquiv (σ (.inr j)), hmem_t j⟩
    have hf_r : Function.Injective f_r := fun j₁ j₂ h ↦ by
      have h' := congrArg Subtype.val ((Set.powersetCard.orderIsoOfFin t).symm.injective h)
      exact Sum.inr_injective (σ.injective (finSumFinEquiv.injective h'))
    let sr : Perm (Fin q) := Equiv.ofBijective f_r (Finite.injective_iff_bijective.mp hf_r)
    refine ⟨(sl, sr), ?_⟩
    symm
    rw [inv_mul_eq_iff_eq_mul]
    ext (i | j)
    · apply finSumFinEquiv.injective
      simp only [Quotient.liftOn'_mk'', Perm.mul_apply, Perm.sumCongrHom_apply,
        Perm.sumCongr_apply, Sum.map_inl, finSumFinEquiv_unshufflePerm_apply, Sum.elim_inl]
      change finSumFinEquiv (σ (.inl i)) =
        (Set.powersetCard.orderIsoOfFin s (f_l i)).val
      simp [f_l]
    · apply finSumFinEquiv.injective
      simp only [Quotient.liftOn'_mk'', Perm.mul_apply, Perm.sumCongrHom_apply,
        Perm.sumCongr_apply, Sum.map_inr, finSumFinEquiv_unshufflePerm_apply, Sum.elim_inr]
      change finSumFinEquiv (σ (.inr j)) =
        (Set.powersetCard.orderIsoOfFin t (f_r j)).val
      simp [f_r]

private noncomputable def unshuffleProdPerm {p q : ℕ}
    (x : (Set.powersetCard (Fin (p + q)) p × Perm (Fin p)) × Perm (Fin q)) :
    Perm (Fin (p + q)) :=
  finSumFinEquiv.permCongr (unshufflePerm x.1.1 * Perm.sumCongr x.1.2 x.2)

private theorem unshuffleProdPerm_bijective (p q : ℕ) :
    Function.Bijective (unshuffleProdPerm (p := p) (q := q)) := by
  have hinj : Function.Injective (unshuffleProdPerm (p := p) (q := q)) := by
    rintro ⟨⟨s₁, τ₁⟩, ρ₁⟩ ⟨⟨s₂, τ₂⟩, ρ₂⟩ h
    replace h := finSumFinEquiv.permCongr.injective h
    have hmul : unshufflePerm s₁ * (Perm.sumCongrHom (Fin p) (Fin q)) (τ₁, ρ₁) =
        unshufflePerm s₂ * (Perm.sumCongrHom (Fin p) (Fin q)) (τ₂, ρ₂) := h
    have hcoset : powersetCardEquivModSumCongr p q s₁ = powersetCardEquivModSumCongr p q s₂ := by
      apply Quotient.sound'
      rw [QuotientGroup.leftRel_apply]
      refine ⟨(τ₁, ρ₁) * (τ₂, ρ₂)⁻¹, ?_⟩
      rw [map_mul, map_inv]
      symm
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hmul, mul_assoc, mul_inv_cancel, mul_one]
    obtain rfl : s₁ = s₂ := (powersetCardEquivModSumCongr p q).injective hcoset
    have h' := Perm.sumCongrHom_injective (mul_left_cancel hmul)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    rfl
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨hinj, ?_⟩
  have hcard : Fintype.card (Set.powersetCard (Fin (p + q)) p) = (p + q).choose p := by
    rw [← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  rw [Fintype.card_prod, Fintype.card_prod, hcard, Fintype.card_perm, Fintype.card_perm,
    Fintype.card_perm, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  calc
    (p + q).choose p * p.factorial * q.factorial
      = (q + p).choose p * q.factorial * p.factorial := by rw [Nat.add_comm p q]; ring
    _ = (q + p).factorial := Nat.add_choose_mul_factorial_mul_factorial q p
    _ = (p + q).factorial := by rw [Nat.add_comm q p]

end Combinatorics

/-! ### Characteristic-free unshuffle comultiplication on exterior powers -/

section Defs

/-- The characteristic-free `(p, q)`-unshuffle comultiplication
`Δ_{p, q} : ⋀[R]^(p + q) M →ₗ[R] ⋀[R]^p M ⊗[R] ⋀[R]^q M`, constructed by descending the paired
wedge product of `exteriorPower.ιMulti R p` and `exteriorPower.ιMulti R q` along
`TensorProduct.mk R (⋀[R]^p M) (⋀[R]^q M)` via `exteriorPower.alternatingMapLinearEquiv`. -/
noncomputable def coprod (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] (p q : ℕ) :
    ⋀[R]^(p + q) M →ₗ[R] ⋀[R]^p M ⊗[R] ⋀[R]^q M :=
  alternatingMapLinearEquiv
    (AlternatingMap.pairedWedge (N₃ := ⋀[R]^p M ⊗[R] ⋀[R]^q M)
      (TensorProduct.mk R (⋀[R]^p M) (⋀[R]^q M)) (ιMulti R p) (ιMulti R q))

/-- Unfolding characterization of `exteriorPower.coprod` in terms of
`exteriorPower.alternatingMapLinearEquiv` and `AlternatingMap.pairedWedge`. -/
theorem coprod_def (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] (p q : ℕ) :
    coprod R M p q =
      alternatingMapLinearEquiv
        (AlternatingMap.pairedWedge (N₃ := ⋀[R]^p M ⊗[R] ⋀[R]^q M)
          (TensorProduct.mk R (⋀[R]^p M) (⋀[R]^q M)) (ιMulti R p) (ιMulti R q)) :=
  (rfl)

end Defs

section CoalgebraLaws

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Precomposing `exteriorPower.coprod R M p q` with `exteriorPower.ιMulti R (p + q)` recovers the
defining paired wedge product of `ιMulti R p` and `ιMulti R q`. -/
@[simp]
theorem coprod_comp_ιMulti (p q : ℕ) :
    (coprod R M p q).compAlternatingMap (ιMulti R (p + q)) =
      AlternatingMap.pairedWedge (N₃ := ⋀[R]^p M ⊗[R] ⋀[R]^q M)
        (TensorProduct.mk R (⋀[R]^p M) (⋀[R]^q M)) (ιMulti R p) (ιMulti R q) := by
  ext v
  simp only [LinearMap.compAlternatingMap_apply, coprod_def, alternatingMapLinearEquiv_apply_ιMulti]

/-- Explicit subset-unshuffle evaluation of `exteriorPower.coprod` on a pure wedge
`ιMulti R (p + q) v`, summing over `s : Set.powersetCard (Fin (p + q)) p` weighted by the shuffle
sign `Set.powersetCard.sign s`. -/
@[simp, grind =]
theorem coprod_ιMulti (p q : ℕ) (v : Fin (p + q) → M) :
    coprod R M p q (ιMulti R (p + q) v) =
      ∑ s : Set.powersetCard (Fin (p + q)) p,
        Set.powersetCard.sign s •
          (ιMulti R p (v ∘ Set.powersetCard.ofFinEmbEquiv.symm s) ⊗ₜ[R]
            ιMulti R q (v ∘ Set.powersetCard.ofFinEmbEquiv.symm
              (Set.powersetCard.compl (by simp [Nat.add_comm]) s))) := by
  have hlift : TensorProduct.lift (TensorProduct.mk R ↥(⋀[R]^p M) ↥(⋀[R]^q M)) = LinearMap.id :=
    TensorProduct.ext' fun _ _ ↦ rfl
  rw [coprod_def, alternatingMapLinearEquiv_apply_ιMulti, AlternatingMap.pairedWedge_def,
    hlift, LinearMap.compAlternatingMap_apply, LinearMap.id_apply,
    AlternatingMap.domDomCongr_apply, AlternatingMap.domCoprod_apply, sum_apply,
    ← (powersetCardEquivModSumCongr p q).sum_comp]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  change AlternatingMap.domCoprod.summand (ιMulti R p) (ιMulti R q)
      (Quotient.mk'' (unshufflePerm s)) (v ∘ finSumFinEquiv) = _
  rw [AlternatingMap.domCoprod.summand_mk'', sign_unshufflePerm]
  simp only [smul_apply, MultilinearMap.domDomCongr_apply,
    MultilinearMap.domCoprod_apply, AlternatingMap.coe_multilinearMap]
  have hl : (fun i : Fin p ↦ (v ∘ finSumFinEquiv) (unshufflePerm s (.inl i))) =
      v ∘ Set.powersetCard.ofFinEmbEquiv.symm s := by
    ext i; simp [Function.comp_apply, finSumFinEquiv_unshufflePerm_apply]
  have hr : (fun j : Fin q ↦ (v ∘ finSumFinEquiv) (unshufflePerm s (.inr j))) =
      v ∘ Set.powersetCard.ofFinEmbEquiv.symm
        (Set.powersetCard.compl (by simp [Nat.add_comm]) s) := by
    ext j; simp [Function.comp_apply, finSumFinEquiv_unshufflePerm_apply]
  rw [hl, hr]

/-- **Naturality of unshuffle comultiplication.** For every `R`-linear map `f : M →ₗ[R] N`,
`coprod` intertwines `exteriorPower.map (p + q) f` with
`TensorProduct.map (exteriorPower.map p f) (exteriorPower.map q f)`. -/
theorem map_tensor_coprod (p q : ℕ) (f : M →ₗ[R] N) :
    TensorProduct.map (map p f) (map q f) ∘ₗ coprod R M p q =
      coprod R N p q ∘ₗ map (p + q) f := by
  refine LinearMap.ext_on (ιMulti_span R (p + q) M) ?_
  rintro _ ⟨v, rfl⟩
  simp only [LinearMap.comp_apply, coprod_def, alternatingMapLinearEquiv_apply_ιMulti,
    map_apply_ιMulti]
  have hint := AlternatingMap.compAlternatingMap_pairedWedge
    (N₃ := ⋀[R]^p M ⊗[R] ⋀[R]^q M) (G₃ := ⋀[R]^p N ⊗[R] ⋀[R]^q N)
    (TensorProduct.mk R (⋀[R]^p M) (⋀[R]^q M))
    (TensorProduct.mk R (⋀[R]^p N) (⋀[R]^q N))
    (map p f) (map q f) (TensorProduct.map (map p f) (map q f))
    (fun _ _ ↦ rfl) (ιMulti R p) (ιMulti R q)
  have hcomp := AlternatingMap.pairedWedge_compLinearMap
    (N₃ := ⋀[R]^p N ⊗[R] ⋀[R]^q N)
    (TensorProduct.mk R (⋀[R]^p N) (⋀[R]^q N)) (ιMulti R p) (ιMulti R q) f
  rw [map_comp_ιMulti, map_comp_ιMulti] at hint
  exact DFunLike.congr_fun (hint.trans hcomp.symm) v

/-- Pointwise naturality of `exteriorPower.coprod`: for any `R`-linear map `f : M →ₗ[R] N` and
`θ : ⋀[R]^(p + q) M`, applying `TensorProduct.map (map p f) (map q f)` after `coprod R M p q`
equals `coprod R N p q (map (p + q) f θ)`. -/
@[simp]
theorem map_tensor_coprod_apply (p q : ℕ) (f : M →ₗ[R] N) (θ : ⋀[R]^(p + q) M) :
    TensorProduct.map (map p f) (map q f) (coprod R M p q θ) =
      coprod R N p q (map (p + q) f θ) :=
  LinearMap.congr_fun (map_tensor_coprod p q f) θ

/-- **Left counitality of unshuffle comultiplication.** Applying `exteriorPower.zeroEquiv` to the
left tensor factor of `coprod R M 0 n` recovers the canonical degree transport `0 + n = n`. -/
theorem lid_map_zeroEquiv_coprod (n : ℕ) :
    (TensorProduct.lid R (⋀[R]^n M)).toLinearMap ∘ₗ
        TensorProduct.map (zeroEquiv R M).toLinearMap LinearMap.id ∘ₗ coprod R M 0 n =
      (LinearEquiv.ofEq _ _ (congrArg (⋀[R]^· M) (Nat.zero_add n))).toLinearMap := by
  refine LinearMap.ext_on (ιMulti_span R (0 + n) M) ?_
  rintro _ ⟨v, rfl⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [ofEq_ιMulti (Nat.zero_add n), coprod_def, alternatingMapLinearEquiv_apply_ιMulti,
    AlternatingMap.pairedWedge_zero_deg_left_apply, TensorProduct.mk_apply,
    TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, LinearMap.id_apply, zeroEquiv_ιMulti,
    TensorProduct.lid_tmul, one_smul]
  congr 1
  funext i
  simp

/-- Pointwise left counitality of `exteriorPower.coprod`: evaluating `TensorProduct.lid` after
mapping the left factor of `coprod R M 0 n θ` by `exteriorPower.zeroEquiv` yields the degree
transport of `θ` along `0 + n = n`. -/
@[simp]
theorem lid_map_zeroEquiv_coprod_apply (n : ℕ) (θ : ⋀[R]^(0 + n) M) :
    TensorProduct.lid R (⋀[R]^n M)
        (TensorProduct.map (zeroEquiv R M).toLinearMap LinearMap.id (coprod R M 0 n θ)) =
      LinearEquiv.ofEq _ _ (congrArg (⋀[R]^· M) (Nat.zero_add n)) θ :=
  LinearMap.congr_fun (lid_map_zeroEquiv_coprod n) θ

/-- **Right counitality of unshuffle comultiplication.** Applying `exteriorPower.zeroEquiv` to the
right tensor factor of `coprod R M n 0` recovers the canonical degree transport `n + 0 = n`. -/
theorem rid_map_zeroEquiv_coprod (n : ℕ) :
    (TensorProduct.rid R (⋀[R]^n M)).toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id (zeroEquiv R M).toLinearMap ∘ₗ coprod R M n 0 =
      (LinearEquiv.ofEq _ _ (congrArg (⋀[R]^· M) (Nat.add_zero n))).toLinearMap := by
  refine LinearMap.ext_on (ιMulti_span R (n + 0) M) ?_
  rintro _ ⟨v, rfl⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, coprod_def,
    alternatingMapLinearEquiv_apply_ιMulti, AlternatingMap.pairedWedge_zero_deg_right_apply,
    TensorProduct.mk_apply, TensorProduct.map_tmul, LinearMap.id_apply, zeroEquiv_ιMulti,
    TensorProduct.rid_tmul, one_smul]
  rfl

/-- Pointwise right counitality of `exteriorPower.coprod`: evaluating `TensorProduct.rid` after
mapping the right factor of `coprod R M n 0 θ` by `exteriorPower.zeroEquiv` yields the degree
transport of `θ` along `n + 0 = n`. -/
@[simp]
theorem rid_map_zeroEquiv_coprod_apply (n : ℕ) (θ : ⋀[R]^(n + 0) M) :
    TensorProduct.rid R (⋀[R]^n M)
        (TensorProduct.map LinearMap.id (zeroEquiv R M).toLinearMap (coprod R M n 0 θ)) =
      LinearEquiv.ofEq _ _ (congrArg (⋀[R]^· M) (Nat.add_zero n)) θ :=
  LinearMap.congr_fun (rid_map_zeroEquiv_coprod n) θ

/-- **Koszul graded cocommutativity.** Swapping the tensor factors after `coprod R M p q` equals
`(-1 : ℤ) ^ (p * q)` times `coprod R M q p` transported along `p + q = q + p`. -/
theorem comm_coprod (p q : ℕ) :
    (TensorProduct.comm R (⋀[R]^p M) (⋀[R]^q M)).toLinearMap ∘ₗ coprod R M p q =
      (-1 : ℤ) ^ (p * q) •
        (coprod R M q p ∘ₗ
          (LinearEquiv.ofEq _ _ (congrArg (⋀[R]^· M) (Nat.add_comm p q))).toLinearMap) := by
  refine LinearMap.ext_on (ιMulti_span R (p + q) M) ?_
  rintro _ ⟨v, rfl⟩
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap]
  rw [ofEq_ιMulti (Nat.add_comm p q), coprod_def, coprod_def,
    alternatingMapLinearEquiv_apply_ιMulti, alternatingMapLinearEquiv_apply_ιMulti]
  have hint := AlternatingMap.compAlternatingMap_pairedWedge
    (N₃ := ⋀[R]^p M ⊗[R] ⋀[R]^q M) (G₃ := ⋀[R]^q M ⊗[R] ⋀[R]^p M)
    (TensorProduct.mk R (⋀[R]^p M) (⋀[R]^q M))
    (TensorProduct.mk R (⋀[R]^q M) (⋀[R]^p M)).flip
    LinearMap.id LinearMap.id
    (TensorProduct.comm R (⋀[R]^p M) (⋀[R]^q M)).toLinearMap
    (fun _ _ ↦ rfl) (ιMulti R p) (ιMulti R q)
  have hflip := AlternatingMap.pairedWedge_flip_apply
    (N₃ := ⋀[R]^q M ⊗[R] ⋀[R]^p M)
    (TensorProduct.mk R (⋀[R]^q M) (⋀[R]^p M)) (ιMulti R q) (ιMulti R p)
    (v ∘ Fin.cast (Nat.add_comm p q).symm)
  have hev := DFunLike.congr_fun hint v
  simp only [LinearMap.compAlternatingMap_apply, LinearEquiv.coe_toLinearMap] at hev
  have hid_p : LinearMap.id.compAlternatingMap (ιMulti R p (M := M)) = ιMulti R p := by ext; rfl
  have hid_q : LinearMap.id.compAlternatingMap (ιMulti R q (M := M)) = ιMulti R q := by ext; rfl
  rw [hid_p, hid_q] at hev
  have hcast : ((v ∘ Fin.cast (Nat.add_comm p q).symm) ∘ finCongr (Nat.add_comm p q)) = v := by
    funext i; simp
  rw [hcast, Nat.mul_comm q p] at hflip
  exact hev.trans hflip

/-- Pointwise Koszul graded cocommutativity of `exteriorPower.coprod`: swapping the tensor factors
of `coprod R M p q θ` equals `(-1 : ℤ) ^ (p * q)` times `coprod R M q p` applied to the degree
transport of `θ` along `p + q = q + p`. -/
theorem comm_coprod_apply (p q : ℕ) (θ : ⋀[R]^(p + q) M) :
    TensorProduct.comm R (⋀[R]^p M) (⋀[R]^q M) (coprod R M p q θ) =
      (-1 : ℤ) ^ (p * q) •
        coprod R M q p (LinearEquiv.ofEq _ _ (congrArg (⋀[R]^· M) (Nat.add_comm p q)) θ) :=
  LinearMap.congr_fun (comm_coprod p q) θ

/-- **Coassociativity of unshuffle comultiplication.** Iterating `exteriorPower.coprod` on the left
and on the right commutes up to `TensorProduct.assoc` and the degree transport
`(p + q) + r = p + (q + r)`. -/
theorem assoc_coprod (p q r : ℕ) :
    (TensorProduct.assoc R (⋀[R]^p M) (⋀[R]^q M) (⋀[R]^r M)).toLinearMap ∘ₗ
        TensorProduct.map (coprod R M p q) LinearMap.id ∘ₗ coprod R M (p + q) r =
      TensorProduct.map LinearMap.id (coprod R M q r) ∘ₗ coprod R M p (q + r) ∘ₗ
        (LinearEquiv.ofEq _ _ (congrArg (⋀[R]^· M) (Nat.add_assoc p q r))).toLinearMap := by
  refine LinearMap.ext_on (ιMulti_span R (p + q + r) M) ?_
  rintro _ ⟨v, rfl⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [ofEq_ιMulti (Nat.add_assoc p q r), coprod_def R M (p + q) r, coprod_def R M p (q + r),
    alternatingMapLinearEquiv_apply_ιMulti, alternatingMapLinearEquiv_apply_ιMulti]
  let B₁₂ := TensorProduct.mk R ↥(⋀[R]^p M) ↥(⋀[R]^q M)
  let B₂₃ := TensorProduct.mk R ↥(⋀[R]^q M) ↥(⋀[R]^r M)
  let B₁₂₃ : (↥(⋀[R]^p M) ⊗[R] ↥(⋀[R]^q M)) →ₗ[R] ↥(⋀[R]^r M) →ₗ[R]
      ↥(⋀[R]^p M) ⊗[R] (↥(⋀[R]^q M) ⊗[R] ↥(⋀[R]^r M)) :=
    (TensorProduct.mk R (↥(⋀[R]^p M) ⊗[R] ↥(⋀[R]^q M)) ↥(⋀[R]^r M)).compr₂
      (TensorProduct.assoc R (⋀[R]^p M) (⋀[R]^q M) (⋀[R]^r M)).toLinearMap
  let B₁₂₃' := TensorProduct.mk R ↥(⋀[R]^p M) (↥(⋀[R]^q M) ⊗[R] ↥(⋀[R]^r M))
  have hlhs := AlternatingMap.compAlternatingMap_pairedWedge
    (N₃ := ⋀[R]^(p + q) M ⊗[R] ⋀[R]^r M)
    (G₁ := ⋀[R]^p M ⊗[R] ⋀[R]^q M) (G₂ := ⋀[R]^r M)
    (G₃ := ⋀[R]^p M ⊗[R] (⋀[R]^q M ⊗[R] ⋀[R]^r M))
    (TensorProduct.mk R (⋀[R]^(p + q) M) (⋀[R]^r M)) B₁₂₃
    (coprod R M p q) LinearMap.id
    ((TensorProduct.assoc R (⋀[R]^p M) (⋀[R]^q M) (⋀[R]^r M)).toLinearMap ∘ₗ
      TensorProduct.map (coprod R M p q) LinearMap.id)
    (fun _ _ ↦ rfl) (ιMulti R (p + q)) (ιMulti R r)
  have hrhs := AlternatingMap.compAlternatingMap_pairedWedge
    (N₃ := ⋀[R]^p M ⊗[R] ⋀[R]^(q + r) M)
    (G₁ := ⋀[R]^p M) (G₂ := ⋀[R]^q M ⊗[R] ⋀[R]^r M)
    (G₃ := ⋀[R]^p M ⊗[R] (⋀[R]^q M ⊗[R] ⋀[R]^r M))
    (TensorProduct.mk R (⋀[R]^p M) (⋀[R]^(q + r) M)) B₁₂₃'
    LinearMap.id (coprod R M q r)
    (TensorProduct.map LinearMap.id (coprod R M q r))
    (fun _ _ ↦ rfl) (ιMulti R p) (ιMulti R (q + r))
  have hassoc := AlternatingMap.pairedWedge_assoc_apply
    (N₁₂ := ⋀[R]^p M ⊗[R] ⋀[R]^q M) (N₂₃ := ⋀[R]^q M ⊗[R] ⋀[R]^r M)
    (G := ⋀[R]^p M ⊗[R] (⋀[R]^q M ⊗[R] ⋀[R]^r M))
    B₁₂ B₁₂₃ B₂₃ B₁₂₃'
    (fun a b c ↦ by
      change TensorProduct.assoc R _ _ _ ((a ⊗ₜ[R] b) ⊗ₜ[R] c) = a ⊗ₜ[R] (b ⊗ₜ[R] c)
      simp)
    (ιMulti R p) (ιMulti R q) (ιMulti R r)
    (v ∘ Fin.cast (Nat.add_assoc p q r).symm)
  have hid_p : LinearMap.id.compAlternatingMap (ιMulti R p (M := M)) = ιMulti R p := by ext; rfl
  have hid_r : LinearMap.id.compAlternatingMap (ιMulti R r (M := M)) = ιMulti R r := by ext; rfl
  rw [coprod_comp_ιMulti, hid_r] at hlhs
  rw [coprod_comp_ιMulti, hid_p] at hrhs
  have hlhs_ev := DFunLike.congr_fun hlhs v
  have hrhs_ev := DFunLike.congr_fun hrhs (v ∘ Fin.cast (Nat.add_assoc p q r).symm)
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    at hlhs_ev hrhs_ev
  have hcast :
      ((v ∘ Fin.cast (Nat.add_assoc p q r).symm) ∘ finCongr (Nat.add_assoc p q r)) = v := by
    funext i; simp
  rw [hcast] at hassoc
  exact hlhs_ev.trans (hassoc.trans hrhs_ev.symm)

/-- Pointwise coassociativity of `exteriorPower.coprod`: reassociating the left-iterated coproduct
of `θ : ⋀[R]^(p + q + r) M` equals the right-iterated coproduct applied to the degree transport of
`θ` along `(p + q) + r = p + (q + r)`. -/
theorem assoc_coprod_apply (p q r : ℕ) (θ : ⋀[R]^(p + q + r) M) :
    TensorProduct.assoc R (⋀[R]^p M) (⋀[R]^q M) (⋀[R]^r M)
        (TensorProduct.map (coprod R M p q) LinearMap.id (coprod R M (p + q) r θ)) =
      TensorProduct.map LinearMap.id (coprod R M q r)
        (coprod R M p (q + r)
          (LinearEquiv.ofEq _ _ (congrArg (⋀[R]^· M) (Nat.add_assoc p q r)) θ)) :=
  LinearMap.congr_fun (assoc_coprod p q r) θ

/-- **Binomial wedge-coproduct resynthesis.** Composing `exteriorPower.coprod R M p q` with the
linearized exterior product `TensorProduct.lift (wedge R M p q)` multiplies every `(p + q)`-vector
by the binomial coefficient `(p + q).choose p`. -/
theorem lift_wedge_coprod (p q : ℕ) :
    TensorProduct.lift (wedge R M p q) ∘ₗ coprod R M p q =
      (p + q).choose p • LinearMap.id := by
  refine LinearMap.ext_on (ιMulti_span R (p + q) M) ?_
  rintro _ ⟨v, rfl⟩
  rw [LinearMap.comp_apply, coprod_ιMulti, map_sum, LinearMap.smul_apply, LinearMap.id_apply]
  have hterm (s : Set.powersetCard (Fin (p + q)) p) :
      TensorProduct.lift (wedge R M p q)
        (Set.powersetCard.sign s •
          (ιMulti R p (v ∘ Set.powersetCard.ofFinEmbEquiv.symm s) ⊗ₜ[R]
            ιMulti R q (v ∘ Set.powersetCard.ofFinEmbEquiv.symm
              (Set.powersetCard.compl (by simp [Nat.add_comm]) s)))) =
        ιMulti R (p + q) v := by
    rw [Units.smul_def, map_zsmul, TensorProduct.lift.tmul, wedge_ιMulti]
    have happ : Fin.append (v ∘ Set.powersetCard.ofFinEmbEquiv.symm s)
        (v ∘ Set.powersetCard.ofFinEmbEquiv.symm
          (Set.powersetCard.compl (by simp [Nat.add_comm]) s)) =
        v ∘ Set.powersetCard.permOfDisjoint (disjoint_compl_powersetCard s) := by
      funext k
      obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective k
      have hu := finSumFinEquiv_unshufflePerm_apply s x
      simp only [unshufflePerm, Equiv.permCongr_apply, Equiv.symm_symm,
        finSumFinEquiv.apply_symm_apply] at hu
      rcases x with i | j
      · rw [Function.comp_apply, hu, Sum.elim_inl, finSumFinEquiv_apply_left, Fin.append_left]
        rfl
      · rw [Function.comp_apply, hu, Sum.elim_inr, finSumFinEquiv_apply_right, Fin.append_right]
        rfl
    rw [happ, AlternatingMap.map_perm,
      Set.powersetCard.sign_eq_permOfDisjoint_sign (by simp) s _ (disjoint_compl_powersetCard s),
      Units.smul_def, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
  have hcard : Fintype.card (Set.powersetCard (Fin (p + q)) p) = (p + q).choose p := by
    rw [← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  simp only [hterm, Finset.sum_const, Finset.card_univ, hcard]

/-- Pointwise binomial wedge-coproduct resynthesis: applying `TensorProduct.lift (wedge R M p q)`
to `coprod R M p q θ` scales `θ : ⋀[R]^(p + q) M` by `(p + q).choose p`. -/
@[simp]
theorem lift_wedge_coprod_apply (p q : ℕ) (θ : ⋀[R]^(p + q) M) :
    TensorProduct.lift (wedge R M p q) (coprod R M p q θ) = (p + q).choose p • θ :=
  LinearMap.congr_fun (lift_wedge_coprod p q) θ

end CoalgebraLaws

/-! ### Wedge–coproduct duality, Laplace determinant expansion, and interior contraction -/

section Duality

/-- The tensor-product determinant pairing
`⟨-, -⟩_{p, q}^⊗ : (⋀[R]^p (Module.Dual R M) ⊗[R] ⋀[R]^q (Module.Dual R M)) →ₗ[R]
(⋀[R]^p M ⊗[R] ⋀[R]^q M) →ₗ[R] R`, sending `α ⊗ β` and `x ⊗ y` to
`pairingDual R M p α x * pairingDual R M q β y`. -/
noncomputable def pairingDualTensor (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    (p q : ℕ) :
    (⋀[R]^p (Module.Dual R M) ⊗[R] ⋀[R]^q (Module.Dual R M)) →ₗ[R]
      (⋀[R]^p M ⊗[R] ⋀[R]^q M) →ₗ[R] R :=
  TensorProduct.dualDistrib R (⋀[R]^p M) (⋀[R]^q M) ∘ₗ
    TensorProduct.map (pairingDual R M p) (pairingDual R M q)

/-- Unfolding characterization of `exteriorPower.pairingDualTensor` via `TensorProduct.dualDistrib`
and `exteriorPower.pairingDual`. -/
theorem pairingDualTensor_def (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    (p q : ℕ) :
    pairingDualTensor R M p q =
      TensorProduct.dualDistrib R (⋀[R]^p M) (⋀[R]^q M) ∘ₗ
        TensorProduct.map (pairingDual R M p) (pairingDual R M q) :=
  (rfl)

section Lemmas

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Evaluation of `exteriorPower.pairingDualTensor` on pure tensors `α ⊗ₜ β` and `x ⊗ₜ y` as the
product of the respective determinant pairings. -/
@[simp, grind =]
theorem pairingDualTensor_tmul_tmul {p q : ℕ}
    (α : ⋀[R]^p (Module.Dual R M)) (β : ⋀[R]^q (Module.Dual R M))
    (x : ⋀[R]^p M) (y : ⋀[R]^q M) :
    pairingDualTensor R M p q (α ⊗ₜ[R] β) (x ⊗ₜ[R] y) =
      pairingDual R M p α x * pairingDual R M q β y :=
  (rfl)

/-- **Wedge–coproduct duality.** Exterior multiplication `α ∧ β` on `Module.Dual R M` is adjoint to
the `(p, q)`-unshuffle coproduct `coprod R M p q` on `M` with respect to `pairingDual` and
`pairingDualTensor`. -/
theorem pairingDual_wedge_eq_pairingDualTensor_coprod {p q : ℕ}
    (α : ⋀[R]^p (Module.Dual R M)) (β : ⋀[R]^q (Module.Dual R M)) (θ : ⋀[R]^(p + q) M) :
    pairingDual R M (p + q) (wedge R (Module.Dual R M) p q α β) θ =
      pairingDualTensor R M p q (α ⊗ₜ[R] β) (coprod R M p q θ) := by
  have hpure (f : Fin p → Module.Dual R M) (g : Fin q → Module.Dual R M)
      (v : Fin (p + q) → M) :
      pairingDual R M (p + q)
          (wedge R (Module.Dual R M) p q (ιMulti R p f) (ιMulti R q g)) (ιMulti R (p + q) v) =
        pairingDualTensor R M p q (ιMulti R p f ⊗ₜ[R] ιMulti R q g)
          (coprod R M p q (ιMulti R (p + q) v)) := by
    rw [wedge_ιMulti, pairingDual_ιMulti_ιMulti, coprod_ιMulti, map_sum,
      Matrix.det_apply, ← (Equiv.ofBijective _ (unshuffleProdPerm_bijective p q)).sum_comp,
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Units.smul_def, map_zsmul, pairingDualTensor_tmul_tmul, pairingDual_ιMulti_ιMulti,
      pairingDual_ιMulti_ιMulti, Matrix.det_apply, Matrix.det_apply, Finset.sum_mul_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    have hsign : Perm.sign (unshuffleProdPerm ((s, τ), ρ)) =
        Set.powersetCard.sign s * Perm.sign τ * Perm.sign ρ := by
      simp [unshuffleProdPerm, Perm.sign_mul, sign_unshufflePerm, mul_assoc]
    change Perm.sign (unshuffleProdPerm ((s, τ), ρ)) •
        ∏ l : Fin (p + q), Fin.append f g l (v (unshuffleProdPerm ((s, τ), ρ) l)) = _
    rw [hsign, Units.smul_def, Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul,
      zsmul_eq_mul]
    push_cast
    rw [Fin.prod_univ_add]
    have hl : (∏ i : Fin p, Fin.append f g (Fin.castAdd q i)
        (v (unshuffleProdPerm ((s, τ), ρ) (Fin.castAdd q i)))) =
        ∏ i : Fin p, f i (v (Set.powersetCard.ofFinEmbEquiv.symm s (τ i))) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Fin.append_left]
      congr 2
      change finSumFinEquiv
        (unshufflePerm s (Perm.sumCongr τ ρ (finSumFinEquiv.symm (Fin.castAdd q i)))) = _
      rw [← finSumFinEquiv_apply_left i, finSumFinEquiv.symm_apply_apply,
        Perm.sumCongr_apply, Sum.map_inl, finSumFinEquiv_unshufflePerm_apply, Sum.elim_inl]
    have hr : (∏ j : Fin q, Fin.append f g (Fin.natAdd p j)
        (v (unshuffleProdPerm ((s, τ), ρ) (Fin.natAdd p j)))) =
        ∏ j : Fin q, g j (v (Set.powersetCard.ofFinEmbEquiv.symm
          (Set.powersetCard.compl (by simp [Nat.add_comm]) s) (ρ j))) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Fin.append_right]
      congr 2
      change finSumFinEquiv
        (unshufflePerm s (Perm.sumCongr τ ρ (finSumFinEquiv.symm (Fin.natAdd p j)))) = _
      rw [← finSumFinEquiv_apply_right j, finSumFinEquiv.symm_apply_apply,
        Perm.sumCongr_apply, Sum.map_inr, finSumFinEquiv_unshufflePerm_apply, Sum.elim_inr]
    rw [hl, hr]
    simp only [Matrix.of_apply, Function.comp_apply]
    ring
  have h1 : ∀ f g, pairingDual R M (p + q)
      (wedge R (Module.Dual R M) p q (ιMulti R p f) (ιMulti R q g)) =
      (pairingDualTensor R M p q (ιMulti R p f ⊗ₜ[R] ιMulti R q g)) ∘ₗ coprod R M p q := by
    intro f g
    refine LinearMap.ext_on (ιMulti_span R (p + q) M) ?_
    rintro _ ⟨v, rfl⟩
    exact hpure f g v
  have h2 : ∀ f, (pairingDual R M (p + q)).flip θ ∘ₗ
      wedge R (Module.Dual R M) p q (ιMulti R p f) =
      (pairingDualTensor R M p q).flip (coprod R M p q θ) ∘ₗ
        TensorProduct.mk R _ _ (ιMulti R p f) := by
    intro f
    refine LinearMap.ext_on (ιMulti_span R q (Module.Dual R M)) ?_
    rintro _ ⟨g, rfl⟩
    exact LinearMap.congr_fun (h1 f g) θ
  have h3 : (wedge R (Module.Dual R M) p q).compr₂ ((pairingDual R M (p + q)).flip θ) =
      (TensorProduct.mk R _ _).compr₂
        ((pairingDualTensor R M p q).flip (coprod R M p q θ)) := by
    refine LinearMap.ext_on (ιMulti_span R p (Module.Dual R M)) ?_
    rintro _ ⟨f, rfl⟩
    exact h2 f
  exact LinearMap.congr_fun₂ h3 α β

/-- **Higher interior contraction via the unshuffle coproduct.** Over any commutative ring `R`, when
`M` is reflexive (`Module.IsReflexive R M`), the interior contraction `exteriorPower.contract R M p`
equals `coprod R M p 1` followed by `pairingDual R M p η` on the left factor and `oneEquiv R M` on
the right factor. -/
theorem contract_eq_coprod [Module.IsReflexive R M] (p : ℕ)
    (η : ⋀[R]^p (Module.Dual R M)) (θ : ⋀[R]^(p + 1) M) :
    contract R M p η θ =
      (TensorProduct.lid R M)
        (TensorProduct.map (pairingDual R M p η) (oneEquiv R M).toLinearMap
          (coprod R M p 1 θ)) := by
  apply (Module.evalEquiv R M).injective
  ext ξ
  simp only [Module.evalEquiv_apply, Module.Dual.eval_apply]
  rw [apply_contract, pairingDual_wedge_eq_pairingDualTensor_coprod]
  have hpair1 : pairingDual R M 1 ((oneEquiv R (Module.Dual R M)).symm ξ) =
      ξ ∘ₗ (oneEquiv R M).toLinearMap := by
    refine LinearMap.ext_on (ιMulti_span R 1 M) ?_
    rintro _ ⟨v, rfl⟩
    rw [oneEquiv_symm_apply, pairingDual_ιMulti_ιMulti, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, oneEquiv_ιMulti]
    simp [Matrix.det_unique]
  have hlin : pairingDualTensor R M p 1 (η ⊗ₜ[R] (oneEquiv R (Module.Dual R M)).symm ξ) =
      ξ ∘ₗ (TensorProduct.lid R M).toLinearMap ∘ₗ
        TensorProduct.map (pairingDual R M p η) (oneEquiv R M).toLinearMap := by
    apply TensorProduct.ext'
    intro x y
    simp only [pairingDualTensor_tmul_tmul, hpair1, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap,
      TensorProduct.map_tmul, TensorProduct.lid_tmul, map_smul, smul_eq_mul]
  exact LinearMap.congr_fun hlin (coprod R M p 1 θ)

end Lemmas

/-! ### Non-vacuity and non-cocommutativity witnesses on `ℤ × ℤ` -/

/-- Non-vacuity witness on `ℤ × ℤ`: the `(1, 1)`-unshuffle coproduct of the standard basis bivector
`(1, 0) ∧ (0, 1)` is nonzero. -/
theorem coprod_int_prod_ne_zero :
    coprod ℤ (ℤ × ℤ) 1 1 (ιMulti ℤ 2 ![(1, 0), (0, 1)]) ≠ 0 := by
  intro h
  have hd := pairingDual_wedge_eq_pairingDualTensor_coprod
    ((oneEquiv ℤ (Module.Dual ℤ (ℤ × ℤ))).symm (LinearMap.fst ℤ ℤ ℤ))
    ((oneEquiv ℤ (Module.Dual ℤ (ℤ × ℤ))).symm (LinearMap.snd ℤ ℤ ℤ))
    (ιMulti ℤ 2 ![(1, 0), (0, 1)])
  rw [h, map_zero, oneEquiv_symm_apply, oneEquiv_symm_apply, wedge_ιMulti,
    pairingDual_ιMulti_ιMulti, Matrix.det_fin_two] at hd
  have h0 : Fin.append (fun _ : Fin 1 ↦ LinearMap.fst ℤ ℤ ℤ)
      (fun _ : Fin 1 ↦ LinearMap.snd ℤ ℤ ℤ) 0 = LinearMap.fst ℤ ℤ ℤ :=
    Fin.append_left _ _ (0 : Fin 1)
  have h1 : Fin.append (fun _ : Fin 1 ↦ LinearMap.fst ℤ ℤ ℤ)
      (fun _ : Fin 1 ↦ LinearMap.snd ℤ ℤ ℤ) 1 = LinearMap.snd ℤ ℤ ℤ :=
    Fin.append_right _ _ (0 : Fin 1)
  simp only [Matrix.of_apply, h0, h1, Matrix.cons_val_zero, Matrix.cons_val_one,
    LinearMap.fst_apply, LinearMap.snd_apply] at hd
  omega

/-- Non-cocommutativity witness on `ℤ × ℤ`: `exteriorPower.coprod ℤ (ℤ × ℤ) 1 1` is genuinely
skew-cocommutative rather than cocommutative on `(1, 0) ∧ (0, 1)`. -/
theorem comm_coprod_int_prod_ne :
    (TensorProduct.comm ℤ (⋀[ℤ]^1 (ℤ × ℤ)) (⋀[ℤ]^1 (ℤ × ℤ)))
        (coprod ℤ (ℤ × ℤ) 1 1 (ιMulti ℤ 2 ![(1, 0), (0, 1)])) ≠
      coprod ℤ (ℤ × ℤ) 1 1 (ιMulti ℤ 2 ![(1, 0), (0, 1)]) := by
  intro h
  let e₁ : ⋀[ℤ]^1 (Module.Dual ℤ (ℤ × ℤ)) :=
    (oneEquiv ℤ (Module.Dual ℤ (ℤ × ℤ))).symm (LinearMap.fst ℤ ℤ ℤ)
  let e₂ : ⋀[ℤ]^1 (Module.Dual ℤ (ℤ × ℤ)) :=
    (oneEquiv ℤ (Module.Dual ℤ (ℤ × ℤ))).symm (LinearMap.snd ℤ ℤ ℤ)
  have hev := congrArg (pairingDualTensor ℤ (ℤ × ℤ) 1 1 (e₁ ⊗ₜ[ℤ] e₂)) h
  have hd1 := pairingDual_wedge_eq_pairingDualTensor_coprod e₁ e₂ (ιMulti ℤ 2 ![(1, 0), (0, 1)])
  have hd2 := pairingDual_wedge_eq_pairingDualTensor_coprod e₂ e₁ (ιMulti ℤ 2 ![(1, 0), (0, 1)])
  have hcomm : pairingDualTensor ℤ (ℤ × ℤ) 1 1 (e₁ ⊗ₜ[ℤ] e₂)
      ((TensorProduct.comm ℤ _ _) (coprod ℤ (ℤ × ℤ) 1 1 (ιMulti ℤ 2 ![(1, 0), (0, 1)]))) =
      pairingDualTensor ℤ (ℤ × ℤ) 1 1 (e₂ ⊗ₜ[ℤ] e₁)
        (coprod ℤ (ℤ × ℤ) 1 1 (ιMulti ℤ 2 ![(1, 0), (0, 1)])) := by
    simp [pairingDualTensor_def, TensorProduct.dualDistrib_apply_comm]
  rw [hcomm, ← hd1, ← hd2] at hev
  dsimp only [e₁, e₂] at hev
  rw [oneEquiv_symm_apply, oneEquiv_symm_apply, wedge_ιMulti, wedge_ιMulti,
    pairingDual_ιMulti_ιMulti, pairingDual_ιMulti_ιMulti, Matrix.det_fin_two,
    Matrix.det_fin_two] at hev
  have ha0 : Fin.append (fun _ : Fin 1 ↦ LinearMap.snd ℤ ℤ ℤ)
      (fun _ : Fin 1 ↦ LinearMap.fst ℤ ℤ ℤ) 0 = LinearMap.snd ℤ ℤ ℤ :=
    Fin.append_left _ _ (0 : Fin 1)
  have ha1 : Fin.append (fun _ : Fin 1 ↦ LinearMap.snd ℤ ℤ ℤ)
      (fun _ : Fin 1 ↦ LinearMap.fst ℤ ℤ ℤ) 1 = LinearMap.fst ℤ ℤ ℤ :=
    Fin.append_right _ _ (0 : Fin 1)
  have hb0 : Fin.append (fun _ : Fin 1 ↦ LinearMap.fst ℤ ℤ ℤ)
      (fun _ : Fin 1 ↦ LinearMap.snd ℤ ℤ ℤ) 0 = LinearMap.fst ℤ ℤ ℤ :=
    Fin.append_left _ _ (0 : Fin 1)
  have hb1 : Fin.append (fun _ : Fin 1 ↦ LinearMap.fst ℤ ℤ ℤ)
      (fun _ : Fin 1 ↦ LinearMap.snd ℤ ℤ ℤ) 1 = LinearMap.snd ℤ ℤ ℤ :=
    Fin.append_right _ _ (0 : Fin 1)
  simp only [Matrix.of_apply, ha0, ha1, hb0, hb1, Matrix.cons_val_zero, Matrix.cons_val_one,
    LinearMap.fst_apply, LinearMap.snd_apply] at hev
  omega

end Duality

end exteriorPower

namespace Matrix

variable {R : Type*} [CommRing R]

/-- **General `(p, q)`-block column Laplace determinant expansion.** Over any commutative ring `R`,
expanding `A.det` for `A : Matrix (Fin (p + q)) (Fin (p + q)) R` along the first `p` columns and
the last `q` columns sums the products of complementary `p × p` and `q × q` minors weighted by the
`(p, q)`-unshuffle sign `Set.powersetCard.sign s`. -/
theorem det_eq_sum_powersetCard_columns {p q : ℕ} (A : Matrix (Fin (p + q)) (Fin (p + q)) R) :
    A.det =
      ∑ s : Set.powersetCard (Fin (p + q)) p,
        Set.powersetCard.sign s •
          ((A.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s) (Fin.castAdd q)).det *
            (A.submatrix
              (Set.powersetCard.ofFinEmbEquiv.symm
                (Set.powersetCard.compl (by simp [Nat.add_comm]) s))
              (Fin.natAdd p)).det) := by
  let f : Fin p → Module.Dual R (Fin (p + q) → R) :=
    fun j ↦ LinearMap.proj (R := R) (φ := fun _ ↦ R) (Fin.castAdd q j)
  let g : Fin q → Module.Dual R (Fin (p + q) → R) :=
    fun k ↦ LinearMap.proj (R := R) (φ := fun _ ↦ R) (Fin.natAdd p k)
  have h := exteriorPower.pairingDual_wedge_eq_pairingDualTensor_coprod
    (exteriorPower.ιMulti R p f) (exteriorPower.ιMulti R q g)
    (exteriorPower.ιMulti R (p + q) (fun i ↦ A i))
  have happ : Fin.append f g = fun l ↦ LinearMap.proj (R := R) (φ := fun _ ↦ R) l := by
    funext l
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective l
    rcases x with j | k
    · simp [f]
    · simp [g]
  rw [exteriorPower.wedge_ιMulti, happ, exteriorPower.pairingDual_ιMulti_ιMulti,
    exteriorPower.coprod_ιMulti, map_sum] at h
  have hA :
      (Matrix.of fun i j : Fin (p + q) ↦
        LinearMap.proj (R := R) (φ := fun _ ↦ R) j (A i)) = A := by
    ext i j; rfl
  rw [hA] at h
  rw [h]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Units.smul_def, map_zsmul, exteriorPower.pairingDualTensor_tmul_tmul,
    exteriorPower.pairingDual_ιMulti_ιMulti, exteriorPower.pairingDual_ιMulti_ιMulti,
    Units.smul_def]
  rfl

/-- **General `(p, q)`-block row Laplace determinant expansion.** Over any commutative ring `R`,
expanding `A.det` for `A : Matrix (Fin (p + q)) (Fin (p + q)) R` along the first `p` rows and the
last `q` rows sums the products of complementary `p × p` and `q × q` minors weighted by
`Set.powersetCard.sign s`. -/
theorem det_eq_sum_powersetCard_rows {p q : ℕ} (A : Matrix (Fin (p + q)) (Fin (p + q)) R) :
    A.det =
      ∑ s : Set.powersetCard (Fin (p + q)) p,
        Set.powersetCard.sign s •
          ((A.submatrix (Fin.castAdd q) (Set.powersetCard.ofFinEmbEquiv.symm s)).det *
            (A.submatrix (Fin.natAdd p)
              (Set.powersetCard.ofFinEmbEquiv.symm
                (Set.powersetCard.compl (by simp [Nat.add_comm]) s))).det) := by
  rw [← Matrix.det_transpose A, det_eq_sum_powersetCard_columns]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Matrix.transpose_submatrix, ← Matrix.transpose_submatrix, Matrix.det_transpose,
    Matrix.det_transpose]

end Matrix
