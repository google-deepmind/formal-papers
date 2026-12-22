module

public import PaperLib.InformationTheory.Coding.BCHCode.Basic
public import PaperLib.InformationTheory.Coding.CyclicEvaluation
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Algebra.Field.ZMod

/-!
# BCH Minimum-Distance Bounds, Primitive-Root Equivalence, and Zero-Sum Weight Bounds

Metric and equivalence theory for `Coding.bchCode` built on `Coding.bchGenPoly`,
`TauCeti.aeval_codewordToPoly`, and Vandermonde nonsingularity:

1. **Vandermonde BCH lower bound**: `Coding.bch_bound_of_forall_aeval_eq_zero`,
   `Coding.bch_bound_of_definingSet`, `Coding.bch_bound_cyclicCodeOfGenPoly`, and
   `Coding.bch_le_hammingMinDist_bchCode`.
2. **Root-choice invariance and zero-sum upper bounds**:
   `Coding.isPermutationEquivalent_bchCode`, `Coding.indicatorWord` with full `@[simp]`/`_def`
   API, `Coding.hammingNorm_indicatorWord`, `Coding.aeval_codewordToPoly_indicatorWord`, and
   `Coding.hammingMinDist_bchCode_le_of_finset_roots`.
3. **Concrete `[Nontrivial]` witnesses**: positive/negative coset-leader witnesses modulo `7`,
   sharpness of `bchCode ≠ ⊥` at `n = 5, δ = 3, b = 0`, and the exact `[7, 4, 3]_2` binary
   Hamming BCH witness `Coding.bchCode_seven_three_parameters`.

## Main declarations

* `Coding.bch_bound_of_forall_aeval_eq_zero`, `Coding.bch_bound_of_definingSet`,
  `Coding.bch_bound_cyclicCodeOfGenPoly`, `Coding.bch_le_hammingMinDist_bchCode`.
* `Coding.isPermutationEquivalent_bchCode`, `Coding.indicatorWord`,
  `Coding.hammingNorm_indicatorWord`, `Coding.indicatorWord_ne_zero`,
  `Coding.aeval_codewordToPoly_indicatorWord`, `Coding.hammingMinDist_bchCode_le_of_finset_roots`.
* `ZMod.isCosetLeader_seven_two_one`, `ZMod.not_isCosetLeader_seven_two_two`,
  `Coding.bchCode_five_three_zero_eq_bot`, `Coding.bchCode_seven_three_parameters`.

## References

* Xiaoqiang Wang, Jiawei He, Boru Yi, Dabin Zheng, *Solutions to Three Conjectures and an Open
  Problem on Binary BCH Codes*, arXiv:2609.00532 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Polynomial TauCeti

namespace Coding

section BCHBound

private lemma pow_val_eq_pow_of_zmod_eq {E : Type*} [Field E] {n : ℕ}
    {β : E} (hβ : IsPrimitiveRoot β n) {z : ZMod n} {m : ℕ} (hm : z = (m : ZMod n)) :
    β ^ z.val = β ^ m := by
  subst hm
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.mod_add_div m n]
  rw [pow_add, pow_mul, hβ.pow_eq_one, one_pow, mul_one]

private lemma pow_add_val_of_isPrimitiveRoot {E : Type*} [Field E] {n : ℕ} [NeZero n]
    {β : E} (hβ : IsPrimitiveRoot β n) (b : ℤ) (k j : ℕ) :
    (β ^ ((b + k : ℤ) : ZMod n).val) ^ j = (β ^ (b : ZMod n).val) ^ j * (β ^ j) ^ k := by
  have hmod : ((b + k : ℤ) : ZMod n) = (((b : ZMod n).val + k : ℕ) : ZMod n) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  have hz : β ^ ((b + k : ℤ) : ZMod n).val = β ^ (b : ZMod n).val * β ^ k := by
    rw [pow_val_eq_pow_of_zmod_eq hβ hmod, pow_add]
  rw [hz, mul_pow]
  congr 1
  rw [← pow_mul, mul_comm k j, pow_mul]

private lemma prod_X_sub_pow_val_eq_X_pow_sub_one {E : Type*} [Field E] {n : ℕ} [NeZero n]
    {β : E} (hβ : IsPrimitiveRoot β n) :
    (∏ z : ZMod n, (X - C (β ^ z.val))) = (X ^ n - 1 : E[X]) := by
  have hmonE : (∏ z : ZMod n, (X - C (β ^ z.val))).Monic :=
    monic_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)
  have hdegE : (∏ z : ZMod n, (X - C (β ^ z.val))).natDegree = n := by
    rw [natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, ZMod.card,
      smul_eq_mul, mul_one]
  have hdvdE : (∏ z : ZMod n, (X - C (β ^ z.val))) ∣ (X ^ n - 1 : E[X]) := by
    refine Finset.prod_dvd_of_coprime ?_ fun z _ ↦ ?_
    · intro a _ b _ hab
      exact isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
        (sub_ne_zero.mpr ((ZMod.pow_val_injective hβ).ne hab)))
    · rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, eval_one,
        ← pow_mul, mul_comm z.val n, pow_mul, hβ.pow_eq_one, one_pow, sub_self]
  obtain ⟨q, hq⟩ := hdvdE
  have hmonXn : (X ^ n - 1 : E[X]).Monic := by
    simpa only [C_1] using monic_X_pow_sub_C (1 : E) (NeZero.ne n)
  have hXn0 : (X ^ n - 1 : E[X]) ≠ 0 := hmonXn.ne_zero
  have hq0 : q ≠ 0 := fun h ↦ hXn0 (by simpa [h] using hq)
  have hq_deg : q.natDegree = 0 := by
    have hd := congrArg natDegree hq
    rw [← C_1, natDegree_X_pow_sub_C, natDegree_mul hmonE.ne_zero hq0, hdegE] at hd
    omega
  have hq_lc : q.leadingCoeff = 1 := by
    have hlc := congrArg leadingCoeff hq
    rw [hmonXn.leadingCoeff, leadingCoeff_mul, hmonE.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hq1 : q = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg]
    simpa [Polynomial.leadingCoeff, hq_deg] using congrArg C hq_lc
  rw [hq, hq1, mul_one]

/-- **Vandermonde BCH word-weight bound**: if `v : Fin n → F` satisfies
`aeval (β ^ ((b + k : ℤ) : ZMod n).val) (codewordToPoly v) = 0` for all `k < δ - 1` (with
`hβ : IsPrimitiveRoot β n`), then `v ≠ 0 → δ ≤ hammingNorm v`. -/
theorem bch_bound_of_forall_aeval_eq_zero {F E : Type*} [Field F] [DecidableEq F]
    [Field E] [Algebra F E] {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n)
    {δ : ℕ} (b : ℤ) {v : Fin n → F} (hv0 : v ≠ 0)
    (hzeros : ∀ k < δ - 1, aeval (β ^ ((b + k : ℤ) : ZMod n).val) (codewordToPoly v) = 0) :
    δ ≤ hammingNorm v := by
  by_contra hlt
  push Not at hlt
  let S : Finset (Fin n) := Finset.univ.filter (fun j ↦ v j ≠ 0)
  have hS_card : S.card = hammingNorm v := rfl
  have hS_pos : 0 < S.card := by
    rw [hS_card]
    exact Nat.pos_of_ne_zero (fun h ↦ hv0 (hammingNorm_eq_zero.mp h))
  have hS_le : S.card ≤ δ - 1 := by omega
  let e : Fin S.card ≃ S := (Finset.equivFin S).symm
  let f : Fin S.card → E := fun i ↦ β ^ (e i : Fin n).val
  let w : Fin S.card → E :=
    fun i ↦ algebraMap F E (v (e i)) * (β ^ (b : ZMod n).val) ^ (e i : Fin n).val
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ heq
    have hval := hβ.pow_inj (e i₁).val.isLt (e i₂).val.isLt heq
    exact e.injective (Subtype.ext (Fin.ext hval))
  have hsum : ∀ k : Fin S.card, ∑ j : Fin S.card, w j * f j ^ (k : ℕ) = 0 := by
    intro k
    have hk_lt : (k : ℕ) < δ - 1 := lt_of_lt_of_le k.isLt hS_le
    have hzero := hzeros k hk_lt
    rw [aeval_codewordToPoly] at hzero
    have hzero_S :
        ∑ j ∈ S, algebraMap F E (v j) * (β ^ ((b + (k : ℕ) : ℤ) : ZMod n).val) ^ (j : ℕ) = 0 := by
      rw [← hzero]
      exact Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ by
        have hvj : v j = 0 := by simpa [S] using hjS
        simp [hvj]
    rw [← hzero_S]
    refine Finset.sum_bij (fun j _ ↦ (e j : Fin n)) (fun j _ ↦ (e j).property)
      (fun j₁ _ j₂ _ h ↦ e.injective (Subtype.ext h))
      (fun j hj ↦ ⟨e.symm ⟨j, hj⟩, Finset.mem_univ _, by simp⟩) fun j _ ↦ ?_
    simp only [w, f, pow_add_val_of_isPrimitiveRoot hβ b k (e j : Fin n).val]
    ring
  have hw0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf_inj hsum
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, v j₀ ≠ 0 := Function.ne_iff.mp hv0
  have hj₀S : j₀ ∈ S := by simpa [S] using hj₀
  let idx := e.symm ⟨j₀, hj₀S⟩
  have hidx0 := congrFun hw0 idx
  have hidx_eq : (e idx : Fin n) = j₀ := by simp [idx]
  simp only [w, hidx_eq, Pi.zero_apply, mul_eq_zero] at hidx0
  rcases hidx0 with hfv | hpow
  · exact hj₀ ((map_eq_zero_iff (algebraMap F E) (algebraMap F E).injective).mp hfv)
  · exact absurd hpow (pow_ne_zero _ (pow_ne_zero _ (hβ.ne_zero (NeZero.ne n))))

/-- **BCH bound for linear codes via defining sets**: if `C : LinearCode F (Fin n)` is
nonzero (`C ≠ ⊥`) and its defining set `definingSet β C` contains `δ - 1` consecutive powers
`b, b + 1, ..., b + δ - 2 (mod n)`, then `δ ≤ (C : Set (Fin n → F)).hammingMinDist`. -/
theorem bch_bound_of_definingSet {F E : Type*} [Field F] [DecidableEq F]
    [Field E] [Algebra F E] {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n)
    {C : LinearCode F (Fin n)} (hC : C ≠ ⊥) {δ : ℕ} (b : ℤ)
    (hconsec : ∀ k < δ - 1, ((b + k : ℤ) : ZMod n) ∈ definingSet β C) :
    δ ≤ (C : Set (Fin n → F)).hammingMinDist := by
  have hC' : C.toAddSubgroup ≠ ⊥ := fun h ↦ hC (Submodule.toAddSubgroup_injective h)
  change δ ≤ (C.toAddSubgroup : Set (Fin n → F)).hammingMinDist
  rw [Set.le_hammingMinDist_iff_hammingNorm hC']
  intro v hv hv0
  rw [Submodule.mem_toAddSubgroup] at hv
  exact bch_bound_of_forall_aeval_eq_zero hβ b hv0 fun k hk ↦
    (mem_definingSet.mp (hconsec k hk)) v hv

/-- **BCH bound for cyclic codes**: if `C = cyclicCodeOfGenPoly n g` is nonzero (`C ≠ ⊥`) and
its defining set `definingSet β C` contains `δ - 1` consecutive powers
`b, b + 1, ..., b + δ - 2 (mod n)`, then `δ ≤ (C : Set (Fin n → F)).hammingMinDist`. -/
theorem bch_bound_cyclicCodeOfGenPoly {F E : Type*} [Field F] [DecidableEq F]
    [Field E] [Algebra F E] {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n)
    {g : F[X]} (hC : cyclicCodeOfGenPoly n g ≠ ⊥) {δ : ℕ} (b : ℤ)
    (hconsec : ∀ k < δ - 1, ((b + k : ℤ) : ZMod n) ∈ definingSet β (cyclicCodeOfGenPoly n g)) :
    δ ≤ (cyclicCodeOfGenPoly n g : Set (Fin n → F)).hammingMinDist :=
  bch_bound_of_definingSet hβ hC b hconsec

/-- **BCH lower bound for `TauCeti.bchCode`**: whenever `bchCode F n β δ b ≠ ⊥`,
`δ ≤ (bchCode F n β δ b : Set (Fin n → F)).hammingMinDist`. -/
theorem bch_le_hammingMinDist_bchCode (F : Type*) {E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Algebra F E] {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n)
    {δ : ℕ} {b : ℤ} (hC : bchCode F n β δ b ≠ ⊥) :
    δ ≤ (bchCode F n β δ b : Set (Fin n → F)).hammingMinDist := by
  rw [bchCode_def] at hC ⊢
  refine bch_bound_cyclicCodeOfGenPoly hβ hC b ?_
  intro k hk
  rw [← bchCode_def, definingSet_bchCode F hβ δ b]
  exact mem_bchDefiningSet_of_lt b hk

end BCHBound

section RootChangeAndUpperBound

private lemma exists_algHom_adjoin_of_isPrimitiveRoot {F E₁ E₂ : Type*} [Field F]
    [Field E₁] [Algebra F E₁] [Field E₂] [Algebra F E₂] {n : ℕ} [NeZero n]
    {β₁ : E₁} (hβ₁ : IsPrimitiveRoot β₁ n) {β₂ : E₂} (hβ₂ : IsPrimitiveRoot β₂ n) :
    ∃ (φ : IntermediateField.adjoin F ({β₁} : Set E₁) →ₐ[F] E₂) (r : (ZMod n)ˣ),
      φ ⟨β₁, IntermediateField.subset_adjoin F ({β₁} : Set E₁) rfl⟩ = β₂ ^ r.val.val := by
  have hprod := prod_X_sub_pow_val_eq_X_pow_sub_one hβ₂
  have hint : IsIntegral F β₁ :=
    ⟨X ^ n - 1, monic_X_pow_sub_C 1 (NeZero.ne n), by simp [hβ₁.pow_eq_one]⟩
  have hmin_dvd : minpoly F β₁ ∣ (X ^ n - 1 : F[X]) :=
    minpoly.dvd F β₁ (by simp [hβ₁.pow_eq_one])
  have hXn0 : (X ^ n - 1 : F[X]) ≠ 0 := by
    simpa only [C_1] using (monic_X_pow_sub_C (1 : F) (NeZero.ne n)).ne_zero
  have hsplits : ((minpoly F β₁).map (algebraMap F E₂)).Splits := by
    have hXn_splits : ((X ^ n - 1 : F[X]).map (algebraMap F E₂)).Splits := by
      rw [show (X ^ n - 1 : F[X]).map (algebraMap F E₂) = (X ^ n - 1 : E₂[X]) by simp, ← hprod]
      exact Splits.prod fun z _ ↦ Splits.X_sub_C _
    exact hXn_splits.of_dvd (Polynomial.map_ne_zero hXn0)
      (Polynomial.map_dvd (algebraMap F E₂) hmin_dvd)
  have hdeg_pos : 0 < ((minpoly F β₁).map (algebraMap F E₂)).natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap F E₂).injective]
    exact minpoly.natDegree_pos hint
  obtain ⟨γ, hγ_root⟩ := hsplits.exists_eval_eq_zero (degree_ne_of_natDegree_ne hdeg_pos.ne')
  have hγ_aeval : aeval γ (minpoly F β₁) = 0 := by rwa [aeval_def, ← Polynomial.eval_map]
  let K := IntermediateField.adjoin F ({β₁} : Set E₁)
  let pb := IntermediateField.adjoin.powerBasis hint
  have hmin_gen : minpoly F pb.gen = minpoly F β₁ :=
    IntermediateField.minpoly_gen F β₁
  let φ : K →ₐ[F] E₂ := pb.lift γ (by rwa [hmin_gen])
  have hφ_gen : φ ⟨β₁, IntermediateField.subset_adjoin F ({β₁} : Set E₁) rfl⟩ = γ :=
    pb.lift_gen γ (by rwa [hmin_gen])
  have hγ_prim : IsPrimitiveRoot γ n := by
    let β₁K : K := ⟨β₁, IntermediateField.subset_adjoin F ({β₁} : Set E₁) rfl⟩
    have hβ₁K : IsPrimitiveRoot β₁K n :=
      ⟨K.val.injective (by simp [β₁K, hβ₁.pow_eq_one]),
        fun l hl ↦ hβ₁.dvd_of_pow_eq_one l (by simpa [β₁K] using congrArg K.val hl)⟩
    rw [← hφ_gen]
    exact hβ₁K.map_of_injective φ.injective
  obtain ⟨k, hkn, hk_eq⟩ := hβ₂.eq_pow_of_pow_eq_one hγ_prim.pow_eq_one
  have hk_cop : k.Coprime n := (hβ₂.pow_iff_coprime (NeZero.pos n) k).mp (hk_eq ▸ hγ_prim)
  let r : (ZMod n)ˣ := ZMod.unitOfCoprime k hk_cop
  have hr_val : r.val.val = k := by
    change (ZMod.unitOfCoprime k hk_cop : ZMod n).val = k
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hkn]
  exact ⟨φ, r, by rw [hφ_gen, hr_val, ← hk_eq]⟩

/-- **Invariance of `bchCode` under change of primitive `n`-th root of unity**: for any two
extensions `E₁, E₂` of `F` and primitive `n`-th roots of unity `β₁ : E₁` and `β₂ : E₂`,
`bchCode F n β₁ δ b` and `bchCode F n β₂ δ b` are permutation equivalent. -/
theorem isPermutationEquivalent_bchCode (F : Type*) {E₁ E₂ : Type*} [Field F] [Fintype F]
    [Field E₁] [Algebra F E₁] [Field E₂] [Algebra F E₂] {n : ℕ} [NeZero n]
    {β₁ : E₁} (hβ₁ : IsPrimitiveRoot β₁ n) {β₂ : E₂} (hβ₂ : IsPrimitiveRoot β₂ n)
    (δ : ℕ) (b : ℤ) :
    IsPermutationEquivalent (bchCode F n β₁ δ b) (bchCode F n β₂ δ b) := by
  obtain ⟨φ, r, hφ⟩ := exists_algHom_adjoin_of_isPrimitiveRoot (F := F) hβ₁ hβ₂
  let K := IntermediateField.adjoin F ({β₁} : Set E₁)
  let β₁K : K := ⟨β₁, IntermediateField.subset_adjoin F ({β₁} : Set E₁) rfl⟩
  let zmodToFin : ZMod n ≃ Fin n :=
    ⟨fun z ↦ ⟨z.val, z.val_lt⟩, fun i ↦ (i.val : ZMod n),
      fun z ↦ ZMod.natCast_zmod_val z, fun i ↦ Fin.ext (ZMod.val_natCast_of_lt i.isLt)⟩
  let mulR : Equiv.Perm (ZMod n) :=
    { toFun := fun x ↦ r.val * x
      invFun := fun x ↦ (r⁻¹ : (ZMod n)ˣ).val * x
      left_inv := fun x ↦ by
        dsimp only
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      right_inv := fun x ↦ by
        dsimp only
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] }
  let π : Equiv.Perm (Fin n) := (zmodToFin.symm.trans mulR).trans zmodToFin
  rw [isPermutationEquivalent_iff]
  refine ⟨π, ?_⟩
  ext c'
  rw [Submodule.mem_map_equiv]
  have hπ_val : ∀ j : Fin n, (π j).val = (r.val * (j.val : ZMod n)).val := fun j ↦ by
    simp [π, zmodToFin, mulR]
  have heval : ∀ (c : Fin n → F) (k : ℕ),
      aeval (β₂ ^ ((b + k : ℤ) : ZMod n).val)
        (codewordToPoly (LinearEquiv.funCongrLeft F F π.symm c)) =
      φ (aeval (β₁K ^ ((b + k : ℤ) : ZMod n).val) (codewordToPoly c)) := by
    intro c k
    rw [aeval_codewordToPoly, aeval_codewordToPoly, map_sum,
      ← Equiv.sum_comp π (fun m : Fin n ↦ algebraMap F E₂
        (LinearEquiv.funCongrLeft F F π.symm c m) *
          (β₂ ^ ((b + k : ℤ) : ZMod n).val) ^ (m : ℕ))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, Equiv.symm_apply_apply,
      map_mul, map_pow]
    rw [φ.commutes (c j)]
    congr 1
    have h1 : (β₂ ^ ((b + k : ℤ) : ZMod n).val) ^ (π j).val =
        (β₂ ^ r.val.val) ^ (((b + k : ℤ) : ZMod n).val * j.val) := by
      rw [hπ_val j, ← pow_mul, ← pow_mul]
      have hcongr : ((b + k : ℤ) : ZMod n).val * (r.val * (j.val : ZMod n)).val ≡
          r.val.val * (((b + k : ℤ) : ZMod n).val * j.val) [MOD n] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        push_cast
        rw [ZMod.natCast_zmod_val ((b : ZMod n) + (k : ZMod n)),
          ZMod.natCast_zmod_val (r.val * (j.val : ZMod n)),
          ZMod.natCast_zmod_val r.val]
        ring
      conv_lhs =>
        rw [← Nat.mod_add_div (((b + k : ℤ) : ZMod n).val * (r.val * (j.val : ZMod n)).val) n]
      conv_rhs =>
        rw [← Nat.mod_add_div (r.val.val * (((b + k : ℤ) : ZMod n).val * j.val)) n]
      rw [pow_add, pow_mul, hβ₂.pow_eq_one, one_pow, mul_one,
        pow_add, pow_mul, hβ₂.pow_eq_one, one_pow, mul_one, hcongr]
    rw [h1, ← hφ, ← pow_mul]
  rw [mem_bchCode_iff_forall_range_aeval_eq_zero F hβ₁,
    mem_bchCode_iff_forall_range_aeval_eq_zero F hβ₂]
  have hequiv : ∀ c : Fin n → F,
      (∀ k < δ - 1, aeval (β₂ ^ ((b + k : ℤ) : ZMod n).val)
        (codewordToPoly (LinearEquiv.funCongrLeft F F π.symm c)) = 0) ↔
      (∀ k < δ - 1, aeval (β₁ ^ ((b + k : ℤ) : ZMod n).val) (codewordToPoly c) = 0) := by
    intro c
    refine forall₂_congr fun k _ ↦ ?_
    rw [heval c k, map_eq_zero_iff φ φ.injective]
    have hK_eq : K.val (aeval (β₁K ^ ((b + k : ℤ) : ZMod n).val) (codewordToPoly c)) =
        aeval (β₁ ^ ((b + k : ℤ) : ZMod n).val) (codewordToPoly c) := by
      rw [← Polynomial.aeval_algHom_apply K.val]
      simp [β₁K]
    rw [← map_eq_zero_iff K.val K.val.injective, hK_eq]
  have hres := (hequiv (LinearEquiv.funCongrLeft F F π c')).symm
  have hcancel : LinearEquiv.funCongrLeft F F π.symm (LinearEquiv.funCongrLeft F F π c') = c' := by
    ext i; simp
  rw [hcancel] at hres
  exact hres

/-- Indicator word on `Fin n` over `R` supported on `S : Finset (ZMod n)`, taking value `1` at `i`
iff `(i.val : ZMod n) ∈ S`. -/
def indicatorWord (n : ℕ) (R : Type*) [Zero R] [One R] (S : Finset (ZMod n)) : Fin n → R :=
  fun i ↦ if (i.val : ZMod n) ∈ S then 1 else 0

/-- Definitional unfolding of `TauCeti.indicatorWord`. -/
lemma indicatorWord_def (n : ℕ) (R : Type*) [Zero R] [One R] (S : Finset (ZMod n)) :
    indicatorWord n R S = fun i ↦ if (i.val : ZMod n) ∈ S then 1 else 0 := rfl

/-- Coordinate evaluation of `TauCeti.indicatorWord`. -/
@[simp, grind =]
theorem indicatorWord_apply (n : ℕ) (R : Type*) [Zero R] [One R] (S : Finset (ZMod n))
    (i : Fin n) :
    indicatorWord n R S i = if (i.val : ZMod n) ∈ S then 1 else 0 := rfl

/-- When `[NeZero n]` and `[NeZero (1 : R)]`, `indicatorWord n R S` has Hamming weight
`S.card`. -/
theorem hammingNorm_indicatorWord (n : ℕ) [NeZero n] (R : Type*) [Zero R] [One R]
    [NeZero (1 : R)] [DecidableEq R] (S : Finset (ZMod n)) :
    hammingNorm (indicatorWord n R S) = S.card := by
  rw [hammingNorm]
  refine Finset.card_bij (fun i _ ↦ (i.val : ZMod n)) ?_ ?_ ?_
  · intro i hi
    have hne : indicatorWord n R S i ≠ 0 := (Finset.mem_filter.mp hi).2
    by_cases hmem : (i.val : ZMod n) ∈ S
    · exact hmem
    · exfalso
      apply hne
      simp [indicatorWord_apply, hmem]
  · intro i₁ _ i₂ _ heq
    apply Fin.ext
    have h := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt i₁.isLt, ZMod.val_natCast_of_lt i₂.isLt] at h
  · intro z hz
    refine ⟨⟨z.val, z.val_lt⟩, ?_, by simp⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [indicatorWord_apply, ZMod.natCast_zmod_val, hz, ↓reduceIte, ne_eq]
    exact one_ne_zero

/-- When `[NeZero n]`, `[NeZero (1 : R)]`, and `S.Nonempty`, `indicatorWord n R S ≠ 0`. -/
theorem indicatorWord_ne_zero {n : ℕ} [NeZero n] {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    {S : Finset (ZMod n)} (hS : S.Nonempty) :
    indicatorWord n R S ≠ 0 := by
  classical
  intro h0
  have hw := hammingNorm_indicatorWord n R S
  rw [h0, hammingNorm_zero] at hw
  exact hS.card_pos.ne' hw.symm

/-- Evaluation of `codewordToPoly (indicatorWord n F S)` at `x : E` equals
`∑ j ∈ S, x ^ j.val` (`[NeZero n]`). -/
theorem aeval_codewordToPoly_indicatorWord {F E : Type*} [CommSemiring F] [CommSemiring E]
    [Algebra F E] {n : ℕ} [NeZero n] (S : Finset (ZMod n)) (x : E) :
    aeval x (codewordToPoly (indicatorWord n F S)) = ∑ j ∈ S, x ^ j.val := by
  classical
  rw [aeval_codewordToPoly]
  have hfilt : ∑ i : Fin n, algebraMap F E (indicatorWord n F S i) * x ^ (i : ℕ) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i.val : ZMod n) ∈ S), x ^ (i : ℕ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : (i.val : ZMod n) ∈ S
    · simp [indicatorWord_apply, hi]
    · simp [indicatorWord_apply, hi]
  rw [hfilt]
  refine Finset.sum_bij (fun i _ ↦ (i.val : ZMod n))
    (fun _ hi ↦ (Finset.mem_filter.mp hi).2)
    (fun i₁ _ i₂ _ heq ↦ Fin.ext (by
      have h := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt i₁.isLt, ZMod.val_natCast_of_lt i₂.isLt] at h))
    (fun z hz ↦ ⟨⟨z.val, z.val_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa⟩,
      by simp⟩)
    fun i _ ↦ by
      rw [ZMod.val_natCast_of_lt i.isLt]

/-- **Upper bound on minimum distance from a zero-sum subset of `n`-th roots of unity**:
if `T : Finset E` is a nonempty finite set of `n`-th roots of unity in `E` such that
`∑ a ∈ T, a ^ ((b + k : ℤ) : ZMod n).val = 0` for all `k < δ - 1`, then
`(bchCode F n β δ b : Set (Fin n → F)).hammingMinDist ≤ T.card`. -/
theorem hammingMinDist_bchCode_le_of_finset_roots (F : Type*) {E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field E] [Algebra F E] {n : ℕ} [NeZero n] {β : E}
    (hβ : IsPrimitiveRoot β n) {δ : ℕ} {b : ℤ} {T : Finset E} (hT_ne : T.Nonempty)
    (hT_roots : ∀ a ∈ T, a ^ n = 1)
    (hT_zeros : ∀ k < δ - 1, ∑ a ∈ T, a ^ ((b + k : ℤ) : ZMod n).val = 0) :
    (bchCode F n β δ b : Set (Fin n → F)).hammingMinDist ≤ T.card := by
  classical
  have hlog : ∀ a ∈ T, ∃ i : ZMod n, β ^ i.val = a := fun a ha ↦ by
    obtain ⟨m, hmn, rfl⟩ := hβ.eq_pow_of_pow_eq_one (hT_roots a ha)
    exact ⟨(m : ZMod n), by rw [ZMod.val_natCast_of_lt hmn]⟩
  choose log hlog_spec using hlog
  let S : Finset (ZMod n) := T.attach.image fun a ↦ log a.val a.property
  have hS_card : S.card = T.card := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_attach
    · rintro ⟨a₁, ha₁⟩ _ ⟨a₂, ha₂⟩ _ heq
      refine Subtype.ext ?_
      dsimp only at heq ⊢
      rw [← hlog_spec a₁ ha₁, ← hlog_spec a₂ ha₂, heq]
  have hS_ne : S.Nonempty := by
    rw [← Finset.card_pos, hS_card]; exact hT_ne.card_pos
  have hmem : indicatorWord n F S ∈ bchCode F n β δ b := by
    rw [mem_bchCode_iff_forall_range_aeval_eq_zero F hβ]
    intro k hk
    rw [aeval_codewordToPoly_indicatorWord]
    have hsum_eq : ∑ j ∈ S, (β ^ ((b + k : ℤ) : ZMod n).val) ^ j.val =
        ∑ a ∈ T, a ^ ((b + k : ℤ) : ZMod n).val := by
      refine Finset.sum_bij (fun j _ ↦ β ^ j.val)
        (fun j hj ↦ by
          rcases Finset.mem_image.mp hj with ⟨⟨a, ha⟩, _, rfl⟩
          rwa [hlog_spec a ha])
        (fun j₁ _ j₂ _ h ↦ ZMod.pow_val_injective hβ h)
        (fun a ha ↦ ⟨log a ha, Finset.mem_image_of_mem _ (Finset.mem_attach T ⟨a, ha⟩),
          hlog_spec a ha⟩)
        (fun j _ ↦ by rw [← pow_mul, mul_comm _ j.val, pow_mul])
    rw [hsum_eq, hT_zeros k hk]
  calc (bchCode F n β δ b : Set (Fin n → F)).hammingMinDist
      ≤ hammingNorm (indicatorWord n F S) :=
        Set.hammingMinDist_le_hammingNorm (bchCode F n β δ b).zero_mem hmem
          (indicatorWord_ne_zero hS_ne)
    _ = T.card := by rw [hammingNorm_indicatorWord, hS_card]

end RootChangeAndUpperBound

end Coding

section ConcreteWitnesses

/-- Local primality instance for `2` in `BCHCode` witnesses. -/
local instance instFactPrimeTwoBCH : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Positive coset-leader witness modulo `7`: `1` is a `2`-cyclotomic coset leader modulo `7`. -/
theorem ZMod.isCosetLeader_seven_two_one : ZMod.IsCosetLeader 7 2 1 := by
  rw [ZMod.isCosetLeader_iff]
  intro x hx
  rw [ZMod.cyclotomicCoset_def, Finset.mem_image] at hx
  rcases hx with ⟨k, hk, rfl⟩
  rw [Finset.mem_range] at hk
  interval_cases k <;> decide

/-- Negative coset-leader witness modulo `7`: `2` is not a `2`-cyclotomic coset leader modulo
`7`. -/
theorem ZMod.not_isCosetLeader_seven_two_two : ¬ ZMod.IsCosetLeader 7 2 2 := by
  rw [ZMod.isCosetLeader_iff]
  push Not
  exact ⟨1, ZMod.mem_cyclotomicCoset.mpr ⟨2, by decide⟩, by decide⟩

/-- Sharpness witness for `bch_le_hammingMinDist_bchCode`: at `n = 5`, `δ = 3`, `b = 0` over
`ZMod 2`, `bchDefiningSet 2 5 3 0 = Finset.univ` and `bchCode (ZMod 2) 5 β 3 0 = ⊥`, so the
minimum distance is `0 < 3`. -/
theorem Coding.bchCode_five_three_zero_eq_bot {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {β : E} (hβ : IsPrimitiveRoot β 5) :
    Coding.bchCode (ZMod 2) 5 β 3 0 = ⊥ ∧
      (Coding.bchCode (ZMod 2) 5 β 3 0 : Set (Fin 5 → ZMod 2)).hammingMinDist = 0 := by
  have hdef : Coding.bchDefiningSet 2 5 3 0 = Finset.univ := by
    ext x
    simp only [Finset.mem_univ, iff_true, Coding.mem_bchDefiningSet]
    have hxv : x = (x.val : ZMod 5) := (ZMod.natCast_zmod_val x).symm
    rw [hxv]
    set k := x.val
    have hk : k < 5 := x.val_lt
    interval_cases k
    · exact ⟨0, by decide, ZMod.mem_cyclotomicCoset.mpr ⟨0, by decide⟩⟩
    · exact ⟨1, by decide, ZMod.mem_cyclotomicCoset.mpr ⟨0, by decide⟩⟩
    · exact ⟨1, by decide, ZMod.mem_cyclotomicCoset.mpr ⟨1, by decide⟩⟩
    · exact ⟨1, by decide, ZMod.mem_cyclotomicCoset.mpr ⟨3, by decide⟩⟩
    · exact ⟨1, by decide, ZMod.mem_cyclotomicCoset.mpr ⟨2, by decide⟩⟩
  have hcard : #(Coding.bchDefiningSet (Fintype.card (ZMod 2)) 5 3 0) = 5 := by
    rw [ZMod.card, hdef, Finset.card_univ, ZMod.card]
  have hdim : Module.finrank (ZMod 2) (Coding.bchCode (ZMod 2) 5 β 3 0) = 0 := by
    rw [Coding.finrank_bchCode (ZMod 2) hβ 3 0, hcard]
  have hbot : Coding.bchCode (ZMod 2) 5 β 3 0 = ⊥ := Submodule.finrank_eq_zero.mp hdim
  refine ⟨hbot, ?_⟩
  rw [hbot, Submodule.bot_coe, Set.hammingMinDist_singleton]

private lemma sum_sq_three_eq_zero {E : Type*} [Field E] (h2 : (2 : E) = 0)
    {a b c : E} (hs : a + b + c = 0) : a ^ 2 + b ^ 2 + c ^ 2 = 0 := by
  have hexp : a ^ 2 + b ^ 2 + c ^ 2 = (a + b + c) ^ 2 - 2 * (a * b + a * c + b * c) := by ring
  rw [hexp, hs, h2]; ring

private lemma hammingMinDist_bchCode_seven_le_three {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {β : E} (hβ : IsPrimitiveRoot β 7) (h2E : (2 : E) = 0) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 2)
    (hz : 1 + β ^ j + β ^ 3 = 0) :
    (Coding.bchCode (ZMod 2) 7 β 3 1 : Set (Fin 7 → ZMod 2)).hammingMinDist ≤ 3 := by
  classical
  let T : Finset E := {1, β ^ j, β ^ 3}
  have h0j : (1 : E) ≠ β ^ j := by
    intro h
    have hinj := hβ.pow_inj (i := 0) (j := j) (by decide) (by omega) (by simpa [pow_zero] using h)
    omega
  have h03 : (1 : E) ≠ β ^ 3 := by
    intro h
    have hinj := hβ.pow_inj (i := 0) (j := 3) (by decide) (by decide) (by simpa [pow_zero] using h)
    omega
  have hj3 : β ^ j ≠ β ^ 3 := by
    intro h
    have hinj := hβ.pow_inj (i := j) (j := 3) (by omega) (by decide) h
    omega
  have hTcard : T.card = 3 := by simp [T, h0j, h03, hj3]
  have hsumT : ∑ a ∈ T, a = 0 := by
    simp only [T, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      h0j, h03, hj3, or_self, not_false_eq_true, Finset.sum_singleton]
    linear_combination hz
  have hsumT2 : ∑ a ∈ T, a ^ 2 = 0 := by
    have hsq := sum_sq_three_eq_zero h2E hz
    simp only [T, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h0j, h03, hj3,
      or_self, not_false_eq_true, Finset.sum_singleton]
    linear_combination hsq
  have hβ7 : β ^ 7 = 1 := hβ.pow_eq_one
  have hle := Coding.hammingMinDist_bchCode_le_of_finset_roots (ZMod 2) hβ (δ := 3) (b := 1)
    (T := T) (by simp [T]) (fun a ha ↦ by
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · simp
      · rw [← pow_mul, mul_comm j 7, pow_mul, hβ7, one_pow]
      · rw [← pow_mul, mul_comm 3 7, pow_mul, hβ7, one_pow])
    fun k hk ↦ by
      interval_cases k
      · rw [show ((1 + (0 : ℕ) : ℤ) : ZMod 7).val = 1 by decide]
        simpa using hsumT
      · rw [show ((1 + (1 : ℕ) : ℤ) : ZMod 7).val = 2 by decide]
        exact hsumT2
  exact hle.trans_eq hTcard

/-- Concrete `[7, 4, 3]_2` BCH witness: over any field extension `E / ZMod 2` containing a
primitive `7`-th root of unity `β`, `bchCode (ZMod 2) 7 β 3 1` has dimension `4` and minimum
Hamming distance `3`. -/
theorem Coding.bchCode_seven_three_parameters {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {β : E} (hβ : IsPrimitiveRoot β 7) :
    Module.finrank (ZMod 2) (Coding.bchCode (ZMod 2) 7 β 3 1) = 4 ∧
      (Coding.bchCode (ZMod 2) 7 β 3 1 : Set (Fin 7 → ZMod 2)).hammingMinDist = 3 := by
  have hdef : #(Coding.bchDefiningSet (Fintype.card (ZMod 2)) 7 3 1) = 3 := by
    rw [ZMod.card, Coding.bchDefiningSet_two_three_one (by decide)]
    have hcoset : ZMod.cyclotomicCoset 7 2 1 = ({1, 2, 4} : Finset (ZMod 7)) := by
      ext x
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        rw [ZMod.cyclotomicCoset_def, Finset.mem_image] at hx
        rcases hx with ⟨k, hk, rfl⟩
        rw [Finset.mem_range] at hk
        interval_cases k <;> decide
      · rintro (rfl | rfl | rfl)
        · exact ZMod.mem_cyclotomicCoset.mpr ⟨0, by decide⟩
        · exact ZMod.mem_cyclotomicCoset.mpr ⟨1, by decide⟩
        · exact ZMod.mem_cyclotomicCoset.mpr ⟨2, by decide⟩
    rw [hcoset]
    simp [show (1 : ZMod 7) ≠ 2 by decide, show (1 : ZMod 7) ≠ 4 by decide,
      show (2 : ZMod 7) ≠ 4 by decide]
  have hdim : Module.finrank (ZMod 2) (Coding.bchCode (ZMod 2) 7 β 3 1) = 4 := by
    rw [Coding.finrank_bchCode (ZMod 2) hβ 3 1, hdef]
  refine ⟨hdim, ?_⟩
  have hne : Coding.bchCode (ZMod 2) 7 β 3 1 ≠ ⊥ := by
    intro h0; rw [h0, finrank_bot] at hdim; omega
  have hlb := Coding.bch_le_hammingMinDist_bchCode (ZMod 2) hβ hne
  have h2E : (2 : E) = 0 := by
    calc (2 : E) = algebraMap (ZMod 2) E 2 := (map_ofNat (algebraMap (ZMod 2) E) 2).symm
      _ = algebraMap (ZMod 2) E 0 := by rw [show (2 : ZMod 2) = 0 by decide]
      _ = 0 := map_zero _
  have hβ7 : β ^ 7 = 1 := hβ.pow_eq_one
  have hβ_ne1 : β - 1 ≠ 0 := sub_ne_zero.mpr (hβ.ne_one (by decide))
  have hprod : (1 + β + β ^ 3) * (1 + β ^ 2 + β ^ 3) = 0 := by
    apply mul_left_cancel₀ hβ_ne1
    rw [mul_zero]
    linear_combination hβ7 + (β ^ 4 - β ^ 3) * h2E
  have hub : (Coding.bchCode (ZMod 2) 7 β 3 1 : Set (Fin 7 → ZMod 2)).hammingMinDist ≤ 3 := by
    rcases mul_eq_zero.mp hprod with hz | hz
    · exact hammingMinDist_bchCode_seven_le_three hβ h2E (j := 1) (by decide) (by decide)
        (by simpa [pow_one] using hz)
    · exact hammingMinDist_bchCode_seven_le_three hβ h2E (j := 2) (by decide) (by decide) hz
  exact le_antisymm hub hlb

end ConcreteWitnesses
