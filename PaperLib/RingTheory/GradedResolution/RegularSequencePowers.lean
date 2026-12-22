module

public import PaperLib.RingTheory.GradedResolution.KoszulResolution
public import PaperLib.RingTheory.GradedResolution.PolynomialBetti
public import PaperLib.RingTheory.Regular.ColonPower
public import PaperLib.RingTheory.Regular.Permutability

import Mathlib.RingTheory.Finiteness.Prod
import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.MvPolynomial.RegularSequence

/-!
# Regularity and Projective Dimension of Powers of Homogeneous Regular Sequences

Over a field `k` and finite variable type `V`, let `u : Fin r → MvPolynomial V k` be a weakly
regular sequence of homogeneous polynomials of positive degrees `d : Fin r → ℕ` (`∀ i, 1 ≤ d i`),
and let `I := Ideal.span (Set.range u)`. Building on
`PaperLib.RingTheory.GradedResolution.{PolynomialBetti,KoszulResolution}` and
`PaperLib.RingTheory.Regular.{Permutability,ColonPower}`, this module develops:

1. **Permutation invariance of positive-degree homogeneous regular sequences** in
   `MvPolynomial V k` (`isWeaklyRegular_of_perm_mvPolynomialGrade`,
   `isWeaklyRegular_ofFn_comp_perm`, `isRegular_ofFn_comp_perm`) and ideal-span invariance.
2. **Exact power-colon and intersection identities** for regular sequences:
   `(J ^ t).colon {b} = J ^ t` (`colon_pow_singleton_eq_self_of_isWeaklyRegular_append`),
   `(Ideal.span {b} * I ^ (t - 1)) ⊓ J ^ t = Ideal.span {b} * J ^ t`
   (`span_singleton_mul_pow_inf_pow`), and `(J ⊔ Ideal.span {b}) ^ t =
   J ^ t ⊔ Ideal.span {b} * (J ⊔ Ideal.span {b}) ^ (t - 1)` (`sup_span_singleton_pow_eq`).
3. **Categorical binary biproduct (`M ⊞ N`) and Mayer–Vietoris ideal calculus** in
   `GradedModuleCat (mvPolynomialGrade V k)`: exact additivity of `polyBetti` and
   `polyBettiSeries` and `max`-laws for `polyReg` and `polyPd` on `M ⊞ N`, together with the short
   exact sequence `0 → A ⊓ B → A ⊞ B → A ⊔ B → 0` (`mayerVietorisIdealShortComplex`).
4. **Weighted Koszul `t = 1` formulas**: exact `polyBetti`, `polyPd`, and `polyReg` formulas for
   `quotientIdealObj V k I hI` and `ofIdealObj V k I hI`.
5. **Beyarslan–Hà–Trung / Xu–Zhu–Wang–Zhang Regular-Sequence Power Regularity Theorem**:
   for `1 ≤ r`, `1 ≤ t`, and `w = Finset.univ.sup d`,
   `polyReg (ofIdealObj V k (I ^ t) _) = (∑ i, (d i : ℤ)) - (r - 1) + (t - 1) * w`
   (`polyReg_pow_of_isWeaklyRegular`) and its quotient form
   `polyReg (quotientIdealObj V k (I ^ t) _) = (∑ i, (d i : ℤ)) - r + (t - 1) * w`,
   verified on `![X 0 ^ 2, X 1 ^ 3]` in `MvPolynomial (Fin 2) ℚ` (`t = 2`, `polyReg = 7`).

## Main declarations

* `TauCeti.isWeaklyRegular_of_perm_mvPolynomialGrade`,
  `TauCeti.isRegular_of_perm_mvPolynomialGrade`, `TauCeti.isWeaklyRegular_ofFn_comp_perm`,
  `TauCeti.isRegular_ofFn_comp_perm`, `TauCeti.span_range_comp_perm`.
* `TauCeti.colon_pow_singleton_eq_self_of_isWeaklyRegular_append`,
  `TauCeti.span_singleton_mul_pow_inf_pow`, `TauCeti.sup_span_singleton_pow_eq`.
* `TauCeti.polyBetti_biprod`, `TauCeti.polyBettiSeries_biprod`, `TauCeti.polyReg_biprod`,
  `TauCeti.polyPd_biprod`, `TauCeti.mayerVietorisIdealShortComplex`,
  `TauCeti.mayerVietorisIdealShortComplex_shortExact`.
* `TauCeti.polyBetti_quotientIdealObj_of_isWeaklyRegular`,
  `TauCeti.polyPd_quotientIdealObj_of_isWeaklyRegular`,
  `TauCeti.polyPd_ofIdealObj_of_isWeaklyRegular`,
  `TauCeti.polyReg_quotientIdealObj_of_isWeaklyRegular`,
  `TauCeti.polyReg_ofIdealObj_of_isWeaklyRegular`.
* `TauCeti.polyReg_pow_of_isWeaklyRegular`,
  `TauCeti.polyReg_quotient_pow_of_isWeaklyRegular`,
  `TauCeti.witness_finTwo_rat_regularSequence_sq`.
-/

@[expose] public section

open scoped BigOperators DirectSum
namespace TauCeti
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits RingTheory.Sequence

/-! ### 1. Permutation invariance of homogeneous regular sequences in `MvPolynomial V k` -/

section Permutability
universe uV uk
variable {V : Type uV} {k : Type uk} [CommRing k]
attribute [local instance] mvPolynomialGradedAlgebra

/-- Over any commutative ring `k`, weak regularity of a list of positive-degree homogeneous
polynomials in `MvPolynomial V k` is invariant under arbitrary list permutations. -/
theorem isWeaklyRegular_of_perm_mvPolynomialGrade {rs rs' : List (MvPolynomial V k)}
    (h : IsWeaklyRegular (MvPolynomial V k) rs) (hperm : rs.Perm rs')
    (hrs : ∀ f ∈ rs, ∃ d : ℕ, 1 ≤ d ∧ f ∈ mvPolynomialGrade V k d) :
    IsWeaklyRegular (MvPolynomial V k) rs' := by
  let _ : GradedAlgebra (MvPolynomial.homogeneousSubmodule V k) :=
    MvPolynomial.gradedAlgebra (σ := V) (R := k)
  refine h.of_perm_of_gradedRing (MvPolynomial.homogeneousSubmodule V k) hperm fun f hf ↦ ?_
  obtain ⟨d, hd1, hfd⟩ := hrs f hf
  rw [mvPolynomialGrade_natCast] at hfd
  exact ⟨d, hd1, hfd⟩

/-- Over any commutative ring `k`, regularity of a list of positive-degree homogeneous polynomials
in `MvPolynomial V k` is invariant under arbitrary list permutations. -/
theorem isRegular_of_perm_mvPolynomialGrade {rs rs' : List (MvPolynomial V k)}
    (h : IsRegular (MvPolynomial V k) rs) (hperm : rs.Perm rs')
    (hrs : ∀ f ∈ rs, ∃ d : ℕ, 1 ≤ d ∧ f ∈ mvPolynomialGrade V k d) :
    IsRegular (MvPolynomial V k) rs' := by
  let _ : GradedAlgebra (MvPolynomial.homogeneousSubmodule V k) :=
    MvPolynomial.gradedAlgebra (σ := V) (R := k)
  refine h.of_perm_of_gradedRing (MvPolynomial.homogeneousSubmodule V k) hperm fun f hf ↦ ?_
  obtain ⟨d, hd1, hfd⟩ := hrs f hf
  rw [mvPolynomialGrade_natCast] at hfd
  exact ⟨d, hd1, hfd⟩

/-- Over a nontrivial commutative ring `k`, a list of positive-degree homogeneous polynomials in
`MvPolynomial V k` is regular if and only if it is weakly regular. -/
theorem isRegular_iff_isWeaklyRegular_mvPolynomialGrade [Nontrivial k]
    {rs : List (MvPolynomial V k)}
    (hrs : ∀ f ∈ rs, ∃ d : ℕ, 1 ≤ d ∧ f ∈ mvPolynomialGrade V k d) :
    IsRegular (MvPolynomial V k) rs ↔ IsWeaklyRegular (MvPolynomial V k) rs := by
  let _ : GradedAlgebra (MvPolynomial.homogeneousSubmodule V k) :=
    MvPolynomial.gradedAlgebra (σ := V) (R := k)
  refine isRegular_iff_isWeaklyRegular_of_gradedRing (MvPolynomial.homogeneousSubmodule V k)
    fun f hf ↦ ?_
  obtain ⟨d, hd1, hfd⟩ := hrs f hf
  rw [mvPolynomialGrade_natCast] at hfd
  exact ⟨d, hd1, hfd⟩

/-- Reindexing a tuple `u : Fin r → MvPolynomial V k` of positive-degree homogeneous polynomials
along any permutation `σ : Equiv.Perm (Fin r)` preserves `IsWeaklyRegular`. -/
theorem isWeaklyRegular_ofFn_comp_perm {r : ℕ} {u : Fin r → MvPolynomial V k} {d : Fin r → ℕ}
    (hd : ∀ i, 1 ≤ d i) (hu : ∀ i, u i ∈ mvPolynomialGrade V k (d i))
    (hreg : IsWeaklyRegular (MvPolynomial V k) (List.ofFn u)) (σ : Equiv.Perm (Fin r)) :
    IsWeaklyRegular (MvPolynomial V k) (List.ofFn (u ∘ σ)) := by
  have hperm : (List.ofFn u).Perm (List.ofFn (u ∘ σ)) := by
    rw [List.ofFn_eq_map, List.ofFn_eq_map, ← List.map_map]
    exact (σ.map_finRange_perm.map u).symm
  refine isWeaklyRegular_of_perm_mvPolynomialGrade hreg hperm fun f hf ↦ ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
  exact ⟨d i, hd i, hu i⟩

/-- Reindexing a tuple `u : Fin r → MvPolynomial V k` of positive-degree homogeneous polynomials
along any permutation `σ : Equiv.Perm (Fin r)` preserves `IsRegular`. -/
theorem isRegular_ofFn_comp_perm {r : ℕ} {u : Fin r → MvPolynomial V k} {d : Fin r → ℕ}
    (hd : ∀ i, 1 ≤ d i) (hu : ∀ i, u i ∈ mvPolynomialGrade V k (d i))
    (hreg : IsRegular (MvPolynomial V k) (List.ofFn u)) (σ : Equiv.Perm (Fin r)) :
    IsRegular (MvPolynomial V k) (List.ofFn (u ∘ σ)) := by
  have hperm : (List.ofFn u).Perm (List.ofFn (u ∘ σ)) := by
    rw [List.ofFn_eq_map, List.ofFn_eq_map, ← List.map_map]
    exact (σ.map_finRange_perm.map u).symm
  refine isRegular_of_perm_mvPolynomialGrade hreg hperm fun f hf ↦ ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
  exact ⟨d i, hd i, hu i⟩

/-- Reindexing `u` by a permutation `σ : Equiv.Perm (Fin r)` leaves `Ideal.span (Set.range u)`
unchanged. -/
theorem span_range_comp_perm {R : Type*} [Semiring R] {r : ℕ} (u : Fin r → R)
    (σ : Equiv.Perm (Fin r)) :
    Ideal.span (Set.range (u ∘ σ)) = Ideal.span (Set.range u) := by
  rw [Set.range_comp, σ.surjective.range_eq, Set.image_univ]

end Permutability

/-! ### 2. Colon, intersection, and power-sum identities for regular sequences -/

section ColonAndPowerIdentities
variable {R : Type*} [CommRing R]

private lemma ideal_pow_mono {I J : Ideal R} (hIJ : J ≤ I) (n : ℕ) : J ^ n ≤ I ^ n := by
  induction n with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_succ]; exact Ideal.mul_mono ih hIJ

/-- **Power-colon identity for a weakly regular sequence**: if `rs' ++ [b]` is weakly `R`-regular,
then `((Ideal.ofList rs') ^ t).colon {b} = (Ideal.ofList rs') ^ t` for every `t : ℕ`. -/
theorem colon_pow_singleton_eq_self_of_isWeaklyRegular_append {rs' : List R} {b : R}
    (h : IsWeaklyRegular R (rs' ++ [b])) (t : ℕ) :
    ((Ideal.ofList rs') ^ t).colon ({b} : Set R) = (Ideal.ofList rs') ^ t := by
  have hsmul : IsSMulRegular (R ⧸ ((Ideal.ofList rs' ^ t) • (⊤ : Submodule R R))) (b ^ 1) :=
    h.isSMulRegular_quotient_ofList_pow t 1
  rw [pow_one, Ideal.smul_eq_mul, Ideal.mul_top, isSMulRegular_quotient_iff_mem_of_smul_mem]
    at hsmul
  refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] at hx
    exact hsmul x hx
  · rw [Submodule.mem_colon_singleton, smul_eq_mul]
    exact Ideal.mul_mem_right b _ hx

/-- For any ideals `J ≤ I`, element `b : R`, and `1 ≤ t`, if `(J ^ t).colon {b} = J ^ t`, then
`(Ideal.span {b} * I ^ (t - 1)) ⊓ J ^ t = Ideal.span {b} * J ^ t`. -/
theorem span_singleton_mul_pow_inf_pow_of_colon_eq_self {I J : Ideal R} {b : R} (hJI : J ≤ I)
    {t : ℕ} (ht : 1 ≤ t) (hcol : (J ^ t).colon ({b} : Set R) = J ^ t) :
    (Ideal.span {b} * I ^ (t - 1)) ⊓ J ^ t = Ideal.span {b} * J ^ t := by
  have hpow_le : J ^ t ≤ I ^ (t - 1) :=
    (Ideal.pow_le_pow_right (by omega)).trans (ideal_pow_mono hJI (t - 1))
  refine le_antisymm ?_ (le_inf (Ideal.mul_mono_right hpow_le) Ideal.mul_le_right)
  intro x hx
  obtain ⟨hxb, hxJ⟩ := Submodule.mem_inf.mp hx
  rw [Ideal.mem_span_singleton_mul] at hxb ⊢
  obtain ⟨z, _, rfl⟩ := hxb
  refine ⟨z, ?_, rfl⟩
  rw [← hcol, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
  exact hxJ

/-- **Exact intersection identity for regular sequences**: if `rs' ++ [b]` is weakly `R`-regular,
`J = Ideal.ofList rs'`, `J ≤ I`, and `1 ≤ t`, then
`(Ideal.span {b} * I ^ (t - 1)) ⊓ J ^ t = Ideal.span {b} * J ^ t`. -/
theorem span_singleton_mul_pow_inf_pow {rs' : List R} {b : R} {I : Ideal R}
    (h : IsWeaklyRegular R (rs' ++ [b])) (hJI : Ideal.ofList rs' ≤ I) {t : ℕ} (ht : 1 ≤ t) :
    (Ideal.span {b} * I ^ (t - 1)) ⊓ (Ideal.ofList rs') ^ t =
      Ideal.span {b} * (Ideal.ofList rs') ^ t :=
  span_singleton_mul_pow_inf_pow_of_colon_eq_self hJI ht
    (colon_pow_singleton_eq_self_of_isWeaklyRegular_append h t)

/-- **Power-sum decomposition**: for any ideal `J : Ideal R`, element `b : R`, and `1 ≤ t`,
`(J ⊔ Ideal.span {b}) ^ t = J ^ t ⊔ Ideal.span {b} * (J ⊔ Ideal.span {b}) ^ (t - 1)`. -/
theorem sup_span_singleton_pow_eq (J : Ideal R) (b : R) {t : ℕ} (ht : 1 ≤ t) :
    (J ⊔ Ideal.span {b}) ^ t =
      J ^ t ⊔ Ideal.span {b} * (J ⊔ Ideal.span {b}) ^ (t - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [Nat.add_sub_cancel]
  induction k with
  | zero => simp only [Nat.zero_add, pow_one, pow_zero, Ideal.one_eq_top, Ideal.mul_top]
  | succ m ih =>
      calc
        (J ⊔ Ideal.span {b}) ^ (m + 1 + 1)
            = (J ⊔ Ideal.span {b}) ^ (m + 1) * (J ⊔ Ideal.span {b}) := pow_succ _ (m + 1)
        _ = (J ^ (m + 1) ⊔ Ideal.span {b} * (J ⊔ Ideal.span {b}) ^ m) *
              (J ⊔ Ideal.span {b}) := by rw [ih (Nat.succ_pos m)]
        _ = J ^ (m + 1) * J ⊔ J ^ (m + 1) * Ideal.span {b} ⊔
              (Ideal.span {b} * (J ⊔ Ideal.span {b}) ^ m) * (J ⊔ Ideal.span {b}) := by
            rw [Ideal.sup_mul, Ideal.mul_sup, sup_assoc]
        _ = J ^ (m + 1 + 1) ⊔
              (J ^ (m + 1) * Ideal.span {b} ⊔
                Ideal.span {b} * (J ⊔ Ideal.span {b}) ^ (m + 1)) := by
            rw [← pow_succ J (m + 1), mul_assoc, ← pow_succ (J ⊔ Ideal.span {b}) m, sup_assoc]
        _ = J ^ (m + 1 + 1) ⊔ Ideal.span {b} * (J ⊔ Ideal.span {b}) ^ (m + 1) := by
            congr 1
            refine sup_eq_right.mpr ?_
            rw [mul_comm (J ^ (m + 1)) (Ideal.span {b})]
            exact Ideal.mul_mono_right (ideal_pow_mono le_sup_left (m + 1))

end ColonAndPowerIdentities

/-! ### 3. Categorical binary biproducts (`M ⊞ N`) and Mayer–Vietoris ideal SES -/

section BiproductAndMayerVietoris
universe u
variable {V : Type u} {k : Type u} [Field k]
attribute [local instance] mvPolynomialGradedAlgebra

private noncomputable def biprodLinearEquivProd
    (M N : GradedModuleCat.{u} (mvPolynomialGrade V k)) :
    ↥(M ⊞ N) ≃ₗ[MvPolynomial V k] ↥M × ↥N where
  toLinearMap := (biprod.fst : M ⊞ N ⟶ M).hom.prod (biprod.snd : M ⊞ N ⟶ N).hom
  invFun p := (biprod.inl : M ⟶ M ⊞ N).hom p.1 + (biprod.inr : N ⟶ M ⊞ N).hom p.2
  left_inv y :=
    LinearMap.congr_fun
      (congrArg GradedModuleCat.Hom.hom
        (biprod.total :
          (biprod.fst : M ⊞ N ⟶ M) ≫ biprod.inl + biprod.snd ≫ biprod.inr = 𝟙 (M ⊞ N))) y
  right_inv := fun ⟨a, b⟩ ↦ by
    have h11 : (biprod.fst : M ⊞ N ⟶ M).hom ((biprod.inl : M ⟶ M ⊞ N).hom a) = a :=
      LinearMap.congr_fun (congrArg GradedModuleCat.Hom.hom
        (biprod.inl_fst : (biprod.inl : M ⟶ M ⊞ N) ≫ biprod.fst = 𝟙 M)) a
    have h12 : (biprod.fst : M ⊞ N ⟶ M).hom ((biprod.inr : N ⟶ M ⊞ N).hom b) = 0 :=
      LinearMap.congr_fun (congrArg GradedModuleCat.Hom.hom
        (biprod.inr_fst : (biprod.inr : N ⟶ M ⊞ N) ≫ biprod.fst = 0)) b
    have h21 : (biprod.snd : M ⊞ N ⟶ N).hom ((biprod.inl : M ⟶ M ⊞ N).hom a) = 0 :=
      LinearMap.congr_fun (congrArg GradedModuleCat.Hom.hom
        (biprod.inl_snd : (biprod.inl : M ⟶ M ⊞ N) ≫ biprod.snd = 0)) a
    have h22 : (biprod.snd : M ⊞ N ⟶ N).hom ((biprod.inr : N ⟶ M ⊞ N).hom b) = b :=
      LinearMap.congr_fun (congrArg GradedModuleCat.Hom.hom
        (biprod.inr_snd : (biprod.inr : N ⟶ M ⊞ N) ≫ biprod.snd = 𝟙 N)) b
    refine Prod.ext ?_ ?_
    · change (biprod.fst : M ⊞ N ⟶ M).hom
          ((biprod.inl : M ⟶ M ⊞ N).hom a + (biprod.inr : N ⟶ M ⊞ N).hom b) = a
      rw [map_add, h11, h12, add_zero]
    · change (biprod.snd : M ⊞ N ⟶ N).hom
          ((biprod.inl : M ⟶ M ⊞ N).hom a + (biprod.inr : N ⟶ M ⊞ N).hom b) = b
      rw [map_add, h21, h22, zero_add]

/-- The binary biproduct of two finitely generated graded modules over `MvPolynomial V k` is
finitely generated. -/
instance instModuleFiniteBiprod (M N : GradedModuleCat.{u} (mvPolynomialGrade V k))
    [Module.Finite (MvPolynomial V k) M] [Module.Finite (MvPolynomial V k) N] :
    Module.Finite (MvPolynomial V k) (M ⊞ N : GradedModuleCat.{u} (mvPolynomialGrade V k)) :=
  Module.Finite.equiv (biprodLinearEquivProd M N).symm

private noncomputable def extBiprodLinearEquiv
    (M N Y : GradedModuleCat.{u} (mvPolynomialGrade V k)) (i : ℕ) :
    Ext.{u} (M ⊞ N) Y i ≃ₗ[k] Ext.{u} M Y i × Ext.{u} N Y i where
  toAddEquiv := Ext.biprodAddEquiv
  map_smul' _ _ :=
    Prod.ext (by simp [Ext.biprodAddEquiv]) (by simp [Ext.biprodAddEquiv])

/-- Graded `Ext` out of `M ⊞ N` splits `k`-linearly as the product of graded `Ext` out of `M` and
`N`. -/
noncomputable def gradedExtBiprodEquiv (M N : GradedModuleCat.{u} (mvPolynomialGrade V k))
    (i : ℕ) (j : ℤ) :
    GradedExt.{u} (GradedModuleCat.shift (mvPolynomialGrade V k)) (M ⊞ N)
        (mvPolynomialResidueObj V k) i j ≃ₗ[k]
      GradedExt.{u} (GradedModuleCat.shift (mvPolynomialGrade V k)) M
          (mvPolynomialResidueObj V k) i j ×
        GradedExt.{u} (GradedModuleCat.shift (mvPolynomialGrade V k)) N
          (mvPolynomialResidueObj V k) i j where
  toAddEquiv := Ext.biprodAddEquiv
  map_smul' _ _ :=
    Prod.ext (by simp [Ext.biprodAddEquiv]) (by simp [Ext.biprodAddEquiv])

/-- **Additivity of graded Betti numbers on binary biproducts**:
`polyBetti (M ⊞ N) i j = polyBetti M i j + polyBetti N i j`. -/
@[simp]
theorem polyBetti_biprod [Finite V] (M N : GradedModuleCat.{u} (mvPolynomialGrade V k))
    [Module.Finite (MvPolynomial V k) M] [Module.Finite (MvPolynomial V k) N] (i : ℕ) (j : ℤ) :
    polyBetti (M ⊞ N) i j = polyBetti M i j + polyBetti N i j := by
  have := ((GradedModuleCat.isGradedExtInternallyFinite_of_finite.{u} M
    (mvPolynomialResidueObj V k)).finiteLaurentSupport i).finiteDimensional j
  have := ((GradedModuleCat.isGradedExtInternallyFinite_of_finite.{u} N
    (mvPolynomialResidueObj V k)).finiteLaurentSupport i).finiteDimensional j
  change Module.finrank k (Ext.{u} (M ⊞ N) _ i) = _
  rw [(extBiprodLinearEquiv M N _ i).finrank_eq, Module.finrank_prod]
  rfl

/-- **Additivity of `polyBettiSeries` on binary biproducts**. -/
@[simp]
theorem polyBettiSeries_biprod [Finite V] (M N : GradedModuleCat.{u} (mvPolynomialGrade V k))
    [Module.Finite (MvPolynomial V k) M] [Module.Finite (MvPolynomial V k) N] :
    polyBettiSeries (M ⊞ N) = polyBettiSeries M + polyBettiSeries N := by
  ext ⟨m, j⟩
  rw [AddMonoidAlgebra.coeff_add, add_apply, coeff_polyBettiSeries, coeff_polyBettiSeries,
    coeff_polyBettiSeries]
  split_ifs with hm
  · exact polyBetti_biprod M N m.toNat j
  · rfl

/-- **Regularity of a binary biproduct**: `polyReg (M ⊞ N) = max (polyReg M) (polyReg N)`. -/
@[simp]
theorem polyReg_biprod [Finite V] (M N : GradedModuleCat.{u} (mvPolynomialGrade V k))
    [Module.Finite (MvPolynomial V k) M] [Module.Finite (MvPolynomial V k) N] :
    polyReg (M ⊞ N) = max (polyReg M) (polyReg N) := by
  rw [polyReg_def, polyBettiSeries_biprod, Bigraded.regularity_add, ← polyReg_def, ← polyReg_def]

/-- **Projective dimension of a binary biproduct**: `polyPd (M ⊞ N) = max (polyPd M) (polyPd N)`.
-/
@[simp]
theorem polyPd_biprod [Finite V] (M N : GradedModuleCat.{u} (mvPolynomialGrade V k))
    [Module.Finite (MvPolynomial V k) M] [Module.Finite (MvPolynomial V k) N] :
    polyPd (M ⊞ N) = max (polyPd M) (polyPd N) := by
  have hbot (X : GradedModuleCat.{u} (mvPolynomialGrade V k))
      [Module.Finite (MvPolynomial V k) X] :
      polyPd X = ⊥ ↔ ∀ (i : ℕ) (j : ℤ), polyBetti X i j = 0 := by
    rw [polyPd_eq_bot_iff, ← polyReg_eq_bot_iff, ← le_bot_iff, polyReg_le_withBot_iff]
    exact ⟨fun h i j ↦ h i j (WithBot.bot_lt_coe _), fun h i j _ ↦ h i j⟩
  have hle (r : WithBot ℕ) : polyPd (M ⊞ N) ≤ r ↔ max (polyPd M) (polyPd N) ≤ r := by
    rw [max_le_iff]
    cases r with
    | bot =>
        simp only [le_bot_iff, hbot, polyBetti_biprod, Nat.add_eq_zero_iff]
        exact ⟨fun h ↦ ⟨fun i j ↦ (h i j).1, fun i j ↦ (h i j).2⟩,
          fun ⟨h1, h2⟩ i j ↦ ⟨h1 i j, h2 i j⟩⟩
    | coe d =>
        change polyPd (M ⊞ N) ≤ (d : WithBot ℕ) ↔
          polyPd M ≤ (d : WithBot ℕ) ∧ polyPd N ≤ (d : WithBot ℕ)
        simp only [polyPd_le_iff, polyBetti_biprod, Nat.add_eq_zero_iff]
        exact ⟨fun h ↦ ⟨fun i hi j ↦ (h i hi j).1, fun i hi j ↦ (h i hi j).2⟩,
          fun ⟨h1, h2⟩ i hi j ↦ ⟨h1 i hi j, h2 i hi j⟩⟩
  exact le_antisymm ((hle _).mpr le_rfl) ((hle _).mp le_rfl)

/-- Canonical degree-`0` inclusion `ofIdealObj V k I hI ⟶ ofIdealObj V k J hJ` for `I ≤ J`. -/
noncomputable def ofIdealInclusion {I J : Ideal (MvPolynomial V k)} (hIJ : I ≤ J)
    (hI : I.IsHomogeneous (mvPolynomialGrade V k))
    (hJ : J.IsHomogeneous (mvPolynomialGrade V k)) :
    ofIdealObj V k I hI ⟶ ofIdealObj V k J hJ :=
  GradedModuleCat.ofHom (Submodule.inclusion hIJ) <|
    LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by
      rw [add_zero, GradedModuleCat.mem_ofIdeal_piece_iff]
      exact (GradedModuleCat.mem_ofIdeal_piece_iff hI).mp hx

/-- **Mayer–Vietoris short complex for homogeneous ideals**:
`0 → A ⊓ B → A ⊞ B → A ⊔ B → 0`, with `biprod.lift ι₁ (-ι₂)` and `biprod.desc j₁ j₂`. -/
noncomputable abbrev mayerVietorisIdealShortComplex {A B : Ideal (MvPolynomial V k)}
    (hA : A.IsHomogeneous (mvPolynomialGrade V k))
    (hB : B.IsHomogeneous (mvPolynomialGrade V k)) :
    ShortComplex (GradedModuleCat.{u} (mvPolynomialGrade V k)) :=
  ShortComplex.mk
    (biprod.lift
      (ofIdealInclusion (inf_le_left : A ⊓ B ≤ A) (hA.inf hB) hA)
      (-ofIdealInclusion (inf_le_right : A ⊓ B ≤ B) (hA.inf hB) hB))
    (biprod.desc
      (ofIdealInclusion (le_sup_left : A ≤ A ⊔ B) hA (hA.sup hB))
      (ofIdealInclusion (le_sup_right : B ≤ A ⊔ B) hB (hA.sup hB)))
    (by
      rw [biprod.lift_desc, Preadditive.neg_comp]
      refine GradedModuleCat.hom_ext <| LinearMap.ext fun x ↦ ?_
      change (⟨x.val, _⟩ : ↥(A ⊔ B)) + -(⟨x.val, _⟩ : ↥(A ⊔ B)) = 0
      exact add_neg_cancel _)

/-- The Mayer–Vietoris ideal short complex `0 → A ⊓ B → A ⊞ B → A ⊔ B → 0` is short exact. -/
theorem mayerVietorisIdealShortComplex_shortExact {A B : Ideal (MvPolynomial V k)}
    (hA : A.IsHomogeneous (mvPolynomialGrade V k))
    (hB : B.IsHomogeneous (mvPolynomialGrade V k)) :
    (mayerVietorisIdealShortComplex hA hB).ShortExact := by
  let S := mayerVietorisIdealShortComplex hA hB
  let MA := ofIdealObj V k A hA
  let MB := ofIdealObj V k B hB
  let e : ↥(MA ⊞ MB) ≃ₗ[MvPolynomial V k] ↥A × ↥B := biprodLinearEquivProd MA MB
  have he_f : ∀ x : ↥(A ⊓ B), e (S.f.hom x) =
      (⟨x.val, (Submodule.mem_inf.mp x.property).1⟩, -⟨x.val,
          (Submodule.mem_inf.mp x.property).2⟩) := by
    intro x
    have hf1 : S.f ≫ biprod.fst = ofIdealInclusion (inf_le_left : A ⊓ B ≤ A) (hA.inf hB) hA :=
      biprod.lift_fst _ _
    have hf2 : S.f ≫ biprod.snd = -ofIdealInclusion (inf_le_right : A ⊓ B ≤ B) (hA.inf hB) hB :=
      biprod.lift_snd _ _
    exact Prod.ext
      (LinearMap.congr_fun (congrArg GradedModuleCat.Hom.hom hf1) x)
      (LinearMap.congr_fun (congrArg GradedModuleCat.Hom.hom hf2) x)
  have he_g : ∀ y : ↥(MA ⊞ MB),
      S.g.hom y = ⟨(e y).1.val +
          (e y).2.val, Submodule.add_mem_sup (e y).1.property (e y).2.property⟩ := by
    intro y
    have hsum : y = (biprod.inl : MA ⟶ MA ⊞ MB).hom (e y).1 +
        (biprod.inr : MB ⟶ MA ⊞ MB).hom (e y).2 :=
      (e.symm_apply_apply y).symm
    have hg1 : biprod.inl ≫ S.g = ofIdealInclusion (le_sup_left : A ≤ A ⊔ B) hA (hA.sup hB) :=
      biprod.inl_desc _ _
    have hg2 : biprod.inr ≫ S.g = ofIdealInclusion (le_sup_right : B ≤ A ⊔ B) hB (hA.sup hB) :=
      biprod.inr_desc _ _
    have hl : S.g.hom ((biprod.inl : MA ⟶ MA ⊞ MB).hom (e y).1) =
        (ofIdealInclusion (le_sup_left : A ≤ A ⊔ B) hA (hA.sup hB)).hom (e y).1 :=
      LinearMap.congr_fun (congrArg GradedModuleCat.Hom.hom hg1) (e y).1
    have hr : S.g.hom ((biprod.inr : MB ⟶ MA ⊞ MB).hom (e y).2) =
        (ofIdealInclusion (le_sup_right : B ≤ A ⊔ B) hB (hA.sup hB)).hom (e y).2 :=
      LinearMap.congr_fun (congrArg GradedModuleCat.Hom.hom hg2) (e y).2
    conv_lhs => rw [hsum]
    rw [map_add, hl, hr]
    rfl
  refine
    { exact := GradedModuleCat.exact_iff.mpr fun y ↦ ?_
      mono_f := (GradedModuleCat.mono_iff_injective S.f).mpr fun x₁ x₂ h ↦ ?_
      epi_g := (GradedModuleCat.epi_iff_surjective S.g).mpr fun z ↦ ?_ }
  · rw [he_g y, Subtype.ext_iff]
    change (e y).1.val + (e y).2.val = 0 ↔ ∃ x : ↥(A ⊓ B), S.f.hom x = y
    refine ⟨fun hsum ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · have hy2 : (e y).2.val = -(e y).1.val := eq_neg_of_add_eq_zero_right hsum
      have hmemB : (e y).1.val ∈ B := by simpa [hy2] using B.neg_mem (e y).2.property
      refine ⟨⟨(e y).1.val, Submodule.mem_inf.mpr ⟨(e y).1.property, hmemB⟩⟩, ?_⟩
      apply e.injective
      rw [he_f]
      exact Prod.ext (Subtype.ext rfl) (Subtype.ext hy2.symm)
    · rw [← hx, he_f]
      exact add_neg_cancel x.val
  · have h' := congrArg e h
    rw [he_f, he_f] at h'
    exact Subtype.ext (congrArg (fun p : ↥A × ↥B ↦ p.1.val) h')
  · obtain ⟨a, haA, b, hbB, hab⟩ := Submodule.mem_sup.mp z.property
    refine ⟨e.symm (⟨a, haA⟩, ⟨b, hbB⟩), ?_⟩
    rw [he_g, e.apply_symm_apply]
    exact Subtype.ext hab

end BiproductAndMayerVietoris

/-! ### 4. Weighted Koszul `t = 1` formulas for `polyBetti`, `polyPd`, and `polyReg` -/

section KoszulBaseCase
universe u
variable {V : Type u} {k : Type u} [Field k]
attribute [local instance] mvPolynomialGradedAlgebra

/-- Homogeneity of `Ideal.span (Set.range u)` for homogeneous `u i ∈ mvPolynomialGrade V k (d i)`.
-/
theorem isHomogeneous_span_range_of_mem_mvPolynomialGrade {r : ℕ}
    {u : Fin r → MvPolynomial V k} {d : Fin r → ℕ}
    (hu : ∀ i, u i ∈ mvPolynomialGrade V k (d i)) :
    (Ideal.span (Set.range u)).IsHomogeneous (mvPolynomialGrade V k) :=
  Ideal.homogeneous_span _ _ (by rintro _ ⟨i, rfl⟩; exact ⟨d i, hu i⟩)

private theorem span_range_ne_top_of_pos_deg {r : ℕ} {u : Fin r → MvPolynomial V k}
    {d : Fin r → ℕ} (hd : ∀ i, 1 ≤ d i) (hu : ∀ i, u i ∈ mvPolynomialGrade V k (d i)) :
    Ideal.span (Set.range u) ≠ ⊤ := by
  have hle : Ideal.span (Set.range u) ≤ idealOfVars V k := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have hui := hu i
    have hdi : 1 ≤ d i := hd i
    rw [mvPolynomialGrade_natCast, MvPolynomial.mem_homogeneousSubmodule] at hui
    change u i ∈ MvPolynomial.idealOfVars V k
    rw [← MvPolynomial.ker_constantCoeff, RingHom.mem_ker, MvPolynomial.constantCoeff_eq]
    exact hui.coeff_eq_zero (by simpa using (Nat.pos_iff_ne_zero.mp hdi).symm)
  exact fun htop ↦ (idealOfVars_isMaximal V k).ne_top (top_unique (htop ▸ hle))

private theorem entry_ne_zero_of_isWeaklyRegular {r : ℕ} {u : Fin r → MvPolynomial V k}
    {d : Fin r → ℕ} (hd : ∀ i, 1 ≤ d i) (hu : ∀ i, u i ∈ mvPolynomialGrade V k (d i))
    (hreg : IsWeaklyRegular (MvPolynomial V k) (List.ofFn u)) (i : Fin r) :
    u i ≠ 0 := by
  let σ : Equiv.Perm (Fin r) := Equiv.swap i ⟨0, i.pos⟩
  have hreg' := isWeaklyRegular_ofFn_comp_perm hd hu hreg σ
  obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero i.pos.ne'
  subst hk'
  rw [List.ofFn_succ, isWeaklyRegular_cons_iff] at hreg'
  intro hzero
  have hz : (u ∘ σ) 0 = 0 := by
    change u (Equiv.swap i 0 0) = 0
    rw [Equiv.swap_apply_right]
    exact hzero
  exact one_ne_zero (hreg'.1 (by dsimp only; rw [smul_eq_mul, smul_eq_mul, hz, zero_mul, zero_mul]))

private theorem span_range_ne_bot_of_isWeaklyRegular {r : ℕ} (hr : 1 ≤ r)
    {u : Fin r → MvPolynomial V k} {d : Fin r → ℕ} (hd : ∀ i, 1 ≤ d i)
    (hu : ∀ i, u i ∈ mvPolynomialGrade V k (d i))
    (hreg : IsWeaklyRegular (MvPolynomial V k) (List.ofFn u)) :
    Ideal.span (Set.range u) ≠ ⊥ := by
  let i₀ : Fin r := ⟨0, hr⟩
  have hu0 : u i₀ ≠ 0 := entry_ne_zero_of_isWeaklyRegular hd hu hreg i₀
  exact fun hbot ↦ hu0 ((Submodule.eq_bot_iff _).mp hbot _ (Ideal.subset_span ⟨i₀, rfl⟩))

/-- **Exact graded Betti numbers of `S ⧸ (u_1, ..., u_r)`** via the minimal graded Koszul
resolution: `polyBetti (S ⧸ I) i j` counts the `i`-element subsets of `Fin r` of total weight `j`.
-/
theorem polyBetti_quotientIdealObj_of_isWeaklyRegular {r : ℕ}
    {u : Fin r → MvPolynomial V k} {d : Fin r → ℕ}
    (hd : ∀ i, 1 ≤ d i) (hu : ∀ i, u i ∈ mvPolynomialGrade V k (d i))
    (hreg : IsWeaklyRegular (MvPolynomial V k) (List.ofFn u))
    (hI : (Ideal.span (Set.range u)).IsHomogeneous (mvPolynomialGrade V k))
    (i : ℕ) (j : ℤ) :
    polyBetti (quotientIdealObj V k (Ideal.span (Set.range u)) hI) i j =
      (Finset.univ.filter fun s : Set.powersetCard (Fin r) i ↦
        (∑ m ∈ s.val, (d m : ℤ)) = j).card := by
  let dℤ : Fin r → ℤ := fun m ↦ (d m : ℤ)
  have hd_pos : ∀ m, 0 < dℤ m := fun m ↦ Nat.cast_pos.mpr (hd m)
  let Qk := koszulQuotientObj (mvPolynomialGrade V k) dℤ u hu
  have eQ : Qk ≅ quotientIdealObj V k (Ideal.span (Set.range u)) hI :=
    GradedModuleCat.isoMk (LinearEquiv.refl (MvPolynomial V k) _) fun q y ↦ by
      rw [mem_quotientIdealGrading_piece_iff, mem_koszulQuotientGrading_piece_iff]
      rfl
  let res := gradedKoszulResolution (mvPolynomialGrade V k) dℤ u hu hreg
  have hmin : res.IsMinimal :=
    isMinimal_gradedKoszulResolution_of_pos (mvPolynomialGrade V k) dℤ u hu hreg hd_pos
  have eTerm : res.termObj (M := Qk) i ≅
      GradedModuleCat.free (mvPolynomialGrade V k) (koszulSubsetDeg dℤ (p := i)) :=
    koszulExteriorIsoFree (mvPolynomialGrade V k) dℤ i
  have hExtIso :
      Module.finrank k (GradedExt.{u} (GradedModuleCat.shift (mvPolynomialGrade V k)) Qk
        (mvPolynomialResidueObj V k) i j) =
      Module.finrank k (Ext.{u} Qk ((mvPolynomialResidueObj V k).shiftObj j) i) :=
    (extLinearEquivOfIso k (Iso.refl Qk)
      ((GradedModuleCat.shiftPowIso (mvPolynomialGrade V k) j).app
        (mvPolynomialResidueObj V k)) i).finrank_eq
  rw [← polyBetti_of_iso eQ i j, polyBetti_def, hExtIso,
    hmin.finrank_ext_shiftObj_of_iso_free_one eTerm
      (fun _ hq ↦ mvPolynomialResidueObj_piece_eq_bot V k hq)
      (finrank_mvPolynomialResidueObj V k) j]
  simp only [koszulSubsetDeg_apply, dℤ]

/-- **Koszul projective dimension of `S ⧸ I`**: `polyPd (quotientIdealObj V k I hI) = r`. -/
theorem polyPd_quotientIdealObj_of_isWeaklyRegular [Finite V] {r : ℕ}
    {u : Fin r → MvPolynomial V k} {d : Fin r → ℕ}
    (hd : ∀ i, 1 ≤ d i) (hu : ∀ i, u i ∈ mvPolynomialGrade V k (d i))
    (hreg : IsWeaklyRegular (MvPolynomial V k) (List.ofFn u))
    (hI : (Ideal.span (Set.range u)).IsHomogeneous (mvPolynomialGrade V k)) :
    polyPd (quotientIdealObj V k (Ideal.span (Set.range u)) hI) = (r : WithBot ℕ) := by
  apply le_antisymm
  · refine (polyPd_le_iff _ r).mpr fun i hi j ↦ ?_
    rw [polyBetti_quotientIdealObj_of_isWeaklyRegular hd hu hreg hI, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro s _
    have hle : s.val.card ≤ Fintype.card (Fin r) := Finset.card_le_univ s.val
    rw [Set.powersetCard.card_eq, Fintype.card_fin] at hle
    omega
  · let topSet : Set.powersetCard (Fin r) r :=
      Set.powersetCard.ofCard (s := Finset.univ) (by rw [Finset.card_univ, Fintype.card_fin])
    refine le_polyPd_of_polyBetti_ne_zero (i := r) (j := ∑ m : Fin r, (d m : ℤ)) ?_
    rw [polyBetti_quotientIdealObj_of_isWeaklyRegular hd hu hreg hI]
    exact Finset.card_ne_zero.mpr ⟨topSet, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

/-- **Koszul projective dimension of `I`** (`1 ≤ r`): `polyPd (ofIdealObj V k I hI) = r - 1`. -/
theorem polyPd_ofIdealObj_of_isWeaklyRegular [Finite V] {r : ℕ} (hr : 1 ≤ r)
    {u : Fin r → MvPolynomial V k} {d : Fin r → ℕ}
    (hd : ∀ i, 1 ≤ d i) (hu : ∀ i, u i ∈ mvPolynomialGrade V k (d i))
    (hreg : IsWeaklyRegular (MvPolynomial V k) (List.ofFn u))
    (hI : (Ideal.span (Set.range u)).IsHomogeneous (mvPolynomialGrade V k)) :
    polyPd (ofIdealObj V k (Ideal.span (Set.range u)) hI) = ((r - 1 : ℕ) : WithBot ℕ) := by
  have hadd := polyPd_ofIdealObj_add_one hI
    (span_range_ne_bot_of_isWeaklyRegular hr hd hu hreg) (span_range_ne_top_of_pos_deg hd hu)
  rw [polyPd_quotientIdealObj_of_isWeaklyRegular hd hu hreg hI] at hadd
  cases hp : polyPd (ofIdealObj V k (Ideal.span (Set.range u)) hI) with
  | bot => rw [hp] at hadd; exact absurd hadd WithBot.bot_ne_coe
  | coe m =>
      rw [hp, ← WithBot.coe_one, ← WithBot.coe_add] at hadd
      have hm : m + 1 = r := WithBot.coe_eq_coe.mp hadd
      exact congrArg (fun x : ℕ ↦ (x : WithBot ℕ)) (by omega)

/-- **Koszul Castelnuovo–Mumford regularity of `S ⧸ I`**:
`polyReg (quotientIdealObj V k I hI) = (∑ i, (d i : ℤ)) - r`. -/
theorem polyReg_quotientIdealObj_of_isWeaklyRegular [Finite V] {r : ℕ}
    {u : Fin r → MvPolynomial V k} {d : Fin r → ℕ}
    (hd : ∀ i, 1 ≤ d i) (hu : ∀ i, u i ∈ mvPolynomialGrade V k (d i))
    (hreg : IsWeaklyRegular (MvPolynomial V k) (List.ofFn u))
    (hI : (Ideal.span (Set.range u)).IsHomogeneous (mvPolynomialGrade V k)) :
    polyReg (quotientIdealObj V k (Ideal.span (Set.range u)) hI) =
      (((∑ i : Fin r, (d i : ℤ)) - (r : ℤ) : ℤ) : WithBot ℤ) := by
  apply le_antisymm
  · refine (polyReg_le_iff _ _).mpr fun i j hij ↦ ?_
    rw [polyBetti_quotientIdealObj_of_isWeaklyRegular hd hu hreg hI, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro s _ hsj
    subst hsj
    have hcard : s.val.card = i := Set.powersetCard.card_eq s
    have hcompl :
        (∑ m ∈ s.val, ((d m : ℤ) - 1)) ≤ ∑ m : Fin r, ((d m : ℤ) - 1) :=
      Finset.sum_le_univ_sum_of_nonneg fun m ↦ by have := hd m; omega
    have hsum_s : (∑ m ∈ s.val, ((d m : ℤ) - 1)) = (∑ m ∈ s.val, (d m : ℤ)) - (i : ℤ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
    have hsum_u : (∑ m : Fin r, ((d m : ℤ) - 1)) = (∑ m : Fin r, (d m : ℤ)) - (r : ℤ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    omega
  · let topSet : Set.powersetCard (Fin r) r :=
      Set.powersetCard.ofCard (s := Finset.univ) (by rw [Finset.card_univ, Fintype.card_fin])
    refine le_polyReg_of_polyBetti_ne_zero (i := r) (j := ∑ m : Fin r, (d m : ℤ)) ?_
    rw [polyBetti_quotientIdealObj_of_isWeaklyRegular hd hu hreg hI]
    exact Finset.card_ne_zero.mpr ⟨topSet, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

/-- **Koszul Castelnuovo–Mumford regularity of `I`** (`1 ≤ r`):
`polyReg (ofIdealObj V k I hI) = (∑ i, (d i : ℤ)) - (r - 1)`. -/
theorem polyReg_ofIdealObj_of_isWeaklyRegular [Finite V] {r : ℕ} (hr : 1 ≤ r)
    {u : Fin r → MvPolynomial V k} {d : Fin r → ℕ}
    (hd : ∀ i, 1 ≤ d i) (hu : ∀ i, u i ∈ mvPolynomialGrade V k (d i))
    (hreg : IsWeaklyRegular (MvPolynomial V k) (List.ofFn u))
    (hI : (Ideal.span (Set.range u)).IsHomogeneous (mvPolynomialGrade V k)) :
    polyReg (ofIdealObj V k (Ideal.span (Set.range u)) hI) =
      (((∑ i : Fin r, (d i : ℤ)) - ((r : ℤ) - 1) : ℤ) : WithBot ℤ) := by
  rw [← polyReg_quotientIdealObj_add_one hI
      (span_range_ne_bot_of_isWeaklyRegular hr hd hu hreg) (span_range_ne_top_of_pos_deg hd hu),
    polyReg_quotientIdealObj_of_isWeaklyRegular hd hu hreg hI, ← WithBot.coe_one, ← WithBot.coe_add]
  congr 1; omega

end KoszulBaseCase

/-! ### 5. Regularity of powers of homogeneous regular sequences -/

section RegularSequencePowers
universe u
variable {V : Type u} {k : Type u} [Field k] [Finite V]
attribute [local instance] mvPolynomialGradedAlgebra

private lemma list_ofFn_snoc {α : Type*} {n : ℕ} (f : Fin (n + 1) → α) :
    List.ofFn f = List.ofFn (f ∘ Fin.castSucc) ++ [f (Fin.last n)] := by
  induction n with
  | zero => rw [List.ofFn_succ, List.ofFn_zero, List.ofFn_zero, List.nil_append]; rfl
  | succ m ih =>
      rw [List.ofFn_succ (f := f), List.ofFn_succ (f := f ∘ Fin.castSucc), List.cons_append]
      exact congrArg (f 0 :: ·) (ih (fun i ↦ f i.succ))

private lemma span_range_fin_succ {R : Type*} [Semiring R] {n : ℕ} (f : Fin (n + 1) → R) :
    Ideal.span (Set.range f) =
      Ideal.span (Set.range (f ∘ Fin.castSucc)) ⊔ Ideal.span {f (Fin.last n)} := by
  have hrange : Set.range f = Set.range (f ∘ Fin.castSucc) ∪ {f (Fin.last n)} := by
    ext x
    simp only [Set.mem_range, Function.comp_apply, Set.mem_union, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, rfl⟩
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · exact .inl ⟨j, rfl⟩
      · exact .inr rfl
    · rintro (⟨j, rfl⟩ | rfl)
      · exact ⟨j.castSucc, rfl⟩
      · exact ⟨Fin.last n, rfl⟩
  rw [hrange, Ideal.span_union]

private lemma ideal_ofList_ofFn {R : Type*} [Semiring R] {n : ℕ} (f : Fin n → R) :
    Ideal.ofList (List.ofFn f) = Ideal.span (Set.range f) := by
  rw [Ideal.ofList]; congr 1; ext x; simp [List.mem_ofFn]

private lemma exists_perm_last_eq_sup {n : ℕ} (d : Fin (n + 1) → ℕ) :
    ∃ σ : Equiv.Perm (Fin (n + 1)), d (σ (Fin.last n)) = Finset.univ.sup d := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨Fin.last n, Finset.mem_univ _⟩ d
  exact ⟨Equiv.swap i₀ (Fin.last n), by simp [hi₀]⟩

omit [Finite V] in
private lemma pow_span_singleton_eq {R : Type*} [CommSemiring R] (f : R) (t : ℕ) :
    (Ideal.span ({f} : Set R)) ^ t = Ideal.span ({f ^ t} : Set R) := by
  induction t with
  | zero => simp [Ideal.one_eq_top]
  | succ m ih => rw [pow_succ, ih, Ideal.span_singleton_mul_span_singleton, pow_succ]

private def liftPermFixingLast {n : ℕ} (τ : Equiv.Perm (Fin (n + 1))) :
    Equiv.Perm (Fin (n + 2)) :=
  Equiv.permCongr finSuccEquivLast.symm (Equiv.optionCongr τ)

private lemma liftPermFixingLast_castSucc {n : ℕ} (τ : Equiv.Perm (Fin (n + 1)))
    (i : Fin (n + 1)) :
    liftPermFixingLast τ i.castSucc = (τ i).castSucc := by
  simp [liftPermFixingLast]

private lemma liftPermFixingLast_last {n : ℕ} (τ : Equiv.Perm (Fin (n + 1))) :
    liftPermFixingLast τ (Fin.last (n + 1)) = Fin.last (n + 1) := by
  simp [liftPermFixingLast]

private noncomputable def ofIdealObjEqIso {I J : Ideal (MvPolynomial V k)} (h : I = J)
    (hI : I.IsHomogeneous (mvPolynomialGrade V k))
    (hJ : J.IsHomogeneous (mvPolynomialGrade V k)) :
    ofIdealObj V k I hI ≅ ofIdealObj V k J hJ :=
  GradedModuleCat.isoMk (LinearEquiv.ofEq _ _ h) fun _ _ ↦ by
    rw [GradedModuleCat.mem_ofIdeal_piece_iff, GradedModuleCat.mem_ofIdeal_piece_iff]; rfl

/-- Shared Mayer–Vietoris regularity comparison on `0 → (b * I ^ t') ⊓ J ^ (t' + 1) →
(b * I ^ t') ⊞ J ^ (t' + 1) → I ^ (t' + 1) → 0` for `u₁ : Fin (m + 2) → MvPolynomial V k`. -/
private theorem mayerVietoris_step_comparison {m t' : ℕ}
    {u₁ : Fin (m + 2) → MvPolynomial V k} {d₁ : Fin (m + 2) → ℕ}
    (hd₁ : ∀ i, 1 ≤ d₁ i) (hu₁ : ∀ i, u₁ i ∈ mvPolynomialGrade V k (d₁ i))
    (hreg₁ : IsWeaklyRegular (MvPolynomial V k) (List.ofFn u₁))
    {cA cB : ℤ}
    (hI₁_t' : polyReg (ofIdealObj V k ((Ideal.span (Set.range u₁)) ^ t')
        ((isHomogeneous_span_range_of_mem_mvPolynomialGrade hu₁).pow t')) =
      ((cA - (d₁ (Fin.last (m + 1)) : ℤ)) : WithBot ℤ))
    (hJ_succ : polyReg (ofIdealObj V k ((Ideal.span (Set.range (u₁ ∘ Fin.castSucc))) ^ (t' + 1))
        ((isHomogeneous_span_range_of_mem_mvPolynomialGrade (fun i ↦ hu₁ i.castSucc)).pow
          (t' + 1))) = (cB : WithBot ℤ))
    (hIpow : ((Ideal.span (Set.range u₁)) ^ (t' + 1)).IsHomogeneous (mvPolynomialGrade V k)) :
    let dLast : ℤ := d₁ (Fin.last (m + 1))
    (cB + dLast < max cA cB →
      polyReg (ofIdealObj V k ((Ideal.span (Set.range u₁)) ^ (t' + 1)) hIpow) =
        ((max cA cB : ℤ) : WithBot ℤ)) ∧
    (max cA cB < cB + dLast →
      polyReg (ofIdealObj V k ((Ideal.span (Set.range u₁)) ^ (t' + 1)) hIpow) =
        ((cB + dLast - 1 : ℤ) : WithBot ℤ)) := by
  intro dLast
  let u' := u₁ ∘ Fin.castSucc
  let I₁ := Ideal.span (Set.range u₁)
  let J := Ideal.span (Set.range u')
  let ur := u₁ (Fin.last (m + 1))
  have hreg_app : IsWeaklyRegular (MvPolynomial V k) (List.ofFn u' ++ [ur]) :=
    list_ofFn_snoc u₁ ▸ hreg₁
  have hur_ne : ur ≠ 0 := entry_ne_zero_of_isWeaklyRegular hd₁ hu₁ hreg₁ (Fin.last (m + 1))
  have hur_deg : ur ∈ mvPolynomialGrade V k dLast := hu₁ (Fin.last (m + 1))
  have hI₁_hom := isHomogeneous_span_range_of_mem_mvPolynomialGrade hu₁
  have hJ_hom := isHomogeneous_span_range_of_mem_mvPolynomialGrade (fun i ↦ hu₁ i.castSucc)
  have hur_hom : (Ideal.span ({ur} : Set (MvPolynomial V k))).IsHomogeneous
      (mvPolynomialGrade V k) :=
    Ideal.homogeneous_span _ _ (by rintro _ rfl; exact ⟨dLast, hur_deg⟩)
  have hIJ_sup : I₁ = J ⊔ Ideal.span {ur} := span_range_fin_succ u₁
  have hsup_pow : I₁ ^ (t' + 1) = J ^ (t' + 1) ⊔ Ideal.span {ur} * I₁ ^ t' := by
    have h := sup_span_singleton_pow_eq J ur (t := t' + 1) (Nat.succ_pos t')
    rwa [Nat.add_sub_cancel, ← hIJ_sup] at h
  have hinf_pow : (Ideal.span {ur} * I₁ ^ t') ⊓ J ^ (t' + 1) = Ideal.span {ur} * J ^ (t' + 1) := by
    have hofList : Ideal.ofList (List.ofFn u') = J := ideal_ofList_ofFn u'
    have h := span_singleton_mul_pow_inf_pow hreg_app
      (hofList ▸ (hIJ_sup.symm ▸ le_sup_left : J ≤ I₁)) (t := t' + 1) (Nat.succ_pos t')
    rwa [hofList] at h
  let A := Ideal.span {ur} * I₁ ^ t'
  let B := J ^ (t' + 1)
  have hA_hom : A.IsHomogeneous (mvPolynomialGrade V k) := hur_hom.mul (hI₁_hom.pow t')
  have hB_hom : B.IsHomogeneous (mvPolynomialGrade V k) := hJ_hom.pow (t' + 1)
  have hMV := mayerVietorisIdealShortComplex_shortExact hA_hom hB_hom
  have hreg_A : polyReg (ofIdealObj V k A hA_hom) = (cA : WithBot ℤ) := by
    rw [polyReg_ofIdealObj_mul_singleton hur_deg hur_ne (hI₁_hom.pow t') hA_hom, hI₁_t',
      ← WithBot.coe_add]
    congr 1; omega
  have hreg_inf :
      polyReg (ofIdealObj V k (A ⊓ B) (hA_hom.inf hB_hom)) = ((cB + dLast : ℤ) : WithBot ℤ) := by
    have hurB_hom := hur_hom.mul hB_hom
    rw [polyReg_of_iso (ofIdealObjEqIso hinf_pow (hA_hom.inf hB_hom) hurB_hom),
      polyReg_ofIdealObj_mul_singleton hur_deg hur_ne hB_hom hurB_hom, hJ_succ, ← WithBot.coe_add]
  have hreg_prod :
      polyReg (ofIdealObj V k A hA_hom ⊞ ofIdealObj V k B hB_hom) =
        ((max cA cB : ℤ) : WithBot ℤ) := by
    rw [polyReg_biprod, hreg_A, hJ_succ, ← WithBot.coe_max]
  have hAsupB_eq : A ⊔ B = I₁ ^ (t' + 1) := by rw [sup_comm, ← hsup_pow]
  have hIsoSup := polyReg_of_iso (ofIdealObjEqIso hAsupB_eq.symm hIpow (hA_hom.sup hB_hom))
  have : Module.Finite (MvPolynomial V k) (mayerVietorisIdealShortComplex hA_hom hB_hom).X₁ :=
    inferInstanceAs (Module.Finite (MvPolynomial V k) ↥(A ⊓ B))
  have : Module.Finite (MvPolynomial V k) (mayerVietorisIdealShortComplex hA_hom hB_hom).X₂ :=
    instModuleFiniteBiprod (ofIdealObj V k A hA_hom) (ofIdealObj V k B hB_hom)
  have : Module.Finite (MvPolynomial V k) (mayerVietorisIdealShortComplex hA_hom hB_hom).X₃ :=
    inferInstanceAs (Module.Finite (MvPolynomial V k) ↥(A ⊔ B))
  refine ⟨fun hlt1 ↦ ?_, fun hlt2 ↦ ?_⟩
  · have hlt :
        polyReg (mayerVietorisIdealShortComplex hA_hom hB_hom).X₁ <
          polyReg (mayerVietorisIdealShortComplex hA_hom hB_hom).X₂ := by
      change polyReg (ofIdealObj V k (A ⊓ B) (hA_hom.inf hB_hom)) <
        polyReg (ofIdealObj V k A hA_hom ⊞ ofIdealObj V k B hB_hom)
      rwa [hreg_inf, hreg_prod, WithBot.coe_lt_coe]
    exact hIsoSup.trans ((polyReg_X₂_eq_X₃_of_lt hMV hlt).symm.trans hreg_prod)
  · have hlt :
        polyReg (mayerVietorisIdealShortComplex hA_hom hB_hom).X₂ <
          polyReg (mayerVietorisIdealShortComplex hA_hom hB_hom).X₁ := by
      change polyReg (ofIdealObj V k A hA_hom ⊞ ofIdealObj V k B hB_hom) <
        polyReg (ofIdealObj V k (A ⊓ B) (hA_hom.inf hB_hom))
      rwa [hreg_prod, hreg_inf, WithBot.coe_lt_coe]
    have heq := polyReg_X₁_eq_X₃_add_one_of_lt hMV hlt
    rw [hreg_inf] at heq
    rw [hIsoSup]
    cases hs : polyReg (ofIdealObj V k (A ⊔ B) (hA_hom.sup hB_hom)) with
    | bot => rw [hs] at heq; exact absurd heq.symm WithBot.bot_ne_coe
    | coe c =>
        rw [hs, ← WithBot.coe_one, ← WithBot.coe_add] at heq
        have hc := WithBot.coe_eq_coe.mp heq
        exact WithBot.coe_eq_coe.mpr (by omega)

/-- Inductive core of `polyReg_pow_of_isWeaklyRegular` (outer induction on `m`, inner induction on
`t`). -/
private theorem polyReg_pow_aux :
    ∀ (m : ℕ) (t : ℕ), 1 ≤ t →
      ∀ (u : Fin (m + 1) → MvPolynomial V k) (d : Fin (m + 1) → ℕ),
        (∀ i, 1 ≤ d i) → (∀ i, u i ∈ mvPolynomialGrade V k (d i)) →
        IsWeaklyRegular (MvPolynomial V k) (List.ofFn u) →
        ∀ (hIpow : ((Ideal.span (Set.range u)) ^ t).IsHomogeneous (mvPolynomialGrade V k)),
        polyReg (ofIdealObj V k ((Ideal.span (Set.range u)) ^ t) hIpow) =
          ((((∑ i : Fin (m + 1), (d i : ℤ)) - (m : ℤ) +
            ((t : ℤ) - 1) * ((Finset.univ.sup d : ℕ) : ℤ)) : ℤ) : WithBot ℤ)
  | 0, t, _, u, d, hd, hu, hreg, hIpow => by
      have hrange : Set.range u = {u 0} := by
        ext x; simp only [Set.mem_range, Set.mem_singleton_iff]
        exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i; exact hi.symm, fun hx ↦ ⟨0, hx.symm⟩⟩
      have hpow_eq : (Ideal.span (Set.range u)) ^ t = Ideal.span {u 0 ^ t} := by
        rw [hrange, pow_span_singleton_eq]
      have hut_ne : u 0 ^ t ≠ 0 := pow_ne_zero t (entry_ne_zero_of_isWeaklyRegular hd hu hreg 0)
      have hut_deg : u 0 ^ t ∈ mvPolynomialGrade V k ((t * d 0 : ℕ) : ℤ) := by
        simpa [nsmul_eq_mul] using SetLike.pow_mem_graded t (hu 0)
      have hspan_hom := hpow_eq ▸ hIpow
      rw [polyReg_of_iso (ofIdealObjEqIso hpow_eq hIpow hspan_hom),
        polyReg_ofIdealObj_span_singleton hut_deg hut_ne hspan_hom]
      have hsup : Finset.univ.sup d = d 0 := by
        have huniv : (Finset.univ : Finset (Fin 1)) = {0} := rfl
        rw [huniv, Finset.sup_singleton]
      rw [hsup, Fin.sum_univ_one]
      congr 1; push_cast; ring
  | m + 1, t, ht, u, d, hd, hu, hreg, hIpow => by
      induction t with
      | zero => omega
      | succ t' iht =>
          rcases eq_or_ne t' 0 with rfl | ht'_ne
          · have hI := isHomogeneous_span_range_of_mem_mvPolynomialGrade hu
            rw [polyReg_of_iso (ofIdealObjEqIso (pow_one _) hIpow hI),
              polyReg_ofIdealObj_of_isWeaklyRegular (by omega) hd hu hreg hI]
            congr 1; push_cast; ring
          · have ht'1 : 1 ≤ t' := Nat.pos_of_ne_zero ht'_ne
            obtain ⟨σ, hσlast⟩ := exists_perm_last_eq_sup d
            let u₁ := u ∘ σ
            let d₁ := d ∘ σ
            have hd₁ : ∀ i, 1 ≤ d₁ i := fun i ↦ hd (σ i)
            have hu₁ : ∀ i, u₁ i ∈ mvPolynomialGrade V k (d₁ i) := fun i ↦ hu (σ i)
            have hreg₁ := isWeaklyRegular_ofFn_comp_perm hd hu hreg σ
            have hspan_eq : Ideal.span (Set.range u₁) = Ideal.span (Set.range u) :=
              span_range_comp_perm u σ
            have hsup_eq : Finset.univ.sup d₁ = Finset.univ.sup d :=
              le_antisymm
                (Finset.sup_le fun i _ ↦ Finset.le_sup (f := d) (Finset.mem_univ (σ i)))
                (Finset.sup_le fun j _ ↦ by
                  simpa [d₁] using Finset.le_sup (f := d₁) (Finset.mem_univ (σ.symm j)))
            have hsum_eq : (∑ i : Fin (m + 2), (d₁ i : ℤ)) = ∑ i : Fin (m + 2), (d i : ℤ) :=
              Equiv.sum_comp σ fun i ↦ (d i : ℤ)
            let w : ℕ := Finset.univ.sup d₁
            have hw_last : d₁ (Fin.last (m + 1)) = w := hσlast.trans hsup_eq.symm
            let u' := u₁ ∘ Fin.castSucc
            let d' := d₁ ∘ Fin.castSucc
            let w' : ℕ := Finset.univ.sup d'
            have hw'_le_w : w' ≤ w := Finset.sup_le fun i _ ↦
              Finset.le_sup (f := d₁) (Finset.mem_univ i.castSucc)
            have hw'_pos : 1 ≤ w' :=
              (hd₁ (0 : Fin (m + 1)).castSucc).trans (Finset.le_sup (f := d') (Finset.mem_univ 0))
            have hreg_u' : IsWeaklyRegular (MvPolynomial V k) (List.ofFn u') :=
              ((isWeaklyRegular_append_iff (MvPolynomial V k) _ _).mp
                (list_ofFn_snoc u₁ ▸ hreg₁)).1
            have hsum_split :
                (∑ i : Fin (m + 2), (d₁ i : ℤ)) = (∑ i : Fin (m + 1), (d' i : ℤ)) + (w : ℤ) := by
              rw [Fin.sum_univ_castSucc, hw_last]; rfl
            let cA₁ : ℤ := (∑ i : Fin (m + 2), (d₁ i : ℤ)) - ((m + 1 : ℕ) : ℤ) + (t' : ℤ) * w
            let cB₁ : ℤ := (∑ i : Fin (m + 1), (d' i : ℤ)) - (m : ℤ) + (t' : ℤ) * w'
            have hcB_le_cA : cB₁ ≤ cA₁ := by
              have hmul : (t' : ℤ) * (w' : ℤ) ≤ (t' : ℤ) * (w : ℤ) :=
                mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hw'_le_w) (Nat.cast_nonneg t')
              have hw1 : (1 : ℤ) ≤ (w : ℤ) := Nat.cast_le.mpr (hw'_pos.trans hw'_le_w)
              dsimp only [cA₁, cB₁]; push_cast at hsum_split ⊢; omega
            have hI₁_t' :
                polyReg (ofIdealObj V k ((Ideal.span (Set.range u₁)) ^ t')
                  ((isHomogeneous_span_range_of_mem_mvPolynomialGrade hu₁).pow t')) =
                  ((cA₁ - (d₁ (Fin.last (m + 1)) : ℤ)) : WithBot ℤ) := by
              have hpow_eq := congrArg (fun K : Ideal (MvPolynomial V k) ↦ K ^ t') hspan_eq
              rw [polyReg_of_iso (ofIdealObjEqIso hpow_eq _
                  ((isHomogeneous_span_range_of_mem_mvPolynomialGrade hu).pow t')),
                iht ht'1, ← hsum_eq, ← hsup_eq, hw_last]
              congr 1; dsimp only [cA₁, w]; push_cast; ring
            have hJ_succ :
                polyReg (ofIdealObj V k ((Ideal.span (Set.range u')) ^ (t' + 1))
                  ((isHomogeneous_span_range_of_mem_mvPolynomialGrade
                    (fun i ↦ hu₁ i.castSucc)).pow (t' + 1))) = (cB₁ : WithBot ℤ) := by
              simpa [cB₁, w'] using polyReg_pow_aux m (t' + 1) (Nat.succ_pos t') u' d'
                (fun i ↦ hd₁ i.castSucc) (fun i ↦ hu₁ i.castSucc) hreg_u' _
            have hI₁pow_hom := (isHomogeneous_span_range_of_mem_mvPolynomialGrade hu₁).pow (t' + 1)
            have hI₁_to_u :
                polyReg (ofIdealObj V k ((Ideal.span (Set.range u)) ^ (t' + 1)) hIpow) =
                  polyReg (ofIdealObj V k ((Ideal.span (Set.range u₁)) ^ (t' + 1)) hI₁pow_hom) :=
              polyReg_of_iso (ofIdealObjEqIso
                (congrArg (fun K : Ideal (MvPolynomial V k) ↦ K ^ (t' + 1)) hspan_eq.symm)
                hIpow hI₁pow_hom)
            have hgoal_rhs :
                ((((∑ i : Fin (m + 2), (d i : ℤ)) - ((m + 1 : ℕ) : ℤ) +
                    (((t' + 1 : ℕ) : ℤ) - 1) * ((Finset.univ.sup d : ℕ) : ℤ)) : ℤ) : WithBot ℤ) =
                  (cA₁ : WithBot ℤ) := by
              rw [← hsum_eq, ← hsup_eq]; congr 1; dsimp only [cA₁, w]; push_cast; ring
            rw [hI₁_to_u, hgoal_rhs]
            have hMV₁ := mayerVietoris_step_comparison hd₁ hu₁ hreg₁ hI₁_t' hJ_succ hI₁pow_hom
            by_cases hww' : w' = w
            · -- Subcase 1: `w' = w`
              have hlt : max cA₁ cB₁ < cB₁ + (d₁ (Fin.last (m + 1)) : ℤ) := by
                rw [max_eq_left hcB_le_cA, hw_last]
                dsimp only [cA₁, cB₁]; rw [hww']; push_cast at hsum_split ⊢; omega
              rw [hMV₁.2 hlt, hw_last]
              congr 1; dsimp only [cA₁, cB₁]; rw [hww']; push_cast at hsum_split ⊢; omega
            · by_cases hstrict : w' + 2 ≤ w ∨ 2 ≤ t'
              · -- Subcase 2: `w' + 2 ≤ w`, or `2 ≤ t'` with `w' < w`
                have hlt : cB₁ + (d₁ (Fin.last (m + 1)) : ℤ) < max cA₁ cB₁ := by
                  rw [max_eq_left hcB_le_cA, hw_last]
                  have hw'_lt : w' + 1 ≤ w := Nat.lt_of_le_of_ne hw'_le_w hww'
                  dsimp only [cA₁, cB₁]
                  rcases hstrict with hw2 | ht2
                  · have hmul : (t' : ℤ) * ((w' : ℤ) + 2) ≤ (t' : ℤ) * (w : ℤ) :=
                      mul_le_mul_of_nonneg_left (by exact_mod_cast hw2) (Nat.cast_nonneg t')
                    have ht1z : (1 : ℤ) ≤ (t' : ℤ) := by exact_mod_cast ht'1
                    push_cast at hsum_split ⊢; nlinarith
                  · have hmul : (t' : ℤ) * ((w' : ℤ) + 1) ≤ (t' : ℤ) * (w : ℤ) :=
                      mul_le_mul_of_nonneg_left (by exact_mod_cast hw'_lt) (Nat.cast_nonneg t')
                    have ht2z : (2 : ℤ) ≤ (t' : ℤ) := by exact_mod_cast ht2
                    push_cast at hsum_split ⊢; nlinarith
                rw [hMV₁.1 hlt, max_eq_left hcB_le_cA]
              · -- Subcase 3: `t' = 1` (`t = 2`) and `w = w' + 1` — permute `u_{r-1}` of degree `w'`
                -- to the end so the prefix still attains maximum degree `w`!
                push Not at hstrict
                have ht'_eq : t' = 1 := by omega
                have hw_eq : w = w' + 1 := by omega
                subst ht'_eq
                obtain ⟨τ₀, hτ₀⟩ := exists_perm_last_eq_sup d'
                let τ₁ : Equiv.Perm (Fin (m + 2)) :=
                  (Equiv.swap (Fin.castSucc (Fin.last m)) (Fin.last (m + 1))).trans
                    (liftPermFixingLast τ₀)
                let u₂ := u₁ ∘ τ₁
                let d₂ := d₁ ∘ τ₁
                have hd₂ : ∀ i, 1 ≤ d₂ i := fun i ↦ hd₁ (τ₁ i)
                have hu₂ : ∀ i, u₂ i ∈ mvPolynomialGrade V k (d₂ i) := fun i ↦ hu₁ (τ₁ i)
                have hreg₂ := isWeaklyRegular_ofFn_comp_perm hd₁ hu₁ hreg₁ τ₁
                have hspan₂ : Ideal.span (Set.range u₂) = Ideal.span (Set.range u₁) :=
                  span_range_comp_perm u₁ τ₁
                have hsum₂ : (∑ i : Fin (m + 2), (d₂ i : ℤ)) = ∑ i : Fin (m + 2), (d₁ i : ℤ) :=
                  Equiv.sum_comp τ₁ fun i ↦ (d₁ i : ℤ)
                have hd₂_last : d₂ (Fin.last (m + 1)) = w' := by
                  have hτ : τ₁ (Fin.last (m + 1)) = (τ₀ (Fin.last m)).castSucc := by
                    change liftPermFixingLast τ₀
                      (Equiv.swap (Fin.castSucc (Fin.last m)) (Fin.last (m + 1))
                        (Fin.last (m + 1))) = _
                    rw [Equiv.swap_apply_right, liftPermFixingLast_castSucc]
                  change d₁ (τ₁ (Fin.last (m + 1))) = w'
                  rw [hτ]; exact hτ₀
                have hd₂_penult : (d₂ ∘ Fin.castSucc) (Fin.last m) = w := by
                  have hτ : τ₁ (Fin.castSucc (Fin.last m)) = Fin.last (m + 1) := by
                    change liftPermFixingLast τ₀
                      (Equiv.swap (Fin.castSucc (Fin.last m)) (Fin.last (m + 1))
                        (Fin.castSucc (Fin.last m))) = _
                    rw [Equiv.swap_apply_left, liftPermFixingLast_last]
                  change d₁ (τ₁ (Fin.castSucc (Fin.last m))) = w
                  rw [hτ, hw_last]
                have hsup_d₂_pref : Finset.univ.sup (d₂ ∘ Fin.castSucc) = w :=
                  le_antisymm
                    (Finset.sup_le fun i _ ↦
                      Finset.le_sup (f := d₁) (Finset.mem_univ (τ₁ i.castSucc)))
                    (hd₂_penult ▸ Finset.le_sup (f := d₂ ∘ Fin.castSucc)
                      (Finset.mem_univ (Fin.last m)))
                have hsum₂_split :
                    (∑ i : Fin (m + 2), (d₂ i : ℤ)) =
                      (∑ i : Fin (m + 1), ((d₂ ∘ Fin.castSucc) i : ℤ)) + (w' : ℤ) := by
                  rw [Fin.sum_univ_castSucc, hd₂_last]; rfl
                have hreg_u₂' :
                    IsWeaklyRegular (MvPolynomial V k) (List.ofFn (u₂ ∘ Fin.castSucc)) :=
                  ((isWeaklyRegular_append_iff (MvPolynomial V k) _ _).mp
                    (list_ofFn_snoc u₂ ▸ hreg₂)).1
                let cA₂ : ℤ :=
                  (∑ i : Fin (m + 2), (d₁ i : ℤ)) - ((m + 1 : ℕ) : ℤ) + (w' : ℤ)
                let cB₂ : ℤ :=
                  (∑ i : Fin (m + 1), ((d₂ ∘ Fin.castSucc) i : ℤ)) - (m : ℤ) + (w : ℤ)
                have hI₂_1 :
                    polyReg (ofIdealObj V k ((Ideal.span (Set.range u₂)) ^ 1)
                      ((isHomogeneous_span_range_of_mem_mvPolynomialGrade hu₂).pow 1)) =
                      ((cA₂ - (d₂ (Fin.last (m + 1)) : ℤ)) : WithBot ℤ) := by
                  have hI₂_hom := isHomogeneous_span_range_of_mem_mvPolynomialGrade hu₂
                  rw [polyReg_of_iso (ofIdealObjEqIso (pow_one _) _ hI₂_hom),
                    polyReg_ofIdealObj_of_isWeaklyRegular (by omega) hd₂ hu₂ hreg₂ hI₂_hom,
                    hsum₂, hd₂_last]
                  congr 1; dsimp only [cA₂]; push_cast; omega
                have hK_2 :
                    polyReg (ofIdealObj V k ((Ideal.span (Set.range (u₂ ∘ Fin.castSucc))) ^ 2)
                      ((isHomogeneous_span_range_of_mem_mvPolynomialGrade
                        (fun i ↦ hu₂ i.castSucc)).pow 2)) = (cB₂ : WithBot ℤ) := by
                  have h := polyReg_pow_aux m 2 (by decide) (u₂ ∘ Fin.castSucc)
                    (d₂ ∘ Fin.castSucc) (fun i ↦ hd₂ i.castSucc) (fun i ↦ hu₂ i.castSucc)
                    hreg_u₂'
                    ((isHomogeneous_span_range_of_mem_mvPolynomialGrade
                      (fun i ↦ hu₂ i.castSucc)).pow 2)
                  rw [hsup_d₂_pref] at h
                  simpa [cB₂] using h
                have hI₂pow_hom := (isHomogeneous_span_range_of_mem_mvPolynomialGrade hu₂).pow 2
                have hMV₂ := mayerVietoris_step_comparison hd₂ hu₂ hreg₂ hI₂_1 hK_2 hI₂pow_hom
                have hlt₂ : max cA₂ cB₂ < cB₂ + (d₂ (Fin.last (m + 1)) : ℤ) := by
                  rw [hd₂_last, max_lt_iff]
                  have hw'1 : (1 : ℤ) ≤ (w' : ℤ) := Nat.cast_le.mpr hw'_pos
                  refine ⟨?_, by omega⟩
                  have hw_z : (w : ℤ) = (w' : ℤ) + 1 := by exact_mod_cast hw_eq
                  dsimp only [cA₂, cB₂]
                  rw [← hsum₂, hsum₂_split, hw_z]
                  push_cast
                  linarith
                have hI₁_to_I₂ :
                    polyReg (ofIdealObj V k ((Ideal.span (Set.range u₁)) ^ 2) hI₁pow_hom) =
                      polyReg (ofIdealObj V k ((Ideal.span (Set.range u₂)) ^ 2) hI₂pow_hom) :=
                  polyReg_of_iso (ofIdealObjEqIso
                    (congrArg (fun K : Ideal (MvPolynomial V k) ↦ K ^ 2) hspan₂.symm)
                    hI₁pow_hom hI₂pow_hom)
                rw [hI₁_to_I₂, hMV₂.2 hlt₂, hd₂_last]
                congr 1
                have h1 : cA₁ =
                    (∑ i : Fin (m + 2), (d₁ i : ℤ)) - ((m + 1 : ℕ) : ℤ) + (w : ℤ) := by
                  dsimp only [cA₁]; simp
                have h2 : cB₂ =
                    (∑ i : Fin (m + 1), ((d₂ ∘ Fin.castSucc) i : ℤ)) - (m : ℤ) + (w : ℤ) :=
                  rfl
                rw [h1, h2, ← hsum₂, hsum₂_split]
                push_cast; ring

/-- **Regular-Sequence Power Regularity Theorem** (Beyarslan–Hà–Trung / Xu–Zhu–Wang–Zhang):
if `u : Fin r → MvPolynomial V k` (`1 ≤ r`) is a weakly regular sequence of homogeneous
polynomials of positive degrees `d : Fin r → ℕ` (`∀ i, 1 ≤ d i`), `I := Ideal.span (Set.range u)`,
and `w := Finset.univ.sup d`, then for every `1 ≤ t`,
`polyReg (I ^ t) = (∑ i, d i) - (r - 1) + (t - 1) * w`. -/
theorem polyReg_pow_of_isWeaklyRegular {r : ℕ} (hr : 1 ≤ r) {t : ℕ} (ht : 1 ≤ t)
    {u : Fin r → MvPolynomial V k} {d : Fin r → ℕ}
    (hd : ∀ i, 1 ≤ d i) (hu : ∀ i, u i ∈ mvPolynomialGrade V k (d i))
    (hreg : IsWeaklyRegular (MvPolynomial V k) (List.ofFn u))
    (hIpow : ((Ideal.span (Set.range u)) ^ t).IsHomogeneous (mvPolynomialGrade V k)) :
    polyReg (ofIdealObj V k ((Ideal.span (Set.range u)) ^ t) hIpow) =
      ((((∑ i : Fin r, (d i : ℤ)) - ((r : ℤ) - 1) +
        ((t : ℤ) - 1) * ((Finset.univ.sup d : ℕ) : ℤ)) : ℤ) : WithBot ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hr)
  simpa using polyReg_pow_aux m t ht u d hd hu hreg hIpow

/-- **Quotient form of the Regular-Sequence Power Regularity Theorem**: under the hypotheses of
`polyReg_pow_of_isWeaklyRegular`,
`polyReg (S ⧸ I ^ t) = (∑ i, d i) - r + (t - 1) * w`. -/
theorem polyReg_quotient_pow_of_isWeaklyRegular {r : ℕ} (hr : 1 ≤ r) {t : ℕ} (ht : 1 ≤ t)
    {u : Fin r → MvPolynomial V k} {d : Fin r → ℕ}
    (hd : ∀ i, 1 ≤ d i) (hu : ∀ i, u i ∈ mvPolynomialGrade V k (d i))
    (hreg : IsWeaklyRegular (MvPolynomial V k) (List.ofFn u))
    (hIpow : ((Ideal.span (Set.range u)) ^ t).IsHomogeneous (mvPolynomialGrade V k)) :
    polyReg (quotientIdealObj V k ((Ideal.span (Set.range u)) ^ t) hIpow) =
      ((((∑ i : Fin r, (d i : ℤ)) - (r : ℤ) +
        ((t : ℤ) - 1) * ((Finset.univ.sup d : ℕ) : ℤ)) : ℤ) : WithBot ℤ) := by
  let I := Ideal.span (Set.range u)
  have hIbot : I ^ t ≠ ⊥ := by
    let i₀ : Fin r := ⟨0, hr⟩
    have hu0 : u i₀ ^ t ≠ 0 := pow_ne_zero t (entry_ne_zero_of_isWeaklyRegular hd hu hreg i₀)
    exact fun hbot ↦ hu0 ((Submodule.eq_bot_iff _).mp hbot _
      (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i₀)) t))
  have hItop : I ^ t ≠ ⊤ := by
    obtain ⟨t₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp ht)
    exact fun htop ↦ span_range_ne_top_of_pos_deg hd hu
      (top_unique (htop ▸ Ideal.pow_le_self (Nat.succ_ne_zero t₀)))
  have hadd := polyReg_quotientIdealObj_add_one hIpow hIbot hItop
  rw [polyReg_pow_of_isWeaklyRegular hr ht hd hu hreg hIpow] at hadd
  cases hq : polyReg (quotientIdealObj V k (I ^ t) hIpow) with
  | bot => rw [hq] at hadd; exact absurd hadd WithBot.bot_ne_coe
  | coe c =>
      rw [hq, ← WithBot.coe_one, ← WithBot.coe_add] at hadd
      have hc := WithBot.coe_eq_coe.mp hadd
      exact WithBot.coe_eq_coe.mpr (by omega)

end RegularSequencePowers

/-! ### 6. Concrete non-vacuity witness on `MvPolynomial (Fin 2) ℚ` -/

section ConcreteWitness
attribute [local instance] mvPolynomialGradedAlgebra

/-- Concrete sequence `![X 0 ^ 2, X 1 ^ 3]` in `MvPolynomial (Fin 2) ℚ`. -/
noncomputable def witnessRegSeq : Fin 2 → MvPolynomial (Fin 2) ℚ :=
  ![MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 3]

/-- Degree profile `![2, 3]` for `witnessRegSeq`. -/
def witnessRegDeg : Fin 2 → ℕ := ![2, 3]

/-- Homogeneity of each entry of `witnessRegSeq` in `mvPolynomialGrade (Fin 2) ℚ`. -/
theorem witnessRegSeq_homogeneous (i : Fin 2) :
    witnessRegSeq i ∈ mvPolynomialGrade (Fin 2) ℚ (witnessRegDeg i) := by
  fin_cases i
  · simpa [witnessRegSeq, witnessRegDeg] using
      SetLike.pow_mem_graded 2 (X_mem_mvPolynomialGrade_one (Fin 2) ℚ 0)
  · simpa [witnessRegSeq, witnessRegDeg] using
      SetLike.pow_mem_graded 3 (X_mem_mvPolynomialGrade_one (Fin 2) ℚ 1)

private lemma isWeaklyRegular_witnessRegSeq :
    IsWeaklyRegular (MvPolynomial (Fin 2) ℚ) (List.ofFn witnessRegSeq) := by
  let x0 : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
  let x1 : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1
  have hX := MvPolynomial.isWeaklyRegular_map_X (R := ℚ) [(0 : Fin 2), 1] (by decide)
  rw [List.map_cons, List.map_singleton, isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff]
    at hX
  have h1_x0 : IsWeaklyRegular (MvPolynomial (Fin 2) ℚ) [x1 ^ 3, x0] := by
    refine isWeaklyRegular_of_perm_mvPolynomialGrade
      (rs := [x0, x1 ^ 3]) ?_ (List.Perm.swap _ _ []) ?_
    · rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff]
      exact ⟨hX.1, hX.2.pow 3⟩
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | hf'
      · exact ⟨1, le_rfl, X_mem_mvPolynomialGrade_one (Fin 2) ℚ 0⟩
      · rcases List.mem_singleton.mp hf' with rfl
        exact ⟨3, by decide, witnessRegSeq_homogeneous 1⟩
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff] at h1_x0
  have hswap : IsWeaklyRegular (MvPolynomial (Fin 2) ℚ) [x1 ^ 3, x0 ^ 2] := by
    have hX1 := MvPolynomial.isWeaklyRegular_map_X (R := ℚ) [(1 : Fin 2)] (by decide)
    rw [List.map_singleton, isWeaklyRegular_singleton_iff] at hX1
    rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff]
    exact ⟨hX1.pow 3, h1_x0.2.pow 2⟩
  have hofFn : List.ofFn witnessRegSeq = [x0 ^ 2, x1 ^ 3] := by
    simp [witnessRegSeq, x0, x1]
  rw [hofFn]
  refine isWeaklyRegular_of_perm_mvPolynomialGrade hswap (List.Perm.swap _ _ []) fun f hf ↦ ?_
  rcases List.mem_cons.mp hf with rfl | hf'
  · exact ⟨3, by decide, witnessRegSeq_homogeneous 1⟩
  · rcases List.mem_singleton.mp hf' with rfl
    exact ⟨2, by decide, witnessRegSeq_homogeneous 0⟩

/-- Homogeneity of `(Ideal.span (Set.range witnessRegSeq)) ^ 2`. -/
theorem isHomogeneous_witnessRegSeq_sq :
    ((Ideal.span (Set.range witnessRegSeq)) ^ 2).IsHomogeneous (mvPolynomialGrade (Fin 2) ℚ) :=
  (isHomogeneous_span_range_of_mem_mvPolynomialGrade witnessRegSeq_homogeneous).pow 2

/-- **Domain-authentic `Fin 2` witness over `ℚ`**: for `I = Ideal.span {X 0 ^ 2, X 1 ^ 3}` in
`MvPolynomial (Fin 2) ℚ`, `polyReg (I ^ 2) = 7` (`(2 + 3) - (2 - 1) + (2 - 1) * 3 = 7`),
`polyReg (ℚ[X 0, X 1] ⧸ I ^ 2) = 6`, and `polyPd I = 1`. -/
theorem witness_finTwo_rat_regularSequence_sq :
    polyReg (ofIdealObj (Fin 2) ℚ ((Ideal.span (Set.range witnessRegSeq)) ^ 2)
        isHomogeneous_witnessRegSeq_sq) = 7 ∧
      polyReg (quotientIdealObj (Fin 2) ℚ ((Ideal.span (Set.range witnessRegSeq)) ^ 2)
        isHomogeneous_witnessRegSeq_sq) = 6 ∧
      polyPd (ofIdealObj (Fin 2) ℚ (Ideal.span (Set.range witnessRegSeq))
        (isHomogeneous_span_range_of_mem_mvPolynomialGrade witnessRegSeq_homogeneous)) = 1 := by
  have hd : ∀ i, 1 ≤ witnessRegDeg i := fun i ↦ by fin_cases i <;> decide
  have hsup : Finset.univ.sup witnessRegDeg = 3 := by decide
  have hsum : (∑ i : Fin 2, (witnessRegDeg i : ℤ)) = 5 := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [polyReg_pow_of_isWeaklyRegular (by decide) (by decide) hd witnessRegSeq_homogeneous
      isWeaklyRegular_witnessRegSeq isHomogeneous_witnessRegSeq_sq, hsup, hsum]
    rfl
  · rw [polyReg_quotient_pow_of_isWeaklyRegular (by decide) (by decide) hd witnessRegSeq_homogeneous
      isWeaklyRegular_witnessRegSeq isHomogeneous_witnessRegSeq_sq, hsup, hsum]
    rfl
  · rw [polyPd_ofIdealObj_of_isWeaklyRegular (by decide) hd witnessRegSeq_homogeneous
      isWeaklyRegular_witnessRegSeq
      (isHomogeneous_span_range_of_mem_mvPolynomialGrade witnessRegSeq_homogeneous)]
    rfl

end ConcreteWitness

end TauCeti
