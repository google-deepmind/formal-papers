module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.BraidedSpace.Quotient
public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.NicholsQuotient
public import Mathlib.LinearAlgebra.TensorAlgebra.Basis

import PaperLib.RepresentationTheory.NicholsAlgebraClassification.RankOne
import PaperLib.RepresentationTheory.NicholsAlgebraClassification.RankTwoClassification

/-!
# Diagonal Nichols Algebra Bridge, Base Cases, and Affine $A_1^{(1)}$ Obstruction

Canonical `K`-algebra equivalence `BraidedNicholsAlgebra K V ≃ₐ[K] NicholsAlgebra q` under a
diagonal braiding `IsDiagonalBraiding b q`, finiteness equivalence, (under standard Lean axioms)
rank-`0`/rank-`1`/
rank-`2` finiteness and infiniteness criteria, and the unconditional characteristic-`0` rank-`2`
affine Cartan $A_1^{(1)}$ obstruction.

## Main declarations

* `NicholsAlgebra.equivFreeAlgebra_mem_nicholsRadical_iff`,
  `NicholsAlgebra.BraidedNicholsAlgebra.equivDiagonalNichols`,
  `NicholsAlgebra.finite_braidedNicholsAlgebra_iff_finite_diagonal`.
* `NicholsAlgebra.finite_braidedNicholsAlgebra_of_subsingleton`,
  `NicholsAlgebra.not_finite_braidedNicholsAlgebra_of_braid_self_eq_self`,
  `NicholsAlgebra.finite_braidedNicholsAlgebra_of_rankOne_neg_one`,
  `NicholsAlgebra.finite_braidedNicholsAlgebra_of_rankTwo_neg_swap`,
  `NicholsAlgebra.not_finite_diagonal_of_cartanA11_ne_sq_one`,
  `NicholsAlgebra.not_finite_braidedNicholsAlgebra_of_cartanA11_ne_sq_one`.
-/

@[expose] public section

open scoped Matrix TensorProduct

namespace NicholsAlgebra

/-! ### 1. Canonical bridge to `NicholsAlgebra q` -/

section DiagonalBridge

variable {I K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private theorem algebraMapInv_equivFreeAlgebra (b : Module.Basis I K V) (u : TensorAlgebra K V) :
    FreeAlgebra.algebraMapInv (TensorAlgebra.equivFreeAlgebra b u) =
      TensorAlgebra.algebraMapInv u :=
  AlgHom.congr_fun
    (φ₁ := FreeAlgebra.algebraMapInv.comp (TensorAlgebra.equivFreeAlgebra b).toAlgHom)
    (φ₂ := TensorAlgebra.algebraMapInv) (TensorAlgebra.hom_ext (b.ext fun _ ↦ by
      simp [FreeAlgebra.algebraMapInv, TensorAlgebra.algebraMapInv])) u

variable [BraidedVectorSpace K V]

private theorem equivFreeAlgebra_braidedSkewDeriv (b : Module.Basis I K V)
    (q : Matrix I I K) (hdiag : IsDiagonalBraiding b q) (k : I) (u : TensorAlgebra K V) :
    TensorAlgebra.equivFreeAlgebra b (braidedSkewDeriv (b.coord k) u) =
      skewDeriv q k (TensorAlgebra.equivFreeAlgebra b u) := by
  let E := TensorAlgebra.equivFreeAlgebra b
  have hbas : ∀ (a d : I) (c : TensorAlgebra K V),
      E (evalDual (b.coord k) (braidStep K V (b a) (b d ⊗ₜ[K] c))) =
        colTwist q k (E (TensorAlgebra.ι K (b a))) * E (evalDual (b.coord k) (b d ⊗ₜ[K] c)) := by
    intro a d c; classical
    simp only [braidStep_tmul, hdiag a d, TensorProduct.smul_tmul', map_smul,
      TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, mulLeftV_tmul, evalDual_tmul,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, E,
      TensorAlgebra.equivFreeAlgebra_ι_apply, colTwist_ι]
    by_cases hkd : k = d
    · subst hkd; simp [Algebra.smul_mul_assoc]
    · simp [hkd]
  have hshift : ∀ (x : TensorAlgebra K V) (ξ : V ⊗[K] TensorAlgebra K V),
      E (evalDual (b.coord k) (braidShift K V x ξ)) =
        colTwist q k (E x) * E (evalDual (b.coord k) ξ) := fun x ↦ by
    induction x using TensorAlgebra.induction with
    | algebraMap _ => intro _; simp [Algebra.smul_def]
    | ι v =>
      intro ξ; rw [braidShift_ι]
      rw [← b.linearCombination_repr v, Finsupp.linearCombination_apply, Finsupp.sum]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_mul,
        Algebra.smul_mul_assoc]
      refine Finset.sum_congr rfl fun a _ ↦ congrArg ((b.repr v a) • ·) ?_
      induction ξ using TensorProduct.inductionOn with
      | tmul w c =>
        rw [← b.linearCombination_repr w, Finsupp.linearCombination_apply, Finsupp.sum,
          TensorProduct.sum_tmul]
        simp only [← TensorProduct.smul_tmul', map_sum, map_smul, Finset.mul_sum,
          Algebra.mul_smul_comm]
        exact Finset.sum_congr rfl fun d _ ↦ congrArg ((b.repr w d) • ·) (hbas a d c)
      | add _ _ h₁ h₂ => simp [map_add, mul_add, h₁, h₂]
    | mul _ _ ihx ihy => intro _; rw [braidShift_mul, ihx, ihy, map_mul, map_mul, mul_assoc]
    | add _ _ ihx ihy => intro _; simp [map_add, ihx, ihy, add_mul]
  have huniq : E.toLinearMap ∘ₗ braidedSkewDeriv (b.coord k) ∘ₗ E.symm.toLinearMap =
      skewDeriv q k := by
    refine skewDeriv_unique q k _ (by simp [E]) (by simp [E]) (fun a ha ↦ by
      simp [E, Module.Basis.coord_apply, Finsupp.single_eq_of_ne ha.symm]) (fun x y ↦ ?_)
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_mul, braidedSkewDeriv_mul,
      map_add, E.apply_symm_apply]
    congr 1; rw [hshift]; simp [E, braidedSkewDeriv_apply]
  simpa [E] using LinearMap.congr_fun huniq (E u)

/-- Under `IsDiagonalBraiding b q`, `TensorAlgebra.equivFreeAlgebra b` identifies
`braidedNicholsRadical K V` with `nicholsRadical q`. -/
theorem equivFreeAlgebra_mem_nicholsRadical_iff (b : Module.Basis I K V)
    (q : Matrix I I K) (hdiag : IsDiagonalBraiding b q) (u : TensorAlgebra K V) :
    TensorAlgebra.equivFreeAlgebra b u ∈ nicholsRadical q ↔ u ∈ braidedNicholsRadical K V := by
  refine ⟨fun hu w ↦ ?_, fun hu w ↦ ?_⟩
  · have hmem : ∀ (l : List (Module.Dual K V)) (x : TensorAlgebra K V),
        TensorAlgebra.equivFreeAlgebra b x ∈ nicholsRadical q →
        TensorAlgebra.equivFreeAlgebra b (iteratedBraidedSkewDeriv l x) ∈ nicholsRadical q := by
      intro l; induction l with
      | nil => intro x hx; simpa using hx
      | cons φ l ih =>
        intro x hx; have hstep := ih x hx
        obtain ⟨s, _, hdiff⟩ := tensor_eq_sum_basis_evalDual b
          (leftDiff K V (iteratedBraidedSkewDeriv l x))
        have hφ : braidedSkewDeriv φ (iteratedBraidedSkewDeriv l x) =
            ∑ i ∈ s, φ (b i) • braidedSkewDeriv (b.coord i) (iteratedBraidedSkewDeriv l x) := by
          rw [braidedSkewDeriv_apply, hdiff, map_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by simp [braidedSkewDeriv_apply]
        rw [iteratedBraidedSkewDeriv_cons, LinearMap.comp_apply, hφ, map_sum]
        refine sum_mem fun i _ ↦ ?_
        rw [map_smul, equivFreeAlgebra_braidedSkewDeriv b q hdiag i]
        exact (nicholsRadical q).smul_mem _ (skewDeriv_mem_nicholsRadical i hstep)
    rw [← algebraMapInv_equivFreeAlgebra b]
    exact algebraMapInv_eq_zero_of_mem_nicholsRadical (hmem w u hu)
  · have hiter : ∀ (l : List I) (x : TensorAlgebra K V),
        iteratedSkewDeriv q l (TensorAlgebra.equivFreeAlgebra b x) =
          TensorAlgebra.equivFreeAlgebra b (iteratedBraidedSkewDeriv (l.map b.coord) x) := by
      intro l; induction l with
      | nil => intro _; simp
      | cons k _ ih => intro _; simp [ih, equivFreeAlgebra_braidedSkewDeriv b q hdiag k]
    rw [hiter, algebraMapInv_equivFreeAlgebra]; exact hu (w.map b.coord)

section EquivDiagonal
variable (b : Module.Basis I K V) (q : Matrix I I K) (hdiag : IsDiagonalBraiding b q)
/-- Canonical `K`-algebra isomorphism `BraidedNicholsAlgebra K V ≃ₐ[K] NicholsAlgebra q` under
`IsDiagonalBraiding b q`. -/
noncomputable def BraidedNicholsAlgebra.equivDiagonalNichols :
    BraidedNicholsAlgebra K V ≃ₐ[K] NicholsAlgebra q :=
  let E := TensorAlgebra.equivFreeAlgebra b
  let f := BraidedNicholsAlgebra.lift ((NicholsAlgebra.mk q).comp E.toAlgHom) fun u hu ↦ by
    simpa [E] using NicholsAlgebra.mk_eq_zero_iff.mpr
      ((equivFreeAlgebra_mem_nicholsRadical_iff b q hdiag u).mpr hu)
  let g := NicholsAlgebra.lift q ((BraidedNicholsAlgebra.mk K V).comp E.symm.toAlgHom)
    fun _ hx ↦ by
      simpa [E] using BraidedNicholsAlgebra.mk_eq_zero_iff.mpr
        ((equivFreeAlgebra_mem_nicholsRadical_iff b q hdiag _).mp (by simpa [E] using hx))
  AlgEquiv.ofAlgHom f g
    (NicholsAlgebra.algHom_ext (FreeAlgebra.hom_ext (funext fun i ↦ by
      change NicholsAlgebra.mk q (E (E.symm (FreeAlgebra.ι K i))) = _; simp)))
    (BraidedNicholsAlgebra.algHom_ext (TensorAlgebra.hom_ext (b.ext fun i ↦ by
      change BraidedNicholsAlgebra.mk K V (E.symm (E (TensorAlgebra.ι K (b i)))) = _; simp)))

@[simp, grind =] theorem BraidedNicholsAlgebra.equivDiagonalNichols_mk (u : TensorAlgebra K V) :
    BraidedNicholsAlgebra.equivDiagonalNichols b q hdiag (BraidedNicholsAlgebra.mk K V u) =
      NicholsAlgebra.mk q (TensorAlgebra.equivFreeAlgebra b u) := rfl

@[simp, grind =] theorem BraidedNicholsAlgebra.equivDiagonalNichols_ι (i : I) :
    BraidedNicholsAlgebra.equivDiagonalNichols b q hdiag (BraidedNicholsAlgebra.ι K V (b i)) =
      NicholsAlgebra.ι q i := by
  rw [← BraidedNicholsAlgebra.mk_ι, BraidedNicholsAlgebra.equivDiagonalNichols_mk,
    TensorAlgebra.equivFreeAlgebra_ι_apply, NicholsAlgebra.mk_ι]

@[simp, grind =] theorem BraidedNicholsAlgebra.equivDiagonalNichols_symm_mk (u : FreeAlgebra K I) :
    (BraidedNicholsAlgebra.equivDiagonalNichols b q hdiag).symm (NicholsAlgebra.mk q u) =
      BraidedNicholsAlgebra.mk K V ((TensorAlgebra.equivFreeAlgebra b).symm u) := rfl

@[simp, grind =] theorem BraidedNicholsAlgebra.equivDiagonalNichols_symm_ι (i : I) :
    (BraidedNicholsAlgebra.equivDiagonalNichols b q hdiag).symm (NicholsAlgebra.ι q i) =
      BraidedNicholsAlgebra.ι K V (b i) := by
  rw [← NicholsAlgebra.mk_ι, BraidedNicholsAlgebra.equivDiagonalNichols_symm_mk,
    TensorAlgebra.equivFreeAlgebra_symm_ι, BraidedNicholsAlgebra.mk_ι]
end EquivDiagonal

/-- Under `IsDiagonalBraiding b q`, `BraidedNicholsAlgebra K V` is finite-dimensional over `K`
if and only if `NicholsAlgebra q` is finite-dimensional over `K`. -/
theorem finite_braidedNicholsAlgebra_iff_finite_diagonal (b : Module.Basis I K V)
    (q : Matrix I I K) (hdiag : IsDiagonalBraiding b q) :
    Module.Finite K (BraidedNicholsAlgebra K V) ↔ Module.Finite K (NicholsAlgebra q) :=
  let e := BraidedNicholsAlgebra.equivDiagonalNichols b q hdiag
  ⟨fun _ ↦ Module.Finite.of_surjective e.toAlgHom.toLinearMap e.surjective,
    fun _ ↦ Module.Finite.of_surjective e.symm.toAlgHom.toLinearMap e.symm.surjective⟩
end DiagonalBridge

/-! ### 2. Base cases (under standard Lean axioms) and rank-2 affine $A_1^{(1)}$ obstruction -/

section BaseCasesAndObstructions

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [BraidedVectorSpace K V]

/-- Every subsingleton braided vector space has finite-dimensional Nichols algebra. -/
theorem finite_braidedNicholsAlgebra_of_subsingleton [Subsingleton V] :
    Module.Finite K (BraidedNicholsAlgebra K V) := by
  refine Module.Finite.of_surjective (Algebra.linearMap K (BraidedNicholsAlgebra K V)) fun x ↦ ?_
  obtain ⟨u, rfl⟩ := BraidedNicholsAlgebra.mk_surjective x
  induction u using TensorAlgebra.induction with
  | algebraMap r => exact ⟨r, by simp⟩
  | ι v => rw [Subsingleton.elim v 0, map_zero, map_zero]; exact ⟨0, map_zero _⟩
  | mul _ _ iha ihb =>
    rcases iha with ⟨r, hr⟩; rcases ihb with ⟨s, hs⟩; exact ⟨r * s, by simp [map_mul, ← hr, ← hs]⟩
  | add _ _ iha ihb =>
    rcases iha with ⟨r, hr⟩; rcases ihb with ⟨s, hs⟩; exact ⟨r + s, by simp [map_add, ← hr, ← hs]⟩

private theorem not_finite_of_diagonal_span {I : Type*} {v : I → V} (hli : LinearIndependent K v)
    (q : Matrix I I K) (hq : ∀ i j, q i j ≠ 0)
    (hbraid : ∀ i j, BraidedVectorSpace.braid (v i ⊗ₜ[K] v j) = q i j • (v j ⊗ₜ[K] v i))
    (hinf : ¬ Module.Finite K (NicholsAlgebra q)) :
    ¬ Module.Finite K (BraidedNicholsAlgebra K V) := by
  let S := Submodule.span K (Set.range v); let b : Module.Basis I K S := Module.Basis.span hli
  let _ := BraidedVectorSpace.ofDiagonalSubmodule (V := V) S b q hq
  exact not_finite_of_injective_braided
    (isBraidedLinearMap_subtype_ofDiagonalSubmodule (V := V) S b q hq fun i j ↦ by
      rw [Module.Basis.coe_span_apply hli i, Module.Basis.coe_span_apply hli j]; exact hbraid i j)
    S.subtype_injective (by
      rw [finite_braidedNicholsAlgebra_iff_finite_diagonal b q
        (isDiagonalBraiding_ofDiagonalSubmodule (V := V) S b q hq)]
      exact hinf)

/-- In characteristic `0`, any nonzero vector `v` with `braid (v ⊗ₜ v) = v ⊗ₜ v` forces
`BraidedNicholsAlgebra K V` to be infinite-dimensional over `K`. -/
theorem not_finite_braidedNicholsAlgebra_of_braid_self_eq_self [CharZero K] {v : V} (hv : v ≠ 0)
    (hc : BraidedVectorSpace.braid (v ⊗ₜ[K] v) = v ⊗ₜ[K] v) :
    ¬ Module.Finite K (BraidedNicholsAlgebra K V) :=
  not_finite_of_diagonal_span (v := fun _ : Fin 1 ↦ v)
    (Fintype.linearIndependent_iff.mpr fun _ hg i ↦ by
      rw [Fin.sum_univ_one] at hg; rw [Subsingleton.elim i 0]
      exact (smul_eq_zero.mp hg).resolve_right hv)
    (Matrix.of fun _ _ ↦ (1 : K)) (fun _ _ ↦ one_ne_zero) (fun _ _ ↦ by simp [hc])
    (not_finite_of_quantumTruncOrder_eq_top (by simp))

/-- A rank-1 braided vector space with `c(x ⊗ y) = -(y ⊗ x)` has finite-dimensional Nichols
algebra. -/
theorem finite_braidedNicholsAlgebra_of_rankOne_neg_one (e : K ≃ₗ[K] V)
    (hc : ∀ x y : V, BraidedVectorSpace.braid (x ⊗ₜ[K] y) = -(y ⊗ₜ[K] x)) :
    Module.Finite K (BraidedNicholsAlgebra K V) := by
  let b : Module.Basis (Fin 1) K V := (Module.Basis.singleton (Fin 1) K).map e
  let q : Matrix (Fin 1) (Fin 1) K := Matrix.of fun _ _ ↦ (-1 : K)
  rw [finite_braidedNicholsAlgebra_iff_finite_diagonal b q (fun _ _ ↦ by simp [q, hc])]
  exact finite_of_quantumTruncOrder_eq_coe (n := 2) (by simp [q])

/-- A rank-2 braided vector space with negative-swap braiding `c(b i ⊗ b j) = -(b j ⊗ b i)` has
finite-dimensional Nichols algebra. -/
theorem finite_braidedNicholsAlgebra_of_rankTwo_neg_swap (b : Module.Basis (Fin 2) K V)
    (hc : ∀ i j : Fin 2, BraidedVectorSpace.braid (b i ⊗ₜ[K] b j) = -(b j ⊗ₜ[K] b i)) :
    Module.Finite K (BraidedNicholsAlgebra K V) := by
  classical
  let q : Matrix (Fin 2) (Fin 2) K := Matrix.of fun _ _ ↦ (-1 : K)
  rw [finite_braidedNicholsAlgebra_iff_finite_diagonal b q (fun i j ↦ by simp [q, hc i j])]
  have hsq : ∀ i : Fin 2, NicholsAlgebra.ι q i ^ 2 = 0 := fun i ↦ by
    rw [NicholsAlgebra.ι_pow_eq_zero_iff]; simp [q, QAnalogue.qFactorial_succ, QAnalogue.qInt_succ]
  have hcomm : NicholsAlgebra.ι q 1 * NicholsAlgebra.ι q 0 =
      -(NicholsAlgebra.ι q 0 * NicholsAlgebra.ι q 1) := by
    have h := (mul_ι_eq_smul_comm_iff_not_adj q (show (1 : Fin 2) ≠ 0 by decide)).mpr
      (by simp [q, mutualBraiding_def])
    rw [Algebra.smul_def] at h; simpa [q] using h
  let G : Set (NicholsAlgebra q) :=
    {1, NicholsAlgebra.ι q 0, NicholsAlgebra.ι q 1, NicholsAlgebra.ι q 0 * NicholsAlgebra.ι q 1}
  let S : Submodule K (NicholsAlgebra q) := Submodule.span K G
  have hG : ∀ z ∈ G, z ∈ S := fun _ hz ↦ Submodule.subset_span hz
  have hmul : ∀ (i : Fin 2) (y : NicholsAlgebra q), y ∈ S → NicholsAlgebra.ι q i * y ∈ S := by
    intro i y hy
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [mul_add]; exact S.add_mem ha hb)
      (fun r _ _ ha ↦ by rw [Algebra.mul_smul_comm]; exact S.smul_mem r ha) hy
    intro z hz; simp only [G, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> rcases hz with rfl | rfl | rfl | rfl
    · simpa using hG _ (by simp [G])
    · rw [← sq, hsq 0]; exact S.zero_mem
    · exact hG _ (by simp [G])
    · rw [← mul_assoc, ← sq, hsq 0, zero_mul]; exact S.zero_mem
    · simpa using hG _ (by simp [G])
    · rw [hcomm]; exact S.neg_mem (hG _ (by simp [G]))
    · rw [← sq, hsq 1]; exact S.zero_mem
    · rw [← mul_assoc, hcomm, neg_mul, mul_assoc, ← sq, hsq 1, mul_zero, neg_zero]
      exact S.zero_mem
  have htop : S = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    obtain ⟨u, rfl⟩ := NicholsAlgebra.mk_surjective q x
    have hact : ∀ (a : FreeAlgebra K (Fin 2)) (y : NicholsAlgebra q),
        y ∈ S → NicholsAlgebra.mk q a * y ∈ S := fun a ↦ by
      induction a using FreeAlgebra.induction with
      | grade0 r =>
        intro y hy; rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        exact S.smul_mem r hy
      | grade1 i => exact hmul i
      | mul _ _ ih₁ ih₂ => intro y hy; rw [map_mul, mul_assoc]; exact ih₁ _ (ih₂ y hy)
      | add _ _ ih₁ ih₂ => intro y hy; rw [map_add, add_mul]; exact S.add_mem (ih₁ y hy) (ih₂ y hy)
    simpa using hact u 1 (hG _ (by simp [G]))
  have _ : Module.Finite K S :=
    Module.Finite.span_of_finite K (((Set.finite_singleton _).insert _).insert _ |>.insert _)
  exact Module.Finite.equiv (LinearEquiv.ofTop S htop)

/-- Rank-2 affine Cartan $A_1^{(1)}$ obstruction for diagonal Nichols algebras: over a field `K`
of characteristic `0`, if `q 0 0 = q 1 1`, `q 0 0 ^ 2 ≠ 1`, and
`q 0 0 ^ 2 * (q 0 1 * q 1 0) = 1`, then `NicholsAlgebra q` is infinite-dimensional over `K`. -/
theorem not_finite_diagonal_of_cartanA11_ne_sq_one [CharZero K] {q : Matrix (Fin 2) (Fin 2) K}
    (hqdiag : q 0 0 = q 1 1) (hsq : q 0 0 ^ 2 ≠ 1) (hcart : q 0 0 ^ 2 * (q 0 1 * q 1 0) = 1) :
    ¬ Module.Finite K (NicholsAlgebra q) := by
  let u : FreeAlgebra K (Fin 2) :=
    FreeAlgebra.ι K 0 * FreeAlgebra.ι K 1 - q 0 1 • (FreeAlgebra.ι K 1 * FreeAlgebra.ι K 0)
  let c : K := 1 - q 0 1 * q 1 0
  have hc_ne : c ≠ 0 := fun hc0 ↦ by
    rw [(sub_eq_zero.mp hc0).symm, mul_one] at hcart; exact hsq hcart
  have hcol : ∀ k : Fin 2, colTwist q k u = (q 0 k * q 1 k) • u := fun k ↦ by
    simp only [u, map_sub, map_smul, map_mul, colTwist_ι, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_smul, smul_sub]
    congr 1 <;> (congr 1; ring)
  have hd1u : skewDeriv q 1 u = 0 := by
    simp [u, skewDeriv_mul, skewDeriv_ι_of_ne q (show (0 : Fin 2) ≠ 1 by decide)]
  have hd1pow : ∀ n : ℕ, skewDeriv q 1 (u ^ n) = 0 := fun n ↦ by
    induction n with
    | zero => simp
    | succ _ ih => rw [pow_succ, skewDeriv_mul, ih, hd1u, zero_mul, mul_zero, add_zero]
  have hd0u : skewDeriv q 0 u = c • FreeAlgebra.ι K 1 := by
    simp only [u, c, map_sub, map_smul, skewDeriv_mul, skewDeriv_ι_self,
      skewDeriv_ι_of_ne q (show (1 : Fin 2) ≠ 0 by decide), one_mul, mul_zero, add_zero,
      zero_mul, zero_add, colTwist_ι, mul_one, smul_smul, sub_smul, one_smul]
  have hd10 : ∀ n : ℕ,
      skewDeriv q 1 (skewDeriv q 0 (u ^ (n + 1))) = (((n + 1 : ℕ) : K) * c) • (u ^ n) := fun n ↦ by
    induction n with
    | zero => simp [hd0u]
    | succ n ih =>
      rw [pow_succ' u (n + 1), skewDeriv_mul, hd0u, hcol 0, map_add, Algebra.smul_mul_assoc,
        map_smul, skewDeriv_mul, skewDeriv_ι_self, one_mul, hd1pow, mul_zero, add_zero,
        Algebra.smul_mul_assoc, map_smul, skewDeriv_mul, hd1u, zero_mul, zero_add, hcol 1, ih,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, smul_smul, ← pow_succ' u n]
      have hprod : q 0 0 * q 1 0 * (q 0 1 * q 1 1) = 1 := by rw [← hqdiag]; linear_combination hcart
      rw [hprod, one_mul, ← add_smul]; congr 1; push_cast; ring
  let word : ℕ → List (Fin 2) := Nat.rec [] fun _ prev ↦ prev ++ [1, 0]
  have hiter : ∀ n : ℕ, iteratedSkewDeriv q (word n) (u ^ n) =
      ((n.factorial : K) * c ^ n) • (1 : FreeAlgebra K (Fin 2)) := fun n ↦ by
    induction n with
    | zero => simp [word]
    | succ n ih =>
      change iteratedSkewDeriv q (word n ++ [1, 0]) (u ^ (n + 1)) = _
      rw [iteratedSkewDeriv_append, LinearMap.comp_apply, iteratedSkewDeriv_cons_apply,
        iteratedSkewDeriv_cons_apply, iteratedSkewDeriv_nil, LinearMap.id_apply, hd10, map_smul,
        ih, smul_smul]
      congr 1; rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]; ring
  have hpow_ne : ∀ n : ℕ, NicholsAlgebra.mk q u ^ n ≠ 0 := fun n h0 ↦ by
    rw [← map_pow, NicholsAlgebra.mk_eq_zero_iff] at h0; have hw0 := h0 (word n)
    rw [hiter n, map_smul, map_one, smul_eq_mul, mul_one] at hw0
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) (pow_ne_zero n hc_ne) hw0
  have hu_hom : NicholsAlgebra.mk q u ∈ nicholsHomogeneousSubmodule q 2 :=
    mk_mem_nicholsHomogeneousSubmodule q (Submodule.sub_mem _
      (SetLike.mul_mem_graded (FreeAlgebra.ι_mem_homogeneousSubmodule_one K (Fin 2) 0)
        (FreeAlgebra.ι_mem_homogeneousSubmodule_one K (Fin 2) 1))
      (Submodule.smul_mem _ _ (SetLike.mul_mem_graded
        (FreeAlgebra.ι_mem_homogeneousSubmodule_one K (Fin 2) 1)
        (FreeAlgebra.ι_mem_homogeneousSubmodule_one K (Fin 2) 0))))
  have hpow_hom : ∀ n : ℕ, NicholsAlgebra.mk q u ^ n ∈ nicholsHomogeneousSubmodule q (2 * n) :=
    fun n ↦ by simpa [smul_eq_mul, mul_comm] using SetLike.pow_mem_graded n hu_hom
  have hli : LinearIndependent K (fun n : ℕ ↦ NicholsAlgebra.mk q u ^ n) := by
    rw [linearIndependent_iff_injective_finsuppLinearCombination, injective_iff_map_eq_zero]
    intro l hl; ext k; classical
    have hp := congrArg (nicholsHomogeneousProj q (2 * k)) hl
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, map_zero] at hp
    by_cases hk : k ∈ l.support
    · rw [Finset.sum_eq_single k (fun n _ hnk ↦ by
          rw [nicholsHomogeneousProj_def, GradedAlgebra.proj_apply,
            DirectSum.decompose_of_mem_ne _ (hpow_hom n) (by omega : 2 * n ≠ 2 * k), smul_zero])
        (fun h ↦ False.elim (h hk)), nicholsHomogeneousProj_def, GradedAlgebra.proj_apply,
        DirectSum.decompose_of_mem_same _ (hpow_hom k)] at hp
      exact by_contra fun h ↦ hpow_ne k <| by
        rw [← inv_smul_smul₀ h (NicholsAlgebra.mk q u ^ k), hp, smul_zero]
    · exact Finsupp.notMem_support_iff.mp hk
  exact fun _ ↦ Module.Finite.not_linearIndependent_of_infinite _ hli

/-- Rank-2 affine Cartan $A_1^{(1)}$ obstruction for general braided vector spaces: over a field
`K` of characteristic `0`, any two linearly independent vectors `v₀, v₁ : V` with diagonal
braiding `q₀₀ = q₁₁`, `q₀₀^2 ≠ 1`, and `q₀₀^2 (q₀₁ q₁₀) = 1` force `BraidedNicholsAlgebra K V`
to be infinite-dimensional over `K`. -/
theorem not_finite_braidedNicholsAlgebra_of_cartanA11_ne_sq_one [CharZero K] {v₀ v₁ : V}
    (hli : LinearIndependent K ![v₀, v₁]) {q₀₀ q₀₁ q₁₀ : K} (hsq : q₀₀ ^ 2 ≠ 1)
    (hcart : q₀₀ ^ 2 * (q₀₁ * q₁₀) = 1)
    (hc00 : BraidedVectorSpace.braid (v₀ ⊗ₜ[K] v₀) = q₀₀ • (v₀ ⊗ₜ[K] v₀))
    (hc11 : BraidedVectorSpace.braid (v₁ ⊗ₜ[K] v₁) = q₀₀ • (v₁ ⊗ₜ[K] v₁))
    (hc01 : BraidedVectorSpace.braid (v₀ ⊗ₜ[K] v₁) = q₀₁ • (v₁ ⊗ₜ[K] v₀))
    (hc10 : BraidedVectorSpace.braid (v₁ ⊗ₜ[K] v₀) = q₁₀ • (v₀ ⊗ₜ[K] v₁)) :
    ¬ Module.Finite K (BraidedNicholsAlgebra K V) := by
  let q : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => q₀₀ | 0, 1 => q₀₁ | 1, 0 => q₁₀ | 1, 1 => q₀₀
  have h00 : q₀₀ ≠ 0 := fun h0 ↦ by simp [h0] at hcart
  have h01 : q₀₁ ≠ 0 := fun h0 ↦ by simp [h0] at hcart
  have h10 : q₁₀ ≠ 0 := fun h0 ↦ by simp [h0] at hcart
  exact not_finite_of_diagonal_span hli q
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simpa [q])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [q, hc00, hc01, hc10, hc11])
    (not_finite_diagonal_of_cartanA11_ne_sq_one (q := q) rfl hsq hcart)

end BaseCasesAndObstructions

end NicholsAlgebra
