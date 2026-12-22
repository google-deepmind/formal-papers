module

public import PaperLib.Algebra.Vertex.Zhu.ModeLie
public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.LinearAlgebra.TensorProduct.Basic

import TauCeti.Algebra.Lie.UniversalEnveloping.Grading
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Decomposition

/-!
# Generalized Verma Modules and Formal Fields over the Mode Lie Algebra

Constructs the generalized Verma module $M_0(Z) = U(\hat{\mathfrak{g}}(V)_+) \otimes_K Z$ over
the mode Lie algebra `ModeLieAlgebra A` for any left `ZhuAlgebra hgr`-module `Z` of a
grading-restricted formal vertex algebra `A : FormalVertexAxioms K V` over a characteristic-zero
field `K`, together with its internal $\mathbb{N}$-grading, universal Lie-module lift, and
mutually local formal fields:

1. **Triangular weight characterizations & generalized Verma representation**: Recovers the exact
   weight-sum descriptions of `modeLiePos hgr` and `modeLieNonpos hgr`, equips `VermaModule hgr Z`
   with its `UniversalEnvelopingAlgebra K (ModeLieAlgebra A)`-representation `vermaRep hgr Z` via
   the PBW equivalence `LieSubalgebra.mulEquiv`, proves vacuum normalization
   `vermaRep_ι_modeLie_vacuum`, establishes the internal $\mathbb{N}$-grading `vermaGrad hgr Z`
   with projections `vermaProj hgr Z` and top-level identification `vermaGrad_zero_eq_range`,
   proves the graded mode shift `vermaRep_ι_mem_vermaGrad`, positive-degree spanning
   `vermaGrad_succ_le_span`, and the universal Lie-module lift `vermaLift hgr Z`.
2. **Verma formal fields, locality, and nonnegative residue products**: Packages the mode
   operators $a_{[n]}$ into `vermaField hgr Z : V →ₗ[K] VertexOperator K (VermaModule hgr Z)`,
   proves vacuum normalization `vermaField_vacuum`, translation covariance `vermaField_translation`,
   graded mode shift `vermaField_ncoeff_mem`, Borcherds mode commutators
   `lie_ncoeff_vermaField_eq_sum`, mutual locality `vermaField_isLocalOfOrder`, and compatibility
   with all nonnegative residue products `vermaField_ncoeff_natCast`.
3. **Non-vacuity witness**: Verifies nontriviality of `VermaModule` on $(\mathbb{C}, 0)$.

## Main declarations

- `VertexAlgebra.VermaModule`,
  `VertexAlgebra.vermaEquiv`,
  `VertexAlgebra.vermaRep`,
  `VertexAlgebra.vermaTopIncl`,
  `VertexAlgebra.vermaTopIncl_injective`,
  `VertexAlgebra.vermaRep_ι_modeLie_vacuum`,
  `VertexAlgebra.vermaGrad`,
  `VertexAlgebra.vermaProj`,
  `VertexAlgebra.vermaProj_of_mem_eq`,
  `VertexAlgebra.vermaProj_of_mem_ne`,
  `VertexAlgebra.isInternal_vermaGrad`,
  `VertexAlgebra.vermaGrad_zero_eq_range`,
  `VertexAlgebra.vermaRep_ι_modeLie_topIncl_of_eq`,
  `VertexAlgebra.vermaRep_ι_modeLie_topIncl_of_le`,
  `VertexAlgebra.vermaRep_ι_mem_vermaGrad`,
  `VertexAlgebra.vermaGrad_succ_le_span`,
  `VertexAlgebra.vermaLift`,
  `VertexAlgebra.vermaLift_topIncl`,
  `VertexAlgebra.vermaLift_vermaRep`.
- `VertexAlgebra.vermaField`,
  `VertexAlgebra.ncoeff_vermaField`,
  `VertexAlgebra.vermaLift_vermaField`,
  `VertexAlgebra.vermaField_vacuum`,
  `VertexAlgebra.vermaField_translation`,
  `VertexAlgebra.vermaField_ncoeff_mem`,
  `VertexAlgebra.lie_ncoeff_vermaField_eq_sum`,
  `VertexAlgebra.vermaField_isLocalOfOrder`,
  `VertexAlgebra.vermaField_ncoeff_natCast`.
- `VertexAlgebra.nontrivial_vermaModule_zero_derivation_complex`.

## References

* Masahiko Miyamoto, *Rationality of holomorphic vertex operator algebras*, arXiv:2303.12268
  (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset TauCeti VertexOperator
open scoped DirectSum TensorProduct VertexOperator

attribute [local instance 100] LieRing.ofAssociativeRing

namespace VertexAlgebra
open PaperLib.Algebra.Vertex

/-! ### Internal finite-difference, modular-complement, and action helpers -/

section InternalHelpers

private lemma finsum_eq_sum_range_of_vanish {M : Type*} [AddCommGroup M] (f : ℕ → M) {N : ℕ}
    (hf : ∀ i : ℕ, N ≤ i → f i = 0) : ∑ᶠ i : ℕ, f i = ∑ i ∈ range N, f i :=
  finsum_eq_sum_of_support_subset f fun i hi ↦ by
    rw [mem_coe, mem_range]; by_contra! hge; exact hi (hf i hge)

private lemma sum_antidiagonal_choose_mul_ringChoose (N j : ℕ) (m : ℤ) :
    ∑ pq ∈ HasAntidiagonal.antidiagonal N,
        (N.choose pq.1 : ℤ) * (-1 : ℤ) ^ pq.2 * Ring.choose (m + pq.1) j =
      if N ≤ j then Ring.choose m (j - N) else 0 := by
  induction N generalizing j m with
  | zero => simp
  | succ N ih =>
    have hstep :
        ∑ pq ∈ HasAntidiagonal.antidiagonal (N + 1),
            ((N + 1).choose pq.1 : ℤ) * (-1 : ℤ) ^ pq.2 * Ring.choose (m + pq.1) j =
          (∑ pq ∈ HasAntidiagonal.antidiagonal N,
              (N.choose pq.1 : ℤ) * (-1 : ℤ) ^ pq.2 * Ring.choose (m + 1 + pq.1) j) -
          (∑ pq ∈ HasAntidiagonal.antidiagonal N,
              (N.choose pq.1 : ℤ) * (-1 : ℤ) ^ pq.2 * Ring.choose (m + pq.1) j) := by
      rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun i r ↦
            ((N + 1).choose i : ℤ) * (-1 : ℤ) ^ r * Ring.choose (m + i) j),
        Nat.sum_antidiagonal_eq_sum_range_succ (fun i r ↦
            (N.choose i : ℤ) * (-1 : ℤ) ^ r * Ring.choose (m + 1 + i) j),
        Nat.sum_antidiagonal_eq_sum_range_succ (fun i r ↦
            (N.choose i : ℤ) * (-1 : ℤ) ^ r * Ring.choose (m + i) j)]
      rw [sum_range_succ (fun i ↦
            ((N + 1).choose i : ℤ) * (-1 : ℤ) ^ (N + 1 - i) * Ring.choose (m + i) j) (N + 1),
        sum_range_succ' (fun i ↦
            ((N + 1).choose i : ℤ) * (-1 : ℤ) ^ (N + 1 - i) * Ring.choose (m + i) j) N,
        sum_range_succ (fun i ↦
            (N.choose i : ℤ) * (-1 : ℤ) ^ (N - i) * Ring.choose (m + 1 + i) j) N,
        sum_range_succ' (fun i ↦
            (N.choose i : ℤ) * (-1 : ℤ) ^ (N - i) * Ring.choose (m + i) j) N]
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.cast_zero, add_zero,
        Nat.sub_zero, Nat.sub_self, pow_zero, one_mul, mul_one]
      have hmid :
          ∑ i ∈ range N, ((N + 1).choose (i + 1) : ℤ) * (-1 : ℤ) ^ (N + 1 - (i + 1)) *
              Ring.choose (m + ↑(i + 1)) j =
            (∑ i ∈ range N, (N.choose i : ℤ) * (-1 : ℤ) ^ (N - i) *
                Ring.choose (m + 1 + i) j) -
            (∑ i ∈ range N, (N.choose (i + 1) : ℤ) * (-1 : ℤ) ^ (N - (i + 1)) *
                Ring.choose (m + ↑(i + 1)) j) := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun i hi ↦ ?_
        have hiN : i + 1 ≤ N := mem_range.mp hi
        rw [Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ_eq_sub,
          show N - i = (N - (i + 1)) + 1 by omega, pow_succ,
          show m + ↑(i + 1) = m + 1 + i by omega]
        ring
      rw [hmid, show m + ↑(N + 1) = m + 1 + N by omega, pow_succ]
      ring
    rw [hstep, ih j (m + 1), ih j m]
    by_cases hNj : N + 1 ≤ j
    · have hle : N ≤ j := by omega
      simp only [hle, hNj, ↓reduceIte]
      rw [show j - N = (j - (N + 1)) + 1 by omega, Ring.choose_succ_succ]
      ring
    · simp only [hNj, ↓reduceIte]
      by_cases hNj' : N ≤ j
      · have heq : j = N := by omega
        subst heq
        simp
      · simp [hNj']

private lemma eq_of_le_of_isCompl_of_sup_eq_top {K M : Type*} [Field K] [AddCommGroup M]
    [Module K M] {P Q A B : Submodule K M} (hPA : P ≤ A) (hQB : Q ≤ B) (hPQ : P ⊔ Q = ⊤)
    (hAB : IsCompl A B) : A = P ∧ B = Q := by
  refine ⟨le_antisymm (fun x hx ↦ ?_) hPA, le_antisymm (fun x hx ↦ ?_) hQB⟩
  · have hmem : x ∈ P ⊔ Q := by rw [hPQ]; trivial
    rcases Submodule.mem_sup.mp hmem with ⟨p, hp, q, hq, rfl⟩
    have hq0 : q = 0 := by
      have hqA : q ∈ A := by
        have := A.sub_mem hx (hPA hp)
        rwa [add_sub_cancel_left] at this
      exact Submodule.disjoint_def.mp hAB.disjoint q hqA (hQB hq)
    simpa [hq0] using hp
  · have hmem : x ∈ P ⊔ Q := by rw [hPQ]; trivial
    rcases Submodule.mem_sup.mp hmem with ⟨p, hp, q, hq, rfl⟩
    have hp0 : p = 0 := by
      have hpB : p ∈ B := by
        have := B.sub_mem hx (hQB hq)
        rwa [add_sub_cancel_right] at this
      exact Submodule.disjoint_def.mp hAB.disjoint p (hPA hp) hpB
    simpa [hp0] using hq

private lemma coe_modeLiePos_and_nonpos {K V : Type*} [Field K] [CharZero K] [AddCommGroup V]
    [Module K V] {A : FormalVertexAxioms K V} {L0 : V →ₗ[K] V} {weight : ℤ → Submodule K V}
    (hgr : A.IsGradingRestricted L0 weight) :
    (modeLiePos hgr : Submodule K (ModeLieAlgebra A)) =
        (⨆ (d : ℤ) (_ : 0 < d), modeLieWeight hgr d) ∧
      (modeLieNonpos hgr : Submodule K (ModeLieAlgebra A)) =
        (⨆ (d : ℤ) (_ : d ≤ 0), modeLieWeight hgr d) := by
  refine eq_of_le_of_isCompl_of_sup_eq_top
    (iSup₂_le fun d hd _ hx ↦ mem_modeLiePos_of_mem_weight hgr hd hx)
    (iSup₂_le fun d hd _ hx ↦ mem_modeLieNonpos_of_mem_weight hgr hd hx)
    (eq_top_iff.mpr ?_) (isCompl_modeLiePos_modeLieNonpos hgr)
  rw [← (isInternal_modeLieWeight hgr).submodule_iSup_eq_top]
  refine iSup_le fun d ↦ ?_
  rcases lt_or_ge 0 d with hd | hd
  · exact le_sup_of_le_left (le_iSup₂ (f := fun e (_ : 0 < e) ↦ modeLieWeight hgr e) d hd)
  · exact le_sup_of_le_right (le_iSup₂ (f := fun e (_ : e ≤ 0) ↦ modeLieWeight hgr e) d hd)

private lemma zhuModule_smul_comm {K V Z : Type*} [Field K] [CharZero K] [AddCommGroup V]
    [Module K V] {A : FormalVertexAxioms K V} {L0 : V →ₗ[K] V} {weight : ℤ → Submodule K V}
    (hgr : A.IsGradingRestricted L0 weight) [AddCommGroup Z] [Module K Z]
    [Module (ZhuAlgebra hgr) Z] [IsScalarTower K (ZhuAlgebra hgr) Z]
    (r : K) (x : ZhuAlgebra hgr) (z : Z) : r • (x • z) = x • (r • z) := by
  rw [← smul_assoc, Algebra.smul_def, Algebra.commutes, mul_smul, algebraMap_smul]

private def zhuModuleActionAlgHom {K V Z : Type*} [Field K] [CharZero K] [AddCommGroup V]
    [Module K V] {A : FormalVertexAxioms K V} {L0 : V →ₗ[K] V} {weight : ℤ → Submodule K V}
    (hgr : A.IsGradingRestricted L0 weight) [AddCommGroup Z] [Module K Z]
    [Module (ZhuAlgebra hgr) Z] [IsScalarTower K (ZhuAlgebra hgr) Z] :
    ZhuAlgebra hgr →ₐ[K] Module.End K Z where
  toFun x :=
    { toFun := fun z ↦ x • z
      map_add' := smul_add x
      map_smul' := fun r z ↦ by
        rw [RingHom.id_apply, ← zhuModule_smul_comm hgr r x z] }
  map_one' := LinearMap.ext fun z ↦ one_smul (ZhuAlgebra hgr) z
  map_mul' x y := LinearMap.ext fun z ↦ mul_smul x y z
  map_zero' := LinearMap.ext fun z ↦ zero_smul (ZhuAlgebra hgr) z
  map_add' x y := LinearMap.ext fun z ↦ add_smul x y z
  commutes' r := LinearMap.ext fun z ↦ algebraMap_smul (ZhuAlgebra hgr) r z

private lemma nsmul_zsmul_zsmul {G : Type*} [AddCommGroup G] (a : ℕ) (b c : ℤ) (x : G) :
    a • b • c • x = ((a : ℤ) * b * c) • x := by
  rw [← natCast_zsmul, smul_smul, smul_smul, mul_assoc]

end InternalHelpers

/-! ### 1. Positive Lie grading and generalized Verma representation -/

section VermaConstruction

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  {A : FormalVertexAxioms K V} {L0 : V →ₗ[K] V} {weight : ℤ → Submodule K V}

/-- The $\mathbb{N}$-grading of the positive mode Lie subalgebra $\hat{\mathfrak{g}}(V)_+$,
vanishing in degree $0$ and equal to $\hat{\mathfrak{g}}(V)_{(n+1)}$ in degree $n + 1$. -/
private def posWeight (hgr : A.IsGradingRestricted L0 weight) :
    ℕ → Submodule K (modeLiePos hgr)
  | 0 => ⊥
  | n + 1 => (modeLieWeight hgr (n + 1 : ℤ)).comap (modeLiePos hgr).toSubmodule.subtype

private lemma mem_posWeight_succ_iff (hgr : A.IsGradingRestricted L0 weight) (n : ℕ)
    (x : modeLiePos hgr) :
    x ∈ posWeight hgr (n + 1) ↔ x.val ∈ modeLieWeight hgr (n + 1 : ℤ) := Iff.rfl

private lemma isInternal_posWeight (hgr : A.IsGradingRestricted L0 weight) :
    DirectSum.IsInternal (posWeight hgr) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨iSupIndep_def.mpr fun i ↦ Submodule.disjoint_def.mpr fun x hx₁ hx₂ ↦ ?_,
    eq_top_iff.mpr fun x _ ↦ ?_⟩
  · cases i with
    | zero => exact hx₁
    | succ i =>
      have hle : (⨆ (j : ℕ) (_ : j ≠ i + 1), posWeight hgr j) ≤
          (⨆ (d : ℤ) (_ : d ≠ (i + 1 : ℤ)), modeLieWeight hgr d).comap
            (modeLiePos hgr).toSubmodule.subtype := iSup₂_le fun j hji ↦ by
        cases j with
        | zero => simp [posWeight]
        | succ j =>
          refine Submodule.comap_mono ?_
          exact le_iSup₂ (f := fun d (_ : d ≠ (i + 1 : ℤ)) ↦ modeLieWeight hgr d)
            (j + 1 : ℤ) (by omega)
      have hdisj := Submodule.disjoint_def.mp
        (iSupIndep_def.mp (isInternal_modeLieWeight hgr).submodule_iSupIndep (i + 1 : ℤ))
      exact Subtype.ext (hdisj x.val hx₁ (hle hx₂))
  · have hx : x.val ∈ ⨆ (d : ℤ) (_ : 0 < d), modeLieWeight hgr d :=
      (coe_modeLiePos_and_nonpos hgr).1 ▸ x.property
    have hmem : x.val ∈ (⨆ n : ℕ, posWeight hgr n).map (modeLiePos hgr).toSubmodule.subtype := by
      refine Submodule.iSup_induction
        (p := fun d ↦ ⨆ (_ : 0 < d), modeLieWeight hgr d)
        (motive := fun y ↦
          y ∈ (⨆ n : ℕ, posWeight hgr n).map (modeLiePos hgr).toSubmodule.subtype)
        hx (fun d y hy ↦ Submodule.iSup_induction
          (p := fun _ : 0 < d ↦ modeLieWeight hgr d)
          (motive := fun z ↦
            z ∈ (⨆ n : ℕ, posWeight hgr n).map (modeLiePos hgr).toSubmodule.subtype)
          hy (fun hd z hz ↦ ?_) (by simp) (fun _ _ h₁ h₂ ↦ Submodule.add_mem _ h₁ h₂))
        (by simp) (fun _ _ h₁ h₂ ↦ Submodule.add_mem _ h₁ h₂)
      set n := (d - 1).toNat
      have hdn : d = (n + 1 : ℤ) := by omega
      refine Submodule.mem_map.mpr
        ⟨⟨z, mem_modeLiePos_of_mem_weight hgr hd hz⟩,
          Submodule.mem_iSup_of_mem (n + 1) ?_, rfl⟩
      rw [mem_posWeight_succ_iff, ← hdn]; exact hz
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hmem
    rwa [show x = y from Subtype.ext hyx.symm]

@[instance_reducible]
private def posWeightGradedLieAlgebra (hgr : A.IsGradingRestricted L0 weight) :
    GradedLieAlgebra (posWeight hgr) :=
  { (isInternal_posWeight hgr).chooseDecomposition with
    bracket_mem := fun {i j} {x y} hx hy ↦ by
      cases i with
      | zero =>
        rw [posWeight, Submodule.mem_bot] at hx; subst hx; simp
      | succ i =>
        cases j with
        | zero =>
          rw [posWeight, Submodule.mem_bot] at hy; subst hy; simp
        | succ j =>
          rw [vadd_eq_add, show i + 1 + (j + 1) = (i + j + 1) + 1 by omega,
            mem_posWeight_succ_iff]
          have hbr : ⁅(x : ModeLieAlgebra A), (y : ModeLieAlgebra A)⁆ ∈
              modeLieWeight hgr (((i : ℤ) + 1) + ((j : ℤ) + 1)) :=
            lie_mem_modeLieWeight hgr hx hy
          rwa [show ((i : ℤ) + 1) + ((j : ℤ) + 1) = ((i + j + 1 : ℕ) : ℤ) + 1 by omega] at hbr }

private lemma homogeneousSubmodule_posWeight_zero (hgr : A.IsGradingRestricted L0 weight) :
    TauCeti.UniversalEnvelopingAlgebra.homogeneousSubmodule (posWeight hgr) 0 =
      Submodule.span K {(1 : UniversalEnvelopingAlgebra K (modeLiePos hgr))} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr <| by
    rintro _ rfl; exact SetLike.GradedOne.one_mem)
  rw [TauCeti.UniversalEnvelopingAlgebra.homogeneousSubmodule_le_iff]
  intro l hl
  cases l with
  | nil => exact Submodule.subset_span rfl
  | cons a t =>
    simp only [List.map_cons, List.sum_cons, Nat.add_eq_zero_iff] at hl
    rcases a with ⟨i, y⟩
    dsimp only at hl
    obtain rfl : i = 0 := hl.1
    have hy0 : (y : modeLiePos hgr) = 0 := by simpa [posWeight] using y.property
    simp [hy0]

variable (hgr : A.IsGradingRestricted L0 weight) (Z : Type*)
  [AddCommGroup Z] [Module K Z]

/-- The **generalized Verma module** $M_0(Z) = U(\hat{\mathfrak{g}}(V)_+) \otimes_K Z$ over
`ModeLieAlgebra A` induced from a left `ZhuAlgebra hgr`-module `Z`, wrapped as a nominal carrier so
endomorphism and vertex-operator instances remain opaque and lightweight. -/
@[ext]
structure VermaModule where
  /-- The underlying tensor in `UniversalEnvelopingAlgebra K (modeLiePos hgr) ⊗[K] Z`. -/
  val : UniversalEnvelopingAlgebra K (modeLiePos hgr) ⊗[K] Z

/-- Zero element of `VermaModule hgr Z`. -/
instance instZeroVermaModule : Zero (VermaModule hgr Z) := ⟨⟨0⟩⟩

/-- Addition on `VermaModule hgr Z`. -/
instance instAddVermaModule : Add (VermaModule hgr Z) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

/-- Negation on `VermaModule hgr Z`. -/
instance instNegVermaModule : Neg (VermaModule hgr Z) := ⟨fun x ↦ ⟨-x.val⟩⟩

/-- Subtraction on `VermaModule hgr Z`. -/
instance instSubVermaModule : Sub (VermaModule hgr Z) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

/-- Scalar multiplication by `K` on `VermaModule hgr Z`. -/
instance instSMulVermaModule : SMul K (VermaModule hgr Z) := ⟨fun r x ↦ ⟨r • x.val⟩⟩

/-- Additive commutative group structure on `VermaModule hgr Z`. -/
instance instAddCommGroupVermaModule : AddCommGroup (VermaModule hgr Z) where
  add_assoc x y z := VermaModule.ext (add_assoc x.val y.val z.val)
  zero_add x := VermaModule.ext (zero_add x.val)
  add_zero x := VermaModule.ext (add_zero x.val)
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero x := VermaModule.ext (zero_nsmul x.val)
  nsmul_succ n x := VermaModule.ext (succ_nsmul x.val n)
  zsmul n x := ⟨n • x.val⟩
  zsmul_zero' x := VermaModule.ext (zero_zsmul x.val)
  zsmul_succ' n x := VermaModule.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := VermaModule.ext (SubNegMonoid.zsmul_neg' n x.val)
  sub_eq_add_neg x y := VermaModule.ext (sub_eq_add_neg x.val y.val)
  neg_add_cancel x := VermaModule.ext (neg_add_cancel x.val)
  add_comm x y := VermaModule.ext (add_comm x.val y.val)

/-- `K`-module structure on `VermaModule hgr Z`. -/
instance instModuleVermaModule : Module K (VermaModule hgr Z) where
  one_smul x := VermaModule.ext (one_smul K x.val)
  mul_smul r s x := VermaModule.ext (mul_smul r s x.val)
  smul_zero r := VermaModule.ext (smul_zero r)
  smul_add r x y := VermaModule.ext (smul_add r x.val y.val)
  add_smul r s x := VermaModule.ext (add_smul r s x.val)
  zero_smul x := VermaModule.ext (zero_smul K x.val)

/-- Canonical `K`-linear equivalence identifying `VermaModule hgr Z` with
`UniversalEnvelopingAlgebra K (modeLiePos hgr) ⊗[K] Z`. -/
def vermaEquiv :
    VermaModule hgr Z ≃ₗ[K] UniversalEnvelopingAlgebra K (modeLiePos hgr) ⊗[K] Z where
  toFun := VermaModule.val
  invFun := VermaModule.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma verma_mk_add (x y : UniversalEnvelopingAlgebra K (modeLiePos hgr) ⊗[K] Z) :
    (⟨x + y⟩ : VermaModule hgr Z) = ⟨x⟩ + ⟨y⟩ := rfl

private lemma verma_mk_zero : (⟨0⟩ : VermaModule hgr Z) = 0 := rfl

/-- The canonical top-level inclusion $z \mapsto 1 \otimes z$ of `Z` into `VermaModule hgr Z`. -/
def vermaTopIncl : Z →ₗ[K] VermaModule hgr Z where
  toFun z := ⟨(1 : UniversalEnvelopingAlgebra K (modeLiePos hgr)) ⊗ₜ[K] z⟩
  map_add' _ _ := VermaModule.ext (TensorProduct.tmul_add _ _ _)
  map_smul' _ _ := VermaModule.ext (TensorProduct.tmul_smul _ _ _)

/-- Evaluation of `vermaTopIncl hgr Z` on `z : Z`. -/
@[simp, grind =]
theorem vermaTopIncl_apply (z : Z) :
    (vermaTopIncl hgr Z z).val = (1 : UniversalEnvelopingAlgebra K (modeLiePos hgr)) ⊗ₜ[K] z := by
  rfl

private def vermaCounit : UniversalEnvelopingAlgebra K (modeLiePos hgr) →ₐ[K] K :=
  UniversalEnvelopingAlgebra.lift K (0 : modeLiePos hgr →ₗ⁅K⁆ K)

private def vermaTopProj : VermaModule hgr Z →ₗ[K] Z :=
  (TensorProduct.lift
    { toFun := fun x ↦ (vermaCounit hgr x) • LinearMap.id
      map_add' := fun x₁ x₂ ↦ by simp [add_smul]
      map_smul' := fun r x ↦ by simp [mul_smul] }).comp (vermaEquiv hgr Z).toLinearMap

private lemma vermaTopProj_topIncl (z : Z) :
    vermaTopProj hgr Z (vermaTopIncl hgr Z z) = z := by
  change (vermaCounit hgr 1) • z = z
  rw [map_one, one_smul]

/-- The top-level inclusion `vermaTopIncl hgr Z : Z →ₗ[K] VermaModule hgr Z` is injective. -/
theorem vermaTopIncl_injective : Function.Injective (vermaTopIncl hgr Z) :=
  Function.LeftInverse.injective (vermaTopProj_topIncl hgr Z)

/-- The degree-$d$ subspace of `VermaModule hgr Z`, spanned by pure tensors $x \otimes z$ with $x$
homogeneous of Lie degree $d$ in $U(\hat{\mathfrak{g}}(V)_+)$. -/
def vermaGrad (d : ℕ) : Submodule K (VermaModule hgr Z) :=
  Submodule.span K { u : VermaModule hgr Z |
    ∃ (x : UniversalEnvelopingAlgebra K (modeLiePos hgr)) (z : Z),
      x ∈ TauCeti.UniversalEnvelopingAlgebra.homogeneousSubmodule (posWeight hgr) d ∧
        u = ⟨x ⊗ₜ[K] z⟩ }

private lemma tmul_mem_vermaGrad {d : ℕ} {x : UniversalEnvelopingAlgebra K (modeLiePos hgr)}
    (hx : x ∈ TauCeti.UniversalEnvelopingAlgebra.homogeneousSubmodule (posWeight hgr) d) (z : Z) :
    (⟨x ⊗ₜ[K] z⟩ : VermaModule hgr Z) ∈ vermaGrad hgr Z d :=
  Submodule.subset_span ⟨x, z, hx, rfl⟩

/-- The canonical projection onto the degree-$d$ graded summand `vermaGrad hgr Z d` of
`VermaModule hgr Z`. -/
def vermaProj (d : ℕ) : Module.End K (VermaModule hgr Z) :=
  let _ : GradedLieAlgebra (posWeight hgr) := posWeightGradedLieAlgebra hgr
  let p : Module.End K (UniversalEnvelopingAlgebra K (modeLiePos hgr)) :=
    (TauCeti.UniversalEnvelopingAlgebra.homogeneousSubmodule (posWeight hgr) d).subtype ∘ₗ
      DirectSum.component K ℕ
        (fun i ↦ TauCeti.UniversalEnvelopingAlgebra.homogeneousSubmodule (posWeight hgr) i) d ∘ₗ
      (DirectSum.decomposeLinearEquiv
        (TauCeti.UniversalEnvelopingAlgebra.homogeneousSubmodule (posWeight hgr))).toLinearMap
  (vermaEquiv hgr Z).symm.toLinearMap ∘ₗ TensorProduct.map p LinearMap.id ∘ₗ
    (vermaEquiv hgr Z).toLinearMap

/-- `vermaProj hgr Z d` fixes every vector in `vermaGrad hgr Z d`. -/
theorem vermaProj_of_mem_eq {d : ℕ} {u : VermaModule hgr Z} (hu : u ∈ vermaGrad hgr Z d) :
    vermaProj hgr Z d u = u := by
  let _ : GradedLieAlgebra (posWeight hgr) := posWeightGradedLieAlgebra hgr
  refine Submodule.span_induction (p := fun w _ ↦ vermaProj hgr Z d w = w) ?_ (map_zero _)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂]) (fun r _ _ h ↦ by rw [map_smul, h]) hu
  rintro _ ⟨x, z, hx, rfl⟩
  apply VermaModule.ext
  change TensorProduct.map _ LinearMap.id (x ⊗ₜ[K] z) = x ⊗ₜ[K] z
  simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.id_apply,
      LinearEquiv.coe_toLinearMap]
  congr 1
  rw [DirectSum.decomposeLinearEquiv_apply_coe
      (TauCeti.UniversalEnvelopingAlgebra.homogeneousSubmodule (posWeight hgr)) d ⟨x, hx⟩,
    DirectSum.component.of]
  simp only [↓reduceDIte]
  rfl

/-- `vermaProj hgr Z d` annihilates `vermaGrad hgr Z i` whenever `i ≠ d`. -/
theorem vermaProj_of_mem_ne {i d : ℕ} (h : i ≠ d) {u : VermaModule hgr Z}
    (hu : u ∈ vermaGrad hgr Z i) : vermaProj hgr Z d u = 0 := by
  let _ : GradedLieAlgebra (posWeight hgr) := posWeightGradedLieAlgebra hgr
  refine Submodule.span_induction (p := fun w _ ↦ vermaProj hgr Z d w = 0) ?_ (map_zero _)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂, add_zero])
    (fun r _ _ h' ↦ by rw [map_smul, h', smul_zero]) hu
  rintro _ ⟨x, z, hx, rfl⟩
  apply VermaModule.ext
  change TensorProduct.map _ LinearMap.id (x ⊗ₜ[K] z) = 0
  simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.id_apply,
      LinearEquiv.coe_toLinearMap]
  have h0 : ((DirectSum.component K ℕ
      (fun j ↦ TauCeti.UniversalEnvelopingAlgebra.homogeneousSubmodule (posWeight hgr) j) d)
        (DirectSum.decomposeLinearEquiv
          (TauCeti.UniversalEnvelopingAlgebra.homogeneousSubmodule (posWeight hgr)) x) :
        UniversalEnvelopingAlgebra K (modeLiePos hgr)) = 0 := by
    rw [DirectSum.decomposeLinearEquiv_apply_coe
        (TauCeti.UniversalEnvelopingAlgebra.homogeneousSubmodule (posWeight hgr)) i ⟨x, hx⟩,
      DirectSum.component.of]
    simp only [h, ↓reduceDIte]
    rfl
  change ((DirectSum.component K ℕ
      (fun j ↦ TauCeti.UniversalEnvelopingAlgebra.homogeneousSubmodule (posWeight hgr) j) d)
        (DirectSum.decomposeLinearEquiv
          (TauCeti.UniversalEnvelopingAlgebra.homogeneousSubmodule (posWeight hgr)) x) :
        UniversalEnvelopingAlgebra K (modeLiePos hgr)) ⊗ₜ[K] z = 0
  rw [h0, TensorProduct.zero_tmul]

/-- **Internal $\mathbb{N}$-grading of `VermaModule hgr Z`**:
$M_0(Z) = \bigoplus_{d \in \mathbb{N}} M_0(Z)_{(d)}$. -/
theorem isInternal_vermaGrad : DirectSum.IsInternal (vermaGrad hgr Z) := by
  let _ : GradedLieAlgebra (posWeight hgr) := posWeightGradedLieAlgebra hgr
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨iSupIndep_def.mpr fun i ↦ Submodule.disjoint_def.mpr fun u hu₁ hu₂ ↦ ?_,
    eq_top_iff.mpr fun u _ ↦ ?_⟩
  · have h1 := vermaProj_of_mem_eq hgr Z hu₁
    have h2 : vermaProj hgr Z i u = 0 :=
      Submodule.iSup_induction (p := fun j ↦ ⨆ (_ : j ≠ i), vermaGrad hgr Z j)
        (motive := fun w ↦ vermaProj hgr Z i w = 0) hu₂
        (fun j w hw ↦ Submodule.iSup_induction (p := fun _ : j ≠ i ↦ vermaGrad hgr Z j)
          (motive := fun w ↦ vermaProj hgr Z i w = 0) hw
          (fun hji _ hw' ↦ vermaProj_of_mem_ne hgr Z hji hw')
          (map_zero _) (fun _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂, add_zero]))
        (map_zero _) (fun _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂, add_zero])
    exact h1.symm.trans h2
  · cases u with | mk t =>
    refine TensorProduct.inductionOn t (fun x z ↦ ?_)
      (fun _ _ h₁ h₂ ↦ Submodule.add_mem _ h₁ h₂)
    have hxtop : x ∈ ⨆ d : ℕ,
        TauCeti.UniversalEnvelopingAlgebra.homogeneousSubmodule (posWeight hgr) d := by
      rw [(TauCeti.UniversalEnvelopingAlgebra.isInternal_homogeneousSubmodule
        (posWeight hgr)).submodule_iSup_eq_top]
      trivial
    refine Submodule.iSup_induction
      (p := TauCeti.UniversalEnvelopingAlgebra.homogeneousSubmodule (posWeight hgr))
      (motive := fun y ↦ (⟨y ⊗ₜ[K] z⟩ : VermaModule hgr Z) ∈ ⨆ d : ℕ, vermaGrad hgr Z d) hxtop
      (fun d y hy ↦ Submodule.mem_iSup_of_mem d (tmul_mem_vermaGrad hgr Z hy z))
      (by rw [TensorProduct.zero_tmul, verma_mk_zero]; exact Submodule.zero_mem _)
      (fun _ _ h₁ h₂ ↦ by
        rw [TensorProduct.add_tmul, verma_mk_add]; exact Submodule.add_mem _ h₁ h₂)

/-- The degree-$0$ subspace `vermaGrad hgr Z 0` coincides with the range of `vermaTopIncl hgr Z`. -/
theorem vermaGrad_zero_eq_range : vermaGrad hgr Z 0 = LinearMap.range (vermaTopIncl hgr Z) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨x, z, hx, rfl⟩
    rw [homogeneousSubmodule_posWeight_zero hgr, Submodule.mem_span_singleton] at hx
    obtain ⟨r, rfl⟩ := hx
    exact ⟨r • z, VermaModule.ext <| by
      rw [vermaTopIncl_apply, TensorProduct.tmul_smul, TensorProduct.smul_tmul']⟩
  · rintro _ ⟨z, rfl⟩
    exact tmul_mem_vermaGrad hgr Z SetLike.GradedOne.one_mem z

/-- Every top-level vector `vermaTopIncl hgr Z z` lies in `vermaGrad hgr Z 0`. -/
theorem vermaTopIncl_mem_vermaGrad_zero (z : Z) :
    vermaTopIncl hgr Z z ∈ vermaGrad hgr Z 0 := by
  rw [vermaGrad_zero_eq_range]; exact LinearMap.mem_range_self _ z

variable [Module (ZhuAlgebra hgr) Z] [IsScalarTower K (ZhuAlgebra hgr) Z]

private def vermaNonposRep :
    UniversalEnvelopingAlgebra K (modeLieNonpos hgr) →ₐ[K] Module.End K Z :=
  UniversalEnvelopingAlgebra.lift K
    ((zhuModuleActionAlgHom hgr (Z := Z)).toLieHom.comp (modeLieNonposToZhuHom hgr))

private lemma vermaNonposRep_ι (y : modeLieNonpos hgr) (z : Z) :
    vermaNonposRep hgr Z (UniversalEnvelopingAlgebra.ι K y) z =
      modeLieNonposToZhuHom hgr y • z := by
  rw [vermaNonposRep, UniversalEnvelopingAlgebra.lift_ι_apply]; rfl

private def pbwEquiv :
    UniversalEnvelopingAlgebra K (modeLiePos hgr) ⊗[K]
        UniversalEnvelopingAlgebra K (modeLieNonpos hgr) ≃ₗ[K]
      UniversalEnvelopingAlgebra K (ModeLieAlgebra A) :=
  LieSubalgebra.mulEquiv (modeLiePos hgr) (modeLieNonpos hgr)
    (isCompl_modeLiePos_modeLieNonpos hgr)

private lemma pbwEquiv_tmul (y : UniversalEnvelopingAlgebra K (modeLiePos hgr))
    (w : UniversalEnvelopingAlgebra K (modeLieNonpos hgr)) :
    pbwEquiv hgr (y ⊗ₜ[K] w) =
      UniversalEnvelopingAlgebra.map K (modeLiePos hgr).incl y *
        UniversalEnvelopingAlgebra.map K (modeLieNonpos hgr).incl w :=
  LieSubalgebra.mulEquiv_tmul _ _ _ y w

private lemma pbwEquiv_symm_mul (y : UniversalEnvelopingAlgebra K (modeLiePos hgr))
    (w : UniversalEnvelopingAlgebra K (modeLieNonpos hgr)) :
    (pbwEquiv hgr).symm
        (UniversalEnvelopingAlgebra.map K (modeLiePos hgr).incl y *
          UniversalEnvelopingAlgebra.map K (modeLieNonpos hgr).incl w) =
      y ⊗ₜ[K] w :=
  LieSubalgebra.mulEquiv_symm_mul _ _ _ y w

private def vermaActRight :
    (UniversalEnvelopingAlgebra K (modeLiePos hgr) ⊗[K]
        UniversalEnvelopingAlgebra K (modeLieNonpos hgr)) →ₗ[K]
      Z →ₗ[K] VermaModule hgr Z :=
  TensorProduct.lift
    { toFun := fun y ↦
        { toFun := fun w ↦
            (vermaEquiv hgr Z).symm.toLinearMap ∘ₗ
              (TensorProduct.mk K (UniversalEnvelopingAlgebra K (modeLiePos hgr)) Z y) ∘ₗ
              vermaNonposRep hgr Z w
          map_add' := fun w₁ w₂ ↦ LinearMap.ext fun z ↦ VermaModule.ext <| by
            change y ⊗ₜ[K] (vermaNonposRep hgr Z (w₁ + w₂) z) =
              y ⊗ₜ[K] (vermaNonposRep hgr Z w₁ z) + y ⊗ₜ[K] (vermaNonposRep hgr Z w₂ z)
            rw [map_add, LinearMap.add_apply, TensorProduct.tmul_add]
          map_smul' := fun r w ↦ LinearMap.ext fun z ↦ VermaModule.ext <| by
            change y ⊗ₜ[K] (vermaNonposRep hgr Z (r • w) z) =
              r • (y ⊗ₜ[K] (vermaNonposRep hgr Z w z))
            rw [map_smul, LinearMap.smul_apply, TensorProduct.tmul_smul] }
      map_add' := fun y₁ y₂ ↦ LinearMap.ext fun w ↦ LinearMap.ext fun z ↦ VermaModule.ext <|
        TensorProduct.add_tmul y₁ y₂ (vermaNonposRep hgr Z w z)
      map_smul' := fun r y ↦ LinearMap.ext fun w ↦ LinearMap.ext fun z ↦ VermaModule.ext <|
        TensorProduct.smul_tmul' r y (vermaNonposRep hgr Z w z) }

private lemma vermaActRight_tmul (y : UniversalEnvelopingAlgebra K (modeLiePos hgr))
    (w : UniversalEnvelopingAlgebra K (modeLieNonpos hgr)) (z : Z) :
    vermaActRight hgr Z (y ⊗ₜ[K] w) z = ⟨y ⊗ₜ[K] (vermaNonposRep hgr Z w z)⟩ := rfl

private lemma pbwEquiv_symm_mul_nonpos (v : UniversalEnvelopingAlgebra K (ModeLieAlgebra A))
    (w : UniversalEnvelopingAlgebra K (modeLieNonpos hgr)) :
    (pbwEquiv hgr).symm (v * UniversalEnvelopingAlgebra.map K (modeLieNonpos hgr).incl w) =
      TensorProduct.map LinearMap.id (LinearMap.mulRight K w) ((pbwEquiv hgr).symm v) := by
  obtain ⟨t, rfl⟩ := (pbwEquiv hgr).surjective v
  rw [LinearEquiv.symm_apply_apply]
  apply (pbwEquiv hgr).injective
  rw [LinearEquiv.apply_symm_apply]
  refine TensorProduct.inductionOn t (fun y w₁ ↦ ?_) (fun t₁ t₂ h₁ h₂ ↦ by
    simp only [map_add, add_mul, h₁, h₂])
  simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.mulRight_apply,
    pbwEquiv_tmul, map_mul, mul_assoc]

private lemma vermaActRight_map_mulRight
    (t : UniversalEnvelopingAlgebra K (modeLiePos hgr) ⊗[K]
        UniversalEnvelopingAlgebra K (modeLieNonpos hgr))
    (w : UniversalEnvelopingAlgebra K (modeLieNonpos hgr)) (z : Z) :
    vermaActRight hgr Z (TensorProduct.map LinearMap.id (LinearMap.mulRight K w) t) z =
      vermaActRight hgr Z t (vermaNonposRep hgr Z w z) :=
  TensorProduct.inductionOn t (fun y w₁ ↦ by
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.mulRight_apply,
      vermaActRight_tmul, map_mul, mul_apply_eq_comp])
    (fun t₁ t₂ h₁ h₂ ↦ by simp only [map_add, LinearMap.add_apply, h₁, h₂])

private def vermaRepLin (u : UniversalEnvelopingAlgebra K (ModeLieAlgebra A)) :
    Module.End K (VermaModule hgr Z) :=
  (TensorProduct.lift
    { toFun := fun x ↦
        vermaActRight hgr Z
          ((pbwEquiv hgr).symm (u * UniversalEnvelopingAlgebra.map K (modeLiePos hgr).incl x))
      map_add' := fun x₁ x₂ ↦ by simp only [map_add, mul_add]
      map_smul' := fun r x ↦ by simp only [RingHom.id_apply, map_smul, mul_smul_comm] }).comp
    (vermaEquiv hgr Z).toLinearMap

private lemma vermaRepLin_tmul (u : UniversalEnvelopingAlgebra K (ModeLieAlgebra A))
    (x : UniversalEnvelopingAlgebra K (modeLiePos hgr)) (z : Z) :
    vermaRepLin hgr Z u ⟨x ⊗ₜ[K] z⟩ =
      vermaActRight hgr Z
        ((pbwEquiv hgr).symm (u * UniversalEnvelopingAlgebra.map K (modeLiePos hgr).incl x)) z :=
  rfl

private lemma vermaRepLin_mul_tmul (u₁ u₂ : UniversalEnvelopingAlgebra K (ModeLieAlgebra A))
    (x : UniversalEnvelopingAlgebra K (modeLiePos hgr)) (z : Z) :
    vermaRepLin hgr Z (u₁ * u₂) ⟨x ⊗ₜ[K] z⟩ =
      vermaRepLin hgr Z u₁ (vermaRepLin hgr Z u₂ ⟨x ⊗ₜ[K] z⟩) := by
  rw [vermaRepLin_tmul, vermaRepLin_tmul]
  obtain ⟨t, ht⟩ := (pbwEquiv hgr).surjective
    (u₂ * UniversalEnvelopingAlgebra.map K (modeLiePos hgr).incl x)
  rw [mul_assoc, ← ht, LinearEquiv.symm_apply_apply]
  refine TensorProduct.inductionOn t (fun y w ↦ ?_) (fun _ _ h₁ h₂ ↦ by
    simp only [map_add, mul_add, LinearMap.add_apply, h₁, h₂])
  rw [vermaActRight_tmul, vermaRepLin_tmul, pbwEquiv_tmul, ← mul_assoc,
    pbwEquiv_symm_mul_nonpos, vermaActRight_map_mulRight]

/-- The canonical `UniversalEnvelopingAlgebra K (ModeLieAlgebra A)`-representation on
`VermaModule hgr Z`. -/
def vermaRep :
    UniversalEnvelopingAlgebra K (ModeLieAlgebra A) →ₐ[K] Module.End K (VermaModule hgr Z) where
  toFun := vermaRepLin hgr Z
  map_one' := LinearMap.ext fun ⟨t⟩ ↦ TensorProduct.inductionOn t (fun x z ↦ by
    change vermaRepLin hgr Z 1 ⟨x ⊗ₜ[K] z⟩ = ⟨x ⊗ₜ[K] z⟩
    rw [vermaRepLin_tmul, one_mul,
      show UniversalEnvelopingAlgebra.map K (modeLiePos hgr).incl x =
        UniversalEnvelopingAlgebra.map K (modeLiePos hgr).incl x *
          UniversalEnvelopingAlgebra.map K (modeLieNonpos hgr).incl 1 by simp,
      pbwEquiv_symm_mul, vermaActRight_tmul, map_one, one_apply_eq_self])
    (fun _ _ h₁ h₂ ↦ by rw [verma_mk_add, map_add, map_add, h₁, h₂])
  map_mul' u₁ u₂ := LinearMap.ext fun ⟨t⟩ ↦ TensorProduct.inductionOn t
    (fun x z ↦ vermaRepLin_mul_tmul hgr Z u₁ u₂ x z)
    (fun _ _ h₁ h₂ ↦ by rw [verma_mk_add, map_add, map_add, h₁, h₂])
  map_zero' := LinearMap.ext fun ⟨t⟩ ↦ TensorProduct.inductionOn t (fun x z ↦ by
    change vermaRepLin hgr Z 0 ⟨x ⊗ₜ[K] z⟩ = 0
    simp [vermaRepLin_tmul]) (fun _ _ h₁ h₂ ↦ by rw [verma_mk_add, map_add, map_add, h₁, h₂])
  map_add' u₁ u₂ := LinearMap.ext fun ⟨t⟩ ↦ TensorProduct.inductionOn t (fun x z ↦ by
    change vermaRepLin hgr Z (u₁ + u₂) ⟨x ⊗ₜ[K] z⟩ =
      vermaRepLin hgr Z u₁ ⟨x ⊗ₜ[K] z⟩ + vermaRepLin hgr Z u₂ ⟨x ⊗ₜ[K] z⟩
    simp [vermaRepLin_tmul, add_mul])
    (fun _ _ h₁ h₂ ↦ by rw [verma_mk_add, map_add, map_add, h₁, h₂])
  commutes' r := LinearMap.ext fun ⟨t⟩ ↦ TensorProduct.inductionOn t (fun x z ↦ by
    change vermaRepLin hgr Z (algebraMap K _ r) ⟨x ⊗ₜ[K] z⟩ = r • ⟨x ⊗ₜ[K] z⟩
    rw [vermaRepLin_tmul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      show UniversalEnvelopingAlgebra.map K (modeLiePos hgr).incl x =
        UniversalEnvelopingAlgebra.map K (modeLiePos hgr).incl x *
          UniversalEnvelopingAlgebra.map K (modeLieNonpos hgr).incl 1 by simp,
      map_smul, pbwEquiv_symm_mul, map_smul, LinearMap.smul_apply,
      vermaActRight_tmul, map_one, one_apply_eq_self])
    (fun _ _ h₁ h₂ ↦ by rw [verma_mk_add, map_add, map_add, h₁, h₂])

private lemma vermaRep_map_pos (y x : UniversalEnvelopingAlgebra K (modeLiePos hgr)) (z : Z) :
    vermaRep hgr Z (UniversalEnvelopingAlgebra.map K (modeLiePos hgr).incl y) ⟨x ⊗ₜ[K] z⟩ =
      ⟨(y * x) ⊗ₜ[K] z⟩ := by
  change vermaRepLin hgr Z _ ⟨x ⊗ₜ[K] z⟩ = _
  rw [vermaRepLin_tmul, ← map_mul,
    show UniversalEnvelopingAlgebra.map K (modeLiePos hgr).incl (y * x) =
      UniversalEnvelopingAlgebra.map K (modeLiePos hgr).incl (y * x) *
        UniversalEnvelopingAlgebra.map K (modeLieNonpos hgr).incl 1 by simp,
    pbwEquiv_symm_mul, vermaActRight_tmul, map_one, one_apply_eq_self]

private lemma vermaRep_ι_pos (y : modeLiePos hgr)
    (x : UniversalEnvelopingAlgebra K (modeLiePos hgr)) (z : Z) :
    vermaRep hgr Z (UniversalEnvelopingAlgebra.ι K (y : ModeLieAlgebra A)) ⟨x ⊗ₜ[K] z⟩ =
      ⟨(UniversalEnvelopingAlgebra.ι K y * x) ⊗ₜ[K] z⟩ := by
  have hmap := TauCeti.UniversalEnvelopingAlgebra.map_ι K (modeLiePos hgr).incl y
  rw [LieSubalgebra.coe_incl] at hmap
  rw [← hmap, vermaRep_map_pos]

private lemma vermaRep_map_nonpos_one (w : UniversalEnvelopingAlgebra K (modeLieNonpos hgr))
    (z : Z) :
    vermaRep hgr Z (UniversalEnvelopingAlgebra.map K (modeLieNonpos hgr).incl w)
        ⟨(1 : UniversalEnvelopingAlgebra K (modeLiePos hgr)) ⊗ₜ[K] z⟩ =
      ⟨(1 : UniversalEnvelopingAlgebra K (modeLiePos hgr)) ⊗ₜ[K] (vermaNonposRep hgr Z w z)⟩ := by
  change vermaRepLin hgr Z _ _ = _
  rw [vermaRepLin_tmul, map_one, mul_one,
    show UniversalEnvelopingAlgebra.map K (modeLieNonpos hgr).incl w =
      UniversalEnvelopingAlgebra.map K (modeLiePos hgr).incl 1 *
        UniversalEnvelopingAlgebra.map K (modeLieNonpos hgr).incl w by simp,
    pbwEquiv_symm_mul, vermaActRight_tmul]

private lemma vermaRep_ι_nonpos_one (y : modeLieNonpos hgr) (z : Z) :
    vermaRep hgr Z (UniversalEnvelopingAlgebra.ι K (y : ModeLieAlgebra A))
        ⟨(1 : UniversalEnvelopingAlgebra K (modeLiePos hgr)) ⊗ₜ[K] z⟩ =
      ⟨(1 : UniversalEnvelopingAlgebra K (modeLiePos hgr)) ⊗ₜ[K]
        (modeLieNonposToZhuHom hgr y • z)⟩ := by
  have hmap := TauCeti.UniversalEnvelopingAlgebra.map_ι K (modeLieNonpos hgr).incl y
  rw [LieSubalgebra.coe_incl] at hmap
  rw [← hmap, vermaRep_map_nonpos_one, vermaNonposRep_ι]

/-- The vacuum mode $|0\rangle_{[-1]}$ acts as the identity on `VermaModule hgr Z`. -/
theorem vermaRep_ι_modeLie_vacuum :
    vermaRep hgr Z (UniversalEnvelopingAlgebra.ι K (modeLie A (-1) A.vacuum)) = 1 := by
  let v₀ : modeLieNonpos hgr :=
    ⟨modeLie A (-1) A.vacuum, mem_modeLieNonpos_of_mem_weight hgr le_rfl <| by
      simpa using modeLie_mem_modeLieWeight hgr hgr.vacuum_mem (-1)⟩
  have hcomm : ∀ u : UniversalEnvelopingAlgebra K (ModeLieAlgebra A),
      UniversalEnvelopingAlgebra.ι K (v₀ : ModeLieAlgebra A) * u =
        u * UniversalEnvelopingAlgebra.ι K (v₀ : ModeLieAlgebra A) := fun u ↦ by
    induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι K (ModeLieAlgebra A) with
    | ι y =>
      exact (TauCeti.UniversalEnvelopingAlgebra.commute_of_lie_eq_zero (RingHom.id _)
        (lie_modeLie_vacuum A (-1) y)).eq
    | algebraMap r => exact (Algebra.commutes r _).symm
    | add a b ha hb => rw [mul_add, add_mul, ha, hb]
    | mul a b ha hb => rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]
  refine LinearMap.ext fun ⟨t⟩ ↦ TensorProduct.inductionOn t (fun x z ↦ ?_)
    (fun _ _ h₁ h₂ ↦ by rw [verma_mk_add, map_add, map_add, h₁, h₂])
  change vermaRepLin hgr Z (UniversalEnvelopingAlgebra.ι K (v₀ : ModeLieAlgebra A)) ⟨x ⊗ₜ[K] z⟩ =
    ⟨x ⊗ₜ[K] z⟩
  rw [vermaRepLin_tmul, hcomm]
  have hmap := TauCeti.UniversalEnvelopingAlgebra.map_ι K (modeLieNonpos hgr).incl v₀
  rw [LieSubalgebra.coe_incl] at hmap
  rw [← hmap, pbwEquiv_symm_mul, vermaActRight_tmul, vermaNonposRep_ι,
    modeLieNonposToZhuHom_vacuum hgr, one_smul]

/-- Action of a degree-$0$ mode generator $a_{[k - 1]}$ ($a \in V_{(k)}$) on `vermaTopIncl hgr Z`.
-/
theorem vermaRep_ι_modeLie_topIncl_of_eq {k : ℤ} {a : V} (ha : a ∈ weight k) (z : Z) :
    vermaRep hgr Z (UniversalEnvelopingAlgebra.ι K (modeLie A (k - 1) a)) (vermaTopIncl hgr Z z) =
      vermaTopIncl hgr Z (zhuMk hgr a • z) := by
  let y : modeLieNonpos hgr :=
    ⟨modeLie A (k - 1) a, mem_modeLieNonpos_of_mem_weight hgr le_rfl <| by
      simpa [show k - (k - 1) - 1 = 0 by omega] using modeLie_mem_modeLieWeight hgr ha (k - 1)⟩
  simpa [y, vermaTopIncl, modeLieNonposToZhuHom_modeLie_of_eq hgr ha] using
    vermaRep_ι_nonpos_one hgr Z y z

/-- Annihilation of `vermaTopIncl hgr Z` by every negative-degree mode $a_{[n]}$ ($n \ge k$,
$a \in V_{(k)}$). -/
theorem vermaRep_ι_modeLie_topIncl_of_le {k : ℤ} {a : V} (ha : a ∈ weight k) {n : ℤ} (hn : k ≤ n)
    (z : Z) :
    vermaRep hgr Z (UniversalEnvelopingAlgebra.ι K (modeLie A n a)) (vermaTopIncl hgr Z z) = 0 := by
  let y : modeLieNonpos hgr :=
    ⟨modeLie A n a, mem_modeLieNonpos_of_mem_weight hgr (by omega)
      (modeLie_mem_modeLieWeight hgr ha n)⟩
  have h := vermaRep_ι_nonpos_one hgr Z y z
  rw [modeLieNonposToZhuHom_modeLie_of_lt hgr ha hn, zero_smul, TensorProduct.tmul_zero,
    verma_mk_zero] at h
  exact h

private lemma vermaRep_ι_pos_mem_vermaGrad {i d : ℕ} {g : modeLiePos hgr} (hg : g ∈ posWeight hgr i)
    {u : VermaModule hgr Z} (hu : u ∈ vermaGrad hgr Z d) :
    vermaRep hgr Z (UniversalEnvelopingAlgebra.ι K (g : ModeLieAlgebra A)) u ∈
      vermaGrad hgr Z (i + d) := by
  refine Submodule.span_induction
    (p := fun w _ ↦ vermaRep hgr Z (UniversalEnvelopingAlgebra.ι K (g : ModeLieAlgebra A)) w ∈
      vermaGrad hgr Z (i + d))
    ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
    (fun r _ _ h ↦ by rw [map_smul]; exact Submodule.smul_mem _ r h) hu
  rintro _ ⟨x, z, hx, rfl⟩
  rw [vermaRep_ι_pos]
  exact tmul_mem_vermaGrad hgr Z
    (SetLike.GradedMul.mul_mem
      (TauCeti.UniversalEnvelopingAlgebra.ι_mem_homogeneousSubmodule (posWeight hgr) hg) hx) z

private lemma modeLieNonposToZhuHom_eq_zero_of_neg {d : ℤ} (hd : d < 0)
    {y : ModeLieAlgebra A} (hy : y ∈ modeLieWeight hgr d) :
    modeLieNonposToZhuHom hgr ⟨y, mem_modeLieNonpos_of_mem_weight hgr (by omega) hy⟩ = 0 := by
  have hspan : y ∈ Submodule.span K { x : ModeLieAlgebra A |
      ∃ (k : ℤ) (a : V), a ∈ weight k ∧ x = modeLie A (k - d - 1) a } := by
    rwa [← modeLieWeight_eq_span]
  have hsub : (⟨y, mem_modeLieNonpos_of_mem_weight hgr (by omega) hy⟩ : modeLieNonpos hgr) ∈
      LinearMap.ker (modeLieNonposToZhuHom hgr).toLinearMap := by
    refine Submodule.span_induction
      (p := fun x _ ↦
        ∀ _ : x ∈ modeLieNonpos hgr,
          (⟨x, ‹_›⟩ : modeLieNonpos hgr) ∈ LinearMap.ker (modeLieNonposToZhuHom hgr).toLinearMap)
      ?_ (fun _ ↦ Submodule.zero_mem _)
      (fun x₁ x₂ hx₁ hx₂ h₁ h₂ _ ↦ ?_)
      (fun r x hx h _ ↦ ?_) hspan (mem_modeLieNonpos_of_mem_weight hgr (by omega) hy)
    · rintro _ ⟨k, a, ha, rfl⟩ hmem
      rw [LinearMap.mem_ker, LieHom.coe_toLinearMap]
      exact modeLieNonposToZhuHom_modeLie_of_lt hgr ha (by omega)
    · have hm₁ : x₁ ∈ modeLieNonpos hgr :=
        mem_modeLieNonpos_of_mem_weight hgr (by omega) ((modeLieWeight_eq_span hgr d).symm ▸ hx₁)
      have hm₂ : x₂ ∈ modeLieNonpos hgr :=
        mem_modeLieNonpos_of_mem_weight hgr (by omega) ((modeLieWeight_eq_span hgr d).symm ▸ hx₂)
      exact Submodule.add_mem _ (h₁ hm₁) (h₂ hm₂)
    · have hm : x ∈ modeLieNonpos hgr :=
        mem_modeLieNonpos_of_mem_weight hgr (by omega) ((modeLieWeight_eq_span hgr d).symm ▸ hx)
      exact Submodule.smul_mem _ r (h hm)
  exact LinearMap.mem_ker.mp hsub

private lemma vermaRep_ι_word_mem_vermaGrad (l : List (Σ i, posWeight hgr i)) (z : Z) :
    ∀ {e : ℤ} {y : ModeLieAlgebra A}, y ∈ modeLieWeight hgr e →
      (e + ((l.map Sigma.fst).sum : ℤ) < 0 →
        vermaRep hgr Z (UniversalEnvelopingAlgebra.ι K y)
          ⟨(l.map (fun s ↦ UniversalEnvelopingAlgebra.ι K (s.2 : modeLiePos hgr))).prod ⊗ₜ[K] z⟩ =
        0) ∧
      (∀ r : ℕ, (r : ℤ) = e + ((l.map Sigma.fst).sum : ℤ) →
        vermaRep hgr Z (UniversalEnvelopingAlgebra.ι K y)
          ⟨(l.map (fun s ↦ UniversalEnvelopingAlgebra.ι K (s.2 : modeLiePos hgr))).prod ⊗ₜ[K] z⟩ ∈
        vermaGrad hgr Z r) := by
  induction l with
  | nil =>
    intro e y hy
    simp only [List.map_nil, List.sum_nil, List.prod_nil, Nat.cast_zero, add_zero]
    refine ⟨fun he ↦ ?_, fun r hr ↦ ?_⟩
    · let y₀ : modeLieNonpos hgr := ⟨y, mem_modeLieNonpos_of_mem_weight hgr (by omega) hy⟩
      have h := vermaRep_ι_nonpos_one hgr Z y₀ z
      rw [modeLieNonposToZhuHom_eq_zero_of_neg hgr he hy, zero_smul, TensorProduct.tmul_zero,
        verma_mk_zero] at h
      exact h
    · cases r with
      | zero =>
        have he0 : e = 0 := by omega
        subst he0
        let y₀ : modeLieNonpos hgr := ⟨y, mem_modeLieNonpos_of_mem_weight hgr le_rfl hy⟩
        rw [vermaRep_ι_nonpos_one hgr Z y₀ z]
        exact tmul_mem_vermaGrad hgr Z SetLike.GradedOne.one_mem _
      | succ r =>
        let yPos : modeLiePos hgr := ⟨y, mem_modeLiePos_of_mem_weight hgr (by omega) hy⟩
        rw [vermaRep_ι_pos hgr Z yPos 1 z, mul_one]
        have hypos : yPos ∈ posWeight hgr (r + 1) := by
          rw [mem_posWeight_succ_iff]
          rwa [show ((r : ℤ) + 1) = e by omega]
        exact tmul_mem_vermaGrad hgr Z
          (TauCeti.UniversalEnvelopingAlgebra.ι_mem_homogeneousSubmodule (posWeight hgr) hypos) z
  | cons a t ih =>
    intro e y hy
    rcases a with ⟨i, g⟩
    simp only [List.map_cons, List.sum_cons, List.prod_cons, Nat.cast_add]
    cases i with
    | zero =>
      have hg0 : (g : modeLiePos hgr) = 0 := by simpa [posWeight] using g.property
      simp [hg0, verma_mk_zero]
    | succ i =>
      set x' := (t.map (fun s ↦ UniversalEnvelopingAlgebra.ι K (s.2 : modeLiePos hgr))).prod
      have hcomm :
          UniversalEnvelopingAlgebra.ι K y *
              UniversalEnvelopingAlgebra.ι K ((g : modeLiePos hgr) : ModeLieAlgebra A) =
            UniversalEnvelopingAlgebra.ι K ((g : modeLiePos hgr) : ModeLieAlgebra A) *
              UniversalEnvelopingAlgebra.ι K y +
            UniversalEnvelopingAlgebra.ι K ⁅y, ((g : modeLiePos hgr) : ModeLieAlgebra A)⁆ := by
        have hlie := LieHom.map_lie (UniversalEnvelopingAlgebra.ι K (L := ModeLieAlgebra A))
          y ((g : modeLiePos hgr) : ModeLieAlgebra A)
        rw [LieRing.of_associative_ring_bracket] at hlie
        exact eq_add_of_sub_eq' hlie.symm
      have hstep :
          vermaRep hgr Z (UniversalEnvelopingAlgebra.ι K y)
              ⟨(UniversalEnvelopingAlgebra.ι K (g : modeLiePos hgr) * x') ⊗ₜ[K] z⟩ =
            vermaRep hgr Z
                (UniversalEnvelopingAlgebra.ι K ((g : modeLiePos hgr) : ModeLieAlgebra A))
              (vermaRep hgr Z (UniversalEnvelopingAlgebra.ι K y) ⟨x' ⊗ₜ[K] z⟩) +
            vermaRep hgr Z
              (UniversalEnvelopingAlgebra.ι K ⁅y, ((g : modeLiePos hgr) : ModeLieAlgebra A)⁆)
              ⟨x' ⊗ₜ[K] z⟩ := by
        rw [← vermaRep_ι_pos hgr Z (g : modeLiePos hgr) x' z, ← mul_apply_eq_comp, ← map_mul,
          hcomm, map_add, map_mul, LinearMap.add_apply, mul_apply_eq_comp]
      have hbr_mem : ⁅y, ((g : modeLiePos hgr) : ModeLieAlgebra A)⁆ ∈
          modeLieWeight hgr (e + ((i + 1 : ℕ) : ℤ)) :=
        lie_mem_modeLieWeight hgr hy g.property
      obtain ⟨hih_neg, hih_pos⟩ := ih hy
      obtain ⟨hbr_neg, hbr_pos⟩ := ih hbr_mem
      refine ⟨fun hlt ↦ ?_, fun r hr ↦ ?_⟩
      · rw [hstep, hih_neg (by omega), map_zero, zero_add, hbr_neg (by omega)]
      · rw [hstep]
        refine Submodule.add_mem _ ?_ (hbr_pos r (by omega))
        by_cases hlt : e + ((t.map Sigma.fst).sum : ℤ) < 0
        · rw [hih_neg hlt, map_zero]; exact Submodule.zero_mem _
        · set d' := (e + ((t.map Sigma.fst).sum : ℤ)).toNat
          have hmem := vermaRep_ι_pos_mem_vermaGrad hgr Z g.property (hih_pos d' (by omega))
          rwa [show i + 1 + d' = r by omega] at hmem

/-- **Graded action of `ModeLieAlgebra A` on `VermaModule hgr Z`**: a homogeneous Lie element of
degree `e` shifts `vermaGrad hgr Z d` to `vermaGrad hgr Z (e + d)` and annihilates it when
`e + d < 0`. -/
theorem vermaRep_ι_mem_vermaGrad {e : ℤ} {y : ModeLieAlgebra A} (hy : y ∈ modeLieWeight hgr e)
    {d : ℕ} {u : VermaModule hgr Z} (hu : u ∈ vermaGrad hgr Z d) :
    (e + (d : ℤ) < 0 → vermaRep hgr Z (UniversalEnvelopingAlgebra.ι K y) u = 0) ∧
    (∀ r : ℕ, (r : ℤ) = e + (d : ℤ) →
      vermaRep hgr Z (UniversalEnvelopingAlgebra.ι K y) u ∈ vermaGrad hgr Z r) := by
  refine ⟨fun hlt ↦ ?_, fun r hr ↦ ?_⟩
  · have hle : vermaGrad hgr Z d ≤
        LinearMap.ker (vermaRep hgr Z (UniversalEnvelopingAlgebra.ι K y)) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, z, hx, rfl⟩
      let fz : UniversalEnvelopingAlgebra K (modeLiePos hgr) →ₗ[K] VermaModule hgr Z :=
        (vermaEquiv hgr Z).symm.toLinearMap ∘ₗ
          (TensorProduct.mk K (UniversalEnvelopingAlgebra K (modeLiePos hgr)) Z).flip z
      have hcomap : TauCeti.UniversalEnvelopingAlgebra.homogeneousSubmodule (posWeight hgr) d ≤
          (LinearMap.ker (vermaRep hgr Z (UniversalEnvelopingAlgebra.ι K y))).comap fz := by
        rw [TauCeti.UniversalEnvelopingAlgebra.homogeneousSubmodule_le_iff]
        intro l hl
        exact (vermaRep_ι_word_mem_vermaGrad hgr Z l z hy).1 (by omega)
      exact hcomap hx
    exact LinearMap.mem_ker.mp (hle hu)
  · have hle : vermaGrad hgr Z d ≤
        (vermaGrad hgr Z r).comap (vermaRep hgr Z (UniversalEnvelopingAlgebra.ι K y)) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, z, hx, rfl⟩
      let fz : UniversalEnvelopingAlgebra K (modeLiePos hgr) →ₗ[K] VermaModule hgr Z :=
        (vermaEquiv hgr Z).symm.toLinearMap ∘ₗ
          (TensorProduct.mk K (UniversalEnvelopingAlgebra K (modeLiePos hgr)) Z).flip z
      have hcomap : TauCeti.UniversalEnvelopingAlgebra.homogeneousSubmodule (posWeight hgr) d ≤
          ((vermaGrad hgr Z r).comap
            (vermaRep hgr Z (UniversalEnvelopingAlgebra.ι K y))).comap fz := by
        rw [TauCeti.UniversalEnvelopingAlgebra.homogeneousSubmodule_le_iff]
        intro l hl
        exact (vermaRep_ι_word_mem_vermaGrad hgr Z l z hy).2 r (by omega)
      exact hcomap hx
    exact hle hu

/-- Every positive-degree piece `vermaGrad hgr Z d` ($d \ge 1$) is spanned by strictly lower-degree
vectors acted on by positive-degree mode generators `modeLie A r c`. -/
theorem vermaGrad_succ_le_span {d : ℕ} (hd : 1 ≤ d) :
    vermaGrad hgr Z d ≤
      Submodule.span K { y : VermaModule hgr Z |
        ∃ (q : ℤ) (c : V) (r : ℤ) (d' : ℕ) (u' : VermaModule hgr Z),
          c ∈ weight q ∧ d' < d ∧ q + (d' : ℤ) - r - 1 = (d : ℤ) ∧
            u' ∈ vermaGrad hgr Z d' ∧
            y = vermaRep hgr Z (UniversalEnvelopingAlgebra.ι K (modeLie A r c)) u' } := by
  set S := Submodule.span K { y : VermaModule hgr Z |
    ∃ (q : ℤ) (c : V) (r : ℤ) (d' : ℕ) (u' : VermaModule hgr Z),
      c ∈ weight q ∧ d' < d ∧ q + (d' : ℤ) - r - 1 = (d : ℤ) ∧
        u' ∈ vermaGrad hgr Z d' ∧
        y = vermaRep hgr Z (UniversalEnvelopingAlgebra.ι K (modeLie A r c)) u' }
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, z, hx, rfl⟩
  let fz : UniversalEnvelopingAlgebra K (modeLiePos hgr) →ₗ[K] VermaModule hgr Z :=
    (vermaEquiv hgr Z).symm.toLinearMap ∘ₗ
      (TensorProduct.mk K (UniversalEnvelopingAlgebra K (modeLiePos hgr)) Z).flip z
  have hcomap : TauCeti.UniversalEnvelopingAlgebra.homogeneousSubmodule (posWeight hgr) d ≤
      S.comap fz := by
    rw [TauCeti.UniversalEnvelopingAlgebra.homogeneousSubmodule_le_iff]
    intro l hl
    change (⟨(l.map (fun s ↦ UniversalEnvelopingAlgebra.ι K (s.2 : modeLiePos hgr))).prod ⊗ₜ[K]
      z⟩ : VermaModule hgr Z) ∈ S
    cases l with
    | nil => simp at hl; omega
    | cons a t =>
      rcases a with ⟨i, g⟩
      simp only [List.map_cons, List.sum_cons, List.prod_cons] at hl ⊢
      cases i with
      | zero =>
        have hg0 : (g : modeLiePos hgr) = 0 := by simpa [posWeight] using g.property
        simp [hg0, verma_mk_zero]
      | succ i =>
        set d' := (t.map Sigma.fst).sum
        set u' : VermaModule hgr Z :=
          ⟨(t.map (fun s ↦ UniversalEnvelopingAlgebra.ι K (s.2 : modeLiePos hgr))).prod ⊗ₜ[K] z⟩
        have hu' : u' ∈ vermaGrad hgr Z d' :=
          tmul_mem_vermaGrad hgr Z
            (TauCeti.UniversalEnvelopingAlgebra.prod_mem_homogeneousSubmodule (posWeight hgr) t) z
        rw [← vermaRep_ι_pos hgr Z (g : modeLiePos hgr) _ z]
        have hgmem : ((g : modeLiePos hgr) : ModeLieAlgebra A) ∈
            modeLieWeight hgr ((i + 1 : ℕ) : ℤ) := g.property
        rw [modeLieWeight_eq_span] at hgmem
        refine Submodule.span_induction
          (p := fun w _ ↦ vermaRep hgr Z (UniversalEnvelopingAlgebra.ι K w) u' ∈ S)
          ?_ (by simp)
          (fun _ _ _ _ h₁ h₂ ↦ by
            rw [map_add, map_add, LinearMap.add_apply]; exact S.add_mem h₁ h₂)
          (fun c _ _ h ↦ by
            rw [map_smul, map_smul, LinearMap.smul_apply]; exact S.smul_mem c h)
          hgmem
        rintro _ ⟨q, c, hc, rfl⟩
        exact Submodule.subset_span ⟨q, c, q - ((i + 1 : ℕ) : ℤ) - 1, d', u', hc, by omega,
          by omega, hu', rfl⟩
  exact hcomap hx

/-- Canonical lift of a `K`-linear map `f : Z →ₗ[K] M` into a formal vertex module `W` to a
`K`-linear map `VermaModule hgr Z →ₗ[K] M`. -/
def vermaLift {M : Type*} [AddCommGroup M] [Module K M] (W : FormalVertexModule A M)
    (f : Z →ₗ[K] M) : VermaModule hgr Z →ₗ[K] M :=
  let ρW := UniversalEnvelopingAlgebra.lift K (modeLieHom W)
  (TensorProduct.lift
    { toFun := fun x ↦
        (ρW (UniversalEnvelopingAlgebra.map K (modeLiePos hgr).incl x)).comp f
      map_add' := fun x₁ x₂ ↦ by ext z; simp
      map_smul' := fun r x ↦ by ext z; simp }).comp (vermaEquiv hgr Z).toLinearMap

omit [Module (ZhuAlgebra hgr) Z] [IsScalarTower K (ZhuAlgebra hgr) Z] in
/-- `vermaLift hgr Z W f` restricts to `f` along `vermaTopIncl hgr Z`. -/
@[simp, grind =]
theorem vermaLift_topIncl {M : Type*} [AddCommGroup M] [Module K M] (W : FormalVertexModule A M)
    (f : Z →ₗ[K] M) (z : Z) :
    vermaLift hgr Z W f (vermaTopIncl hgr Z z) = f z := by
  change (UniversalEnvelopingAlgebra.lift K (modeLieHom W)
    (UniversalEnvelopingAlgebra.map K (modeLiePos hgr).incl 1)) (f z) = f z
  rw [map_one, map_one, one_apply_eq_self]

/-- Mode-intertwining property of `vermaLift hgr Z W f` whenever `f` lands in
`singularSubmodule W weight` and intertwines `ZhuAlgebra hgr`. -/
theorem vermaLift_vermaRep {M : Type*} [AddCommGroup M] [Module K M] (W : FormalVertexModule A M)
    (f : Z →ₗ[K] M) (hf_sing : ∀ z : Z, f z ∈ singularSubmodule W weight)
    (hf_zhu : ∀ (a : V) (z : Z), moduleZeroMode W hgr a (f z) = f (zhuMk hgr a • z))
    (u : UniversalEnvelopingAlgebra K (ModeLieAlgebra A)) (v : VermaModule hgr Z) :
    vermaLift hgr Z W f (vermaRep hgr Z u v) =
      UniversalEnvelopingAlgebra.lift K (modeLieHom W) u (vermaLift hgr Z W f v) := by
  let ρW := UniversalEnvelopingAlgebra.lift K (modeLieHom W)
  have hnonpos_gen : ∀ (y : modeLieNonpos hgr) (z : Z),
      modeLieHom W y.val (f z) = f (modeLieNonposToZhuHom hgr y • z) := fun y z ↦ by
    let E : Submodule K (modeLieNonpos hgr) :=
      { carrier := { x | modeLieHom W x.val (f z) = f (modeLieNonposToZhuHom hgr x • z) }
        zero_mem' := by simp
        add_mem' := fun {x₁ x₂} h₁ h₂ ↦ by
          change modeLieHom W (x₁.val + x₂.val) (f z) =
            f (modeLieNonposToZhuHom hgr (x₁ + x₂) • z)
          rw [map_add, LinearMap.add_apply, map_add, add_smul, map_add, h₁, h₂]
        smul_mem' := fun r {x} hx ↦ by
          change modeLieHom W (r • x.val) (f z) =
            f (modeLieNonposToZhuHom hgr (r • x) • z)
          rw [map_smul, LinearMap.smul_apply, map_smul (modeLieNonposToZhuHom hgr), smul_assoc,
            map_smul, hx] }
    suffices htop : (⊤ : Submodule K (modeLieNonpos hgr)) ≤ E from htop Submodule.mem_top
    intro x _
    have hx : x.val ∈ ⨆ (d : ℤ) (_ : d ≤ 0), modeLieWeight hgr d :=
      (coe_modeLiePos_and_nonpos hgr).2 ▸ x.property
    have hmem : x.val ∈ E.map (modeLieNonpos hgr).toSubmodule.subtype := by
      refine Submodule.iSup_induction (p := fun d ↦ ⨆ (_ : d ≤ 0), modeLieWeight hgr d)
        (motive := fun w ↦ w ∈ E.map (modeLieNonpos hgr).toSubmodule.subtype) hx
        (fun d w hw ↦ Submodule.iSup_induction (p := fun _ : d ≤ 0 ↦ modeLieWeight hgr d)
          (motive := fun w ↦ w ∈ E.map (modeLieNonpos hgr).toSubmodule.subtype) hw
          (fun hd w hw' ↦ ?_) (by simp) (fun _ _ h₁ h₂ ↦ Submodule.add_mem _ h₁ h₂))
        (by simp) (fun _ _ h₁ h₂ ↦ Submodule.add_mem _ h₁ h₂)
      rw [modeLieWeight_eq_span] at hw'
      refine Submodule.span_induction
        (p := fun w _ ↦ w ∈ E.map (modeLieNonpos hgr).toSubmodule.subtype) ?_ (Submodule.zero_mem _)
        (fun _ _ _ _ h₁ h₂ ↦ Submodule.add_mem _ h₁ h₂)
        (fun r _ _ h ↦ Submodule.smul_mem _ r h) hw'
      rintro _ ⟨k, a, ha, rfl⟩
      refine Submodule.mem_map.mpr
        ⟨⟨modeLie A (k - d - 1) a, mem_modeLieNonpos_of_mem_weight hgr hd <| by
          simpa [show k - (k - d - 1) - 1 = d by omega] using
            modeLie_mem_modeLieWeight hgr ha (k - d - 1)⟩, ?_, rfl⟩
      change modeLieHom W (modeLie A (k - d - 1) a) (f z) = f (modeLieNonposToZhuHom hgr _ • z)
      rw [modeLieHom_modeLie W]
      rcases eq_or_lt_of_le hd with rfl | hneg
      · simp only [sub_zero, modeLieNonposToZhuHom_modeLie_of_eq hgr ha]
        rw [← moduleZeroMode_of_mem_weight W hgr ha, hf_zhu a z]
      · rw [modeLieNonposToZhuHom_modeLie_of_lt hgr ha (by omega), zero_smul, map_zero]
        exact (mem_singularSubmodule_iff.mp (hf_sing z)) k ha (k - d - 1) (by omega)
    obtain ⟨w, hw, hwx⟩ := Submodule.mem_map.mp hmem
    rwa [show x = w from Subtype.ext hwx.symm]
  have hnonpos : ∀ (w : UniversalEnvelopingAlgebra K (modeLieNonpos hgr)) (z : Z),
      ρW (UniversalEnvelopingAlgebra.map K (modeLieNonpos hgr).incl w) (f z) =
        f (vermaNonposRep hgr Z w z) := by
    intro w
    induction w using TauCeti.UniversalEnvelopingAlgebra.induction_ι K (modeLieNonpos hgr) with
    | algebraMap r =>
      intro z
      rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes,
        Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        LinearMap.smul_apply, LinearMap.smul_apply, one_apply_eq_self, one_apply_eq_self, map_smul]
    | add w₁ w₂ h₁ h₂ =>
      intro z; simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | mul w₁ w₂ h₁ h₂ =>
      intro z; simp only [map_mul, mul_apply_eq_comp, h₂, h₁]
    | ι y =>
      intro z
      have hmap := TauCeti.UniversalEnvelopingAlgebra.map_ι K (modeLieNonpos hgr).incl y
      rw [LieSubalgebra.coe_incl] at hmap
      rw [hmap, UniversalEnvelopingAlgebra.lift_ι_apply, vermaNonposRep_ι]
      exact hnonpos_gen y z
  cases v with | mk t₀ =>
  refine TensorProduct.inductionOn t₀ (fun x z ↦ ?_) (fun v₁ v₂ h₁ h₂ ↦ by
    rw [verma_mk_add, map_add, map_add, map_add, map_add, h₁, h₂])
  have hlift_tmul : ∀ (y : UniversalEnvelopingAlgebra K (modeLiePos hgr)) (z' : Z),
      vermaLift hgr Z W f ⟨y ⊗ₜ[K] z'⟩ =
        ρW (UniversalEnvelopingAlgebra.map K (modeLiePos hgr).incl y) (f z') := fun y z' ↦ rfl
  change vermaLift hgr Z W f (vermaRepLin hgr Z u ⟨x ⊗ₜ[K] z⟩) =
    ρW u (vermaLift hgr Z W f ⟨x ⊗ₜ[K] z⟩)
  rw [vermaRepLin_tmul, hlift_tmul, ← mul_apply_eq_comp, ← map_mul]
  obtain ⟨t, ht⟩ := (pbwEquiv hgr).surjective
    (u * UniversalEnvelopingAlgebra.map K (modeLiePos hgr).incl x)
  rw [← ht, LinearEquiv.symm_apply_apply]
  refine TensorProduct.inductionOn t (fun y w ↦ ?_) (fun t₁ t₂ h₁ h₂ ↦ by
    simp only [map_add, LinearMap.add_apply, h₁, h₂])
  rw [vermaActRight_tmul, hlift_tmul, pbwEquiv_tmul, map_mul, mul_apply_eq_comp, hnonpos w z]

end VermaConstruction

/-! ### 2. Verma fields, mutual locality, and nonnegative residue products -/

section VermaFields

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  {A : FormalVertexAxioms K V} {L0 : V →ₗ[K] V} {weight : ℤ → Submodule K V}
  (hgr : A.IsGradingRestricted L0 weight) (Z : Type*)
  [AddCommGroup Z] [Module K Z] [Module (ZhuAlgebra hgr) Z]
  [IsScalarTower K (ZhuAlgebra hgr) Z]

private lemma vermaField_trunc (a : V) (u : VermaModule hgr Z) :
    ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) ≤ n →
      vermaRep hgr Z (UniversalEnvelopingAlgebra.ι K (modeLie A n a)) u = 0 := by
  let S : Submodule K V :=
    { carrier := { v : V | ∀ w : VermaModule hgr Z, ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) ≤ n →
        vermaRep hgr Z (UniversalEnvelopingAlgebra.ι K (modeLie A n v)) w = 0 }
      zero_mem' := fun _ ↦ ⟨0, fun _ _ ↦ by simp⟩
      add_mem' := fun {v₁ v₂} h₁ h₂ w ↦ by
        obtain ⟨N₁, hN₁⟩ := h₁ w; obtain ⟨N₂, hN₂⟩ := h₂ w
        exact ⟨max N₁ N₂, fun n hn ↦ by
          rw [map_add, map_add, map_add, LinearMap.add_apply, hN₁ n (by omega), hN₂ n (by omega),
            add_zero]⟩
      smul_mem' := fun r {v} hv w ↦ by
        obtain ⟨N, hN⟩ := hv w
        exact ⟨N, fun n hn ↦ by
          rw [map_smul, map_smul, map_smul, LinearMap.smul_apply, hN n hn, smul_zero]⟩ }
  suffices ha : a ∈ S from ha u
  have htop : (⊤ : Submodule K V) ≤ S := by
    rw [← hgr.isInternal.submodule_iSup_eq_top]
    refine iSup_le fun k v hv ↦ ?_
    let T : Submodule K (VermaModule hgr Z) :=
      { carrier := { w : VermaModule hgr Z | ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) ≤ n →
          vermaRep hgr Z (UniversalEnvelopingAlgebra.ι K (modeLie A n v)) w = 0 }
        zero_mem' := ⟨0, fun _ _ ↦ map_zero _⟩
        add_mem' := fun {w₁ w₂} h₁ h₂ ↦ by
          obtain ⟨N₁, hN₁⟩ := h₁; obtain ⟨N₂, hN₂⟩ := h₂
          exact ⟨max N₁ N₂, fun n hn ↦ by
            rw [map_add, hN₁ n (by omega), hN₂ n (by omega), add_zero]⟩
        smul_mem' := fun r {w} hw ↦ by
          obtain ⟨N, hN⟩ := hw
          exact ⟨N, fun n hn ↦ by rw [map_smul, hN n hn, smul_zero]⟩ }
    intro w
    have hwtop : (⊤ : Submodule K (VermaModule hgr Z)) ≤ T := by
      rw [← (isInternal_vermaGrad hgr Z).submodule_iSup_eq_top]
      refine iSup_le fun d w' hw' ↦ ⟨(k + d).natAbs + 1, fun n hn ↦ ?_⟩
      exact (vermaRep_ι_mem_vermaGrad hgr Z (modeLie_mem_modeLieWeight hgr hv n) hw').1 (by omega)
    exact hwtop Submodule.mem_top
  exact htop Submodule.mem_top

/-- The `K`-linear state--field map $Y_0 : V \to_K \mathrm{VertexOperator}\,K\,M_0(Z)$ on
`VermaModule hgr Z` with modes `(vermaField hgr Z a)[[n]] = vermaRep (ι (modeLie A n a))`. -/
def vermaField : V →ₗ[K] VertexOperator K (VermaModule hgr Z) where
  toFun a := PaperLib.Algebra.Vertex.VertexOperator.ofNcoeff
    (fun n ↦ vermaRep hgr Z (UniversalEnvelopingAlgebra.ι K (modeLie A n a)))
    (vermaField_trunc hgr Z a)
  map_add' _ _ := VertexOperator.ext_ncoeff fun _ ↦ by simp
  map_smul' _ _ := VertexOperator.ext_ncoeff fun _ ↦ by simp

/-- Normalized mode formula for `vermaField hgr Z`. -/
@[simp, grind =]
theorem ncoeff_vermaField (a : V) (n : ℤ) :
    (vermaField hgr Z a)[[n]] = vermaRep hgr Z (UniversalEnvelopingAlgebra.ι K (modeLie A n a)) :=
  by simp [vermaField]

/-- `vermaLift hgr Z W f` intertwines `vermaField` with `W.field`. -/
theorem vermaLift_vermaField {M : Type*} [AddCommGroup M] [Module K M] (W : FormalVertexModule A M)
    (f : Z →ₗ[K] M) (hf_sing : ∀ z : Z, f z ∈ singularSubmodule W weight)
    (hf_zhu : ∀ (a : V) (z : Z), moduleZeroMode W hgr a (f z) = f (zhuMk hgr a • z))
    (a : V) (n : ℤ) (u : VermaModule hgr Z) :
    vermaLift hgr Z W f (((vermaField hgr Z a)[[n]]) u) =
      ((W.field a)[[n]]) (vermaLift hgr Z W f u) := by
  rw [ncoeff_vermaField, vermaLift_vermaRep hgr Z W f hf_sing hf_zhu,
    UniversalEnvelopingAlgebra.lift_ι_apply, modeLieHom_modeLie W]

/-- Vacuum normalization on `VermaModule hgr Z`: $Y_0(|0\rangle, z) = 1_{M_0(Z)}(z)$. -/
@[simp]
theorem vermaField_vacuum :
    vermaField hgr Z A.vacuum = PaperLib.Algebra.Vertex.VertexOperator.scalarField 1 := by
  refine VertexOperator.ext_ncoeff fun n ↦ ?_
  rw [ncoeff_vermaField, PaperLib.Algebra.Vertex.VertexOperator.ncoeff_scalarField, map_one]
  split_ifs with hn
  · subst hn; exact vermaRep_ι_modeLie_vacuum hgr Z
  · rw [modeLie_vacuum_of_ne A hn, map_zero, map_zero]

/-- Translation covariance on `VermaModule hgr Z`: $Y_0(T a, z) = \partial_z Y_0(a, z)$. -/
@[simp]
theorem vermaField_translation (a : V) :
    vermaField hgr Z (A.translation a) = derivative (vermaField hgr Z a) := by
  refine VertexOperator.ext_ncoeff fun n ↦ ?_
  rw [ncoeff_vermaField, modeLie_translation A, map_zsmul, map_zsmul, ncoeff_derivative,
    ncoeff_vermaField]

/-- Graded mode-shift law for `vermaField hgr Z` on `vermaGrad hgr Z`. -/
theorem vermaField_ncoeff_mem {k : ℤ} {a : V} (ha : a ∈ weight k) {d : ℕ}
    {u : VermaModule hgr Z} (hu : u ∈ vermaGrad hgr Z d) (m : ℤ) :
    (k + (d : ℤ) - m - 1 < 0 → ((vermaField hgr Z a)[[m]]) u = 0) ∧
    (∀ r : ℕ, (r : ℤ) = k + (d : ℤ) - m - 1 →
      ((vermaField hgr Z a)[[m]]) u ∈ vermaGrad hgr Z r) := by
  rw [ncoeff_vermaField]
  have h := vermaRep_ι_mem_vermaGrad hgr Z (modeLie_mem_modeLieWeight hgr ha m) hu
  refine ⟨fun hlt ↦ h.1 (by omega), fun r hr ↦ h.2 r (by omega)⟩

/-- Mode commutator formula on `VermaModule hgr Z` under a cutoff bound for `a_{(j)} b`. -/
theorem lie_ncoeff_vermaField_eq_sum {a b : V} {N : ℕ}
    (hN : ∀ j : ℕ, N ≤ j → ((A.field a)[[j]]) b = 0) (m n : ℤ) :
    ⁅(vermaField hgr Z a)[[m]], (vermaField hgr Z b)[[n]]⁆ =
      ∑ j ∈ range N, Ring.choose m j • (vermaField hgr Z (((A.field a)[[j]]) b))[[m + n - j]] := by
  have hbr :
      ⁅vermaRep hgr Z (UniversalEnvelopingAlgebra.ι K (modeLie A m a)),
        vermaRep hgr Z (UniversalEnvelopingAlgebra.ι K (modeLie A n b))⁆ =
        vermaRep hgr Z (UniversalEnvelopingAlgebra.ι K ⁅modeLie A m a, modeLie A n b⁆) := by
    rw [Ring.lie_def, ← map_mul (vermaRep hgr Z), ← map_mul (vermaRep hgr Z),
      ← map_sub (vermaRep hgr Z), ← Ring.lie_def,
      ← LieHom.map_lie (UniversalEnvelopingAlgebra.ι K)]
  rw [ncoeff_vermaField, ncoeff_vermaField, hbr, lie_modeLie A,
    finsum_eq_sum_range_of_vanish (N := N) _ fun j hj ↦ by rw [hN j hj, map_zero, smul_zero],
    map_sum, map_sum]
  exact sum_congr rfl fun j _ ↦ by rw [map_zsmul, map_zsmul, ncoeff_vermaField]

/-- **Mutual locality of Verma fields**: whenever $a_{(j)} b = 0$ for all $j \ge N$,
`vermaField hgr Z a` and `vermaField hgr Z b` are mutually local of order `N`. -/
theorem vermaField_isLocalOfOrder {a b : V} {N : ℕ}
    (hN : ∀ j : ℕ, N ≤ j → ((A.field a)[[j]]) b = 0) :
    (vermaField hgr Z a).IsLocalOfOrder (vermaField hgr Z b) N := by
  rw [isLocalOfOrder_iff]
  intro m n
  have hterm : ∀ pq ∈ HasAntidiagonal.antidiagonal N,
      N.choose pq.1 • (-1 : ℤ) ^ pq.2 •
        ((vermaField hgr Z a)[[m + pq.1]] * (vermaField hgr Z b)[[n + pq.2]] -
          (vermaField hgr Z b)[[n + pq.2]] * (vermaField hgr Z a)[[m + pq.1]]) =
      ∑ j ∈ range N, ((N.choose pq.1 : ℤ) * (-1 : ℤ) ^ pq.2 * Ring.choose (m + pq.1) j) •
        (vermaField hgr Z (((A.field a)[[j]]) b))[[m + n + N - j]] := by
    intro pq hpq
    have hpq_sum : pq.1 + pq.2 = N := HasAntidiagonal.mem_antidiagonal.mp hpq
    rw [← Ring.lie_def, lie_ncoeff_vermaField_eq_sum hgr Z hN, smul_sum, smul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [nsmul_zsmul_zsmul,
      show m + (pq.1 : ℤ) + (n + (pq.2 : ℤ)) - j = m + n + N - j by omega]
  rw [sum_congr rfl hterm, sum_comm]
  refine sum_eq_zero fun j hj ↦ ?_
  rw [← sum_smul, sum_antidiagonal_choose_mul_ringChoose,
    ite_eq_right_iff.mpr fun h ↦ absurd (mem_range.mp hj) (not_lt.mpr h), zero_smul]

/-- **Nonnegative residue-product compatibility on `VermaModule hgr Z`**: for every
$k \in \mathbb{N}$ and $a, b \in V$, $Y_0(a_{(k)} b, z) = Y_0(a, z)_{(k)} Y_0(b, z)$. -/
theorem vermaField_ncoeff_natCast (a b : V) (k : ℕ) :
    vermaField hgr Z (((A.field a)[[k]]) b) =
      nonnegResidueProduct k (vermaField hgr Z a) (vermaField hgr Z b) := by
  obtain ⟨N₀, hN₀⟩ := (A.field a).exists_forall_ncoeff_apply_eq_zero b
  let M := max N₀ (k + 1)
  have hM : ∀ j : ℕ, M ≤ j → ((A.field a)[[j]]) b = 0 := fun j hj ↦ hN₀ j (by omega)
  refine VertexOperator.ext_ncoeff fun n ↦ ?_
  rw [ncoeff_nonnegResidueProduct]
  have hterm : ∀ pq ∈ HasAntidiagonal.antidiagonal k,
      k.choose pq.1 • (-1 : ℤ) ^ pq.2 •
        ((vermaField hgr Z a)[[(pq.1 : ℤ)]] * (vermaField hgr Z b)[[n + pq.2]] -
          (vermaField hgr Z b)[[n + pq.2]] * (vermaField hgr Z a)[[(pq.1 : ℤ)]]) =
      ∑ j ∈ range M,
        ((k.choose pq.1 : ℤ) * (-1 : ℤ) ^ pq.2 * Ring.choose ((0 : ℤ) + pq.1) j) •
        (vermaField hgr Z (((A.field a)[[j]]) b))[[n + k - j]] := by
    intro pq hpq
    have hpq_sum : pq.1 + pq.2 = k := HasAntidiagonal.mem_antidiagonal.mp hpq
    rw [← Ring.lie_def, lie_ncoeff_vermaField_eq_sum hgr Z hM, smul_sum, smul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [nsmul_zsmul_zsmul, zero_add,
      show (pq.1 : ℤ) + (n + (pq.2 : ℤ)) - j = n + k - j by omega]
  rw [sum_congr rfl hterm, sum_comm,
    sum_eq_single k (fun j _ hjk ↦ ?_) (fun hk ↦ absurd (mem_range.mpr (by omega)) hk)]
  · rw [← sum_smul, sum_antidiagonal_choose_mul_ringChoose,
      ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, Nat.sub_self, Ring.choose_zero_right, one_smul,
      show n + (k : ℤ) - k = n by omega]
  · rw [← sum_smul, sum_antidiagonal_choose_mul_ringChoose]
    split_ifs with hle
    · obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (show j - k ≠ 0 by omega)
      rw [ht, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, Ring.choose_natCast, Nat.choose_zero_succ,
        Nat.cast_zero, zero_smul]
    · rw [zero_smul]

end VermaFields

/-! ### 3. Non-vacuity witness -/

section Witnesses

/-- Concrete `[Nontrivial]` witness: `VermaModule` over $(\mathbb{C}, 0)$ with
$Z = A(\mathbb{C}) \cong \mathbb{C}$ is nontrivial. -/
theorem nontrivial_vermaModule_zero_derivation_complex :
    let hgr := FormalVertexAxioms.isGradingRestricted_zero_derivation_complex.1
    Nontrivial (VermaModule hgr (ZhuAlgebra hgr)) := by
  intro hgr
  refine ⟨⟨vermaTopIncl hgr (ZhuAlgebra hgr) 1, 0, fun h0 ↦ ?_⟩⟩
  have h1 : (1 : ZhuAlgebra hgr) = 0 :=
    vermaTopIncl_injective hgr (ZhuAlgebra hgr) (h0.trans (map_zero _).symm)
  have h2 := congrArg zhuAlgebraZeroDerivationComplexEquiv h1
  rw [map_one, map_zero] at h2
  exact one_ne_zero h2

end Witnesses

end VertexAlgebra

namespace TauCeti.FormalVertexAxioms
-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
export VertexAlgebra (VermaModule instZeroVermaModule instAddVermaModule instNegVermaModule
  instSubVermaModule instSMulVermaModule instAddCommGroupVermaModule instModuleVermaModule
  vermaEquiv vermaTopIncl vermaTopIncl_apply vermaTopIncl_injective vermaGrad vermaProj
  vermaProj_of_mem_eq vermaProj_of_mem_ne isInternal_vermaGrad vermaGrad_zero_eq_range
  vermaTopIncl_mem_vermaGrad_zero vermaRep vermaRep_ι_modeLie_vacuum
  vermaRep_ι_modeLie_topIncl_of_eq vermaRep_ι_modeLie_topIncl_of_le vermaRep_ι_mem_vermaGrad
  vermaGrad_succ_le_span vermaLift vermaLift_topIncl vermaLift_vermaRep vermaField ncoeff_vermaField
  vermaLift_vermaField vermaField_vacuum vermaField_translation vermaField_ncoeff_mem
  lie_ncoeff_vermaField_eq_sum vermaField_isLocalOfOrder vermaField_ncoeff_natCast
  nontrivial_vermaModule_zero_derivation_complex)
namespace VermaModule
export VertexAlgebra.VermaModule (mk val ext ext_iff)
end VermaModule
end TauCeti.FormalVertexAxioms

