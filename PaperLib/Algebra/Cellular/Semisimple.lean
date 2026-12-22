module

public import PaperLib.Algebra.Cellular.SimpleModule
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.Tactic.FinCases
import TauCeti.Algebra.Cellular.Matrix
import TauCeti.RingTheory.Jacobson.Semiprimary
import TauCeti.RingTheory.Semisimple.MatrixDivisionRing
import TauCeti.RingTheory.Semisimple.Wedderburn.Split

/-!
# Wedderburn Radical Dimension Counts and Semisimplicity for Cellular Algebras

Over an arbitrary field $K$ (not assumed algebraically closed) and a finite partial order
$(\Lambda, \le)$, every active simple radical quotient $L(\mu)$ ($\varphi_\mu \neq 0$) of an
`Algebra.WeakCellularBasis` on $A$ has endomorphism algebra $K$. Consequently, the semisimple
quotient $A / J(A)$ splits over $K$ as a finite product of full matrix algebras over $K$ indexed
bijectively by $\Lambda_0 = \{\mu \in \Lambda : \varphi_\mu \neq 0\}$.

This module proves:

1. **Wedderburn quotient and Jacobson-radical dimension formulas**
   (`Algebra.WeakCellularBasis.finrank_quotient_jacobson_eq_sum_sq_finrank_simpleQuotient`,
   `Algebra.WeakCellularBasis.finrank_jacobson_eq_finrank_sub_sum_sq`):
   \[
     \dim_K(A / J(A)) = \sum_{\mu \in \Lambda_0} \bigl(\dim_K L(\mu)\bigr)^2, \qquad
     \dim_K J(A) = \dim_K A - \sum_{\mu \in \Lambda_0} \bigl(\dim_K L(\mu)\bigr)^2.
   \]
2. **Semisimplicity and Gram-determinant criteria**
   (`Algebra.WeakCellularBasis.cellRadical_eq_bot_iff_isUnit_det_gramMatrix`,
   `Algebra.WeakCellularBasis.isSemisimpleRing_tfae`,
   `Algebra.WeakCellularBasis.isSemisimpleRing_iff_forall_cellRadical_eq_bot`,
   `Algebra.WeakCellularBasis.isSemisimpleRing_iff_forall_isUnit_det_gramMatrix`): $A$ is a
   semisimple ring if and only if every nonempty cell module is simple and distinct nonempty cells
   yield non-isomorphic cell modules, if and only if $\mathrm{rad}(\varphi_\mu) = ⊥$ for all
   $\mu \in \Lambda$, if and only if $\det G(\mu) \in K^\times$ for all $\mu \in \Lambda$.
3. **Separating semisimple and non-semisimple benchmarks**
   (`Algebra.WeakCellularBasis.isSemisimpleRing_matrix`,
   `Algebra.WeakCellularBasis.finrank_jacobson_trivSqZeroCharTwo`,
   `Algebra.WeakCellularBasis.not_isSemisimpleRing_trivSqZeroCharTwo`): $\mathrm{M}_n(K)$ is
   semisimple via its single-cell matrix-unit cellular basis, whereas the characteristic-$2$
   trivial square-zero extension $\mathrm{TrivSqZeroExt}(\mathbb{F}_2, \mathbb{F}_2^2)$ has
   $2$-dimensional Jacobson radical and is not semisimple.

## Main declarations

* `Algebra.WeakCellularBasis.finrank_quotient_jacobson_eq_sum_sq_finrank_simpleQuotient`
* `Algebra.WeakCellularBasis.finrank_jacobson_eq_finrank_sub_sum_sq`
* `Algebra.WeakCellularBasis.cellRadical_eq_bot_iff_isUnit_det_gramMatrix`
* `Algebra.WeakCellularBasis.isSemisimpleRing_tfae`
* `Algebra.WeakCellularBasis.isSemisimpleRing_iff_forall_cellRadical_eq_bot`
* `Algebra.WeakCellularBasis.isSemisimpleRing_iff_forall_isUnit_det_gramMatrix`
* `Algebra.WeakCellularBasis.isSemisimpleRing_matrix`
* `Algebra.WeakCellularBasis.finrank_jacobson_trivSqZeroCharTwo`
* `Algebra.WeakCellularBasis.not_isSemisimpleRing_trivSqZeroCharTwo`

## References

* Yanbo Li, *Radicals of symmetric cellular algebras*, arXiv:0911.3524 (2009) (source licensed
  under CC BY 3.0).
-/

public section

open Module Submodule
open scoped BigOperators Matrix

namespace Algebra.WeakCellularBasis

section WedderburnAndSemisimplicity

variable {K A Λ : Type*} [Field K] [Ring A] [Algebra K A] [PartialOrder Λ] [Finite Λ]
  {M : Λ → Type*} [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)]
  (c : WeakCellularBasis K A M)

private theorem isSimpleModule_restrictScalars_quotient (I : Ideal A) [I.IsTwoSided]
    (S : Type*) [AddCommGroup S] [Module (A ⧸ I) S] [IsSimpleModule (A ⧸ I) S] :
    let : Module A S := Module.compHom S (Ideal.Quotient.mk I)
    IsSimpleModule A S := by
  let : Module A S := Module.compHom S (Ideal.Quotient.mk I)
  have hiff : IsSimpleModule A S ↔ IsSimpleModule (A ⧸ I) S := by
    let φ : A →+* A ⧸ I := Ideal.Quotient.mk I
    let f : S →ₛₗ[φ] S :=
      { toFun := _root_.id
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact f.isSimpleModule_iff_of_bijective Function.bijective_id
  exact hiff.mpr inferInstance

@[instance_reducible]
private def moduleQuotientOfAnnihilator (I : Ideal A) [I.IsTwoSided]
    (S : Type*) [AddCommGroup S] [Module A S]
    (hI : I ≤ Module.annihilator A S) : Module (A ⧸ I) S :=
  { smul := fun q s ↦ Quotient.liftOn' q (fun a ↦ a • s) fun a b hab ↦ by
      have hsub : a - b ∈ I := by
        rw [← Ideal.Quotient.eq]
        exact Quotient.sound' hab
      have h0 : (a - b) • s = 0 := Module.mem_annihilator.mp (hI hsub) s
      rw [sub_smul, sub_eq_zero] at h0
      exact h0
    one_smul := fun s ↦ one_smul A s
    mul_smul := fun q₁ q₂ s ↦ by
      induction q₁ using Submodule.Quotient.induction_on with | H a =>
      induction q₂ using Submodule.Quotient.induction_on with | H b =>
      exact mul_smul a b s
    smul_zero := fun q ↦ by
      induction q using Submodule.Quotient.induction_on with | H a =>
      exact smul_zero a
    smul_add := fun q s₁ s₂ ↦ by
      induction q using Submodule.Quotient.induction_on with | H a =>
      exact smul_add a s₁ s₂
    add_smul := fun q₁ q₂ s ↦ by
      induction q₁ using Submodule.Quotient.induction_on with | H a =>
      induction q₂ using Submodule.Quotient.induction_on with | H b =>
      exact add_smul a b s
    zero_smul := fun s ↦ zero_smul A s }

omit [Finite Λ] in
/-- Over any field `K` and finite poset `Λ`, the semisimple quotient `A ⧸ Ring.jacobson A` of a
weakened cellular algebra splits over `K` and has dimension
`∑ μ with c.cellForm μ ≠ 0, (finrank K (c.SimpleQuotient μ)) ^ 2`. -/
theorem finrank_quotient_jacobson_eq_sum_sq_finrank_simpleQuotient
    [Fintype Λ] [DecidablePred fun μ : Λ ↦ c.cellForm μ ≠ 0] :
    Module.finrank K (A ⧸ Ring.jacobson A) =
      ∑ μ : Λ with c.cellForm μ ≠ 0, Module.finrank K (c.SimpleQuotient μ) ^ 2 := by
  classical
  have : FiniteDimensional K A := Module.Finite.of_basis c.basis
  have : IsArtinianRing A := IsArtinianRing.of_finite K A
  let J := Ring.jacobson A
  have : IsSemisimpleRing (A ⧸ J) := IsSemiprimaryRing.isSemisimpleRing
  have hfinEnd : ∀ I : Ideal (A ⧸ J), IsSimpleModule (A ⧸ J) I →
      Module.finrank K (Module.End (A ⧸ J) I) = 1 := by
    intro I hI
    let instModAI : Module A I := Module.compHom I (Ideal.Quotient.mk J)
    have instTower : @IsScalarTower K A I _ instModAI.toSMul _ := ⟨fun k a x ↦ Subtype.ext <| by
      change Ideal.Quotient.mk J (k • a) * (x : A ⧸ J) =
        k • (Ideal.Quotient.mk J a * (x : A ⧸ J))
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
      rfl⟩
    have instComm : @SMulCommClass A K I instModAI.toSMul _ := ⟨fun a k x ↦ Subtype.ext <| by
      change Ideal.Quotient.mk J a * (k • (x : A ⧸ J)) =
        k • (Ideal.Quotient.mk J a * (x : A ⧸ J))
      rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc, ← mul_assoc, Algebra.commutes]⟩
    let instAlgEnd : Algebra K (Module.End A I) :=
      @Module.End.instAlgebra K A I _ _ _ _ instModAI instComm _ instTower
    have hIsimp : IsSimpleModule A I :=
      isSimpleModule_restrictScalars_quotient J I
    obtain ⟨μ, hμ, ⟨e⟩⟩ := c.exists_linearEquiv_simpleQuotient I
    let hend : Module.End (A ⧸ J) I ≃ₐ[K] Module.End A I :=
      AlgEquiv.ofCommutes
        { toFun := fun f ↦
            { toFun := f
              map_add' := f.map_add
              map_smul' := fun a x ↦ f.map_smul (Ideal.Quotient.mk J a) x }
          invFun := fun g ↦
            { toFun := g
              map_add' := g.map_add
              map_smul' := fun q x ↦ by
                induction q using Submodule.Quotient.induction_on with | H a =>
                exact g.map_smul a x }
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl
          map_add' := fun _ _ ↦ rfl }
        (fun k ↦ LinearMap.ext fun x ↦
          (@Module.algebraMap_end_apply K A I _ _ _ _ instModAI instComm _ instTower k x).symm)
    let hconj : Module.End A I ≃ₐ[K] Module.End A (c.SimpleQuotient μ) :=
      AlgEquiv.ofCommutes
        { toFun := fun f ↦ e.toLinearMap.comp (f.comp e.symm.toLinearMap)
          invFun := fun g ↦ e.symm.toLinearMap.comp (g.comp e.toLinearMap)
          left_inv := fun f ↦ LinearMap.ext fun x ↦ by simp
          right_inv := fun g ↦ LinearMap.ext fun x ↦ by simp
          map_mul' := fun f g ↦ LinearMap.ext fun x ↦ by simp
          map_add' := fun f g ↦ LinearMap.ext fun x ↦ by simp }
        (fun k ↦ LinearMap.ext fun x ↦ by
          change e (((algebraMap K (Module.End A I)) k) (e.symm x)) =
            (algebraMap K (Module.End A (c.SimpleQuotient μ)) k) x
          simp only [@Module.algebraMap_end_apply K A I _ _ _ _ instModAI instComm _ instTower,
            Module.algebraMap_end_apply]
          have hkm : k • e.symm x =
              @HSMul.hSMul A I I (@instHSMul A I instModAI.toSMul)
                (algebraMap K A k) (e.symm x) := by
            refine Subtype.ext ?_
            change k • (e.symm x : A ⧸ J) =
              Ideal.Quotient.mk J (algebraMap K A k) * (e.symm x : A ⧸ J)
            rw [Algebra.smul_def]
            rfl
          rw [hkm, e.map_smul, e.apply_symm_apply]
          exact algebraMap_smul A k x)
    have hK := hend.trans (hconj.trans (c.endAlgEquivSelf hμ))
    rw [hK.toLinearEquiv.finrank_eq, Module.finrank_self]
  obtain ⟨P⟩ := IsSemisimpleRing.nonempty_splitWedderburnAlgebraPresentation_of_finrank_end_eq_one
    K (A ⧸ J) hfinEnd
  let colMod (i : Fin P.blockCount) : Type _ := Fin (P.degree i) → K
  let (i : Fin P.blockCount) : Module (∀ j, Matrix (Fin (P.degree j)) (Fin (P.degree j)) K)
      (colMod i) :=
    Module.compHom (colMod i)
      (Pi.evalRingHom (fun j ↦ Matrix (Fin (P.degree j)) (Fin (P.degree j)) K) i)
  let (i : Fin P.blockCount) : Module (A ⧸ J) (colMod i) :=
    Module.compHom (colMod i) P.equiv.toRingHom
  let (i : Fin P.blockCount) : Module A (colMod i) :=
    Module.compHom (colMod i) (Ideal.Quotient.mk J)
  have (i : Fin P.blockCount) : IsScalarTower K A (colMod i) := ⟨fun k a v ↦ by
    change (P.equiv (Ideal.Quotient.mk J (k • a)) i) *ᵥ v =
      k • ((P.equiv (Ideal.Quotient.mk J a) i) *ᵥ v)
    have h1 : Ideal.Quotient.mk J (k • a) = k • Ideal.Quotient.mk J a := by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]
      rfl
    rw [h1, map_smul, Pi.smul_apply, Matrix.smul_mulVec]⟩
  have hcol_iso : ∀ i : Fin P.blockCount, IsSimpleModule (A ⧸ J) (colMod i) := by
    intro i
    have hsimpMat : IsSimpleModule (Matrix (Fin (P.degree i)) (Fin (P.degree i)) K) (colMod i) :=
      TauCeti.Matrix.isSimpleModule_pi
    let φ₁ : (∀ j, Matrix (Fin (P.degree j)) (Fin (P.degree j)) K) →+*
        Matrix (Fin (P.degree i)) (Fin (P.degree i)) K :=
      Pi.evalRingHom (fun j ↦ Matrix (Fin (P.degree j)) (Fin (P.degree j)) K) i
    let : RingHomSurjective φ₁ := ⟨fun M ↦ ⟨Pi.single i M, by simp [φ₁]⟩⟩
    let f₁ : colMod i →ₛₗ[φ₁] colMod i :=
      { toFun := _root_.id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have h1 : IsSimpleModule (∀ j, Matrix (Fin (P.degree j)) (Fin (P.degree j)) K) (colMod i) :=
      (f₁.isSimpleModule_iff_of_bijective Function.bijective_id).mpr hsimpMat
    let : RingHomSurjective P.equiv.toRingHom := ⟨P.equiv.surjective⟩
    let f₂ : colMod i →ₛₗ[P.equiv.toRingHom] colMod i :=
      { toFun := _root_.id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact (f₂.isSimpleModule_iff_of_bijective Function.bijective_id).mpr h1
  have hcol_simpleA : ∀ i : Fin P.blockCount, IsSimpleModule A (colMod i) := fun i ↦
    have := hcol_iso i
    isSimpleModule_restrictScalars_quotient J (colMod i)
  let Λ₀ := Finset.univ.filter (fun μ : Λ ↦ c.cellForm μ ≠ 0)
  have hbij_to : ∀ i : Fin P.blockCount,
      ∃ μ ∈ Λ₀, Nonempty (colMod i ≃ₗ[A] c.SimpleQuotient μ) := by
    intro i
    have := hcol_simpleA i
    obtain ⟨μ, hμ, ⟨e⟩⟩ := c.exists_linearEquiv_simpleQuotient (colMod i)
    exact ⟨μ, Finset.mem_filter.mpr ⟨Finset.mem_univ μ, hμ⟩, ⟨e⟩⟩
  choose blockToCell hblockToCell hblockEquiv using hbij_to
  have hblockToCell_inj : Function.Injective blockToCell := by
    intro i j hij
    by_contra hne
    have := hcol_simpleA i
    have := hcol_simpleA j
    obtain ⟨ei⟩ := hblockEquiv i
    obtain ⟨ej⟩ := hblockEquiv j
    have heij : Nonempty (colMod i ≃ₗ[A] colMod j) := ⟨ei.trans (hij ▸ ej.symm)⟩
    obtain ⟨fij⟩ := heij
    let fQ : colMod i ≃ₗ[A ⧸ J] colMod j :=
      { toFun := fij
        invFun := fij.symm
        left_inv := fij.left_inv
        right_inv := fij.right_inv
        map_add' := fij.map_add
        map_smul' := fun q v ↦ by
          induction q using Submodule.Quotient.induction_on with | H a =>
          exact fij.map_smul a v }
    let id_i : ∀ m, Matrix (Fin (P.degree m)) (Fin (P.degree m)) K := Pi.single i 1
    let a₀ : A ⧸ J := P.equiv.symm id_i
    have hact_i : ∀ v : colMod i, a₀ • v = v := fun v ↦ by
      change (P.equiv (P.equiv.symm id_i) i) *ᵥ v = v
      simp [id_i]
    have hact_j : ∀ w : colMod j, a₀ • w = 0 := fun w ↦ by
      change (P.equiv (P.equiv.symm id_i) j) *ᵥ w = 0
      simp [id_i, Pi.single_eq_of_ne (Ne.symm hne)]
    obtain ⟨v0⟩ := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (NeZero.ne (P.degree i)))
    let v : colMod i := Pi.single v0 1
    have hv : v ≠ 0 := fun h ↦ by
      have h0 : v v0 = (0 : Fin (P.degree i) → K) v0 := congrFun h v0
      simp [v] at h0
    have hf0 := congrArg fQ (hact_i v)
    rw [fQ.map_smul, hact_j] at hf0
    exact hv (fQ.injective (hf0.symm.trans (map_zero fQ).symm))
  let eBlocks : Equiv (Fin P.blockCount) Λ₀ :=
    Equiv.ofBijective (fun i ↦ ⟨blockToCell i, hblockToCell i⟩)
      ⟨fun i j h ↦ hblockToCell_inj (congrArg Subtype.val h), ?_⟩
  · have hdeg : ∀ i : Fin P.blockCount,
        P.degree i = Module.finrank K (c.SimpleQuotient (blockToCell i)) := by
      intro i
      obtain ⟨ei⟩ := hblockEquiv i
      have h1 : Module.finrank K (colMod i) = P.degree i := by
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      have h2 : Module.finrank K (colMod i) = Module.finrank K (c.SimpleQuotient (blockToCell i)) :=
        (ei.restrictScalars K).finrank_eq
      exact h1.symm.trans h2
    have hpi : Module.finrank K (A ⧸ J) = ∑ i : Fin P.blockCount, P.degree i ^ 2 := by
      rw [P.equiv.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Module.finrank_matrix, Module.finrank_self, Fintype.card_fin, mul_one, sq]
    rw [hpi]
    have hsum1 : ∑ i : Fin P.blockCount, P.degree i ^ 2 =
        ∑ i : Fin P.blockCount, Module.finrank K (c.SimpleQuotient (eBlocks i).val) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hdeg i]
      rfl
    rw [hsum1, Fintype.sum_equiv eBlocks (fun x : Fin P.blockCount ↦
        Module.finrank K (c.SimpleQuotient (eBlocks x).val) ^ 2)
      (fun x : Λ₀ ↦ Module.finrank K (c.SimpleQuotient x.val) ^ 2) (fun _ ↦ rfl)]
    exact Finset.sum_coe_sort Λ₀ (fun x ↦ Module.finrank K (c.SimpleQuotient x) ^ 2)
  · rintro ⟨μ, hμmem⟩
    have hμ : c.cellForm μ ≠ 0 := (Finset.mem_filter.mp hμmem).2
    let : IsSimpleModule A (c.SimpleQuotient μ) :=
      (c.isSimpleModule_simpleQuotient_iff μ).mpr hμ
    have hJann : J ≤ Module.annihilator A (c.SimpleQuotient μ) :=
      IsSemisimpleModule.jacobson_le_annihilator A (c.SimpleQuotient μ)
    let : Module (A ⧸ J) (c.SimpleQuotient μ) :=
      moduleQuotientOfAnnihilator J (c.SimpleQuotient μ) hJann
    let φ : A →+* A ⧸ J := Ideal.Quotient.mk J
    let fQ : c.SimpleQuotient μ →ₛₗ[φ] c.SimpleQuotient μ :=
      { toFun := _root_.id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let : IsSimpleModule (A ⧸ J) (c.SimpleQuotient μ) :=
      (fQ.isSimpleModule_iff_of_bijective Function.bijective_id).mp inferInstance
    let e_elem : Fin P.blockCount → (A ⧸ J) := fun i ↦ P.equiv.symm (Pi.single i 1)
    have hsum_id : ∑ i : Fin P.blockCount, e_elem i = 1 := by
      apply P.equiv.injective
      rw [map_sum, map_one]
      ext j a b
      simp only [e_elem, AlgEquiv.apply_symm_apply, Finset.sum_apply, Matrix.sum_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        simp [hkj]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    have : Nontrivial (c.SimpleQuotient μ) := IsSimpleModule.nontrivial A _
    obtain ⟨v0, hv0⟩ := exists_ne (0 : c.SimpleQuotient μ)
    have hne_i : ∃ i : Fin P.blockCount, e_elem i • v0 ≠ 0 := by
      by_contra h
      push Not at h
      have h1 : (1 : A ⧸ J) • v0 = 0 := by
        rw [← hsum_id, Finset.sum_smul]
        exact Finset.sum_eq_zero fun i _ ↦ h i
      rw [one_smul] at h1
      exact hv0 h1
    obtain ⟨i, hi_ne⟩ := hne_i
    let Mat_i := Matrix (Fin (P.degree i)) (Fin (P.degree i)) K
    let ψ_i : Mat_i →ₙ+* A ⧸ J :=
      { toFun := fun X ↦ P.equiv.symm (Pi.single i X)
        map_mul' := fun X Y ↦ by
          apply P.equiv.injective
          simp [Pi.single_mul]
        map_zero' := by simp
        map_add' := fun X Y ↦ by
          apply P.equiv.injective
          simp [Pi.single_add] }
    have hψ_apply (X : Mat_i) : ψ_i X = P.equiv.symm (Pi.single i X) := rfl
    have hψ_one : ψ_i 1 = e_elem i := rfl
    have hv_mat : ∃ j : Fin (P.degree i), (ψ_i (Matrix.single j j 1)) • v0 ≠ 0 := by
      have hsum_e : (∑ j : Fin (P.degree i), (Matrix.single j j (1 : K) : Mat_i)) = 1 := by
        ext a b
        simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single a]
        · by_cases hab : a = b <;> simp [hab]
        · intro k _ hka
          simp [hka]
        · intro ha
          exact absurd (Finset.mem_univ a) ha
      by_contra h
      push Not at h
      have h1 : (ψ_i 1) • v0 = 0 := by
        rw [← hsum_e, map_sum, Finset.sum_smul]
        exact Finset.sum_eq_zero fun j _ ↦ h j
      rw [hψ_one] at h1
      exact hi_ne h1
    obtain ⟨j, hj_ne⟩ := hv_mat
    let g_AJ : colMod i →ₗ[A ⧸ J] c.SimpleQuotient μ :=
      { toFun := fun v ↦ (ψ_i (Matrix.of fun r s ↦ if s = j then v r else 0)) • v0
        map_add' := fun u v ↦ by
          have hof : Matrix.of (fun r s ↦ if s = j then (u + v) r else 0) =
              Matrix.of (fun r s ↦ if s = j then u r else 0) +
              Matrix.of (fun r s ↦ if s = j then v r else 0) := by
            ext r s
            by_cases hs : s = j
            · simp [hs]; rfl
            · simp [hs]
          rw [hof, map_add, add_smul]
        map_smul' := fun q v ↦ by
          have hq : P.equiv q i * Matrix.of (fun r s ↦ if s = j then v r else 0) =
              Matrix.of fun r s ↦ if s = j then (q • v) r else 0 := by
            ext r s
            change ∑ k : Fin (P.degree i), (P.equiv q i r k) * (if s = j then v k else 0) =
              if s = j then (P.equiv q i *ᵥ v) r else 0
            split_ifs with hs
            · simp [Matrix.mulVec, dotProduct]
            · simp
          have hmul : ψ_i (P.equiv q i * Matrix.of fun r s ↦ if s = j then v r else 0) =
              q * ψ_i (Matrix.of fun r s ↦ if s = j then v r else 0) := by
            apply P.equiv.injective
            rw [hψ_apply, hψ_apply, map_mul P.equiv, AlgEquiv.apply_symm_apply,
              AlgEquiv.apply_symm_apply]
            ext m r s
            simp only [Pi.mul_apply, Matrix.mul_apply]
            by_cases hm : m = i
            · subst hm
              simp [Matrix.mul_apply]
            · simp [hm]
          change ψ_i (Matrix.of fun r s ↦ if s = j then (q • v) r else 0) • v0 =
            q • (ψ_i (Matrix.of fun r s ↦ if s = j then v r else 0) • v0)
          rw [← hq, hmul, mul_smul] }
    have hgAJ_ne : g_AJ ≠ 0 := by
      intro h0
      have h1 := LinearMap.congr_fun h0 (Pi.single j 1)
      have heq_m : Matrix.of (fun r s ↦ if s = j then (Pi.single j (1 : K) r) else 0) =
          Matrix.single j j (1 : K) := by
        ext r s
        by_cases hs : s = j <;> by_cases hr : r = j
        · subst hs hr; simp
        · subst hs; simp [hr, Ne.symm hr]
        · subst hr; simp [hs, Ne.symm hs]
        · simp [hs, Ne.symm hr]
      simp only [g_AJ, LinearMap.coe_mk, AddHom.coe_mk, heq_m, LinearMap.zero_apply] at h1
      exact hj_ne h1
    have : IsSimpleModule (A ⧸ J) (colMod i) := hcol_iso i
    have hg_inj : Function.Injective g_AJ :=
      LinearMap.ker_eq_bot.mp
        ((eq_bot_or_eq_top (LinearMap.ker g_AJ)).resolve_right
          fun htop ↦ hgAJ_ne (LinearMap.ext fun v ↦ by
            have hv : v ∈ LinearMap.ker g_AJ := by rw [htop]; exact Submodule.mem_top
            simpa using hv))
    have hgAJ_surj : Function.Surjective g_AJ := g_AJ.surjective_of_ne_zero hgAJ_ne
    let e_AJ : colMod i ≃ₗ[A ⧸ J] c.SimpleQuotient μ :=
      LinearEquiv.ofBijective g_AJ ⟨hg_inj, hgAJ_surj⟩
    let e_A : colMod i ≃ₗ[A] c.SimpleQuotient μ :=
      { toFun := e_AJ
        invFun := e_AJ.symm
        left_inv := e_AJ.left_inv
        right_inv := e_AJ.right_inv
        map_add' := e_AJ.map_add
        map_smul' := fun a v ↦ e_AJ.map_smul (Ideal.Quotient.mk J a) v }
    obtain ⟨ei⟩ := hblockEquiv i
    have hμeq : blockToCell i = μ := by
      have := hcol_simpleA i
      exact c.eq_of_nonempty_linearEquiv_simpleQuotient
        (Finset.mem_filter.mp (hblockToCell i)).2 hμ ⟨ei.symm.trans e_A⟩
    exact ⟨i, Subtype.ext hμeq⟩

omit [Finite Λ] in
/-- Over any field `K` and finite poset `Λ`, the Jacobson radical `Ring.jacobson A` of a weakened
cellular algebra has dimension
`finrank K A - ∑ μ with c.cellForm μ ≠ 0, (finrank K (c.SimpleQuotient μ)) ^ 2`. -/
theorem finrank_jacobson_eq_finrank_sub_sum_sq
    [Fintype Λ] [DecidablePred fun μ : Λ ↦ c.cellForm μ ≠ 0] :
    Module.finrank K (Ring.jacobson A) =
      Module.finrank K A -
        ∑ μ : Λ with c.cellForm μ ≠ 0, Module.finrank K (c.SimpleQuotient μ) ^ 2 := by
  let : FiniteDimensional K A := Module.Finite.of_basis c.basis
  let J := Ring.jacobson A
  have hsum := Submodule.finrank_quotient_add_finrank (J.restrictScalars K)
  have heq : Module.finrank K (A ⧸ J) =
      Module.finrank K (A ⧸ J.restrictScalars K) := rfl
  rw [← heq, c.finrank_quotient_jacobson_eq_sum_sq_finrank_simpleQuotient] at hsum
  change ∑ μ : Λ with c.cellForm μ ≠ 0, Module.finrank K (c.SimpleQuotient μ) ^ 2 +
      Module.finrank K (Ring.jacobson A) = Module.finrank K A at hsum
  omega

omit [Finite Λ] in
/-- Over a field `K`, the cell radical `c.cellRadical μ` vanishes if and only if the Gram
determinant `(c.gramMatrix μ).det` is a unit in `K`. -/
theorem cellRadical_eq_bot_iff_isUnit_det_gramMatrix (μ : Λ) :
    c.cellRadical μ = ⊥ ↔ IsUnit (c.gramMatrix μ).det := by
  rw [← Submodule.restrictScalars_eq_bot_iff K A (c.CellModule μ), isUnit_iff_ne_zero, ne_eq,
    ← not_iff_not.mpr Matrix.exists_mulVec_eq_zero_iff]
  have hker := c.map_restrictScalars_cellRadical_eq_ker_mulVecLin μ
  constructor
  · rintro hbot ⟨v, hv_ne, hv0⟩
    have hv_mem : v ∈ LinearMap.ker (c.gramMatrix μ).mulVecLin := hv0
    rw [← hker, hbot, Submodule.map_bot, Submodule.mem_bot] at hv_mem
    exact hv_ne hv_mem
  · intro hno
    rw [Submodule.eq_bot_iff]
    intro x hx
    by_contra hx_ne
    have hv_ne : c.cellModuleEquiv μ x ≠ 0 := fun h0 ↦
      hx_ne ((c.cellModuleEquiv μ).injective (h0.trans (map_zero _).symm))
    have hv_mem : c.cellModuleEquiv μ x ∈ LinearMap.ker (c.gramMatrix μ).mulVecLin := by
      rw [← hker]
      exact ⟨x, hx, rfl⟩
    exact hno ⟨c.cellModuleEquiv μ x, hv_ne, hv_mem⟩

/-- Semisimplicity characterizations for a weakened cellular algebra over a field `K` and finite
poset `Λ`. The following are equivalent:
1. `A` is a semisimple ring (`IsSemisimpleRing A`);
2. Every nonempty cell module `W(μ)` (`Nonempty (M μ)`) is simple and distinct nonempty cells
   yield non-isomorphic cell modules;
3. For every `μ : Λ`, `c.cellRadical μ = ⊥`. -/
theorem isSemisimpleRing_tfae :
    List.TFAE
      [ IsSemisimpleRing A,
        (∀ μ : Λ, Nonempty (M μ) → IsSimpleModule A (c.CellModule μ)) ∧
          (∀ μ ν : Λ, Nonempty (M μ) → Nonempty (M ν) →
            Nonempty (c.CellModule μ ≃ₗ[A] c.CellModule ν) → μ = ν),
        ∀ μ : Λ, c.cellRadical μ = ⊥ ] := by
  classical
  have : Fintype Λ := Fintype.ofFinite Λ
  let : FiniteDimensional K A := Module.Finite.of_basis c.basis
  let : IsArtinianRing A := IsArtinianRing.of_finite K A
  have hcardA : Module.finrank K A = ∑ ν : Λ, Fintype.card (M ν) ^ 2 := by
    have hdim := Module.finrank_eq_card_basis c.basis
    rw [hdim, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [Fintype.card_prod, sq]
  tfae_have 1 → 3 := by
    intro hss μ
    have hJ0 : Ring.jacobson A = ⊥ := IsArtinianRing.isSemisimpleRing_iff_jacobson.mp hss
    have hfinJ : Module.finrank K (Ring.jacobson A) = 0 := by
      rw [hJ0]
      exact finrank_bot K A
    have hquot := c.finrank_quotient_jacobson_eq_sum_sq_finrank_simpleQuotient
    let J := Ring.jacobson A
    have hsumJ := Submodule.finrank_quotient_add_finrank (J.restrictScalars K)
    change Module.finrank K (A ⧸ J) + Module.finrank K J = Module.finrank K A at hsumJ
    rw [hquot, hfinJ, add_zero, hcardA] at hsumJ
    have hterm_le (ν : Λ) : Module.finrank K (c.SimpleQuotient ν) ^ 2 ≤ Fintype.card (M ν) ^ 2 := by
      have hs := c.finrank_cellRadical_add_finrank_simpleQuotient ν
      exact Nat.pow_le_pow_left (by omega) 2
    have hfilter_eq : ∑ ν : Λ with c.cellForm ν ≠ 0, Fintype.card (M ν) ^ 2 =
        ∑ ν : Λ, Fintype.card (M ν) ^ 2 := by
      have h1 : ∑ ν : Λ with c.cellForm ν ≠ 0, Module.finrank K (c.SimpleQuotient ν) ^ 2 ≤
          ∑ ν : Λ with c.cellForm ν ≠ 0, Fintype.card (M ν) ^ 2 :=
        Finset.sum_le_sum fun ν _ ↦ hterm_le ν
      have h2 : ∑ ν : Λ with c.cellForm ν ≠ 0, Fintype.card (M ν) ^ 2 ≤
          ∑ ν : Λ, Fintype.card (M ν) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ Nat.zero_le _
      omega
    have hzero_le : ∀ ν : Λ, c.cellForm ν = 0 → Fintype.card (M ν) = 0 := by
      intro ν hν0
      have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun x : Λ ↦ c.cellForm x ≠ 0) (fun x : Λ ↦ Fintype.card (M x) ^ 2)
      rw [hfilter_eq] at hsplit
      have hcompl : ∑ x ∈ Finset.univ.filter (fun x : Λ ↦ ¬ c.cellForm x ≠ 0),
          Fintype.card (M x) ^ 2 = 0 := by omega
      have hx := Finset.sum_eq_zero_iff.mp hcompl ν
        (Finset.mem_filter.mpr ⟨Finset.mem_univ ν, not_not.mpr hν0⟩)
      exact eq_zero_of_pow_eq_zero hx
    by_cases hform : c.cellForm μ = 0
    · have hc0 := hzero_le μ hform
      have he : IsEmpty (M μ) := Fintype.card_eq_zero_iff.mp hc0
      rw [Submodule.eq_bot_iff]
      intro x _
      apply (c.cellModuleEquiv μ).injective
      ext s
      exact he.elim s
    · have hμ_mem : μ ∈ Finset.univ.filter (fun x : Λ ↦ c.cellForm x ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ μ, hform⟩
      have hsq_eq : Module.finrank K (c.SimpleQuotient μ) ^ 2 = Fintype.card (M μ) ^ 2 := by
        by_contra hne
        have hlt : Module.finrank K (c.SimpleQuotient μ) ^ 2 < Fintype.card (M μ) ^ 2 :=
          lt_of_le_of_ne (hterm_le μ) hne
        have hsum_lt := Finset.sum_lt_sum (fun ν _ ↦ hterm_le ν) ⟨μ, hμ_mem, hlt⟩
        rw [hfilter_eq, ← hsumJ] at hsum_lt
        exact lt_irrefl _ hsum_lt
      have hfin_eq : Module.finrank K (c.SimpleQuotient μ) = Fintype.card (M μ) :=
        Nat.pow_left_injective (by norm_num) hsq_eq
      have hs := c.finrank_cellRadical_add_finrank_simpleQuotient μ
      have hrad0 : Module.finrank K ((c.cellRadical μ).restrictScalars K) = 0 := by omega
      have hradbot : (c.cellRadical μ).restrictScalars K = ⊥ :=
        Submodule.finrank_eq_zero.mp hrad0
      exact (Submodule.restrictScalars_eq_bot_iff K A (c.CellModule μ)).mp hradbot
  tfae_have 3 → 2 := by
    intro hrad
    refine ⟨fun μ ⟨s0⟩ ↦ ?_, fun μ ν ⟨s0⟩ ⟨t0⟩ ⟨e⟩ ↦ ?_⟩
    · have : Nontrivial (c.CellModule μ) :=
        ⟨⟨c.cellBasis μ s0, 0, (c.cellBasis μ).ne_zero s0⟩⟩
      have hne_top : c.cellRadical μ ≠ ⊤ := by
        rw [hrad μ]
        exact bot_ne_top
      have hform : c.cellForm μ ≠ 0 := mt (c.cellRadical_eq_top_iff μ).mpr hne_top
      have hco : IsCoatom (c.cellRadical μ) := c.isCoatom_cellRadical μ hform
      rw [hrad μ] at hco
      have hsimpQ : IsSimpleModule A (c.CellModule μ ⧸ (⊥ : Submodule A (c.CellModule μ))) :=
        (isSimpleModule_iff_isCoatom (m := (⊥ : Submodule A (c.CellModule μ)))).mpr hco
      exact hsimpQ.congr (Submodule.quotEquivOfEqBot (⊥ : Submodule A (c.CellModule μ)) rfl).symm
    · have hradμ : c.cellRadical μ = ⊥ := hrad μ
      have hradν : c.cellRadical ν = ⊥ := hrad ν
      have eμ : c.CellModule μ ≃ₗ[A] c.SimpleQuotient μ :=
        (Submodule.quotEquivOfEqBot (c.cellRadical μ) hradμ).symm
      have eν : c.CellModule ν ≃ₗ[A] c.SimpleQuotient ν :=
        (Submodule.quotEquivOfEqBot (c.cellRadical ν) hradν).symm
      have : Nontrivial (c.CellModule μ) :=
        ⟨⟨c.cellBasis μ s0, 0, (c.cellBasis μ).ne_zero s0⟩⟩
      have : Nontrivial (c.CellModule ν) :=
        ⟨⟨c.cellBasis ν t0, 0, (c.cellBasis ν).ne_zero t0⟩⟩
      have hformμ : c.cellForm μ ≠ 0 := by
        intro h0
        have htop := (c.cellRadical_eq_top_iff μ).mpr h0
        rw [hradμ] at htop
        exact bot_ne_top htop
      have hformν : c.cellForm ν ≠ 0 := by
        intro h0
        have htop := (c.cellRadical_eq_top_iff ν).mpr h0
        rw [hradν] at htop
        exact bot_ne_top htop
      exact c.eq_of_nonempty_linearEquiv_simpleQuotient hformμ hformν
        ⟨(eμ.symm.trans e).trans eν⟩
  tfae_have 2 → 3 := by
    rintro ⟨hsimp, hne_iso⟩ μ
    by_cases hne : Nonempty (M μ)
    · have : IsSimpleModule A (c.CellModule μ) := hsimp μ hne
      rcases (eq_bot_or_eq_top (c.cellRadical μ)) with hbot | htop
      · exact hbot
      · exfalso
        have hform0 : c.cellForm μ = 0 := (c.cellRadical_eq_top_iff μ).mp htop
        obtain ⟨ν, hν_form, ⟨e⟩⟩ := c.exists_linearEquiv_simpleQuotient (c.CellModule μ)
        have hν_ne : Nonempty (M ν) := by
          by_contra h_empty
          rw [not_nonempty_iff] at h_empty
          apply hν_form
          ext x y
          have hx : x = 0 := funext fun s ↦ (h_empty.false s).elim
          simp [hx]
        have : IsSimpleModule A (c.CellModule ν) := hsimp ν hν_ne
        have hν_rad : c.cellRadical ν = ⊥ :=
          (eq_bot_or_eq_top (c.cellRadical ν)).resolve_right fun hν_top ↦
            hν_form ((c.cellRadical_eq_top_iff ν).mp hν_top)
        have eν : c.SimpleQuotient ν ≃ₗ[A] c.CellModule ν :=
          Submodule.quotEquivOfEqBot (c.cellRadical ν) hν_rad
        have hμν : μ = ν := hne_iso μ ν hne hν_ne ⟨e.trans eν⟩
        rw [hμν] at hform0
        exact hν_form hform0
    · rw [not_nonempty_iff] at hne
      rw [Submodule.eq_bot_iff]
      intro x _
      exact funext fun s ↦ (hne.false s).elim
  tfae_have 3 → 1 := by
    intro hrad
    have hfinJ0 : Module.finrank K (Ring.jacobson A) = 0 := by
      rw [c.finrank_jacobson_eq_finrank_sub_sum_sq, hcardA]
      have hterm (ν : Λ) : (if c.cellForm ν ≠ 0 then Module.finrank K (c.SimpleQuotient ν) ^ 2
          else 0) = Fintype.card (M ν) ^ 2 := by
        split_ifs with hform
        · have hs := c.finrank_cellRadical_add_finrank_simpleQuotient ν
          have hbot : (c.cellRadical ν).restrictScalars K = ⊥ := by
            rw [hrad ν]; rfl
          rw [hbot, finrank_bot, zero_add] at hs
          rw [hs]
        · push Not at hform
          have htop : c.cellRadical ν = ⊤ := (c.cellRadical_eq_top_iff ν).mpr hform
          rw [hrad ν] at htop
          have : Nontrivial (c.CellModule ν) → False := fun _ ↦ bot_ne_top htop
          have hem : IsEmpty (M ν) :=
            ⟨fun s ↦ this ⟨⟨c.cellBasis ν s, 0, (c.cellBasis ν).ne_zero s⟩⟩⟩
          rw [Fintype.card_eq_zero_iff.mpr hem]
          rfl
      have hsum_eq : ∑ ν : Λ with c.cellForm ν ≠ 0, Module.finrank K (c.SimpleQuotient ν) ^ 2 =
          ∑ ν : Λ, Fintype.card (M ν) ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun ν _ ↦ hterm ν
      rw [hsum_eq, Nat.sub_self]
    have hJbot : (Ring.jacobson A).restrictScalars K = ⊥ := Submodule.finrank_eq_zero.mp hfinJ0
    have hJ : Ring.jacobson A = ⊥ :=
      (Submodule.restrictScalars_eq_bot_iff K A A).mp hJbot
    exact IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr hJ
  tfae_finish

/-- Equivalence between `IsSemisimpleRing A` and vanishing of all cell radicals over a field `K`
and finite poset `Λ`. -/
theorem isSemisimpleRing_iff_forall_cellRadical_eq_bot :
    IsSemisimpleRing A ↔ ∀ μ : Λ, c.cellRadical μ = ⊥ :=
  c.isSemisimpleRing_tfae.out 1 3

/-- Gram-determinant semisimplicity criterion for a weakened cellular algebra over a field `K` and
finite poset `Λ`: `A` is semisimple if and only if `(c.gramMatrix μ).det` is a unit in `K` for
every cell `μ : Λ`. -/
theorem isSemisimpleRing_iff_forall_isUnit_det_gramMatrix :
    IsSemisimpleRing A ↔ ∀ μ : Λ, IsUnit (c.gramMatrix μ).det := by
  rw [c.isSemisimpleRing_iff_forall_cellRadical_eq_bot]
  exact forall_congr' fun μ ↦ c.cellRadical_eq_bot_iff_isUnit_det_gramMatrix μ

end WedderburnAndSemisimplicity

section Benchmarks

/-- Positive cellular semisimplicity benchmark: for any field `K` and finite index type `n`, the
matrix algebra `Matrix n n K` is semisimple via its single-cell matrix-unit cellular basis. -/
theorem isSemisimpleRing_matrix (K n : Type*) [Field K] [Fintype n] [DecidableEq n] :
    IsSemisimpleRing (Matrix n n K) := by
  let c : WeakCellularBasis K (Matrix n n K) (fun _ : Unit ↦ n) :=
    ofCellularBasis (TauCeti.CellularBasis.matrix K n)
  rw [c.isSemisimpleRing_iff_forall_isUnit_det_gramMatrix]
  intro ⟨⟩
  simp [c, TauCeti.CellularBasis.gramMatrix_matrix]

/-- Explicit Jacobson radical dimension of the characteristic-`2` trivial square-zero extension
`TrivSqZeroExt (ZMod 2) (Fin 2 → ZMod 2)` computed from `trivSqZeroCharTwo`. -/
theorem finrank_jacobson_trivSqZeroCharTwo :
    Module.finrank (ZMod 2) (Ring.jacobson (TrivSqZeroExt (ZMod 2) (Fin 2 → ZMod 2))) = 2 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let c := trivSqZeroCharTwo
  rw [c.finrank_jacobson_eq_finrank_sub_sum_sq]
  have hdimA : Module.finrank (ZMod 2) (TrivSqZeroExt (ZMod 2) (Fin 2 → ZMod 2)) = 3 := by
    rw [Module.finrank_eq_card_basis c.basis, Fintype.card_sigma]
    simp
  have hf0 : c.cellForm 0 = 0 := (c.cellForm_eq_zero_iff_gramMatrix_eq_zero 0).mpr <| by
    ext ⟨⟩ ⟨⟩; simp [c]
  have hf1 : c.cellForm 1 = 0 := (c.cellForm_eq_zero_iff_gramMatrix_eq_zero 1).mpr <| by
    ext ⟨⟩ ⟨⟩; simp [c]
  have hf2 : c.cellForm 2 ≠ 0 := by
    intro h0
    have hG := (c.cellForm_eq_zero_iff_gramMatrix_eq_zero 2).mp h0
    have h22 := congrFun (congrFun hG ()) ()
    simp [c] at h22
  have hdim2 : Module.finrank (ZMod 2) (c.SimpleQuotient 2) = 1 := by
    have hrad : c.cellRadical 2 = ⊥ := by
      rw [c.cellRadical_eq_bot_iff_isUnit_det_gramMatrix]
      have hG2 : c.gramMatrix 2 = 1 := by ext ⟨⟩ ⟨⟩; simp [c]
      simp [hG2]
    have hs := c.finrank_cellRadical_add_finrank_simpleQuotient 2
    have hbot : (c.cellRadical 2).restrictScalars (ZMod 2) = ⊥ := by rw [hrad]; rfl
    rw [hbot, finrank_bot, zero_add, Fintype.card_unit] at hs
    exact hs
  rw [hdimA, Finset.sum_filter, Fin.sum_univ_three]
  simp [hf0, hf1, hf2, hdim2]

/-- Negative cellular semisimplicity benchmark: `TrivSqZeroExt (ZMod 2) (Fin 2 → ZMod 2)` is not
semisimple because cells `0` and `1` of `trivSqZeroCharTwo` have zero Gram determinant. -/
theorem not_isSemisimpleRing_trivSqZeroCharTwo :
    ¬ IsSemisimpleRing (TrivSqZeroExt (ZMod 2) (Fin 2 → ZMod 2)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [trivSqZeroCharTwo.isSemisimpleRing_iff_forall_isUnit_det_gramMatrix]
  intro h
  have h0 := h 0
  have hG0 : trivSqZeroCharTwo.gramMatrix 0 = 0 := by ext ⟨⟩ ⟨⟩; simp
  rw [hG0, Matrix.det_zero] at h0
  exact not_isUnit_zero h0

end Benchmarks

end Algebra.WeakCellularBasis
