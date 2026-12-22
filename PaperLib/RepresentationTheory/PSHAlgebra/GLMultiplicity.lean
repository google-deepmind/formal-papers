module

public import PaperLib.RepresentationTheory.PSHAlgebra.GLParabolic

import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.PID
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.Algebra.Category.FGModuleCat.Semisimple
import TauCeti.CategoryTheory.Semisimple.Finrank
import TauCeti.CategoryTheory.Semisimple.Split
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.CharacterTable.Pairing
import TauCeti.RepresentationTheory.Induction.Character
import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity
import TauCeti.RepresentationTheory.Maschke

/-!
# Transpose Conjugacy, Parabolic Multiplicities, and Half-Identity Invariants for $\mathrm{GL}_n$

Conjugacy of every matrix in $\mathrm{GL}_n(F)$ to its transpose over an arbitrary field $F$,
parabolic induction multiplicities `glMult` on `TauCeti.SimpleClasses`, their unit, commutativity,
and associativity laws, and the dimension formula and vanishing criterion for invariants under the
left half-identity parabolic subgroup $P_{k, m-k}^{\mathrm{left}}$ over a finite field
$\mathbb{F}_q$ and an algebraically closed field $K$ of characteristic $0$, all under standard Lean
axioms.

## Main declarations

- `RepresentationTheory.PSHAlgebra.isConj_glTranspose`,
  `RepresentationTheory.PSHAlgebra.character_glTranspose`: conjugacy of $g$ and $g^{\mathsf{T}}$ in
  $\mathrm{GL}_n(F)$ over any field $F$, and invariance of `FDRep` characters under transposition.
- `RepresentationTheory.PSHAlgebra.glMult`, `RepresentationTheory.PSHAlgebra.glUnit`,
  `RepresentationTheory.PSHAlgebra.unique_glZero`: parabolic induction structure constants on
  `TauCeti.SimpleClasses` and the unique degree-$0$ irreducible class.
- `RepresentationTheory.PSHAlgebra.character_glParabolicInd`,
  `RepresentationTheory.PSHAlgebra.character_glParabolicRes`,
  `RepresentationTheory.PSHAlgebra.character_eq_sum_simpleClasses`,
  `RepresentationTheory.PSHAlgebra.characterPairing_glParabolicInd`: explicit character formulas for
  Harish-Chandra induction and restriction, irreducible character decomposition, and Frobenius
  character pairing.
- `RepresentationTheory.PSHAlgebra.glMult_unit_left`,
  `RepresentationTheory.PSHAlgebra.glMult_comm`,
  `RepresentationTheory.PSHAlgebra.glMult_assoc`: left unit, commutativity, and associativity laws
  for `glMult`.
- `RepresentationTheory.PSHAlgebra.finrank_invariants_glLeftParabolic`,
  `RepresentationTheory.PSHAlgebra.invariants_glLeftParabolic_eq_bot_iff`: dimension formula and
  vanishing criterion for invariants under $P_{k, m-k}^{\mathrm{left}}$.

## References

* Ehud Meir, *The Image of Functor Morphing*, arXiv:2603.26368 (2026) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

namespace RepresentationTheory.PSHAlgebra

open CategoryTheory CategoryTheory.Limits MonoidalCategory Matrix

universe u v

/-! ### Transpose conjugacy in $\mathrm{GL}_n(F)$ -/

section TransposeConjugacy

open Polynomial

private lemma isConj_gl_iff_aevalEquiv {F : Type u} [Field F] {n : ℕ}
    (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) F) :
    IsConj g₁ g₂ ↔
      Nonempty (Module.AEval' g₁.val.mulVecLin ≃ₗ[F[X]]
        Module.AEval' g₂.val.mulVecLin) := by
  constructor
  · intro h
    rcases isConj_iff.mp h with ⟨c, hc⟩
    have hmul : c.val * g₁.val = g₂.val * c.val :=
      congrArg Units.val (show c * g₁ = g₂ * c by rw [← hc]; group)
    let e : (Fin n → F) ≃ₗ[F] (Fin n → F) := (Matrix.GeneralLinearGroup.toLin c).toLinearEquiv
    refine ⟨LinearEquiv.ofAEval g₁.val.mulVecLin (e.trans (Module.AEval'.of _)) fun v ↦ ?_⟩
    change Module.AEval'.of g₂.val.mulVecLin (e (g₁.val.mulVecLin v)) =
      (X : F[X]) • Module.AEval'.of g₂.val.mulVecLin (e v)
    rw [Module.AEval'.X_smul_of]
    have hlin :
        c.val.mulVecLin ∘ₗ g₁.val.mulVecLin = g₂.val.mulVecLin ∘ₗ c.val.mulVecLin := by
      rw [← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul, hmul]
    exact congrArg (Module.AEval'.of g₂.val.mulVecLin) <| by
      simpa [e, Matrix.GeneralLinearGroup.toLin] using LinearMap.congr_fun hlin v
  · rintro ⟨ψ⟩
    let e : (Fin n → F) ≃ₗ[F] (Fin n → F) :=
      (Module.AEval'.of g₁.val.mulVecLin).trans
        ((ψ.restrictScalars F).trans (Module.AEval'.of g₂.val.mulVecLin).symm)
    have hcomm : ∀ v : Fin n → F, e (g₁.val.mulVecLin v) = g₂.val.mulVecLin (e v) :=
      fun v ↦ by
        change (Module.AEval'.of g₂.val.mulVecLin).symm
            (ψ (Module.AEval'.of g₁.val.mulVecLin (g₁.val.mulVecLin v))) =
          g₂.val.mulVecLin ((Module.AEval'.of g₂.val.mulVecLin).symm
            (ψ (Module.AEval'.of g₁.val.mulVecLin v)))
        rw [← Module.AEval'.X_smul_of, map_smul, Module.AEval'.of_symm_X_smul]
    let c : Matrix.GeneralLinearGroup (Fin n) F :=
      Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv e)
    have hc_val : c.val.mulVecLin = e.toLinearMap :=
      congrArg Units.val (Matrix.GeneralLinearGroup.toLin.apply_symm_apply _)
    have hcg : c * g₁ = g₂ * c := Units.ext <| Matrix.mulVecLin_injective <| by
      rw [Units.val_mul, Units.val_mul, Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, hc_val]
      exact LinearMap.ext hcomm
    exact isConj_iff.mpr ⟨c, by rw [hcg]; group⟩

private noncomputable def mulXLinear {F : Type u} [Field F] (M : Type*) [AddCommGroup M]
    [Module F M] [Module F[X] M] [IsScalarTower F F[X] M] : M →ₗ[F] M :=
  (LinearMap.lsmul F[X] M (X : F[X])).restrictScalars F

private noncomputable def aevalEquivOfComm {F : Type u} {V W : Type*} [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {φ : V →ₗ[F] V} {ψ : W →ₗ[F] W} (e : V ≃ₗ[F] W) (h : ∀ v, e (φ v) = ψ (e v)) :
    Module.AEval' φ ≃ₗ[F[X]] Module.AEval' ψ :=
  LinearEquiv.ofAEval φ (e.trans (Module.AEval'.of ψ)) fun v ↦ by
    change Module.AEval'.of ψ (e (φ v)) = (X : F[X]) • Module.AEval'.of ψ (e v)
    rw [Module.AEval'.X_smul_of, h v]

private noncomputable def aevalEquivDualOfEquiv {F : Type u} [Field F]
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module F M₁] [Module F[X] M₁] [IsScalarTower F F[X] M₁]
    [AddCommGroup M₂] [Module F M₂] [Module F[X] M₂] [IsScalarTower F F[X] M₂]
    (e : M₁ ≃ₗ[F[X]] M₂) :
    Module.AEval' (mulXLinear (F := F) M₁).dualMap ≃ₗ[F[X]]
      Module.AEval' (mulXLinear (F := F) M₂).dualMap :=
  aevalEquivOfComm (e.restrictScalars F).symm.dualMap fun φ ↦ by
    ext m
    change φ ((X : F[X]) • e.symm m) = φ (e.symm ((X : F[X]) • m))
    rw [← map_smul e.symm]

open scoped DirectSum in
private noncomputable def aevalDualDirectSum {F : Type u} [Field F] {ι : Type*} [Fintype ι]
    (Q : ι → Type*) [∀ i, AddCommGroup (Q i)] [∀ i, Module F (Q i)]
    [∀ i, Module F[X] (Q i)] [∀ i, IsScalarTower F F[X] (Q i)] :
    Module.AEval' (mulXLinear (F := F) (⨁ i : ι, Q i)).dualMap ≃ₗ[F[X]]
      ⨁ i : ι, Module.AEval' (mulXLinear (F := F) (Q i)).dualMap := by
  classical
  let dualToPi : Module.Dual F (⨁ i : ι, Q i) ≃ₗ[F] ∀ i : ι, Module.Dual F (Q i) :=
    { toFun := fun φ i ↦ φ.comp (DirectSum.lof F ι Q i)
      invFun := fun ψ ↦ DirectSum.toModule F ι F ψ
      left_inv := fun φ ↦ DirectSum.linearMap_ext _ fun i ↦ LinearMap.ext fun x ↦ by simp
      right_inv := fun ψ ↦ funext fun i ↦ LinearMap.ext fun x ↦ by simp
      map_add' := fun _ _ ↦ funext fun _ ↦ LinearMap.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ funext fun _ ↦ LinearMap.ext fun _ ↦ rfl }
  let eF : Module.Dual F (⨁ i : ι, Q i) ≃ₗ[F]
      ⨁ i : ι, Module.AEval' (mulXLinear (F := F) (Q i)).dualMap :=
    dualToPi.trans <|
      (LinearEquiv.piCongrRight fun i ↦
          Module.AEval'.of (mulXLinear (F := F) (Q i)).dualMap).trans
        (DirectSum.linearEquivFunOnFintype F ι _).symm
  refine LinearEquiv.ofAEval (mulXLinear (F := F) (⨁ i : ι, Q i)).dualMap eF fun φ ↦ ?_
  ext i
  change Module.AEval'.of (mulXLinear (F := F) (Q i)).dualMap
      (((mulXLinear (F := F) (⨁ j : ι, Q j)).dualMap φ).comp (DirectSum.lof F ι Q i)) =
    ((X : F[X]) • eF φ) i
  rw [DFinsupp.smul_apply]
  change Module.AEval'.of (mulXLinear (F := F) (Q i)).dualMap _ =
    (X : F[X]) • Module.AEval'.of (mulXLinear (F := F) (Q i)).dualMap
      (φ.comp (DirectSum.lof F ι Q i))
  rw [Module.AEval'.X_smul_of]; congr 1; ext x
  change φ ((X : F[X]) • DirectSum.lof F ι Q i x) = φ (DirectSum.lof F ι Q i ((X : F[X]) • x))
  congr 1; exact (map_smul (DirectSum.lof F[X] ι Q i) (X : F[X]) x).symm

private noncomputable def cyclicSelfDual {F : Type u} [Field F] {q : F[X]} (hq : q.Monic) :
    (F[X] ⧸ Ideal.span ({q} : Set F[X])) ≃ₗ[F[X]]
      Module.AEval' (mulXLinear (F := F) (F[X] ⧸ Ideal.span ({q} : Set F[X]))).dualMap := by
  let Q := F[X] ⧸ Ideal.span ({q} : Set F[X])
  by_cases hdeg0 : q.natDegree = 0
  · have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq hdeg0
    have hsubQ : Subsingleton Q := ⟨fun a b ↦ by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective b
      rw [Ideal.Quotient.eq, hq1, Ideal.mem_span_singleton]; exact one_dvd _⟩
    have hsubD : Subsingleton (Module.AEval' (mulXLinear (F := F) Q).dualMap) :=
      (Module.AEval'.of (mulXLinear (F := F) Q).dualMap).symm.injective.subsingleton
    exact LinearEquiv.ofBijective (0 : Q →ₗ[F[X]] _)
      ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  · have hfinQ : FiniteDimensional F Q := by
      let toQ : Polynomial.degreeLT F q.natDegree →ₗ[F] Q :=
        (Ideal.Quotient.mkₐ F (Ideal.span ({q} : Set F[X]))).toLinearMap.comp
          (Polynomial.degreeLT F q.natDegree).subtype
      have hsurj : Function.Surjective toQ := fun a ↦ by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
        have hs : r %ₘ q ∈ Polynomial.degreeLT F q.natDegree := by
          rw [Polynomial.mem_degreeLT, ← Polynomial.degree_eq_natDegree hq.ne_zero]
          exact Polynomial.degree_modByMonic_lt r hq
        refine ⟨⟨r %ₘ q, hs⟩, ?_⟩
        change Ideal.Quotient.mk (Ideal.span ({q} : Set F[X])) (r %ₘ q) =
          Ideal.Quotient.mk (Ideal.span ({q} : Set F[X])) r
        rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
        exact ⟨-(r /ₘ q), by linear_combination Polynomial.modByMonic_add_div r q⟩
      have : FiniteDimensional F (Polynomial.degreeLT F q.natDegree) :=
        (Polynomial.degreeLTEquiv F q.natDegree).symm.finiteDimensional
      exact Module.Finite.of_surjective toQ hsurj
    let topCoeff : F[X] →ₗ[F] F :=
      { toFun := fun r ↦ (r %ₘ q).coeff (q.natDegree - 1)
        map_add' := fun r₁ r₂ ↦ by simp [Polynomial.add_modByMonic]
        map_smul' := fun c r ↦ by
          have hsm : (c • r) %ₘ q = c • (r %ₘ q) := by
            have hdeg : (c • (r %ₘ q)).degree < q.degree :=
              (Polynomial.degree_smul_le c _).trans_lt (Polynomial.degree_modByMonic_lt r hq)
            have hdvd : q ∣ c • r - c • (r %ₘ q) := ⟨c • (r /ₘ q), by
              simp only [Polynomial.smul_eq_C_mul]
              linear_combination -C c * Polynomial.modByMonic_add_div r q⟩
            have h0 := (Polynomial.modByMonic_eq_zero_iff_dvd hq).mpr hdvd
            rwa [Polynomial.sub_modByMonic, (Polynomial.modByMonic_eq_self_iff hq).mpr hdeg,
              sub_eq_zero] at h0
          simp [hsm] }
    have hker : (Ideal.span ({q} : Set F[X])).restrictScalars F ≤ LinearMap.ker topCoeff :=
      fun r hr ↦ by
        change r ∈ Ideal.span ({q} : Set F[X]) at hr; rw [Ideal.mem_span_singleton] at hr
        simp [topCoeff, (Polynomial.modByMonic_eq_zero_iff_dvd hq).mpr hr]
    let lam : Q →ₗ[F] F := Submodule.liftQ ((Ideal.span ({q} : Set F[X])).restrictScalars F)
      topCoeff hker
    let ΦF : Q →ₗ[F] Module.Dual F Q := (LinearMap.llcomp F Q Q F lam).comp (LinearMap.mul F Q)
    have hinj : Function.Injective ΦF := by
      rw [injective_iff_map_eq_zero]
      intro a ha; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a; by_contra hne
      have hr0 : r %ₘ q ≠ 0 := fun h0 ↦ hne <| by
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact (Polynomial.modByMonic_eq_zero_iff_dvd hq).mp h0
      have hlt : (r %ₘ q).natDegree < q.natDegree := by
        have hd := Polynomial.degree_modByMonic_lt r hq
        rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hq.ne_zero] at hd
        exact WithBot.coe_lt_coe.mp hd
      set m := q.natDegree - 1 - (r %ₘ q).natDegree
      have hsum_deg : (r %ₘ q).natDegree + m = q.natDegree - 1 := by omega
      have hprod_deg : ((r %ₘ q) * X ^ m).degree < q.degree := by
        rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hr0, Polynomial.degree_X_pow,
          Polynomial.degree_eq_natDegree hq.ne_zero]
        exact_mod_cast (by omega : (r %ₘ q).natDegree + m < q.natDegree)
      have hmod_prod : (r * X ^ m) %ₘ q = (r %ₘ q) * X ^ m := by
        have hdvd : q ∣ r * X ^ m - (r %ₘ q) * X ^ m := ⟨(r /ₘ q) * X ^ m, by
          linear_combination -(Polynomial.modByMonic_add_div r q) * X ^ m⟩
        have h0 := (Polynomial.modByMonic_eq_zero_iff_dvd hq).mpr hdvd
        rwa [Polynomial.sub_modByMonic, (Polynomial.modByMonic_eq_self_iff hq).mpr hprod_deg,
          sub_eq_zero] at h0
      have hφ0 : ΦF (Ideal.Quotient.mk _ r) (Ideal.Quotient.mk _ (X ^ m)) = 0 := by rw [ha]; rfl
      change ((r * X ^ m) %ₘ q).coeff (q.natDegree - 1) = 0 at hφ0
      rw [hmod_prod, ← hsum_deg, Polynomial.coeff_mul_X_pow] at hφ0
      exact (Polynomial.leadingCoeff_ne_zero.mpr hr0) hφ0
    let eF : Q ≃ₗ[F] Module.Dual F Q :=
      LinearEquiv.ofBijective ΦF
        ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          Subspace.dual_finrank_eq.symm).mp hinj⟩
    let eSelf : Module.AEval' (mulXLinear (F := F) Q) ≃ₗ[F[X]] Q :=
      LinearEquiv.ofAEval (mulXLinear (F := F) Q) (LinearEquiv.refl F Q) fun _ ↦ rfl
    let eToDual : Module.AEval' (mulXLinear (F := F) Q) ≃ₗ[F[X]]
        Module.AEval' (mulXLinear (F := F) Q).dualMap :=
      aevalEquivOfComm eF fun a ↦ LinearMap.ext fun b ↦ by
        change lam (((X : F[X]) • a) * b) = lam (a * ((X : F[X]) • b))
        rw [smul_mul_assoc, mul_smul_comm]
    exact eSelf.symm.trans eToDual

open scoped DirectSum in
/-- Every element $g \in \mathrm{GL}_n(F)$ over any field $F$ is conjugate in
$\mathrm{GL}_n(F)$ to its transpose `glTranspose g`. -/
theorem isConj_glTranspose {F : Type u} [Field F] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) F) : IsConj g (glTranspose g) := by
  classical
  rw [isConj_gl_iff_aevalEquiv]
  let M := Module.AEval' g.val.mulVecLin
  have htor : Module.IsTorsion F[X] M := fun v ↦ by
    refine ⟨⟨g.val.charpoly,
        mem_nonZeroDivisors_of_ne_zero (Matrix.charpoly_monic g.val).ne_zero⟩, ?_⟩
    apply (Module.AEval'.of g.val.mulVecLin).symm.injective
    rw [map_zero]
    change (Module.AEval'.of g.val.mulVecLin).symm (g.val.charpoly • v) = 0
    rw [Module.AEval.of_symm_smul]
    have hlin : Matrix.toLinAlgEquiv'.toAlgHom g.val = g.val.mulVecLin :=
      LinearMap.ext fun _ ↦ rfl
    have halg : aeval g.val.mulVecLin g.val.charpoly =
        Matrix.toLinAlgEquiv' (aeval g.val g.val.charpoly) := by
      rw [← hlin]
      exact Polynomial.aeval_algHom_apply Matrix.toLinAlgEquiv'.toAlgHom g.val g.val.charpoly
    change (aeval g.val.mulVecLin g.val.charpoly) ((Module.AEval'.of _).symm v) = 0
    rw [halg, Matrix.aeval_self_charpoly, map_zero, LinearMap.zero_apply]
  obtain ⟨ι, _, p, hp, e, ⟨ψ⟩⟩ := Module.equiv_directSum_of_isTorsion (R := F[X]) (M := M) htor
  let q : ι → F[X] := fun i ↦ normalize (p i ^ e i)
  have hq : ∀ i : ι, (q i).Monic := fun i ↦
    Polynomial.monic_normalize (pow_ne_zero _ (hp i).ne_zero)
  have hspan : ∀ i : ι, (F[X] ∙ p i ^ e i) = Ideal.span ({q i} : Set F[X]) := fun i ↦
    Ideal.span_singleton_eq_span_singleton.mpr (associated_normalize (p i ^ e i))
  let ψ' : M ≃ₗ[F[X]] ⨁ i : ι, F[X] ⧸ Ideal.span ({q i} : Set F[X]) :=
    ψ.trans (DFinsupp.mapRange.linearEquiv fun i ↦ Submodule.quotEquivOfEq _ _ (hspan i))
  let eSelfDual : (⨁ i : ι, F[X] ⧸ Ideal.span ({q i} : Set F[X])) ≃ₗ[F[X]]
      (⨁ i : ι,
        Module.AEval' (mulXLinear (F := F) (F[X] ⧸ Ideal.span ({q i} : Set F[X]))).dualMap) :=
    DFinsupp.mapRange.linearEquiv fun i ↦ cyclicSelfDual (hq i)
  let eDual : M ≃ₗ[F[X]] Module.AEval' (mulXLinear (F := F) M).dualMap :=
    ((ψ'.trans eSelfDual).trans (aevalDualDirectSum _).symm).trans (aevalEquivDualOfEquiv ψ').symm
  let dotMap : (Fin n → F) →ₗ[F] Module.Dual F (Fin n → F) :=
    { toFun := fun v ↦
        { toFun := fun w ↦ dotProduct v w
          map_add' := fun _ _ ↦ dotProduct_add _ _ _
          map_smul' := fun _ _ ↦ dotProduct_smul _ _ _ }
      map_add' := fun u v ↦ LinearMap.ext fun w ↦ add_dotProduct u v w
      map_smul' := fun c v ↦ LinearMap.ext fun w ↦ by simp [smul_dotProduct] }
  have hdot_inj : Function.Injective dotMap :=
    (injective_iff_map_eq_zero _).mpr fun v hv ↦ funext fun i ↦ by
      simpa [dotMap] using LinearMap.congr_fun hv (Pi.single i (1 : F))
  let eDot : (Fin n → F) ≃ₗ[F] Module.Dual F (Fin n → F) :=
    LinearEquiv.ofBijective dotMap
      ⟨hdot_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        Subspace.dual_finrank_eq.symm).mp hdot_inj⟩
  let eTrans : Module.AEval' (glTranspose g).val.mulVecLin ≃ₗ[F[X]]
      Module.AEval' (mulXLinear (F := F) M).dualMap :=
    aevalEquivOfComm (eDot.trans (Module.AEval'.of g.val.mulVecLin).symm.dualMap) fun v ↦ by
      ext m
      change dotProduct (g.valᵀ *ᵥ v) ((Module.AEval'.of g.val.mulVecLin).symm m) =
        dotProduct v ((Module.AEval'.of g.val.mulVecLin).symm ((X : F[X]) • m))
      rw [Module.AEval'.of_symm_X_smul, Matrix.mulVecLin_apply, Matrix.dotProduct_mulVec,
        Matrix.mulVec_transpose]
  exact ⟨eDual.trans eTrans.symm⟩

/-- Every finite-dimensional character of $\mathrm{GL}_n(F)$ takes equal values on $g$ and its
transpose `glTranspose g`. -/
lemma character_glTranspose {F : Type u} [Field F] {K : Type v} [Field K] {n : ℕ}
    (V : FDRep K (Matrix.GeneralLinearGroup (Fin n) F))
    (g : Matrix.GeneralLinearGroup (Fin n) F) :
    V.character (glTranspose g) = V.character g := by
  have h := TauCeti.ClassFunction.eq_of_isConj (TauCeti.ClassFunction.ofFDRep V)
    (isConj_glTranspose g)
  rwa [TauCeti.ClassFunction.ofFDRep_apply, TauCeti.ClassFunction.ofFDRep_apply, eq_comm] at h

end TransposeConjugacy

/-! ### Parabolic induction multiplicities, PSH laws, and half-identity invariants -/

section ParabolicMultiplicitiesAndInvariants

private lemma isSplitMono_fdRep {K : Type v} {G : Type*} [Field K] [Group G] [Finite G]
    [NeZero (Nat.card G : K)] {X Y : FDRep K G} (f : X ⟶ Y) [Mono f] : IsSplitMono f := by
  let F := forget₂ (FDRep K G) (Rep K G)
  have hF : Mono (F.map f) := inferInstance
  obtain ⟨r, hr⟩ := (F.map f).hom.exists_leftInverse_of_injective
    ((Rep.mono_iff_injective (F.map f)).mp hF)
  refine IsSplitMono.mk' ⟨F.preimage (ConcreteCategory.ofHom r), ?_⟩
  apply F.map_injective
  rw [F.map_comp, F.map_preimage, F.map_id]
  apply Rep.hom_ext
  simpa only [Rep.hom_comp, ConcreteCategory.hom_ofHom, Rep.hom_id] using hr

private lemma isFiniteSemisimpleFDRep (K : Type v) (G : Type*) [Field K]
    [CharZero K] [Group G] [Finite G] : TauCeti.IsFiniteSemisimpleCategory (FDRep K G) := by
  have : NeZero (Nat.card G : K) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let _ : SplitMonoCategory (FDRep K G) := ⟨fun f _ ↦ isSplitMono_fdRep f⟩
  exact TauCeti.IsFiniteSemisimpleCategory.of_faithful (Action.forget (FGModuleCat.{v} K) G)

private lemma finrank_hom_from_eq_sum_of_character_eq {K : Type v} {G : Type*} [Field K]
    [Group G] [Finite G] [CharZero K] {ι : Type*} [Fintype ι] (W : FDRep K G) {X : FDRep K G}
    {Y : ι → FDRep K G} {a : ι → ℕ} (hX : X.character = ∑ i, a i • (Y i).character) :
    Module.finrank K (X ⟶ W) = ∑ i, a i * Module.finrank K (Y i ⟶ W) := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Invertible (Nat.card G : K) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hclass : TauCeti.ClassFunction.ofFDRep X =
      ∑ i, a i • TauCeti.ClassFunction.ofFDRep (Y i) :=
    Subtype.ext <| funext fun g ↦ by simp [hX, TauCeti.ClassFunction.ofFDRep_apply]
  have hpair :=
    congrArg (TauCeti.ClassFunction.characterPairing (TauCeti.ClassFunction.ofFDRep W)) hclass
  simp only [map_sum, map_nsmul, TauCeti.ClassFunction.characterPairing_ofFDRep_eq_finrank,
    nsmul_eq_mul] at hpair
  exact_mod_cast hpair

/-- Parabolic induction multiplicity $m_{\mathrm{GL}}(\omega_1, \omega_2; \psi) = \dim_K
\mathrm{Hom}_{\mathrm{GL}_{a+b}(\mathbb{F}_q)}(R_{a,b}^{a+b}(V_1 \boxtimes V_2), W)$. -/
noncomputable def glMult (Fq : Type u) [Field Fq] [Fintype Fq]
    (K : Type v) [Field K] {a b : ℕ}
    (ω₁ : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin a) Fq)))
    (ω₂ : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin b) Fq)))
    (ψ : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin (a + b)) Fq))) : ℕ :=
  Module.finrank K (glParabolicInd Fq ω₁.repr ω₂.repr ⟶ ψ.repr)

/-- Definitional unfolding of `glMult` as the dimension of the space of equivariant morphisms from
`glParabolicInd` into `ψ.repr`. -/
theorem glMult_def (Fq : Type u) [Field Fq] [Fintype Fq]
    (K : Type v) [Field K] {a b : ℕ}
    (ω₁ : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin a) Fq)))
    (ω₂ : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin b) Fq)))
    (ψ : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin (a + b)) Fq))) :
    glMult Fq K ω₁ ω₂ ψ = Module.finrank K (glParabolicInd Fq ω₁.repr ω₂.repr ⟶ ψ.repr) :=
  rfl

/-- The canonical trivial simple isomorphism class in degree $0$. -/
noncomputable def glUnit (Fq : Type u) [Field Fq] (K : Type v) [Field K] :
    TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin 0) Fq)) :=
  @TauCeti.SimpleClasses.classOf _ _ _
    (𝟙_ (FDRep K (Matrix.GeneralLinearGroup (Fin 0) Fq)))
    (simple_tensorUnit_fdRep K _)

/-- Uniqueness of the simple isomorphism class of $\mathrm{GL}_0(F)$. -/
theorem unique_glZero (Fq : Type u) [Field Fq]
    (K : Type v) [Field K] [CharZero K]
    (ω : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin 0) Fq))) :
    ω = glUnit Fq K := by
  let _ := simple_tensorUnit_fdRep K (Matrix.GeneralLinearGroup (Fin 0) Fq)
  have hsub : Subsingleton (Matrix.GeneralLinearGroup (Fin 0) Fq) :=
    ⟨fun g₁ g₂ ↦ Units.ext (Matrix.ext fun i ↦ Fin.elim0 i)⟩
  let _ : Finite (Matrix.GeneralLinearGroup (Fin 0) Fq) := @Finite.of_subsingleton _ hsub
  have htriv : ∀ g : Matrix.GeneralLinearGroup (Fin 0) Fq, ω.repr.ρ g = 1 :=
    fun g ↦ by rw [Subsingleton.elim g 1, map_one]
  have hinv_top : Representation.invariants ω.repr.ρ = ⊤ :=
    eq_top_iff.mpr fun v _ ↦ by rw [Representation.mem_invariants]; intro g; simp [htriv g]
  have hne : Representation.invariants ω.repr.ρ ≠ ⊥ := by
    rw [hinv_top]
    have := (FDRep.isIrreducible_of_simple ω.repr).nontrivial
    exact top_ne_bot
  have hdim1 : Module.finrank K ω.repr = 1 :=
    (FDRep.isIrreducible_of_simple ω.repr).finrank_eq_one_of_invariants_ne_bot hne
  have hiso : Nonempty (ω.repr ≅ 𝟙_ (FDRep K (Matrix.GeneralLinearGroup (Fin 0) Fq))) := by
    apply FDRep.nonempty_iso_of_character_eq
    funext g
    rw [Subsingleton.elim g 1, FDRep.char_one, hdim1, Nat.cast_one, FDRep.char_tensorUnit,
      Pi.one_apply]
  rw [← TauCeti.SimpleClasses.classOf_repr ω]
  exact (TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mpr hiso

private lemma char_outerTensor {K : Type v} [Field K] {G₁ G₂ : Type*} [Monoid G₁] [Monoid G₂]
    (V₁ : FDRep K G₁) (V₂ : FDRep K G₂) (p : G₁ × G₂) :
    (outerTensor V₁ V₂).character p = V₁.character p.1 * V₂.character p.2 := by
  rw [FDRep.character_of, Representation.char_externalTensor, ← FDRep.character_ρ,
    ← FDRep.character_ρ]

/-- Character formula for Harish-Chandra parabolic induction $R_{a,b}^{a+b}(V_1 \boxtimes V_2)$. -/
lemma character_glParabolicInd (Fq : Type u) [Field Fq] [Fintype Fq]
    {K : Type v} [Field K] [CharZero K] {a b : ℕ}
    [Fintype (Matrix.GeneralLinearGroup (Fin (a + b)) Fq)]
    [DecidablePred (· ∈ glParabolic Fq a b)]
    (V₁ : FDRep K (Matrix.GeneralLinearGroup (Fin a) Fq))
    (V₂ : FDRep K (Matrix.GeneralLinearGroup (Fin b) Fq))
    (g : Matrix.GeneralLinearGroup (Fin (a + b)) Fq) :
    (glParabolicInd Fq V₁ V₂).character g =
      (Nat.card (glParabolic Fq a b) : K)⁻¹ *
        ∑ x : Matrix.GeneralLinearGroup (Fin (a + b)) Fq,
          if h : x⁻¹ * g * x ∈ glParabolic Fq a b then
            V₁.character (glLeviProj Fq a b ⟨x⁻¹ * g * x, h⟩).1 *
              V₂.character (glLeviProj Fq a b ⟨x⁻¹ * g * x, h⟩).2
          else 0 := by
  have hS : IsUnit (Nat.card (glParabolic Fq a b) : K) :=
    Ne.isUnit (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [glParabolicInd_def, TauCeti.character_ind hS]
  congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs with h
  · rw [FDRep.character_actionRes, char_outerTensor]
  · rfl

/-- Character formula for Harish-Chandra parabolic restriction ${}^*R_{a,b}^{a+b}(W)$ as an
average over the upper-right block $X \in M_{a \times b}(\mathbb{F}_q)$. -/
lemma character_glParabolicRes (Fq : Type u) [Field Fq] [Fintype Fq]
    {K : Type v} [Field K] [CharZero K] {a b : ℕ}
    (W : FDRep K (Matrix.GeneralLinearGroup (Fin (a + b)) Fq))
    (uA : Matrix.GeneralLinearGroup (Fin a) Fq)
    (uD : Matrix.GeneralLinearGroup (Fin b) Fq) :
    (glParabolicRes Fq W).character (uA, uD) =
      ((Fintype.card Fq : K) ^ (a * b))⁻¹ *
        ∑ X : Matrix (Fin a) (Fin b) Fq, W.character (upperBlockGL uA X uD) := by
  let P := glParabolic Fq a b
  let U := (glUnipotentRadical Fq a b).subgroupOf P
  let W_P := Subgroup.resFDRep P W
  let _ : Fintype U := Fintype.ofFinite U
  have hcardU : Nat.card U = (Fintype.card Fq) ^ (a * b) := by
    let eU : U ≃ glUnipotentRadical Fq a b :=
      ⟨fun u ↦ ⟨u.val.val, u.property⟩,
       fun u ↦ ⟨⟨u.val, glUnipotentRadical_le_glParabolic Fq a b u.property⟩, u.property⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Nat.card_congr eU, card_glUnipotentRadical]
  have _ : Invertible (Fintype.card U : K) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let ρU : Representation K U W_P := W_P.ρ.comp U.subtype
  let l := glLeviInl Fq a b (uA, uD)
  have hmem : ∀ w : W_P, (W_P.ρ l ∘ₗ Representation.averageMap ρU) w ∈
      Representation.invariants ρU := fun w ↦ by
    rw [Representation.mem_invariants]; intro u
    have hconj : l⁻¹ * u.val * l ∈ U :=
      Subgroup.Normal.conj_mem' inferInstance u.val u.property l
    have hu := (Representation.averageMap_invariant ρU w) ⟨l⁻¹ * u.val * l, hconj⟩
    change W_P.ρ (l⁻¹ * u.val * l) (Representation.averageMap ρU w) =
      Representation.averageMap ρU w at hu
    have hmul : u.val * l = l * (l⁻¹ * u.val * l) := by group
    change W_P.ρ u.val (W_P.ρ l (Representation.averageMap ρU w)) =
      W_P.ρ l (Representation.averageMap ρU w)
    rw [← mul_apply_eq_comp, ← map_mul, hmul, map_mul, mul_apply_eq_comp, hu]
  have hres : (glParabolicRes Fq W).ρ (uA, uD) =
      (W_P.ρ l ∘ₗ Representation.averageMap ρU).restrict (fun w _ ↦ hmem w) := by
    ext ⟨v, hv⟩
    apply Subtype.ext
    change W_P.ρ l v = W_P.ρ l (Representation.averageMap ρU v)
    rw [Representation.averageMap_id ρU v hv]
  have havg : W_P.ρ l ∘ₗ Representation.averageMap ρU =
      (Nat.card U : K)⁻¹ • ∑ u : U, W_P.ρ (l * u.val) := by
    rw [Representation.averageMap_eq_invOf_card_smul_norm, Representation.norm,
      LinearMap.comp_smul, invOf_eq_inv, Fintype.card_eq_nat_card]
    congr 1
    ext w
    simp only [LinearMap.comp_apply, LinearMap.sum_apply]
    rw [map_sum (W_P.ρ l) (fun u : U ↦ ρU u w) Finset.univ]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    change W_P.ρ l (W_P.ρ u.val w) = W_P.ρ (l * u.val) w
    rw [map_mul, mul_apply_eq_comp]
  change LinearMap.trace K (Representation.invariants ρU)
    ((glParabolicRes Fq W).ρ (uA, uD)) = _
  rw [hres, LinearMap.trace_restrict_eq_of_forall_mem (Representation.invariants ρU) _ hmem,
    havg, map_smul, map_sum, smul_eq_mul, hcardU, Nat.cast_pow]
  congr 1
  have hA : uA.val * uA⁻¹.val = 1 := uA.val_inv
  have hA' : uA⁻¹.val * uA.val = 1 := uA.inv_val
  let e : Matrix (Fin a) (Fin b) Fq ≃ U :=
    { toFun := fun X ↦
        let u := glUnipotentEquiv Fq a b (uA⁻¹.val * X)
        ⟨⟨u.val, glUnipotentRadical_le_glParabolic Fq a b u.property⟩, u.property⟩
      invFun := fun u ↦ uA.val * (glUnipotentEquiv Fq a b).symm ⟨u.val.val, u.property⟩
      left_inv := fun X ↦ by
        change uA.val *
          ((glUnipotentEquiv Fq a b).symm (glUnipotentEquiv Fq a b (uA⁻¹.val * X))) = X
        rw [Equiv.symm_apply_apply, ← Matrix.mul_assoc, hA, Matrix.one_mul]
      right_inv := fun u ↦ by
        refine Subtype.ext (Subtype.ext ?_)
        dsimp only
        have h := (glUnipotentEquiv Fq a b).apply_symm_apply ⟨u.val.val, u.property⟩
        have hmul : uA⁻¹.val * (uA.val * (glUnipotentEquiv Fq a b).symm ⟨u.val.val, u.property⟩) =
            (glUnipotentEquiv Fq a b).symm ⟨u.val.val, u.property⟩ := by
          rw [← Matrix.mul_assoc, hA', Matrix.one_mul]
        exact congrArg Subtype.val (congrArg (glUnipotentEquiv Fq a b) hmul |>.trans h) }
  refine (Fintype.sum_equiv e _ _ fun X ↦ ?_).symm
  change W.character (upperBlockGL uA X uD) =
    W.character (upperBlockGL uA 0 uD * upperBlockGL 1 (uA⁻¹.val * X) 1)
  congr 1; symm
  rw [upperBlockGL_mul, mul_one, mul_one, Matrix.zero_mul, add_zero, ← Matrix.mul_assoc, hA,
    Matrix.one_mul]

/-- Decomposition of any representation `X` into irreducibles on the character level over an
algebraically closed field of characteristic zero. -/
lemma character_eq_sum_simpleClasses {K : Type v} {G : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] [Group G] [Finite G] (X : FDRep K G)
    [Fintype (TauCeti.SimpleClasses (FDRep K G))] :
    X.character = ∑ S : TauCeti.SimpleClasses (FDRep K G),
      Module.finrank K (X ⟶ S.repr) • S.repr.character := by
  classical
  let _ : TauCeti.IsFiniteSemisimpleCategory (FDRep K G) := isFiniteSemisimpleFDRep K G
  obtain ⟨ι, _, f, hf, _, ⟨e⟩⟩ := TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples X
  let B : FDRep K G := biproduct f
  let toEnd : (B ⟶ B) →+ (B →ₗ[K] B) :=
    { toFun := fun φ ↦ φ.hom.hom.hom
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have htot : ∑ i : ι, (biproduct.ι f i).hom.hom.hom ∘ₗ (biproduct.π f i).hom.hom.hom =
      LinearMap.id :=
    (map_sum toEnd (fun i : ι ↦ biproduct.π f i ≫ biproduct.ι f i) Finset.univ).symm.trans
      (congrArg toEnd (biproduct.total (f := f)))
  have hbiprod : ∀ g : G, B.character g = ∑ i : ι, (f i).character g := fun g ↦ by
    change LinearMap.trace K B (B.ρ g) = _
    have hρ : B.ρ g =
        ∑ i : ι, ((biproduct.ι f i).hom.hom.hom ∘ₗ (f i).ρ g) ∘ₗ
          (biproduct.π f i).hom.hom.hom := by
      calc B.ρ g
          = B.ρ g ∘ₗ LinearMap.id := (LinearMap.comp_id _).symm
        _ = B.ρ g ∘ₗ
              ∑ i : ι, (biproduct.ι f i).hom.hom.hom ∘ₗ (biproduct.π f i).hom.hom.hom := by
            rw [htot]
        _ = ∑ i : ι, (B.ρ g ∘ₗ (biproduct.ι f i).hom.hom.hom) ∘ₗ
              (biproduct.π f i).hom.hom.hom := by
            ext v; simp [LinearMap.sum_apply]
        _ = ∑ i : ι, ((biproduct.ι f i).hom.hom.hom ∘ₗ (f i).ρ g) ∘ₗ
              (biproduct.π f i).hom.hom.hom := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← FDRep.hom_hom_hom_comm (biproduct.ι f i) g]
    rw [hρ, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.trace_comp_comm', ← LinearMap.comp_assoc]
    have hself : (biproduct.π f i).hom.hom.hom ∘ₗ (biproduct.ι f i).hom.hom.hom = LinearMap.id :=
      congrArg (fun φ ↦ φ.hom.hom.hom) (biproduct.ι_π_self f i)
    rw [hself, LinearMap.id_comp]
    rfl
  funext g
  rw [congrFun (FDRep.char_iso e) g, hbiprod g, Finset.sum_apply,
    ← Finset.sum_fiberwise_of_maps_to (g := fun i : ι ↦
      TauCeti.SimpleClasses.classOf (f i)) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hterm : ∀ i ∈ Finset.univ.filter (fun i : ι ↦ TauCeti.SimpleClasses.classOf (f i) = S),
      (f i).character g = S.repr.character g := fun i hi ↦ by
    have hcls : TauCeti.SimpleClasses.classOf (f i) = S := (Finset.mem_filter.mp hi).2
    rw [← TauCeti.SimpleClasses.classOf_repr S] at hcls
    rcases (TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mp hcls with ⟨iso⟩
    exact congrFun (FDRep.char_iso iso) g
  have hmult : Module.finrank K (X ⟶ S.repr) =
      (Finset.univ.filter (fun i : ι ↦ TauCeti.SimpleClasses.classOf (f i) = S)).card := by
    rw [TauCeti.finrank_homTo_simple_eq_simpleMultiplicities K,
      TauCeti.SimpleClasses.classOf_repr, TauCeti.simpleMultiplicities_apply_eq_card f e S,
      Nat.card_eq_fintype_card]
    exact Fintype.card_subtype _
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Pi.smul_apply, hmult]

/-- Left unit law for `glMult`: inducing with `glUnit Fq K` in degree $0$ gives the Kronecker
delta. -/
theorem glMult_unit_left (Fq : Type u) [Field Fq] [Fintype Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] {b : ℕ}
    [DecidableEq (TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin b) Fq)))]
    (ω ψ : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin b) Fq))) :
    glMult Fq K (glUnit Fq K) ω ((Nat.zero_add b).symm ▸ ψ) = if ω = ψ then 1 else 0 := by
  classical
  let ψ' : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin (0 + b)) Fq)) :=
    (Nat.zero_add b).symm ▸ ψ
  have hchar_unit : ∀ g : Matrix.GeneralLinearGroup (Fin 0) Fq,
      (glUnit Fq K).repr.character g = 1 := fun g ↦ by
    let _ := simple_tensorUnit_fdRep K (Matrix.GeneralLinearGroup (Fin 0) Fq)
    dsimp only [glUnit]
    rw [congrFun (FDRep.char_iso (TauCeti.SimpleClasses.classOfReprIso _)) g,
      FDRep.char_tensorUnit, Pi.one_apply]
  have htop : ∀ x : Matrix.GeneralLinearGroup (Fin (0 + b)) Fq, x ∈ glParabolic Fq 0 b :=
    fun _ _ j ↦ Fin.elim0 j
  have hcard : Nat.card (glParabolic Fq 0 b) =
      Nat.card (Matrix.GeneralLinearGroup (Fin (0 + b)) Fq) :=
    Nat.card_congr ⟨fun x ↦ x.val, fun x ↦ ⟨x, htop x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hproj : ∀ x : Matrix.GeneralLinearGroup (Fin (0 + b)) Fq,
      (glLeviProj Fq 0 b ⟨x, htop x⟩).2 = glCast (Nat.zero_add b) x := fun x ↦
    Units.ext <| by
      ext i j; rw [glLeviProj_snd_coe, glCast_apply_coe]
      have hidx : ∀ k : Fin b, Fin.natAdd 0 k = Fin.cast (Nat.zero_add b).symm k :=
        fun _ ↦ by ext; simp
      rw [hidx i, hidx j]
  let ωRes : FDRep K (Matrix.GeneralLinearGroup (Fin (0 + b)) Fq) :=
    (Action.res (FGModuleCat K) (glCast (Nat.zero_add b)).toMonoidHom).obj ω.repr
  have hchar_ind : (glParabolicInd Fq (glUnit Fq K).repr ω.repr).character = ωRes.character :=
    funext fun g ↦ by
      let _ : Fintype (Matrix.GeneralLinearGroup (Fin (0 + b)) Fq) := Fintype.ofFinite _
      rw [character_glParabolicInd, FDRep.character_actionRes]
      have hterm : ∀ x : Matrix.GeneralLinearGroup (Fin (0 + b)) Fq,
          (if h : x⁻¹ * g * x ∈ glParabolic Fq 0 b then
            (glUnit Fq K).repr.character (glLeviProj Fq 0 b ⟨x⁻¹ * g * x, h⟩).1 *
              ω.repr.character (glLeviProj Fq 0 b ⟨x⁻¹ * g * x, h⟩).2 else 0) =
          ω.repr.character (glCast (Nat.zero_add b) g) := fun x ↦ by
        simp only [htop, ↓reduceDIte, hchar_unit, one_mul, hproj, map_mul, map_inv]
        simpa [mul_assoc] using
          ω.repr.char_conj (glCast (Nat.zero_add b) g) (glCast (Nat.zero_add b) x)⁻¹
      have hne : (Nat.card (Matrix.GeneralLinearGroup (Fin (0 + b)) Fq) : K) ≠ 0 :=
        Nat.cast_ne_zero.mpr Nat.card_pos.ne'
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card, nsmul_eq_mul,
        hcard, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      rfl
  rcases FDRep.nonempty_iso_of_character_eq _ _ hchar_ind with ⟨eInd⟩
  have hhom : glMult Fq K (glUnit Fq K) ω ψ' = Module.finrank K (ωRes ⟶ ψ'.repr) :=
    LinearEquiv.finrank_eq
      { toFun := fun f ↦ eInd.inv ≫ f
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp
        invFun := fun g ↦ eInd.hom ≫ g
        left_inv := fun _ ↦ by simp
        right_inv := fun _ ↦ by simp }
  rw [hhom]
  have hcast : ∀ {m : ℕ} (h0 : m = b)
      (ψ₀ : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin b) Fq))),
      Module.finrank K (((Action.res (FGModuleCat K) (glCast h0).toMonoidHom).obj ω.repr) ⟶
        (h0.symm ▸ ψ₀).repr) = if ω = ψ₀ then 1 else 0 := by
    intro m h0 ψ₀; subst h0
    have hid : (Action.res (FGModuleCat K) (glCast (R := Fq) rfl).toMonoidHom).obj ω.repr =
        ω.repr := by cases ω.repr; rfl
    dsimp only
    rw [hid, FDRep.finrank_hom_simple_simple, ← TauCeti.SimpleClasses.eq_iff_nonempty_iso]
    congr 1
  exact hcast (Nat.zero_add b) ψ

/-- Commutativity of parabolic induction multiplicities:
`glMult ω₁ ω₂ (Nat.add_comm b a ▸ ψ) = glMult ω₂ ω₁ ψ`. -/
theorem glMult_comm (Fq : Type u) [Field Fq] [Fintype Fq]
    (K : Type v) [Field K] [CharZero K] {a b : ℕ}
    (ω₁ : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin a) Fq)))
    (ω₂ : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin b) Fq)))
    (ψ : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin (b + a)) Fq))) :
    glMult Fq K ω₁ ω₂ (Nat.add_comm b a ▸ ψ) = glMult Fq K ω₂ ω₁ ψ := by
  classical
  let _ : Fintype (Matrix.GeneralLinearGroup (Fin (a + b)) Fq) := Fintype.ofFinite _
  let _ : Fintype (Matrix.GeneralLinearGroup (Fin (b + a)) Fq) := Fintype.ofFinite _
  let eSwap : Fin (b + a) ≃ Fin (a + b) :=
    (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin b) (Fin a))).trans finSumFinEquiv
  let Φ : Matrix.GeneralLinearGroup (Fin (b + a)) Fq →
      Matrix.GeneralLinearGroup (Fin (a + b)) Fq := fun x ↦ reindexGL eSwap (glTranspose x)
  have hΦ_bij : Function.Bijective Φ :=
    (reindexGL eSwap).bijective.comp
      ⟨fun _ _ h ↦ by simpa using congrArg glTranspose h,
        fun y ↦ ⟨glTranspose y, glTranspose_glTranspose y⟩⟩
  let Ψ : Matrix.GeneralLinearGroup (Fin (b + a)) Fq →
      Matrix.GeneralLinearGroup (Fin (a + b)) Fq := fun x ↦ (Φ x)⁻¹
  have hΨ_bij : Function.Bijective Ψ := inv_bijective.comp hΦ_bij
  have hΨ_conj : ∀ x y : Matrix.GeneralLinearGroup (Fin (b + a)) Fq,
      (Ψ x)⁻¹ * Φ y * Ψ x = Φ (x⁻¹ * y * x) := fun x y ↦ by
    simp only [Ψ, inv_inv, Φ, ← map_mul, glTranspose_mul, glTranspose_inv, ← mul_assoc]
    rw [← map_inv, ← map_mul]
  have hΦ_mem : ∀ x : Matrix.GeneralLinearGroup (Fin (b + a)) Fq,
      Φ x ∈ glParabolic Fq a b ↔ x ∈ glParabolic Fq b a := fun x ↦ by
    simp only [mem_glParabolic_iff, Φ, reindexGL_apply_coe, Matrix.reindex_apply,
      Matrix.submatrix_apply, glTranspose_coe, Matrix.transpose_apply]
    exact ⟨fun h i j ↦ by simpa [eSwap] using h j i, fun h j i ↦ by simpa [eSwap] using h i j⟩
  have hΦ_proj : ∀ (x : Matrix.GeneralLinearGroup (Fin (b + a)) Fq) (hx : x ∈ glParabolic Fq b a),
      glLeviProj Fq a b ⟨Φ x, (hΦ_mem x).mpr hx⟩ =
        (glTranspose (glLeviProj Fq b a ⟨x, hx⟩).2,
         glTranspose (glLeviProj Fq b a ⟨x, hx⟩).1) := fun x hx ↦
    Prod.ext
      (Units.ext <| by ext i j; simp [Φ, eSwap, Matrix.reindex_apply, Matrix.transpose_apply])
      (Units.ext <| by ext i j; simp [Φ, eSwap, Matrix.reindex_apply, Matrix.transpose_apply])
  let σ : Equiv.Perm (Fin (a + b)) := (finCongr (Nat.add_comm b a).symm).trans eSwap
  have hΦ_eq_conj : ∀ g : Matrix.GeneralLinearGroup (Fin (b + a)) Fq,
      Φ g = glPerm Fq σ * glTranspose (glCast (Nat.add_comm b a) g) * (glPerm Fq σ)⁻¹ :=
    fun g ↦ by
      apply Units.ext; rw [glPerm_conj_coe]; ext i j
      simp only [Φ, reindexGL_apply_coe, Matrix.reindex_apply, Matrix.submatrix_apply,
        glTranspose_coe, Matrix.transpose_apply, glCast_apply_coe, σ]; rfl
  have hcard : Nat.card (glParabolic Fq a b) = Nat.card (glParabolic Fq b a) := by
    rw [card_glParabolic, card_glParabolic, mul_comm b a]; ring
  have hchar : ∀ g : Matrix.GeneralLinearGroup (Fin (b + a)) Fq,
      (glParabolicInd Fq ω₁.repr ω₂.repr).character (glCast (Nat.add_comm b a) g) =
        (glParabolicInd Fq ω₂.repr ω₁.repr).character g := fun g ↦ by
    rw [show (glParabolicInd Fq ω₁.repr ω₂.repr).character (glCast (Nat.add_comm b a) g) =
        (glParabolicInd Fq ω₁.repr ω₂.repr).character (Φ g) by
      rw [hΦ_eq_conj g, FDRep.char_conj, character_glTranspose],
      character_glParabolicInd, character_glParabolicInd, hcard]
    congr 1; refine (Fintype.sum_bijective Ψ hΨ_bij _ _ fun x ↦ ?_).symm
    simp only [hΨ_conj]
    by_cases hx : x⁻¹ * g * x ∈ glParabolic Fq b a
    · simp only [hx, (hΦ_mem _).mpr hx, ↓reduceDIte, hΦ_proj _ hx, character_glTranspose, mul_comm]
    · simp only [hx, show Φ (x⁻¹ * g * x) ∉ glParabolic Fq a b from fun h ↦ hx ((hΦ_mem _).mp h),
        ↓reduceDIte]
  let _ : Invertible (Nat.card (Matrix.GeneralLinearGroup (Fin (a + b)) Fq) : K) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let _ : Invertible (Nat.card (Matrix.GeneralLinearGroup (Fin (b + a)) Fq) : K) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  apply Nat.cast_injective (R := K)
  rw [glMult_def, glMult_def, ← FDRep.scalar_product_char_eq_finrank_equivariant,
    ← FDRep.scalar_product_char_eq_finrank_equivariant,
    Nat.card_congr (glCast (R := Fq) (Nat.add_comm b a)).toEquiv]
  congr 1
  have hcast_char : ∀ {m : ℕ} (hab : b + a = m)
      (ψ₀ : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin (b + a)) Fq)))
      (y : Matrix.GeneralLinearGroup (Fin (b + a)) Fq),
      (hab ▸ ψ₀).repr.character (glCast hab y) = ψ₀.repr.character y := by
    intro m hab ψ₀ y; subst hab; rfl
  refine (Fintype.sum_equiv (glCast (R := Fq) (Nat.add_comm b a)).toEquiv _ _ fun y ↦ ?_).symm
  change ψ.repr.character y * (glParabolicInd Fq ω₂.repr ω₁.repr).character y⁻¹ =
    (Nat.add_comm b a ▸ ψ).repr.character (glCast (Nat.add_comm b a) y) *
      (glParabolicInd Fq ω₁.repr ω₂.repr).character ((glCast (Nat.add_comm b a) y)⁻¹)
  rw [hcast_char (Nat.add_comm b a) ψ y, ← map_inv, hchar y⁻¹]

/-- Frobenius averaging formula for pairing a class function $\varphi$ on
$\mathrm{GL}_{m+n}(\mathbb{F}_q)$ against the character of $R_{m,n}^{m+n}(A \boxtimes B)$. -/
lemma characterPairing_glParabolicInd (Fq : Type u) [Field Fq] [Fintype Fq]
    {K : Type v} [Field K] [CharZero K] {m n : ℕ}
    [Fintype (Matrix.GeneralLinearGroup (Fin m) Fq)]
    [Fintype (Matrix.GeneralLinearGroup (Fin n) Fq)]
    [Fintype (Matrix.GeneralLinearGroup (Fin (m + n)) Fq)]
    (A : FDRep K (Matrix.GeneralLinearGroup (Fin m) Fq))
    (B : FDRep K (Matrix.GeneralLinearGroup (Fin n) Fq))
    (φ : Matrix.GeneralLinearGroup (Fin (m + n)) Fq → K)
    (hφ : ∀ g h : Matrix.GeneralLinearGroup (Fin (m + n)) Fq, φ (h * g * h⁻¹) = φ g) :
    (Nat.card (Matrix.GeneralLinearGroup (Fin (m + n)) Fq) : K)⁻¹ *
      ∑ g : Matrix.GeneralLinearGroup (Fin (m + n)) Fq,
        φ g * (glParabolicInd Fq A B).character g⁻¹ =
    (Nat.card (Matrix.GeneralLinearGroup (Fin m) Fq) : K)⁻¹ *
      (Nat.card (Matrix.GeneralLinearGroup (Fin n) Fq) : K)⁻¹ *
      ((Fintype.card Fq : K) ^ (m * n))⁻¹ *
      ∑ uA : Matrix.GeneralLinearGroup (Fin m) Fq,
        ∑ uD : Matrix.GeneralLinearGroup (Fin n) Fq,
          (∑ X : Matrix (Fin m) (Fin n) Fq, φ (upperBlockGL uA X uD)) *
            A.character uA⁻¹ * B.character uD⁻¹ := by
  classical
  have hm : IsUnit (Nat.card (Matrix.GeneralLinearGroup (Fin (m + n)) Fq) : K) :=
    Ne.isUnit (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let cfφ : TauCeti.ClassFunction K (Matrix.GeneralLinearGroup (Fin (m + n)) Fq) :=
    ⟨φ, TauCeti.ClassFunction.mem_iff.mpr hφ⟩
  let infAB : FDRep K (glParabolic Fq m n) :=
    (Action.res (FGModuleCat K) (glLeviProj Fq m n)).obj (outerTensor A B)
  let cfL := TauCeti.ClassFunction.ofFDRep infAB
  have hfrob := TauCeti.frobenius_reciprocity_classFunction hm cfL cfφ
  have hcoeL : cfL.val = infAB.character :=
    funext fun s ↦ TauCeti.ClassFunction.ofFDRep_apply _ s
  rw [hcoeL, Subgroup.indClassFun_ofFDRep_character] at hfrob
  have hinv_sum : ∑ g : Matrix.GeneralLinearGroup (Fin (m + n)) Fq,
        φ g * (glParabolicInd Fq A B).character g⁻¹ =
      ∑ g : Matrix.GeneralLinearGroup (Fin (m + n)) Fq,
        (TauCeti.indFDRep infAB).character g * cfφ.val g⁻¹ :=
    Fintype.sum_equiv (Equiv.inv _) _ _ fun g ↦ by
      simp only [Equiv.inv_apply, inv_inv, glParabolicInd_def]
      exact mul_comm _ _
  rw [hinv_sum, hfrob]
  have hinv_sub : ∑ s : glParabolic Fq m n,
        infAB.character s * cfφ.val (s : Matrix.GeneralLinearGroup (Fin (m + n)) Fq)⁻¹ =
      ∑ s : glParabolic Fq m n,
        φ s.val * (A.character (glLeviProj Fq m n s).1⁻¹ *
          B.character (glLeviProj Fq m n s).2⁻¹) :=
    Fintype.sum_equiv (Equiv.inv (glParabolic Fq m n))
      (fun s : glParabolic Fq m n ↦
        infAB.character s * cfφ.val (s : Matrix.GeneralLinearGroup (Fin (m + n)) Fq)⁻¹)
      (fun s : glParabolic Fq m n ↦
        φ s.val * (A.character (glLeviProj Fq m n s).1⁻¹ *
          B.character (glLeviProj Fq m n s).2⁻¹))
      fun s ↦ by
        dsimp only [infAB, cfφ]
        simp only [Equiv.inv_apply, Subgroup.coe_inv, map_inv, Prod.fst_inv, Prod.snd_inv,
          inv_inv, FDRep.character_actionRes, char_outerTensor]
        exact mul_comm _ _
  rw [hinv_sub, card_glParabolic, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, mul_inv, mul_inv,
    ← Fintype.sum_equiv (glLeviUnipotentEquiv Fq m n) _ _ fun _ ↦ rfl, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  rw [show ((Fintype.card Fq : K) ^ (m * n))⁻¹ *
      (Nat.card (Matrix.GeneralLinearGroup (Fin m) Fq) : K)⁻¹ *
      (Nat.card (Matrix.GeneralLinearGroup (Fin n) Fq) : K)⁻¹ =
    (Nat.card (Matrix.GeneralLinearGroup (Fin m) Fq) : K)⁻¹ *
      (Nat.card (Matrix.GeneralLinearGroup (Fin n) Fq) : K)⁻¹ *
      ((Fintype.card Fq : K) ^ (m * n))⁻¹ by ring]
  congr 1; refine Finset.sum_congr rfl fun uA _ ↦ Finset.sum_congr rfl fun uD _ ↦ ?_
  have hproj : ∀ u : glUnipotentRadical Fq m n,
      glLeviProj Fq m n (glLeviUnipotentEquiv Fq m n ((uA, uD), u)) = (uA, uD) := fun u ↦
    congrArg Prod.fst ((glLeviUnipotentEquiv Fq m n).left_inv ((uA, uD), u))
  simp only [hproj, ← Finset.sum_mul, ← mul_assoc]
  congr 2
  have hA : uA.val * uA⁻¹.val = 1 := uA.val_inv
  have hA' : uA⁻¹.val * uA.val = 1 := uA.inv_val
  let eU : Matrix (Fin m) (Fin n) Fq ≃ glUnipotentRadical Fq m n :=
    ⟨fun X ↦ glUnipotentEquiv Fq m n (uA⁻¹.val * X),
     fun u ↦ uA.val * (glUnipotentEquiv Fq m n).symm u,
     fun X ↦ by dsimp only; rw [Equiv.symm_apply_apply, ← Matrix.mul_assoc, hA, Matrix.one_mul],
     fun u ↦ by dsimp only; rw [← Matrix.mul_assoc, hA', Matrix.one_mul, Equiv.apply_symm_apply]⟩
  refine (Fintype.sum_equiv eU _ _ fun X ↦ ?_).symm
  change φ (upperBlockGL uA X uD) = φ (upperBlockGL uA 0 uD * upperBlockGL 1 (uA⁻¹.val * X) 1)
  congr 1; symm; rw [upperBlockGL_mul, mul_one, mul_one, Matrix.zero_mul, add_zero,
    ← Matrix.mul_assoc, hA, Matrix.one_mul]

private lemma glCast_upperBlockGL_assoc {R : Type u} [CommRing R] {a b c : ℕ}
    (x₁ : Matrix.GeneralLinearGroup (Fin a) R) (x₂ : Matrix.GeneralLinearGroup (Fin b) R)
    (x₃ : Matrix.GeneralLinearGroup (Fin c) R)
    (A : Matrix (Fin a) (Fin b) R) (B : Matrix (Fin a) (Fin c) R)
    (C : Matrix (Fin b) (Fin c) R) :
    glCast (Nat.add_assoc a b c)
      (upperBlockGL (upperBlockGL x₁ A x₂)
        (Matrix.of fun i j ↦ (finSumFinEquiv.symm i).elim (fun i₁ ↦ B i₁ j) (fun i₂ ↦ C i₂ j))
        x₃) =
    upperBlockGL x₁
      (Matrix.of fun i j ↦ (finSumFinEquiv.symm j).elim (fun j₁ ↦ A i j₁) (fun j₂ ↦ B i j₂))
      (upperBlockGL x₂ C x₃) := by
  have h1 : ∀ i₁ : Fin a, Fin.cast (Nat.add_assoc a b c).symm (Fin.castAdd (b + c) i₁) =
      Fin.castAdd c (Fin.castAdd b i₁) := fun _ ↦ by ext; simp
  have h2 : ∀ i₂ : Fin b, Fin.cast (Nat.add_assoc a b c).symm (Fin.natAdd a (Fin.castAdd c i₂)) =
      Fin.castAdd c (Fin.natAdd a i₂) := fun _ ↦ by ext; simp
  have h3 : ∀ i₃ : Fin c, Fin.cast (Nat.add_assoc a b c).symm (Fin.natAdd a (Fin.natAdd b i₃)) =
      Fin.natAdd (a + b) i₃ := fun _ ↦ by ext; simp [Nat.add_assoc]
  apply Units.ext; ext i j; rw [glCast_apply_coe]
  obtain ⟨i₁ | i₂₃, rfl⟩ := finSumFinEquiv.surjective i <;>
    obtain ⟨j₁ | j₂₃, rfl⟩ := finSumFinEquiv.surjective j
  · simp [h1]
  · obtain ⟨j₂ | j₃, rfl⟩ := finSumFinEquiv.surjective j₂₃ <;> simp [h1, h2, h3]
  · obtain ⟨i₂ | i₃, rfl⟩ := finSumFinEquiv.surjective i₂₃ <;> simp [h1, h2, h3]
  · obtain ⟨i₂ | i₃, rfl⟩ := finSumFinEquiv.surjective i₂₃ <;>
      obtain ⟨j₂ | j₃, rfl⟩ := finSumFinEquiv.surjective j₂₃ <;> simp [h2, h3]

/-- Associativity sum identity for parabolic induction multiplicities `glMult`. -/
theorem glMult_assoc (Fq : Type u) [Field Fq] [Fintype Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] {a b c : ℕ}
    [Fintype (TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin (a + b)) Fq)))]
    [Fintype (TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin (b + c)) Fq)))]
    (ω₁ : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin a) Fq)))
    (ω₂ : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin b) Fq)))
    (ω₃ : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin c) Fq)))
    (ψ : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin (a + (b + c))) Fq))) :
    ∑ τ : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin (a + b)) Fq)),
        glMult Fq K ω₁ ω₂ τ * glMult Fq K τ ω₃ ((Nat.add_assoc a b c).symm ▸ ψ) =
      ∑ τ : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin (b + c)) Fq)),
        glMult Fq K ω₂ ω₃ τ * glMult Fq K ω₁ τ ψ := by
  let I₁₂ := glParabolicInd Fq ω₁.repr ω₂.repr
  let I₂₃ := glParabolicInd Fq ω₂.repr ω₃.repr
  let ψL : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin ((a + b) + c)) Fq)) :=
    (Nat.add_assoc a b c).symm ▸ ψ
  have hexpL : Module.finrank K (glParabolicInd Fq I₁₂ ω₃.repr ⟶ ψL.repr) =
      ∑ τ : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin (a + b)) Fq)),
        glMult Fq K ω₁ ω₂ τ * glMult Fq K τ ω₃ ψL := by
    rw [finrank_hom_glParabolicInd]
    have hch : (outerTensor I₁₂ ω₃.repr).character =
        ∑ τ : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin (a + b)) Fq)),
          glMult Fq K ω₁ ω₂ τ • (outerTensor τ.repr ω₃.repr).character := funext fun p ↦ by
      simp only [char_outerTensor, character_eq_sum_simpleClasses I₁₂, Finset.sum_apply,
        Pi.smul_apply, Finset.sum_mul, glMult_def]
      exact Finset.sum_congr rfl fun τ _ ↦ by simp only [nsmul_eq_mul]; ring
    simpa only [finrank_hom_glParabolicInd, glMult_def] using
      finrank_hom_from_eq_sum_of_character_eq (glParabolicRes Fq ψL.repr) hch
  have hexpR : Module.finrank K (glParabolicInd Fq ω₁.repr I₂₃ ⟶ ψ.repr) =
      ∑ τ : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin (b + c)) Fq)),
        glMult Fq K ω₂ ω₃ τ * glMult Fq K ω₁ τ ψ := by
    rw [finrank_hom_glParabolicInd]
    have hch : (outerTensor ω₁.repr I₂₃).character =
        ∑ τ : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin (b + c)) Fq)),
          glMult Fq K ω₂ ω₃ τ • (outerTensor ω₁.repr τ.repr).character := funext fun p ↦ by
      simp only [char_outerTensor, character_eq_sum_simpleClasses I₂₃, Finset.sum_apply,
        Pi.smul_apply, Finset.mul_sum, glMult_def]
      exact Finset.sum_congr rfl fun τ _ ↦ by simp only [nsmul_eq_mul]; ring
    simpa only [finrank_hom_glParabolicInd, glMult_def] using
      finrank_hom_from_eq_sum_of_character_eq (glParabolicRes Fq ψ.repr) hch
  rw [← hexpL, ← hexpR]
  apply Nat.cast_injective (R := K)
  let _ : Fintype (Matrix.GeneralLinearGroup (Fin a) Fq) := Fintype.ofFinite _
  let _ : Fintype (Matrix.GeneralLinearGroup (Fin b) Fq) := Fintype.ofFinite _
  let _ : Fintype (Matrix.GeneralLinearGroup (Fin c) Fq) := Fintype.ofFinite _
  let _ : Fintype (Matrix.GeneralLinearGroup (Fin (a + b)) Fq) := Fintype.ofFinite _
  let _ : Fintype (Matrix.GeneralLinearGroup (Fin (b + c)) Fq) := Fintype.ofFinite _
  let _ : Invertible (Nat.card (Matrix.GeneralLinearGroup (Fin (a + b)) Fq ×
      Matrix.GeneralLinearGroup (Fin c) Fq) : K) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let _ : Invertible (Nat.card (Matrix.GeneralLinearGroup (Fin a) Fq ×
      Matrix.GeneralLinearGroup (Fin (b + c)) Fq) : K) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [finrank_hom_glParabolicInd, finrank_hom_glParabolicInd,
    ← FDRep.scalar_product_char_eq_finrank_equivariant,
    ← FDRep.scalar_product_char_eq_finrank_equivariant]
  have hcast_ψ : ∀ x : Matrix.GeneralLinearGroup (Fin ((a + b) + c)) Fq,
      ψL.repr.character x = ψ.repr.character (glCast (Nat.add_assoc a b c) x) := by
    have hc : ∀ {m : ℕ} (habc : a + (b + c) = m)
        (ψ₀ : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin (a + (b + c))) Fq)))
        (x : Matrix.GeneralLinearGroup (Fin m) Fq),
        (habc ▸ ψ₀).repr.character x = ψ₀.repr.character (glCast habc.symm x) := by
      intro m habc ψ₀ x; subst habc; rfl
    exact hc (Nat.add_assoc a b c).symm ψ
  have hLHS :
      (Nat.card (Matrix.GeneralLinearGroup (Fin (a + b)) Fq ×
          Matrix.GeneralLinearGroup (Fin c) Fq) : K)⁻¹ *
        ∑ p : Matrix.GeneralLinearGroup (Fin (a + b)) Fq × Matrix.GeneralLinearGroup (Fin c) Fq,
          (glParabolicRes Fq ψL.repr).character p * (outerTensor I₁₂ ω₃.repr).character p⁻¹ =
      ((Nat.card (Matrix.GeneralLinearGroup (Fin a) Fq) : K) *
          Nat.card (Matrix.GeneralLinearGroup (Fin b) Fq) *
          Nat.card (Matrix.GeneralLinearGroup (Fin c) Fq))⁻¹ *
        ((Fintype.card Fq : K) ^ (a * b + (a + b) * c))⁻¹ *
        ∑ x₁ : Matrix.GeneralLinearGroup (Fin a) Fq,
          ∑ x₂ : Matrix.GeneralLinearGroup (Fin b) Fq,
            ∑ x₃ : Matrix.GeneralLinearGroup (Fin c) Fq,
              (∑ A : Matrix (Fin a) (Fin b) Fq, ∑ M : Matrix (Fin (a + b)) (Fin c) Fq,
                ψL.repr.character (upperBlockGL (upperBlockGL x₁ A x₂) M x₃)) *
                ω₁.repr.character x₁⁻¹ * ω₂.repr.character x₂⁻¹ * ω₃.repr.character x₃⁻¹ := by
    rw [Nat.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type, Finset.sum_comm,
      mul_comm ((Nat.card (Matrix.GeneralLinearGroup (Fin (a + b)) Fq) : K)⁻¹), mul_assoc,
      Finset.mul_sum]
    have hsl : ∀ x₃ : Matrix.GeneralLinearGroup (Fin c) Fq,
        (Nat.card (Matrix.GeneralLinearGroup (Fin (a + b)) Fq) : K)⁻¹ *
          ∑ y : Matrix.GeneralLinearGroup (Fin (a + b)) Fq,
            (glParabolicRes Fq ψL.repr).character (y, x₃) *
              (outerTensor I₁₂ ω₃.repr).character (y, x₃)⁻¹ =
        ω₃.repr.character x₃⁻¹ *
          ((Nat.card (Matrix.GeneralLinearGroup (Fin a) Fq) : K)⁻¹ *
            (Nat.card (Matrix.GeneralLinearGroup (Fin b) Fq) : K)⁻¹ *
            ((Fintype.card Fq : K) ^ (a * b))⁻¹ *
            ∑ x₁ : Matrix.GeneralLinearGroup (Fin a) Fq,
              ∑ x₂ : Matrix.GeneralLinearGroup (Fin b) Fq,
                (∑ A : Matrix (Fin a) (Fin b) Fq,
                  (glParabolicRes Fq ψL.repr).character (upperBlockGL x₁ A x₂, x₃)) *
                  ω₁.repr.character x₁⁻¹ * ω₂.repr.character x₂⁻¹) := fun x₃ ↦ by
      rw [← characterPairing_glParabolicInd Fq ω₁.repr ω₂.repr
          (fun y ↦ (glParabolicRes Fq ψL.repr).character (y, x₃))
          (fun y k ↦ by simpa using (glParabolicRes Fq ψL.repr).char_conj (y, x₃) (k, 1)),
        ← mul_assoc, mul_comm (ω₃.repr.character x₃⁻¹), mul_assoc]
      congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Prod.inv_mk, char_outerTensor]; ring
    simp_rw [hsl, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₂ _ ↦ Finset.sum_congr rfl fun x₃ _ ↦ ?_
    simp only [character_glParabolicRes, ← Finset.mul_sum, pow_add, mul_inv]
    ring
  have hRHS :
      (Nat.card (Matrix.GeneralLinearGroup (Fin a) Fq ×
          Matrix.GeneralLinearGroup (Fin (b + c)) Fq) : K)⁻¹ *
        ∑ p : Matrix.GeneralLinearGroup (Fin a) Fq × Matrix.GeneralLinearGroup (Fin (b + c)) Fq,
          (glParabolicRes Fq ψ.repr).character p * (outerTensor ω₁.repr I₂₃).character p⁻¹ =
      ((Nat.card (Matrix.GeneralLinearGroup (Fin a) Fq) : K) *
          Nat.card (Matrix.GeneralLinearGroup (Fin b) Fq) *
          Nat.card (Matrix.GeneralLinearGroup (Fin c) Fq))⁻¹ *
        ((Fintype.card Fq : K) ^ (b * c + a * (b + c)))⁻¹ *
        ∑ x₁ : Matrix.GeneralLinearGroup (Fin a) Fq,
          ∑ x₂ : Matrix.GeneralLinearGroup (Fin b) Fq,
            ∑ x₃ : Matrix.GeneralLinearGroup (Fin c) Fq,
              (∑ C : Matrix (Fin b) (Fin c) Fq, ∑ N : Matrix (Fin a) (Fin (b + c)) Fq,
                ψ.repr.character (upperBlockGL x₁ N (upperBlockGL x₂ C x₃))) *
                ω₁.repr.character x₁⁻¹ * ω₂.repr.character x₂⁻¹ * ω₃.repr.character x₃⁻¹ := by
    rw [Nat.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type, mul_assoc, Finset.mul_sum]
    have hsl : ∀ x₁ : Matrix.GeneralLinearGroup (Fin a) Fq,
        (Nat.card (Matrix.GeneralLinearGroup (Fin (b + c)) Fq) : K)⁻¹ *
          ∑ z : Matrix.GeneralLinearGroup (Fin (b + c)) Fq,
            (glParabolicRes Fq ψ.repr).character (x₁, z) *
              (outerTensor ω₁.repr I₂₃).character (x₁, z)⁻¹ =
        ω₁.repr.character x₁⁻¹ *
          ((Nat.card (Matrix.GeneralLinearGroup (Fin b) Fq) : K)⁻¹ *
            (Nat.card (Matrix.GeneralLinearGroup (Fin c) Fq) : K)⁻¹ *
            ((Fintype.card Fq : K) ^ (b * c))⁻¹ *
            ∑ x₂ : Matrix.GeneralLinearGroup (Fin b) Fq,
              ∑ x₃ : Matrix.GeneralLinearGroup (Fin c) Fq,
                (∑ C : Matrix (Fin b) (Fin c) Fq,
                  (glParabolicRes Fq ψ.repr).character (x₁, upperBlockGL x₂ C x₃)) *
                  ω₂.repr.character x₂⁻¹ * ω₃.repr.character x₃⁻¹) := fun x₁ ↦ by
      rw [← characterPairing_glParabolicInd Fq ω₂.repr ω₃.repr
          (fun z ↦ (glParabolicRes Fq ψ.repr).character (x₁, z))
          (fun z k ↦ by simpa using (glParabolicRes Fq ψ.repr).char_conj (x₁, z) (1, k)),
        ← mul_assoc, mul_comm (ω₁.repr.character x₁⁻¹), mul_assoc]
      congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Prod.inv_mk, char_outerTensor]; ring
    simp_rw [hsl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦
      Finset.sum_congr rfl fun x₃ _ ↦ ?_
    simp only [character_glParabolicRes, ← Finset.mul_sum, pow_add, mul_inv]
    ring
  rw [hLHS, hRHS, show a * b + (a + b) * c = b * c + a * (b + c) by ring]
  congr 1; refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦
    Finset.sum_congr rfl fun x₃ _ ↦ ?_
  congr 3
  let eL : Matrix (Fin a) (Fin b) Fq × (Matrix (Fin a) (Fin c) Fq × Matrix (Fin b) (Fin c) Fq) ≃
      Matrix (Fin a) (Fin b) Fq × Matrix (Fin (a + b)) (Fin c) Fq :=
    ⟨fun ⟨A, B, C⟩ ↦ (A, Matrix.of fun i j ↦
        (finSumFinEquiv.symm i).elim (fun i₁ ↦ B i₁ j) (fun i₂ ↦ C i₂ j)),
     fun ⟨A, M⟩ ↦ (A, M.submatrix (Fin.castAdd b) id, M.submatrix (Fin.natAdd a) id),
     fun ⟨_, _, _⟩ ↦ Prod.ext rfl (Prod.ext (by ext i j; simp) (by ext i j; simp)),
     fun ⟨_, M⟩ ↦ Prod.ext rfl <| by
       ext i j; obtain ⟨i' | i', rfl⟩ := finSumFinEquiv.surjective i <;> simp⟩
  let eR : Matrix (Fin a) (Fin b) Fq × (Matrix (Fin a) (Fin c) Fq × Matrix (Fin b) (Fin c) Fq) ≃
      Matrix (Fin b) (Fin c) Fq × Matrix (Fin a) (Fin (b + c)) Fq :=
    ⟨fun ⟨A, B, C⟩ ↦ (C, Matrix.of fun i j ↦
        (finSumFinEquiv.symm j).elim (fun j₁ ↦ A i j₁) (fun j₂ ↦ B i j₂)),
     fun ⟨C, N⟩ ↦ (N.submatrix id (Fin.castAdd c), N.submatrix id (Fin.natAdd b), C),
     fun ⟨_, _, _⟩ ↦ Prod.ext (by ext i j; simp) (Prod.ext (by ext i j; simp) rfl),
     fun ⟨_, N⟩ ↦ Prod.ext rfl <| by
       ext i j; obtain ⟨j' | j', rfl⟩ := finSumFinEquiv.surjective j <;> simp⟩
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type',
    ← Fintype.sum_equiv eL _ _ fun _ ↦ rfl, ← Fintype.sum_equiv eR _ _ fun _ ↦ rfl]
  exact Finset.sum_congr rfl fun ⟨A, B, C⟩ _ ↦ by
    dsimp only [eL, eR, Equiv.coe_fn_mk]
    rw [hcast_ψ, glCast_upperBlockGL_assoc]

/-- **Half-identity invariant dimension formula**: for $0 \le k \le m$ and any finite-dimensional
representation $V$ of $\mathrm{GL}_m(\mathbb{F}_q)$, the invariant subspace under
$P_{k, m-k}^{\mathrm{left}}$ has dimension
$\sum_{[W] \in \mathrm{Irr}_K(\mathrm{GL}_{m-k}(\mathbb{F}_q))} (\dim_K W) \cdot
\dim_K \mathrm{Hom}(R_{k, m-k}^m(\mathbf{1}_k \boxtimes W), V)$. -/
theorem finrank_invariants_glLeftParabolic (Fq : Type u) [Field Fq] [Fintype Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] {k m : ℕ} (hk : k ≤ m)
    [Fintype (TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin (m - k)) Fq)))]
    (V : FDRep K (Matrix.GeneralLinearGroup (Fin m) Fq)) :
    Module.finrank K
        (Representation.invariants
          (V.ρ.comp ((glLeftParabolic Fq k (m - k)).map
            (glCast (Nat.add_sub_of_le hk)).toMonoidHom).subtype)) =
      ∑ W : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin (m - k)) Fq)),
        Module.finrank K W.repr *
          Module.finrank K
            (glParabolicInd Fq (𝟙_ (FDRep K (Matrix.GeneralLinearGroup (Fin k) Fq))) W.repr ⟶
              (Action.res (FGModuleCat K) (glCast (Nat.add_sub_of_le hk)).toMonoidHom).obj V) := by
  classical
  let _ : Fintype (TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin k) Fq))) :=
    @Fintype.ofFinite _ (finite_simpleClasses_fdRep K _)
  let _ : Fintype (TauCeti.SimpleClasses (FDRep K
      (Matrix.GeneralLinearGroup (Fin k) Fq × Matrix.GeneralLinearGroup (Fin (m - k)) Fq))) :=
    @Fintype.ofFinite _ (finite_simpleClasses_fdRep K _)
  set hkm : k + (m - k) = m := Nat.add_sub_of_le hk
  let V' : FDRep K (Matrix.GeneralLinearGroup (Fin (k + (m - k))) Fq) :=
    (Action.res (FGModuleCat K) (glCast hkm).toMonoidHom).obj V
  have hinv_cast :
      Module.finrank K
        (Representation.invariants
          (V.ρ.comp ((glLeftParabolic Fq k (m - k)).map (glCast hkm).toMonoidHom).subtype)) =
      Module.finrank K
        (Representation.invariants (V'.ρ.comp (glLeftParabolic Fq k (m - k)).subtype)) := by
    let φ : glLeftParabolic Fq k (m - k) →*
        (glLeftParabolic Fq k (m - k)).map (glCast hkm).toMonoidHom :=
      { toFun := fun g ↦ ⟨glCast hkm g.val, g.val, g.property, rfl⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun x y ↦ Subtype.ext (map_mul _ x.val y.val) }
    have hsurj : Function.Surjective φ := fun ⟨_, g, hg, rfl⟩ ↦ ⟨⟨g, hg⟩, rfl⟩
    have hsub := Representation.invariants_comp_of_surjective
      (V.ρ.comp ((glLeftParabolic Fq k (m - k)).map (glCast hkm).toMonoidHom).subtype) φ hsurj
    exact (congrArg (fun S : Submodule K V.V ↦ Module.finrank K S) hsub).symm
  rw [hinv_cast]
  let R := glParabolicRes Fq V'
  have hstage :
      Module.finrank K
        (Representation.invariants (V'.ρ.comp (glLeftParabolic Fq k (m - k)).subtype)) =
      Module.finrank K
        (Representation.invariants (R.ρ.comp (MonoidHom.inl _ _))) := by
    let subToInv :
        Representation.invariants (V'.ρ.comp (glLeftParabolic Fq k (m - k)).subtype) ≃ₗ[K]
          Representation.invariants (R.ρ.comp (MonoidHom.inl _ _)) :=
      { toFun := fun v ↦
          ⟨⟨v.val, fun u ↦ v.property
              ⟨u.val.val, glUnipotentRadical_le_glLeftParabolic Fq k (m - k) u.property⟩⟩,
           fun A ↦ Subtype.ext (v.property (glLeftLeviInl Fq k (m - k) A))⟩
        invFun := fun w ↦
          let w₀ : ↥(Representation.invariants
              (((glParabolic Fq k (m - k)).resFDRep V').ρ.comp
                ((glUnipotentRadical Fq k (m - k)).subgroupOf
                  (glParabolic Fq k (m - k))).subtype)) := w.val
          let v₀ : V' := w₀.val
          ⟨v₀, fun p ↦ by
            let A := glLeftLeviProj Fq k (m - k) p
            let u : glLeftParabolic Fq k (m - k) := (glLeftLeviInl Fq k (m - k) A)⁻¹ * p
            have hu : u.val ∈ glUnipotentRadical Fq k (m - k) := by
              have hm : u ∈ (glLeftLeviProj Fq k (m - k)).ker := by
                rw [MonoidHom.mem_ker, map_mul, map_inv, glLeftLeviProj_glLeftLeviInl,
                  inv_mul_cancel]
              rwa [ker_glLeftLeviProj Fq k (m - k), Subgroup.mem_subgroupOf] at hm
            have hp : p.val = (glLeftLeviInl Fq k (m - k) A).val * u.val :=
              congrArg Subtype.val (show p = glLeftLeviInl Fq k (m - k) A * u by simp [u])
            have hA : V'.ρ (glLeftLeviInl Fq k (m - k) A).val v₀ = v₀ :=
              congrArg Subtype.val (w.property A)
            have hu_inv : V'.ρ u.val v₀ = v₀ :=
              w₀.property ⟨⟨u.val, glUnipotentRadical_le_glParabolic Fq k (m - k) hu⟩, hu⟩
            change V'.ρ p.val v₀ = v₀
            rw [hp, map_mul, mul_apply_eq_comp, hu_inv, hA]⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact subToInv.finrank_eq
  rw [hstage]
  let _ : Fintype (Matrix.GeneralLinearGroup (Fin k) Fq) := Fintype.ofFinite _
  let _ : Invertible (Nat.card (Matrix.GeneralLinearGroup (Fin k) Fq) : K) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  apply Nat.cast_injective (R := K)
  let R_k : FDRep K (Matrix.GeneralLinearGroup (Fin k) Fq) :=
    (Action.res (FGModuleCat K) (MonoidHom.inl _ _)).obj R
  have havg := FDRep.average_char_eq_finrank_invariants R_k
  change (Nat.card (Matrix.GeneralLinearGroup (Fin k) Fq) : K)⁻¹ *
      ∑ g : Matrix.GeneralLinearGroup (Fin k) Fq, R_k.character g =
    (Module.finrank K (Representation.invariants (R.ρ.comp (MonoidHom.inl _ _))) : K) at havg
  rw [← havg]
  have hR_char := character_eq_sum_simpleClasses R
  rw [← Fintype.sum_equiv (outerTensorSimpleEquiv K (Matrix.GeneralLinearGroup (Fin k) Fq)
      (Matrix.GeneralLinearGroup (Fin (m - k)) Fq)) _ _ fun _ ↦ rfl, Fintype.sum_prod_type]
    at hR_char
  have hRk : ∀ g : Matrix.GeneralLinearGroup (Fin k) Fq,
      R_k.character g =
        ∑ U : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin k) Fq)),
          ∑ W : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin (m - k)) Fq)),
            (Module.finrank K (outerTensor U.repr W.repr ⟶ R) : K) *
              (Module.finrank K W.repr : K) * U.repr.character g := fun g ↦ by
    rw [FDRep.character_actionRes, hR_char]
    simp only [Finset.sum_apply, Pi.smul_apply]
    refine Finset.sum_congr rfl fun U _ ↦ Finset.sum_congr rfl fun W _ ↦ ?_
    rcases outerTensorSimpleEquiv_repr_iso (U, W) with ⟨eUW⟩
    have hmul : Module.finrank K (R ⟶ (outerTensorSimpleEquiv K _ _ (U, W)).repr) =
        Module.finrank K (outerTensor U.repr W.repr ⟶ R) := by
      let _ : TauCeti.IsFiniteSemisimpleCategory
          (FDRep K (Matrix.GeneralLinearGroup (Fin k) Fq ×
            Matrix.GeneralLinearGroup (Fin (m - k)) Fq)) := isFiniteSemisimpleFDRep K _
      let _ := simple_outerTensor U.repr W.repr
      have h1 := TauCeti.finrank_homTo_simple_eq_simpleMultiplicities K R
        (outerTensorSimpleEquiv K _ _ (U, W)).repr
      have h2 := TauCeti.finrank_hom_simple_eq_simpleMultiplicities K (outerTensor U.repr W.repr) R
      have hcls : TauCeti.SimpleClasses.classOf (outerTensorSimpleEquiv K _ _ (U, W)).repr =
          TauCeti.SimpleClasses.classOf (outerTensor U.repr W.repr) :=
        (TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mpr ⟨eUW⟩
      rw [h1, h2, hcls]
    rw [nsmul_eq_mul, hmul, MonoidHom.inl_apply, congrFun (FDRep.char_iso eUW) (g, 1),
      char_outerTensor, FDRep.char_one]
    ring
  simp_rw [hRk]
  rw [Finset.sum_comm, Finset.mul_sum]
  let oneK : FDRep K (Matrix.GeneralLinearGroup (Fin k) Fq) := 𝟙_ _
  let _ : Simple oneK := simple_tensorUnit_fdRep K _
  let u₀ : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin k) Fq)) :=
    TauCeti.SimpleClasses.classOf oneK
  rw [Finset.sum_eq_single u₀]
  · rw [Finset.sum_comm, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun W _ ↦ ?_
    have hu0 : (Nat.card (Matrix.GeneralLinearGroup (Fin k) Fq) : K)⁻¹ *
        ∑ g : Matrix.GeneralLinearGroup (Fin k) Fq, u₀.repr.character g = 1 := by
      have hiso := TauCeti.SimpleClasses.classOfReprIso oneK
      have hsum1 : ∑ g : Matrix.GeneralLinearGroup (Fin k) Fq, u₀.repr.character g =
          ∑ g : Matrix.GeneralLinearGroup (Fin k) Fq,
            u₀.repr.character g * oneK.character g⁻¹ :=
        Finset.sum_congr rfl fun g _ ↦ by rw [FDRep.char_tensorUnit, Pi.one_apply, mul_one]
      rw [hsum1, FDRep.char_orthonormal]
      exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hiso⟩ h
    have hhom0 : Module.finrank K (outerTensor u₀.repr W.repr ⟶ R) =
        Module.finrank K (glParabolicInd Fq oneK W.repr ⟶ V') := by
      change Module.finrank K (outerTensor u₀.repr W.repr ⟶ glParabolicRes Fq V') = _
      rw [finrank_hom_glParabolicInd]
      have hiso := TauCeti.SimpleClasses.classOfReprIso oneK
      obtain ⟨f0⟩ := TauCeti.nonempty_fdRepIso_iff.mp ⟨hiso⟩
      obtain ⟨eExt⟩ := TauCeti.nonempty_fdRepIso_iff.mpr
        (⟨f0.externalTensor (Representation.Equiv.refl W.repr.ρ)⟩ :
          Nonempty (Representation.Equiv (outerTensor u₀.repr W.repr).ρ
            (outerTensor oneK W.repr).ρ))
      exact LinearEquiv.finrank_eq
        { toFun := fun f ↦ eExt.inv ≫ f
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp
          invFun := fun g ↦ eExt.hom ≫ g
          left_inv := fun _ ↦ by simp
          right_inv := fun _ ↦ by simp }
    rw [hhom0]
    calc (Nat.card (Matrix.GeneralLinearGroup (Fin k) Fq) : K)⁻¹ *
          ∑ x : Matrix.GeneralLinearGroup (Fin k) Fq,
            (Module.finrank K (glParabolicInd Fq oneK W.repr ⟶ V') : K) *
              (Module.finrank K W.repr : K) * u₀.repr.character x
        = (Module.finrank K W.repr : K) *
            (Module.finrank K (glParabolicInd Fq oneK W.repr ⟶ V') : K) *
            ((Nat.card (Matrix.GeneralLinearGroup (Fin k) Fq) : K)⁻¹ *
              ∑ x : Matrix.GeneralLinearGroup (Fin k) Fq, u₀.repr.character x) := by
          rw [← Finset.mul_sum]; ring
      _ = (Module.finrank K W.repr : K) *
            (Module.finrank K (glParabolicInd Fq oneK W.repr ⟶ V') : K) := by
          rw [hu0, mul_one]
  · intro U _ hU
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_eq_zero fun W _ ↦ ?_
    have horth : (Nat.card (Matrix.GeneralLinearGroup (Fin k) Fq) : K)⁻¹ *
        ∑ g : Matrix.GeneralLinearGroup (Fin k) Fq, U.repr.character g = 0 := by
      have hsum1 : ∑ g : Matrix.GeneralLinearGroup (Fin k) Fq, U.repr.character g =
          ∑ g : Matrix.GeneralLinearGroup (Fin k) Fq,
            U.repr.character g * oneK.character g⁻¹ :=
        Finset.sum_congr rfl fun g _ ↦ by rw [FDRep.char_tensorUnit, Pi.one_apply, mul_one]
      rw [hsum1, FDRep.char_orthonormal]
      exact ite_eq_right_iff.mpr fun h ↦ absurd
        ((TauCeti.SimpleClasses.classOf_repr U).symm.trans
          ((TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mpr h)) hU
    calc (Nat.card (Matrix.GeneralLinearGroup (Fin k) Fq) : K)⁻¹ *
          ∑ x : Matrix.GeneralLinearGroup (Fin k) Fq,
            (Module.finrank K (outerTensor U.repr W.repr ⟶ R) : K) *
              (Module.finrank K W.repr : K) * U.repr.character x
        = (Module.finrank K (outerTensor U.repr W.repr ⟶ R) : K) *
            (Module.finrank K W.repr : K) *
            ((Nat.card (Matrix.GeneralLinearGroup (Fin k) Fq) : K)⁻¹ *
              ∑ x : Matrix.GeneralLinearGroup (Fin k) Fq, U.repr.character x) := by
          rw [← Finset.mul_sum]; ring
      _ = 0 := by rw [horth, mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ u₀) h

/-- **Half-identity invariant vanishing criterion**: $V^{P_{k, m-k}^{\mathrm{left}}} = 0$ if and
only if $\mathrm{Hom}(R_{k, m-k}^m(\mathbf{1}_k \boxtimes W), V) = 0$ for every irreducible
representation $W$ of $\mathrm{GL}_{m-k}(\mathbb{F}_q)$. -/
theorem invariants_glLeftParabolic_eq_bot_iff (Fq : Type u) [Field Fq] [Fintype Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] {k m : ℕ} (hk : k ≤ m)
    (V : FDRep K (Matrix.GeneralLinearGroup (Fin m) Fq)) :
    Representation.invariants
        (V.ρ.comp ((glLeftParabolic Fq k (m - k)).map
          (glCast (Nat.add_sub_of_le hk)).toMonoidHom).subtype) = ⊥ ↔
      ∀ W : TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin (m - k)) Fq)),
        Module.finrank K
          (glParabolicInd Fq (𝟙_ (FDRep K (Matrix.GeneralLinearGroup (Fin k) Fq))) W.repr ⟶
            (Action.res (FGModuleCat K)
              (glCast (Nat.add_sub_of_le hk)).toMonoidHom).obj V) = 0 := by
  let _ : Fintype
      (TauCeti.SimpleClasses (FDRep K (Matrix.GeneralLinearGroup (Fin (m - k)) Fq))) :=
    @Fintype.ofFinite _ (finite_simpleClasses_fdRep K _)
  rw [← Submodule.finrank_eq_zero, finrank_invariants_glLeftParabolic Fq K hk V,
    Finset.sum_eq_zero_iff]
  refine ⟨fun h W ↦ ?_, fun h W _ ↦ by rw [h W, mul_zero]⟩
  have hW0 := h W (Finset.mem_univ W)
  have hpos : 0 < Module.finrank K W.repr := by
    have := (FDRep.isIrreducible_of_simple W.repr).nontrivial
    exact Module.finrank_pos
  exact (mul_eq_zero.mp hW0).resolve_left hpos.ne'

end ParabolicMultiplicitiesAndInvariants

end RepresentationTheory.PSHAlgebra
