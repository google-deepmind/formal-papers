module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Extension
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RingTheory.KrullSchmidt.Indecomposable

import PaperLib.RepresentationTheory.GrothendieckGroup.BrauerTriangle
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Trace
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Noetherian.Orzech
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.Teichmuller
import TauCeti.Algebra.Module.Projective.Lift
import TauCeti.Algebra.Module.Projective.Reduction.Basic
import TauCeti.Algebra.Module.Projective.Reduction.Lift
import TauCeti.Algebra.Module.ProjectiveCover.Existence
import TauCeti.Algebra.Module.ProjectiveCover.Simple
import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.OfModule
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.Noetherian.LinearMap
import TauCeti.RingTheory.WittVector.PadicInt

/-!
# Witt Vector Complete DVRs, Projective Lifting, and Brauer's Defect-Zero Criterion

Four pillars of modular representation theory of finite groups (Serre, *Linear Representations of
Finite Groups*, Ch. 14--15; Brauer's defect-zero criterion):

1. **Witt vector complete DVR bridge**: For prime $p$ and perfect field $k$ of char. $p$ (including
   algebraically closed fields), $W(k)$ is an $\mathfrak{m}$-adically complete char.-$0$ DVR with
   uniformizer $p$, char.-$0$ fraction field $\mathrm{Frac}(W(k))$, and surjective residue map
   `WittVector.constantCoeff : W(k) →+* k` of kernel $\mathfrak{m}_{W(k)} = (p)$.
2. **Projective & direct-summand lifting**: Over an $\mathfrak{m}_R$-adically complete DVR $R$ with
   residue field $k$, f.g. projective $k[G]$-modules lift uniquely up to isomorphism to f.g.
   projective $R[G]$-modules preserving indecomposability; $k[G]$-direct summands lift to $R[G]$
   and extend to $K \otimes_R (-)$.
3. **Ordinary irreducibles in PIMs**: Over a complete DVR $R$ with char.-$0$ fraction field $K$,
   every f.d. simple $K[G]$-module is a $K[G]$-direct summand of $K \otimes_R P'$ for some f.g.
   projective indecomposable $R[G]$-module $P'$.
4. **Brauer's defect-zero criterion**: Over a domain $R$ with char.-$0$ fraction field $K$ and
   $R$-algebra field $k$, if a finite free $R$-lattice $L$ of rank $d > 0$ has absolutely simple
   generic fiber $K \otimes_R L$ and $|G| = u d$ with $u \in R^\times$ (e.g. $d \mid |G|$ and
   $p \nmid |G|/d$ over $W(k)$), then $k \otimes_R L$ is simple and projective over $k[G]$,
   witnessed on the $2$-dimensional $S_3$-augmentation lattice in char. $2$.

## References

* Nate Harman, Christopher Ryba, *A Tensor-Cube Version of the Saxl Conjecture*,
  arXiv:2206.13769 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace RepresentationTheory.Modular

open Function TensorProduct
open scoped MonoidAlgebra Pointwise

universe u v

/-! ### Part 1: Witt Vector Complete DVR Bridge -/

section WittVectorBridge

/-- Every algebraically closed field of prime characteristic $p$ is a perfect ring of char. $p$. -/
theorem perfectRing_of_isAlgClosed (p : ℕ) [Fact p.Prime] (k : Type u)
    [Field k] [CharP k p] [IsAlgClosed k] : PerfectRing k p :=
  IsAlgClosed.perfectRing k p

/-- Over a perfect field $k$ of prime characteristic $p$, the maximal ideal of $W(k)$ is $(p)$. -/
theorem wittVector_maximalIdeal_eq_span_p (p : ℕ) [Fact p.Prime] (k : Type u)
    [Field k] [CharP k p] [PerfectRing k p] :
    IsLocalRing.maximalIdeal (WittVector p k) = Ideal.span {(p : WittVector p k)} :=
  (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp (WittVector.irreducible p)

/-- Over a perfect field $k$ of char. $p$, $\ker(\mathrm{constantCoeff}) = \mathfrak{m}_{W(k)}$. -/
theorem wittVector_ker_constantCoeff_eq_maximalIdeal (p : ℕ) [Fact p.Prime] (k : Type u)
    [Field k] [CharP k p] [PerfectRing k p] :
    RingHom.ker (WittVector.constantCoeff : WittVector p k →+* k) =
      IsLocalRing.maximalIdeal (WittVector p k) :=
  WittVector.ker_constantCoeff.trans (wittVector_maximalIdeal_eq_span_p p k).symm

/-- Over a perfect field $k$ of char. $p$, $W(k)$ is $\mathfrak{m}$-adically complete. -/
theorem wittVector_isAdicComplete_maximalIdeal (p : ℕ) [Fact p.Prime] (k : Type u)
    [Field k] [CharP k p] [PerfectRing k p] :
    IsAdicComplete (IsLocalRing.maximalIdeal (WittVector p k)) (WittVector p k) := by
  rw [wittVector_maximalIdeal_eq_span_p p k]; exact WittVector.isAdicCompleteIdealSpanP

/-- Over any field $k$ of prime characteristic $p$, $\mathrm{Frac}(W(k))$ has char. $0$. -/
theorem wittVector_fractionRing_charZero (p : ℕ) [Fact p.Prime] (k : Type u)
    [Field k] [CharP k p] : CharZero (FractionRing (WittVector p k)) :=
  IsFractionRing.charZero (WittVector p k)

/-- Explicit $W(k)$-algebra structure on $k$ induced by `WittVector.constantCoeff`, defined as an
ordinary definition rather than a global instance. -/
@[expose, instance_reducible]
noncomputable def wittVectorResidueAlgebra (p : ℕ) [Fact p.Prime] (k : Type u) [CommRing k] :
    Algebra (WittVector p k) k :=
  (WittVector.constantCoeff : WittVector p k →+* k).toAlgebra

/-- The structure map of `wittVectorResidueAlgebra` is `WittVector.constantCoeff`. -/
@[simp]
theorem algebraMap_wittVectorResidueAlgebra (p : ℕ) [Fact p.Prime] (k : Type u) [CommRing k] :
    @algebraMap (WittVector p k) k _ _ (wittVectorResidueAlgebra p k) =
      (WittVector.constantCoeff : WittVector p k →+* k) := rfl

end WittVectorBridge

/-! ### Part 2: Scalar Extension Bridge, Projective Lifting, and Direct-Summand Lifting -/

section BaseChangeBridge

variable {R G : Type u} [CommRing R] [Monoid G]

/-- Canonical $S[G]$-linear equivalence identifying the balanced extension
$S[G] \otimes_{R[G]} P$ with the base-changed representation module $S \otimes_R P$. -/
noncomputable def balancedExtensionEquivBaseChangeAsModule (S : Type u) [CommRing S] [Algebra R S]
    (P : Type u) [AddCommGroup P] [Module R P] [Module R[G] P] [IsScalarTower R R[G] P] :
    TauCeti.BalancedExtension (MonoidAlgebra.mapRingHom G (algebraMap R S)) P ≃ₗ[S[G]]
      (Representation.baseChange S
        (Representation.ofModule' (k := R) (G := G) P)).asModule := by
  let πS := MonoidAlgebra.mapRingHom G (algebraMap R S)
  let ρ := Representation.ofModule' (k := R) (G := G) P; let ρS := Representation.baseChange S ρ
  let gS : P →ₛₗ[πS] ρS.asModule :=
    { toFun := fun p ↦ ρS.asModuleEquiv.symm ((1 : S) ⊗ₜ[R] p)
      map_add' := fun _ _ ↦ by rw [TensorProduct.tmul_add, map_add]
      map_smul' := fun a p ↦ by
        induction a using MonoidAlgebra.induction_on with
        | of g =>
          change ρS.asModuleEquiv.symm ((1 : S) ⊗ₜ[R] (ρ g p)) = _
          rw [show (1 : S) ⊗ₜ[R] (ρ g p) = ρS g ((1 : S) ⊗ₜ[R] p) by simp [ρS],
            show πS (MonoidAlgebra.of R G g) = MonoidAlgebra.of S G g by simp [πS]]
          exact ρS.asModuleEquiv_symm_map_rho g _
        | add _ _ hx hy => rw [add_smul, TensorProduct.tmul_add, map_add, hx, hy, map_add, add_smul]
        | smul r x hx =>
          rw [smul_assoc, show (1 : S) ⊗ₜ[R] (r • (x • p)) =
              algebraMap R S r • ((1 : S) ⊗ₜ[R] (x • p)) by
              rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, TensorProduct.smul_tmul',
                smul_eq_mul, mul_one],
            ρS.asModuleEquiv_symm_map_smul, hx,
            show πS (r • x) = algebraMap S S[G] (algebraMap R S r) * πS x by
              rw [Algebra.smul_def, map_mul]; congr 1; ext g; simp [πS], mul_smul] }
  let fwd := TauCeti.BalancedExtension.lift (Q := ρS.asModule) gS
  let B := TauCeti.BalancedExtension πS P
  let _ : Module R B := Module.compHom B ((algebraMap S S[G]).comp (algebraMap R S))
  let bwdT : (S ⊗[R] P) →ₗ[R] B := TensorProduct.lift
    { toFun := fun s ↦
        { toFun := fun p ↦ TauCeti.BalancedExtension.tmul πS (algebraMap S S[G] s) p
          map_add' := TauCeti.BalancedExtension.tmul_add _
          map_smul' := fun r p ↦ by
            rw [← algebraMap_smul R[G] r p]
            change TauCeti.BalancedExtension.tmul πS _ (algebraMap R R[G] r • p) =
              algebraMap S S[G] (algebraMap R S r) • TauCeti.BalancedExtension.tmul πS _ p
            rw [TauCeti.BalancedExtension.tmul_smul, TauCeti.BalancedExtension.smul_tmul]
            congr 1; ext g; simp [πS, mul_comm] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        change TauCeti.BalancedExtension.tmul πS (algebraMap S S[G] _) _ = _ + _
        rw [map_add, TauCeti.BalancedExtension.add_tmul]; rfl
      map_smul' := fun r s ↦ LinearMap.ext fun p ↦ by
        change TauCeti.BalancedExtension.tmul πS (algebraMap S S[G] (r • s)) p =
          algebraMap S S[G] (algebraMap R S r) • TauCeti.BalancedExtension.tmul πS _ p
        rw [Algebra.smul_def, map_mul, TauCeti.BalancedExtension.smul_tmul] }
  have hbwdT_tmul (s : S) (p : P) :
      bwdT (s ⊗ₜ[R] p) = TauCeti.BalancedExtension.tmul πS (algebraMap S S[G] s) p := rfl
  have hbwdT_smul (s : S) (z : S ⊗[R] P) : bwdT (s • z) = algebraMap S S[G] s • bwdT z := by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ =>
      rw [TensorProduct.smul_tmul', smul_eq_mul, hbwdT_tmul, hbwdT_tmul, map_mul,
        TauCeti.BalancedExtension.smul_tmul]
    | add _ _ hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  let bwd : ρS.asModule →ₗ[S[G]] B :=
    { toFun := fun w ↦ bwdT (ρS.asModuleEquiv w), map_add' := fun _ _ ↦ by rw [map_add, map_add]
      map_smul' := fun a w ↦ by
        induction a using MonoidAlgebra.induction_on with
        | of g =>
          rw [RingHom.id_apply, Representation.asModuleEquiv_map_smul,
            Representation.asAlgebraHom_of]
          generalize ρS.asModuleEquiv w = z
          induction z using TensorProduct.inductionOn with
          | tmul s p =>
            rw [show ρS g (s ⊗ₜ[R] p) = s ⊗ₜ[R] (MonoidAlgebra.single g (1 : R) • p) by
                simp [ρS, ρ],
              hbwdT_tmul, hbwdT_tmul, TauCeti.BalancedExtension.tmul_smul,
              TauCeti.BalancedExtension.smul_tmul,
              show πS (MonoidAlgebra.single g 1) = MonoidAlgebra.of S G g by simp [πS],
              Algebra.commutes]
          | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, smul_add]
        | add _ _ hx hy =>
          simp only [RingHom.id_apply] at hx hy ⊢; rw [add_smul, map_add, map_add, hx, hy, add_smul]
        | smul _ _ hx =>
          simp only [RingHom.id_apply] at hx ⊢
          rw [smul_assoc, ρS.asModuleEquiv.map_smul, hbwdT_smul, hx, Algebra.smul_def, mul_smul] }
  have hfp (p : P) :
      fwd (TauCeti.BalancedExtension.tmul πS 1 p) = ρS.asModuleEquiv.symm ((1 : S) ⊗ₜ[R] p) :=
    (TauCeti.BalancedExtension.lift_tmul (Q := ρS.asModule) gS 1 p).trans (one_smul _ _)
  refine LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext fun w ↦ ?_)
    (TauCeti.BalancedExtension.hom_ext fun p ↦ ?_)
  · rw [← ρS.asModuleEquiv.symm_apply_apply w]; generalize ρS.asModuleEquiv w = z
    induction z using TensorProduct.inductionOn with
    | tmul s p =>
      change fwd (bwdT (ρS.asModuleEquiv (ρS.asModuleEquiv.symm (s ⊗ₜ[R] p)))) = _
      rw [ρS.asModuleEquiv.apply_symm_apply, hbwdT_tmul,
        TauCeti.BalancedExtension.tmul_eq_smul_one_tmul, map_smul, hfp,
        ← ρS.asModuleEquiv_symm_map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]; rfl
    | add _ _ hx hy =>
      simp only [map_add, LinearMap.comp_apply, LinearMap.id_apply] at hx hy ⊢; rw [hx, hy]
  · change bwdT (ρS.asModuleEquiv (fwd (TauCeti.BalancedExtension.tmul πS 1 p))) = _
    rw [hfp, ρS.asModuleEquiv.apply_symm_apply, hbwdT_tmul, map_one]; rfl

variable {S : Type u} [CommRing S] [Algebra R S]

/-- Evaluation of `balancedExtensionEquivBaseChangeAsModule` on `1 ⊗ p`. -/
@[simp]
theorem balancedExtensionEquivBaseChangeAsModule_tmul_one
    (P : Type u) [AddCommGroup P] [Module R P] [Module R[G] P] [IsScalarTower R R[G] P] (p : P) :
    balancedExtensionEquivBaseChangeAsModule (R := R) (G := G) S P
        (TauCeti.BalancedExtension.tmul (MonoidAlgebra.mapRingHom G (algebraMap R S)) 1 p) =
      (Representation.baseChange S
        (Representation.ofModule' (k := R) (G := G) P)).asModuleEquiv.symm ((1 : S) ⊗ₜ[R] p) := by
  change TauCeti.BalancedExtension.lift _ _ = _
  rw [TauCeti.BalancedExtension.lift_tmul, one_smul]; rfl

/-- Evaluation of `(balancedExtensionEquivBaseChangeAsModule).symm` on `s ⊗ₜ p`. -/
@[simp]
theorem balancedExtensionEquivBaseChangeAsModule_symm_tmul
    (P : Type u) [AddCommGroup P] [Module R P] [Module R[G] P] [IsScalarTower R R[G] P]
    (s : S) (p : P) :
    (balancedExtensionEquivBaseChangeAsModule (R := R) (G := G) S P).symm (s ⊗ₜ[R] p) =
      TauCeti.BalancedExtension.tmul (MonoidAlgebra.mapRingHom G (algebraMap R S))
        (algebraMap S S[G] s) p := by
  refine (balancedExtensionEquivBaseChangeAsModule (R := R) (G := G) S P).symm_apply_eq.mpr ?_
  change (Representation.baseChange S
    (Representation.ofModule' (k := R) (G := G) P)).asModuleEquiv.symm (s ⊗ₜ[R] p) = _
  rw [TauCeti.BalancedExtension.tmul_eq_smul_one_tmul, map_smul,
    balancedExtensionEquivBaseChangeAsModule_tmul_one,
    ← Representation.asModuleEquiv_symm_map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- **Direct-summand preservation under base change.** If an $R[G]$-module $Q'$ is an
$R[G]$-direct summand of $P'$, then $S \otimes_R Q'$ is an $S[G]$-direct summand of
$S \otimes_R P'$. -/
theorem exists_baseChange_split_of_split
    {P' Q' : Type u} [AddCommGroup P'] [Module R P'] [Module R[G] P'] [IsScalarTower R R[G] P']
    [AddCommGroup Q'] [Module R Q'] [Module R[G] Q'] [IsScalarTower R R[G] Q']
    (hsplit : ∃ (i : Q' →ₗ[R[G]] P') (r : P' →ₗ[R[G]] Q'), r ∘ₗ i = LinearMap.id) :
    ∃ (iS : (Representation.baseChange S
          (Representation.ofModule' (k := R) (G := G) Q')).asModule →ₗ[S[G]]
        (Representation.baseChange S
          (Representation.ofModule' (k := R) (G := G) P')).asModule)
      (rS : (Representation.baseChange S
          (Representation.ofModule' (k := R) (G := G) P')).asModule →ₗ[S[G]]
        (Representation.baseChange S
          (Representation.ofModule' (k := R) (G := G) Q')).asModule),
      rS ∘ₗ iS = LinearMap.id := by
  obtain ⟨i, r, hri⟩ := hsplit; let πS := MonoidAlgebra.mapRingHom G (algebraMap R S)
  let eP := balancedExtensionEquivBaseChangeAsModule (R := R) (G := G) S P'
  let eQ := balancedExtensionEquivBaseChangeAsModule (R := R) (G := G) S Q'
  let iB := TauCeti.BalancedExtension.map πS i; let rB := TauCeti.BalancedExtension.map πS r
  have hrBiB : rB ∘ₗ iB = LinearMap.id := TauCeti.BalancedExtension.hom_ext fun q ↦ by
    simp only [rB, iB, LinearMap.comp_apply, LinearMap.id_apply, TauCeti.BalancedExtension.map_tmul]
    exact congrArg (TauCeti.BalancedExtension.tmul πS 1) (LinearMap.congr_fun hri q)
  refine ⟨eP.toLinearMap ∘ₗ iB ∘ₗ eQ.symm.toLinearMap,
    eQ.toLinearMap ∘ₗ rB ∘ₗ eP.symm.toLinearMap, LinearMap.ext fun x ↦ ?_⟩
  have hx := LinearMap.congr_fun hrBiB (eQ.symm x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.id_apply] at hx ⊢
  rw [eP.symm_apply_apply, hx, eQ.apply_symm_apply]

end BaseChangeBridge

section DVRProjectiveLifting

variable {R K k G : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field k] [Algebra R k] [Group G] [Finite G]

omit [IsDomain R] [IsDiscreteValuationRing R] [Finite G] in
private lemma mapRingHom_surjective (hπ_surj : Surjective (algebraMap R k)) :
    Surjective (MonoidAlgebra.mapRingHom G (algebraMap R k)) := by
  rw [MonoidAlgebra.coe_mapRingHom]; exact MonoidAlgebra.map_surjective _ hπ_surj

omit [Finite G] in
private lemma ker_mapRingHom_eq_span_irreducible
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    {ϖ : R} (hϖ : Irreducible ϖ) :
    RingHom.ker (MonoidAlgebra.mapRingHom G (algebraMap R k)) =
      Ideal.span {algebraMap R R[G] ϖ} := by
  apply le_antisymm
  · intro x hx
    rw [RingHom.mem_ker, TauCeti.MonoidAlgebra.mapRingHom_eq_zero_iff, hπ_ker,
      hϖ.maximalIdeal_eq, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists] at hx
    obtain ⟨y, -, rfl⟩ := hx
    rw [Algebra.smul_def, Algebra.commutes]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  · rw [Ideal.span_le]; rintro _ ⟨rfl⟩
    have hϖ0 : algebraMap R k ϖ = 0 := by
      rw [← RingHom.mem_ker, hπ_ker, hϖ.maximalIdeal_eq]; exact Ideal.mem_span_singleton_self ϖ
    rw [SetLike.mem_coe, RingHom.mem_ker]; ext g; simp [hϖ0]

omit [Finite G] in
@[implicit_reducible]
private noncomputable def modQuotModule
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    {ϖ : R} (hϖ : Irreducible ϖ) (P : Type u) [AddCommGroup P] [Module R[G] P] :
    Module k[G] (P ⧸ Ideal.span {algebraMap R R[G] ϖ} • (⊤ : Submodule R[G] P)) :=
  have htor : Module.IsTorsionBySet R[G]
      (P ⧸ Ideal.span {algebraMap R R[G] ϖ} • (⊤ : Submodule R[G] P))
      (RingHom.ker (MonoidAlgebra.mapRingHom G (algebraMap R k))) := by
    rw [ker_mapRingHom_eq_span_irreducible hπ_ker hϖ]
    exact Module.isTorsionBySet_quotient_ideal_smul P _
  let _ := htor.module
  Module.compHom _
    (RingHom.quotientKerEquivOfSurjective (mapRingHom_surjective hπ_surj)).symm.toRingHom

omit [Finite G] in
private lemma modQuotModule_smul
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    {ϖ : R} (hϖ : Irreducible ϖ) {P : Type u} [AddCommGroup P] [Module R[G] P]
    (a : R[G]) (q : P ⧸ Ideal.span {algebraMap R R[G] ϖ} • (⊤ : Submodule R[G] P)) :
    let _ : Module k[G] _ := modQuotModule hπ_surj hπ_ker hϖ P
    MonoidAlgebra.mapRingHom G (algebraMap R k) a • q = a • q := by
  have hπG := mapRingHom_surjective (G := G) hπ_surj
  have htor : Module.IsTorsionBySet R[G]
      (P ⧸ Ideal.span {algebraMap R R[G] ϖ} • (⊤ : Submodule R[G] P))
      (RingHom.ker (MonoidAlgebra.mapRingHom G (algebraMap R k))) := by
    rw [ker_mapRingHom_eq_span_irreducible hπ_ker hϖ]
    exact Module.isTorsionBySet_quotient_ideal_smul P _
  let _ := htor.module; let eqv := RingHom.quotientKerEquivOfSurjective hπG
  change eqv.symm (MonoidAlgebra.mapRingHom G (algebraMap R k) a) • q = a • q
  rw [eqv.symm_apply_eq.mpr (RingHom.quotientKerEquivOfSurjective_apply_mk hπG a).symm]
  exact htor.mk_smul a q

omit [Finite G] in
private noncomputable def balancedExtensionEquivQuotient
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    {ϖ : R} (hϖ : Irreducible ϖ) (P : Type u) [AddCommGroup P] [Module R[G] P] :
    @LinearEquiv k[G] k[G] _ _ (RingHom.id k[G]) (RingHom.id k[G]) _ _
      (TauCeti.BalancedExtension (MonoidAlgebra.mapRingHom G (algebraMap R k)) P)
      (P ⧸ Ideal.span {algebraMap R R[G] ϖ} • (⊤ : Submodule R[G] P))
      _ _ _ (modQuotModule hπ_surj hπ_ker hϖ P) := by
  let π := MonoidAlgebra.mapRingHom G (algebraMap R k)
  let Q := P ⧸ Ideal.span {algebraMap R R[G] ϖ} • (⊤ : Submodule R[G] P)
  let _ : Module k[G] Q := modQuotModule hπ_surj hπ_ker hϖ P
  let mkS : P →ₛₗ[π] Q :=
    { toFun := Submodule.Quotient.mk, map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ by
        rw [modQuotModule_smul hπ_surj hπ_ker hϖ, Submodule.Quotient.mk_smul] }
  let fwd := TauCeti.BalancedExtension.lift mkS
  let _ : Module R[G] (TauCeti.BalancedExtension π P) := Module.compHom _ π
  let incR : P →ₗ[R[G]] TauCeti.BalancedExtension π P :=
    { toFun := TauCeti.BalancedExtension.tmul π 1, map_add' := TauCeti.BalancedExtension.tmul_add 1
      map_smul' := fun a p ↦ by
        change TauCeti.BalancedExtension.tmul π 1 (a • p) = π a • _
        rw [TauCeti.BalancedExtension.tmul_smul, TauCeti.BalancedExtension.smul_tmul, one_mul,
          mul_one] }
  let bwdR := Submodule.liftQ (Ideal.span {algebraMap R R[G] ϖ} • (⊤ : Submodule R[G] P)) incR <|
    Submodule.smul_le.mpr fun a ha p _ ↦ by
      have ha0 : π a = 0 := by rwa [← RingHom.mem_ker, ker_mapRingHom_eq_span_irreducible hπ_ker hϖ]
      rw [LinearMap.mem_ker]; change TauCeti.BalancedExtension.tmul π 1 (a • p) = 0
      rw [TauCeti.BalancedExtension.tmul_smul, ha0, mul_zero, TauCeti.BalancedExtension.zero_tmul]
  let bwd : Q →ₗ[k[G]] TauCeti.BalancedExtension π P :=
    { toFun := bwdR, map_add' := bwdR.map_add
      map_smul' := fun b q ↦ by
        obtain ⟨a, rfl⟩ := mapRingHom_surjective hπ_surj b
        rw [modQuotModule_smul hπ_surj hπ_ker hϖ]; exact bwdR.map_smul a q }
  refine LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext fun q ↦ ?_)
    (TauCeti.BalancedExtension.hom_ext fun p ↦ ?_)
  · obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change TauCeti.BalancedExtension.lift mkS (TauCeti.BalancedExtension.tmul π 1 p) = _
    rw [TauCeti.BalancedExtension.lift_tmul, one_smul]; rfl
  · change bwdR (TauCeti.BalancedExtension.lift mkS (TauCeti.BalancedExtension.tmul π 1 p)) = _
    rw [TauCeti.BalancedExtension.lift_tmul, one_smul]; rfl

omit [Finite G] in
private noncomputable def quotientEquivBaseChange (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R) {ϖ : R}
    (hϖ : Irreducible ϖ) (P : Type u) [AddCommGroup P] [Module R P] [Module R[G] P]
    [IsScalarTower R R[G] P] :
    @LinearEquiv k[G] k[G] _ _ (RingHom.id k[G]) (RingHom.id k[G]) _ _
      (P ⧸ Ideal.span {algebraMap R R[G] ϖ} • (⊤ : Submodule R[G] P))
      (Representation.baseChange k (Representation.ofModule' (k := R) (G := G) P)).asModule
      _ _ (modQuotModule hπ_surj hπ_ker hϖ P) _ :=
  let _ : Module k[G] _ := modQuotModule hπ_surj hπ_ker hϖ P
  (balancedExtensionEquivQuotient hπ_surj hπ_ker hϖ P).symm.trans
    (balancedExtensionEquivBaseChangeAsModule (R := R) (G := G) k P)

omit [Finite G] in
private lemma mem_span_algebraMap_smul_iff_mem_maximalIdeal_smul {ϖ : R} (hϖ : Irreducible ϖ)
    {P : Type u} [AddCommGroup P] [Module R P] [Module R[G] P] [IsScalarTower R R[G] P] (x : P) :
    x ∈ Ideal.span {algebraMap R R[G] ϖ} • (⊤ : Submodule R[G] P) ↔
      x ∈ IsLocalRing.maximalIdeal R • (⊤ : Submodule R P) := by
  rw [Submodule.mem_span_algebraMap_smul_iff, hϖ.maximalIdeal_eq,
    Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  simp only [Submodule.mem_top, true_and]

/-- **Existence of projective lifts over a complete DVR (Serre §14.4).** Every finitely generated
projective $k[G]$-module $P$ lifts to a finitely generated projective $R[G]$-module $P'$ (finite
and free over $R$) whose modular reduction $k \otimes_R P'$ is $k[G]$-linearly equivalent to $P$. -/
theorem exists_projective_lift [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    (P : Type u) [AddCommGroup P] [Module k[G] P] [Module.Finite k[G] P]
    [Module.Projective k[G] P] :
    ∃ (P' : Type u) (_ : AddCommGroup P') (_ : Module R P') (_ : Module R[G] P')
      (_ : IsScalarTower R R[G] P'),
      Module.Finite R[G] P' ∧ Module.Projective R[G] P' ∧ Module.Finite R P' ∧ Module.Free R P' ∧
      Nonempty ((Representation.baseChange k
        (Representation.ofModule' (k := R) (G := G) P')).asModule ≃ₗ[k[G]] P) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  let π := MonoidAlgebra.mapRingHom G (algebraMap R k)
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin' k[G] P
  obtain ⟨t, hst⟩ := Module.projective_lifting_property s LinearMap.id hs
  let N := Fin n → R[G]; let _ := Fintype.ofFinite G
  let _ : Module.Finite R R[G] := .of_basis (MonoidAlgebra.basis G R)
  have : Module.Finite R N := .trans R[G] N
  have : IsAdicComplete (Ideal.span {ϖ}) R := by rwa [← hϖ.maximalIdeal_eq]
  have : IsAdicComplete (Ideal.span {ϖ}) (Module.End R[G] N) := .of_finite _ _
  have : IsNoetherian R[G] N := isNoetherian_of_tower R inferInstance
  let QN := N ⧸ Ideal.span {algebraMap R R[G] ϖ} • (⊤ : Submodule R[G] N)
  let _ : Module k[G] QN := modQuotModule hπ_surj hπ_ker hϖ N
  let eN : QN ≃ₗ[k[G]] (Fin n → k[G]) :=
    (balancedExtensionEquivQuotient hπ_surj hπ_ker hϖ N).symm.trans
      (TauCeti.BalancedExtension.piScalarRight π (Fin n))
  let _ : Module R[G] P := Module.compHom P π
  let iR : P →ₗ[R[G]] QN :=
    { toFun := fun y ↦ eN.symm (t y), map_add' := fun _ _ ↦ by rw [map_add, map_add]
      map_smul' := fun a y ↦ by
        change eN.symm (t (π a • y)) = a • eN.symm (t y)
        rw [t.map_smul, eN.symm.map_smul, modQuotModule_smul hπ_surj hπ_ker hϖ] }
  let qR : QN →ₗ[R[G]] P :=
    { toFun := fun z ↦ s (eN z), map_add' := fun _ _ ↦ by rw [map_add, map_add]
      map_smul' := fun a z ↦ by
        change s (eN (a • z)) = π a • s (eN z)
        rw [← modQuotModule_smul hπ_surj hπ_ker hϖ, eN.map_smul, s.map_smul] }
  obtain ⟨X, hXproj, ⟨eX⟩⟩ := TauCeti.exists_projective_quotient_smul_top_linearEquiv ϖ iR qR
    (LinearMap.ext fun y ↦ by
      change s (eN (eN.symm (t y))) = y; rw [eN.apply_symm_apply]; exact LinearMap.congr_fun hst y)
  have hXfinR : Module.Finite R X := .trans R[G] X
  have : Module.Projective R X := .trans R R[G] X; have : Module.IsTorsionFree R X := inferInstance
  let _ : Module k[G] (X ⧸ Ideal.span {algebraMap R R[G] ϖ} • (⊤ : Submodule R[G] X)) :=
    modQuotModule hπ_surj hπ_ker hϖ X
  let eXk : (X ⧸ Ideal.span {algebraMap R R[G] ϖ} • (⊤ : Submodule R[G] X)) ≃ₗ[k[G]] P :=
    LinearEquiv.ofBijective ⟨⟨eX, eX.map_add⟩, fun b q ↦ by
      obtain ⟨a, rfl⟩ := mapRingHom_surjective hπ_surj b
      rw [modQuotModule_smul hπ_surj hπ_ker hϖ]; exact eX.map_smul a q⟩ eX.bijective
  exact ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hXproj,
    hXfinR, Module.free_of_finite_type_torsion_free',
    ⟨(quotientEquivBaseChange hπ_surj hπ_ker hϖ X).symm.trans eXk⟩⟩

/-- **Uniqueness of projective lifts up to isomorphism.** If two finitely generated projective
$R[G]$-modules over a DVR $R$ have $k[G]$-linearly equivalent reductions modulo $\mathfrak{m}_R$,
then they are $R[G]$-linearly equivalent. -/
theorem nonempty_linearEquiv_of_reduction_equiv
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    {P₁ P₂ : Type u} [AddCommGroup P₁] [Module R P₁] [Module R[G] P₁] [IsScalarTower R R[G] P₁]
    [Module.Finite R[G] P₁] [Module.Projective R[G] P₁]
    [AddCommGroup P₂] [Module R P₂] [Module R[G] P₂] [IsScalarTower R R[G] P₂]
    [Module.Finite R[G] P₂] [Module.Projective R[G] P₂]
    (hred : Nonempty ((Representation.baseChange k
        (Representation.ofModule' (k := R) (G := G) P₁)).asModule ≃ₗ[k[G]]
      (Representation.baseChange k
        (Representation.ofModule' (k := R) (G := G) P₂)).asModule)) :
    Nonempty (P₁ ≃ₗ[R[G]] P₂) := by
  obtain ⟨e⟩ := hred; obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  let π := MonoidAlgebra.mapRingHom G (algebraMap R k)
  let Q₁ := P₁ ⧸ Ideal.span {algebraMap R R[G] ϖ} • (⊤ : Submodule R[G] P₁)
  let Q₂ := P₂ ⧸ Ideal.span {algebraMap R R[G] ϖ} • (⊤ : Submodule R[G] P₂)
  let _ : Module k[G] Q₁ := modQuotModule hπ_surj hπ_ker hϖ P₁
  let _ : Module k[G] Q₂ := modQuotModule hπ_surj hπ_ker hϖ P₂
  let eQ : Q₁ ≃ₗ[k[G]] Q₂ := (quotientEquivBaseChange hπ_surj hπ_ker hϖ P₁).trans <|
    e.trans (quotientEquivBaseChange hπ_surj hπ_ker hϖ P₂).symm
  exact Ideal.nonempty_linearEquiv_of_quotient_smul_top (Ideal.span {algebraMap R R[G] ϖ}) P₁ P₂
    (TauCeti.span_irreducible_le_jacobson_monoidAlgebra hϖ)
    ⟨LinearEquiv.ofBijective ⟨⟨eQ, eQ.map_add⟩, fun a q ↦ by
      rw [← modQuotModule_smul hπ_surj hπ_ker hϖ, ← modQuotModule_smul hπ_surj hπ_ker hϖ]
      exact eQ.map_smul (π a) q⟩ eQ.bijective⟩

/-- **Indecomposability preservation under modular reduction.** Over an $\mathfrak{m}_R$-adically
complete DVR $R$, a finitely generated projective $R[G]$-module $P'$ is indecomposable over $R[G]$
if and only if its modular reduction $P \simeq k \otimes_R P'$ is indecomposable over $k[G]$. -/
theorem isIndecomposableModule_iff_reduction
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    {P' P : Type u} [AddCommGroup P'] [Module R P'] [Module R[G] P'] [IsScalarTower R R[G] P']
    [Module.Finite R[G] P'] [Module.Projective R[G] P']
    [AddCommGroup P] [Module k[G] P]
    (eP : (Representation.baseChange k
      (Representation.ofModule' (k := R) (G := G) P')).asModule ≃ₗ[k[G]] P) :
    TauCeti.IsIndecomposableModule R[G] P' ↔ TauCeti.IsIndecomposableModule k[G] P := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  let π := MonoidAlgebra.mapRingHom G (algebraMap R k)
  let I : Ideal R[G] := Ideal.span {algebraMap R R[G] ϖ}
  let Q := P' ⧸ I • (⊤ : Submodule R[G] P')
  let _ : Module k[G] Q := modQuotModule hπ_surj hπ_ker hϖ P'
  let eQP : Q ≃ₗ[k[G]] P := (quotientEquivBaseChange hπ_surj hπ_ker hϖ P').trans eP
  have hQP : TauCeti.IsIndecomposableModule k[G] Q ↔ TauCeti.IsIndecomposableModule k[G] P :=
    ⟨fun h ↦ h.of_linearEquiv eQP, fun h ↦ h.of_linearEquiv eQP.symm⟩
  have hRQ : TauCeti.IsIndecomposableModule R[G] Q ↔ TauCeti.IsIndecomposableModule k[G] Q := by
    rw [TauCeti.isIndecomposableModule_iff_nontrivial_and_forall_isIdempotentElem,
      TauCeti.isIndecomposableModule_iff_nontrivial_and_forall_isIdempotentElem]
    refine and_congr_right fun _ ↦ ⟨fun hR f hf ↦ ?_, fun hK f hf ↦ ?_⟩
    · let fR : Module.End R[G] Q := ⟨⟨f, f.map_add⟩, fun a q ↦ by
        rw [RingHom.id_apply, ← modQuotModule_smul hπ_surj hπ_ker hϖ,
          ← modQuotModule_smul hπ_surj hπ_ker hϖ]; exact f.map_smul (π a) q⟩
      exact Or.imp (fun (h : fR = 0) ↦ LinearMap.ext fun q ↦ DFunLike.congr_fun h q)
        (fun (h : fR = 1) ↦ LinearMap.ext fun q ↦ DFunLike.congr_fun h q)
        (hR fR (LinearMap.ext fun q ↦ DFunLike.congr_fun hf q))
    · let fK : Module.End k[G] Q := ⟨⟨f, f.map_add⟩, fun b q ↦ by
        obtain ⟨a, rfl⟩ := mapRingHom_surjective hπ_surj b
        rw [RingHom.id_apply, modQuotModule_smul hπ_surj hπ_ker hϖ,
          modQuotModule_smul hπ_surj hπ_ker hϖ]; exact f.map_smul a q⟩
      exact Or.imp (fun (h : fK = 0) ↦ LinearMap.ext fun q ↦ DFunLike.congr_fun h q)
        (fun (h : fK = 1) ↦ LinearMap.ext fun q ↦ DFunLike.congr_fun h q)
        (hK fK (LinearMap.ext fun q ↦ DFunLike.congr_fun hf q))
  rw [← hQP, ← hRQ, TauCeti.isIndecomposableModule_iff_nontrivial_and_forall_isIdempotentElem,
    TauCeti.isIndecomposableModule_iff_nontrivial_and_forall_isIdempotentElem]
  let _ := Fintype.ofFinite G; let _ : Module.Finite R R[G] := .of_basis (MonoidAlgebra.basis G R)
  have : Module.Finite R P' := .trans R[G] P'
  have : IsAdicComplete (Ideal.span {ϖ}) R := by rwa [← hϖ.maximalIdeal_eq]
  have : IsAdicComplete (Ideal.span {ϖ}) (Module.End R[G] P') := .of_finite _ _
  have hjac : IsLocalRing.maximalIdeal R ≤ Ring.jacobson R :=
    (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge
  constructor
  · rintro ⟨hnt, hidem⟩
    refine ⟨Submodule.Quotient.nontrivial_iff.mpr fun htop ↦ ?_, fun ebar hebar ↦ ?_⟩
    · exact Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator (R := R) (M := P')
        (hjac.trans (Ideal.jacobson_bot (R := R) ▸ Ideal.jacobson_mono bot_le))
        (le_antisymm (fun x _ ↦ (mem_span_algebraMap_smul_iff_mem_maximalIdeal_smul hϖ x).mp
          (by rw [htop]; trivial)) le_top)
    · obtain ⟨e, he, rfl⟩ := TauCeti.exists_isIdempotentElem_endMapQ_eq (R := R) (A := R[G])
        (N := P') ϖ hebar
      exact (hidem e he).imp (fun h ↦ by rw [h, map_zero]) (fun h ↦ by rw [h, map_one])
  · rintro ⟨hntQ, hidemQ⟩
    have hzero (e : Module.End R[G] P') (he : IsIdempotentElem e)
        (h0 : Ideal.endMapQ I P' e = 0) : e = 0 := by
      let N : Submodule R P' := LinearMap.range (e.restrictScalars R)
      have hNbot : N = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson _ N
        (Module.Finite.iff_fg.mp (Module.Finite.range (e.restrictScalars R))) (by
          rintro _ ⟨x, rfl⟩
          have hmk0 : Submodule.Quotient.mk (p := I • (⊤ : Submodule R[G] P')) (e x) = 0 := by
            rw [← Ideal.endMapQ_mk I P' e x, h0, LinearMap.zero_apply]
          obtain ⟨y, _, hy⟩ := (Submodule.mem_span_algebraMap_smul_iff ⊤ ϖ).mp
            ((Submodule.Quotient.mk_eq_zero _).mp hmk0)
          change e x ∈ IsLocalRing.maximalIdeal R • N
          rw [show e x = ϖ • e y by
            rw [← DFunLike.congr_fun he x, mul_apply_eq_comp, ← hy, LinearMap.map_smul_of_tower]]
          exact Submodule.smul_mem_smul
            (hϖ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self ϖ) ⟨y, rfl⟩) hjac
      exact LinearMap.ext fun x ↦ by have hx : e x ∈ N := ⟨x, rfl⟩; rwa [hNbot] at hx
    refine ⟨(Submodule.mkQ_surjective (I • (⊤ : Submodule R[G] P'))).nontrivial, fun e he ↦ ?_⟩
    exact (hidemQ (Ideal.endMapQ I P' e) (he.map _)).imp (hzero e he) fun h1 ↦
      (sub_eq_zero.mp (hzero (1 - e) he.one_sub (by rw [map_sub, map_one, h1, sub_self]))).symm

section SplitVars

variable {P' Q' P Q : Type u}
  [AddCommGroup P'] [Module R P'] [Module R[G] P'] [IsScalarTower R R[G] P']
  [Module.Projective R[G] P']
  [AddCommGroup Q'] [Module R Q'] [Module R[G] Q'] [IsScalarTower R R[G] Q']
  [Module.Finite R[G] Q'] [Module.Projective R[G] Q']
  [AddCommGroup P] [Module k[G] P] [AddCommGroup Q] [Module k[G] Q]
  (hπ_surj : Surjective (algebraMap R k))
  (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
  (eP : (Representation.baseChange k
    (Representation.ofModule' (k := R) (G := G) P')).asModule ≃ₗ[k[G]] P)
  (eQ : (Representation.baseChange k
    (Representation.ofModule' (k := R) (G := G) Q')).asModule ≃ₗ[k[G]] Q)
  (hsplit : ∃ (i : Q →ₗ[k[G]] P) (r : P →ₗ[k[G]] Q), r ∘ₗ i = LinearMap.id)

include hπ_surj hπ_ker eP eQ hsplit

/-- **Direct-summand lifting for projective modules over a DVR (Serre §14.4, Lemma 7(3)).**
If projective $R[G]$-modules $P', Q'$ with $Q'$ finitely generated reduce modulo $\mathfrak{m}_R$
to $P, Q$ over $k[G]$ and $Q$ is a $k[G]$-direct summand of $P$, then $Q'$ is an $R[G]$-direct
summand of $P'$. -/
theorem exists_split_of_reduction_split :
    ∃ (iR : Q' →ₗ[R[G]] P') (rR : P' →ₗ[R[G]] Q'), rR ∘ₗ iR = LinearMap.id := by
  obtain ⟨i, r, hri⟩ := hsplit; obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  let π := MonoidAlgebra.mapRingHom G (algebraMap R k)
  let I : Ideal R[G] := Ideal.span {algebraMap R R[G] ϖ}
  let _ : Module R[G] P := Module.compHom P π; let _ : Module R[G] Q := Module.compHom Q π
  let _ : Module k[G] (P' ⧸ I • (⊤ : Submodule R[G] P')) := modQuotModule hπ_surj hπ_ker hϖ P'
  let _ : Module k[G] (Q' ⧸ I • (⊤ : Submodule R[G] Q')) := modQuotModule hπ_surj hπ_ker hϖ Q'
  let θP := (quotientEquivBaseChange hπ_surj hπ_ker hϖ P').trans eP
  let θQ := (quotientEquivBaseChange hπ_surj hπ_ker hϖ Q').trans eQ
  let qP : P' →ₗ[R[G]] P := ⟨⟨fun x ↦ θP (Submodule.Quotient.mk x),
    fun _ _ ↦ by rw [Submodule.Quotient.mk_add, map_add]⟩, fun a x ↦ by
      change θP (Submodule.Quotient.mk (a • x)) = π a • θP (Submodule.Quotient.mk x)
      rw [Submodule.Quotient.mk_smul, ← modQuotModule_smul hπ_surj hπ_ker hϖ, θP.map_smul]⟩
  let qQ : Q' →ₗ[R[G]] Q := ⟨⟨fun x ↦ θQ (Submodule.Quotient.mk x),
    fun _ _ ↦ by rw [Submodule.Quotient.mk_add, map_add]⟩, fun a x ↦ by
      change θQ (Submodule.Quotient.mk (a • x)) = π a • θQ (Submodule.Quotient.mk x)
      rw [Submodule.Quotient.mk_smul, ← modQuotModule_smul hπ_surj hπ_ker hϖ, θQ.map_smul]⟩
  let i' : Q →ₗ[R[G]] P := ⟨⟨i, i.map_add⟩, fun a x ↦ i.map_smul (π a) x⟩
  let r' : P →ₗ[R[G]] Q := ⟨⟨r, r.map_add⟩, fun a x ↦ r.map_smul (π a) x⟩
  obtain ⟨iR, hiR⟩ := Module.projective_lifting_property qP (i' ∘ₗ qQ)
    (θP.surjective.comp (Submodule.Quotient.mk_surjective _))
  obtain ⟨rR, hrR⟩ := Module.projective_lifting_property qQ (r' ∘ₗ qP)
    (θQ.surjective.comp (Submodule.Quotient.mk_surjective _))
  let u : Q' →ₗ[R[G]] Q' := rR ∘ₗ iR
  have hu_mod (x : Q') : x - u x ∈ IsLocalRing.maximalIdeal R • (⊤ : Submodule R Q') := by
    rw [← mem_span_algebraMap_smul_iff_mem_maximalIdeal_smul (G := G) hϖ,
      ← Submodule.Quotient.mk_eq_zero]
    apply θQ.injective; rw [map_zero]; change qQ (x - rR (iR x)) = 0
    have h1 : qQ (rR (iR x)) = r (qP (iR x)) := LinearMap.congr_fun hrR (iR x)
    have h2 : qP (iR x) = i (qQ x) := LinearMap.congr_fun hiR x
    rw [map_sub, h1, h2, show r (i (qQ x)) = qQ x from LinearMap.congr_fun hri (qQ x), sub_self]
  let _ := Fintype.ofFinite G; let _ : Module.Finite R R[G] := .of_basis (MonoidAlgebra.basis G R)
  have : Module.Finite R Q' := .trans R[G] Q'
  have : IsNoetherian R[G] Q' := isNoetherian_of_tower R inferInstance
  let uEquiv := LinearEquiv.ofBijective u <|
    IsNoetherian.bijective_of_surjective_endomorphism u fun x ↦
      Submodule.le_of_le_smul_of_le_jacobson (N := LinearMap.range (u.restrictScalars R))
        Module.Finite.fg_top (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge
        (fun y _ ↦ by
          rw [← add_sub_cancel (u y) y]; exact Submodule.add_mem_sup ⟨y, rfl⟩ (hu_mod y))
        (Submodule.mem_top : x ∈ ⊤)
  exact ⟨iR, uEquiv.symm.toLinearMap ∘ₗ rR, LinearMap.ext fun x ↦ uEquiv.symm_apply_apply x⟩

/-- **Generic-fiber direct-summand lifting (Serre §14.4, Lemma 7(3)).** Under the hypotheses of
`exists_split_of_reduction_split`, for any commutative $R$-algebra $K$, $K \otimes_R Q'$ is a
$K[G]$-direct summand of $K \otimes_R P'$. -/
theorem exists_generic_split_of_reduction_split [CommRing K] [Algebra R K] :
    ∃ (iK : (Representation.baseChange K
          (Representation.ofModule' (k := R) (G := G) Q')).asModule →ₗ[K[G]]
        (Representation.baseChange K (Representation.ofModule' (k := R) (G := G) P')).asModule)
      (rK : (Representation.baseChange K
          (Representation.ofModule' (k := R) (G := G) P')).asModule →ₗ[K[G]]
        (Representation.baseChange K (Representation.ofModule' (k := R) (G := G) Q')).asModule),
      rK ∘ₗ iK = LinearMap.id :=
  exists_baseChange_split_of_split
    (exists_split_of_reduction_split hπ_surj hπ_ker eP eQ hsplit)

end SplitVars

end DVRProjectiveLifting

section WittProjectiveLifting

variable {p : ℕ} [Fact p.Prime] {k G : Type u} [Field k] [CharP k p] [PerfectRing k p]
  [Algebra (WittVector p k) k] [Group G] [Finite G]

/-- **Witt-vector projective lifting.** Over a perfect field $k$ of prime characteristic $p$, every
finitely generated projective $k[G]$-module lifts to a finitely generated projective
$W(k)[G]$-module reducing to $P$ along `WittVector.constantCoeff`. -/
theorem exists_projective_lift_wittVector
    (hAlg : algebraMap (WittVector p k) k = WittVector.constantCoeff)
    (P : Type u) [AddCommGroup P] [Module k[G] P] [Module.Finite k[G] P]
    [Module.Projective k[G] P] :
    ∃ (P' : Type u) (_ : AddCommGroup P') (_ : Module (WittVector p k) P')
      (_ : Module (WittVector p k)[G] P')
      (_ : IsScalarTower (WittVector p k) (WittVector p k)[G] P'),
      Module.Finite (WittVector p k)[G] P' ∧ Module.Projective (WittVector p k)[G] P' ∧
      Module.Finite (WittVector p k) P' ∧ Module.Free (WittVector p k) P' ∧
      Nonempty ((Representation.baseChange k
        (Representation.ofModule' (k := WittVector p k) (G := G) P')).asModule ≃ₗ[k[G]] P) := by
  have := wittVector_isAdicComplete_maximalIdeal p k
  exact exists_projective_lift (R := WittVector p k) (k := k) (G := G)
    (hAlg ▸ WittVector.constantCoeff_surjective p)
    (hAlg ▸ wittVector_ker_constantCoeff_eq_maximalIdeal p k) P

section WittSplitVars

variable {P' Q' P Q : Type u}
  [AddCommGroup P'] [Module (WittVector p k) P'] [Module (WittVector p k)[G] P']
  [IsScalarTower (WittVector p k) (WittVector p k)[G] P'] [Module.Projective (WittVector p k)[G] P']
  [AddCommGroup P] [Module k[G] P]
  (hAlg : algebraMap (WittVector p k) k = WittVector.constantCoeff)
  (eP : (Representation.baseChange k
    (Representation.ofModule' (k := WittVector p k) (G := G) P')).asModule ≃ₗ[k[G]] P)

include hAlg eP in
/-- **Witt-vector indecomposability preservation.** A finitely generated projective
$W(k)[G]$-module is indecomposable iff its reduction modulo $p$ over $k[G]$ is indecomposable. -/
theorem isIndecomposableModule_iff_reduction_wittVector [Module.Finite (WittVector p k)[G] P'] :
    TauCeti.IsIndecomposableModule (WittVector p k)[G] P' ↔
      TauCeti.IsIndecomposableModule k[G] P := by
  have := wittVector_isAdicComplete_maximalIdeal p k
  exact isIndecomposableModule_iff_reduction (R := WittVector p k) (k := k) (G := G)
    (hAlg ▸ WittVector.constantCoeff_surjective p)
    (hAlg ▸ wittVector_ker_constantCoeff_eq_maximalIdeal p k) eP

variable [AddCommGroup Q'] [Module (WittVector p k) Q'] [Module (WittVector p k)[G] Q']
  [IsScalarTower (WittVector p k) (WittVector p k)[G] Q']
  [Module.Finite (WittVector p k)[G] Q'] [Module.Projective (WittVector p k)[G] Q']
  [AddCommGroup Q] [Module k[G] Q]
  (eQ : (Representation.baseChange k
    (Representation.ofModule' (k := WittVector p k) (G := G) Q')).asModule ≃ₗ[k[G]] Q)
  (hsplit : ∃ (i : Q →ₗ[k[G]] P) (r : P →ₗ[k[G]] Q), r ∘ₗ i = LinearMap.id)

include hAlg eP eQ hsplit

/-- **Witt-vector direct-summand lifting.** Any $k[G]$-direct summand relation between the
reductions of projective $W(k)[G]$-modules lifts to a $W(k)[G]$-direct summand relation. -/
theorem exists_split_wittVector_of_reduction_split :
    ∃ (iW : Q' →ₗ[(WittVector p k)[G]] P') (rW : P' →ₗ[(WittVector p k)[G]] Q'),
      rW ∘ₗ iW = LinearMap.id :=
  exists_split_of_reduction_split (R := WittVector p k) (k := k) (G := G)
    (hAlg ▸ WittVector.constantCoeff_surjective p)
    (hAlg ▸ wittVector_ker_constantCoeff_eq_maximalIdeal p k) eP eQ hsplit

/-- **Witt-vector generic-fiber direct-summand lifting (Serre §14.4, Lemma 7(3)).** If the
reduction of a finitely generated projective $W(k)[G]$-module $Q'$ is a $k[G]$-direct summand of
the reduction of a projective $W(k)[G]$-module $P'$, then over $K = \mathrm{Frac}(W(k))$,
$K \otimes_{W(k)} Q'$ is a $K[G]$-direct summand of $K \otimes_{W(k)} P'$. -/
theorem exists_generic_split_wittVector_of_reduction_split :
    ∃ (iK : (Representation.baseChange (FractionRing (WittVector p k))
          (Representation.ofModule' (k := WittVector p k) (G := G) Q')).asModule
        →ₗ[(FractionRing (WittVector p k))[G]]
        (Representation.baseChange (FractionRing (WittVector p k))
          (Representation.ofModule' (k := WittVector p k) (G := G) P')).asModule)
      (rK : (Representation.baseChange (FractionRing (WittVector p k))
          (Representation.ofModule' (k := WittVector p k) (G := G) P')).asModule
        →ₗ[(FractionRing (WittVector p k))[G]]
        (Representation.baseChange (FractionRing (WittVector p k))
          (Representation.ofModule' (k := WittVector p k) (G := G) Q')).asModule),
      rK ∘ₗ iK = LinearMap.id :=
  exists_generic_split_of_reduction_split
    (R := WittVector p k) (K := FractionRing (WittVector p k)) (k := k) (G := G)
    (hAlg ▸ WittVector.constantCoeff_surjective p)
    (hAlg ▸ wittVector_ker_constantCoeff_eq_maximalIdeal p k) eP eQ hsplit

end WittSplitVars

end WittProjectiveLifting

/-! ### Part 3: Every Ordinary Irreducible Occurs in the Generic Fiber of Some PIM -/

section OrdinaryInPIM

variable {R K k G : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
  [Field k] [Algebra R k] [Group G] [Finite G]

/-- **Every ordinary irreducible occurs in the generic fiber of a PIM (Serre §15.4, Lemma 7(4)).**
Over an $\mathfrak{m}_R$-adically complete DVR $R$ with char.-$0$ fraction field $K$ and residue
field $k$, every finite-dimensional simple $K[G]$-module $V$ is a $K[G]$-direct summand of
$K \otimes_R P'$ for some finitely generated projective indecomposable $R[G]$-module $P'$ (whose
reduction $k \otimes_R P'$ is also indecomposable). -/
theorem exists_pim_lift_split_of_isSimpleModule
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    (V : Type u) [AddCommGroup V] [Module K V] [Module K[G] V] [IsScalarTower K K[G] V]
    [Module.Finite K V] [IsSimpleModule K[G] V] :
    ∃ (P' : Type u) (_ : AddCommGroup P') (_ : Module R P') (_ : Module R[G] P')
      (_ : IsScalarTower R R[G] P'),
      Module.Finite R[G] P' ∧ Module.Projective R[G] P' ∧ Module.Finite R P' ∧ Module.Free R P' ∧
      TauCeti.IsIndecomposableModule R[G] P' ∧
      TauCeti.IsIndecomposableModule k[G]
        (Representation.baseChange k (Representation.ofModule' (k := R) (G := G) P')).asModule ∧
      ∃ (ι : V →ₗ[K[G]]
          (Representation.baseChange K (Representation.ofModule' (k := R) (G := G) P')).asModule)
        (π : (Representation.baseChange K
            (Representation.ofModule' (k := R) (G := G) P')).asModule →ₗ[K[G]] V),
        π ∘ₗ ι = LinearMap.id := by
  let _ : Module R V := Module.compHom V (algebraMap R K)
  have : IsScalarTower R K V := IsScalarTower.of_compHom R K V
  obtain ⟨L, -, hLfin, hLfree, ⟨eLV⟩⟩ := TauCeti.exists_stableLattice_of_finiteDimensional (R := R)
    (Representation.ofModule' (k := K) (G := G) V)
  let _ : Module.Finite R L.toSubmodule := hLfin; let _ : Module.Free R L.toSubmodule := hLfree
  let Lmod := L.toRepresentation.asModule
  have : Module.Free R Lmod := Module.Free.of_equiv L.toRepresentation.asModuleEquiv.symm
  let eL_rep := TauCeti.Representation.equivOfAsModuleLinearEquiv
    (TauCeti.Representation.ofModule'AsModuleEquiv (k := R) (G := G) Lmod)
  let eK_L : (Representation.baseChange K
      (Representation.ofModule' (k := R) (G := G) Lmod)).asModule ≃ₗ[K[G]] V :=
    (TauCeti.Representation.asModuleLinearEquivOfEquiv ((eL_rep.baseChange K).trans eLV)).trans
      (TauCeti.Representation.ofModule'AsModuleEquiv (k := K) (G := G) V)
  let Lk := (Representation.baseChange k (Representation.ofModule' (k := R) (G := G) Lmod)).asModule
  have : Module.Finite k[G] Lk := Module.Finite.of_restrictScalars_finite k k[G] Lk
  have : Nontrivial V := IsSimpleModule.nontrivial K[G] V
  have : Nontrivial Lk := Module.nontrivial_of_finrank_pos (by
    have hV_pos : 0 < Module.finrank K V := Module.finrank_pos
    have h1 : Module.finrank K (K ⊗[R] Lmod) = Module.finrank R Lmod := Module.finrank_baseChange
    have h2 : Module.finrank K (K ⊗[R] Lmod) = Module.finrank K V :=
      ((Representation.baseChange K _).asModuleEquiv.symm.trans (eK_L.restrictScalars K)).finrank_eq
    rw [(Representation.baseChange k _).asModuleEquiv.finrank_eq, Module.finrank_baseChange]; omega)
  obtain ⟨M, hM_coatom, -⟩ :=
    (IsCoatomic.eq_top_or_exists_le_coatom (⊥ : Submodule k[G] Lk)).resolve_left bot_ne_top
  let S := Lk ⧸ M; have : IsSimpleModule k[G] S := isSimpleModule_iff_isCoatom.mpr hM_coatom
  have : Module.Finite k[G] S := Module.Finite.of_surjective M.mkQ M.mkQ_surjective
  let _ := Fintype.ofFinite G; let _ : Module.Finite k k[G] := .of_basis (MonoidAlgebra.basis G k)
  obtain ⟨Psub, hcov⟩ := TauCeti.exists_isProjectiveCover_of_finite k k[G] S
  let P := ↥Psub
  have : Module.Projective k[G] P := hcov.projective; have : Module.Finite k[G] P := hcov.finite
  have hP_indec : TauCeti.IsIndecomposableModule k[G] P := hcov.isIndecomposableModule
  obtain ⟨f, hf⟩ := Module.projective_lifting_property M.mkQ
    (Finsupp.linearCombination k[G] id ∘ₗ Psub.subtype) M.mkQ_surjective
  have hf_ne : f ≠ 0 := fun hf0 ↦ by
    have : Nontrivial S := IsSimpleModule.nontrivial k[G] S
    obtain ⟨s, hs⟩ := exists_ne (0 : S); obtain ⟨x, hx⟩ := hcov.surjective s
    have hfx := LinearMap.congr_fun hf x
    rw [hf0, LinearMap.comp_apply, LinearMap.zero_apply, map_zero, hx] at hfx; exact hs hfx.symm
  obtain ⟨P', _, _, _, _, hP'_fin, hP'_proj, hP'_finR, hP'_freeR, ⟨ePk⟩⟩ :=
    exists_projective_lift (R := R) (k := k) (G := G) hπ_surj hπ_ker P
  let P'_obj : (TauCeti.finiteProjectiveModules R[G]).FullSubcategory :=
    ⟨ModuleCat.of R[G] P', TauCeti.finiteProjectiveModules_iff.mpr ⟨hP'_fin, hP'_proj⟩⟩
  have hgen := TauCeti.finrank_linearMap_generic_eq (R := R) (K := K) (G := G) P'_obj Lmod
  have hred := TauCeti.finrank_linearMap_reduction_eq (R := R) (k := k) (G := G)
    hπ_surj hπ_ker P'_obj Lmod
  let eHomk := LinearEquiv.congrLeft Lk k
    ((balancedExtensionEquivBaseChangeAsModule (R := R) (G := G) k P').trans ePk)
  have : Module.Finite k P := .trans k[G] P
  have : Module.Finite k (P →ₗ[k[G]] Lk) := Module.Finite.of_injective
    (LinearMap.mk ⟨LinearMap.restrictScalars k, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl :
      (P →ₗ[k[G]] Lk) →ₗ[k] (P →ₗ[k] Lk)) fun _ _ h ↦ LinearMap.ext fun x ↦ LinearMap.congr_fun h x
  let ePK := balancedExtensionEquivBaseChangeAsModule (R := R) (G := G) K P'
  let eHomK : (TauCeti.BalancedExtension (MonoidAlgebra.mapRingHom G (algebraMap R K)) P' →ₗ[K[G]]
        (Representation.baseChange K (Representation.ofModule' (k := R) (G := G) Lmod)).asModule)
      ≃ₗ[K] ((Representation.baseChange K
        (Representation.ofModule' (k := R) (G := G) P')).asModule →ₗ[K[G]] V) :=
    { toFun := fun g ↦ eK_L.toLinearMap ∘ₗ g ∘ₗ ePK.symm.toLinearMap
      invFun := fun g ↦ eK_L.symm.toLinearMap ∘ₗ g ∘ₗ ePK.toLinearMap
      left_inv := fun _ ↦ LinearMap.ext fun _ ↦ by simp
      right_inv := fun _ ↦ LinearMap.ext fun _ ↦ by simp
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.smul_apply,
          RingHom.id_apply, LinearMap.map_smul_of_tower] }
  have hHomK_pos : 0 < Module.finrank K ((Representation.baseChange K
        (Representation.ofModule' (k := R) (G := G) P')).asModule →ₗ[K[G]] V) := by
    rw [← eHomK.finrank_eq, hgen, ← hred, eHomk.finrank_eq]
    exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨f, hf_ne⟩
  have := Module.nontrivial_of_finrank_pos hHomK_pos
  obtain ⟨φ, hφ_ne⟩ := exists_ne (0 : (Representation.baseChange K
    (Representation.ofModule' (k := R) (G := G) P')).asModule →ₗ[K[G]] V)
  have hφ_surj : Surjective φ := by
    rw [← LinearMap.range_eq_top]
    exact (IsSimpleOrder.eq_bot_or_eq_top (LinearMap.range φ)).resolve_left
      (by rwa [LinearMap.range_eq_bot])
  have : NeZero (Nat.card G : K) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  obtain ⟨C, hC⟩ := MonoidAlgebra.Submodule.exists_isCompl (LinearMap.ker φ)
  let eC := LinearEquiv.ofBijective (φ ∘ₗ C.subtype)
    ⟨by rw [← LinearMap.ker_eq_bot, eq_bot_iff]; rintro ⟨x, hx⟩ h0
        have hxbot : x ∈ LinearMap.ker φ ⊓ C := ⟨h0, hx⟩
        rw [hC.inf_eq_bot] at hxbot; exact Subtype.ext hxbot,
     fun v ↦ by
        obtain ⟨w, rfl⟩ := hφ_surj v
        obtain ⟨a, ha, c, hc, rfl⟩ :=
          Submodule.mem_sup.mp (hC.sup_eq_top.symm ▸ (Submodule.mem_top : w ∈ ⊤))
        exact ⟨⟨c, hc⟩, by simp [LinearMap.mem_ker.mp ha]⟩⟩
  exact ⟨P', inferInstance, inferInstance, inferInstance, inferInstance, hP'_fin, hP'_proj,
    hP'_finR, hP'_freeR, (isIndecomposableModule_iff_reduction hπ_surj hπ_ker ePk).mpr hP_indec,
    hP_indec.of_linearEquiv ePk.symm, C.subtype ∘ₗ eC.symm.toLinearMap, φ,
    LinearMap.ext fun v ↦ eC.apply_symm_apply v⟩

end OrdinaryInPIM

section OrdinaryInPIMWitt

variable {p : ℕ} [Fact p.Prime] {k G : Type u} [Field k] [CharP k p] [PerfectRing k p]
  [Algebra (WittVector p k) k] [Group G] [Finite G]

/-- **Witt-vector specialization of Serre §15.4, Lemma 7(4).** Over a perfect field $k$ of char.
$p$, every finite-dimensional simple $\mathrm{Frac}(W(k))[G]$-module $V$ occurs as a direct summand
of $\mathrm{Frac}(W(k)) \otimes_{W(k)} P'$ for some finitely generated PIM $P'$ over $W(k)[G]$. -/
theorem exists_pim_lift_split_of_isSimpleModule_wittVector
    (hAlg : algebraMap (WittVector p k) k = WittVector.constantCoeff)
    (V : Type u) [AddCommGroup V] [Module (FractionRing (WittVector p k)) V]
    [Module (FractionRing (WittVector p k))[G] V]
    [IsScalarTower (FractionRing (WittVector p k)) (FractionRing (WittVector p k))[G] V]
    [Module.Finite (FractionRing (WittVector p k)) V]
    [IsSimpleModule (FractionRing (WittVector p k))[G] V] :
    ∃ (P' : Type u) (_ : AddCommGroup P') (_ : Module (WittVector p k) P')
      (_ : Module (WittVector p k)[G] P')
      (_ : IsScalarTower (WittVector p k) (WittVector p k)[G] P'),
      Module.Finite (WittVector p k)[G] P' ∧ Module.Projective (WittVector p k)[G] P' ∧
      Module.Finite (WittVector p k) P' ∧ Module.Free (WittVector p k) P' ∧
      TauCeti.IsIndecomposableModule (WittVector p k)[G] P' ∧
      TauCeti.IsIndecomposableModule k[G]
        (Representation.baseChange k
          (Representation.ofModule' (k := WittVector p k) (G := G) P')).asModule ∧
      ∃ (ι : V →ₗ[(FractionRing (WittVector p k))[G]]
          (Representation.baseChange (FractionRing (WittVector p k))
            (Representation.ofModule' (k := WittVector p k) (G := G) P')).asModule)
        (π : (Representation.baseChange (FractionRing (WittVector p k))
            (Representation.ofModule' (k := WittVector p k) (G := G) P')).asModule
          →ₗ[(FractionRing (WittVector p k))[G]] V),
        π ∘ₗ ι = LinearMap.id := by
  have := wittVector_isAdicComplete_maximalIdeal p k; have := wittVector_fractionRing_charZero p k
  exact exists_pim_lift_split_of_isSimpleModule
    (R := WittVector p k) (K := FractionRing (WittVector p k)) (k := k) (G := G)
    (hAlg ▸ WittVector.constantCoeff_surjective p)
    (hAlg ▸ wittVector_ker_constantCoeff_eq_maximalIdeal p k) V

end OrdinaryInPIMWitt

/-! ### Part 4: Brauer's Defect-Zero Criterion -/

section DefectZero

variable {R K k : Type u} {G : Type v} [CommRing R] [IsDomain R]
  [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
  [Field k] [Algebra R k] [Group G]

private noncomputable def traceGroupSection [Fintype G] {S W : Type u} [CommRing S]
    [AddCommGroup W] [Module S W] (α : S) (ρ : Representation S G W) : (W →ₗ[S] W) →ₗ[S] S[G] where
  toFun x := α • ∑ g : G, LinearMap.trace S W (ρ g⁻¹ ∘ₗ x) • MonoidAlgebra.single g (1 : S)
  map_add' _ _ := by
    simp only [LinearMap.comp_add, map_add, add_smul, Finset.sum_add_distrib, smul_add]
  map_smul' s _ := by
    simp only [RingHom.id_apply, LinearMap.comp_smul, map_smul, smul_assoc, ← Finset.smul_sum,
      smul_comm α s]

private lemma traceGroupSection_mul_left [Fintype G] {S W : Type u} [CommRing S]
    [AddCommGroup W] [Module S W] (α : S) (ρ : Representation S G W) (b : S[G]) (x : W →ₗ[S] W) :
    b * traceGroupSection α ρ x = traceGroupSection α ρ (ρ.asAlgebraHom b ∘ₗ x) := by
  induction b using MonoidAlgebra.induction_on with
  | of h =>
    change MonoidAlgebra.single h (1 : S) *
        (α • ∑ g : G, LinearMap.trace S W (ρ g⁻¹ ∘ₗ x) • MonoidAlgebra.single g (1 : S)) =
      α • ∑ g : G, LinearMap.trace S W (ρ g⁻¹ ∘ₗ (ρ.asAlgebraHom (MonoidAlgebra.of S G h) ∘ₗ x)) •
        MonoidAlgebra.single g (1 : S)
    rw [Representation.asAlgebraHom_of, mul_smul_comm, Finset.mul_sum]; congr 1
    refine Fintype.sum_bijective (h * ·) (Group.mulLeft_bijective h) _ _ fun g ↦ ?_
    rw [mul_smul_comm, MonoidAlgebra.single_mul_single, one_mul]; congr 2
    have hh : ρ h⁻¹ ∘ₗ ρ h = LinearMap.id := by
      rw [← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
    rw [mul_inv_rev, map_mul, Module.End.mul_eq_comp, LinearMap.comp_assoc]; congr 1
    rw [← LinearMap.comp_assoc, hh, LinearMap.id_comp]
  | add _ _ h₁ h₂ => rw [add_mul, h₁, h₂, map_add, LinearMap.add_comp, map_add]
  | smul _ _ hb => rw [smul_mul_assoc, hb, map_smul, LinearMap.smul_comp, map_smul]

private lemma sum_conj_eq_trace_smul_id [Fintype G]
    {V : Type u} [AddCommGroup V] [Module K V] [Module K[G] V] [IsScalarTower K K[G] V]
    [Module.Finite K V] (hV_pos : 0 < Module.finrank K V)
    (hEnd : ∀ f : V →ₗ[K[G]] V, ∃ c : K, f = c • LinearMap.id)
    {uK : K} (huK : uK * (Module.finrank K V : K) = (Nat.card G : K)) (y : V →ₗ[K] V) :
    (∑ g : G, Representation.ofModule' (k := K) (G := G) V g ∘ₗ y ∘ₗ
        Representation.ofModule' (k := K) (G := G) V g⁻¹) =
      (uK * LinearMap.trace K V y) • LinearMap.id := by
  let ρ := Representation.ofModule' (k := K) (G := G) V
  let Φ : V →ₗ[K] V := ∑ g : G, ρ g ∘ₗ y ∘ₗ ρ g⁻¹
  have hΦ_comm (h : G) : ρ h ∘ₗ Φ = Φ ∘ₗ ρ h := LinearMap.ext fun v ↦ by
    simp only [Φ, LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
    refine Fintype.sum_bijective (h * ·) (Group.mulLeft_bijective h) _ _ fun g ↦ ?_
    have h1 : ρ h (ρ g (y (ρ g⁻¹ v))) = ρ (h * g) (y (ρ g⁻¹ v)) := by rw [map_mul]; rfl
    have h2 : ρ (h * g)⁻¹ (ρ h v) = ρ g⁻¹ v := by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_rev, inv_mul_cancel_right]
    rw [h1, h2]
  obtain ⟨c, hc⟩ := hEnd
    { toFun := Φ, map_add' := Φ.map_add
      map_smul' := fun b v ↦ by
        rw [RingHom.id_apply]
        induction b using MonoidAlgebra.induction_on with
        | of h =>
          have h1 : MonoidAlgebra.of K G h • v = ρ h v := by simp [ρ, MonoidAlgebra.of_apply]
          have h2 : MonoidAlgebra.of K G h • Φ v = ρ h (Φ v) := by simp [ρ, MonoidAlgebra.of_apply]
          rw [h1, h2]; exact (LinearMap.congr_fun (hΦ_comm h) v).symm
        | add _ _ hb₁ hb₂ => rw [add_smul, map_add, hb₁, hb₂, add_smul]
        | smul _ _ hb => rw [smul_assoc, map_smul, hb, smul_assoc] }
  have hΦ_eq : Φ = c • LinearMap.id := LinearMap.ext fun v ↦ LinearMap.congr_fun hc v
  have htr_lhs : LinearMap.trace K V Φ = (Nat.card G : K) * LinearMap.trace K V y := by
    simp only [Φ, map_sum]
    have hterm (g : G) : LinearMap.trace K V (ρ g ∘ₗ y ∘ₗ ρ g⁻¹) = LinearMap.trace K V y := by
      have hg : ρ g⁻¹ ∘ₗ ρ g = LinearMap.id := by
        rw [← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
      rw [LinearMap.trace_comp_comm' (y ∘ₗ ρ g⁻¹) (ρ g), LinearMap.comp_assoc, hg,
        LinearMap.comp_id]
    simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card]
  have htr_rhs : LinearMap.trace K V Φ = c * (Module.finrank K V : K) := by
    rw [hΦ_eq, map_smul, LinearMap.trace_id, smul_eq_mul]
  have hc_eq : c = uK * LinearMap.trace K V y :=
    mul_right_cancel₀ (Nat.cast_ne_zero.mpr hV_pos.ne') (by rw [← htr_rhs, htr_lhs, ← huK]; ring)
  rwa [hc_eq] at hΦ_eq

private lemma asAlgebraHom_traceGroupSection_eq_id [Fintype G]
    {V : Type u} [AddCommGroup V] [Module K V] [Module K[G] V] [IsScalarTower K K[G] V]
    [Module.Finite K V] (hV_pos : 0 < Module.finrank K V)
    (hEnd : ∀ f : V →ₗ[K[G]] V, ∃ c : K, f = c • LinearMap.id)
    {uK : K} (huK_ne : uK ≠ 0) (huK : uK * (Module.finrank K V : K) = (Nat.card G : K))
    (x : V →ₗ[K] V) :
    (Representation.ofModule' (k := K) (G := G) V).asAlgebraHom
        (traceGroupSection uK⁻¹ (Representation.ofModule' (k := K) (G := G) V) x) = x := by
  let ρ := Representation.ofModule' (k := K) (G := G) V
  have hrank1 (φ : V →ₗ[K] K) (w : V) :
      ρ.asAlgebraHom (traceGroupSection uK⁻¹ ρ (φ.smulRight w)) = φ.smulRight w := by
    ext v
    have hcomp (g : G) : ρ g⁻¹ ∘ₗ φ.smulRight w = φ.smulRight (ρ g⁻¹ w) :=
      LinearMap.ext fun z ↦ by simp [LinearMap.smulRight_apply]
    have hact : ρ.asAlgebraHom (traceGroupSection uK⁻¹ ρ (φ.smulRight w)) v =
        uK⁻¹ • (∑ g : G, (ρ g ∘ₗ φ.smulRight v ∘ₗ ρ g⁻¹) w) := by
      simp only [traceGroupSection, LinearMap.coe_mk, AddHom.coe_mk, map_smul, map_sum,
        Representation.asAlgebraHom_single_one, LinearMap.smul_apply, LinearMap.sum_apply,
        LinearMap.comp_apply, hcomp, LinearMap.trace_smulRight, LinearMap.smulRight_apply, map_smul]
    rw [hact]
    have havg := LinearMap.congr_fun (sum_conj_eq_trace_smul_id hV_pos hEnd huK (φ.smulRight v)) w
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.trace_smulRight] at havg
    rw [havg, smul_smul, inv_mul_cancel_left₀ huK_ne, LinearMap.smulRight_apply]
  let b := Module.Free.chooseBasis K V
  have hx_eq : x = ∑ i, (b.coord i).smulRight (x (b i)) := LinearMap.ext fun v ↦ by
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply]
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, Module.Basis.coord_apply]
  change ρ.asAlgebraHom (traceGroupSection uK⁻¹ ρ x) = x
  conv_lhs => rw [hx_eq]; rw [map_sum, map_sum]
  conv_rhs => rw [hx_eq]
  exact Finset.sum_congr rfl fun i _ ↦ hrank1 (b.coord i) (x (b i))

omit [IsDomain R] in
private lemma baseChange_traceGroupSection_and_act [Fintype G]
    (S : Type u) [CommRing S] [Algebra R S]
    {L : Type u} [AddCommGroup L] [Module R L] [Module R[G] L] [IsScalarTower R R[G] L]
    [Module.Finite R L] [Module.Free R L] (α : R) (x : L →ₗ[R] L) :
    let ρL := Representation.ofModule' (k := R) (G := G) L
    let ρS := Representation.baseChange S ρL
    let ρW := Representation.ofModule' (k := S) (G := G) ρS.asModule
    let xS := ρS.asModuleEquiv.symm.toLinearMap ∘ₗ x.baseChange S ∘ₗ ρS.asModuleEquiv.toLinearMap
    MonoidAlgebra.mapRingHom G (algebraMap R S) (traceGroupSection α ρL x) =
        traceGroupSection (algebraMap R S α) ρW xS ∧
      ∀ (a : R[G]) (z : S ⊗[R] L),
        ρS.asModuleEquiv (ρW.asAlgebraHom (MonoidAlgebra.mapRingHom G (algebraMap R S) a)
          (ρS.asModuleEquiv.symm z)) = (ρL.asAlgebraHom a).baseChange S z := by
  intro ρL ρS ρW xS
  have hρW (g : G) (z : S ⊗[R] L) : ρS.asModuleEquiv (ρW g (ρS.asModuleEquiv.symm z)) = ρS g z := by
    rw [TauCeti.Representation.ofModule'_apply, Representation.asModuleEquiv_map_smul,
      Representation.asAlgebraHom_single_one, LinearEquiv.apply_symm_apply]
  have hmap_alg (r : R) : MonoidAlgebra.mapRingHom G (algebraMap R S) (algebraMap R R[G] r) =
      algebraMap S S[G] (algebraMap R S r) := by ext g; simp
  refine ⟨?_, fun a ↦ ?_⟩
  · simp only [traceGroupSection, LinearMap.coe_mk, AddHom.coe_mk, Algebra.smul_def, map_mul,
      hmap_alg, map_sum]
    congr 1; refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [MonoidAlgebra.mapRingHom_single, map_one]; congr 2
    have hconj : ρW g⁻¹ ∘ₗ xS = ρS.asModuleEquiv.symm.conj ((ρL g⁻¹ ∘ₗ x).baseChange S) := by
      ext v; simp only [LinearMap.comp_apply, LinearEquiv.conj_apply, LinearEquiv.symm_symm,
        LinearEquiv.coe_toLinearMap, xS, LinearMap.baseChange_comp]
      apply ρS.asModuleEquiv.injective
      rw [hρW, ρS.asModuleEquiv.apply_symm_apply, Representation.baseChange_apply]
    rw [hconj, LinearMap.trace_conj', LinearMap.trace_baseChange]
  · induction a using MonoidAlgebra.induction_on with
    | of g =>
      intro z; simp only [MonoidAlgebra.of_apply, MonoidAlgebra.mapRingHom_single, map_one,
        Representation.asAlgebraHom_single_one]; rw [hρW, Representation.baseChange_apply]
    | add _ _ h₁ h₂ =>
      intro z; simp only [map_add, LinearMap.add_apply, LinearMap.baseChange_add, h₁, h₂]
    | smul r a ha =>
      intro z
      rw [show MonoidAlgebra.mapRingHom G (algebraMap R S) (r • a) =
          algebraMap R S r • MonoidAlgebra.mapRingHom G (algebraMap R S) a by
          rw [Algebra.smul_def, map_mul, hmap_alg, Algebra.smul_def],
        map_smul, LinearMap.smul_apply, map_smul, ha z, map_smul]; clear ha
      induction z using TensorProduct.inductionOn with
      | tmul c w =>
        rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, LinearMap.smul_apply,
          ← TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul, Algebra.smul_def]
      | add _ _ hz₁ hz₂ => simp only [map_add, smul_add, hz₁, hz₂]

section DefectZeroStatements

variable [Finite G] (L : Type u) [AddCommGroup L] [Module R L] [Module R[G] L]
  [IsScalarTower R R[G] L] [Module.Finite R L] [Module.Free R L]
  (hL_pos : 0 < Module.finrank R L)
  (hEnd : ∀ f : (Representation.baseChange K
      (Representation.ofModule' (k := R) (G := G) L)).asModule →ₗ[K[G]]
    (Representation.baseChange K
      (Representation.ofModule' (k := R) (G := G) L)).asModule,
    ∃ c : K, f = c • LinearMap.id)

include hL_pos hEnd

/-- **Brauer's defect-zero criterion (general domain form).** Over a domain $R$ with char.-$0$
fraction field $K$ and $R$-algebra field $k$, if a finite free $R$-lattice $L$ of rank $d > 0$ has
$\mathrm{End}_{K[G]}(K \otimes_R L) = K$ and $|G| = u d$ for $u \in R^\times$, then $k \otimes_R L$
is both simple and projective over $k[G]$. -/
theorem isSimpleModule_and_projective_of_defect_zero
    (hu : ∃ u : Rˣ, (u : R) * (Module.finrank R L : R) = (Nat.card G : R)) :
    IsSimpleModule k[G]
        (Representation.baseChange k (Representation.ofModule' (k := R) (G := G) L)).asModule ∧
      Module.Projective k[G]
        (Representation.baseChange k (Representation.ofModule' (k := R) (G := G) L)).asModule := by
  let _ := Fintype.ofFinite G; obtain ⟨u, hu_eq⟩ := hu; let α : R := (u⁻¹ : Rˣ)
  let ρL := Representation.ofModule' (k := R) (G := G) L
  let ρK := Representation.baseChange K ρL; let ρk := Representation.baseChange k ρL
  let V := ρK.asModule; let Lk := ρk.asModule
  have hV_dim : Module.finrank K V = Module.finrank R L := by
    rw [ρK.asModuleEquiv.finrank_eq, Module.finrank_baseChange]
  have huK_eq : algebraMap R K (u : R) * (Module.finrank K V : K) = (Nat.card G : K) := by
    rw [hV_dim]; simpa only [map_mul, map_natCast] using congrArg (algebraMap R K) hu_eq
  have huK_ne : algebraMap R K (u : R) ≠ 0 := fun h0 ↦
    Nat.card_pos.ne' (Nat.cast_eq_zero.mp (by rw [← huK_eq, h0, zero_mul]))
  have hαK : algebraMap R K α = (algebraMap R K (u : R))⁻¹ := by
    apply mul_left_cancel₀ huK_ne; rw [← map_mul, mul_inv_cancel₀ huK_ne]
    exact (congrArg (algebraMap R K) u.mul_inv).trans (map_one _)
  let bL := Module.Free.chooseBasis R L
  have hact_L (x : L →ₗ[R] L) : ρL.asAlgebraHom (traceGroupSection α ρL x) = x := by
    obtain ⟨hsec_K, hact_K⟩ := baseChange_traceGroupSection_and_act (R := R) (G := G) K α x
    have hKV := asAlgebraHom_traceGroupSection_eq_id (K := K) (G := G) (V := V)
      (hV_dim ▸ hL_pos) hEnd huK_ne huK_eq
      (ρK.asModuleEquiv.symm.toLinearMap ∘ₗ x.baseChange K ∘ₗ ρK.asModuleEquiv.toLinearMap)
    rw [← hαK, ← hsec_K] at hKV
    have hinj : Injective (fun w : L ↦ (1 : K) ⊗ₜ[R] w) := fun w₁ w₂ hw ↦
      bL.ext_elem fun i ↦ IsFractionRing.injective R K <| by
        simpa only [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one] using
          congrArg ((bL.baseChange K).repr · i) hw
    refine LinearMap.ext fun v ↦ hinj ?_
    have h1 := hact_K (traceGroupSection α ρL x) ((1 : K) ⊗ₜ[R] v)
    rw [congrArg ρK.asModuleEquiv
      (LinearMap.congr_fun hKV (ρK.asModuleEquiv.symm (1 ⊗ₜ[R] v)))] at h1
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
      LinearMap.baseChange_tmul] at h1; exact h1.symm
  let ρLk := Representation.ofModule' (k := k) (G := G) Lk
  let ā : (Lk →ₗ[k] Lk) →ₗ[k] k[G] := traceGroupSection (algebraMap R k α) ρLk
  have hā_bc (x : L →ₗ[R] L) :
      ρLk.asAlgebraHom (ā (ρk.asModuleEquiv.symm.toLinearMap ∘ₗ x.baseChange k ∘ₗ
        ρk.asModuleEquiv.toLinearMap)) =
      ρk.asModuleEquiv.symm.toLinearMap ∘ₗ x.baseChange k ∘ₗ ρk.asModuleEquiv.toLinearMap := by
    obtain ⟨hsec_k, hact_k⟩ := baseChange_traceGroupSection_and_act (R := R) (G := G) k α x
    rw [← hsec_k]; ext v; apply ρk.asModuleEquiv.injective
    have hv := hact_k (traceGroupSection α ρL x) (ρk.asModuleEquiv v)
    rw [ρk.asModuleEquiv.symm_apply_apply, hact_L x] at hv; exact hv
  have hā_act (y : Lk →ₗ[k] Lk) (v : Lk) : (ā y) • v = y v := by
    let bk := (bL.baseChange k).map ρk.asModuleEquiv.symm
    have hbk_i (i : _) : ρk.asModuleEquiv (bk i) = (1 : k) ⊗ₜ[R] bL i := by
      rw [Module.Basis.map_apply, LinearEquiv.apply_symm_apply, Module.Basis.baseChange_apply]
    have hy_eq : y = ∑ j, ∑ i, (bk.repr (y (bk i)) j) •
        (ρk.asModuleEquiv.symm.toLinearMap ∘ₗ ((bL.coord i).smulRight (bL j)).baseChange k ∘ₗ
          ρk.asModuleEquiv.toLinearMap) := bk.ext fun i₀ ↦ by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap]
      rw [← bk.sum_repr (y (bk i₀))]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single i₀]
      · rw [hbk_i, LinearMap.baseChange_tmul, LinearMap.smulRight_apply, Module.Basis.coord_apply,
          bL.repr_self, Finsupp.single_eq_same, one_smul, ← Module.Basis.baseChange_apply,
          ← Module.Basis.map_apply]
      · intro i _ hi
        rw [hbk_i, LinearMap.baseChange_tmul, LinearMap.smulRight_apply, Module.Basis.coord_apply,
          bL.repr_self, Finsupp.single_eq_of_ne hi, zero_smul, TensorProduct.tmul_zero,
          map_zero, smul_zero]
      · exact fun hi ↦ (hi (Finset.mem_univ i₀)).elim
    have hact_y : ρLk.asAlgebraHom (ā y) = y := by
      conv_lhs => rw [hy_eq]; rw [map_sum, map_sum]
      conv_rhs => rw [hy_eq]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [map_sum, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, map_smul, hā_bc]
    have h1 := LinearMap.congr_fun hact_y v
    rwa [TauCeti.Representation.asAlgebraHom_ofModule'_apply] at h1
  have hLk_nt : Nontrivial Lk := Module.nontrivial_of_finrank_pos
    (by rw [ρk.asModuleEquiv.finrank_eq, Module.finrank_baseChange]; exact hL_pos)
  have hexists_dual (v : Lk) (hv : v ≠ 0) : ∃ ψ : Lk →ₗ[k] k, ψ v = 1 := by
    let f : k →ₗ[k] Lk := LinearMap.toSpanSingleton k Lk v
    exact ⟨f.leftInverse, by
      simpa [f] using f.leftInverse_apply_of_inj (eq_bot_iff.mpr fun c hc ↦
        (smul_eq_zero.mp (by simpa [f] using hc)).resolve_right hv) 1⟩
  refine ⟨(isSimpleModule_iff k[G] Lk).mpr ⟨fun N ↦ (eq_or_ne N ⊥).imp_right fun hN ↦
    eq_top_iff.mpr fun w _ ↦ ?_⟩, ?_⟩
  · obtain ⟨v, hvN, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
    obtain ⟨ψ, hψ⟩ := hexists_dual v hv0
    exact (show ā (ψ.smulRight w) • v = w by rw [hā_act, LinearMap.smulRight_apply, hψ, one_smul]) ▸
      N.smul_mem _ hvN
  · obtain ⟨v₀, hv₀⟩ := exists_ne (0 : Lk); obtain ⟨ψ, hψ⟩ := hexists_dual v₀ hv₀
    exact Module.Projective.of_split
      ({ toFun := fun v ↦ ā (ψ.smulRight v)
         map_add' := fun v₁ v₂ ↦ by
           rw [show ψ.smulRight (v₁ + v₂) = ψ.smulRight v₁ + ψ.smulRight v₂ from
             LinearMap.ext fun _ ↦ by simp [LinearMap.smulRight_apply, smul_add], map_add]
         map_smul' := fun b v ↦ by
           rw [RingHom.id_apply, smul_eq_mul, traceGroupSection_mul_left]
           congr 1; ext u; simp only [LinearMap.comp_apply, LinearMap.smulRight_apply]
           rw [TauCeti.Representation.asAlgebraHom_ofModule'_apply, smul_comm] } : Lk →ₗ[k[G]] k[G])
      (LinearMap.toSpanSingleton k[G] Lk v₀) <| LinearMap.ext fun v ↦ by
        change ā (ψ.smulRight v) • v₀ = v; rw [hā_act, LinearMap.smulRight_apply, hψ, one_smul]

/-- **Brauer's defect-zero criterion over a local ring (index-unit form).** If $R$ is local with
$\ker(R \to k) = \mathfrak{m}_R$, $d = \mathrm{rank}_R(L) \mid |G|$, and $|G|/d \neq 0$ in $k$,
then $k \otimes_R L$ is simple and projective over $k[G]$. -/
theorem isSimpleModule_and_projective_of_not_dvd_index [IsLocalRing R]
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    (hdvd : Module.finrank R L ∣ Nat.card G)
    (hunit : algebraMap R k ((Nat.card G / Module.finrank R L : ℕ) : R) ≠ 0) :
    IsSimpleModule k[G]
        (Representation.baseChange k (Representation.ofModule' (k := R) (G := G) L)).asModule ∧
      Module.Projective k[G]
        (Representation.baseChange k (Representation.ofModule' (k := R) (G := G) L)).asModule := by
  have hisUnit : IsUnit ((Nat.card G / Module.finrank R L : ℕ) : R) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← hπ_ker, RingHom.mem_ker]; exact hunit
  exact isSimpleModule_and_projective_of_defect_zero (R := R) (K := K) (k := k) (G := G) L
    hL_pos hEnd ⟨hisUnit.unit, by
      simp only [IsUnit.unit_spec, ← Nat.cast_mul, Nat.div_mul_cancel hdvd]⟩

/-- **Brauer's defect-zero criterion in prime characteristic $p$.** If $R$ is local with char.-$p$
residue field $k$ ($\ker(R \to k) = \mathfrak{m}_R$), $d \mid |G|$, and $p \nmid |G|/d$, then
$k \otimes_R L$ is simple and projective over $k[G]$. -/
theorem isSimpleModule_and_projective_of_not_prime_dvd_index
    {p : ℕ} [IsLocalRing R] [CharP k p]
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    (hdvd : Module.finrank R L ∣ Nat.card G)
    (hp_ndvd : ¬ p ∣ Nat.card G / Module.finrank R L) :
    IsSimpleModule k[G]
        (Representation.baseChange k (Representation.ofModule' (k := R) (G := G) L)).asModule ∧
      Module.Projective k[G]
        (Representation.baseChange k (Representation.ofModule' (k := R) (G := G) L)).asModule :=
  isSimpleModule_and_projective_of_not_dvd_index (R := R) (K := K) (k := k) (G := G) L
    hL_pos hEnd hπ_ker hdvd
    (by rw [map_natCast]; exact mt (CharP.cast_eq_zero_iff k p _).mp hp_ndvd)

end DefectZeroStatements

end DefectZero

section DefectZeroWitt

variable {p : ℕ} [Fact p.Prime] {k : Type u} {G : Type v} [Field k] [CharP k p] [PerfectRing k p]
  [Algebra (WittVector p k) k] [Group G] [Finite G]

/-- **Witt-vector specialization of Brauer's defect-zero criterion.** For a finite free
$W(k)$-lattice $L$ of rank $d > 0$ with absolutely simple $\mathrm{Frac}(W(k))$-generic fiber, if
$d \mid |G|$ and $p \nmid |G|/d$, then $k \otimes_{W(k)} L$ is simple and projective over $k[G]$. -/
theorem isSimpleModule_and_projective_of_defect_zero_wittVector
    (hAlg : algebraMap (WittVector p k) k = WittVector.constantCoeff)
    (L : Type u) [AddCommGroup L] [Module (WittVector p k) L] [Module (WittVector p k)[G] L]
    [IsScalarTower (WittVector p k) (WittVector p k)[G] L]
    [Module.Finite (WittVector p k) L] [Module.Free (WittVector p k) L]
    (hL_pos : 0 < Module.finrank (WittVector p k) L)
    (hEnd : ∀ f : (Representation.baseChange (FractionRing (WittVector p k))
        (Representation.ofModule' (k := WittVector p k) (G := G) L)).asModule
        →ₗ[(FractionRing (WittVector p k))[G]]
      (Representation.baseChange (FractionRing (WittVector p k))
        (Representation.ofModule' (k := WittVector p k) (G := G) L)).asModule,
      ∃ c : FractionRing (WittVector p k), f = c • LinearMap.id)
    (hdvd : Module.finrank (WittVector p k) L ∣ Nat.card G)
    (hp_ndvd : ¬ p ∣ Nat.card G / Module.finrank (WittVector p k) L) :
    IsSimpleModule k[G]
        (Representation.baseChange k (Representation.ofModule' (k := WittVector p k) (G := G)
          L)).asModule ∧
      Module.Projective k[G]
        (Representation.baseChange k (Representation.ofModule' (k := WittVector p k) (G := G)
          L)).asModule := by
  have := wittVector_fractionRing_charZero p k
  exact isSimpleModule_and_projective_of_not_prime_dvd_index
    (R := WittVector p k) (K := FractionRing (WittVector p k)) (k := k) (G := G) (p := p) L
    hL_pos hEnd (hAlg ▸ wittVector_ker_constantCoeff_eq_maximalIdeal p k) hdvd hp_ndvd

end DefectZeroWitt

/-! ### Part 5: Concrete Non-Vacuity Witness ($S_3$ Standard Lattice at $p = 2$) -/

section ConcreteWitness

/-- The $2$-dimensional augmentation submodule
$\{f : \mathrm{Fin}\,3 \to R \mid f(0) + f(1) + f(2) = 0\}$ over a commutative ring $R$. -/
def permFinThreeAugSubmodule (R : Type u) [CommRing R] : Submodule R (Fin 3 → R) where
  carrier := {f | f 0 + f 1 + f 2 = 0}
  zero_mem' := by simp
  add_mem' {f g} hf hg := by
    change f 0 + f 1 + f 2 = 0 at hf; change g 0 + g 1 + g 2 = 0 at hg
    change (f 0 + g 0) + (f 1 + g 1) + (f 2 + g 2) = 0; linear_combination hf + hg
  smul_mem' r {f} hf := by
    change f 0 + f 1 + f 2 = 0 at hf; change r * f 0 + r * f 1 + r * f 2 = 0
    linear_combination r * hf

/-- The $2$-dimensional $S_3$-augmentation representation on `permFinThreeAugSubmodule R` over any
commutative ring $R$, acting by coordinate permutation $(\sigma \cdot f)(i) = f(\sigma^{-1}(i))$. -/
noncomputable def permFinThreeAugmentationRep (R : Type u) [CommRing R] :
    Representation R (Equiv.Perm (Fin 3)) (permFinThreeAugSubmodule R) where
  toFun σ :=
    { toFun := fun v ↦ ⟨fun i ↦ v.val (σ⁻¹ i), by
        have hv : v.val 0 + v.val 1 + v.val 2 = 0 := v.property
        have hsum : ∑ i : Fin 3, v.val (σ⁻¹ i) = ∑ i : Fin 3, v.val i :=
          Fintype.sum_equiv σ⁻¹ _ _ fun _ ↦ rfl
        change v.val (σ⁻¹ 0) + v.val (σ⁻¹ 1) + v.val (σ⁻¹ 2) = 0
        simpa only [Fin.sum_univ_three] using hsum.trans (by simpa [Fin.sum_univ_three] using hv)⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  map_one' := by ext v i; rfl
  map_mul' σ τ := by ext v i; simp [mul_inv_rev]

/-- The $2$-dimensional $S_3$-augmentation lattice over `WittVector 2 k`, viewed as a
`(WittVector 2 k)[Equiv.Perm (Fin 3)]`-module via `Representation.asModule`. -/
abbrev permFinThreeAugmentationLattice (k : Type u) [CommRing k] : Type u :=
  (permFinThreeAugmentationRep (WittVector 2 k)).asModule

private noncomputable def permFinThreeAugmentationBasis (R : Type u) [CommRing R] :
    Module.Basis (Fin 2) R (permFinThreeAugSubmodule R) :=
  Module.Basis.ofEquivFun
    { toFun := fun v i ↦ if i = 0 then v.val 0 else v.val 1
      invFun := fun c ↦ ⟨![c 0, c 1, -(c 0 + c 1)], by change c 0 + c 1 + -(c 0 + c 1) = 0; ring⟩
      left_inv := fun v ↦ Subtype.ext <| funext fun j ↦ by
        fin_cases j <;> first | rfl | exact (eq_neg_of_add_eq_zero_right v.property).symm
      right_inv := fun _ ↦ funext fun i ↦ by fin_cases i <;> rfl
      map_add' := fun _ _ ↦ funext fun i ↦ by fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ funext fun i ↦ by fin_cases i <;> rfl }

private lemma permFinThreeAugmentationBasis_apply (R : Type u) [CommRing R] :
    (permFinThreeAugmentationBasis R 0).val = ![1, 0, -1] ∧
    (permFinThreeAugmentationBasis R 1).val = ![0, 1, -1] := by
  constructor <;> funext j <;> fin_cases j <;> simp [permFinThreeAugmentationBasis]

private noncomputable def permFinThreeAugmentationBaseChangeEquiv
    (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    (Representation.baseChange S (permFinThreeAugmentationRep R)).Equiv
      (permFinThreeAugmentationRep S) := by
  let bR := permFinThreeAugmentationBasis R; let bS := permFinThreeAugmentationBasis S
  let e := (bR.baseChange S).equiv bS (Equiv.refl (Fin 2))
  obtain ⟨hbR0, hbR1⟩ := permFinThreeAugmentationBasis_apply R
  obtain ⟨hbS0, hbS1⟩ := permFinThreeAugmentationBasis_apply S
  have hv_eq (v : permFinThreeAugSubmodule R) : v = v.val 0 • bR 0 + v.val 1 • bR 1 := by
    apply Subtype.ext; funext j; have hv : v.val 0 + v.val 1 + v.val 2 = 0 := v.property
    (fin_cases j <;> simp [bR, hbR0, hbR1]); linear_combination hv
  have hsmul (r : R) (w : permFinThreeAugSubmodule R) :
      (1 : S) ⊗ₜ[R] (r • w) = algebraMap R S r • ((1 : S) ⊗ₜ[R] w) := by
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, TensorProduct.smul_tmul',
      smul_eq_mul, mul_one]
  have he_tmul (v : permFinThreeAugSubmodule R) (j : Fin 3) :
      (e ((1 : S) ⊗ₜ[R] v)).val j = algebraMap R S (v.val j) := by
    conv_lhs => rw [hv_eq v]
    rw [TensorProduct.tmul_add, map_add, hsmul, hsmul, map_smul, map_smul,
      show e ((1 : S) ⊗ₜ[R] bR 0) = bS 0 by
        rw [← Module.Basis.baseChange_apply]; exact Module.Basis.equiv_apply _ 0 _ _,
      show e ((1 : S) ⊗ₜ[R] bR 1) = bS 1 by
        rw [← Module.Basis.baseChange_apply]; exact Module.Basis.equiv_apply _ 1 _ _]
    have hv : algebraMap R S (v.val 0) + algebraMap R S (v.val 1) + algebraMap R S (v.val 2) =
        0 := by
      rw [← map_add, ← map_add, v.property, map_zero]
    (fin_cases j <;> simp [bS, hbS0, hbS1, Algebra.smul_def]); linear_combination -hv
  exact { toLinearEquiv := e
          isIntertwining' := fun σ ↦ (bR.baseChange S).ext fun i ↦ Subtype.ext <| funext fun j ↦ by
            simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
                Representation.baseChange_apply,
              Module.Basis.baseChange_apply, LinearMap.baseChange_tmul, he_tmul]
            exact (he_tmul (bR i) (σ⁻¹ j)).symm }

private lemma end_permFinThreeAugmentation_scalar (K : Type u) [Field K] [CharZero K]
    (f : (permFinThreeAugmentationRep K).asModule →ₗ[K[Equiv.Perm (Fin 3)]]
      (permFinThreeAugmentationRep K).asModule) :
    ∃ c : K, f = c • LinearMap.id := by
  let ρ := permFinThreeAugmentationRep K
  let v₀ : ρ.asModule := ρ.asModuleEquiv.symm ⟨![1, -1, 0], by change (1 : K) + -1 + 0 = 0; ring⟩
  let v₁ : ρ.asModule := ρ.asModuleEquiv.symm ⟨![0, 1, -1], by change (0 : K) + 1 + -1 = 0; ring⟩
  let τ01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1; let τ02 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  have hspan (x : ρ.asModule) :
      x = ((ρ.asModuleEquiv x).val 0) • v₀ + (-((ρ.asModuleEquiv x).val 2)) • v₁ := by
    apply ρ.asModuleEquiv.injective; apply Subtype.ext; ext i
    have hsum : (ρ.asModuleEquiv x).val 0 + (ρ.asModuleEquiv x).val 1 +
        (ρ.asModuleEquiv x).val 2 = 0 :=
      (ρ.asModuleEquiv x).property
    fin_cases i
    · change (ρ.asModuleEquiv x).val 0 = _ * 1 + _ * 0; ring
    · change (ρ.asModuleEquiv x).val 1 = _ * -1 + _ * 1; linear_combination hsum
    · change (ρ.asModuleEquiv x).val 2 = _ * 0 + _ * -1; ring
  have hact (σ : Equiv.Perm (Fin 3)) (w : ρ.asModule) (i : Fin 3) :
      (ρ.asModuleEquiv (MonoidAlgebra.single σ (1 : K) • w)).val i =
        (ρ.asModuleEquiv w).val (σ⁻¹ i) := by
    rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single_one]; rfl
  have hτ01_v0 : MonoidAlgebra.single τ01 (1 : K) • v₀ = -v₀ :=
    ρ.asModuleEquiv.injective <| Subtype.ext <| funext fun i ↦ by
      rw [hact]; change (![1, -1, 0] : Fin 3 → K) (τ01⁻¹ i) = - (![1, -1, 0] : Fin 3 → K) i
      fin_cases i <;> simp [τ01, Equiv.swap_apply_def]
  have hτ01_v1 : MonoidAlgebra.single τ01 (1 : K) • v₁ = v₀ + v₁ :=
    ρ.asModuleEquiv.injective <| Subtype.ext <| funext fun i ↦ by
      rw [hact]
      change (![0, 1, -1] : Fin 3 → K) (τ01⁻¹ i) = (![1, -1, 0] : Fin 3 → K) i + ![0, 1, -1] i
      fin_cases i <;> simp [τ01, Equiv.swap_apply_def]
  have hτ02_v0 : MonoidAlgebra.single τ02 (1 : K) • v₀ = -v₁ :=
    ρ.asModuleEquiv.injective <| Subtype.ext <| funext fun i ↦ by
      rw [hact]; change (![1, -1, 0] : Fin 3 → K) (τ02⁻¹ i) = - (![0, 1, -1] : Fin 3 → K) i
      fin_cases i <;> simp [τ02, Equiv.swap_apply_def]
  set a : K := (ρ.asModuleEquiv (f v₀)).val 0; set d : K := -((ρ.asModuleEquiv (f v₀)).val 2)
  have hfv0 : f v₀ = a • v₀ + d • v₁ := hspan (f v₀)
  have hcomm01 := f.map_smul (MonoidAlgebra.single τ01 (1 : K)) v₀
  rw [hτ01_v0, map_neg, hfv0, smul_add, smul_comm (MonoidAlgebra.single τ01 (1 : K)) a v₀,
    smul_comm (MonoidAlgebra.single τ01 (1 : K)) d v₁, hτ01_v0, hτ01_v1] at hcomm01
  have hd0 : d = 0 := by
    have h2 := congrArg (fun w : ρ.asModule ↦ (ρ.asModuleEquiv w).val 2) hcomm01
    change -(a * 0 + d * -1) = a * -(0 : K) + d * (0 + -1) at h2
    exact (mul_eq_zero.mp (show (2 : K) * d = 0 by linear_combination h2)).resolve_left two_ne_zero
  have hfv0' : f v₀ = a • v₀ := by rw [hfv0, hd0, zero_smul, add_zero]
  have hfv1 : f v₁ = a • v₁ := by
    have hcomm02 := f.map_smul (MonoidAlgebra.single τ02 (1 : K)) v₀
    rw [hτ02_v0, map_neg, hfv0', smul_comm (MonoidAlgebra.single τ02 (1 : K)) a v₀,
      hτ02_v0, smul_neg] at hcomm02
    exact neg_inj.mp hcomm02
  refine ⟨a, LinearMap.ext fun x ↦ ?_⟩
  conv_lhs => rw [hspan x]
  rw [map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, hfv0', hfv1]
  conv_rhs => rw [LinearMap.smul_apply, LinearMap.id_apply, hspan x, smul_add]
  rw [smul_comm _ a v₀, smul_comm _ a v₁]

/-- **Concrete non-vacuity witness for Brauer's defect-zero criterion ($S_3$ in char. $2$).**
Over any perfect field $k$ of char. $2$ (e.g. $\mathbb{F}_2$), the $2$-dimensional augmentation
lattice of $S_3$ over $W(k)$ reduces modulo $2$ to a simple projective $k[S_3]$-module of
dimension $2$. -/
theorem isSimpleModule_and_projective_permFinThree_mod_two
    (k : Type u) [Field k] [CharP k 2] [PerfectRing k 2] [Algebra (WittVector 2 k) k]
    (hAlg : algebraMap (WittVector 2 k) k = WittVector.constantCoeff) :
    IsSimpleModule k[Equiv.Perm (Fin 3)]
        (Representation.baseChange k (Representation.ofModule' (k := WittVector 2 k)
          (G := Equiv.Perm (Fin 3)) (permFinThreeAugmentationLattice k))).asModule ∧
      Module.Projective k[Equiv.Perm (Fin 3)]
        (Representation.baseChange k (Representation.ofModule' (k := WittVector 2 k)
          (G := Equiv.Perm (Fin 3)) (permFinThreeAugmentationLattice k))).asModule ∧
      Module.finrank k
        (Representation.baseChange k (Representation.ofModule' (k := WittVector 2 k)
          (G := Equiv.Perm (Fin 3)) (permFinThreeAugmentationLattice k))).asModule = 2 := by
  let W := WittVector 2 k; let K := FractionRing W
  have : CharZero K := wittVector_fractionRing_charZero 2 k
  let bW := (permFinThreeAugmentationBasis W).map (permFinThreeAugmentationRep W).asModuleEquiv.symm
  have : Module.Finite W (permFinThreeAugmentationLattice k) := Module.Finite.of_basis bW
  have : Module.Free W (permFinThreeAugmentationLattice k) := Module.Free.of_basis bW
  have hL_rank : Module.finrank W (permFinThreeAugmentationLattice k) = 2 := by
    rw [Module.finrank_eq_card_basis bW, Fintype.card_fin]
  have hcard : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
  let eMod := TauCeti.Representation.asModuleLinearEquivOfEquiv <|
    ((TauCeti.Representation.equivOfAsModuleLinearEquiv
      (TauCeti.Representation.ofModule'AsModuleEquiv (k := W) (G := Equiv.Perm (Fin 3))
        (permFinThreeAugmentationLattice k))).baseChange K).trans
      (permFinThreeAugmentationBaseChangeEquiv W K)
  obtain ⟨hsimp, hproj⟩ := isSimpleModule_and_projective_of_defect_zero_wittVector
    (p := 2) (k := k) (G := Equiv.Perm (Fin 3)) hAlg (permFinThreeAugmentationLattice k)
    (by rw [hL_rank]; decide) (fun f ↦ by
      obtain ⟨c, hc⟩ := end_permFinThreeAugmentation_scalar K
        (eMod.toLinearMap ∘ₗ f ∘ₗ eMod.symm.toLinearMap)
      refine ⟨c, LinearMap.ext fun x ↦ eMod.injective ?_⟩
      have hx := LinearMap.congr_fun hc (eMod x)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
        LinearMap.smul_apply, LinearMap.id_apply] at hx
      rw [hx, LinearMap.smul_apply, LinearMap.id_apply]
      exact (LinearMap.map_smul_of_tower eMod.toLinearMap c x).symm)
    (by rw [hL_rank, hcard]; decide) (by rw [hL_rank, hcard]; decide)
  exact ⟨hsimp, hproj, by
    rw [(Representation.baseChange k _).asModuleEquiv.finrank_eq,
      Module.finrank_baseChange, hL_rank]⟩

private theorem permFinThree_zmod_two_inhabited :
    ∃ (_ : Algebra (WittVector 2 (ZMod 2)) (ZMod 2)),
      let M := (Representation.baseChange (ZMod 2) (Representation.ofModule'
        (k := WittVector 2 (ZMod 2)) (G := Equiv.Perm (Fin 3))
        (permFinThreeAugmentationLattice (ZMod 2)))).asModule
      IsSimpleModule (ZMod 2)[Equiv.Perm (Fin 3)] M ∧
        Module.Projective (ZMod 2)[Equiv.Perm (Fin 3)] M ∧ Module.finrank (ZMod 2) M = 2 := by
  let _ : Algebra (WittVector 2 (ZMod 2)) (ZMod 2) := wittVectorResidueAlgebra 2 (ZMod 2)
  exact ⟨inferInstance, isSimpleModule_and_projective_permFinThree_mod_two (ZMod 2) rfl⟩

end ConcreteWitness

end RepresentationTheory.Modular
