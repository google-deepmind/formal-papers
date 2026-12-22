module

public import PaperLib.Combinatorics.Young.CorePartition
public import PaperLib.RepresentationTheory.GrothendieckGroup.ModularDecomposition.Lattice
public import PaperLib.RepresentationTheory.Modular.WittProjectiveLift
public import PaperLib.RepresentationTheory.SymmetricGroup.IntegralSpecht
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RepresentationTheory.FDRep
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Extension
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.GrothendieckGroup.SimpleBasis
public import TauCeti.RepresentationTheory.Symmetric.Specht.Module
public import TauCeti.RepresentationTheory.Symmetric.Specht.SingletonSecondRow
public import TauCeti.RingTheory.CompositionSeries.Multiplicity

import PaperLib.RepresentationTheory.Modular.BrauerSimpleCount
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Ring.ULift
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.Algebra.MonoidAlgebra.MapDomain
import TauCeti.Combinatorics.Young.HookLength.Formula
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.FDRep.Basic
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.OfModule
import TauCeti.RepresentationTheory.Symmetric.Specht.HookLength
import TauCeti.RingTheory.CompositionSeries.Additivity
import TauCeti.RingTheory.WittVector.PadicInt

/-!
# p-Core Specht Modules and Modular Composition-Factor Lattice Invariance
1. **Hook-length arithmetic for $p$-cores**: for prime $p$ and $p$-core $\mu \vdash n$,
   $p \nmid \prod_{c \in D(\mu)} h(c)$, $f^\mu \mid n! = |\mathfrak{S}_n|$, and $p \nmid n!/f^\mu$.
2. **$p$-core Specht modules are simple and projective in char. $p$** (James, Ch. 6): DVR
   lattice reduction ($W(k)$, balanced extension, and $L/\mathfrak{m}_R L$) and arbitrary
   char.-$p$ field simplicity/projectivity of $S_k^\mu$ (as $k[\mathfrak{S}_n]$-module and `FDRep`).
3. **Brauer--Nesbitt lattice invariance and generic monotonicity**: over a modular system
   $(K, R, k)$, lattices with isomorphic generic fibers have equal classes in $G_0(k[G])$ and
   identical Jordan--Hölder multiplicities; when $\mathrm{char}(K)=0$, generic embeddings give
   multiplicity inequality and subquotient preservation on modular reductions.
4. **Non-vacuity witness**: $(2, 1) \vdash 3$ is a $2$-core and not a $3$-core, so
   $S_{\mathbb{F}_2}^{(2, 1)}$ is simple and projective over $\mathbb{F}_2[\mathfrak{S}_3]$.

## Main declarations
* Hook arithmetic (`RepresentationTheory.SymmetricGroup`):
  `not_prime_dvd_prod_hookLength_of_youngDiagram_isCore`, `not_prime_dvd_prod_hookLength_of_isCore`,
  `standardCount_dvd_factorial`, `standardCount_dvd_card_perm`,
  `factorial_div_standardCount_eq_prod_hookLength`,
  `not_prime_dvd_factorial_div_standardCount_of_isCore`,
  `not_prime_dvd_card_perm_div_standardCount_of_isCore`.
* Residue-quotient bridge (`RepresentationTheory.Modular`): `residueQuotientSubmodule`,
  `mem_residueQuotientSubmodule_iff`, `residueQuotientModule`, `residueQuotientModule_smul`,
  `residueQuotientEquivBaseChange`, `residueQuotientEquivBaseChange_mk`.
* $p$-core Specht simplicity & projectivity (`RepresentationTheory.SymmetricGroup`):
  `isSimpleModule_and_projective_reduction_specht_lattice`,
  `isSimpleModule_and_projective_balancedExtension_specht_lattice`,
  `isSimpleModule_and_projective_quotient_specht_lattice`,
  `isSimpleModule_and_projective_spechtModule_of_dvr`,
  `isSimpleModule_and_projective_reduction_specht_lattice_wittVector`,
  `isSimpleModule_and_projective_spechtModule_wittVector`, `isIrreducible_spechtModule_of_isCore`,
  `isSimpleModule_spechtModule_of_isCore`, `simple_spechtModule_of_isCore`,
  `projective_spechtModule_of_isCore`, `categoricalProjective_spechtModule_of_isCore`.
* Jordan--Hölder subquotients, Brauer--Nesbitt & monotonicity (`RepresentationTheory.Modular`):
  `jordanHolderMultiplicity_pos_iff_exists_subquotient`,
  `jordanHolderMultiplicity_pos_of_subquotient`,
  `jordanHolderMultiplicity_eq_zero_iff_not_exists_subquotient`,
  `exists_retract_tensor_right_of_jordanHolderMultiplicity_pos`,
  `jordanHolderMultiplicity_eq_of_exactK0_of_eq`, `isNoetherian_baseChange`,
  `isArtinian_baseChange`, `isNoetherian_residueQuotient`, `isArtinian_residueQuotient`,
  `exactK0_baseChange_eq_of_generic_equiv`,
  `jordanHolderMultiplicity_baseChange_eq_of_generic_equiv`,
  `jordanHolderMultiplicity_residueQuotient_eq_of_generic_equiv`,
  `jordanHolderMultiplicity_baseChange_le_of_generic_injective`,
  `jordanHolderMultiplicity_residueQuotient_le_of_generic_injective`,
  `exists_subquotient_baseChange_of_generic_injective`,
  `exists_subquotient_residueQuotient_of_generic_injective`.
* Witnesses (`RepresentationTheory.SymmetricGroup`): `isCore_two_singletonSecondRow_one`,
  `not_isCore_three_singletonSecondRow_one`, `isSimpleModule_spechtModule_two_one_zmodTwo`,
  `projective_spechtModule_two_one_zmodTwo`, `simple_spechtModule_two_one_zmodTwo`,
  `categoricalProjective_spechtModule_two_one_zmodTwo`.

## References

* Nate Harman, Christopher Ryba, *A Tensor-Cube Version of the Saxl Conjecture*,
  arXiv:2206.13769 (2022) (source licensed under CC BY 4.0).
-/

public section
open CategoryTheory CategoryTheory.MonoidalCategory
open TauCeti (spechtModule BalancedExtension)
open scoped BigOperators MonoidAlgebra Pointwise
universe u u' v v' w w' w₁ w₂ w₃
/-! ### Part 1: Hook-Length Arithmetic for $p$-Core Partitions -/
namespace RepresentationTheory.SymmetricGroup
section HookArithmetic

/-- For a prime `p`, the hook-length product of a `p`-core Young diagram is not divisible by `p`. -/
theorem not_prime_dvd_prod_hookLength_of_youngDiagram_isCore
    {p : ℕ} [hp : Fact p.Prime] {μ : YoungDiagram} (hμ : μ.IsCore p) :
    ¬ p ∣ ∏ c ∈ μ.cells, μ.hookLength c := fun hdvd ↦
  let ⟨c, hc, hpc⟩ := (hp.out.prime.dvd_finsetProd_iff _).mp hdvd
  hμ c ((YoungDiagram.mem_cells c).mp hc) hpc

/-- For a prime `p`, the hook-length product of a `p`-core partition `μ` is not divisible by `p`. -/
theorem not_prime_dvd_prod_hookLength_of_isCore {n p : ℕ} [Fact p.Prime] {μ : n.Partition}
    (hμ : μ.IsCore p) :
    ¬ p ∣ ∏ c ∈ (YoungDiagram.ofPartition μ).cells, (YoungDiagram.ofPartition μ).hookLength c :=
  not_prime_dvd_prod_hookLength_of_youngDiagram_isCore hμ

/-- The number of standard Young tableaux `f^μ` divides `n !` for any partition `μ ⊢ n`. -/
theorem standardCount_dvd_factorial {n : ℕ} (μ : n.Partition) :
    TauCeti.standardCount (YoungDiagram.ofPartition μ) ∣ n.factorial :=
  ⟨∏ c ∈ (YoungDiagram.ofPartition μ).cells, (YoungDiagram.ofPartition μ).hookLength c,
    by rw [TauCeti.standardCount_mul_prod_hookLength, YoungDiagram.card_ofPartition]⟩

/-- The number of standard Young tableaux `f^μ` divides `|S_n|` for any partition `μ ⊢ n`. -/
theorem standardCount_dvd_card_perm {n : ℕ} (μ : n.Partition) :
    TauCeti.standardCount (YoungDiagram.ofPartition μ) ∣ Nat.card (Equiv.Perm (Fin n)) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  exact standardCount_dvd_factorial μ

/-- The quotient `n ! / f^μ` equals the product of all hook lengths of `μ`. -/
theorem factorial_div_standardCount_eq_prod_hookLength {n : ℕ} (μ : n.Partition) :
    n.factorial / TauCeti.standardCount (YoungDiagram.ofPartition μ) =
      ∏ c ∈ (YoungDiagram.ofPartition μ).cells, (YoungDiagram.ofPartition μ).hookLength c := by
  conv_lhs => enter [1, 1]; rw [← YoungDiagram.card_ofPartition μ]
  rw [← TauCeti.standardCount_mul_prod_hookLength]
  exact Nat.mul_div_right _ (Nat.pos_of_ne_zero (TauCeti.standardCount_ne_zero _))

/-- For a prime `p` and a `p`-core partition `μ ⊢ n`, `p` does not divide `n ! / f^μ`. -/
theorem not_prime_dvd_factorial_div_standardCount_of_isCore {n p : ℕ} [Fact p.Prime]
    {μ : n.Partition} (hμ : μ.IsCore p) :
    ¬ p ∣ n.factorial / TauCeti.standardCount (YoungDiagram.ofPartition μ) :=
  factorial_div_standardCount_eq_prod_hookLength μ ▸ not_prime_dvd_prod_hookLength_of_isCore hμ

/-- For a prime `p` and a `p`-core partition `μ ⊢ n`, `p` does not divide `|S_n| / f^μ`. -/
theorem not_prime_dvd_card_perm_div_standardCount_of_isCore {n p : ℕ} [Fact p.Prime]
    {μ : n.Partition} (hμ : μ.IsCore p) :
    ¬ p ∣ Nat.card (Equiv.Perm (Fin n)) / TauCeti.standardCount (YoungDiagram.ofPartition μ) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  exact not_prime_dvd_factorial_div_standardCount_of_isCore hμ
end HookArithmetic
end RepresentationTheory.SymmetricGroup
/-! ### Part 2: Residue-Quotient Action Bridge -/
namespace RepresentationTheory.Modular
section ResidueQuotient
open scoped TensorProduct
@[instance_reducible]
private noncomputable def pullbackModule {A : Type u} {B : Type v} [Ring A] [Ring B]
    (eR : A ≃+* B) {M : Type w} {N : Type w'} [AddCommGroup M] [AddCommGroup N] [Module B N]
    (eM : M ≃+ N) : Module A M where
  smul a x := eM.symm (eR a • eM x)
  one_smul _ := eM.symm_apply_eq.mpr (by rw [map_one, one_smul])
  mul_smul a₁ a₂ x := eM.symm_apply_eq.mpr (by
    rw [map_mul, mul_smul]; change _ = eM (eM.symm (eR a₁ • eM (eM.symm (eR a₂ • eM x))))
    rw [eM.apply_symm_apply, eM.apply_symm_apply])
  smul_zero _ := eM.symm_apply_eq.mpr (by simp)
  smul_add a x y := eM.symm_apply_eq.mpr (by
    rw [map_add (f := eM), map_add (f := eM), smul_add]
    congr 1 <;> exact (eM.apply_symm_apply _).symm)
  add_smul a₁ a₂ x := eM.symm_apply_eq.mpr (by
    rw [map_add (f := eR), add_smul, map_add (f := eM)]
    congr 1 <;> exact (eM.apply_symm_apply _).symm)
  zero_smul _ := eM.symm_apply_eq.mpr (by simp)
private theorem one_tmul_smul_eq {R : Type u} {S : Type u'} {G : Type v} {P : Type w}
    [CommRing R] [CommRing S] [Algebra R S] [Monoid G] [AddCommGroup P] [Module R P]
    [Module R[G] P] [IsScalarTower R R[G] P] (a : R[G]) (p : P) :
    (1 : S) ⊗ₜ[R] (a • p) = (Representation.baseChange S
      (Representation.ofModule' (k := R) (G := G) P)).asAlgebraHom
      (MonoidAlgebra.mapRingHom G (algebraMap R S) a) ((1 : S) ⊗ₜ[R] p) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hx hy =>
    simp only [map_add, add_smul, LinearMap.add_apply, TensorProduct.tmul_add, hx, hy]
  | single g r =>
    rw [MonoidAlgebra.mapRingHom_single, Representation.asAlgebraHom_single,
      Representation.baseChange_apply, LinearMap.smul_apply, LinearMap.baseChange_tmul,
      TauCeti.Representation.ofModule'_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      ← mul_one (algebraMap R S r), ← Algebra.smul_def, TensorProduct.smul_tmul,
      ← algebraMap_smul R[G] r, smul_smul, ← Algebra.smul_def, MonoidAlgebra.smul_single', mul_one]

/-- For a local commutative ring `R`, monoid `G`, and `R[G]`-module `L`, `m_R • ⊤` is an
`R[G]`-submodule of `L`. -/
def residueQuotientSubmodule (R : Type u) (G : Type v) [CommRing R] [IsLocalRing R]
    [Monoid G] (L : Type w) [AddCommGroup L] [Module R L] [Module R[G] L]
    [IsScalarTower R R[G] L] : Submodule R[G] L where
  carrier := (IsLocalRing.maximalIdeal R • (⊤ : Submodule R L) : Submodule R L)
  add_mem' := Submodule.add_mem _; zero_mem' := Submodule.zero_mem _
  smul_mem' a _ hx := Submodule.smul_mono le_rfl le_top <| Submodule.map_smul'' (f := (
    { toFun := (a • ·), map_add' := smul_add a, map_smul' := fun r y ↦ by
        rw [RingHom.id_apply, ← algebraMap_smul R[G] r, ← algebraMap_smul R[G] r,
          smul_smul, smul_smul, Algebra.commutes] } : L →ₗ[R] L))
    (IsLocalRing.maximalIdeal R) (⊤ : Submodule R L) ▸ Submodule.mem_map_of_mem hx
@[simp]
theorem mem_residueQuotientSubmodule_iff (R : Type u) (G : Type v) [CommRing R]
    [IsLocalRing R] [Monoid G] (L : Type w) [AddCommGroup L] [Module R L] [Module R[G] L]
    [IsScalarTower R R[G] L] (x : L) :
    x ∈ residueQuotientSubmodule R G L ↔ x ∈ IsLocalRing.maximalIdeal R • (⊤ : Submodule R L) :=
  Iff.rfl
section QuotientMap
variable (R : Type u) (k : Type v) (G : Type v') [CommRing R] [IsLocalRing R] [CommRing k]
  [Algebra R k] [Monoid G] (hπ_surj : Function.Surjective (algebraMap R k))
  (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
  (L : Type w) [AddCommGroup L] [Module R L] [Module R[G] L] [IsScalarTower R R[G] L]
private noncomputable def residueQuotientAddEquiv :
    (L ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R L))) ≃+ (Representation.baseChange k
      (Representation.ofModule' (k := R) (G := G) L)).asModule :=
  let eRk := (Ideal.quotientEquivAlgOfEq R hπ_ker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R k) hπ_surj)
  ((TensorProduct.quotTensorEquivQuotSMul L (IsLocalRing.maximalIdeal R)).symm ≪≫ₗ
    TensorProduct.congr eRk.toLinearEquiv (LinearEquiv.refl R L)).toAddEquiv.trans
    (Representation.baseChange k
      (Representation.ofModule' (k := R) (G := G) L)).asModuleEquiv.symm.toAddEquiv

/-- Explicit `k[G]`-module structure on `L ⧸ (m_R • ⊤)` along `R ↠ k` (`ker = m_R`). -/
@[implicit_reducible]
noncomputable def residueQuotientModule :
    Module k[G] (L ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R L))) :=
  pullbackModule (RingEquiv.refl k[G]) (residueQuotientAddEquiv R k G hπ_surj hπ_ker L)

/-- Canonical `k[G]`-linear equivalence between `L ⧸ (m_R • ⊤)` and `k ⊗_R L`. -/
noncomputable def residueQuotientEquivBaseChange :
    let _ := residueQuotientModule R k G hπ_surj hπ_ker L
    (L ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R L))) ≃ₗ[k[G]]
      (Representation.baseChange k (Representation.ofModule' (k := R) (G := G) L)).asModule :=
  let _ := residueQuotientModule R k G hπ_surj hπ_ker L
  let e := residueQuotientAddEquiv R k G hπ_surj hπ_ker L
  { __ := e, map_smul' := fun b q ↦ by
      rw [RingHom.id_apply]; change e (e.symm (b • e q)) = b • e q; exact e.apply_symm_apply _ }
@[simp]
theorem residueQuotientEquivBaseChange_mk (x : L) :
    residueQuotientEquivBaseChange R k G hπ_surj hπ_ker L (Submodule.Quotient.mk x) =
      (Representation.baseChange k
        (Representation.ofModule' (k := R) (G := G) L)).asModuleEquiv.symm ((1 : k) ⊗ₜ[R] x) := by
  change (Representation.baseChange k _).asModuleEquiv.symm (TensorProduct.congr _
    (LinearEquiv.refl R L) ((TensorProduct.quotTensorEquivQuotSMul L _).symm
      (Submodule.Quotient.mk x))) = _
  rw [TensorProduct.quotTensorEquivQuotSMul_symm_mk, TensorProduct.congr_tmul,
    AlgEquiv.coe_toLinearEquiv, map_one, LinearEquiv.refl_apply]

/-- Scalar multiplication by `a : R[G]` on `L ⧸ (m_R • ⊤)` acts via `a • x`. -/
theorem residueQuotientModule_smul (a : R[G]) (x : L) :
    let _ := residueQuotientModule R k G hπ_surj hπ_ker L
    MonoidAlgebra.mapRingHom G (algebraMap R k) a •
        (Submodule.Quotient.mk x : L ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R L))) =
      Submodule.Quotient.mk (a • x) := by
  let _ := residueQuotientModule R k G hπ_surj hπ_ker L
  let ρk := Representation.baseChange k (Representation.ofModule' (k := R) (G := G) L)
  apply (residueQuotientEquivBaseChange R k G hπ_surj hπ_ker L).injective
  apply ρk.asModuleEquiv.injective; dsimp only [ρk]
  rw [map_smul, residueQuotientEquivBaseChange_mk, residueQuotientEquivBaseChange_mk,
    Representation.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]; exact (one_tmul_smul_eq a x).symm
end QuotientMap
end ResidueQuotient
end RepresentationTheory.Modular
/-! ### Part 3: $p$-Core Specht Modules are Simple and Projective in Characteristic $p$ -/
namespace RepresentationTheory.SymmetricGroup
open scoped TensorProduct
section LatticeTransportHelpers
private noncomputable def latticeToFinFunEquiv (R : Type u) [CommRing R] [StrongRankCondition R]
    (L : Type w) [AddCommGroup L] [Module R L] [Module.Finite R L] [Module.Free R L] :
    L ≃ₗ[R] (Fin (Module.finrank R L) → R) :=
  let b := Module.Free.chooseBasis R L
  b.equivFun.trans (LinearEquiv.funCongrLeft R R
    ((Fintype.equivFin _).trans (finCongr (Module.finrank_eq_card_basis b).symm)).symm)
@[instance_reducible]
private noncomputable def transportMonoidAlgebraModule
    (R : Type u) (G : Type v) [CommRing R] [Monoid G]
    {L : Type w} [AddCommGroup L] [Module R L] [Module R[G] L]
    {L' : Type w'} [AddCommGroup L'] [Module R L'] (e : L ≃ₗ[R] L') : Module R[G] L' :=
  RepresentationTheory.Modular.pullbackModule (RingEquiv.refl R[G]) e.symm.toAddEquiv
private theorem transportMonoidAlgebraModule_isScalarTower
    (R : Type u) (G : Type v) [CommRing R] [Monoid G]
    {L : Type w} [AddCommGroup L] [Module R L] [Module R[G] L] [IsScalarTower R R[G] L]
    {L' : Type w'} [AddCommGroup L'] [Module R L'] (e : L ≃ₗ[R] L') :
    let _ := transportMonoidAlgebraModule R G e; IsScalarTower R R[G] L' :=
  let _ := transportMonoidAlgebraModule R G e
  IsScalarTower.of_algebraMap_smul fun r x ↦ by
    change e ((algebraMap R R[G] r) • e.symm x) = r • x
    rw [algebraMap_smul, map_smul, e.apply_symm_apply]
private noncomputable def transportMonoidAlgebraLinearEquiv
    (R : Type u) (G : Type v) [CommRing R] [Monoid G]
    {L : Type w} [AddCommGroup L] [Module R L] [Module R[G] L]
    {L' : Type w'} [AddCommGroup L'] [Module R L'] (e : L ≃ₗ[R] L') :
    let _ := transportMonoidAlgebraModule R G e; L ≃ₗ[R[G]] L' :=
  let _ := transportMonoidAlgebraModule R G e
  { __ := e.toAddEquiv, map_smul' := fun a x ↦ by
      rw [RingHom.id_apply]; exact congrArg (fun z ↦ e (a • z)) (e.symm_apply_apply x).symm }
private noncomputable def baseChangeEquivOfLinearEquiv
    (R S : Type u) (G : Type v) [CommRing R] [CommRing S] [Algebra R S] [Monoid G]
    {L₁ : Type w₁} [AddCommGroup L₁] [Module R L₁] [Module R[G] L₁] [IsScalarTower R R[G] L₁]
    {L₂ : Type w₂} [AddCommGroup L₂] [Module R L₂] [Module R[G] L₂] [IsScalarTower R R[G] L₂]
    (e : L₁ ≃ₗ[R[G]] L₂) :
    (Representation.baseChange S (Representation.ofModule' (k := R) (G := G) L₁)).asModule
        ≃ₗ[S[G]]
      (Representation.baseChange S (Representation.ofModule' (k := R) (G := G) L₂)).asModule :=
  TauCeti.Representation.asModuleLinearEquivOfEquiv <|
    (TauCeti.Representation.equivOfAsModuleLinearEquiv
      ((TauCeti.Representation.ofModule'AsModuleEquiv (k := R) (G := G) L₁).trans (e.trans
        (TauCeti.Representation.ofModule'AsModuleEquiv (k := R) (G := G) L₂).symm))).baseChange S
private noncomputable def balancedExtensionBaseChangeEquiv
    {R S : Type u} {G : Type v} [CommRing R] [CommRing S] [Algebra R S] [Monoid G]
    (P : Type w) [AddCommGroup P] [Module R P] [Module R[G] P] [IsScalarTower R R[G] P] :
    BalancedExtension (MonoidAlgebra.mapRingHom G (algebraMap R S)) P ≃ₗ[S[G]]
      (Representation.baseChange S (Representation.ofModule' (k := R) (G := G) P)).asModule := by
  let πS := MonoidAlgebra.mapRingHom G (algebraMap R S)
  let ρ := Representation.ofModule' (k := R) (G := G) P; let ρS := Representation.baseChange S ρ
  let gS : P →ₛₗ[πS] ρS.asModule :=
    { toFun := fun p ↦ ρS.asModuleEquiv.symm ((1 : S) ⊗ₜ[R] p)
      map_add' := fun _ _ ↦ by rw [TensorProduct.tmul_add, map_add]
      map_smul' := fun a p ↦ ρS.asModuleEquiv.injective <| by
        rw [LinearEquiv.apply_symm_apply, Representation.asModuleEquiv_map_smul,
          LinearEquiv.apply_symm_apply]; exact RepresentationTheory.Modular.one_tmul_smul_eq a p }
  let fwd := BalancedExtension.lift (Q := ρS.asModule) gS; let B := BalancedExtension πS P
  let _ : Module R B := Module.compHom B ((algebraMap S S[G]).comp (algebraMap R S))
  let _ : Module S B := Module.compHom B (algebraMap S S[G])
  let _ : IsScalarTower S S[G] B := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let bwdT : (S ⊗[R] P) →ₗ[R] B := TensorProduct.lift <| LinearMap.mk₂ R
    (fun s p ↦ BalancedExtension.tmul πS (algebraMap S S[G] s) p)
    (fun _ _ _ ↦ by rw [map_add, BalancedExtension.add_tmul])
    (fun _ _ _ ↦ by
      rw [Algebra.smul_def, map_mul]
      change _ = algebraMap S S[G] _ • BalancedExtension.tmul πS _ _
      rw [BalancedExtension.smul_tmul])
    (fun _ _ _ ↦ BalancedExtension.tmul_add _ _ _)
    (fun r s p ↦ by
      rw [← algebraMap_smul R[G] r p, BalancedExtension.tmul_smul]
      change BalancedExtension.tmul πS (algebraMap S S[G] s * πS (algebraMap R R[G] r)) p =
        algebraMap S S[G] (algebraMap R S r) • BalancedExtension.tmul πS (algebraMap S S[G] s) p
      rw [BalancedExtension.smul_tmul,
        show πS (algebraMap R R[G] r) = algebraMap S S[G] (algebraMap R S r) by
          rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
            MonoidAlgebra.one_def, MonoidAlgebra.one_def, MonoidAlgebra.smul_single',
            MonoidAlgebra.smul_single', mul_one, mul_one, MonoidAlgebra.mapRingHom_single],
        ← map_mul, mul_comm s, map_mul])
  have hbwdT_smul (s : S) (z : S ⊗[R] P) : bwdT (s • z) = algebraMap S S[G] s • bwdT z := by
    induction z using TensorProduct.inductionOn with
    | tmul s' p =>
      rw [TensorProduct.smul_tmul']; dsimp only [bwdT]
      rw [TensorProduct.lift.tmul, LinearMap.mk₂_apply, TensorProduct.lift.tmul,
        LinearMap.mk₂_apply]
      change BalancedExtension.tmul πS (algebraMap S S[G] (s * s')) p =
        algebraMap S S[G] s • BalancedExtension.tmul πS (algebraMap S S[G] s') p
      rw [map_mul, BalancedExtension.smul_tmul]
    | add _ _ hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  let bwdS : ρS.asModule →ₗ[S] B :=
    { toFun := fun w ↦ bwdT (ρS.asModuleEquiv w), map_add' := fun _ _ ↦ by rw [map_add, map_add]
      map_smul' := fun s w ↦ by rw [RingHom.id_apply, ρS.asModuleEquiv.map_smul, hbwdT_smul]; rfl }
  let bwd : ρS.asModule →ₗ[S[G]] B := MonoidAlgebra.equivariantOfLinearOfComm bwdS fun g w ↦ by
    rw [← ρS.asModuleEquiv.symm_apply_apply w]; generalize ρS.asModuleEquiv w = z
    change bwdT (ρS.asModuleEquiv (MonoidAlgebra.single g 1 • ρS.asModuleEquiv.symm z)) =
      MonoidAlgebra.single g 1 • bwdT (ρS.asModuleEquiv (ρS.asModuleEquiv.symm z))
    rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single, one_smul,
      LinearEquiv.apply_symm_apply]
    induction z using TensorProduct.inductionOn with
    | tmul s p =>
      simp only [ρS, ρ, Representation.baseChange_apply, LinearMap.baseChange_tmul,
        TauCeti.Representation.ofModule'_apply]
      change BalancedExtension.tmul πS (algebraMap S S[G] s) (MonoidAlgebra.single g (1 : R) • p) =
        MonoidAlgebra.single g (1 : S) • BalancedExtension.tmul πS (algebraMap S S[G] s) p
      rw [show MonoidAlgebra.single g (1 : S) = πS (MonoidAlgebra.single g 1) by
        rw [MonoidAlgebra.mapRingHom_single, map_one], BalancedExtension.smul_tmul,
        BalancedExtension.tmul_smul, Algebra.commutes]
    | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, smul_add]
  have hfp (p : P) :
      fwd (BalancedExtension.tmul πS 1 p) = ρS.asModuleEquiv.symm ((1 : S) ⊗ₜ[R] p) :=
    (BalancedExtension.lift_tmul (Q := ρS.asModule) gS 1 p).trans (one_smul _ _)
  refine LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext fun w ↦ ?_)
    (BalancedExtension.hom_ext fun p ↦ ?_)
  · rw [← ρS.asModuleEquiv.symm_apply_apply w]
    induction ρS.asModuleEquiv w using TensorProduct.inductionOn with
    | tmul s p =>
      change fwd (bwdT (ρS.asModuleEquiv (ρS.asModuleEquiv.symm (s ⊗ₜ[R] p)))) = _
      rw [ρS.asModuleEquiv.apply_symm_apply]; change fwd (BalancedExtension.tmul πS _ p) = _
      rw [BalancedExtension.tmul_eq_smul_one_tmul, map_smul, hfp, ← ρS.asModuleEquiv_symm_map_smul,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]; rfl
    | add _ _ hx hy =>
      simp only [map_add, LinearMap.comp_apply, LinearMap.id_apply] at hx hy ⊢; rw [hx, hy]
  · rw [LinearMap.id_apply]
    change bwdT (ρS.asModuleEquiv (fwd (BalancedExtension.tmul πS 1 p))) = _
    rw [hfp, ρS.asModuleEquiv.apply_symm_apply]
    exact congrArg (BalancedExtension.tmul πS · p) (map_one _)
end LatticeTransportHelpers
section DVRLattice
variable {R K k : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
  [Field k] [Algebra R k] {n p : ℕ} [Fact p.Prime] [CharP k p]
  (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
  {μ : n.Partition} (hμ : μ.IsCore p)
include K hπ_ker hμ

/-- **Lemma 8(3) (DVR lattice reduction form).** For a `p`-core `μ ⊢ n`, any f.g. free
`R[S_n]`-lattice `L` with `K ⊗_R L ≃_{K[S_n]} S_K^μ` reduces to a simple and projective
`k[S_n]`-module `k ⊗_R L`. -/
theorem isSimpleModule_and_projective_reduction_specht_lattice
    (L : Type w) [AddCommGroup L] [Module R L] [Module R[Equiv.Perm (Fin n)] L]
    [IsScalarTower R R[Equiv.Perm (Fin n)] L] [Module.Finite R L] [Module.Free R L]
    (eK : (Representation.baseChange K
        (Representation.ofModule' (k := R) (G := Equiv.Perm (Fin n)) L)).asModule
        ≃ₗ[K[Equiv.Perm (Fin n)]] (Representation.asModule (spechtModule (R := K) μ).ρ)) :
    IsSimpleModule k[Equiv.Perm (Fin n)] (Representation.baseChange k
        (Representation.ofModule' (k := R) (G := Equiv.Perm (Fin n)) L)).asModule ∧
      Module.Projective k[Equiv.Perm (Fin n)] (Representation.baseChange k
        (Representation.ofModule' (k := R) (G := Equiv.Perm (Fin n)) L)).asModule := by
  let G := Equiv.Perm (Fin n); let eFin := latticeToFinFunEquiv R L
  let L' := Fin (Module.finrank R L) → R; let _ := transportMonoidAlgebraModule R G eFin
  have _ := transportMonoidAlgebraModule_isScalarTower R G eFin
  let eL := transportMonoidAlgebraLinearEquiv R G eFin
  let eK' := (baseChangeEquivOfLinearEquiv R K G eL.symm).trans eK
  have hdim_L' : Module.finrank R L' = TauCeti.standardCount (YoungDiagram.ofPartition μ) := by
    let ρKL' := Representation.baseChange K (Representation.ofModule' (k := R) (G := G) L')
    rw [← Module.finrank_baseChange (R := K) (S := R) (M' := L'), ← ρKL'.asModuleEquiv.finrank_eq,
      (eK'.restrictScalars K).finrank_eq,
      (Representation.asModuleEquiv (spechtModule (R := K) μ).ρ).finrank_eq,
      finrank_spechtModule_ring]
  have hEnd : ∀ f : (Representation.baseChange K
      (Representation.ofModule' (k := R) (G := G) L')).asModule →ₗ[K[G]] _,
      ∃ c : K, f = c • LinearMap.id := fun f ↦ by
    obtain ⟨c, hc⟩ := exists_eq_smul_id_end_spechtModule_of_charZero K μ
      (eK'.toLinearMap ∘ₗ f ∘ₗ eK'.symm.toLinearMap)
    refine ⟨c, LinearMap.ext fun x ↦ eK'.injective ?_⟩
    have hx := LinearMap.congr_fun hc (eK' x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
      LinearMap.smul_apply, LinearMap.id_apply] at hx
    exact hx.trans ((eK'.restrictScalars K).map_smul c x).symm
  obtain ⟨hsimp', _⟩ :=
    RepresentationTheory.Modular.isSimpleModule_and_projective_of_not_prime_dvd_index
      (R := R) (K := K) (k := k) (G := G) (p := p) L'
      (hdim_L'.symm ▸ Nat.pos_of_ne_zero (TauCeti.standardCount_ne_zero _)) hEnd hπ_ker
      (hdim_L'.symm ▸ standardCount_dvd_card_perm μ)
      (hdim_L'.symm ▸ not_prime_dvd_card_perm_div_standardCount_of_isCore hμ)
  let ek := baseChangeEquivOfLinearEquiv R k G eL.symm
  exact ⟨ek.isSimpleModule_iff.mp hsimp', Module.Projective.of_equiv ek⟩

/-- **Lemma 8(3) (balanced-extension form).** Under the hypotheses above, `k[S_n] ⊗_{R[S_n]} L`
is both simple and projective over `k[S_n]`. -/
theorem isSimpleModule_and_projective_balancedExtension_specht_lattice
    (L : Type w) [AddCommGroup L] [Module R L] [Module R[Equiv.Perm (Fin n)] L]
    [IsScalarTower R R[Equiv.Perm (Fin n)] L] [Module.Finite R L] [Module.Free R L]
    (eK : (Representation.baseChange K
        (Representation.ofModule' (k := R) (G := Equiv.Perm (Fin n)) L)).asModule
        ≃ₗ[K[Equiv.Perm (Fin n)]] (Representation.asModule (spechtModule (R := K) μ).ρ)) :
    IsSimpleModule k[Equiv.Perm (Fin n)] (BalancedExtension
        (MonoidAlgebra.mapRingHom (Equiv.Perm (Fin n)) (algebraMap R k)) L) ∧
      Module.Projective k[Equiv.Perm (Fin n)] (BalancedExtension
        (MonoidAlgebra.mapRingHom (Equiv.Perm (Fin n)) (algebraMap R k)) L) :=
  let eB := balancedExtensionBaseChangeEquiv (R := R) (S := k) (G := Equiv.Perm (Fin n)) L
  let ⟨hsimp, _⟩ := isSimpleModule_and_projective_reduction_specht_lattice hπ_ker hμ L eK
  ⟨eB.isSimpleModule_iff.mpr hsimp, Module.Projective.of_equiv eB.symm⟩

/-- **Lemma 8(3) (quotient-module form).** When `R → k` is surjective (`ker = m_R`),
`L ⧸ (m_R • ⊤)` is simple and projective over `k[S_n]`. -/
theorem isSimpleModule_and_projective_quotient_specht_lattice
    (hπ_surj : Function.Surjective (algebraMap R k))
    (L : Type w) [AddCommGroup L] [Module R L] [Module R[Equiv.Perm (Fin n)] L]
    [IsScalarTower R R[Equiv.Perm (Fin n)] L] [Module.Finite R L] [Module.Free R L]
    (eK : (Representation.baseChange K
        (Representation.ofModule' (k := R) (G := Equiv.Perm (Fin n)) L)).asModule
        ≃ₗ[K[Equiv.Perm (Fin n)]] (Representation.asModule (spechtModule (R := K) μ).ρ)) :
    let _ := RepresentationTheory.Modular.residueQuotientModule R k
      (Equiv.Perm (Fin n)) hπ_surj hπ_ker L
    IsSimpleModule k[Equiv.Perm (Fin n)] (L ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R L))) ∧
      Module.Projective k[Equiv.Perm (Fin n)]
        (L ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R L))) := by
  intro _; let ⟨hsimp, _⟩ := isSimpleModule_and_projective_reduction_specht_lattice hπ_ker hμ L eK
  let eQ := RepresentationTheory.Modular.residueQuotientEquivBaseChange R k
    (Equiv.Perm (Fin n)) hπ_surj hπ_ker L
  exact ⟨eQ.isSimpleModule_iff.mpr hsimp, Module.Projective.of_equiv eQ.symm⟩

/-- **Lemma 8(3) (canonical integral Specht lattice over a DVR).** `S_k^μ` for a `p`-core `μ` is
simple and projective over `k[S_n]`. -/
theorem isSimpleModule_and_projective_spechtModule_of_dvr :
    IsSimpleModule k[Equiv.Perm (Fin n)] (Representation.asModule (spechtModule (R := k) μ).ρ) ∧
      Module.Projective k[Equiv.Perm (Fin n)]
        (Representation.asModule (spechtModule (R := k) μ).ρ) :=
  let L := Representation.asModule (spechtModule (R := R) μ).ρ
  have _ : Module.Finite R L := moduleFinite_spechtModule R μ
  have _ : Module.Free R L := moduleFree_spechtModule R μ
  let eL_rep := TauCeti.Representation.equivOfAsModuleLinearEquiv
    (TauCeti.Representation.ofModule'AsModuleEquiv (k := R) (G := Equiv.Perm (Fin n)) L)
  let ⟨hsimp, _⟩ := isSimpleModule_and_projective_reduction_specht_lattice hπ_ker hμ L <|
    (TauCeti.Representation.asModuleLinearEquivOfEquiv (eL_rep.baseChange K)).trans
      (spechtModuleBaseChangeEquiv R K μ)
  let ek := (TauCeti.Representation.asModuleLinearEquivOfEquiv (eL_rep.baseChange k)).trans
    (spechtModuleBaseChangeEquiv R k μ)
  ⟨ek.isSimpleModule_iff.mp hsimp, Module.Projective.of_equiv ek⟩
end DVRLattice
section WittVectorCore

/-- **Witt-vector lattice specialization of Lemma 8(3).** Over a perfect field `k` of
char. `p`, any f.g. free `W(k)[S_n]`-lattice `L` with generic fiber `S_{Frac(W(k))}^μ` (`μ` a
`p`-core) reduces along `WittVector.constantCoeff` to a simple and projective `k[S_n]`-module. -/
theorem isSimpleModule_and_projective_reduction_specht_lattice_wittVector
    {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
    [Algebra (WittVector p k) k] (hAlg : algebraMap (WittVector p k) k = WittVector.constantCoeff)
    {n : ℕ} {μ : n.Partition} (hμ : μ.IsCore p)
    (L : Type w) [AddCommGroup L] [Module (WittVector p k) L]
    [Module (WittVector p k)[Equiv.Perm (Fin n)] L]
    [IsScalarTower (WittVector p k) (WittVector p k)[Equiv.Perm (Fin n)] L]
    [Module.Finite (WittVector p k) L] [Module.Free (WittVector p k) L]
    (eK : (Representation.baseChange (FractionRing (WittVector p k))
        (Representation.ofModule' (k := WittVector p k) (G := Equiv.Perm (Fin n)) L)).asModule
        ≃ₗ[(FractionRing (WittVector p k))[Equiv.Perm (Fin n)]]
      (Representation.asModule (spechtModule (R := FractionRing (WittVector p k)) μ).ρ)) :
    IsSimpleModule k[Equiv.Perm (Fin n)] (Representation.baseChange k
        (Representation.ofModule' (k := WittVector p k) (G := Equiv.Perm (Fin n)) L)).asModule ∧
      Module.Projective k[Equiv.Perm (Fin n)] (Representation.baseChange k
        (Representation.ofModule' (k := WittVector p k)
          (G := Equiv.Perm (Fin n)) L)).asModule :=
  isSimpleModule_and_projective_reduction_specht_lattice
    (hAlg ▸ RepresentationTheory.Modular.wittVector_ker_constantCoeff_eq_maximalIdeal p k) hμ L eK

/-- **Witt-vector specialization of Lemma 8(3) for `spechtModule`.** Over a perfect field `k` of
char. `p`, `S_k^μ` is simple and projective whenever `μ` is a `p`-core. -/
theorem isSimpleModule_and_projective_spechtModule_wittVector
    {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
    [Algebra (WittVector p k) k] (hAlg : algebraMap (WittVector p k) k = WittVector.constantCoeff)
    {n : ℕ} {μ : n.Partition} (hμ : μ.IsCore p) :
    IsSimpleModule k[Equiv.Perm (Fin n)] (Representation.asModule (spechtModule (R := k) μ).ρ) ∧
      Module.Projective k[Equiv.Perm (Fin n)]
        (Representation.asModule (spechtModule (R := k) μ).ρ) :=
  isSimpleModule_and_projective_spechtModule_of_dvr
    (R := WittVector p k) (K := FractionRing (WittVector p k)) (k := k)
    (hAlg ▸ RepresentationTheory.Modular.wittVector_ker_constantCoeff_eq_maximalIdeal p k) hμ
end WittVectorCore
section ArbitraryFieldCore
private theorem isIrreducible_of_isIrreducible_baseChange
    {k : Type u} {G : Type v} {V : Type w} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (k' : Type w') [Field k'] [Algebra k k'] {ρ : Representation k G V}
    (h : (Representation.baseChange k' ρ).IsIrreducible) : ρ.IsIrreducible := by
  have _ := h.nontrivial
  have : Nontrivial V := Module.nontrivial_of_finrank_pos <|
    (Module.finrank_pos (R := k') (M := k' ⊗[k] V)).trans_eq Module.finrank_baseChange
  refine ⟨fun W ↦ ?_⟩
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective W.toSubmodule.subtype
    W.toSubmodule.ker_subtype
  let f := W.toSubmodule.subtype.baseChange k'
  have hinj : Function.Injective f := Function.HasLeftInverse.injective ⟨r.baseChange k', fun x ↦
    LinearMap.congr_fun ((LinearMap.baseChange_comp (f := W.toSubmodule.subtype) r).symm.trans
      (by rw [hr, LinearMap.baseChange_id])) x⟩
  have hcomm (g : G) (z : k' ⊗[k] W.toSubmodule) :
      f (Representation.baseChange k' W.toRepresentation g z) =
        Representation.baseChange k' ρ g (f z) := by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ =>
      simp only [f, Representation.baseChange_apply, LinearMap.baseChange_tmul,
        Submodule.coe_subtype, Subrepresentation.toRepresentation_apply]; rfl
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  let W' : Subrepresentation (Representation.baseChange k' ρ) :=
    { toSubmodule := LinearMap.range f
      apply_mem_toSubmodule := fun g _ ⟨y, hy⟩ ↦
        ⟨Representation.baseChange k' W.toRepresentation g y, hy ▸ hcomm g y⟩ }
  rcases h.eq_bot_or_eq_top W' with hbot | htop
  · left; apply Subrepresentation.toSubmodule_injective
    have hrange : LinearMap.range f = ⊥ := congrArg Subrepresentation.toSubmodule hbot
    have : Subsingleton (k' ⊗[k] W.toSubmodule) := ⟨fun a b ↦ hinj <|
      ((Submodule.mem_bot _).mp (hrange ▸ LinearMap.mem_range_self _ a)).trans
        ((Submodule.mem_bot _).mp (hrange ▸ LinearMap.mem_range_self _ b)).symm⟩
    exact Submodule.finrank_eq_zero.mp <| by
      rw [← Module.finrank_baseChange (R := k') (S := k), Module.finrank_zero_of_subsingleton]
  · right; apply Subrepresentation.toSubmodule_injective
    exact Submodule.eq_top_of_finrank_eq <|
      (Module.finrank_baseChange (R := k') (S := k)).symm.trans <|
        (LinearEquiv.ofBijective f ⟨hinj, LinearMap.range_eq_top.mp
          (congrArg Subrepresentation.toSubmodule htop)⟩).finrank_eq.trans Module.finrank_baseChange

/-- **Lemma 8(3) (irreducibility over an arbitrary field of characteristic `p`).** For any prime
`p`, any field `k` of characteristic `p`, and any `p`-core `μ`, `spechtModule (R := k) μ` is
irreducible. -/
theorem isIrreducible_spechtModule_of_isCore {k : Type u} [Field k] {n p : ℕ} [Fact p.Prime]
    [CharP k p] {μ : n.Partition} (hμ : μ.IsCore p) :
    Representation.IsIrreducible (spechtModule (R := k) μ).ρ := by
  let kbar := AlgebraicClosure k
  let _ := RepresentationTheory.Modular.wittVectorResidueAlgebra p kbar
  have hirr_bar := (Representation.irreducible_iff_isSimpleModule_asModule _).mpr
    (isSimpleModule_and_projective_spechtModule_wittVector (p := p) (k := kbar) rfl hμ).1
  have _ := moduleFinite_spechtModule k μ
  exact isIrreducible_of_isIrreducible_baseChange kbar <|
    Representation.isIrreducible_of_linearEquiv
      (spechtModuleBaseChangeRepEquiv k kbar μ).symm.toLinearEquiv
      (fun g v ↦ LinearMap.congr_fun
        ((spechtModuleBaseChangeRepEquiv k kbar μ).symm.isIntertwining' g) v) hirr_bar

/-- **Lemma 8(3) (simplicity over an arbitrary field of characteristic `p`).** -/
theorem isSimpleModule_spechtModule_of_isCore {k : Type u} [Field k] {n p : ℕ} [Fact p.Prime]
    [CharP k p] {μ : n.Partition} (hμ : μ.IsCore p) :
    IsSimpleModule k[Equiv.Perm (Fin n)] (Representation.asModule (spechtModule (R := k) μ).ρ) :=
  (Representation.irreducible_iff_isSimpleModule_asModule _).mp
    (isIrreducible_spechtModule_of_isCore hμ)

/-- **Lemma 8(3) (`FDRep` simplicity over an arbitrary field of characteristic `p`).** -/
theorem simple_spechtModule_of_isCore {k : Type u} [Field k] {n p : ℕ} [Fact p.Prime] [CharP k p]
    {μ : n.Partition} (hμ : μ.IsCore p) : CategoryTheory.Simple (spechtModule (R := k) μ) :=
  (FDRep.simple_iff_isIrreducible _).mpr (isIrreducible_spechtModule_of_isCore hμ)

/-- **Lemma 8(3) (projectivity over an arbitrary field of characteristic `p`).** -/
theorem projective_spechtModule_of_isCore {k : Type u} [Field k] {n p : ℕ} [Fact p.Prime]
    [CharP k p] {μ : n.Partition} (hμ : μ.IsCore p) :
    Module.Projective k[Equiv.Perm (Fin n)]
      (Representation.asModule (spechtModule (R := k) μ).ρ) := by
  let _ : PerfectRing (ZMod p) p :=
    PerfectRing.ofSurjective (ZMod p) p fun y ↦ ⟨y, by rw [frobenius_def, ZMod.pow_card]⟩
  let _ := RepresentationTheory.Modular.wittVectorResidueAlgebra p (ZMod p)
  have _ : Module.Projective (ZMod p)[Equiv.Perm (Fin n)]
      (Representation.asModule (spechtModule (R := ZMod p) μ).ρ) :=
    (isSimpleModule_and_projective_spechtModule_wittVector (p := p) (k := ZMod p) rfl hμ).2
  let _ := ZMod.algebra k p
  exact Module.Projective.of_equiv (spechtModuleBalancedExtensionEquiv (ZMod p) k μ)

/-- **Lemma 8(3) (`FDRep` projectivity over an arbitrary field of characteristic `p`).** -/
theorem categoricalProjective_spechtModule_of_isCore {k : Type u} [Field k] {n p : ℕ}
    [Fact p.Prime] [CharP k p] {μ : n.Partition} (hμ : μ.IsCore p) :
    CategoryTheory.Projective (spechtModule (R := k) μ) :=
  (RepresentationTheory.Modular.projective_fdRep_iff_moduleProjective _).mpr
    (projective_spechtModule_of_isCore hμ)
end ArbitraryFieldCore
end RepresentationTheory.SymmetricGroup
/-! ### Part 4: Jordan--Hölder Subquotients, Brauer--Nesbitt Lattice Invariance, and Monotonicity -/
namespace RepresentationTheory.Modular
section Subquotients
private theorem isNoetherian_asModule {k : Type u} {G : Type v} {V : Type w} [Field k] [Monoid G]
    [AddCommGroup V] [Module k V] [Module.Finite k V] (ρ : Representation k G V) :
    IsNoetherian k[G] ρ.asModule :=
  have _ := Module.Finite.equiv ρ.asModuleEquiv.symm; isNoetherian_of_tower k inferInstance
private theorem isArtinian_asModule {k : Type u} {G : Type v} {V : Type w} [Field k] [Monoid G]
    [AddCommGroup V] [Module k V] [Module.Finite k V] (ρ : Representation k G V) :
    IsArtinian k[G] ρ.asModule :=
  have _ := Module.Finite.equiv ρ.asModuleEquiv.symm; isArtinian_of_tower k inferInstance
private theorem jordanHolderMultiplicity_pos_of_subquotient_aux
    {A : Type u} [Ring A] {M : Type v} [AddCommGroup M] [Module A M]
    [IsNoetherian A M] [IsArtinian A M] {S : Type w} [AddCommGroup S] [Module A S]
    [IsSimpleModule A S] {W₁ W₂ : Submodule A M} (e : S ≃ₗ[A] (↥W₂ ⧸ W₁.submoduleOf W₂)) :
    0 < TauCeti.jordanHolderMultiplicity A M S :=
  have _ := IsSimpleModule.congr e.symm
  lt_of_lt_of_le Nat.zero_lt_one <|
    ((TauCeti.jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv S e.symm) ▸
      TauCeti.jordanHolderMultiplicity_le_of_surjective (W₁.submoduleOf W₂).mkQ
        (Submodule.mkQ_surjective _)).trans
      (TauCeti.jordanHolderMultiplicity_le_of_injective W₂.subtype W₂.injective_subtype)

/-- `S` has positive Jordan--Hölder multiplicity in `M` iff `S` is a subquotient of `M`. -/
theorem jordanHolderMultiplicity_pos_iff_exists_subquotient
    {A : Type u} [Ring A] {M : Type v} [AddCommGroup M] [Module A M]
    [IsNoetherian A M] [IsArtinian A M]
    {S : Type w} [AddCommGroup S] [Module A S] [IsSimpleModule A S] :
    0 < TauCeti.jordanHolderMultiplicity A M S ↔
      ∃ W₁ W₂ : Submodule A M, W₁ ≤ W₂ ∧ Nonempty (S ≃ₗ[A] (↥W₂ ⧸ W₁.submoduleOf W₂)) :=
  ⟨fun hpos ↦ by
    obtain ⟨s, hbot, htop⟩ := exists_compositionSeries_of_isNoetherian_isArtinian A M
    obtain ⟨i, hi⟩ := (TauCeti.jordanHolderMultiplicity_ne_zero_iff s hbot htop S).mp hpos.ne'
    obtain ⟨hi⟩ := TauCeti.isCompositionFactorAt_iff.mp hi
    exact ⟨s i.castSucc, s i.succ, (s.step i).le, ⟨hi.symm⟩⟩,
   fun ⟨_, _, _, ⟨e⟩⟩ ↦ jordanHolderMultiplicity_pos_of_subquotient_aux e⟩

/-- Any simple module isomorphic to `↥W₂ ⧸ W₁.submoduleOf W₂` occurs with positive multiplicity. -/
theorem jordanHolderMultiplicity_pos_of_subquotient {A : Type u} [Ring A] {M : Type v}
    [AddCommGroup M] [Module A M] [IsNoetherian A M] [IsArtinian A M] {S : Type w}
    [AddCommGroup S] [Module A S] [IsSimpleModule A S] {W₁ W₂ : Submodule A M}
    (e : S ≃ₗ[A] (↥W₂ ⧸ W₁.submoduleOf W₂)) :
    0 < TauCeti.jordanHolderMultiplicity A M S := jordanHolderMultiplicity_pos_of_subquotient_aux e

/-- `S` has Jordan--Hölder multiplicity `0` in `M` iff `S` is not a subquotient of `M`. -/
theorem jordanHolderMultiplicity_eq_zero_iff_not_exists_subquotient {A : Type u} [Ring A]
    {M : Type v} [AddCommGroup M] [Module A M] [IsNoetherian A M] [IsArtinian A M]
    {S : Type w} [AddCommGroup S] [Module A S] [IsSimpleModule A S] :
    TauCeti.jordanHolderMultiplicity A M S = 0 ↔
      ¬ ∃ W₁ W₂ : Submodule A M, W₁ ≤ W₂ ∧ Nonempty (S ≃ₗ[A] (↥W₂ ⧸ W₁.submoduleOf W₂)) := by
  rw [← not_ne_iff, ← Nat.pos_iff_ne_zero, jordanHolderMultiplicity_pos_iff_exists_subquotient]

/-- If `S` has positive multiplicity in `V` in `FDRep k G` and `P` is projective, `S ⊗ P` is a
direct summand of `V ⊗ P`. -/
theorem exists_retract_tensor_right_of_jordanHolderMultiplicity_pos
    {k : Type u} {G : Type v} [Field k] [Group G] [Finite G]
    {V S : FDRep k G} [CategoryTheory.Simple S] (P : FDRep k G) [CategoryTheory.Projective P]
    (hpos :
      let _ := Module.Finite.equiv (Representation.asModuleEquiv V.ρ).symm
      let _ : IsNoetherian k[G] (Representation.asModule V.ρ) :=
        isNoetherian_of_tower k inferInstance
      let _ : IsArtinian k[G] (Representation.asModule V.ρ) :=
        isArtinian_of_tower k inferInstance
      0 < TauCeti.jordanHolderMultiplicity k[G]
        (Representation.asModule V.ρ) (Representation.asModule S.ρ)) :
    ∃ (i : S ⊗ P ⟶ V ⊗ P) (r : V ⊗ P ⟶ S ⊗ P), i ≫ r = 𝟙 (S ⊗ P) :=
  have _ := isNoetherian_asModule V.ρ; have _ := isArtinian_asModule V.ρ
  let ⟨_, _, _, ⟨e⟩⟩ := jordanHolderMultiplicity_pos_iff_exists_subquotient.mp hpos
  exists_retract_tensor_right_of_subquotient P e

/-- Modules with equal classes in `G₀(mod A)` have identical Jordan--Hölder multiplicities. -/
theorem jordanHolderMultiplicity_eq_of_exactK0_of_eq {A : Type u} [Ring A] [IsArtinianRing A]
    {M N : FGModuleCat.{u} A}
    (heq : (TauCeti.ExactK0.of M : TauCeti.ExactK0 (TauCeti.finiteModulesExactStructure A)) =
      TauCeti.ExactK0.of N) (S : Type w) [AddCommGroup S] [Module A S] :
    TauCeti.jordanHolderMultiplicity A M S = TauCeti.jordanHolderMultiplicity A N S := by
  have hc := congrArg (TauCeti.jordanHolderCoordinate A S) heq
  rwa [TauCeti.jordanHolderCoordinate_of, TauCeti.jordanHolderCoordinate_of, Nat.cast_inj] at hc
end Subquotients
section FinitenessHelpers
variable (R k : Type u) (G : Type v) [CommRing R] [Field k] [Algebra R k] [Monoid G]

/-- Scalar extension of a finitely generated `R[G]`-module to `k` is Noetherian over `k[G]`. -/
theorem isNoetherian_baseChange (L : Type w) [AddCommGroup L] [Module R L] [Module R[G] L]
    [IsScalarTower R R[G] L] [Module.Finite R L] :
    IsNoetherian k[G]
      (Representation.baseChange k (Representation.ofModule' (k := R) (G := G) L)).asModule :=
  isNoetherian_asModule _

/-- Scalar extension of a finitely generated `R[G]`-module to `k` is Artinian over `k[G]`. -/
theorem isArtinian_baseChange (L : Type w) [AddCommGroup L] [Module R L] [Module R[G] L]
    [IsScalarTower R R[G] L] [Module.Finite R L] :
    IsArtinian k[G]
      (Representation.baseChange k (Representation.ofModule' (k := R) (G := G) L)).asModule :=
  isArtinian_asModule _

/-- `L ⧸ m_R L` of a finitely generated `R[G]`-module is Noetherian over `k[G]`. -/
theorem isNoetherian_residueQuotient [IsLocalRing R]
    (hπ_surj : Function.Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    (L : Type w) [AddCommGroup L] [Module R L] [Module R[G] L] [IsScalarTower R R[G] L]
    [Module.Finite R L] :
    let _ := residueQuotientModule R k G hπ_surj hπ_ker L
    IsNoetherian k[G] (L ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R L))) :=
  let _ := residueQuotientModule R k G hπ_surj hπ_ker L
  (LinearEquiv.isNoetherian_iff (residueQuotientEquivBaseChange R k G hπ_surj hπ_ker L)).mpr
    (isNoetherian_baseChange R k G L)

/-- `L ⧸ m_R L` of a finitely generated `R[G]`-module is Artinian over `k[G]`. -/
theorem isArtinian_residueQuotient [IsLocalRing R]
    (hπ_surj : Function.Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    (L : Type w) [AddCommGroup L] [Module R L] [Module R[G] L] [IsScalarTower R R[G] L]
    [Module.Finite R L] :
    let _ := residueQuotientModule R k G hπ_surj hπ_ker L
    IsArtinian k[G] (L ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R L))) :=
  let _ := residueQuotientModule R k G hπ_surj hπ_ker L
  (LinearEquiv.isArtinian_iff (residueQuotientEquivBaseChange R k G hπ_surj hπ_ker L)).mpr
    (isArtinian_baseChange R k G L)
end FinitenessHelpers
section UniverseTransportHelpers
open scoped TensorProduct
private theorem isDomain_of_ringEquiv {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    [IsDomain B] (e : A ≃+* B) : IsDomain A := Function.Injective.isDomain e.toRingHom e.injective
private theorem isDVR_of_ringEquiv {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    [IsDomain B] [IsDiscreteValuationRing B] (e : A ≃+* B) :
    let _ := isDomain_of_ringEquiv e; IsDiscreteValuationRing A :=
  let _ := isDomain_of_ringEquiv e
  IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e.symm
@[instance_reducible]
private def uliftAlgebra (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    Algebra (ULift.{v} R) (ULift.{v} S) := ULift.algebra' R (ULift.{v} S)
private theorem isFractionRing_ulift (R K : Type u) [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] :
    let _ := uliftAlgebra.{u, v} R K
    let _ := isDomain_of_ringEquiv (ULift.ringEquiv (R := R) : ULift.{v} R ≃+* R)
    IsFractionRing (ULift.{v} R) (ULift.{v} K) := by
  let eR : ULift.{v} R ≃+* R := ULift.ringEquiv; let eK : ULift.{v} K ≃+* K := ULift.ringEquiv
  let _ := uliftAlgebra.{u, v} R K; let _ := isDomain_of_ringEquiv eR
  refine
    { map_units := fun r ↦ IsUnit.mk0 _ (fun h0 ↦ nonZeroDivisors.coe_ne_zero r <|
        eR.injective <| IsFractionRing.injective R K
          (((congrArg eK h0).trans (map_zero eK)).trans (map_zero _).symm))
      surj := fun z ↦ ?_
      exists_of_eq := fun h ↦ ⟨1, by
        simp [((eK.symm.injective.comp (IsFractionRing.injective R K)).comp eR.injective) h]⟩ }
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := R) (eK z)
  refine ⟨⟨eR.symm a, ⟨eR.symm b, mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 ↦
    nonZeroDivisors.coe_ne_zero ⟨b, hb⟩ (eR.symm.injective (h0.trans (map_zero _).symm))⟩⟩,
    eK.injective ?_⟩
  rw [map_mul]; change eK z * algebraMap R K (eR (eR.symm b)) = algebraMap R K (eR (eR.symm a))
  rw [eR.apply_symm_apply, eR.apply_symm_apply, ← hab]
  exact div_mul_cancel₀ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb)
private theorem surjective_algebraMap_ulift (R k : Type u) [CommRing R] [CommRing k] [Algebra R k]
    (hπ_surj : Function.Surjective (algebraMap R k)) :
    let _ := uliftAlgebra.{u, v} R k
    Function.Surjective (algebraMap (ULift.{v} R) (ULift.{v} k)) :=
  (ULift.ringEquiv (R := k)).symm.surjective.comp
    (hπ_surj.comp (ULift.ringEquiv (R := R)).surjective)
private theorem ker_algebraMap_ulift (R k : Type u) [CommRing R] [IsLocalRing R]
    [CommRing k] [Algebra R k]
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R) :
    let _ := (ULift.ringEquiv (R := R) : ULift.{v} R ≃+* R).symm.isLocalRing
    let _ := uliftAlgebra.{u, v} R k
    RingHom.ker (algebraMap (ULift.{v} R) (ULift.{v} k)) =
      IsLocalRing.maximalIdeal (ULift.{v} R) := by
  let eR : ULift.{v} R ≃+* R := ULift.ringEquiv; let ek : ULift.{v} k ≃+* k := ULift.ringEquiv
  let _ := eR.symm.isLocalRing; let _ := uliftAlgebra.{u, v} R k; ext x
  rw [RingHom.mem_ker, IsLocalRing.mem_maximalIdeal,
    show algebraMap (ULift.{v} R) (ULift.{v} k) x = ek.symm (algebraMap R k (eR x)) from rfl,
    map_eq_zero_iff _ ek.symm.injective, ← RingHom.mem_ker, hπ_ker, IsLocalRing.mem_maximalIdeal]
  exact not_congr ⟨fun h ↦ by simpa using h.map eR.symm.toRingHom, fun h ↦ h.map eR.toRingHom⟩
private noncomputable def monoidAlgebraRingEquivOfEquivs {R : Type u} {S : Type u'} [CommRing R]
    [CommRing S] (eR : R ≃+* S) {G : Type v} {H : Type v'} [Group G] [Group H] (eG : G ≃* H) :
    R[G] ≃+* S[H] :=
  let φ := (MonoidAlgebra.mapDomainRingEquiv S eG).toRingHom.comp
    (MonoidAlgebra.mapRingHom G eR.toRingHom)
  let ψ := (MonoidAlgebra.mapRingHom G eR.symm.toRingHom).comp
    (MonoidAlgebra.mapDomainRingEquiv S eG).symm.toRingHom
  { toFun := φ, invFun := ψ, map_mul' := φ.map_mul, map_add' := φ.map_add
    left_inv := fun x ↦ by induction x using MonoidAlgebra.induction_linear with
      | zero => simp [φ, ψ] | add _ _ hx hy => rw [map_add, map_add, hx, hy]
      | single _ _ => simp [φ, ψ, MonoidAlgebra.mapDomainRingEquiv_eq_mapDomain]
    right_inv := fun y ↦ by induction y using MonoidAlgebra.induction_linear with
      | zero => simp [φ, ψ] | add _ _ hx hy => rw [map_add, map_add, hx, hy]
      | single _ _ => simp [φ, ψ, MonoidAlgebra.mapDomainRingEquiv_eq_mapDomain] }
private theorem monoidAlgebraRingEquivOfEquivs_single {R : Type u} {S : Type u'} [CommRing R]
    [CommRing S] (eR : R ≃+* S) {G : Type v} {H : Type v'} [Group G] [Group H] (eG : G ≃* H)
    (g : G) (r : R) :
    monoidAlgebraRingEquivOfEquivs eR eG (MonoidAlgebra.single g r) =
      MonoidAlgebra.single (eG g) (eR r) := by
  change (MonoidAlgebra.mapDomainRingEquiv S eG)
      (MonoidAlgebra.mapRingHom G eR.toRingHom (MonoidAlgebra.single g r)) = _
  rw [MonoidAlgebra.mapRingHom_single, MonoidAlgebra.mapDomainRingEquiv_eq_mapDomain,
    MonoidAlgebra.mapDomain_single]; rfl
private noncomputable def uliftMonoidAlgebraEquiv (K : Type u) (G : Type v)
    [CommRing K] [Group G] : (ULift.{v} K)[ULift.{u} G] ≃+* K[G] :=
  monoidAlgebraRingEquivOfEquivs (ULift.ringEquiv (R := K)) (MulEquiv.ulift : ULift.{u} G ≃* G)
private def compHomId {A : Type u} {B : Type v} [Ring A] [Ring B] (e : A ≃+* B)
    (M : Type w) [AddCommGroup M] [Module B M] :
    let _ := Module.compHom M e.toRingHom; M →ₛₗ[e.symm.toRingHom] M :=
  let _ := Module.compHom M e.toRingHom
  { toFun := id, map_add' := fun _ _ ↦ rfl
    map_smul' := fun b x ↦ (congrArg (· • x) (e.apply_symm_apply b)).symm }
private theorem isNoetherian_compHom {A : Type u} {B : Type v} [Ring A] [Ring B] (e : A ≃+* B)
    (M : Type w) [AddCommGroup M] [Module B M] [IsNoetherian B M] :
    let _ := Module.compHom M e.toRingHom; IsNoetherian A M :=
  let _ := Module.compHom M e.toRingHom
  let _ : RingHomSurjective e.symm.toRingHom := ⟨e.symm.surjective⟩
  isNoetherian_of_surjective (compHomId e M) (LinearMap.range_eq_top.mpr Function.surjective_id)
private theorem isArtinian_compHom {A : Type u} {B : Type v} [Ring A] [Ring B] (e : A ≃+* B)
    (M : Type w) [AddCommGroup M] [Module B M] [IsArtinian B M] :
    let _ := Module.compHom M e.toRingHom; IsArtinian A M :=
  let _ := Module.compHom M e.toRingHom; let _ : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
  let f : M →ₛₗ[e.toRingHom] M :=
    { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  (LinearMap.isArtinian_iff_of_bijective f Function.bijective_id).mpr inferInstance
private theorem jordanHolderMultiplicity_compHom_eq {A : Type u} {B : Type v} [Ring A] [Ring B]
    (e : A ≃+* B) (M : Type w₁) [AddCommGroup M] [Module B M] [IsNoetherian B M] [IsArtinian B M]
    (S : Type w₂) [AddCommGroup S] [Module B S] :
    let _ := Module.compHom M e.toRingHom; let _ := Module.compHom S e.toRingHom
    let _ := isNoetherian_compHom e M; let _ := isArtinian_compHom e M
    TauCeti.jordanHolderMultiplicity A M S = TauCeti.jordanHolderMultiplicity B M S := by
  intro _ _ _ _; have _ : RingHomSurjective e.symm.toRingHom := ⟨e.symm.surjective⟩
  let eSub : Submodule A M ≃o Submodule B M :=
    { toFun := fun N ↦
        { carrier := N, add_mem' := N.add_mem, zero_mem' := N.zero_mem
          smul_mem' := fun b _ hx ↦ by
            have h := N.smul_mem (e.symm b) hx; change e (e.symm b) • _ ∈ N at h
            rwa [e.apply_symm_apply] at h }
      invFun := fun N ↦
        { carrier := N, add_mem' := N.add_mem, zero_mem' := N.zero_mem
          smul_mem' := fun a _ hx ↦ N.smul_mem (e a) hx }
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  have hmap (N : Submodule B M) : eSub.symm N = N.map (compHomId e M) :=
    Submodule.ext fun x ↦ ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨_, hy, h⟩ ↦ h ▸ hy⟩
  obtain ⟨s, hbot, htop⟩ := exists_compositionSeries_of_isNoetherian_isArtinian B M
  let sA : CompositionSeries (Submodule A M) :=
    { length := s.length, toFun := fun i ↦ eSub.symm (s i), step := fun i ↦ by
        rw [hmap, hmap]; exact Submodule.map_covBy_of_injective Function.injective_id (s.step i) }
  rw [← TauCeti.compositionMultiplicity_eq_jordanHolderMultiplicity sA
        (eSub.injective (by simpa [sA, RelSeries.head] using hbot))
        (eSub.injective (by simpa [sA, RelSeries.last] using htop)) S,
    ← TauCeti.compositionMultiplicity_eq_jordanHolderMultiplicity s hbot htop S,
    TauCeti.compositionMultiplicity_def, TauCeti.compositionMultiplicity_def]
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl (Fin s.length)) fun i ↦ ?_)
  rw [TauCeti.isCompositionFactorAt_iff, TauCeti.isCompositionFactorAt_iff]; dsimp only
  refine ⟨fun ⟨f⟩ ↦ ⟨{ toAddEquiv := f.toAddEquiv, map_smul' := fun b q ↦ ?_ }⟩,
    fun ⟨f⟩ ↦ ⟨{ toAddEquiv := f.toAddEquiv, map_smul' := fun a q ↦ ?_ }⟩⟩
  · induction q using Submodule.Quotient.induction_on with | _ x =>
    rw [RingHom.id_apply]
    let qx : ↥(s i.succ) ⧸ Submodule.comap (s i.succ).subtype (s i.castSucc) :=
      Submodule.Quotient.mk x
    have h := f.map_smul (e.symm b) qx
    change f (e (e.symm b) • qx) = e (e.symm b) • f qx at h
    rwa [e.apply_symm_apply] at h
  · induction q using Submodule.Quotient.induction_on with | _ x =>
    rw [RingHom.id_apply]; exact f.map_smul (e a) (Submodule.Quotient.mk x)
private noncomputable def tensorSemilinearLift
    {A : Type u} {B : Type u'} {CA : Type u} {CB : Type u'} {X : Type w} {Y : Type w'}
    [CommRing A] [CommRing B] [CommRing CA] [CommRing CB] [Algebra A CA] [Algebra B CB]
    [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module B Y] (φA : A ≃+* B) (φC : CA ≃+* CB)
    (φX : X ≃+ Y) (hAC : ∀ a : A, φC (algebraMap A CA a) = algebraMap B CB (φA a))
    (hAX : ∀ (a : A) (x : X), φX (a • x) = φA a • φX x) :
    let _ := Module.compHom (CB ⊗[B] Y) φA.toRingHom; (CA ⊗[A] X) →ₗ[A] (CB ⊗[B] Y) :=
  let _ := Module.compHom (CB ⊗[B] Y) φA.toRingHom
  TensorProduct.lift <| LinearMap.mk₂ A (fun s l ↦ (φC s) ⊗ₜ[B] (φX l))
    (fun _ _ _ ↦ by rw [map_add, TensorProduct.add_tmul])
    (fun _ _ _ ↦ by rw [Algebra.smul_def, map_mul, hAC, ← Algebra.smul_def,
      ← TensorProduct.smul_tmul']; rfl)
    (fun _ _ _ ↦ by rw [map_add, TensorProduct.tmul_add])
    (fun _ _ _ ↦ by rw [hAX, TensorProduct.tmul_smul]; rfl)
section ULiftLattice
variable (R : Type u) [CommRing R] [StrongRankCondition R]
  (L : Type w) [AddCommGroup L] [Module R L] [Module.Finite R L] [Module.Free R L]
private noncomputable def uliftLatticeEquiv : L ≃+ (Fin (Module.finrank R L) → ULift.{v} R) :=
  (RepresentationTheory.SymmetricGroup.latticeToFinFunEquiv R L).toAddEquiv.trans
    { toFun := fun f i ↦ ULift.up (f i), invFun := fun f' i ↦ (f' i).down
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
private theorem uliftLatticeEquiv_smul (r : R) (x : L) :
    uliftLatticeEquiv.{u, v} R L (r • x) =
      (ULift.up.{v} r : ULift.{v} R) • uliftLatticeEquiv.{u, v} R L x :=
  funext fun i ↦ congrArg ULift.up (by
    change (RepresentationTheory.SymmetricGroup.latticeToFinFunEquiv R L (r • x)) i = _
    rw [map_smul, Pi.smul_apply, smul_eq_mul]; rfl)
@[instance_reducible]
private noncomputable def uliftLatticeModule (G : Type v) [Group G] [Module R[G] L] :
    Module (ULift.{v} R)[ULift.{u} G] (Fin (Module.finrank R L) → ULift.{v} R) :=
  pullbackModule (uliftMonoidAlgebraEquiv R G) (uliftLatticeEquiv.{u, v} R L).symm
private theorem uliftLatticeIsScalarTower (G : Type v) [Group G] [Module R[G] L]
    [IsScalarTower R R[G] L] :
    let _ := uliftLatticeModule R L G; IsScalarTower (ULift.{v} R) (ULift.{v} R)[ULift.{u} G]
      (Fin (Module.finrank R L) → ULift.{v} R) := by
  let _ := uliftLatticeModule R L G; let eR : ULift.{v} R ≃+* R := ULift.ringEquiv
  let eRG := uliftMonoidAlgebraEquiv R G; let eL := uliftLatticeEquiv.{u, v} R L
  refine IsScalarTower.of_algebraMap_smul fun r' y ↦ ?_
  change eL (eRG (algebraMap (ULift.{v} R) (ULift.{v} R)[ULift.{u} G] r') • eL.symm y) = r' • y
  rw [show eRG (algebraMap (ULift.{v} R) (ULift.{v} R)[ULift.{u} G] r') =
      algebraMap R R[G] (eR r') by
    simp only [Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def, MonoidAlgebra.smul_single',
      mul_one, eRG, eR, uliftMonoidAlgebraEquiv, monoidAlgebraRingEquivOfEquivs_single, map_one],
    algebraMap_smul, uliftLatticeEquiv_smul]
  change (ULift.up.{v} (eR r') : ULift.{v} R) • eL (eL.symm y) = r' • y
  rw [eL.apply_symm_apply]; rfl
private noncomputable def uliftLatticeBaseChangeEquiv (S : Type u) (G : Type v) [CommRing S]
    [Algebra R S] [Group G] [Module R[G] L] [IsScalarTower R R[G] L] :
    let _ := uliftAlgebra.{u, v} R S; let _ := uliftLatticeModule R L G
    let _ := uliftLatticeIsScalarTower R L G
    let _ : Module (ULift.{v} S)[ULift.{u} G] (Representation.baseChange S
        (Representation.ofModule' (k := R) (G := G) L)).asModule :=
      Module.compHom _ (uliftMonoidAlgebraEquiv S G).toRingHom
    (Representation.baseChange (ULift.{v} S) (Representation.ofModule' (k := ULift.{v} R)
      (G := ULift.{u} G) (Fin (Module.finrank R L) → ULift.{v} R))).asModule
        ≃ₗ[(ULift.{v} S)[ULift.{u} G]]
      (Representation.baseChange S (Representation.ofModule' (k := R) (G := G) L)).asModule := by
  let _ := uliftAlgebra.{u, v} R S; let _ := uliftLatticeModule R L G
  let _ := uliftLatticeIsScalarTower R L G
  let eR : ULift.{v} R ≃+* R := ULift.ringEquiv; let eS : ULift.{v} S ≃+* S := ULift.ringEquiv
  let eG : ULift.{u} G ≃* G := MulEquiv.ulift; let eL := uliftLatticeEquiv.{u, v} R L
  let eSG := uliftMonoidAlgebraEquiv S G
  let ρS := Representation.baseChange (ULift.{v} S) (Representation.ofModule'
    (k := ULift.{v} R) (G := ULift.{u} G) (Fin (Module.finrank R L) → ULift.{v} R))
  let ρS' := Representation.baseChange S (Representation.ofModule' (k := R) (G := G) L)
  let _ : Module (ULift.{v} S)[ULift.{u} G] ρS'.asModule := Module.compHom _ eSG.toRingHom
  let _ := Module.compHom (S ⊗[R] L) eR.toRingHom; let _ := Module.compHom
    ((ULift.{v} S) ⊗[ULift.{v} R] (Fin (Module.finrank R L) → ULift.{v} R)) eR.symm.toRingHom
  have heL_R (r' : ULift.{v} R) (y : _) : eL.symm (r' • y) = eR r' • eL.symm y := eL.injective <| by
    rw [eL.apply_symm_apply, uliftLatticeEquiv_smul R L (eR r') (eL.symm y), eL.apply_symm_apply]
    rfl
  have heL_G (g' : ULift.{u} G) (y : _) :
      eL.symm (MonoidAlgebra.single g' (1 : ULift.{v} R) • y) =
        MonoidAlgebra.single (eG g') (1 : R) • eL.symm y := by
    change eL.symm (eL (uliftMonoidAlgebraEquiv R G
      (MonoidAlgebra.single g' (1 : ULift.{v} R)) • eL.symm y)) = _
    simp only [eL.symm_apply_apply, uliftMonoidAlgebraEquiv, monoidAlgebraRingEquivOfEquivs_single,
      map_one, eG]
  let fwdT := tensorSemilinearLift eR eS eL.symm (fun _ ↦ rfl) heL_R
  let bwdT := tensorSemilinearLift eR.symm eS.symm eL (fun _ ↦ rfl) fun r x ↦ eL.symm.injective
    (by rw [eL.symm_apply_apply, heL_R, eR.apply_symm_apply, eL.symm_apply_apply])
  have hfwd (s : ULift.{v} S) (y : _) : fwdT (s ⊗ₜ[ULift.{v} R] y) = eS s ⊗ₜ[R] eL.symm y := rfl
  have hbwd (s' : S) (l' : L) : bwdT (s' ⊗ₜ[R] l') = eS.symm s' ⊗ₜ[ULift.{v} R] eL l' := rfl
  refine
    { toFun := fun w ↦ ρS'.asModuleEquiv.symm (fwdT (ρS.asModuleEquiv w))
      invFun := fun w' ↦ ρS.asModuleEquiv.symm (bwdT (ρS'.asModuleEquiv w'))
      left_inv := fun w ↦ ρS.asModuleEquiv.injective <| by
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
        induction ρS.asModuleEquiv w using TensorProduct.inductionOn with
        | tmul _ _ => rw [hfwd, hbwd, eS.symm_apply_apply, eL.apply_symm_apply]
        | add _ _ hx hy => rw [map_add, map_add, hx, hy]
      right_inv := fun w' ↦ ρS'.asModuleEquiv.injective <| by
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
        induction ρS'.asModuleEquiv w' using TensorProduct.inductionOn with
        | tmul _ _ => rw [hbwd, hfwd, eS.apply_symm_apply, eL.symm_apply_apply]
        | add _ _ hx hy => rw [map_add, map_add, hx, hy]
      map_add' := fun _ _ ↦ by simp only [map_add]
      map_smul' := fun a w ↦ ρS'.asModuleEquiv.injective <| by
        rw [RingHom.id_apply, LinearEquiv.apply_symm_apply]
        change _ = ρS'.asModuleEquiv (eSG a • ρS'.asModuleEquiv.symm (fwdT (ρS.asModuleEquiv w)))
        rw [Representation.asModuleEquiv_map_smul, Representation.asModuleEquiv_map_smul,
          LinearEquiv.apply_symm_apply]
        induction a using MonoidAlgebra.induction_linear with
        | zero => simp only [map_zero, LinearMap.zero_apply]
        | add _ _ ha₁ ha₂ => simp only [map_add, LinearMap.add_apply] at ha₁ ha₂ ⊢; rw [ha₁, ha₂]
        | single g s =>
          simp only [eSG, uliftMonoidAlgebraEquiv, monoidAlgebraRingEquivOfEquivs_single,
            Representation.asAlgebraHom_single]
          induction ρS.asModuleEquiv w using TensorProduct.inductionOn with
          | tmul s' l =>
            simp only [LinearMap.smul_apply, ρS, ρS', Representation.baseChange_apply,
              LinearMap.baseChange_tmul, TauCeti.Representation.ofModule'_apply,
              TensorProduct.smul_tmul', smul_eq_mul, hfwd, heL_G]; rfl
          | add _ _ hx hy => simp only [map_add, hx, hy] }
private theorem jordanHolderMultiplicity_uliftLattice_eq {k : Type u} {G : Type v}
    [Field k] [Algebra R k] [Group G] [Module R[G] L] [IsScalarTower R R[G] L]
    (S : Type w₃) [AddCommGroup S] [Module k[G] S] :
    let _ := uliftAlgebra.{u, v} R k; let _ := uliftLatticeModule R L G
    let _ := uliftLatticeIsScalarTower R L G
    let _ : Module (ULift.{v} k)[ULift.{u} G] S :=
      Module.compHom S (uliftMonoidAlgebraEquiv k G).toRingHom
    let _ := isNoetherian_baseChange (ULift.{v} R) (ULift.{v} k) (ULift.{u} G)
      (Fin (Module.finrank R L) → ULift.{v} R)
    let _ := isArtinian_baseChange (ULift.{v} R) (ULift.{v} k) (ULift.{u} G)
      (Fin (Module.finrank R L) → ULift.{v} R)
    let _ := isNoetherian_baseChange R k G L; let _ := isArtinian_baseChange R k G L
    TauCeti.jordanHolderMultiplicity (ULift.{v} k)[ULift.{u} G]
        (Representation.baseChange (ULift.{v} k) (Representation.ofModule' (k := ULift.{v} R)
          (G := ULift.{u} G) (Fin (Module.finrank R L) → ULift.{v} R))).asModule S =
      TauCeti.jordanHolderMultiplicity k[G] (Representation.baseChange k
        (Representation.ofModule' (k := R) (G := G) L)).asModule S := by
  intro _ _ _ _ _ _ _ _; let ekG := uliftMonoidAlgebraEquiv k G
  let M := (Representation.baseChange k (Representation.ofModule' (k := R) (G := G) L)).asModule
  let _ : Module (ULift.{v} k)[ULift.{u} G] M := Module.compHom _ ekG.toRingHom
  have _ := isNoetherian_compHom ekG M; have _ := isArtinian_compHom ekG M
  exact (TauCeti.jordanHolderMultiplicity_eq_of_linearEquiv
    (uliftLatticeBaseChangeEquiv R L k G) S).trans (jordanHolderMultiplicity_compHom_eq ekG M S)
end ULiftLattice
end UniverseTransportHelpers
section LatticeInvariance
open scoped TensorProduct
section SameUnivInvariance
variable {R K k G : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K] [Field k] [Algebra R k] [Group G] [Finite G]
  (hπ_surj : Function.Surjective (algebraMap R k))
  (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
  {L₁ L₂ : Type u} [AddCommGroup L₁] [Module R L₁] [Module R[G] L₁] [IsScalarTower R R[G] L₁]
  [Module.Finite R L₁] [Module.IsTorsionFree R L₁]
  [AddCommGroup L₂] [Module R L₂] [Module R[G] L₂] [IsScalarTower R R[G] L₂]
  [Module.Finite R L₂] [Module.IsTorsionFree R L₂]
include hπ_surj hπ_ker
omit [Finite G] in
/-- **Brauer--Nesbitt lattice invariance in `G₀(k[G])`.** -/
theorem exactK0_baseChange_eq_of_generic_equiv
    (eK : (Representation.baseChange K
        (Representation.ofModule' (k := R) (G := G) L₁)).asModule ≃ₗ[K[G]]
      (Representation.baseChange K (Representation.ofModule' (k := R) (G := G) L₂)).asModule) :
    (TauCeti.ExactK0.of (TauCeti.asModuleFG (Representation.baseChange k
        (Representation.ofModule' (k := R) (G := G) L₁))) :
        TauCeti.ExactK0 (TauCeti.finiteModulesExactStructure k[G])) =
      TauCeti.ExactK0.of (TauCeti.asModuleFG (Representation.baseChange k
        (Representation.ofModule' (k := R) (G := G) L₂))) :=
  TauCeti.dvr_baseChange_exactK0_eq_of_equiv_baseChange hπ_surj hπ_ker
    (TauCeti.Representation.equivOfAsModuleLinearEquiv eK)
private theorem jordanHolderMultiplicity_baseChange_eq_of_generic_equiv_same_univ
    (eK : (Representation.baseChange K
        (Representation.ofModule' (k := R) (G := G) L₁)).asModule ≃ₗ[K[G]]
      (Representation.baseChange K (Representation.ofModule' (k := R) (G := G) L₂)).asModule)
    (S : Type w) [AddCommGroup S] [Module k[G] S] :
    let _ := isNoetherian_baseChange R k G L₁; let _ := isArtinian_baseChange R k G L₁
    let _ := isNoetherian_baseChange R k G L₂; let _ := isArtinian_baseChange R k G L₂
    TauCeti.jordanHolderMultiplicity k[G] (Representation.baseChange k
        (Representation.ofModule' (k := R) (G := G) L₁)).asModule S =
      TauCeti.jordanHolderMultiplicity k[G] (Representation.baseChange k
        (Representation.ofModule' (k := R) (G := G) L₂)).asModule S := by
  intro _ _ _ _; let _ := Fintype.ofFinite G; have _ := IsArtinianRing.of_finite k k[G]
  exact jordanHolderMultiplicity_eq_of_exactK0_of_eq
    (exactK0_baseChange_eq_of_generic_equiv hπ_surj hπ_ker eK) S
private theorem jordanHolderMultiplicity_baseChange_prod_eq
    {L' : Type u} [AddCommGroup L'] [Module R L'] [Module R[G] L'] [IsScalarTower R R[G] L']
    [Module.Finite R L'] [Module.IsTorsionFree R L']
    (eK : ((Representation.baseChange K (Representation.ofModule' (k := R) (G := G) L₁)).prod
          (Representation.baseChange K (Representation.ofModule' (k := R) (G := G) L'))).asModule
        ≃ₗ[K[G]]
      (Representation.baseChange K (Representation.ofModule' (k := R) (G := G) L₂)).asModule)
    (S : Type w) [AddCommGroup S] [Module k[G] S] :
    let _ := isNoetherian_baseChange R k G L₁; let _ := isNoetherian_baseChange R k G L₂
    let _ := isArtinian_baseChange R k G L₁; let _ := isArtinian_baseChange R k G L₂
    TauCeti.jordanHolderMultiplicity k[G] (Representation.baseChange k
        (Representation.ofModule' (k := R) (G := G) L₁)).asModule S ≤
      TauCeti.jordanHolderMultiplicity k[G] (Representation.baseChange k
        (Representation.ofModule' (k := R) (G := G) L₂)).asModule S := by
  intro _ _ _ _; let _ := Fintype.ofFinite G; have _ := IsArtinianRing.of_finite k k[G]
  let _ : Module.Finite R (L₁ × L') := Module.Finite.prod
  let _ : Module.IsTorsionFree R (L₁ × L') :=
    ⟨fun c hc _ _ h ↦ Prod.ext (smul_right_injective L₁ hc.ne_zero (congrArg Prod.fst h))
      (smul_right_injective L' hc.ne_zero (congrArg Prod.snd h))⟩
  let ρ₁ := Representation.ofModule' (k := R) (G := G) L₁
  let ρ' := Representation.ofModule' (k := R) (G := G) L'
  let ρ₂ := Representation.ofModule' (k := R) (G := G) L₂; let ρProd := ρ₁.prod ρ'
  let bcProd (F : Type u) [Field F] [Algebra R F] : (Representation.baseChange F ρProd).Equiv
      ((Representation.baseChange F ρ₁).prod (Representation.baseChange F ρ')) :=
    { toLinearEquiv := TensorProduct.prodRight R F F L₁ L'
      isIntertwining' := fun _ ↦ LinearMap.ext fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul _ _ =>
          dsimp only [ρProd, Representation.prod]
          simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
            Representation.baseChange_apply, LinearMap.baseChange_tmul,
            TensorProduct.prodRight_tmul, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.prodMap_apply]
        | add _ _ hx hy => simp only [map_add, hx, hy] }
  let eProdK := (TauCeti.Representation.asModuleLinearEquivOfEquiv (bcProd K)).trans eK
  have _ : Module.Finite k (Representation.baseChange k ρProd).asModule :=
    Module.Finite.equiv (Representation.baseChange k ρProd).asModuleEquiv.symm
  have _ : Module.Finite k[G] (Representation.baseChange k ρProd).asModule :=
    Module.Finite.of_restrictScalars_finite k k[G] _
  have hmult_eq := jordanHolderMultiplicity_eq_of_exactK0_of_eq
    (TauCeti.dvr_baseChange_exactK0_eq_of_equiv_baseChange (R := R) (K := K) (k := k) (G := G)
      (L₁ := L₁ × L') (L₂ := L₂) (ρ₁ := ρProd) (ρ₂ := ρ₂) hπ_surj hπ_ker
      (TauCeti.Representation.equivOfAsModuleLinearEquiv eProdK)) S
  let eProdk := (TauCeti.Representation.asModuleLinearEquivOfEquiv (bcProd k)).trans
    (Representation.prodAsModuleEquiv (Representation.baseChange k ρ₁)
      (Representation.baseChange k ρ'))
  have _ := isNoetherian_asModule (Representation.baseChange k ρ')
  have _ := isArtinian_asModule (Representation.baseChange k ρ')
  have _ := isNoetherian_asModule (Representation.baseChange k ρProd)
  have _ := isArtinian_asModule (Representation.baseChange k ρProd)
  have h1 := TauCeti.jordanHolderMultiplicity_eq_of_linearEquiv eProdk S
  exact (show TauCeti.jordanHolderMultiplicity k[G] (Representation.baseChange k ρ₁).asModule S ≤
      TauCeti.jordanHolderMultiplicity k[G]
        (TauCeti.asModuleFG (Representation.baseChange k ρProd)) S by
    rw [h1, TauCeti.jordanHolderMultiplicity_prod]; exact Nat.le_add_right _ _).trans_eq hmult_eq
private theorem jordanHolderMultiplicity_baseChange_le_of_generic_injective_same_univ [CharZero K]
    (fK : (Representation.baseChange K
        (Representation.ofModule' (k := R) (G := G) L₁)).asModule →ₗ[K[G]]
      (Representation.baseChange K (Representation.ofModule' (k := R) (G := G) L₂)).asModule)
    (hfK : Function.Injective fK) (S : Type w) [AddCommGroup S] [Module k[G] S] :
    let _ := isNoetherian_baseChange R k G L₁; let _ := isNoetherian_baseChange R k G L₂
    let _ := isArtinian_baseChange R k G L₁; let _ := isArtinian_baseChange R k G L₂
    TauCeti.jordanHolderMultiplicity k[G] (Representation.baseChange k
        (Representation.ofModule' (k := R) (G := G) L₁)).asModule S ≤
      TauCeti.jordanHolderMultiplicity k[G] (Representation.baseChange k
        (Representation.ofModule' (k := R) (G := G) L₂)).asModule S := by
  intro _ _ _ _; let _ := Fintype.ofFinite G; have _ := IsArtinianRing.of_finite k k[G]
  have _ : NeZero (Nat.card G : K) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let ρ₁ := Representation.ofModule' (k := R) (G := G) L₁
  let ρ₂ := Representation.ofModule' (k := R) (G := G) L₂
  obtain ⟨W', hC⟩ := MonoidAlgebra.Submodule.exists_isCompl (LinearMap.range fK)
  have _ : Module.Finite K (Representation.baseChange K ρ₂).asModule :=
    Module.Finite.equiv (Representation.baseChange K ρ₂).asModuleEquiv.symm
  have _ : Module.Finite K W' :=
    Module.Finite.of_injective (W'.subtype.restrictScalars K) W'.injective_subtype
  let _ : Module R W' := Module.compHom W' (algebraMap R K)
  have _ := IsScalarTower.of_compHom R K W'
  obtain ⟨L', -, hL'fin, hL'free, ⟨eL'⟩⟩ := TauCeti.exists_stableLattice_of_finiteDimensional
    (R := R) (Representation.ofModule' (k := K) (G := G) W')
  let _ : Module.Finite R L'.toSubmodule := hL'fin; let _ : Module.Free R L'.toSubmodule := hL'free
  let _ : Module R[G] L'.toSubmodule :=
    Module.compHom L'.toSubmodule L'.toRepresentation.asAlgebraHom.toRingHom
  have _ : IsScalarTower R R[G] L'.toSubmodule := IsScalarTower.of_algebraMap_smul fun r x ↦ by
    change L'.toRepresentation.asAlgebraHom (algebraMap R R[G] r) x = r • x
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]; rfl
  let eRep : (Representation.ofModule' (k := R) (G := G) L'.toSubmodule).Equiv
      L'.toRepresentation :=
    { toLinearEquiv := LinearEquiv.refl R L'.toSubmodule
      isIntertwining' := fun g ↦ LinearMap.ext fun x ↦
        (LinearMap.congr_fun (Representation.asAlgebraHom_single L'.toRepresentation g 1) x).trans
          (one_smul R (L'.toRepresentation g x)) }
  let eW' : (Representation.baseChange K
        (Representation.ofModule' (k := R) (G := G) L'.toSubmodule)).asModule ≃ₗ[K[G]] W' :=
    ((TauCeti.Representation.asModuleLinearEquivOfEquiv (eRep.baseChange K)).trans
      (TauCeti.Representation.asModuleLinearEquivOfEquiv eL')).trans
      (TauCeti.Representation.ofModule'AsModuleEquiv (k := K) (G := G) W')
  let eProdK := ((Representation.prodAsModuleEquiv (Representation.baseChange K ρ₁)
      (Representation.baseChange K
        (Representation.ofModule' (k := R) (G := G) L'.toSubmodule))).trans
      ((LinearEquiv.ofInjective fK hfK).prodCongr eW')).trans
      (Submodule.prodEquivOfIsCompl (LinearMap.range fK) W' hC)
  exact jordanHolderMultiplicity_baseChange_prod_eq
    (K := K) (L' := L'.toSubmodule) hπ_surj hπ_ker eProdK S
end SameUnivInvariance
section ULiftGeneric
variable {R K : Type u} {G : Type v} [CommRing R] [StrongRankCondition R] [Field K] [Algebra R K]
  [Group G] {L₁ : Type w₁} [AddCommGroup L₁] [Module R L₁] [Module R[G] L₁]
  [IsScalarTower R R[G] L₁] [Module.Finite R L₁] [Module.Free R L₁]
  {L₂ : Type w₂} [AddCommGroup L₂] [Module R L₂] [Module R[G] L₂] [IsScalarTower R R[G] L₂]
  [Module.Finite R L₂] [Module.Free R L₂]
private noncomputable def uliftGenericMap
    (fK : (Representation.baseChange K
        (Representation.ofModule' (k := R) (G := G) L₁)).asModule →ₗ[K[G]]
      (Representation.baseChange K (Representation.ofModule' (k := R) (G := G) L₂)).asModule) :
    let _ := uliftAlgebra.{u, v} R K
    let _ := uliftLatticeModule R L₁ G; let _ := uliftLatticeModule R L₂ G
    let _ := uliftLatticeIsScalarTower R L₁ G; let _ := uliftLatticeIsScalarTower R L₂ G
    (Representation.baseChange (ULift.{v} K) (Representation.ofModule' (k := ULift.{v} R)
        (G := ULift.{u} G) (Fin (Module.finrank R L₁) → ULift.{v} R))).asModule →ₗ[
          (ULift.{v} K)[ULift.{u} G]]
        (Representation.baseChange (ULift.{v} K) (Representation.ofModule' (k := ULift.{v} R)
          (G := ULift.{u} G) (Fin (Module.finrank R L₂) → ULift.{v} R))).asModule :=
  let eKG := uliftMonoidAlgebraEquiv K G; let _ := uliftAlgebra.{u, v} R K
  let _ := uliftLatticeModule R L₁ G; let _ := uliftLatticeModule R L₂ G
  let _ := uliftLatticeIsScalarTower R L₁ G; let _ := uliftLatticeIsScalarTower R L₂ G
  let _ : Module (ULift.{v} K)[ULift.{u} G] (Representation.baseChange K
      (Representation.ofModule' (k := R) (G := G) L₁)).asModule := Module.compHom _ eKG.toRingHom
  let _ : Module (ULift.{v} K)[ULift.{u} G] (Representation.baseChange K
      (Representation.ofModule' (k := R) (G := G) L₂)).asModule := Module.compHom _ eKG.toRingHom
  let fK_comp : (Representation.baseChange K
      (Representation.ofModule' (k := R) (G := G) L₁)).asModule →ₗ[(ULift.{v} K)[ULift.{u} G]]
      (Representation.baseChange K (Representation.ofModule' (k := R) (G := G) L₂)).asModule :=
    { toFun := fK, map_add' := fK.map_add
      map_smul' := fun a' x ↦ by rw [RingHom.id_apply]; exact fK.map_smul (eKG a') x }
  (uliftLatticeBaseChangeEquiv R L₂ K G).symm.toLinearMap ∘ₗ fK_comp ∘ₗ
    (uliftLatticeBaseChangeEquiv R L₁ K G).toLinearMap
private noncomputable def uliftGenericEquiv
    (eK : (Representation.baseChange K
        (Representation.ofModule' (k := R) (G := G) L₁)).asModule ≃ₗ[K[G]]
      (Representation.baseChange K (Representation.ofModule' (k := R) (G := G) L₂)).asModule) :
    let _ := uliftAlgebra.{u, v} R K
    let _ := uliftLatticeModule R L₁ G; let _ := uliftLatticeModule R L₂ G
    let _ := uliftLatticeIsScalarTower R L₁ G; let _ := uliftLatticeIsScalarTower R L₂ G
    (Representation.baseChange (ULift.{v} K) (Representation.ofModule' (k := ULift.{v} R)
        (G := ULift.{u} G) (Fin (Module.finrank R L₁) → ULift.{v} R))).asModule ≃ₗ[
          (ULift.{v} K)[ULift.{u} G]]
        (Representation.baseChange (ULift.{v} K) (Representation.ofModule' (k := ULift.{v} R)
          (G := ULift.{u} G) (Fin (Module.finrank R L₂) → ULift.{v} R))).asModule :=
  let _ := uliftAlgebra.{u, v} R K; let _ := uliftLatticeModule R L₁ G
  let _ := uliftLatticeModule R L₂ G; let _ := uliftLatticeIsScalarTower R L₁ G
  let _ := uliftLatticeIsScalarTower R L₂ G
  LinearEquiv.ofBijective (uliftGenericMap eK.toLinearMap)
    ⟨(uliftLatticeBaseChangeEquiv R L₂ K G).symm.injective.comp
        (eK.injective.comp (uliftLatticeBaseChangeEquiv R L₁ K G).injective),
      fun y ↦ ⟨uliftGenericMap eK.symm.toLinearMap y, by
        simp only [uliftGenericMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        rw [LinearEquiv.apply_symm_apply]
        change (uliftLatticeBaseChangeEquiv R L₂ K G).symm
          (eK (eK.symm (uliftLatticeBaseChangeEquiv R L₂ K G y))) = y
        rw [eK.apply_symm_apply]; exact (uliftLatticeBaseChangeEquiv R L₂ K G).symm_apply_apply y⟩⟩
end ULiftGeneric
section MultiUniverseLatticeInvariance
variable {R K k : Type u} {G : Type v} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K] [Field k] [Algebra R k]
  [Group G] [Finite G] (hπ_surj : Function.Surjective (algebraMap R k))
  (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
  {L₁ : Type w₁} [AddCommGroup L₁] [Module R L₁] [Module R[G] L₁] [IsScalarTower R R[G] L₁]
  [Module.Finite R L₁] [Module.IsTorsionFree R L₁]
  {L₂ : Type w₂} [AddCommGroup L₂] [Module R L₂] [Module R[G] L₂] [IsScalarTower R R[G] L₂]
  [Module.Finite R L₂] [Module.IsTorsionFree R L₂]
include hπ_surj hπ_ker
omit [CharZero K] [Finite G] in
private theorem jordanHolderMultiplicity_residueQuotient_eq_baseChange
    (L : Type w) [AddCommGroup L] [Module R L] [Module R[G] L] [IsScalarTower R R[G] L]
    [Module.Finite R L] (S : Type w₃) [AddCommGroup S] [Module k[G] S] :
    let _ := residueQuotientModule R k G hπ_surj hπ_ker L
    let _ := isNoetherian_residueQuotient R k G hπ_surj hπ_ker L
    let _ := isArtinian_residueQuotient R k G hπ_surj hπ_ker L
    let _ := isNoetherian_baseChange R k G L; let _ := isArtinian_baseChange R k G L
    TauCeti.jordanHolderMultiplicity k[G]
        (L ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R L))) S =
      TauCeti.jordanHolderMultiplicity k[G]
        (Representation.baseChange k
          (Representation.ofModule' (k := R) (G := G) L)).asModule S := by
  intro _ _ _ _ _; exact TauCeti.jordanHolderMultiplicity_eq_of_linearEquiv
    (residueQuotientEquivBaseChange R k G hπ_surj hπ_ker L) S
omit [CharZero K] [Finite G] [Module.IsTorsionFree R L₁] [Module.IsTorsionFree R L₂] in
private theorem jordanHolderMultiplicity_residueQuotient_rel_of_baseChange
    (rel : ℕ → ℕ → Prop) (S : Type w₃) [AddCommGroup S] [Module k[G] S]
    (hbc :
      let _ := isNoetherian_baseChange R k G L₁; let _ := isArtinian_baseChange R k G L₁
      let _ := isNoetherian_baseChange R k G L₂; let _ := isArtinian_baseChange R k G L₂
      rel (TauCeti.jordanHolderMultiplicity k[G] (Representation.baseChange k
          (Representation.ofModule' (k := R) (G := G) L₁)).asModule S)
        (TauCeti.jordanHolderMultiplicity k[G] (Representation.baseChange k
          (Representation.ofModule' (k := R) (G := G) L₂)).asModule S)) :
    let _ := residueQuotientModule R k G hπ_surj hπ_ker L₁
    let _ := isNoetherian_residueQuotient R k G hπ_surj hπ_ker L₁
    let _ := isArtinian_residueQuotient R k G hπ_surj hπ_ker L₁
    let _ := residueQuotientModule R k G hπ_surj hπ_ker L₂
    let _ := isNoetherian_residueQuotient R k G hπ_surj hπ_ker L₂
    let _ := isArtinian_residueQuotient R k G hπ_surj hπ_ker L₂
    rel (TauCeti.jordanHolderMultiplicity k[G]
          (L₁ ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R L₁))) S)
        (TauCeti.jordanHolderMultiplicity k[G]
          (L₂ ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R L₂))) S) := by
  intro _ _ _ _ _ _
  have _ := isNoetherian_baseChange R k G L₁; have _ := isArtinian_baseChange R k G L₁
  have _ := isNoetherian_baseChange R k G L₂; have _ := isArtinian_baseChange R k G L₂
  rwa [jordanHolderMultiplicity_residueQuotient_eq_baseChange hπ_surj hπ_ker L₁ S,
    jordanHolderMultiplicity_residueQuotient_eq_baseChange hπ_surj hπ_ker L₂ S]
omit [Finite G] [CharZero K] hπ_surj hπ_ker in
private theorem jordanHolderMultiplicity_ulift_transport (S : Type w₃) [AddCommGroup S]
    [Module k[G] S] (rel : ℕ → ℕ → Prop)
    (hrel :
      let _ := uliftAlgebra.{u, v} R k; let _ := uliftLatticeModule R L₁ G
      let _ := uliftLatticeModule R L₂ G; let _ := uliftLatticeIsScalarTower R L₁ G
      let _ := uliftLatticeIsScalarTower R L₂ G
      let _ : Module (ULift.{v} k)[ULift.{u} G] S :=
        Module.compHom S (uliftMonoidAlgebraEquiv k G).toRingHom
      let _ := isNoetherian_baseChange (ULift.{v} R) (ULift.{v} k) (ULift.{u} G)
        (Fin (Module.finrank R L₁) → ULift.{v} R)
      let _ := isArtinian_baseChange (ULift.{v} R) (ULift.{v} k) (ULift.{u} G)
        (Fin (Module.finrank R L₁) → ULift.{v} R)
      let _ := isNoetherian_baseChange (ULift.{v} R) (ULift.{v} k) (ULift.{u} G)
        (Fin (Module.finrank R L₂) → ULift.{v} R)
      let _ := isArtinian_baseChange (ULift.{v} R) (ULift.{v} k) (ULift.{u} G)
        (Fin (Module.finrank R L₂) → ULift.{v} R)
      rel
        (TauCeti.jordanHolderMultiplicity (ULift.{v} k)[ULift.{u} G]
          (Representation.baseChange (ULift.{v} k) (Representation.ofModule' (k := ULift.{v} R)
            (G := ULift.{u} G) (Fin (Module.finrank R L₁) → ULift.{v} R))).asModule S)
        (TauCeti.jordanHolderMultiplicity (ULift.{v} k)[ULift.{u} G]
          (Representation.baseChange (ULift.{v} k) (Representation.ofModule' (k := ULift.{v} R)
            (G := ULift.{u} G) (Fin (Module.finrank R L₂) → ULift.{v} R))).asModule S)) :
    let _ := isNoetherian_baseChange R k G L₁; let _ := isArtinian_baseChange R k G L₁
    let _ := isNoetherian_baseChange R k G L₂; let _ := isArtinian_baseChange R k G L₂
    rel (TauCeti.jordanHolderMultiplicity k[G] (Representation.baseChange k
        (Representation.ofModule' (k := R) (G := G) L₁)).asModule S)
      (TauCeti.jordanHolderMultiplicity k[G] (Representation.baseChange k
        (Representation.ofModule' (k := R) (G := G) L₂)).asModule S) := by
  intro _ _ _ _; have _ : Module.Free R L₁ := Module.free_of_finite_type_torsion_free'
  have _ : Module.Free R L₂ := Module.free_of_finite_type_torsion_free'
  let _ := uliftAlgebra.{u, v} R k; let _ := uliftLatticeModule R L₁ G
  let _ := uliftLatticeModule R L₂ G; have _ := uliftLatticeIsScalarTower R L₁ G
  have _ := uliftLatticeIsScalarTower R L₂ G
  let _ : Module (ULift.{v} k)[ULift.{u} G] S :=
    Module.compHom S (uliftMonoidAlgebraEquiv k G).toRingHom
  have h := hrel
  rwa [← jordanHolderMultiplicity_uliftLattice_eq R L₁ S,
    ← jordanHolderMultiplicity_uliftLattice_eq R L₂ S]

omit [CharZero K] in
/-- **Brauer--Nesbitt lattice invariance of Jordan--Hölder multiplicities.** -/
theorem jordanHolderMultiplicity_baseChange_eq_of_generic_equiv
    (eK : (Representation.baseChange K
        (Representation.ofModule' (k := R) (G := G) L₁)).asModule ≃ₗ[K[G]]
      (Representation.baseChange K (Representation.ofModule' (k := R) (G := G) L₂)).asModule)
    (S : Type w₃) [AddCommGroup S] [Module k[G] S] :
    let _ := isNoetherian_baseChange R k G L₁; let _ := isArtinian_baseChange R k G L₁
    let _ := isNoetherian_baseChange R k G L₂; let _ := isArtinian_baseChange R k G L₂
    TauCeti.jordanHolderMultiplicity k[G] (Representation.baseChange k
        (Representation.ofModule' (k := R) (G := G) L₁)).asModule S =
      TauCeti.jordanHolderMultiplicity k[G] (Representation.baseChange k
        (Representation.ofModule' (k := R) (G := G) L₂)).asModule S := by
  refine jordanHolderMultiplicity_ulift_transport S (· = ·) ?_
  have _ : Module.Free R L₁ := Module.free_of_finite_type_torsion_free'
  have _ : Module.Free R L₂ := Module.free_of_finite_type_torsion_free'
  let eR : ULift.{v} R ≃+* R := ULift.ringEquiv
  let _ := isDomain_of_ringEquiv eR; let _ := isDVR_of_ringEquiv eR
  let _ := uliftAlgebra.{u, v} R K; let _ := isFractionRing_ulift.{u, v} R K
  let _ := uliftAlgebra.{u, v} R k; let _ := uliftLatticeModule R L₁ G
  let _ := uliftLatticeModule R L₂ G; let _ := uliftLatticeIsScalarTower R L₁ G
  let _ := uliftLatticeIsScalarTower R L₂ G
  let _ : Module (ULift.{v} k)[ULift.{u} G] S :=
    Module.compHom S (uliftMonoidAlgebraEquiv k G).toRingHom
  exact jordanHolderMultiplicity_baseChange_eq_of_generic_equiv_same_univ
    (surjective_algebraMap_ulift R k hπ_surj) (ker_algebraMap_ulift R k hπ_ker)
    (uliftGenericEquiv eK) S

omit [CharZero K] in
/-- **Brauer--Nesbitt lattice invariance for quotient reductions.** -/
theorem jordanHolderMultiplicity_residueQuotient_eq_of_generic_equiv
    (eK : (Representation.baseChange K
        (Representation.ofModule' (k := R) (G := G) L₁)).asModule ≃ₗ[K[G]]
      (Representation.baseChange K (Representation.ofModule' (k := R) (G := G) L₂)).asModule)
    (S : Type w₃) [AddCommGroup S] [Module k[G] S] :
    let _ := residueQuotientModule R k G hπ_surj hπ_ker L₁
    let _ := residueQuotientModule R k G hπ_surj hπ_ker L₂
    let _ := isNoetherian_residueQuotient R k G hπ_surj hπ_ker L₁
    let _ := isArtinian_residueQuotient R k G hπ_surj hπ_ker L₁
    let _ := isNoetherian_residueQuotient R k G hπ_surj hπ_ker L₂
    let _ := isArtinian_residueQuotient R k G hπ_surj hπ_ker L₂
    TauCeti.jordanHolderMultiplicity k[G]
        (L₁ ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R L₁))) S =
      TauCeti.jordanHolderMultiplicity k[G]
        (L₂ ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R L₂))) S :=
  jordanHolderMultiplicity_residueQuotient_rel_of_baseChange hπ_surj hπ_ker (· = ·) S
    (jordanHolderMultiplicity_baseChange_eq_of_generic_equiv hπ_surj hπ_ker eK S)
section Monotonicity
variable
  (fK : (Representation.baseChange K
      (Representation.ofModule' (k := R) (G := G) L₁)).asModule →ₗ[K[G]]
    (Representation.baseChange K (Representation.ofModule' (k := R) (G := G) L₂)).asModule)
  (hfK : Function.Injective fK)
include fK hfK

/-- **Generic-subrepresentation monotonicity of modular Jordan--Hölder multiplicities.** -/
theorem jordanHolderMultiplicity_baseChange_le_of_generic_injective
    (S : Type w₃) [AddCommGroup S] [Module k[G] S] :
    let _ := isNoetherian_baseChange R k G L₁; let _ := isArtinian_baseChange R k G L₁
    let _ := isNoetherian_baseChange R k G L₂; let _ := isArtinian_baseChange R k G L₂
    TauCeti.jordanHolderMultiplicity k[G] (Representation.baseChange k
        (Representation.ofModule' (k := R) (G := G) L₁)).asModule S ≤
      TauCeti.jordanHolderMultiplicity k[G] (Representation.baseChange k
        (Representation.ofModule' (k := R) (G := G) L₂)).asModule S := by
  refine jordanHolderMultiplicity_ulift_transport S (· ≤ ·) ?_
  have _ : Module.Free R L₁ := Module.free_of_finite_type_torsion_free'
  have _ : Module.Free R L₂ := Module.free_of_finite_type_torsion_free'
  let eR : ULift.{v} R ≃+* R := ULift.ringEquiv; let eK : ULift.{v} K ≃+* K := ULift.ringEquiv
  let _ := isDomain_of_ringEquiv eR; let _ := isDVR_of_ringEquiv eR
  let _ := uliftAlgebra.{u, v} R K; let _ := isFractionRing_ulift.{u, v} R K
  let _ := uliftAlgebra.{u, v} R k; let _ := uliftLatticeModule R L₁ G
  let _ := uliftLatticeModule R L₂ G; let _ := uliftLatticeIsScalarTower R L₁ G
  let _ := uliftLatticeIsScalarTower R L₂ G
  let _ : Module (ULift.{v} k)[ULift.{u} G] S :=
    Module.compHom S (uliftMonoidAlgebraEquiv k G).toRingHom
  let _ : CharZero (ULift.{v} K) :=
    ⟨fun _ _ h ↦ Nat.cast_injective <| by simpa only [map_natCast] using congrArg eK h⟩
  exact jordanHolderMultiplicity_baseChange_le_of_generic_injective_same_univ
    (surjective_algebraMap_ulift R k hπ_surj) (ker_algebraMap_ulift R k hπ_ker)
    (uliftGenericMap fK)
    ((uliftLatticeBaseChangeEquiv R L₂ K G).symm.injective.comp
      (hfK.comp (uliftLatticeBaseChangeEquiv R L₁ K G).injective)) S

/-- **Generic-subrepresentation monotonicity for quotient reductions.** -/
theorem jordanHolderMultiplicity_residueQuotient_le_of_generic_injective
    (S : Type w₃) [AddCommGroup S] [Module k[G] S] :
    let _ := residueQuotientModule R k G hπ_surj hπ_ker L₁
    let _ := residueQuotientModule R k G hπ_surj hπ_ker L₂
    let _ := isNoetherian_residueQuotient R k G hπ_surj hπ_ker L₁
    let _ := isArtinian_residueQuotient R k G hπ_surj hπ_ker L₁
    let _ := isNoetherian_residueQuotient R k G hπ_surj hπ_ker L₂
    let _ := isArtinian_residueQuotient R k G hπ_surj hπ_ker L₂
    TauCeti.jordanHolderMultiplicity k[G]
        (L₁ ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R L₁))) S ≤
      TauCeti.jordanHolderMultiplicity k[G]
        (L₂ ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R L₂))) S :=
  jordanHolderMultiplicity_residueQuotient_rel_of_baseChange hπ_surj hπ_ker (· ≤ ·) S
    (jordanHolderMultiplicity_baseChange_le_of_generic_injective hπ_surj hπ_ker fK hfK S)

/-- **Composition-factor preservation under generic embeddings (`k ⊗_R L` form).** -/
theorem exists_subquotient_baseChange_of_generic_injective
    {S : Type w₃} [AddCommGroup S] [Module k[G] S] [IsSimpleModule k[G] S]
    {U₁ U₂ : Submodule k[G] (Representation.baseChange k
        (Representation.ofModule' (k := R) (G := G) L₁)).asModule}
    (eU : S ≃ₗ[k[G]] (↥U₂ ⧸ U₁.submoduleOf U₂)) :
    ∃ W₁ W₂ : Submodule k[G] (Representation.baseChange k
        (Representation.ofModule' (k := R) (G := G) L₂)).asModule,
      W₁ ≤ W₂ ∧ Nonempty (S ≃ₗ[k[G]] (↥W₂ ⧸ W₁.submoduleOf W₂)) :=
  have _ := isNoetherian_baseChange R k G L₁; have _ := isArtinian_baseChange R k G L₁
  have _ := isNoetherian_baseChange R k G L₂; have _ := isArtinian_baseChange R k G L₂
  jordanHolderMultiplicity_pos_iff_exists_subquotient.mp <|
    lt_of_lt_of_le (jordanHolderMultiplicity_pos_of_subquotient eU)
      (jordanHolderMultiplicity_baseChange_le_of_generic_injective hπ_surj hπ_ker fK hfK S)

/-- **Composition-factor preservation under generic embeddings (`L ⧸ m_R L` form).** -/
theorem exists_subquotient_residueQuotient_of_generic_injective
    {S : Type w₃} [AddCommGroup S] [Module k[G] S] [IsSimpleModule k[G] S] :
    let _ := residueQuotientModule R k G hπ_surj hπ_ker L₁
    let _ := residueQuotientModule R k G hπ_surj hπ_ker L₂
    ∀ {U₁ U₂ : Submodule k[G] (L₁ ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R L₁)))},
      (S ≃ₗ[k[G]] (↥U₂ ⧸ U₁.submoduleOf U₂)) →
      ∃ W₁ W₂ : Submodule k[G] (L₂ ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R L₂))),
        W₁ ≤ W₂ ∧ Nonempty (S ≃ₗ[k[G]] (↥W₂ ⧸ W₁.submoduleOf W₂)) := by
  intro _ _ U₁ U₂ eU; have _ := isNoetherian_residueQuotient R k G hπ_surj hπ_ker L₁
  have _ := isArtinian_residueQuotient R k G hπ_surj hπ_ker L₁
  have _ := isNoetherian_residueQuotient R k G hπ_surj hπ_ker L₂
  have _ := isArtinian_residueQuotient R k G hπ_surj hπ_ker L₂
  exact jordanHolderMultiplicity_pos_iff_exists_subquotient.mp <|
    lt_of_lt_of_le (jordanHolderMultiplicity_pos_of_subquotient eU)
      (jordanHolderMultiplicity_residueQuotient_le_of_generic_injective hπ_surj hπ_ker fK hfK S)
end Monotonicity
end MultiUniverseLatticeInvariance
end LatticeInvariance
end RepresentationTheory.Modular
/-! ### Part 5: Concrete Non-Vacuity and Non-Tautology Witnesses on `(2, 1) ⊢ 3` -/
namespace RepresentationTheory.SymmetricGroup
section NonVacuity
open TauCeti.Nat.Partition (singletonSecondRow)
private theorem prod_hookLength_singletonSecondRow_one :
    ∏ c ∈ (YoungDiagram.ofPartition (singletonSecondRow 1)).cells,
      (YoungDiagram.ofPartition (singletonSecondRow 1)).hookLength c = 3 := by
  have h := TauCeti.finrank_spechtModule_mul_prod_hookLength (singletonSecondRow 1)
  rw [TauCeti.finrank_spechtModule_singletonSecondRow 1, show Nat.factorial 3 = 6 by decide] at h
  omega

/-- Concrete non-vacuity witness: `(2, 1) ⊢ 3` is a `2`-core. -/
theorem isCore_two_singletonSecondRow_one : (singletonSecondRow 1).IsCore 2 := fun c hc h2 ↦
  absurd (h2.trans (prod_hookLength_singletonSecondRow_one ▸ Finset.dvd_prod_of_mem
    (fun c ↦ (YoungDiagram.ofPartition (singletonSecondRow 1)).hookLength c)
    ((YoungDiagram.mem_cells c).mpr hc))) (by decide)

/-- Concrete non-tautology witness: `(2, 1) ⊢ 3` is not a `3`-core. -/
theorem not_isCore_three_singletonSecondRow_one : ¬ (singletonSecondRow 1).IsCore 3 := fun hcore ↦
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  (prod_hookLength_singletonSecondRow_one ▸ not_prime_dvd_prod_hookLength_of_isCore hcore) dvd_rfl

/-- Concrete witness: `S_{ZMod 2}^{(2,1)}` is a simple `(ZMod 2)[S_3]`-module. -/
theorem isSimpleModule_spechtModule_two_one_zmodTwo : IsSimpleModule (ZMod 2)[Equiv.Perm (Fin 3)]
    (Representation.asModule (spechtModule (R := ZMod 2) (singletonSecondRow 1)).ρ) :=
  @isSimpleModule_spechtModule_of_isCore _ _ _ 2 ⟨Nat.prime_two⟩ _ _
    isCore_two_singletonSecondRow_one

/-- Concrete witness: `S_{ZMod 2}^{(2,1)}` is a projective `(ZMod 2)[S_3]`-module. -/
theorem projective_spechtModule_two_one_zmodTwo : Module.Projective (ZMod 2)[Equiv.Perm (Fin 3)]
    (Representation.asModule (spechtModule (R := ZMod 2) (singletonSecondRow 1)).ρ) :=
  @projective_spechtModule_of_isCore _ _ _ 2 ⟨Nat.prime_two⟩ _ _ isCore_two_singletonSecondRow_one

/-- Concrete categorical witness: `spechtModule (R := ZMod 2) (2, 1)` is simple in `FDRep`. -/
theorem simple_spechtModule_two_one_zmodTwo :
    CategoryTheory.Simple (spechtModule (R := ZMod 2) (singletonSecondRow 1)) :=
  @simple_spechtModule_of_isCore _ _ _ 2 ⟨Nat.prime_two⟩ _ _ isCore_two_singletonSecondRow_one

/-- Concrete categorical witness: `spechtModule (R := ZMod 2) (2, 1)` is projective in `FDRep`. -/
theorem categoricalProjective_spechtModule_two_one_zmodTwo :
    CategoryTheory.Projective (spechtModule (R := ZMod 2) (singletonSecondRow 1)) :=
  @categoricalProjective_spechtModule_of_isCore _ _ _ 2 ⟨Nat.prime_two⟩ _ _
    isCore_two_singletonSecondRow_one
end NonVacuity
end RepresentationTheory.SymmetricGroup
