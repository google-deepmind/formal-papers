module

public import PaperLib.RepresentationTheory.Modular.BrauerQuotient.Defs
public import PaperLib.RepresentationTheory.Modular.BrauerQuotient.PermutationIso
public import PaperLib.RepresentationTheory.Modular.BrauerQuotient.SubmoduleLattice
public import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# $p$-Permutation Modules, Closure Properties, and Permutation Function Modules

This module develops permutation-projective ($p$-permutation) $R[G]$-modules over commutative
semirings and semirings, equipping free permutation modules $X \to_0 R$ with their induced
distributive $G$-action via `Finsupp.lmapDomain`, proving closure under equivariant retracts,
subgroup restriction, binary products, and diagonal tensor products, establishing that finite
permutation modules $X \to_0 R$ and finite function modules $X \to R$ are $p$-permutation, and
giving the non-tautology witness that $\mathbb{N} \to_0 R$ is never $p$-permutation over any
nontrivial semiring.

## Main declarations

- `MulAction.permutationAction`, `MulAction.instDistribMulActionPermFinsupp`,
  `MulAction.instSMulCommClassPermFinsupp`, `MulAction.IsPPermutationModule`,
  `MulAction.isPPermutationModule_iff_exists_retract`.
- `MulAction.IsPPermutationModule.of_retract`, `MulAction.IsPPermutationModule.of_permutation`,
  `MulAction.IsPPermutationModule.prod`, `MulAction.isPPermutationModule_finsupp_of_finite`,
  `MulAction.isPPermutationModule_finsupp_fin`, `MulAction.not_isPPermutationModule_nat_finsupp`.
- `MulAction.IsPPermutationModule.restrict`, `MulAction.instDistribMulActionTensorProduct`,
  `MulAction.instSMulCommClassTensorProduct`, `MulAction.IsEquivariantLinearMap.tensorProductMap`,
  `MulAction.IsPPermutationModule.tensorProduct`.
- `MulAction.linearEquivFunOnFinite_permutationAction_apply`,
  `MulAction.isPPermutationModule_pi_of_finite`.

## References

* Henry Harman, *The permutation dimension of the Klein 4-group*, arXiv:2507.11469 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MulAction

section PermutationModules
section Semiring
variable {R G M N : Type*} [Semiring R] [Monoid G] [AddCommMonoid M] [Module R M]
  [DistribMulAction G M] [AddCommMonoid N] [Module R N] [DistribMulAction G N]
variable (R G) in
/-- Induced $R$-linear action of $G$ on $X \to_0 R$ via `Finsupp.lmapDomain`. -/
noncomputable def permutationAction (X : Type*) [MulAction G X] (g : G) :
    (X →₀ R) →ₗ[R] (X →₀ R) := Finsupp.lmapDomain R R (g • ·)

lemma permutationAction_def (X : Type*) [MulAction G X] (g : G) :
    permutationAction R G X g = Finsupp.lmapDomain R R (g • ·) := rfl

@[simp, grind =] lemma permutationAction_single {X : Type*} [MulAction G X] (g : G) (x : X)
    (r : R) : permutationAction R G X g (Finsupp.single x r) = Finsupp.single (g • x) r := by
  simp [permutationAction]

@[simp, grind =] lemma permutationAction_one (X : Type*) [MulAction G X] :
    permutationAction R G X (1 : G) = LinearMap.id := by ext x; simp [permutationAction]

@[simp, grind =] lemma permutationAction_mul (X : Type*) [MulAction G X] (g h : G) :
    permutationAction R G X (g * h) =
      (permutationAction R G X g).comp (permutationAction R G X h) := by
  ext x; simp [permutationAction, mul_smul]

variable (R G) in
/-- `DistribMulAction` of $G$ on $X \to_0 R$ via `MulAction.permutationAction`. -/
@[instance_reducible]
noncomputable def instDistribMulActionPermFinsupp (X : Type*) [MulAction G X] :
    DistribMulAction G (X →₀ R) where
  smul g v := permutationAction R G X g v
  one_smul v := LinearMap.congr_fun (permutationAction_one X) v
  mul_smul g h v := LinearMap.congr_fun (permutationAction_mul X g h) v
  smul_zero g := map_zero (permutationAction R G X g)
  smul_add g u v := map_add (permutationAction R G X g) u v
scoped[MulAction.PermFinsupp] attribute [instance] instDistribMulActionPermFinsupp
open scoped MulAction.PermFinsupp
variable (R G) in
/-- Scalar multiplications by $G$ and $R$ commute on $X \to_0 R$. -/
theorem instSMulCommClassPermFinsupp (X : Type*) [MulAction G X] : SMulCommClass G R (X →₀ R) :=
  ⟨fun g r v ↦ map_smul (permutationAction R G X g) r v⟩
scoped[MulAction.PermFinsupp] attribute [instance] instSMulCommClassPermFinsupp
@[simp, grind =] lemma permFinsupp_smul_single {X : Type*} [MulAction G X] (g : G) (x : X) (r : R) :
    g • (Finsupp.single x r : X →₀ R) = Finsupp.single (g • x) r := permutationAction_single g x r

variable (R G M) in
/-- $M$ is a $p$-permutation (permutation-projective) $R[G]$-module if $M$ is a $G$-equivariant
$R$-linear retract of $\mathrm{Fin}\,n \to_0 R$ for some $n \in \mathbb{N}$ and $G$-action. -/
def IsPPermutationModule : Prop :=
  ∃ (n : ℕ) (act : MulAction G (Fin n)) (i : M →ₗ[R] (Fin n →₀ R)) (r : (Fin n →₀ R) →ₗ[R] M),
    (∀ (g : G) (m : M), i (g • m) = @permutationAction R G _ _ (Fin n) act g (i m)) ∧
    (∀ (g : G) (v : Fin n →₀ R), r (@permutationAction R G _ _ (Fin n) act g v) = g • r v) ∧
    r.comp i = LinearMap.id

@[simp, grind =] lemma isPPermutationModule_iff : IsPPermutationModule R G M ↔
    ∃ (n : ℕ) (act : MulAction G (Fin n)) (i : M →ₗ[R] (Fin n →₀ R)) (r : (Fin n →₀ R) →ₗ[R] M),
      (∀ (g : G) (m : M), i (g • m) = @permutationAction R G _ _ (Fin n) act g (i m)) ∧
      (∀ (g : G) (v : Fin n →₀ R), r (@permutationAction R G _ _ (Fin n) act g v) = g • r v) ∧
      r.comp i = LinearMap.id := Iff.rfl

/-- `MulAction.IsPPermutationModule` expressed via `MulAction.IsEquivariantRetract`. -/
theorem isPPermutationModule_iff_exists_retract : IsPPermutationModule R G M ↔
    ∃ (n : ℕ) (act : MulAction G (Fin n)),
      let _ : DistribMulAction G (Fin n →₀ R) :=
        @instDistribMulActionPermFinsupp R G _ _ (Fin n) act
      IsEquivariantRetract R G M (Fin n →₀ R) := by
  simp [isPPermutationModule_iff, isEquivariantRetract_iff, isEquivariantLinearMap_iff]; rfl

/-- Any $G$-equivariant $R$-linear retract of a $p$-permutation module is $p$-permutation. -/
theorem IsPPermutationModule.of_retract (hN : IsPPermutationModule R G N)
    (hMN : IsEquivariantRetract R G M N) : IsPPermutationModule R G M := by
  rcases hN with ⟨n, act, iN, rN, hiN, hrN, hcompN⟩
  rcases isEquivariantRetract_iff.mp hMN with ⟨iM, rM, hiM, hrM, hcompM⟩
  refine ⟨n, act, iN.comp iM, rM.comp rN,
    fun g m ↦ by simp [isEquivariantLinearMap_iff.mp hiM g m, hiN g (iM m)],
    fun g v ↦ by simp [hrN g v, isEquivariantLinearMap_iff.mp hrM g (rN v)],
    LinearMap.ext fun x ↦ ?_⟩
  simpa using (congrArg rM (LinearMap.congr_fun hcompN (iM x))).trans (LinearMap.congr_fun hcompM x)

/-- Any module intertwined with `permutationAction` on $\mathrm{Fin}\,n$ by an $R$-linear
equivalence is $p$-permutation. -/
theorem IsPPermutationModule.of_permutation (n : ℕ) (act : MulAction G (Fin n))
    (e : M ≃ₗ[R] (Fin n →₀ R))
    (he : ∀ (g : G) (m : M), e (g • m) = @permutationAction R G _ _ (Fin n) act g (e m)) :
    IsPPermutationModule R G M := by
  let _ : MulAction G (Fin n) := act
  have he' : IsEquivariantLinearMap G e.toLinearMap := (isEquivariantLinearMap_iff (G := G)).mpr he
  exact ⟨n, act, e.toLinearMap, e.symm.toLinearMap, he,
    isEquivariantLinearMap_iff.mp he'.symm, e.symm_comp⟩

/-- `Finsupp.domLCongr` along a $G$-equivariant bijection intertwines `permutationAction`. -/
theorem domLCongr_permutationAction {X Y : Type*} [MulAction G X] [MulAction G Y]
    (e : X ≃ Y) (he : ∀ (g : G) (x : X), e (g • x) = g • e x) (g : G) (v : X →₀ R) :
    Finsupp.domLCongr (R := R) (M := R) e (permutationAction R G X g v) =
      permutationAction R G Y g (Finsupp.domLCongr (R := R) (M := R) e v) :=
  Finsupp.induction_linear v (by simp) (fun _ _ hu hw ↦ by simp [map_add, hu, hw])
    fun x _ ↦ by simp [he g x]

/-- The coproduct equivalence $R[X \oplus Y] \simeq_R R[X] \times R[Y]$ intertwines
`MulAction.permutationAction`. -/
theorem sumFinsuppLEquivProdFinsupp_permutationAction {X Y : Type*} [MulAction G X] [MulAction G Y]
    (g : G) (f : X ⊕ Y →₀ R) :
    Finsupp.sumFinsuppLEquivProdFinsupp R (permutationAction R G (X ⊕ Y) g f) =
      (permutationAction R G X g (Finsupp.sumFinsuppLEquivProdFinsupp R f).1,
      permutationAction R G Y g (Finsupp.sumFinsuppLEquivProdFinsupp R f).2) := by
  refine Finsupp.induction_linear f (by simp)
    (fun _ _ h₁ h₂ ↦ by rw [map_add, map_add, h₁, h₂, map_add]; ext <;> simp [map_add])
    fun xy r ↦ ?_
  have hinl (z : X) : Finsupp.sumFinsuppLEquivProdFinsupp R
      (Finsupp.single (Sum.inl z : X ⊕ Y) r) = (Finsupp.single z r, 0) := by
    ext a <;> simp [Finsupp.sumFinsuppLEquivProdFinsupp, Finsupp.sumFinsuppAddEquivProdFinsupp]
  have hinr (z : Y) : Finsupp.sumFinsuppLEquivProdFinsupp R
      (Finsupp.single (Sum.inr z : X ⊕ Y) r) = (0, Finsupp.single z r) := by
    ext a <;> simp [Finsupp.sumFinsuppLEquivProdFinsupp, Finsupp.sumFinsuppAddEquivProdFinsupp]
  rcases xy with x | y <;> simp [hinl, hinr]

/-- Binary products $M \times N$ of $p$-permutation $R[G]$-modules are $p$-permutation. -/
theorem IsPPermutationModule.prod (hM : IsPPermutationModule R G M)
    (hN : IsPPermutationModule R G N) : IsPPermutationModule R G (M × N) := by
  rcases hM with ⟨m, actM, iM, rM, hiM, hrM, hcompM⟩
  rcases hN with ⟨n, actN, iN, rN, hiN, hrN, hcompN⟩
  let _ : MulAction G (Fin m) := actM; let _ : MulAction G (Fin n) := actN
  let eFin : Fin m ⊕ Fin n ≃ Fin (m + n) := finSumFinEquiv
  let actSum : MulAction G (Fin (m + n)) := eFin.symm.mulAction G
  let _ : MulAction G (Fin (m + n)) := actSum
  have heFin (g : G) (xy : Fin m ⊕ Fin n) : eFin (g • xy) = g • eFin xy := by
    rw [eFin.symm.smul_def, Equiv.symm_symm, eFin.symm_apply_apply]
  let eSum : ((Fin m →₀ R) × (Fin n →₀ R)) ≃ₗ[R] (Fin (m + n) →₀ R) :=
    (Finsupp.sumFinsuppLEquivProdFinsupp R).symm.trans (Finsupp.domLCongr eFin)
  have heSum : IsEquivariantLinearMap G eSum.toLinearMap :=
    ((isEquivariantLinearMap_iff (G := G)).mpr (domLCongr_permutationAction eFin heFin)).comp
      ((isEquivariantLinearMap_iff (G := G)).mpr
        (sumFinsuppLEquivProdFinsupp_permutationAction (R := R) (X := Fin m) (Y := Fin n))).symm
  have hiProd : IsEquivariantLinearMap G (iM.prodMap iN) :=
    (isEquivariantLinearMap_iff (G := G)).mpr fun g x ↦ Prod.ext (hiM g x.1) (hiN g x.2)
  have hrProd : IsEquivariantLinearMap G (rM.prodMap rN) :=
    (isEquivariantLinearMap_iff (G := G)).mpr fun g x ↦ Prod.ext (hrM g x.1) (hrN g x.2)
  refine ⟨m + n, actSum, eSum.toLinearMap.comp (iM.prodMap iN),
    (rM.prodMap rN).comp eSum.symm.toLinearMap, isEquivariantLinearMap_iff.mp (heSum.comp hiProd),
    isEquivariantLinearMap_iff.mp (hrProd.comp heSum.symm), LinearMap.ext fun x ↦ ?_⟩
  exact Prod.ext (by simpa using LinearMap.congr_fun hcompM x.1)
    (by simpa using LinearMap.congr_fun hcompN x.2)

/-- Every finite permutation module $X \to_0 R$ over a finite $G$-set $X$ is $p$-permutation. -/
theorem isPPermutationModule_finsupp_of_finite (X : Type*) [MulAction G X] [Finite X] :
    IsPPermutationModule R G (X →₀ R) := by
  classical
  cases nonempty_fintype X; let eFin : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  let actFin : MulAction G (Fin (Fintype.card X)) := eFin.symm.mulAction G
  let _ : MulAction G (Fin (Fintype.card X)) := actFin
  exact IsPPermutationModule.of_permutation (Fintype.card X) actFin (Finsupp.domLCongr eFin)
    (domLCongr_permutationAction eFin fun g x ↦ by
      rw [eFin.symm.smul_def, Equiv.symm_symm, eFin.symm_apply_apply])

/-- Every standard finite permutation module $\mathrm{Fin}\,n \to_0 R$ is $p$-permutation. -/
theorem isPPermutationModule_finsupp_fin (n : ℕ) [MulAction G (Fin n)] :
    IsPPermutationModule R G (Fin n →₀ R) := isPPermutationModule_finsupp_of_finite (Fin n)

/-- Over any nontrivial semiring $R$, $\mathbb{N} \to_0 R$ is never a $p$-permutation module. -/
theorem not_isPPermutationModule_nat_finsupp [Nontrivial R] [DistribMulAction G (ℕ →₀ R)] :
    ¬ IsPPermutationModule R G (ℕ →₀ R) := by
  rintro ⟨n, _, i, r, _, _, hcomp⟩
  let S : Finset ℕ := Finset.univ.biUnion fun k : Fin n ↦ (r (Finsupp.single k 1)).support
  let m : ℕ := S.sup id + 1
  have hm_notMem : m ∉ S := fun hm ↦ by
    have hle : m ≤ S.sup id := Finset.le_sup (f := id) hm; dsimp [m] at hle; omega
  have hr_single (k : Fin n) : (r (Finsupp.single k 1)) m = 0 := by
    by_contra hne
    exact hm_notMem (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finsupp.mem_support_iff.mpr hne⟩)
  let u : Fin n →₀ R := i (Finsupp.single m 1)
  have hu_eq : r u = Finsupp.single m (1 : R) := LinearMap.congr_fun hcomp (Finsupp.single m 1)
  have hu_sum : r u = ∑ k : Fin n, u k • r (Finsupp.single k 1) := by
    conv_lhs => rw [← Finsupp.univ_sum_single u]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finsupp.smul_single_one k (u k), map_smul]
  exact one_ne_zero ((by simp [hu_eq] : (r u) m = 1).symm.trans
    (by simp [hu_sum, sum_apply, hr_single]))
end Semiring

section SubgroupRestriction
variable {R G M : Type*} [Semiring R] [Group G] [AddCommMonoid M] [Module R M]
  [DistribMulAction G M]
/-- Restricting a $p$-permutation $R[G]$-module to $H \le G$ yields a $p$-permutation
$R[H]$-module. -/
theorem IsPPermutationModule.restrict (H : Subgroup G) (hM : IsPPermutationModule R G M) :
    IsPPermutationModule R H M := by
  rcases hM with ⟨n, act, i, r, hi, hr, hcomp⟩
  let _ : MulAction G (Fin n) := act
  exact ⟨n, MulAction.compHom (Fin n) H.subtype,
    i, r, fun h m ↦ hi (h : G) m, fun h v ↦ hr (h : G) v, hcomp⟩
end SubgroupRestriction

section TensorProduct
open scoped TensorProduct MulAction.PermFinsupp
variable {R G M N : Type*} [CommSemiring R] [Monoid G] [AddCommMonoid M] [Module R M]
  [DistribMulAction G M] [AddCommMonoid N] [Module R N] [DistribMulAction G N]
variable (R G M N) in
/-- Diagonal `DistribMulAction` of $G$ on $M \otimes_R N$. -/
@[instance_reducible]
def instDistribMulActionTensorProduct [SMulCommClass G R M] [SMulCommClass G R N] :
    DistribMulAction G (M ⊗[R] N) where
  smul g := TensorProduct.map (DistribMulAction.toModuleEnd R M g)
    (DistribMulAction.toModuleEnd R N g)
  one_smul t := LinearMap.congr_fun ((congrArg₂ TensorProduct.map
    (DistribMulAction.toModuleEnd R M).map_one (DistribMulAction.toModuleEnd R N).map_one).trans
    TensorProduct.map_id) t
  mul_smul g₁ g₂ t := LinearMap.congr_fun ((congrArg₂ TensorProduct.map
    ((DistribMulAction.toModuleEnd R M).map_mul g₁ g₂)
    ((DistribMulAction.toModuleEnd R N).map_mul g₁ g₂)).trans
    (TensorProduct.map_comp (DistribMulAction.toModuleEnd R M g₁)
      (DistribMulAction.toModuleEnd R N g₁) (DistribMulAction.toModuleEnd R M g₂)
      (DistribMulAction.toModuleEnd R N g₂))) t
  smul_zero _ := map_zero _
  smul_add _ x y := map_add _ x y
scoped[MulAction.TensorProduct] attribute [instance] instDistribMulActionTensorProduct
open scoped MulAction.TensorProduct
variable (R G M N) in
/-- Scalar multiplications by $G$ and $R$ commute on $M \otimes_R N$. -/
theorem instSMulCommClassTensorProduct [SMulCommClass G R M] [SMulCommClass G R N] :
    SMulCommClass G R (M ⊗[R] N) :=
  ⟨fun g r t ↦ map_smul
    (TensorProduct.map (DistribMulAction.toModuleEnd R M g) (DistribMulAction.toModuleEnd R N g))
    r t⟩
scoped[MulAction.TensorProduct] attribute [instance] instSMulCommClassTensorProduct
@[simp, grind =] lemma tensorProduct_smul_tmul [SMulCommClass G R M] [SMulCommClass G R N]
    (g : G) (m : M) (n : N) : g • (m ⊗ₜ[R] n) = (g • m) ⊗ₜ[R] (g • n) := rfl

/-- `finsuppTensorFinsupp'` intertwines `MulAction.permutationAction` with the diagonal action. -/
theorem finsuppTensorFinsupp'_permutationAction {X Y : Type*} [MulAction G X] [MulAction G Y]
    (g : G) (t : (X →₀ R) ⊗[R] (Y →₀ R)) :
    finsuppTensorFinsupp' R X Y
      (TensorProduct.map (permutationAction R G X g) (permutationAction R G Y g) t) =
      permutationAction R G (X × Y) g (finsuppTensorFinsupp' R X Y t) := by
  refine LinearMap.congr_fun (by
    apply TensorProduct.ext'; intro u v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.map_tmul]
    refine Finsupp.induction_linear u (by simp) (fun _ _ hu₁ hu₂ ↦ by
      rw [map_add, TensorProduct.add_tmul, TensorProduct.add_tmul, map_add, map_add, map_add,
        hu₁, hu₂]) fun x _ ↦ Finsupp.induction_linear v (by simp) (fun _ _ hv₁ hv₂ ↦ by
        rw [map_add, TensorProduct.tmul_add, TensorProduct.tmul_add, map_add, map_add, map_add,
          hv₁, hv₂]) fun y _ ↦ by simp [finsuppTensorFinsupp'_single_tmul_single, Prod.smul_mk] :
    (finsuppTensorFinsupp' R X Y).toLinearMap.comp
      (TensorProduct.map (permutationAction R G X g) (permutationAction R G Y g)) =
      (permutationAction R G (X × Y) g).comp (finsuppTensorFinsupp' R X Y).toLinearMap) t

/-- `TensorProduct.map` of two $G$-equivariant $R$-linear maps is $G$-equivariant. -/
theorem IsEquivariantLinearMap.tensorProductMap {M' N' : Type*}
    [AddCommMonoid M'] [Module R M'] [DistribMulAction G M'] [AddCommMonoid N'] [Module R N']
    [DistribMulAction G N'] [SMulCommClass G R M] [SMulCommClass G R N] [SMulCommClass G R M']
    [SMulCommClass G R N'] {f : M →ₗ[R] M'} {k : N →ₗ[R] N'}
    (hf : IsEquivariantLinearMap G f) (hk : IsEquivariantLinearMap G k) :
    IsEquivariantLinearMap G (TensorProduct.map f k) := by
  rw [isEquivariantLinearMap_iff]; intro g t
  refine LinearMap.congr_fun (by
    apply TensorProduct.ext'; intro m n
    simp [isEquivariantLinearMap_iff.mp hf g m, isEquivariantLinearMap_iff.mp hk g n] :
    (TensorProduct.map f k).comp
      (TensorProduct.map (DistribMulAction.toModuleEnd R M g)
        (DistribMulAction.toModuleEnd R N g)) =
      (TensorProduct.map (DistribMulAction.toModuleEnd R M' g)
        (DistribMulAction.toModuleEnd R N' g)).comp (TensorProduct.map f k)) t

/-- Tensor products $M \otimes_R N$ of $p$-permutation $R[G]$-modules are $p$-permutation. -/
theorem IsPPermutationModule.tensorProduct [SMulCommClass G R M] [SMulCommClass G R N]
    (hM : IsPPermutationModule R G M) (hN : IsPPermutationModule R G N) :
    IsPPermutationModule R G (M ⊗[R] N) := by
  rcases hM with ⟨m, actM, iM, rM, hiM, hrM, hcompM⟩
  rcases hN with ⟨n, actN, iN, rN, hiN, hrN, hcompN⟩
  let _ : MulAction G (Fin m) := actM; let _ : MulAction G (Fin n) := actN
  let eFin : Fin m × Fin n ≃ Fin (m * n) := finProdFinEquiv
  let actProd : MulAction G (Fin (m * n)) := eFin.symm.mulAction G
  let _ : MulAction G (Fin (m * n)) := actProd
  have heFin (g : G) (ab : Fin m × Fin n) : eFin (g • ab) = g • eFin ab := by
    rw [eFin.symm.smul_def, Equiv.symm_symm, eFin.symm_apply_apply]
  let eTensor : ((Fin m →₀ R) ⊗[R] (Fin n →₀ R)) ≃ₗ[R] (Fin (m * n) →₀ R) :=
    (finsuppTensorFinsupp' R (Fin m) (Fin n)).trans (Finsupp.domLCongr eFin)
  have heTensor (g : G) (t : (Fin m →₀ R) ⊗[R] (Fin n →₀ R)) :
      eTensor (g • t) = permutationAction R G (Fin (m * n)) g (eTensor t) :=
    (congrArg (Finsupp.domLCongr eFin) (finsuppTensorFinsupp'_permutationAction (R := R) g t)).trans
      (domLCongr_permutationAction eFin heFin g _)
  have heTensorSymm (g : G) (v : Fin (m * n) →₀ R) :
      eTensor.symm (permutationAction R G (Fin (m * n)) g v) = g • eTensor.symm v :=
    eTensor.injective (by simpa using (heTensor g (eTensor.symm v)).symm)
  have hMapI := ((isEquivariantLinearMap_iff (G := G)).mpr hiM).tensorProductMap
    ((isEquivariantLinearMap_iff (G := G)).mpr hiN)
  have hMapR := ((isEquivariantLinearMap_iff (G := G)).mpr hrM).tensorProductMap
    ((isEquivariantLinearMap_iff (G := G)).mpr hrN)
  refine ⟨m * n, actProd, eTensor.toLinearMap.comp (TensorProduct.map iM iN),
    (TensorProduct.map rM rN).comp eTensor.symm.toLinearMap,
    fun g t ↦ (congrArg eTensor (isEquivariantLinearMap_iff.mp hMapI g t)).trans (heTensor g _),
    fun g v ↦ (congrArg (TensorProduct.map rM rN) (heTensorSymm g v)).trans
      (isEquivariantLinearMap_iff.mp hMapR g (eTensor.symm v)), ?_⟩
  apply TensorProduct.ext'; intro x y
  have hx : rM (iM x) = x := LinearMap.congr_fun hcompM x
  have hy : rN (iN y) = y := LinearMap.congr_fun hcompN y
  simp [hx, hy]
end TensorProduct

section PermFunModules
open scoped MulAction.PermFun MulAction.PermFinsupp
variable {R G : Type*} [Semiring R] [Group G]
/-- `Finsupp.linearEquivFunOnFinite` intertwines `MulAction.permutationAction` with
`MulAction.PermFun` on $\mathrm{Fin}\,n \to R$. -/
theorem linearEquivFunOnFinite_permutationAction_apply (n : ℕ) [MulAction G (Fin n)]
    (g : G) (v : Fin n →₀ R) :
    Finsupp.linearEquivFunOnFinite R R (Fin n) (permutationAction R G (Fin n) g v) =
      g • (Finsupp.linearEquivFunOnFinite R R (Fin n) v) := by
  refine Finsupp.induction_linear v (by ext; simp)
    (fun _ _ hv₁ hv₂ ↦ by rw [map_add, map_add, hv₁, hv₂, ← smul_add, ← map_add]) fun x r ↦ ?_
  ext y; rw [permutationAction_single, permFun_smul_apply]
  simp only [Finsupp.linearEquivFunOnFinite_apply, Finsupp.single_apply, inv_smul_eq_iff]

/-- Every finite function module $X \to R$ equipped with `MulAction.PermFun` is $p$-permutation. -/
theorem isPPermutationModule_pi_of_finite (X : Type*) [MulAction G X] [Finite X] :
    IsPPermutationModule R G (X → R) := by
  classical
  cases nonempty_fintype X; let n := Fintype.card X; let eFin : X ≃ Fin n := Fintype.equivFin X
  let actFin : MulAction G (Fin n) := eFin.symm.mulAction G; let _ : MulAction G (Fin n) := actFin
  let ePi : (X → R) ≃ₗ[R] (Fin n → R) := LinearEquiv.funCongrLeft R R eFin.symm
  let eFinsupp : (Fin n →₀ R) ≃ₗ[R] (Fin n → R) := Finsupp.linearEquivFunOnFinite R R (Fin n)
  let e : (X → R) ≃ₗ[R] (Fin n →₀ R) := ePi.trans eFinsupp.symm
  refine IsPPermutationModule.of_permutation n actFin e fun g f ↦ eFinsupp.injective ?_
  rw [show eFinsupp (e (g • f)) = ePi (g • f) from eFinsupp.apply_symm_apply _,
    linearEquivFunOnFinite_permutationAction_apply n g (e f),
    show eFinsupp (e f) = ePi f from eFinsupp.apply_symm_apply _]
  ext i; simp [ePi, LinearEquiv.funCongrLeft_apply, permFun_smul_apply, eFin.symm.smul_def g⁻¹ i]
end PermFunModules
end PermutationModules

end MulAction
