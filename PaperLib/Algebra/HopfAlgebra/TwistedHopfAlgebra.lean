module

public import PaperLib.Algebra.HopfAlgebra.DrinfeldTwistExt

import Mathlib.Tactic.LinearCombination

/-!
# Drinfeld-Twisted Bialgebras and Hopf Algebras

Over a commutative semiring $R$ and an $R$-bialgebra or $R$-Hopf algebra $H$, this module
constructs Drinfeld's gauge-twisted deformation $H^J$ (`HopfAlgebra.TwistDeform J`)
associated to any normalized Drinfeld twist $J \in (H \otimes_R H)^\times$, establishes its
equivalence and invariance properties, and exhibits an explicit non-trivial involutive twist on the
rational Klein four-group Hopf algebra:

1. **Carrier and unchanged algebra/module structure**: `HopfAlgebra.TwistDeform` with
   constructor `ofHopf`, projection `toHopf`, unchanged `Semiring`/`Ring` and `Module`/`Algebra`
   structures, `algEquiv : TwistDeform J ≃ₐ[R] H`, and preservation of `Module.Free`,
   `Module.Finite`, `FiniteDimensional`, and `Module.finrank`.
2. **Twisted coalgebra, bialgebra, and Hopf algebra**: unchanged counit $\varepsilon_J =
   \varepsilon$, twisted coproduct $\Delta_J(a) = J^{-1} \Delta(a) J$ (`instCoalgebra`,
   `instBialgebra`), and twisted antipode $S_J(a) = Q_J^{-1} S(a) Q_J$ (`instHopfAlgebra`).
3. **Trivial-twist and inverse-twist bialgebra equivalences**:
   `trivialBialgEquiv : TwistDeform (TwistCocycle.trivial R H) ≃ₐc[R] H`, the inverse
   twist `TwistCocycle.invTwist J : TwistCocycle R (TwistDeform J)`, and
   `invTwistBialgEquiv J : TwistDeform J.invTwist ≃ₐc[R] H`.
4. **Invariance of integrals, unimodularity, and modular character**: invariance of
   `TauCeti.leftIntegral`, `TauCeti.rightIntegral`, `TauCeti.IsUnimodular`, and
   `HopfAlgebra.modularChar` under Drinfeld twisting.
5. **Klein four-group witness**: `HopfAlgebra.kleinFourDrinfeldTwist` and
   `HopfAlgebra.exists_nontrivial_drinfeldTwist` on $\mathbb{Q}[\mathbb{Z}/2\mathbb{Z} \times
   \mathbb{Z}/2\mathbb{Z}]$ with $J^2 = 1$ and $Q_J \neq 1$.

## Main declarations

- `HopfAlgebra.TwistDeform`, `HopfAlgebra.TwistDeform.ofHopf`,
  `HopfAlgebra.TwistDeform.algEquiv`, `HopfAlgebra.TwistDeform.finiteDimensional`.
- `HopfAlgebra.TwistDeform.instCoalgebra`, `HopfAlgebra.TwistDeform.instBialgebra`,
  `HopfAlgebra.TwistDeform.instHopfAlgebra`.
- `HopfAlgebra.TwistDeform.trivialBialgEquiv`, `HopfAlgebra.TwistCocycle.invTwist`,
  `HopfAlgebra.TwistDeform.invTwistBialgEquiv`.
- `HopfAlgebra.TwistDeform.ofHopf_mem_leftIntegral_iff`,
  `HopfAlgebra.TwistDeform.ofHopf_mem_rightIntegral_iff`,
  `HopfAlgebra.TwistDeform.leftIntegralEquiv`,
  `HopfAlgebra.TwistDeform.rightIntegralEquiv`,
  `HopfAlgebra.TwistDeform.isUnimodular_drinfeldTwistDeform_iff`,
  `HopfAlgebra.TwistDeform.modularChar_ofHopf`.
- `HopfAlgebra.kleinFourDrinfeldTwist`, `HopfAlgebra.exists_nontrivial_drinfeldTwist`.

## Formalization notes

None.

## References

* Zhihua Wang, Gongxiang Liu, Libin Li, *Invariants from the Sweedler power maps on integrals*,
  arXiv:2201.10710 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Coalgebra TensorProduct

namespace HopfAlgebra

/-! ### 1. Carrier, unchanged algebra structure, and module properties -/

/-- Carrier of the Drinfeld-twisted bialgebra or Hopf algebra $H^J$ associated to a normalized
Drinfeld twist `J : TwistCocycle R H`. It retains the underlying $R$-algebra structure of $H$
and deforms the coproduct by $\Delta_J(a) = J^{-1} \Delta(a) J$. -/
@[ext]
structure TwistDeform {R H : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
    (J : TwistCocycle R H) where
  /-- Unwrap an element of `TwistDeform J` into the underlying algebra `H`. -/
  toHopf : H

namespace TwistDeform

section AlgebraStructure

variable {R H : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]

/-- Wrap an element of `H` into the Drinfeld-twisted algebra `TwistDeform J`. -/
def ofHopf (J : TwistCocycle R H) (h : H) : TwistDeform J := ⟨h⟩

@[simp, grind =] theorem toHopf_ofHopf (J : TwistCocycle R H) (h : H) :
    (ofHopf J h).toHopf = h := rfl

@[simp, grind =] theorem ofHopf_toHopf {J : TwistCocycle R H} (x : TwistDeform J) :
    ofHopf J x.toHopf = x := rfl

@[simp, grind =] theorem ofHopf_inj {J : TwistCocycle R H} {a b : H} :
    ofHopf J a = ofHopf J b ↔ a = b :=
  ⟨congrArg toHopf, congrArg (ofHopf J)⟩

@[simp, grind =] theorem toHopf_inj {J : TwistCocycle R H} {x y : TwistDeform J} :
    x.toHopf = y.toHopf ↔ x = y :=
  ⟨TwistDeform.ext, congrArg toHopf⟩

/-- Canonical set-level bijection `TwistDeform J ≃ H`. -/
def equiv (J : TwistCocycle R H) : TwistDeform J ≃ H :=
  ⟨toHopf, ofHopf J, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem equiv_apply {J : TwistCocycle R H} (x : TwistDeform J) :
    equiv J x = x.toHopf := rfl

@[simp, grind =] theorem equiv_symm_apply (J : TwistCocycle R H) (h : H) :
    (equiv J).symm h = ofHopf J h := rfl

/-- `Nontrivial` transfers across `TwistDeform J ≃ H`. -/
instance instNontrivial {J : TwistCocycle R H} [Nontrivial H] :
    Nontrivial (TwistDeform J) := (equiv J).nontrivial

/-- `Subsingleton` transfers across `TwistDeform J ≃ H`. -/
instance instSubsingleton {J : TwistCocycle R H} [Subsingleton H] :
    Subsingleton (TwistDeform J) := (equiv J).subsingleton

/-- `Unique` transfers across `TwistDeform J ≃ H`. -/
instance instUnique {J : TwistCocycle R H} [Unique H] :
    Unique (TwistDeform J) := (equiv J).unique

/-- `DecidableEq` transfers across `TwistDeform J ≃ H`. -/
instance instDecidableEq {J : TwistCocycle R H} [DecidableEq H] :
    DecidableEq (TwistDeform J) := (equiv J).decidableEq

/-- Unchanged `Semiring` structure on `TwistDeform J`. -/
instance instSemiring {J : TwistCocycle R H} : Semiring (TwistDeform J) where
  zero := ofHopf J 0
  one := ofHopf J 1
  add x y := ofHopf J (x.toHopf + y.toHopf)
  mul x y := ofHopf J (x.toHopf * y.toHopf)
  nsmul n x := ofHopf J (n • x.toHopf)
  npow n x := ofHopf J (x.toHopf ^ n)
  natCast n := ofHopf J n
  add_assoc x y z := TwistDeform.ext (add_assoc x.toHopf y.toHopf z.toHopf)
  zero_add x := TwistDeform.ext (zero_add x.toHopf)
  add_zero x := TwistDeform.ext (add_zero x.toHopf)
  nsmul_zero x := TwistDeform.ext (zero_nsmul x.toHopf)
  nsmul_succ n x := TwistDeform.ext (succ_nsmul x.toHopf n)
  add_comm x y := TwistDeform.ext (add_comm x.toHopf y.toHopf)
  left_distrib x y z := TwistDeform.ext (mul_add x.toHopf y.toHopf z.toHopf)
  right_distrib x y z := TwistDeform.ext (add_mul x.toHopf y.toHopf z.toHopf)
  zero_mul x := TwistDeform.ext (zero_mul x.toHopf)
  mul_zero x := TwistDeform.ext (mul_zero x.toHopf)
  mul_assoc x y z := TwistDeform.ext (mul_assoc x.toHopf y.toHopf z.toHopf)
  one_mul x := TwistDeform.ext (one_mul x.toHopf)
  mul_one x := TwistDeform.ext (mul_one x.toHopf)
  natCast_zero := TwistDeform.ext Nat.cast_zero
  natCast_succ n := TwistDeform.ext (Nat.cast_succ n)
  npow_zero x := TwistDeform.ext (pow_zero x.toHopf)
  npow_succ n x := TwistDeform.ext (pow_succ x.toHopf n)

/-- Unchanged scalar action of any type `S` acting on `H`. -/
instance instSMul {S : Type*} [SMul S H] {J : TwistCocycle R H} :
    SMul S (TwistDeform J) where
  smul s x := ofHopf J (s • x.toHopf)

/-- Unchanged `Module S` structure on `TwistDeform J` for any `S`-module structure on
`H`. -/
instance instModule {S : Type*} [Semiring S] [Module S H] {J : TwistCocycle R H} :
    Module S (TwistDeform J) where
  one_smul x := TwistDeform.ext (one_smul S x.toHopf)
  mul_smul r s x := TwistDeform.ext (mul_smul r s x.toHopf)
  smul_zero r := TwistDeform.ext (smul_zero r)
  smul_add r x y := TwistDeform.ext (smul_add r x.toHopf y.toHopf)
  add_smul r s x := TwistDeform.ext (add_smul r s x.toHopf)
  zero_smul x := TwistDeform.ext (zero_smul S x.toHopf)

/-- Scalar tower compatibility transfers from `H` to `TwistDeform J`. -/
instance instIsScalarTower {S₁ S₂ : Type*} [SMul S₁ S₂] [SMul S₁ H] [SMul S₂ H]
    [IsScalarTower S₁ S₂ H] {J : TwistCocycle R H} :
    IsScalarTower S₁ S₂ (TwistDeform J) where
  smul_assoc s₁ s₂ x := TwistDeform.ext (smul_assoc s₁ s₂ x.toHopf)

/-- Commuting scalar actions transfer from `H` to `TwistDeform J`. -/
instance instSMulCommClass {S₁ S₂ : Type*} [SMul S₁ H] [SMul S₂ H] [SMulCommClass S₁ S₂ H]
    {J : TwistCocycle R H} : SMulCommClass S₁ S₂ (TwistDeform J) where
  smul_comm s₁ s₂ x := TwistDeform.ext (smul_comm s₁ s₂ x.toHopf)

/-- Unchanged `Algebra R` structure on `TwistDeform J`. -/
instance instAlgebra {J : TwistCocycle R H} : Algebra R (TwistDeform J) where
  smul := (· • ·)
  algebraMap :=
    { toFun r := ofHopf J (algebraMap R H r)
      map_one' := TwistDeform.ext (map_one (algebraMap R H))
      map_mul' r s := TwistDeform.ext (map_mul (algebraMap R H) r s)
      map_zero' := TwistDeform.ext (map_zero (algebraMap R H))
      map_add' r s := TwistDeform.ext (map_add (algebraMap R H) r s) }
  commutes' r x := TwistDeform.ext (Algebra.commutes r x.toHopf)
  smul_def' r x := TwistDeform.ext (Algebra.smul_def r x.toHopf)

@[simp, grind =] theorem ofHopf_zero (J : TwistCocycle R H) : ofHopf J 0 = 0 := rfl

@[simp, grind =] theorem toHopf_zero {J : TwistCocycle R H} :
    (0 : TwistDeform J).toHopf = 0 := rfl

@[simp, grind =] theorem ofHopf_one (J : TwistCocycle R H) : ofHopf J 1 = 1 := rfl

@[simp, grind =] theorem toHopf_one {J : TwistCocycle R H} :
    (1 : TwistDeform J).toHopf = 1 := rfl

@[simp, grind =] theorem ofHopf_add (J : TwistCocycle R H) (a b : H) :
    ofHopf J (a + b) = ofHopf J a + ofHopf J b := rfl

@[simp, grind =] theorem toHopf_add {J : TwistCocycle R H} (x y : TwistDeform J) :
    (x + y).toHopf = x.toHopf + y.toHopf := rfl

@[simp, grind =] theorem ofHopf_mul (J : TwistCocycle R H) (a b : H) :
    ofHopf J (a * b) = ofHopf J a * ofHopf J b := rfl

@[simp, grind =] theorem toHopf_mul {J : TwistCocycle R H} (x y : TwistDeform J) :
    (x * y).toHopf = x.toHopf * y.toHopf := rfl

@[simp, grind =] theorem ofHopf_pow (J : TwistCocycle R H) (a : H) (n : ℕ) :
    ofHopf J (a ^ n) = ofHopf J a ^ n := rfl

@[simp, grind =] theorem toHopf_pow {J : TwistCocycle R H} (x : TwistDeform J) (n : ℕ) :
    (x ^ n).toHopf = x.toHopf ^ n := rfl

@[simp, grind =] theorem ofHopf_smul {S : Type*} [SMul S H] (J : TwistCocycle R H) (s : S)
    (a : H) : ofHopf J (s • a) = s • ofHopf J a := rfl

@[simp, grind =] theorem toHopf_smul {S : Type*} [SMul S H] {J : TwistCocycle R H} (s : S)
    (x : TwistDeform J) : (s • x).toHopf = s • x.toHopf := rfl

@[simp, grind =] theorem ofHopf_algebraMap (J : TwistCocycle R H) (r : R) :
    ofHopf J (algebraMap R H r) = algebraMap R (TwistDeform J) r := rfl

@[simp, grind =] theorem toHopf_algebraMap {J : TwistCocycle R H} (r : R) :
    (algebraMap R (TwistDeform J) r).toHopf = algebraMap R H r := rfl

/-- Canonical `S`-linear equivalence `TwistDeform J ≃ₗ[S] H`. -/
def linearEquiv (S : Type*) [Semiring S] [Module S H] (J : TwistCocycle R H) :
    TwistDeform J ≃ₗ[S] H where
  __ := equiv J
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem linearEquiv_apply (S : Type*) [Semiring S] [Module S H]
    {J : TwistCocycle R H} (x : TwistDeform J) :
    linearEquiv S J x = x.toHopf := rfl

@[simp, grind =] theorem linearEquiv_symm_apply (S : Type*) [Semiring S] [Module S H]
    (J : TwistCocycle R H) (h : H) :
    (linearEquiv S J).symm h = ofHopf J h := rfl

/-- Canonical $R$-algebra isomorphism `TwistDeform J ≃ₐ[R] H` witnessing that Drinfeld
twisting leaves the underlying algebra structure unchanged. -/
def algEquiv (J : TwistCocycle R H) : TwistDeform J ≃ₐ[R] H where
  __ := equiv J
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem algEquiv_apply {J : TwistCocycle R H} (x : TwistDeform J) :
    algEquiv J x = x.toHopf := rfl

@[simp, grind =] theorem algEquiv_symm_apply (J : TwistCocycle R H) (h : H) :
    (algEquiv J).symm h = ofHopf J h := rfl

/-- Freeness over `S` transfers across `linearEquiv S J`. -/
instance instModuleFree {S : Type*} [Semiring S] [Module S H] [Module.Free S H]
    {J : TwistCocycle R H} : Module.Free S (TwistDeform J) :=
  Module.Free.of_equiv (linearEquiv S J).symm

/-- Module finiteness over `S` transfers across `linearEquiv S J`. -/
instance instModuleFinite {S : Type*} [Semiring S] [Module S H] [Module.Finite S H]
    {J : TwistCocycle R H} : Module.Finite S (TwistDeform J) :=
  Module.Finite.of_surjective (linearEquiv S J).symm.toLinearMap (linearEquiv S J).symm.surjective

/-- Drinfeld twisting preserves `Module.finrank`. -/
@[simp, grind =] theorem finrank_eq (J : TwistCocycle R H) :
    Module.finrank R (TwistDeform J) = Module.finrank R H :=
  LinearEquiv.finrank_eq (algEquiv J).toLinearEquiv

end AlgebraStructure

section RingStructure

/-- Unchanged `Ring` structure on `TwistDeform J` when `H` is a ring. -/
instance instRing {R H : Type*} [CommSemiring R] [Ring H] [Bialgebra R H]
    {J : TwistCocycle R H} : Ring (TwistDeform J) where
  __ := instSemiring
  neg x := ofHopf J (-x.toHopf)
  sub x y := ofHopf J (x.toHopf - y.toHopf)
  zsmul z x := ofHopf J (z • x.toHopf)
  intCast z := ofHopf J z
  sub_eq_add_neg x y := TwistDeform.ext (sub_eq_add_neg x.toHopf y.toHopf)
  zsmul_zero' x := TwistDeform.ext (zero_zsmul x.toHopf)
  zsmul_succ' n x := TwistDeform.ext (SubNegMonoid.zsmul_succ' n x.toHopf)
  zsmul_neg' n x := TwistDeform.ext (SubNegMonoid.zsmul_neg' n x.toHopf)
  intCast_ofNat n := TwistDeform.ext (Int.cast_natCast n)
  intCast_negSucc n := TwistDeform.ext (Int.cast_negSucc n)
  neg_add_cancel x := TwistDeform.ext (neg_add_cancel x.toHopf)

@[simp, grind =] theorem ofHopf_neg {R H : Type*} [CommSemiring R] [Ring H] [Bialgebra R H]
    (J : TwistCocycle R H) (a : H) : ofHopf J (-a) = -ofHopf J a := rfl

@[simp, grind =] theorem toHopf_neg {R H : Type*} [CommSemiring R] [Ring H] [Bialgebra R H]
    {J : TwistCocycle R H} (x : TwistDeform J) : (-x).toHopf = -x.toHopf := rfl

@[simp, grind =] theorem ofHopf_sub {R H : Type*} [CommSemiring R] [Ring H] [Bialgebra R H]
    (J : TwistCocycle R H) (a b : H) : ofHopf J (a - b) = ofHopf J a - ofHopf J b := rfl

@[simp, grind =] theorem toHopf_sub {R H : Type*} [CommSemiring R] [Ring H] [Bialgebra R H]
    {J : TwistCocycle R H} (x y : TwistDeform J) :
    (x - y).toHopf = x.toHopf - y.toHopf := rfl

/-- Drinfeld twisting preserves finite-dimensionality over a field. -/
theorem finiteDimensional {k H : Type*} [Field k] [Ring H] [Bialgebra k H]
    [FiniteDimensional k H] (J : TwistCocycle k H) :
    FiniteDimensional k (TwistDeform J) :=
  inferInstance

end RingStructure

/-! ### 2. Twisted coalgebra and bialgebra structure -/

section BialgebraStructure

variable {R H : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]

private def conjInvAlgHom {A : Type*} [Semiring A] [Algebra R A] (u : Aˣ) : A →ₐ[R] A where
  toFun x := u.inv * x * u.val
  map_one' := by rw [mul_one, u.inv_val]
  map_mul' x y := by
    calc u.inv * (x * y) * u.val
        = (u.inv * x) * (u.val * u.inv) * (y * u.val) := by
          rw [u.val_inv, mul_one]; simp only [mul_assoc]
      _ = (u.inv * x * u.val) * (u.inv * y * u.val) := by simp only [mul_assoc]
  map_zero' := by simp
  map_add' x y := by simp [mul_add, add_mul]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, u.inv_val]

private def twistedComulAlgHom (J : TwistCocycle R H) : H →ₐ[R] H ⊗[R] H :=
  (conjInvAlgHom (R := R) J.val).comp (Bialgebra.comulAlgHom R H)

private lemma twistedComulAlgHom_apply (J : TwistCocycle R H) (a : H) :
    twistedComulAlgHom J a = J.val.inv * Coalgebra.comul (R := R) a * J.val.val := rfl

private def comulDeformAlgHom (J : TwistCocycle R H) :
    TwistDeform J →ₐ[R] TwistDeform J ⊗[R] TwistDeform J :=
  (Algebra.TensorProduct.map (algEquiv J).symm.toAlgHom (algEquiv J).symm.toAlgHom).comp
    ((twistedComulAlgHom J).comp (algEquiv J).toAlgHom)

private def counitDeformAlgHom (J : TwistCocycle R H) : TwistDeform J →ₐ[R] R :=
  (Bialgebra.counitAlgHom R H).comp (algEquiv J).toAlgHom

/-- Twisted `CoalgebraStruct` on `TwistDeform J` with unchanged counit and coproduct
$\Delta_J(a) = J^{-1} \Delta(a) J$. -/
instance instCoalgebraStruct {J : TwistCocycle R H} :
    CoalgebraStruct R (TwistDeform J) where
  comul := TensorProduct.map (algEquiv J).symm.toLinearMap (algEquiv J).symm.toLinearMap ∘ₗ
    (LinearMap.mulRight R J.val.val ∘ₗ LinearMap.mulLeft R J.val.inv ∘ₗ
      Coalgebra.comul (R := R) ∘ₗ (algEquiv J).toLinearMap)
  counit := Coalgebra.counit (R := R) ∘ₗ (algEquiv J).toLinearMap

/-- Unchanged counit on `TwistDeform J`. -/
@[simp, grind =] theorem counit_ofHopf (J : TwistCocycle R H) (a : H) :
    Coalgebra.counit (R := R) (ofHopf J a) = Coalgebra.counit (R := R) a := rfl

@[simp, grind =] theorem counit_eq {J : TwistCocycle R H} (x : TwistDeform J) :
    Coalgebra.counit (R := R) x = Coalgebra.counit (R := R) x.toHopf := rfl

/-- Twisted coproduct on `TwistDeform J`:
$\Delta_J(\mathrm{ofHopf}(a)) = (e^{-1} \otimes e^{-1})(J^{-1} \Delta(a) J)$. -/
@[simp, grind =] theorem comul_ofHopf (J : TwistCocycle R H) (a : H) :
    Coalgebra.comul (R := R) (ofHopf J a) =
      TensorProduct.map (algEquiv J).symm.toLinearMap (algEquiv J).symm.toLinearMap
        (J.val.inv * Coalgebra.comul (R := R) a * J.val.val) := rfl

private lemma comul_eq_comulDeformAlgHom (J : TwistCocycle R H) (x : TwistDeform J) :
    Coalgebra.comul (R := R) x = comulDeformAlgHom J x := by
  let g : H →ₐ[R] TwistDeform J := (algEquiv J).symm.toAlgHom
  have hg : ∀ z : H ⊗[R] H,
      TensorProduct.map (algEquiv J).symm.toLinearMap (algEquiv J).symm.toLinearMap z =
        Algebra.TensorProduct.map g g z :=
    fun z ↦ TensorProduct.inductionOn z (fun _ _ ↦ by simp [g])
      fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
  exact hg (twistedComulAlgHom J x.toHopf)

private lemma map_algEquiv_comul (J : TwistCocycle R H) (x : TwistDeform J) :
    TensorProduct.map (algEquiv J).toLinearMap (algEquiv J).toLinearMap
        (Coalgebra.comul (R := R) x) =
      J.val.inv * Coalgebra.comul (R := R) x.toHopf * J.val.val := by
  have hcomp : (algEquiv J).toLinearMap ∘ₗ (algEquiv J).symm.toLinearMap = LinearMap.id :=
    LinearMap.ext fun _ ↦ rfl
  have hdef : Coalgebra.comul (R := R) x =
      TensorProduct.map (algEquiv J).symm.toLinearMap (algEquiv J).symm.toLinearMap
        (J.val.inv * Coalgebra.comul (R := R) x.toHopf * J.val.val) := rfl
  rw [hdef, ← LinearMap.comp_apply, ← TensorProduct.map_comp, hcomp, TensorProduct.map_id,
    LinearMap.id_apply]

private lemma rTensor_twistedComulAlgHom (J : TwistCocycle R H) (z : H ⊗[R] H) :
    (twistedComulAlgHom J).toLinearMap.rTensor H z =
      (J.val.inv ⊗ₜ[R] (1 : H)) * (Coalgebra.comul (R := R)).rTensor H z *
        (J.val.val ⊗ₜ[R] (1 : H)) :=
  TensorProduct.inductionOn z
    (fun x y ↦ by
      simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, twistedComulAlgHom_apply,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one])
    fun _ _ h₁ h₂ ↦ by simp only [map_add, mul_add, add_mul, h₁, h₂]

private lemma lTensor_twistedComulAlgHom (J : TwistCocycle R H) (z : H ⊗[R] H) :
    (twistedComulAlgHom J).toLinearMap.lTensor H z =
      ((1 : H) ⊗ₜ[R] J.val.inv) * (Coalgebra.comul (R := R)).lTensor H z *
        ((1 : H) ⊗ₜ[R] J.val.val) :=
  TensorProduct.inductionOn z
    (fun x y ↦ by
      simp only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, twistedComulAlgHom_apply,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one])
    fun _ _ h₁ h₂ ↦ by simp only [map_add, mul_add, add_mul, h₁, h₂]

private lemma coassoc_twistedComul (J : TwistCocycle R H) (a : H) :
    Algebra.TensorProduct.assoc R R R H H H
        ((twistedComulAlgHom J).toLinearMap.rTensor H (twistedComulAlgHom J a)) =
      (twistedComulAlgHom J).toLinearMap.lTensor H (twistedComulAlgHom J a) := by
  let rComul : H ⊗[R] H →ₐ[R] (H ⊗[R] H) ⊗[R] H :=
    Algebra.TensorProduct.map (Bialgebra.comulAlgHom R H) (AlgHom.id R H)
  let lComul : H ⊗[R] H →ₐ[R] H ⊗[R] (H ⊗[R] H) :=
    Algebra.TensorProduct.map (AlgHom.id R H) (Bialgebra.comulAlgHom R H)
  have hr : ∀ z, (Coalgebra.comul (R := R)).rTensor H z = rComul z :=
    fun z ↦ TensorProduct.inductionOn z (fun _ _ ↦ by simp [rComul])
      fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
  have hl : ∀ z, (Coalgebra.comul (R := R)).lTensor H z = lComul z :=
    fun z ↦ TensorProduct.inductionOn z (fun _ _ ↦ by simp [lComul])
      fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
  rw [rTensor_twistedComulAlgHom, lTensor_twistedComulAlgHom, twistedComulAlgHom_apply]
  have hsplit :
      (J.val.inv ⊗ₜ[R] (1 : H)) *
          (Coalgebra.comul (R := R)).rTensor H
            (J.val.inv * Coalgebra.comul (R := R) a * J.val.val) *
          (J.val.val ⊗ₜ[R] (1 : H)) =
        ((J.val.inv ⊗ₜ[R] (1 : H)) * (Coalgebra.comul (R := R)).rTensor H J.val.inv) *
          (Coalgebra.comul (R := R)).rTensor H (Coalgebra.comul (R := R) a) *
          ((Coalgebra.comul (R := R)).rTensor H J.val.val * (J.val.val ⊗ₜ[R] (1 : H))) := by
    simp only [hr, map_mul, mul_assoc]
  have hca : Algebra.TensorProduct.assoc R R R H H H
      ((Coalgebra.comul (R := R)).rTensor H (Coalgebra.comul (R := R) a)) =
      (Coalgebra.comul (R := R)).lTensor H (Coalgebra.comul (R := R) a) :=
    Coalgebra.coassoc_apply a
  rw [hsplit, map_mul, map_mul, J.cocycle_inv, hca, J.cocycle]
  simp only [hl, map_mul, mul_assoc]

private lemma rTensor_counit_twistedComul (J : TwistCocycle R H) (a : H) :
    (Coalgebra.counit (R := R)).rTensor H (twistedComulAlgHom J a) = (1 : R) ⊗ₜ[R] a := by
  let lidAlg : H ⊗[R] H →ₐ[R] H :=
    (Algebra.TensorProduct.lid R H).toAlgHom.comp
      (Algebra.TensorProduct.map (Bialgebra.counitAlgHom R H) (AlgHom.id R H))
  have hlid_eq : ∀ z : H ⊗[R] H,
      lidAlg z = (TensorProduct.lid R H) ((Coalgebra.counit (R := R)).rTensor H z) :=
    fun z ↦ TensorProduct.inductionOn z (fun _ _ ↦ by simp [lidAlg])
      fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
  apply (TensorProduct.lid R H).injective
  rw [← hlid_eq, twistedComulAlgHom_apply, map_mul, map_mul, TensorProduct.lid_tmul, one_smul]
  have h₁ : lidAlg J.val.inv = 1 := by
    rw [hlid_eq]
    exact J.counit_left_inv
  have h₂ : lidAlg (Coalgebra.comul (R := R) a) = a := by
    rw [hlid_eq, Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]
  have h₃ : lidAlg J.val.val = 1 := by
    rw [hlid_eq]
    exact J.counit_left
  rw [h₁, h₂, h₃, one_mul, mul_one]

private lemma lTensor_counit_twistedComul (J : TwistCocycle R H) (a : H) :
    (Coalgebra.counit (R := R)).lTensor H (twistedComulAlgHom J a) = a ⊗ₜ[R] (1 : R) := by
  let ridAlg : H ⊗[R] H →ₐ[R] H :=
    (Algebra.TensorProduct.rid R R H).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id R H) (Bialgebra.counitAlgHom R H))
  have hrid_eq : ∀ z : H ⊗[R] H,
      ridAlg z = (TensorProduct.rid R H) ((Coalgebra.counit (R := R)).lTensor H z) :=
    fun z ↦ TensorProduct.inductionOn z (fun _ _ ↦ by simp [ridAlg])
      fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
  apply (TensorProduct.rid R H).injective
  rw [← hrid_eq, twistedComulAlgHom_apply, map_mul, map_mul, TensorProduct.rid_tmul, one_smul]
  have h₁ : ridAlg J.val.inv = 1 := by
    rw [hrid_eq]
    exact J.counit_right_inv
  have h₂ : ridAlg (Coalgebra.comul (R := R) a) = a := by
    rw [hrid_eq, Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul]
  have h₃ : ridAlg J.val.val = 1 := by
    rw [hrid_eq]
    exact J.counit_right
  rw [h₁, h₂, h₃, one_mul, mul_one]

/-- Coassociative and counital `Coalgebra R` structure on `TwistDeform J`. -/
instance instCoalgebra {J : TwistCocycle R H} : Coalgebra R (TwistDeform J) where
  __ := instCoalgebraStruct
  coassoc := by
    refine LinearMap.ext fun x ↦ ?_
    let g : H →ₗ[R] TwistDeform J := (algEquiv J).symm.toLinearMap
    let e₃ : TwistDeform J ⊗[R]
        (TwistDeform J ⊗[R] TwistDeform J) ≃ₗ[R] H ⊗[R] (H ⊗[R] H) :=
      TensorProduct.congr (algEquiv J).toLinearEquiv
        (TensorProduct.congr (algEquiv J).toLinearEquiv (algEquiv J).toLinearEquiv)
    apply e₃.injective
    have hcomul : ∀ y : TwistDeform J,
        Coalgebra.comul (R := R) y = TensorProduct.map g g (twistedComulAlgHom J y.toHopf) :=
      fun _ ↦ rfl
    have hL : ∀ z : H ⊗[R] H,
        e₃ ((TensorProduct.assoc R (TwistDeform J) (TwistDeform J)
            (TwistDeform J))
          ((Coalgebra.comul (R := R)).rTensor (TwistDeform J)
            (TensorProduct.map g g z))) =
          Algebra.TensorProduct.assoc R R R H H H
            ((twistedComulAlgHom J).toLinearMap.rTensor H z) :=
      fun z ↦ TensorProduct.inductionOn z
        (fun u v ↦ by
          simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul, hcomul]
          refine TensorProduct.inductionOn (twistedComulAlgHom J u)
            (fun p q ↦ by simp [e₃, g])
            fun _ _ h₁ h₂ ↦ by simp only [map_add, add_tmul, h₁, h₂])
        fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
    have hR : ∀ z : H ⊗[R] H,
        e₃ ((Coalgebra.comul (R := R)).lTensor (TwistDeform J)
            (TensorProduct.map g g z)) =
          (twistedComulAlgHom J).toLinearMap.lTensor H z :=
      fun z ↦ TensorProduct.inductionOn z
        (fun u v ↦ by
          simp only [TensorProduct.map_tmul, LinearMap.lTensor_tmul, hcomul]
          refine TensorProduct.inductionOn (twistedComulAlgHom J v)
            (fun p q ↦ by simp [e₃, g])
            fun _ _ h₁ h₂ ↦ by simp only [map_add, tmul_add, h₁, h₂])
        fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hcomul x, hL, hR,
        coassoc_twistedComul]
  rTensor_counit_comp_comul := by
    refine LinearMap.ext fun x ↦ ?_
    let g : H →ₗ[R] TwistDeform J := (algEquiv J).symm.toLinearMap
    have hcomul : Coalgebra.comul (R := R) x =
        TensorProduct.map g g (twistedComulAlgHom J x.toHopf) := rfl
    have hg : ∀ z : H ⊗[R] H,
        (Coalgebra.counit (R := R)).rTensor (TwistDeform J)
            (TensorProduct.map g g z) =
          TensorProduct.map LinearMap.id g ((Coalgebra.counit (R := R)).rTensor H z) :=
      fun z ↦ TensorProduct.inductionOn z (fun a b ↦ by simp [g])
        fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
    simp only [LinearMap.comp_apply, TensorProduct.mk_apply, hcomul, hg,
      rTensor_counit_twistedComul, TensorProduct.map_tmul, LinearMap.id_apply]
    rfl
  lTensor_counit_comp_comul := by
    refine LinearMap.ext fun x ↦ ?_
    let g : H →ₗ[R] TwistDeform J := (algEquiv J).symm.toLinearMap
    have hcomul : Coalgebra.comul (R := R) x =
        TensorProduct.map g g (twistedComulAlgHom J x.toHopf) := rfl
    have hg : ∀ z : H ⊗[R] H,
        (Coalgebra.counit (R := R)).lTensor (TwistDeform J)
            (TensorProduct.map g g z) =
          TensorProduct.map g LinearMap.id ((Coalgebra.counit (R := R)).lTensor H z) :=
      fun z ↦ TensorProduct.inductionOn z (fun a b ↦ by simp [g])
        fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply, hcomul, hg,
      lTensor_counit_twistedComul, TensorProduct.map_tmul, LinearMap.id_apply]
    rfl

/-- `Bialgebra R` structure on `TwistDeform J`. -/
instance instBialgebra {J : TwistCocycle R H} : Bialgebra R (TwistDeform J) :=
  Bialgebra.mk' R (TwistDeform J)
    (by exact map_one (counitDeformAlgHom J))
    (by intro x y; exact map_mul (counitDeformAlgHom J) x y)
    (by
      rw [comul_eq_comulDeformAlgHom]
      exact map_one (comulDeformAlgHom J))
    (by
      intro x y
      rw [comul_eq_comulDeformAlgHom, comul_eq_comulDeformAlgHom, comul_eq_comulDeformAlgHom]
      exact map_mul (comulDeformAlgHom J) x y)

end BialgebraStructure

/-! ### 3. Twisted antipode and Hopf algebra structure -/

section HopfAlgebraStructure

variable {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]

private def twistedAntipodeMap (J : TwistCocycle R H) : H →ₗ[R] H :=
  LinearMap.mulRight R J.qElem ∘ₗ (LinearMap.mulLeft R J.qInvElem ∘ₗ antipode R)

private lemma twistedAntipodeMap_apply (J : TwistCocycle R H) (a : H) :
    twistedAntipodeMap J a = J.qInvElem * antipode R a * J.qElem := rfl

/-- Twisted `HopfAlgebraStruct` on `TwistDeform J` with antipode
$S_J(a) = Q_J^{-1} S(a) Q_J$. -/
instance instHopfAlgebraStruct {J : TwistCocycle R H} :
    HopfAlgebraStruct R (TwistDeform J) where
  antipode := (algEquiv J).symm.toLinearMap ∘ₗ
    (LinearMap.mulRight R J.qElem ∘ₗ (LinearMap.mulLeft R J.qInvElem ∘ₗ antipode R)) ∘ₗ
    (algEquiv J).toLinearMap

/-- Twisted antipode on `TwistDeform J`:
$S_J(\mathrm{ofHopf}(a)) = \mathrm{ofHopf}(Q_J^{-1} S(a) Q_J)$. -/
@[simp, grind =] theorem antipode_ofHopf (J : TwistCocycle R H) (a : H) :
    antipode R (ofHopf J a) = ofHopf J (J.qInvElem * antipode R a * J.qElem) := rfl

@[simp, grind =] theorem toHopf_antipode {J : TwistCocycle R H} (x : TwistDeform J) :
    (antipode R x).toHopf = J.qInvElem * antipode R x.toHopf * J.qElem := rfl

private lemma antipode_qElem_sandwich_inv (J : TwistCocycle R H) :
    (LinearMap.mul' R H ∘ₗ
        TensorProduct.map (LinearMap.mulRight R J.qElem ∘ₗ antipode R) LinearMap.id)
      J.val.inv = 1 := by
  have hbi : ∀ z₁ z₂ : H ⊗[R] H,
      twistQMap R H (z₁ * z₂) =
        (LinearMap.mul' R H ∘ₗ
          TensorProduct.map (LinearMap.mulRight R (twistQMap R H z₁) ∘ₗ antipode R) LinearMap.id)
          z₂ := by
    intro z₁ z₂
    refine TensorProduct.inductionOn z₂ (fun c d ↦ ?_)
      fun _ _ h₁ h₂ ↦ by simp only [mul_add, map_add, h₁, h₂]
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mulRight_apply,
      LinearMap.id_apply, LinearMap.mul'_apply]
    refine TensorProduct.inductionOn z₁ (fun a b ↦ ?_)
      fun _ _ h₁ h₂ ↦ by simp only [add_mul, mul_add, map_add, h₁, h₂]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, twistQMap_tmul, antipode_mul_antidistrib,
      mul_assoc]
  have h := hbi J.val.val J.val.inv
  rw [J.val.val_inv, ← J.qElem_def] at h
  have hone : twistQMap R H 1 = 1 := by
    change twistQMap R H (1 ⊗ₜ[R] 1) = 1
    simp
  rw [hone] at h
  exact h.symm

private lemma qInvElem_antipode_sandwich (J : TwistCocycle R H) :
    (LinearMap.mul' R H ∘ₗ
        TensorProduct.map (LinearMap.mulRight R J.qInvElem) (antipode R))
      J.val.val = 1 := by
  have hbi : ∀ z₁ z₂ : H ⊗[R] H,
      twistQInvMap R H (z₁ * z₂) =
        (LinearMap.mul' R H ∘ₗ
          TensorProduct.map (LinearMap.mulRight R (twistQInvMap R H z₂)) (antipode R))
          z₁ := by
    intro z₁ z₂
    refine TensorProduct.inductionOn z₁ (fun a b ↦ ?_)
      fun _ _ h₁ h₂ ↦ by simp only [add_mul, map_add, h₁, h₂]
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mulRight_apply,
      LinearMap.mul'_apply]
    refine TensorProduct.inductionOn z₂ (fun c d ↦ ?_)
      fun _ _ h₁ h₂ ↦ by simp only [mul_add, add_mul, map_add, h₁, h₂]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, twistQInvMap_tmul, antipode_mul_antidistrib,
      mul_assoc]
  have h := hbi J.val.val J.val.inv
  rw [J.val.val_inv, ← J.qInvElem_def] at h
  have hone : twistQInvMap R H 1 = 1 := by
    change twistQInvMap R H (1 ⊗ₜ[R] 1) = 1
    simp
  rw [hone] at h
  exact h.symm

private lemma mul_twistedAntipode_rTensor_comul (J : TwistCocycle R H) (a : H) :
    LinearMap.mul' R H ((twistedAntipodeMap J).rTensor H (twistedComulAlgHom J a)) =
      algebraMap R H (Coalgebra.counit (R := R) a) := by
  let Φ : H ⊗[R] H →ₗ[R] H := LinearMap.mul' R H ∘ₗ (twistedAntipodeMap J).rTensor H
  let S₀ : H ⊗[R] H →ₗ[R] H :=
    LinearMap.mul' R H ∘ₗ
      TensorProduct.map (LinearMap.mulRight R J.qElem ∘ₗ antipode R) LinearMap.id
  have hstep : ∀ u w v : H ⊗[R] H,
      u = J.val.inv →
        Φ (u * w * v) =
          J.qInvElem *
            (LinearMap.mul' R H ∘ₗ
              TensorProduct.map
                (LinearMap.mulRight R (LinearMap.mul' R H ((antipode R).rTensor H w)) ∘ₗ
                  antipode R)
                LinearMap.id) v := by
    intro u w v hu; subst hu
    refine TensorProduct.inductionOn v (fun c d ↦ ?_)
      fun _ _ h₁ h₂ ↦ by simp only [mul_add, map_add, h₁, h₂]
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mulRight_apply,
      LinearMap.id_apply, LinearMap.mul'_apply]
    refine TensorProduct.inductionOn w (fun x y ↦ ?_)
      fun _ _ h₁ h₂ ↦ by simp only [mul_add, add_mul, map_add, h₁, h₂]
    have hu_eval : ∀ z : H ⊗[R] H,
        Φ (z * (x ⊗ₜ[R] y) * (c ⊗ₜ[R] d)) =
          J.qInvElem * antipode R c * antipode R x * S₀ z * y * d :=
      fun z ↦ TensorProduct.inductionOn z
        (fun p q ↦ by
          simp only [Φ, S₀, LinearMap.comp_apply, Algebra.TensorProduct.tmul_mul_tmul,
            LinearMap.rTensor_tmul, twistedAntipodeMap_apply, antipode_mul_antidistrib,
            TensorProduct.map_tmul, LinearMap.mulRight_apply, LinearMap.id_apply,
            LinearMap.mul'_apply, mul_assoc])
        fun _ _ h₁ h₂ ↦ by simp only [add_mul, mul_add, map_add, h₁, h₂]
    rw [hu_eval, antipode_qElem_sandwich_inv J]
    simp only [LinearMap.rTensor_tmul, LinearMap.mul'_apply, mul_one, mul_assoc]
  change Φ (J.val.inv * Coalgebra.comul (R := R) a * J.val.val) = _
  rw [hstep _ _ _ rfl, mul_antipode_rTensor_comul_apply]
  have hsmul : ∀ z : H ⊗[R] H,
      (LinearMap.mul' R H ∘ₗ
        TensorProduct.map
          (LinearMap.mulRight R (algebraMap R H (Coalgebra.counit (R := R) a)) ∘ₗ antipode R)
          LinearMap.id) z =
        Coalgebra.counit (R := R) a • twistQMap R H z :=
    fun z ↦ TensorProduct.inductionOn z
      (fun c d ↦ by
        simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mulRight_apply,
          LinearMap.id_apply, LinearMap.mul'_apply, Algebra.algebraMap_eq_smul_one,
          mul_smul_comm, mul_one, smul_mul_assoc, twistQMap_tmul])
      fun _ _ h₁ h₂ ↦ by simp only [map_add, smul_add, h₁, h₂]
  rw [hsmul, ← J.qElem_def, mul_smul_comm, J.qInvElem_mul_qElem, Algebra.algebraMap_eq_smul_one]

private lemma mul_twistedAntipode_lTensor_comul (J : TwistCocycle R H) (a : H) :
    LinearMap.mul' R H ((twistedAntipodeMap J).lTensor H (twistedComulAlgHom J a)) =
      algebraMap R H (Coalgebra.counit (R := R) a) := by
  let Φ : H ⊗[R] H →ₗ[R] H := LinearMap.mul' R H ∘ₗ (twistedAntipodeMap J).lTensor H
  let S₁ : H ⊗[R] H →ₗ[R] H :=
    LinearMap.mul' R H ∘ₗ TensorProduct.map (LinearMap.mulRight R J.qInvElem) (antipode R)
  have hstep : ∀ u w v : H ⊗[R] H,
      v = J.val.val →
        Φ (u * w * v) =
          (LinearMap.mul' R H ∘ₗ
            TensorProduct.map
              (LinearMap.mulRight R (LinearMap.mul' R H ((antipode R).lTensor H w)))
              (antipode R)) u * J.qElem := by
    intro u w v hv; subst hv
    refine TensorProduct.inductionOn u (fun p q ↦ ?_)
      fun _ _ h₁ h₂ ↦ by simp only [add_mul, map_add, h₁, h₂]
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mulRight_apply,
      LinearMap.mul'_apply]
    refine TensorProduct.inductionOn w (fun x y ↦ ?_)
      fun _ _ h₁ h₂ ↦ by simp only [mul_add, add_mul, map_add, h₁, h₂]
    have hv_eval : ∀ z : H ⊗[R] H,
        Φ ((p ⊗ₜ[R] q) * (x ⊗ₜ[R] y) * z) =
          p * x * S₁ z * antipode R y * antipode R q * J.qElem :=
      fun z ↦ TensorProduct.inductionOn z
        (fun c d ↦ by
          simp only [Φ, S₁, LinearMap.comp_apply, Algebra.TensorProduct.tmul_mul_tmul,
            LinearMap.lTensor_tmul, twistedAntipodeMap_apply, antipode_mul_antidistrib,
            TensorProduct.map_tmul, LinearMap.mulRight_apply, LinearMap.mul'_apply, mul_assoc])
        fun _ _ h₁ h₂ ↦ by simp only [mul_add, add_mul, map_add, h₁, h₂]
    rw [hv_eval, qInvElem_antipode_sandwich J]
    simp only [LinearMap.lTensor_tmul, LinearMap.mul'_apply, mul_one, mul_assoc]
  change Φ (J.val.inv * Coalgebra.comul (R := R) a * J.val.val) = _
  rw [hstep _ _ _ rfl, mul_antipode_lTensor_comul_apply]
  have hsmul : ∀ z : H ⊗[R] H,
      (LinearMap.mul' R H ∘ₗ
        TensorProduct.map
          (LinearMap.mulRight R (algebraMap R H (Coalgebra.counit (R := R) a)))
          (antipode R)) z =
        Coalgebra.counit (R := R) a • twistQInvMap R H z :=
    fun z ↦ TensorProduct.inductionOn z
      (fun p q ↦ by
        simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mulRight_apply,
          LinearMap.mul'_apply, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
          smul_mul_assoc, twistQInvMap_tmul])
      fun _ _ h₁ h₂ ↦ by simp only [map_add, smul_add, h₁, h₂]
  rw [hsmul, ← J.qInvElem_def, smul_mul_assoc, J.qInvElem_mul_qElem,
    Algebra.algebraMap_eq_smul_one]

/-- `HopfAlgebra R` structure on `TwistDeform J` with twisted antipode
$S_J(a) = Q_J^{-1} S(a) Q_J$. -/
instance instHopfAlgebra {J : TwistCocycle R H} : HopfAlgebra R (TwistDeform J) where
  __ := instHopfAlgebraStruct
  mul_antipode_rTensor_comul := by
    refine LinearMap.ext fun x ↦ TwistDeform.ext ?_
    let g : H →ₗ[R] TwistDeform J := (algEquiv J).symm.toLinearMap
    have hcomul : Coalgebra.comul (R := R) x =
        TensorProduct.map g g (twistedComulAlgHom J x.toHopf) := rfl
    have hg : ∀ z : H ⊗[R] H,
        (LinearMap.mul' R (TwistDeform J)
            ((antipode R).rTensor (TwistDeform J) (TensorProduct.map g g z))).toHopf =
          LinearMap.mul' R H ((twistedAntipodeMap J).rTensor H z) :=
      fun z ↦ TensorProduct.inductionOn z
        (fun a b ↦ by simp [g, twistedAntipodeMap_apply])
        fun _ _ h₁ h₂ ↦ by simp only [map_add, toHopf_add, h₁, h₂]
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply, toHopf_algebraMap, counit_eq,
      hcomul, hg, mul_twistedAntipode_rTensor_comul]
  mul_antipode_lTensor_comul := by
    refine LinearMap.ext fun x ↦ TwistDeform.ext ?_
    let g : H →ₗ[R] TwistDeform J := (algEquiv J).symm.toLinearMap
    have hcomul : Coalgebra.comul (R := R) x =
        TensorProduct.map g g (twistedComulAlgHom J x.toHopf) := rfl
    have hg : ∀ z : H ⊗[R] H,
        (LinearMap.mul' R (TwistDeform J)
            ((antipode R).lTensor (TwistDeform J) (TensorProduct.map g g z))).toHopf =
          LinearMap.mul' R H ((twistedAntipodeMap J).lTensor H z) :=
      fun z ↦ TensorProduct.inductionOn z
        (fun a b ↦ by simp [g, twistedAntipodeMap_apply])
        fun _ _ h₁ h₂ ↦ by simp only [map_add, toHopf_add, h₁, h₂]
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply, toHopf_algebraMap, counit_eq,
      hcomul, hg, mul_twistedAntipode_lTensor_comul]

end HopfAlgebraStructure

/-! ### 4. Trivial-twist and inverse-twist bialgebra equivalences -/

section TrivialEquiv

variable (R H : Type*) [CommSemiring R] [Semiring H] [Bialgebra R H]

/-- Twisting an $R$-bialgebra $H$ by `TwistCocycle.trivial R H` ($1 \otimes 1$) yields an
$R$-bialgebra canonically isomorphic to $H$. -/
def trivialBialgEquiv : TwistDeform (TwistCocycle.trivial R H) ≃ₐc[R] H :=
  BialgEquiv.ofAlgEquiv (algEquiv (TwistCocycle.trivial R H))
    (AlgHom.ext fun _ ↦ rfl)
    (AlgHom.ext fun x ↦ by
      let e := algEquiv (TwistCocycle.trivial R H)
      have he : ∀ z : TwistDeform (TwistCocycle.trivial R H) ⊗[R]
          TwistDeform (TwistCocycle.trivial R H),
          Algebra.TensorProduct.map e.toAlgHom e.toAlgHom z =
            TensorProduct.map e.toLinearMap e.toLinearMap z :=
        fun z ↦ TensorProduct.inductionOn z (fun _ _ ↦ by simp [e])
          fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
      change Algebra.TensorProduct.map e.toAlgHom e.toAlgHom (Coalgebra.comul (R := R) x) =
        Coalgebra.comul (R := R) x.toHopf
      rw [he, map_algEquiv_comul]
      change (1 : H ⊗[R] H) * Coalgebra.comul (R := R) x.toHopf * 1 = _
      rw [one_mul, mul_one])

variable {R H}

@[simp, grind =] theorem trivialBialgEquiv_apply
    (x : TwistDeform (TwistCocycle.trivial R H)) :
    trivialBialgEquiv R H x = x.toHopf := rfl

@[simp, grind =] theorem trivialBialgEquiv_symm_apply (a : H) :
    (trivialBialgEquiv R H).symm a = ofHopf (TwistCocycle.trivial R H) a := rfl

end TrivialEquiv

end TwistDeform

namespace TwistCocycle

section InverseTwist

variable {R H : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]

/-- Transporting $J^{-1} \in (H \otimes_R H)^\times$ across `TwistDeform.algEquiv J`
yields a normalized Drinfeld twist on $H^J$ whose deformation untwists $H^J$ back to $H$. -/
def invTwist (J : TwistCocycle R H) : TwistCocycle R (TwistDeform J) :=
  let e : TwistDeform J ≃ₐ[R] H := TwistDeform.algEquiv J
  let e₂ : TwistDeform J ⊗[R] TwistDeform J ≃ₐ[R] H ⊗[R] H :=
    Algebra.TensorProduct.congr e e
  { val := Units.map e₂.symm.toAlgHom.toMonoidHom J.val⁻¹
    isDrinfeldTwist :=
      { counit_left := by
          apply e.injective
          have he : ∀ z : H ⊗[R] H,
              e ((TensorProduct.lid R (TwistDeform J)).toLinearMap
                (TensorProduct.map (Coalgebra.counit (R := R)) LinearMap.id (e₂.symm z))) =
              (TensorProduct.lid R H).toLinearMap
                (TensorProduct.map (Coalgebra.counit (R := R)) LinearMap.id z) :=
            fun z ↦ TensorProduct.inductionOn z (fun a b ↦ by simp [e, e₂])
              fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
          change e ((TensorProduct.lid R (TwistDeform J)).toLinearMap
            (TensorProduct.map (Coalgebra.counit (R := R)) LinearMap.id (e₂.symm J.val.inv))) =
            e 1
          rw [he, J.counit_left_inv, map_one]
        counit_right := by
          apply e.injective
          have he : ∀ z : H ⊗[R] H,
              e ((TensorProduct.rid R (TwistDeform J)).toLinearMap
                (TensorProduct.map LinearMap.id (Coalgebra.counit (R := R)) (e₂.symm z))) =
              (TensorProduct.rid R H).toLinearMap
                (TensorProduct.map LinearMap.id (Coalgebra.counit (R := R)) z) :=
            fun z ↦ TensorProduct.inductionOn z (fun a b ↦ by simp [e, e₂])
              fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
          change e ((TensorProduct.rid R (TwistDeform J)).toLinearMap
            (TensorProduct.map LinearMap.id (Coalgebra.counit (R := R)) (e₂.symm J.val.inv))) =
            e 1
          rw [he, J.counit_right_inv, map_one]
        cocycle := by
          let e₃ : TwistDeform J ⊗[R]
              (TwistDeform J ⊗[R] TwistDeform J) ≃ₐ[R] H ⊗[R] (H ⊗[R] H) :=
            Algebra.TensorProduct.congr e e₂
          let e₃' : (TwistDeform J ⊗[R] TwistDeform J) ⊗[R]
              TwistDeform J ≃ₐ[R] (H ⊗[R] H) ⊗[R] H :=
            Algebra.TensorProduct.congr e₂ e
          apply e₃.injective
          have he₂_map : ∀ w : TwistDeform J ⊗[R] TwistDeform J,
              e₂ w = TensorProduct.map e.toLinearMap e.toLinearMap w :=
            fun w ↦ TensorProduct.inductionOn w (fun _ _ ↦ by simp [e₂, e])
              fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
          have hassoc : ∀ w : (TwistDeform J ⊗[R] TwistDeform J) ⊗[R]
              TwistDeform J,
              e₃ (Algebra.TensorProduct.assoc R R R _ _ _ w) =
                Algebra.TensorProduct.assoc R R R H H H (e₃' w) :=
            fun w ↦ TensorProduct.inductionOn w
              (fun uv r ↦ TensorProduct.inductionOn uv (fun _ _ ↦ by simp [e₃, e₃', e₂, e])
                fun _ _ h₁ h₂ ↦ by simp only [add_tmul, map_add, h₁, h₂])
              fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
          have hrT : ∀ z : H ⊗[R] H,
              e₃' ((Coalgebra.comul (R := R)).rTensor (TwistDeform J) (e₂.symm z)) =
                (J.val.inv ⊗ₜ[R] (1 : H)) * (Coalgebra.comul (R := R)).rTensor H z *
                  (J.val.val ⊗ₜ[R] (1 : H)) :=
            fun z ↦ TensorProduct.inductionOn z
              (fun a b ↦ by
                have hsymm : e₂.symm (a ⊗ₜ[R] b) =
                    TwistDeform.ofHopf J a ⊗ₜ[R] TwistDeform.ofHopf J b := by
                  simp [e₂, e]
                have hmap : e₂ (Coalgebra.comul (R := R) (TwistDeform.ofHopf J a)) =
                    J.val.inv * Coalgebra.comul (R := R) a * J.val.val := by
                  rw [he₂_map, TwistDeform.map_algEquiv_comul]; rfl
                rw [hsymm, LinearMap.rTensor_tmul]
                have he₃' : e₃' (Coalgebra.comul (R := R) (TwistDeform.ofHopf J a) ⊗ₜ[R]
                    TwistDeform.ofHopf J b) =
                    e₂ (Coalgebra.comul (R := R) (TwistDeform.ofHopf J a)) ⊗ₜ[R] b := by
                  simp [e₃', e]
                rw [he₃', hmap]
                simp only [LinearMap.rTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul,
                  one_mul, mul_one])
              fun _ _ h₁ h₂ ↦ by simp only [map_add, mul_add, add_mul, h₁, h₂]
          have hlT : ∀ z : H ⊗[R] H,
              e₃ ((Coalgebra.comul (R := R)).lTensor (TwistDeform J) (e₂.symm z)) =
                ((1 : H) ⊗ₜ[R] J.val.inv) * (Coalgebra.comul (R := R)).lTensor H z *
                  ((1 : H) ⊗ₜ[R] J.val.val) :=
            fun z ↦ TensorProduct.inductionOn z
              (fun a b ↦ by
                have hsymm : e₂.symm (a ⊗ₜ[R] b) =
                    TwistDeform.ofHopf J a ⊗ₜ[R] TwistDeform.ofHopf J b := by
                  simp [e₂, e]
                have hmap : e₂ (Coalgebra.comul (R := R) (TwistDeform.ofHopf J b)) =
                    J.val.inv * Coalgebra.comul (R := R) b * J.val.val := by
                  rw [he₂_map, TwistDeform.map_algEquiv_comul]; rfl
                rw [hsymm, LinearMap.lTensor_tmul]
                have he₃ : e₃ (TwistDeform.ofHopf J a ⊗ₜ[R]
                    Coalgebra.comul (R := R) (TwistDeform.ofHopf J b)) =
                    a ⊗ₜ[R] e₂ (Coalgebra.comul (R := R) (TwistDeform.ofHopf J b)) := by
                  simp [e₃, e]
                rw [he₃, hmap]
                simp only [LinearMap.lTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul,
                  one_mul, mul_one])
              fun _ _ h₁ h₂ ↦ by simp only [map_add, mul_add, add_mul, h₁, h₂]
          have he₃'_tmul : e₃' (e₂.symm J.val.inv ⊗ₜ[R] (1 : TwistDeform J)) =
              J.val.inv ⊗ₜ[R] (1 : H) := by
            simp [e₃', e]
          have he₃_tmul : e₃ ((1 : TwistDeform J) ⊗ₜ[R] e₂.symm J.val.inv) =
              (1 : H) ⊗ₜ[R] J.val.inv := by
            simp [e₃, e]
          change e₃ (Algebra.TensorProduct.assoc R R R _ _ _
              ((Coalgebra.comul (R := R)).rTensor _ (e₂.symm J.val.inv) *
                (e₂.symm J.val.inv ⊗ₜ[R] 1))) =
            e₃ ((Coalgebra.comul (R := R)).lTensor _ (e₂.symm J.val.inv) *
              (1 ⊗ₜ[R] e₂.symm J.val.inv))
          rw [hassoc, map_mul e₃', map_mul e₃, hrT, hlT, he₃'_tmul, he₃_tmul]
          have hcL : (J.val.val ⊗ₜ[R] (1 : H)) * (J.val.inv ⊗ₜ[R] (1 : H)) = 1 := by
            rw [Algebra.TensorProduct.tmul_mul_tmul, J.val.val_inv, mul_one,
              ← Algebra.TensorProduct.one_def]
          have hcR : ((1 : H) ⊗ₜ[R] J.val.val) * ((1 : H) ⊗ₜ[R] J.val.inv) = 1 := by
            rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, J.val.val_inv,
              ← Algebra.TensorProduct.one_def]
          rw [mul_assoc ((J.val.inv ⊗ₜ[R] (1 : H)) * _), hcL, mul_one,
            mul_assoc (((1 : H) ⊗ₜ[R] J.val.inv) * _), hcR, mul_one, J.cocycle_inv] } }

@[simp, grind =] theorem val_invTwist (J : TwistCocycle R H) :
    J.invTwist.val.val =
      (Algebra.TensorProduct.congr (TwistDeform.algEquiv J)
        (TwistDeform.algEquiv J)).symm J.val.inv := rfl

@[grind =] theorem inv_invTwist (J : TwistCocycle R H) :
    J.invTwist.val.inv =
      (Algebra.TensorProduct.congr (TwistDeform.algEquiv J)
        (TwistDeform.algEquiv J)).symm J.val.val := rfl

end InverseTwist

end TwistCocycle

namespace TwistDeform

section InvTwistEquiv

variable {R H : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]

/-- Twisting $H^J$ by `J.invTwist` recovers the original $R$-bialgebra $H$ via a canonical
$R$-bialgebra isomorphism. -/
def invTwistBialgEquiv (J : TwistCocycle R H) : TwistDeform J.invTwist ≃ₐc[R] H :=
  BialgEquiv.ofAlgEquiv ((algEquiv J.invTwist).trans (algEquiv J))
    (AlgHom.ext fun _ ↦ rfl)
    (AlgHom.ext fun x ↦ by
      let eTotal := (algEquiv J.invTwist).trans (algEquiv J)
      let e₂ : TwistDeform J ⊗[R] TwistDeform J ≃ₐ[R] H ⊗[R] H :=
        Algebra.TensorProduct.congr (algEquiv J) (algEquiv J)
      have heTotal : ∀ z : TwistDeform J.invTwist ⊗[R] TwistDeform J.invTwist,
          Algebra.TensorProduct.map eTotal.toAlgHom eTotal.toAlgHom z =
            e₂ (TensorProduct.map (algEquiv J.invTwist).toLinearMap
              (algEquiv J.invTwist).toLinearMap z) :=
        fun z ↦ TensorProduct.inductionOn z (fun _ _ ↦ by simp [eTotal, e₂])
          fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
      have he₂ : ∀ w : TwistDeform J ⊗[R] TwistDeform J,
          e₂ w = TensorProduct.map (algEquiv J).toLinearMap (algEquiv J).toLinearMap w :=
        fun w ↦ TensorProduct.inductionOn w (fun _ _ ↦ by simp [e₂])
          fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
      change Algebra.TensorProduct.map eTotal.toAlgHom eTotal.toAlgHom
          (Coalgebra.comul (R := R) x) = Coalgebra.comul (R := R) x.toHopf.toHopf
      rw [heTotal, map_algEquiv_comul, map_mul, map_mul, TwistCocycle.inv_invTwist,
        TwistCocycle.val_invTwist, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply,
        he₂, map_algEquiv_comul]
      calc J.val.val * (J.val.inv * Coalgebra.comul (R := R) x.toHopf.toHopf * J.val.val) *
              J.val.inv
          = (J.val.val * J.val.inv) * Coalgebra.comul (R := R) x.toHopf.toHopf *
              (J.val.val * J.val.inv) := by simp only [mul_assoc]
        _ = Coalgebra.comul (R := R) x.toHopf.toHopf := by
          rw [J.val.val_inv, one_mul, mul_one])

@[simp, grind =] theorem invTwistBialgEquiv_apply (J : TwistCocycle R H)
    (x : TwistDeform J.invTwist) :
    invTwistBialgEquiv J x = x.toHopf.toHopf := rfl

@[simp, grind =] theorem invTwistBialgEquiv_symm_apply (J : TwistCocycle R H) (a : H) :
    (invTwistBialgEquiv J).symm a = ofHopf J.invTwist (ofHopf J a) := rfl

end InvTwistEquiv

/-! ### 5. Invariance of integrals, unimodularity, and the modular character -/

section IntegralsAndUnimodularity

variable {R H : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]

/-- Left integrals are preserved under Drinfeld twisting because multiplication, scalar
multiplication, and the counit are unchanged. -/
@[simp, grind =] theorem ofHopf_mem_leftIntegral_iff (J : TwistCocycle R H) (t : H) :
    ofHopf J t ∈ TauCeti.leftIntegral R (TwistDeform J) ↔ t ∈ TauCeti.leftIntegral R H := by
  simp only [TauCeti.mem_leftIntegral_iff]
  exact ⟨fun ht h ↦ by simpa using congrArg toHopf (ht (ofHopf J h)),
    fun ht x ↦ TwistDeform.ext (by simpa using ht x.toHopf)⟩

/-- Right integrals are preserved under Drinfeld twisting. -/
@[simp, grind =] theorem ofHopf_mem_rightIntegral_iff (J : TwistCocycle R H) (t : H) :
    ofHopf J t ∈ TauCeti.rightIntegral R (TwistDeform J) ↔
      t ∈ TauCeti.rightIntegral R H := by
  simp only [TauCeti.mem_rightIntegral_iff]
  exact ⟨fun ht h ↦ by simpa using congrArg toHopf (ht (ofHopf J h)),
    fun ht x ↦ TwistDeform.ext (by simpa using ht x.toHopf)⟩

@[simp, grind =] theorem toHopf_mem_leftIntegral_iff {J : TwistCocycle R H}
    (x : TwistDeform J) :
    x.toHopf ∈ TauCeti.leftIntegral R H ↔
      x ∈ TauCeti.leftIntegral R (TwistDeform J) :=
  (ofHopf_mem_leftIntegral_iff J x.toHopf).symm

@[simp, grind =] theorem toHopf_mem_rightIntegral_iff {J : TwistCocycle R H}
    (x : TwistDeform J) :
    x.toHopf ∈ TauCeti.rightIntegral R H ↔
      x ∈ TauCeti.rightIntegral R (TwistDeform J) :=
  (ofHopf_mem_rightIntegral_iff J x.toHopf).symm

/-- Canonical $R$-linear equivalence between the left integral submodules of $H^J$ and $H$. -/
def leftIntegralEquiv (J : TwistCocycle R H) :
    TauCeti.leftIntegral R (TwistDeform J) ≃ₗ[R] TauCeti.leftIntegral R H where
  toFun x := ⟨x.val.toHopf, (toHopf_mem_leftIntegral_iff x.val).mpr x.property⟩
  invFun t := ⟨ofHopf J t.val, (ofHopf_mem_leftIntegral_iff J t.val).mpr t.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := Subtype.ext rfl

/-- Canonical $R$-linear equivalence between the right integral submodules of $H^J$ and $H$. -/
def rightIntegralEquiv (J : TwistCocycle R H) :
    TauCeti.rightIntegral R (TwistDeform J) ≃ₗ[R] TauCeti.rightIntegral R H where
  toFun x := ⟨x.val.toHopf, (toHopf_mem_rightIntegral_iff x.val).mpr x.property⟩
  invFun t := ⟨ofHopf J t.val, (ofHopf_mem_rightIntegral_iff J t.val).mpr t.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := Subtype.ext rfl

/-- Unimodularity is invariant under Drinfeld twisting. -/
@[grind =] theorem isUnimodular_drinfeldTwistDeform_iff (J : TwistCocycle R H) :
    TauCeti.IsUnimodular R (TwistDeform J) ↔ TauCeti.IsUnimodular R H := by
  rw [TauCeti.isUnimodular_iff, TauCeti.isUnimodular_iff]
  refine ⟨fun h ↦ Submodule.ext fun t ↦ ?_, fun h ↦ Submodule.ext fun x ↦ ?_⟩
  · rw [← ofHopf_mem_leftIntegral_iff J, ← ofHopf_mem_rightIntegral_iff J, h]
  · rw [← ofHopf_toHopf x, ofHopf_mem_leftIntegral_iff J, ofHopf_mem_rightIntegral_iff J, h]

/-- Twisting a unimodular $R$-bialgebra yields a unimodular $R$-bialgebra. -/
theorem isUnimodular_drinfeldTwistDeform (hH : TauCeti.IsUnimodular R H) (J : TwistCocycle R H) :
    TauCeti.IsUnimodular R (TwistDeform J) :=
  (isUnimodular_drinfeldTwistDeform_iff J).mpr hH

end IntegralsAndUnimodularity

section ModularCharInvariance

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- The distinguished modular character of a finite-dimensional Hopf algebra over a field is
invariant under Drinfeld twisting. -/
@[grind =] theorem modularChar_ofHopf (J : TwistCocycle k H) (h : H) :
    modularChar k (TwistDeform J) (ofHopf J h) = modularChar k H h := by
  let β : TwistDeform J →ₐ[k] k := (modularChar k H).comp (algEquiv J).toAlgHom
  have hβ : β = modularChar k (TwistDeform J) :=
    eq_modularChar_of_mul_eq_smul fun x hx y ↦ TwistDeform.ext <|
      mul_eq_modularChar_smul ((toHopf_mem_leftIntegral_iff x).mpr hx) y.toHopf
  exact (AlgHom.congr_fun hβ (ofHopf J h)).symm

@[simp, grind =] theorem modularChar_eq (J : TwistCocycle k H) (x : TwistDeform J) :
    modularChar k (TwistDeform J) x = modularChar k H x.toHopf :=
  modularChar_ofHopf J x.toHopf

end ModularCharInvariance

end TwistDeform

end HopfAlgebra

end

/-! ### 6. Non-trivial involutive Drinfeld twist on $\mathbb{Q}[V_4]$ -/

public section

open Coalgebra TensorProduct

namespace HopfAlgebra

section KleinFourWitness

private abbrev V4Group := Multiplicative (ZMod 2 × ZMod 2)

private abbrev V4Hopf := MonoidAlgebra ℚ V4Group

private noncomputable def v4GenA : V4Hopf := MonoidAlgebra.single (Multiplicative.ofAdd (1, 0)) 1

private noncomputable def v4GenB : V4Hopf := MonoidAlgebra.single (Multiplicative.ofAdd (0, 1)) 1

private noncomputable def v4IdempP : V4Hopf := (2⁻¹ : ℚ) • (1 - v4GenA)

private noncomputable def v4IdempQ : V4Hopf := (2⁻¹ : ℚ) • (1 - v4GenB)

private lemma v4GenA_sq : v4GenA * v4GenA = 1 := by
  rw [v4GenA, MonoidAlgebra.single_mul_single, ← ofAdd_add]
  have h0 : ((1, 0) + (1, 0) : ZMod 2 × ZMod 2) = 0 := by decide
  rw [h0, ofAdd_zero, mul_one, MonoidAlgebra.one_def]

private lemma v4GenB_sq : v4GenB * v4GenB = 1 := by
  rw [v4GenB, MonoidAlgebra.single_mul_single, ← ofAdd_add]
  have h0 : ((0, 1) + (0, 1) : ZMod 2 × ZMod 2) = 0 := by decide
  rw [h0, ofAdd_zero, mul_one, MonoidAlgebra.one_def]

private lemma v4IdempP_mul_self : v4IdempP * v4IdempP = v4IdempP := by
  dsimp only [v4IdempP]
  rw [Algebra.smul_def]
  have hsq : v4GenA ^ 2 = 1 := by rw [sq, v4GenA_sq]
  have h2 : algebraMap ℚ V4Hopf (2⁻¹ : ℚ) * algebraMap ℚ V4Hopf (2⁻¹ : ℚ) * 2 =
      algebraMap ℚ V4Hopf (2⁻¹ : ℚ) := by
    rw [← map_mul, ← map_ofNat (algebraMap ℚ V4Hopf) 2, ← map_mul]
    norm_num
  linear_combination (algebraMap ℚ V4Hopf (2⁻¹ : ℚ)) ^ 2 * hsq + (1 - v4GenA) * h2

private lemma v4IdempQ_mul_self : v4IdempQ * v4IdempQ = v4IdempQ := by
  dsimp only [v4IdempQ]
  rw [Algebra.smul_def]
  have hsq : v4GenB ^ 2 = 1 := by rw [sq, v4GenB_sq]
  have h2 : algebraMap ℚ V4Hopf (2⁻¹ : ℚ) * algebraMap ℚ V4Hopf (2⁻¹ : ℚ) * 2 =
      algebraMap ℚ V4Hopf (2⁻¹ : ℚ) := by
    rw [← map_mul, ← map_ofNat (algebraMap ℚ V4Hopf) 2, ← map_mul]
    norm_num
  linear_combination (algebraMap ℚ V4Hopf (2⁻¹ : ℚ)) ^ 2 * hsq + (1 - v4GenB) * h2

private lemma counit_v4IdempP : Coalgebra.counit (R := ℚ) v4IdempP = 0 := by
  simp [v4IdempP, v4GenA]

private lemma counit_v4IdempQ : Coalgebra.counit (R := ℚ) v4IdempQ = 0 := by
  simp [v4IdempQ, v4GenB]

private lemma comul_v4IdempP :
    Coalgebra.comul (R := ℚ) v4IdempP =
      v4IdempP ⊗ₜ[ℚ] (1 : V4Hopf) + (1 : V4Hopf) ⊗ₜ[ℚ] v4IdempP -
        (2 : ℚ) • (v4IdempP ⊗ₜ[ℚ] v4IdempP) := by
  dsimp only [v4IdempP]
  rw [map_smul, map_sub, Bialgebra.comul_one, v4GenA, MonoidAlgebra.comul_single,
    CommSemiring.comul_apply, Algebra.TensorProduct.one_def, TensorProduct.map_tmul,
    MonoidAlgebra.lsingle_apply]
  simp only [smul_sub, sub_tmul, tmul_sub, smul_tmul', tmul_smul, smul_smul]
  have hq : (2 : ℚ) * (2⁻¹ * 2⁻¹) = 2⁻¹ := by norm_num
  rw [hq]
  abel

private lemma comul_v4IdempQ :
    Coalgebra.comul (R := ℚ) v4IdempQ =
      v4IdempQ ⊗ₜ[ℚ] (1 : V4Hopf) + (1 : V4Hopf) ⊗ₜ[ℚ] v4IdempQ -
        (2 : ℚ) • (v4IdempQ ⊗ₜ[ℚ] v4IdempQ) := by
  dsimp only [v4IdempQ]
  rw [map_smul, map_sub, Bialgebra.comul_one, v4GenB, MonoidAlgebra.comul_single,
    CommSemiring.comul_apply, Algebra.TensorProduct.one_def, TensorProduct.map_tmul,
    MonoidAlgebra.lsingle_apply]
  simp only [smul_sub, sub_tmul, tmul_sub, smul_tmul', tmul_smul, smul_smul]
  have hq : (2 : ℚ) * (2⁻¹ * 2⁻¹) = 2⁻¹ := by norm_num
  rw [hq]
  abel

private noncomputable def v4TwistElem : V4Hopf ⊗[ℚ] V4Hopf :=
  1 - (2 : ℚ) • (v4IdempP ⊗ₜ[ℚ] v4IdempQ)

private lemma v4TwistElem_mul_self : v4TwistElem * v4TwistElem = 1 := by
  dsimp only [v4TwistElem]
  have hpq : (v4IdempP ⊗ₜ[ℚ] v4IdempQ) ^ 2 = v4IdempP ⊗ₜ[ℚ] v4IdempQ := by
    rw [sq, Algebra.TensorProduct.tmul_mul_tmul, v4IdempP_mul_self, v4IdempQ_mul_self]
  rw [two_smul]
  linear_combination 4 * hpq

/-- Explicit involutive normalized Drinfeld twist $J = 1 \otimes 1 - 2 p \otimes q$ on the
rational Klein four-group Hopf algebra $\mathbb{Q}[\mathbb{Z}/2\mathbb{Z} \times
\mathbb{Z}/2\mathbb{Z}]$, where $p = \frac{1}{2}(1 - a)$ and $q = \frac{1}{2}(1 - b)$. -/
noncomputable def kleinFourDrinfeldTwist :
    TwistCocycle ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2 × ZMod 2))) where
  val := ⟨v4TwistElem, v4TwistElem, v4TwistElem_mul_self, v4TwistElem_mul_self⟩
  isDrinfeldTwist :=
    { counit_left := by
        change (TensorProduct.lid ℚ V4Hopf).toLinearMap
          (TensorProduct.map (Coalgebra.counit (R := ℚ)) LinearMap.id v4TwistElem) = 1
        dsimp only [v4TwistElem]
        rw [Algebra.TensorProduct.one_def, map_sub, map_smul, TensorProduct.map_tmul,
          TensorProduct.map_tmul, counit_v4IdempP, Bialgebra.counit_one, zero_tmul, smul_zero,
          sub_zero, LinearMap.id_apply, LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul,
              one_smul]
      counit_right := by
        change (TensorProduct.rid ℚ V4Hopf).toLinearMap
          (TensorProduct.map LinearMap.id (Coalgebra.counit (R := ℚ)) v4TwistElem) = 1
        dsimp only [v4TwistElem]
        rw [Algebra.TensorProduct.one_def, map_sub, map_smul, TensorProduct.map_tmul,
          TensorProduct.map_tmul, counit_v4IdempQ, Bialgebra.counit_one, tmul_zero, smul_zero,
          sub_zero, LinearMap.id_apply, LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul,
              one_smul]
      cocycle := by
        change Algebra.TensorProduct.assoc ℚ ℚ ℚ V4Hopf V4Hopf V4Hopf
            ((Coalgebra.comul (R := ℚ)).rTensor V4Hopf v4TwistElem *
              (v4TwistElem ⊗ₜ[ℚ] (1 : V4Hopf))) =
          (Coalgebra.comul (R := ℚ)).lTensor V4Hopf v4TwistElem *
            ((1 : V4Hopf) ⊗ₜ[ℚ] v4TwistElem)
        let p1 : V4Hopf ⊗[ℚ] (V4Hopf ⊗[ℚ] V4Hopf) := v4IdempP ⊗ₜ[ℚ] (1 ⊗ₜ[ℚ] 1)
        let p2 : V4Hopf ⊗[ℚ] (V4Hopf ⊗[ℚ] V4Hopf) := 1 ⊗ₜ[ℚ] (v4IdempP ⊗ₜ[ℚ] 1)
        let q2 : V4Hopf ⊗[ℚ] (V4Hopf ⊗[ℚ] V4Hopf) := 1 ⊗ₜ[ℚ] (v4IdempQ ⊗ₜ[ℚ] 1)
        let q3 : V4Hopf ⊗[ℚ] (V4Hopf ⊗[ℚ] V4Hopf) := 1 ⊗ₜ[ℚ] (1 ⊗ₜ[ℚ] v4IdempQ)
        have hp1 : p1 ^ 2 = p1 := by
          rw [sq]
          simp only [p1, Algebra.TensorProduct.tmul_mul_tmul, v4IdempP_mul_self, mul_one]
        have hq3 : q3 ^ 2 = q3 := by
          rw [sq]
          simp only [q3, Algebra.TensorProduct.tmul_mul_tmul, v4IdempQ_mul_self, mul_one]
        have hL1 : Algebra.TensorProduct.assoc ℚ ℚ ℚ V4Hopf V4Hopf V4Hopf
            ((Coalgebra.comul (R := ℚ)).rTensor V4Hopf v4TwistElem) =
            1 - 2 * (p1 + p2 - 2 * (p1 * p2)) * q3 := by
          dsimp only [v4TwistElem]
          rw [Algebra.TensorProduct.one_def, map_sub, map_smul, LinearMap.rTensor_tmul,
            LinearMap.rTensor_tmul, Bialgebra.comul_one, comul_v4IdempP,
            Algebra.TensorProduct.one_def, map_sub, map_smul]
          simp only [add_tmul, sub_tmul, smul_tmul', map_add, map_sub,
            Algebra.TensorProduct.assoc_tmul]
          have hp12 : p1 * p2 = v4IdempP ⊗ₜ[ℚ] (v4IdempP ⊗ₜ[ℚ] 1) := by
            simp only [p1, p2, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          have hp1q3 : p1 * q3 = v4IdempP ⊗ₜ[ℚ] (1 ⊗ₜ[ℚ] v4IdempQ) := by
            simp only [p1, q3, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          have hp2q3 : p2 * q3 = 1 ⊗ₜ[ℚ] (v4IdempP ⊗ₜ[ℚ] v4IdempQ) := by
            simp only [p2, q3, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          have hp12q3 : p1 * p2 * q3 = v4IdempP ⊗ₜ[ℚ] (v4IdempP ⊗ₜ[ℚ] v4IdempQ) := by
            rw [hp12]
            simp only [q3, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          have h1 : (1 : V4Hopf) ⊗ₜ[ℚ] ((1 : V4Hopf) ⊗ₜ[ℚ] (1 : V4Hopf)) = 1 := by
            rw [← Algebra.TensorProduct.one_def, ← Algebra.TensorProduct.one_def]
          rw [← smul_tmul', h1, ← hp1q3, ← hp2q3, ← hp12q3]
          simp only [two_smul]
          ring
        have hL2 : Algebra.TensorProduct.assoc ℚ ℚ ℚ V4Hopf V4Hopf V4Hopf
            (v4TwistElem ⊗ₜ[ℚ] (1 : V4Hopf)) = 1 - 2 * (p1 * q2) := by
          dsimp only [v4TwistElem]
          rw [Algebra.TensorProduct.one_def, sub_tmul, ← smul_tmul', map_sub, map_smul,
            Algebra.TensorProduct.assoc_tmul, Algebra.TensorProduct.assoc_tmul]
          have hp1q2 : p1 * q2 = v4IdempP ⊗ₜ[ℚ] (v4IdempQ ⊗ₜ[ℚ] 1) := by
            simp only [p1, q2, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          have h1 : (1 : V4Hopf) ⊗ₜ[ℚ] ((1 : V4Hopf) ⊗ₜ[ℚ] (1 : V4Hopf)) = 1 := by
            rw [← Algebra.TensorProduct.one_def, ← Algebra.TensorProduct.one_def]
          rw [h1, ← hp1q2, two_smul]
          ring
        have hR1 : (Coalgebra.comul (R := ℚ)).lTensor V4Hopf v4TwistElem =
            1 - 2 * (p1 * (q2 + q3 - 2 * (q2 * q3))) := by
          dsimp only [v4TwistElem]
          rw [Algebra.TensorProduct.one_def, map_sub, map_smul, LinearMap.lTensor_tmul,
            LinearMap.lTensor_tmul, Bialgebra.comul_one, comul_v4IdempQ,
            Algebra.TensorProduct.one_def]
          simp only [tmul_add, tmul_sub, tmul_smul]
          have hq23 : q2 * q3 = 1 ⊗ₜ[ℚ] (v4IdempQ ⊗ₜ[ℚ] v4IdempQ) := by
            simp only [q2, q3, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          have hp1q2 : p1 * q2 = v4IdempP ⊗ₜ[ℚ] (v4IdempQ ⊗ₜ[ℚ] 1) := by
            simp only [p1, q2, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          have hp1q3 : p1 * q3 = v4IdempP ⊗ₜ[ℚ] (1 ⊗ₜ[ℚ] v4IdempQ) := by
            simp only [p1, q3, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          have hp1q23 : p1 * (q2 * q3) = v4IdempP ⊗ₜ[ℚ] (v4IdempQ ⊗ₜ[ℚ] v4IdempQ) := by
            rw [hq23]
            simp only [p1, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          have h1 : (1 : V4Hopf) ⊗ₜ[ℚ] ((1 : V4Hopf) ⊗ₜ[ℚ] (1 : V4Hopf)) = 1 := by
            rw [← Algebra.TensorProduct.one_def, ← Algebra.TensorProduct.one_def]
          rw [h1, ← hp1q2, ← hp1q3, ← hp1q23]
          simp only [two_smul]
          ring
        have hR2 : ((1 : V4Hopf) ⊗ₜ[ℚ] v4TwistElem) = 1 - 2 * (p2 * q3) := by
          dsimp only [v4TwistElem]
          rw [Algebra.TensorProduct.one_def, tmul_sub, tmul_smul]
          have hp2q3 : p2 * q3 = 1 ⊗ₜ[ℚ] (v4IdempP ⊗ₜ[ℚ] v4IdempQ) := by
            simp only [p2, q3, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          have h1 : (1 : V4Hopf) ⊗ₜ[ℚ] ((1 : V4Hopf) ⊗ₜ[ℚ] (1 : V4Hopf)) = 1 := by
            rw [← Algebra.TensorProduct.one_def, ← Algebra.TensorProduct.one_def]
          rw [h1, ← hp2q3, two_smul]
          ring
        rw [map_mul, hL1, hL2, hR1, hR2]
        linear_combination (4 * q2 * q3 - 8 * p2 * q2 * q3) * hp1 +
          (-4 * p1 * p2 + 8 * p1 * p2 * q2) * hq3 }

/-- `kleinFourDrinfeldTwist` is involutive: $J^2 = 1$. -/
@[simp] theorem kleinFourDrinfeldTwist_mul_self :
    kleinFourDrinfeldTwist.val * kleinFourDrinfeldTwist.val = 1 :=
  Units.ext (by exact v4TwistElem_mul_self)

/-- The antipode-twist element $Q_J$ of `kleinFourDrinfeldTwist` is distinct from $1$. -/
theorem qElem_kleinFourDrinfeldTwist_ne_one : kleinFourDrinfeldTwist.qElem ≠ 1 := by
  intro h
  have hantA : antipode ℚ v4GenA = v4GenA := by
    rw [v4GenA, MonoidAlgebra.antipode_single, CommSemiring.antipode_eq_id, LinearMap.id_apply]
    have hinv : (Multiplicative.ofAdd (1, 0) : V4Group)⁻¹ = Multiplicative.ofAdd (1, 0) := by
      decide
    rw [hinv]
  have hantP : antipode ℚ v4IdempP = v4IdempP := by
    simp [v4IdempP, hantA]
  have hq : kleinFourDrinfeldTwist.qElem = 1 - (2 : ℚ) • (v4IdempP * v4IdempQ) := by
    rw [TwistCocycle.qElem_def]
    change twistQMap ℚ V4Hopf v4TwistElem = _
    dsimp only [v4TwistElem]
    rw [Algebra.TensorProduct.one_def, map_sub, map_smul, twistQMap_tmul, twistQMap_tmul,
      antipode_one, one_mul, hantP]
  rw [hq] at h
  have hpq_ne : (2 : ℚ) • (v4IdempP * v4IdempQ) = 0 := by
    rw [two_smul] at h ⊢
    linear_combination -h
  have hexp : (2 : ℚ) • (v4IdempP * v4IdempQ) =
      (2⁻¹ : ℚ) • ((1 : V4Hopf) - v4GenA - v4GenB + v4GenA * v4GenB) := by
    dsimp only [v4IdempP, v4IdempQ]
    rw [smul_mul_smul_comm, smul_smul]
    have h2 : (2 : ℚ) * (2⁻¹ * 2⁻¹) = 2⁻¹ := by norm_num
    rw [h2]
    congr 1
    ring
  rw [hexp] at hpq_ne
  let φ : V4Hopf →ₗ[ℚ] ℚ := (MonoidAlgebra.basis V4Group ℚ).coord 1
  have heval := congrArg φ hpq_ne
  have hab : v4GenA * v4GenB = MonoidAlgebra.single (Multiplicative.ofAdd (1, 1)) 1 := by
    rw [v4GenA, v4GenB, MonoidAlgebra.single_mul_single, ← ofAdd_add, mul_one]
    rfl
  rw [hab, map_smul, map_add, map_sub, map_sub, map_zero] at heval
  simp [φ, v4GenA, v4GenB, MonoidAlgebra.one_def, ← MonoidAlgebra.basis_apply] at heval

/-- `kleinFourDrinfeldTwist` is distinct from the trivial twist $1 \otimes 1$. -/
theorem kleinFourDrinfeldTwist_ne_trivial :
    kleinFourDrinfeldTwist ≠
      TwistCocycle.trivial ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2 × ZMod 2))) := by
  intro h
  apply qElem_kleinFourDrinfeldTwist_ne_one
  rw [h, TwistCocycle.qElem_trivial]

/-- Existence of an involutive non-trivial normalized Drinfeld twist on the rational Klein
four-group Hopf algebra $\mathbb{Q}[\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}]$ whose
antipode-twist unit satisfies $Q_J \neq 1$. -/
theorem exists_nontrivial_drinfeldTwist :
    ∃ J : TwistCocycle ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2 × ZMod 2))),
      J ≠ TwistCocycle.trivial ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2 × ZMod 2))) ∧
        J.val * J.val = 1 ∧ J.qElem ≠ 1 :=
  ⟨kleinFourDrinfeldTwist, kleinFourDrinfeldTwist_ne_trivial,
    kleinFourDrinfeldTwist_mul_self, qElem_kleinFourDrinfeldTwist_ne_one⟩

end KleinFourWitness

end HopfAlgebra

end
