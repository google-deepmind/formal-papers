module

public import PaperLib.Algebra.NonAssociative.Variety

/-!
# Semidirect Products, Derived Actions, and Mixed Identities in Non-Associative Varieties

Semidirect products `NonAssocSemidirect B X l r`, derived actions from split short exact sequences
in `NonAssocAlgCat R` and `NonAssocVarietyCat R I`, equivalence between derived actions and
semidirect products in a variety, natural bijection between isomorphism classes of split extensions
and derived actions with pullback naturality, mixed tuples, `LambdaMuRules R` and the 12 mixed
`λ/μ`-identities, `(anti-)commutative` `ε = ±1` `λ/μ`-rule reduction, and separation witnesses.

## Main declarations

- `NonAssocSemidirect`, `fstHom`, `sndLinear`, `inl`, `inr`, `splitExt`
- `CategoryTheory.SplitShortExact.kerRetract`, `derivedLeft`, `derivedRight`, `semidirectEquiv`
- `NonAssocSemidirect.IsDerivedAction`, `isDerivedAction_iff_satisfiesIdentities`,
  `NonAssocVarietyCat.SplitExtOver`, `equivDerivedAction`, `derivedAction_pullbackAlong`
- `NonAssocSemidirect.IsMixedTuple`, `satisfiesIdentities_iff_eval_mixed_eq_zero`
- `FreeNonUnitalNonAssocAlgebra.LambdaMuRules`, `lambdaRulePoly`, `muRulePoly`,
  `NonAssocSemidirect.SatisfiesSemidirectConditions`, `satisfiesIdentities_semidirect_iff`,
  `FreeNonUnitalNonAssocAlgebra.LambdaMuRules.ofEpsComm`

## References

* Sylvain Attan, Nabil Oro Djibril, *Cohomologies and linear deformations of pre-Jacobi-Jordan
  algebras*, arXiv:2508.03076 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits FreeNonUnitalNonAssocAlgebra

/-! ### 1. Semidirect products of non-associative algebras -/

/-- Semidirect product `B ⋉ X` of non-associative `R`-algebras `B` and `X` with bilinear actions
`l : B →ₗ[R] X →ₗ[R] X` and `r : X →ₗ[R] B →ₗ[R] X`
(`(b, x) * (b', x') = (bb', xx' + l b x' + r x b')`). -/
@[ext] structure NonAssocSemidirect {R : Type*} [CommRing R] (B X : Type*)
    [NonUnitalNonAssocRing B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]
    [NonUnitalNonAssocRing X] [Module R X] [IsScalarTower R X X] [SMulCommClass R X X]
    (l : B →ₗ[R] X →ₗ[R] X) (r : X →ₗ[R] B →ₗ[R] X) where
  /-- Component in the acting algebra `B`. -/ fst : B
  /-- Component in the ideal algebra `X`. -/ snd : X

namespace NonAssocSemidirect
section AlgebraStructure
variable {R : Type*} [CommRing R] {B X : Type*}
  [NonUnitalNonAssocRing B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]
  [NonUnitalNonAssocRing X] [Module R X] [IsScalarTower R X X] [SMulCommClass R X X]
  {l : B →ₗ[R] X →ₗ[R] X} {r : X →ₗ[R] B →ₗ[R] X}
/-- Zero element `(0, 0)` of `NonAssocSemidirect B X l r`. -/
instance : Zero (NonAssocSemidirect B X l r) := ⟨⟨0, 0⟩⟩

/-- Componentwise addition on `NonAssocSemidirect B X l r`. -/
instance : Add (NonAssocSemidirect B X l r) := ⟨fun u v ↦ ⟨u.fst + v.fst, u.snd + v.snd⟩⟩

/-- Componentwise negation on `NonAssocSemidirect B X l r`. -/
instance : Neg (NonAssocSemidirect B X l r) := ⟨fun u ↦ ⟨-u.fst, -u.snd⟩⟩

/-- Componentwise subtraction on `NonAssocSemidirect B X l r`. -/
instance : Sub (NonAssocSemidirect B X l r) := ⟨fun u v ↦ ⟨u.fst - v.fst, u.snd - v.snd⟩⟩

/-- Componentwise scalar multiplication on `NonAssocSemidirect B X l r`. -/
instance {S : Type*} [SMul S B] [SMul S X] : SMul S (NonAssocSemidirect B X l r) :=
  ⟨fun s u ↦ ⟨s • u.fst, s • u.snd⟩⟩

/-- Twisted semidirect product multiplication `(b, x) * (b', x') = (bb', xx' + l b x' + r x b')`. -/
instance : Mul (NonAssocSemidirect B X l r) :=
  ⟨fun u v ↦ ⟨u.fst * v.fst, u.snd * v.snd + l u.fst v.snd + r u.snd v.fst⟩⟩

@[simp] theorem zero_fst : (0 : NonAssocSemidirect B X l r).fst = 0 := rfl

@[simp] theorem zero_snd : (0 : NonAssocSemidirect B X l r).snd = 0 := rfl

@[simp] theorem add_fst (u v : NonAssocSemidirect B X l r) : (u + v).fst = u.fst + v.fst := rfl

@[simp] theorem add_snd (u v : NonAssocSemidirect B X l r) : (u + v).snd = u.snd + v.snd := rfl

@[simp] theorem neg_fst (u : NonAssocSemidirect B X l r) : (-u).fst = -u.fst := rfl

@[simp] theorem neg_snd (u : NonAssocSemidirect B X l r) : (-u).snd = -u.snd := rfl

@[simp] theorem sub_fst (u v : NonAssocSemidirect B X l r) : (u - v).fst = u.fst - v.fst := rfl

@[simp] theorem sub_snd (u v : NonAssocSemidirect B X l r) : (u - v).snd = u.snd - v.snd := rfl

@[simp] theorem smul_fst {S : Type*} [SMul S B] [SMul S X] (s : S)
    (u : NonAssocSemidirect B X l r) : (s • u).fst = s • u.fst := rfl

@[simp] theorem smul_snd {S : Type*} [SMul S B] [SMul S X] (s : S)
    (u : NonAssocSemidirect B X l r) : (s • u).snd = s • u.snd := rfl

@[simp] theorem mul_fst (u v : NonAssocSemidirect B X l r) : (u * v).fst = u.fst * v.fst := rfl

@[simp] theorem mul_snd (u v : NonAssocSemidirect B X l r) :
    (u * v).snd = u.snd * v.snd + l u.fst v.snd + r u.snd v.fst := rfl

/-- `NonUnitalNonAssocRing` structure on `NonAssocSemidirect B X l r`. -/
instance : NonUnitalNonAssocRing (NonAssocSemidirect B X l r) :=
  { add_assoc := fun _ _ _ ↦ by ext <;> simp [add_assoc],
    zero_add := fun _ ↦ by ext <;> simp, add_zero := fun _ ↦ by ext <;> simp,
    nsmul := nsmulRec, zsmul := zsmulRec,
    sub_eq_add_neg := fun _ _ ↦ by ext <;> simp [sub_eq_add_neg],
    neg_add_cancel := fun _ ↦ by ext <;> simp, add_comm := fun _ _ ↦ by ext <;> simp [add_comm],
    left_distrib := fun _ _ _ ↦ by ext <;> simp [mul_add, map_add]; abel,
    right_distrib := fun _ _ _ ↦ by ext <;> simp [add_mul, map_add]; abel,
    zero_mul := fun _ ↦ by ext <;> simp, mul_zero := fun _ ↦ by ext <;> simp }

/-- `Module R` structure on `NonAssocSemidirect B X l r`. -/
instance : Module R (NonAssocSemidirect B X l r) :=
  { one_smul := fun _ ↦ by ext <;> simp, mul_smul := fun _ _ _ ↦ by ext <;> simp [mul_smul],
    smul_zero := fun _ ↦ by ext <;> simp, smul_add := fun _ _ _ ↦ by ext <;> simp,
    add_smul := fun _ _ _ ↦ by ext <;> simp [add_smul], zero_smul := fun _ ↦ by ext <;> simp }

/-- `IsScalarTower R` on `NonAssocSemidirect B X l r`. -/
instance : IsScalarTower R (NonAssocSemidirect B X l r) (NonAssocSemidirect B X l r) :=
  ⟨fun _ _ _ ↦ by ext <;> simp [smul_mul_assoc, map_smul, smul_add]⟩

/-- `SMulCommClass R` on `NonAssocSemidirect B X l r`. -/
instance : SMulCommClass R (NonAssocSemidirect B X l r) (NonAssocSemidirect B X l r) :=
  ⟨fun _ _ _ ↦ by ext <;> simp [mul_smul_comm, map_smul, smul_add]⟩

/-- Canonical projection `NonAssocSemidirect B X l r →ₙₐ[R] B`. -/
def fstHom (l : B →ₗ[R] X →ₗ[R] X) (r : X →ₗ[R] B →ₗ[R] X) : NonAssocSemidirect B X l r →ₙₐ[R] B :=
  { toFun := fun u ↦ u.fst, map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
    map_mul' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Canonical `R`-linear projection `NonAssocSemidirect B X l r →ₗ[R] X` onto the ideal factor. -/
def sndLinear (l : B →ₗ[R] X →ₗ[R] X) (r : X →ₗ[R] B →ₗ[R] X) :
    NonAssocSemidirect B X l r →ₗ[R] X :=
  { toFun := fun u ↦ u.snd, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Canonical section `B →ₙₐ[R] NonAssocSemidirect B X l r`, `b ↦ (b, 0)`. -/
def inl (l : B →ₗ[R] X →ₗ[R] X) (r : X →ₗ[R] B →ₗ[R] X) : B →ₙₐ[R] NonAssocSemidirect B X l r :=
  { toFun := fun b ↦ ⟨b, 0⟩, map_zero' := rfl, map_add' := fun _ _ ↦ by ext <;> simp,
    map_mul' := fun _ _ ↦ by ext <;> simp, map_smul' := fun _ _ ↦ by ext <;> simp }

/-- Canonical ideal inclusion `X →ₙₐ[R] NonAssocSemidirect B X l r`, `x ↦ (0, x)`. -/
def inr (l : B →ₗ[R] X →ₗ[R] X) (r : X →ₗ[R] B →ₗ[R] X) : X →ₙₐ[R] NonAssocSemidirect B X l r :=
  { toFun := fun x ↦ ⟨0, x⟩, map_zero' := rfl, map_add' := fun _ _ ↦ by ext <;> simp,
    map_mul' := fun _ _ ↦ by ext <;> simp, map_smul' := fun _ _ ↦ by ext <;> simp }

@[simp] theorem fstHom_apply (u : NonAssocSemidirect B X l r) : fstHom l r u = u.fst := rfl

@[simp] theorem sndLinear_apply (u : NonAssocSemidirect B X l r) : sndLinear l r u = u.snd := rfl

@[simp] theorem inl_apply (b : B) : inl l r b = ⟨b, 0⟩ := rfl

@[simp] theorem inr_apply (x : X) : inr l r x = ⟨0, x⟩ := rfl

theorem inl_mul_inr (b : B) (x : X) : inl l r b * inr l r x = inr l r (l b x) := by
  ext <;> simp

theorem inr_mul_inl (x : X) (b : B) : inr l r x * inl l r b = inr l r (r x b) := by
  ext <;> simp

/-- Every element `u` of `B ⋉ X` decomposes as `inl u.fst + inr u.snd`. -/
theorem eq_inl_add_inr (u : NonAssocSemidirect B X l r) : u = inl l r u.fst + inr l r u.snd := by
  ext <;> simp
end AlgebraStructure

section SplitExtension
universe v u
variable {R : Type u} [CommRing R] {B X : Type v}
  [NonUnitalNonAssocRing B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]
  [NonUnitalNonAssocRing X] [Module R X] [IsScalarTower R X X] [SMulCommClass R X X]
/-- Canonical split short exact sequence `0 → X → B ⋉ X ⇄ B → 0` in `NonAssocAlgCat R`. -/
@[simps] def splitExt (l : B →ₗ[R] X →ₗ[R] X) (r : X →ₗ[R] B →ₗ[R] X) :
    SplitShortExact (NonAssocAlgCat.{v} R) where
  K := NonAssocAlgCat.of R X; A := NonAssocAlgCat.of R (NonAssocSemidirect B X l r)
  B := NonAssocAlgCat.of R B
  k := NonAssocAlgCat.ofHom (inr l r); f := NonAssocAlgCat.ofHom (fstHom l r)
  s := NonAssocAlgCat.ofHom (inl l r); w := NonAssocAlgCat.hom_ext fun _ ↦ rfl
  isKernel := KernelFork.IsLimit.ofι _ _
    (fun g hg ↦ NonAssocAlgCat.ofHom
      { toFun := fun a ↦ (g a).snd,
        map_zero' := by change (g.hom 0).snd = 0; rw [map_zero]; rfl,
        map_add' := fun a b ↦ by change (g.hom (a + b)).snd = _; rw [map_add]; rfl,
        map_mul' := fun a b ↦ by
          change (g.hom (a * b)).snd = _; rw [map_mul]
          simp [show (g a).fst = 0 from ConcreteCategory.congr_hom hg a,
            show (g b).fst = 0 from ConcreteCategory.congr_hom hg b],
        map_smul' := fun c a ↦ by change (g.hom (c • a)).snd = _; rw [map_smul]; rfl })
    (fun g hg ↦ NonAssocAlgCat.hom_ext fun a ↦
      NonAssocSemidirect.ext (ConcreteCategory.congr_hom hg a).symm rfl)
    (fun _ _ _ hm ↦ NonAssocAlgCat.hom_ext fun a ↦ congr_arg NonAssocSemidirect.snd
      (ConcreteCategory.congr_hom hm a))
  sec := NonAssocAlgCat.hom_ext fun _ ↦ rfl
end SplitExtension
end NonAssocSemidirect

/-! ### 2. Derived actions from split extensions and semidirect decomposition -/

namespace CategoryTheory.SplitShortExact
universe v u
variable {R : Type u} [CommRing R] (S : SplitShortExact (NonAssocAlgCat.{v} R))
/-- Existence and uniqueness of the kernel retraction value `x` with `S.k x = a - S.s (S.f a)`. -/
theorem existsUnique_kerRetract (a : S.A) : ∃! x : S.K, S.k x = a - S.s (S.f a) := by
  have hfa : S.f (a - S.s (S.f a)) = 0 := by
    change S.f.hom (a - S.s (S.f a)) = 0
    rw [map_sub, show S.f.hom (S.s (S.f a)) = S.f a from
      ConcreteCategory.congr_hom S.sec (S.f a), sub_self]
  obtain ⟨x, hx⟩ := NonAssocAlgCat.exists_ker_lift S.isKernel hfa; have := S.mono_k
  exact ⟨x, hx, fun y hy ↦ NonAssocAlgCat.injective_of_mono S.k (hy.trans hx.symm)⟩

/-- Unique kernel retraction `S.kerRetract : S.A →ₗ[R] S.K` satisfying
`S.k (S.kerRetract a) = a - S.s (S.f a)`. -/
noncomputable def kerRetract : S.A →ₗ[R] S.K where
  toFun a := (S.existsUnique_kerRetract a).choose
  map_add' a₁ a₂ := by
    have := S.mono_k; refine NonAssocAlgCat.injective_of_mono S.k ?_
    have h1 := (S.existsUnique_kerRetract a₁).choose_spec.1
    have h2 := (S.existsUnique_kerRetract a₂).choose_spec.1
    have h12 := (S.existsUnique_kerRetract (a₁ + a₂)).choose_spec.1
    have hadd : S.k ((S.existsUnique_kerRetract a₁).choose +
        (S.existsUnique_kerRetract a₂).choose) = _ := map_add S.k.hom _ _
    have hsf : S.s (S.f (a₁ + a₂)) = S.s (S.f a₁) + S.s (S.f a₂) := by
      change S.s.hom (S.f.hom (a₁ + a₂)) = _; rw [map_add, map_add]
    rw [h12, hadd, h1, h2, hsf]; abel
  map_smul' c a := by
    have := S.mono_k; refine NonAssocAlgCat.injective_of_mono S.k ?_
    have h1 := (S.existsUnique_kerRetract a).choose_spec.1
    have hc := (S.existsUnique_kerRetract (c • a)).choose_spec.1
    have hsmul : S.k (c • (S.existsUnique_kerRetract a).choose) = _ := map_smul S.k.hom c _
    have hsf : S.s (S.f (c • a)) = c • S.s (S.f a) := by
      change S.s.hom (S.f.hom (c • a)) = _; rw [map_smul, map_smul]
    change S.k (S.existsUnique_kerRetract (c • a)).choose = S.k (c • _)
    rw [hc, hsmul, h1, hsf, smul_sub]

@[simp] theorem k_kerRetract (a : S.A) : S.k (S.kerRetract a) = a - S.s (S.f a) :=
  (S.existsUnique_kerRetract a).choose_spec.1

@[simp] theorem kerRetract_k (x : S.K) : S.kerRetract (S.k x) = x := by
  have := S.mono_k; refine NonAssocAlgCat.injective_of_mono S.k ?_
  rw [k_kerRetract, show S.f (S.k x) = 0 from ConcreteCategory.congr_hom S.w x]
  change S.k x - S.s.hom 0 = S.k x; rw [map_zero, sub_zero]

@[simp] theorem kerRetract_s (b : S.B) : S.kerRetract (S.s b) = 0 := by
  have := S.mono_k; refine NonAssocAlgCat.injective_of_mono S.k ?_
  rw [k_kerRetract, show S.f (S.s b) = b from ConcreteCategory.congr_hom S.sec b, sub_self]
  exact (map_zero S.k.hom).symm

/-- Left derived action `l : S.B →ₗ[R] S.K →ₗ[R] S.K` given by `k (l b x) = s b * k x`. -/
noncomputable def derivedLeft : S.B →ₗ[R] S.K →ₗ[R] S.K :=
  { toFun := fun b ↦
      { toFun := fun x ↦ S.kerRetract (S.s b * S.k x),
        map_add' := fun _ _ ↦ by change S.kerRetract (S.s b * S.k.hom _) = _; simp [mul_add],
        map_smul' := fun _ _ ↦ by
          change S.kerRetract (S.s b * S.k.hom _) = _; simp [map_smul, mul_smul_comm] },
    map_add' := fun b₁ b₂ ↦ LinearMap.ext fun x ↦ by
      change S.kerRetract (S.s.hom (b₁ + b₂) * S.k x) = _; simp [add_mul],
    map_smul' := fun c b ↦ LinearMap.ext fun x ↦ by
      change S.kerRetract (S.s.hom (c • b) * S.k x) = _; simp [map_smul, smul_mul_assoc] }

/-- Right derived action `r : S.K →ₗ[R] S.B →ₗ[R] S.K` given by `k (r x b) = k x * s b`. -/
noncomputable def derivedRight : S.K →ₗ[R] S.B →ₗ[R] S.K :=
  { toFun := fun x ↦
      { toFun := fun b ↦ S.kerRetract (S.k x * S.s b),
        map_add' := fun _ _ ↦ by change S.kerRetract (S.k x * S.s.hom _) = _; simp [mul_add],
        map_smul' := fun _ _ ↦ by
          change S.kerRetract (S.k x * S.s.hom _) = _; simp [map_smul, mul_smul_comm] },
    map_add' := fun x y ↦ LinearMap.ext fun b ↦ by
      change S.kerRetract (S.k.hom (x + y) * S.s b) = _; simp [add_mul],
    map_smul' := fun c x ↦ LinearMap.ext fun b ↦ by
      change S.kerRetract (S.k.hom (c • x) * S.s b) = _; simp [map_smul, smul_mul_assoc] }

@[simp] theorem k_derivedLeft (b : S.B) (x : S.K) : S.k (S.derivedLeft b x) = S.s b * S.k x := by
  change S.k (S.kerRetract (S.s b * S.k x)) = S.s b * S.k x; rw [k_kerRetract]
  have h0 : S.f (S.s b * S.k x) = 0 := by
    change S.f.hom (S.s b * S.k x) = 0
    rw [map_mul, show S.f.hom (S.k x) = 0 from ConcreteCategory.congr_hom S.w x, mul_zero]
  rw [h0]; change S.s b * S.k x - S.s.hom 0 = _; rw [map_zero, sub_zero]

@[simp] theorem k_derivedRight (x : S.K) (b : S.B) : S.k (S.derivedRight x b) = S.k x * S.s b := by
  change S.k (S.kerRetract (S.k x * S.s b)) = S.k x * S.s b; rw [k_kerRetract]
  have h0 : S.f (S.k x * S.s b) = 0 := by
    change S.f.hom (S.k x * S.s b) = 0
    rw [map_mul, show S.f.hom (S.k x) = 0 from ConcreteCategory.congr_hom S.w x, zero_mul]
  rw [h0]; change S.k x * S.s b - S.s.hom 0 = _; rw [map_zero, sub_zero]

/-- Canonical `R`-algebra isomorphism `B ⋉ K ≅ S.A` sending `(b, x) ↦ S.s b + S.k x`. -/
noncomputable def semidirectIso :
    NonAssocAlgCat.of R (NonAssocSemidirect S.B S.K S.derivedLeft S.derivedRight) ≅ S.A :=
  NonAssocAlgCat.isoMk
    { toFun := fun u ↦ S.s u.fst + S.k u.snd,
      map_zero' := by change S.s.hom 0 + S.k.hom 0 = 0; simp,
      map_add' := fun u v ↦ by
        change S.s.hom (u.fst + v.fst) + S.k.hom (u.snd + v.snd) = _; simp; abel,
      map_mul' := fun u v ↦ by
        change S.s.hom (u.fst * v.fst) +
          S.k.hom (u.snd * v.snd + S.derivedLeft u.fst v.snd + S.derivedRight u.snd v.fst) =
          (S.s.hom u.fst + S.k.hom u.snd) * (S.s.hom v.fst + S.k.hom v.snd)
        rw [map_mul, map_add, map_add, map_mul,
          show S.k.hom (S.derivedLeft u.fst v.snd) = S.s.hom u.fst * S.k.hom v.snd from
            S.k_derivedLeft u.fst v.snd,
          show S.k.hom (S.derivedRight u.snd v.fst) = S.k.hom u.snd * S.s.hom v.fst from
            S.k_derivedRight u.snd v.fst, add_mul, mul_add, mul_add]; abel,
      map_smul' := fun c u ↦ by
        change S.s.hom (c • u.fst) + S.k.hom (c • u.snd) = _; simp [smul_add] }
    { toFun := fun a ↦ ⟨S.f a, S.kerRetract a⟩,
      map_zero' := NonAssocSemidirect.ext (map_zero S.f.hom) (map_zero S.kerRetract),
      map_add' := fun a₁ a₂ ↦
        NonAssocSemidirect.ext (map_add S.f.hom a₁ a₂) (map_add S.kerRetract a₁ a₂),
      map_mul' := fun a₁ a₂ ↦ NonAssocSemidirect.ext (map_mul S.f.hom a₁ a₂) <| by
        have := S.mono_k; refine NonAssocAlgCat.injective_of_mono S.k ?_
        have hd (a : S.A) : a = S.s (S.f a) + S.k (S.kerRetract a) := by
          rw [S.k_kerRetract, add_sub_cancel]
        have hrhs : S.k (({ fst := S.f a₁, snd := S.kerRetract a₁ } *
            { fst := S.f a₂, snd := S.kerRetract a₂ } :
              NonAssocSemidirect S.B S.K S.derivedLeft S.derivedRight).snd) =
            S.k (S.kerRetract a₁) * S.k (S.kerRetract a₂) +
            S.s (S.f a₁) * S.k (S.kerRetract a₂) + S.k (S.kerRetract a₁) * S.s (S.f a₂) := by
          change S.k.hom (_ + _ + _) = _
          rw [map_add, map_add, map_mul,
            show S.k.hom (S.derivedLeft _ _) = _ from S.k_derivedLeft _ _,
            show S.k.hom (S.derivedRight _ _) = _ from S.k_derivedRight _ _]
        rw [hrhs, S.k_kerRetract, show S.s (S.f (a₁ * a₂)) = S.s (S.f a₁) * S.s (S.f a₂) by
            change S.s.hom (S.f.hom _) = _; rw [map_mul, map_mul],
          show a₁ * a₂ = (S.s (S.f a₁) + S.k (S.kerRetract a₁)) *
            (S.s (S.f a₂) + S.k (S.kerRetract a₂)) by rw [← hd a₁, ← hd a₂]]
        simp only [add_mul, mul_add]; abel,
      map_smul' := fun c a ↦
        NonAssocSemidirect.ext (map_smul S.f.hom c a) (map_smul S.kerRetract c a) }
    (fun u ↦ NonAssocSemidirect.ext
      (by change S.f.hom (S.s u.fst + S.k u.snd) = u.fst
          rw [map_add, show S.f.hom (S.s u.fst) = u.fst from ConcreteCategory.congr_hom S.sec u.fst,
            show S.f.hom (S.k u.snd) = 0 from ConcreteCategory.congr_hom S.w u.snd, add_zero])
      (by simp [map_add]))
    (fun a ↦ by change S.s (S.f a) + S.k (S.kerRetract a) = a; rw [S.k_kerRetract, add_sub_cancel])

@[simp] theorem semidirectIso_hom_apply
    (u : NonAssocSemidirect S.B S.K S.derivedLeft S.derivedRight) :
    S.semidirectIso.hom u = S.s u.fst + S.k u.snd := rfl

@[simp] theorem semidirectIso_inv_apply (a : S.A) :
    S.semidirectIso.inv a = ⟨S.f a, S.kerRetract a⟩ := rfl

/-- Underlying `RingEquiv` of `S.semidirectIso` (`θ(b, x) = s(b) + k(x)`). -/
noncomputable def semidirectEquiv :
    NonAssocSemidirect S.B S.K S.derivedLeft S.derivedRight ≃+* S.A where
  toFun := S.semidirectIso.hom.hom; invFun := S.semidirectIso.inv.hom
  left_inv u := ConcreteCategory.congr_hom S.semidirectIso.hom_inv_id u
  right_inv a := ConcreteCategory.congr_hom S.semidirectIso.inv_hom_id a
  map_mul' := map_mul S.semidirectIso.hom.hom; map_add' := map_add S.semidirectIso.hom.hom

@[simp] theorem semidirectEquiv_apply
    (u : NonAssocSemidirect S.B S.K S.derivedLeft S.derivedRight) :
    S.semidirectEquiv u = S.s u.fst + S.k u.snd := rfl

@[simp] theorem semidirectEquiv_symm_apply (a : S.A) :
    S.semidirectEquiv.symm a = ⟨S.f a, S.kerRetract a⟩ := rfl

/-- `S.semidirectEquiv` is `R`-linear. -/
theorem semidirectEquiv_map_smul (c : R)
    (u : NonAssocSemidirect S.B S.K S.derivedLeft S.derivedRight) :
    S.semidirectEquiv (c • u) = c • S.semidirectEquiv u := map_smul S.semidirectIso.hom.hom c u

/-- Canonical isomorphism `splitExt S.derivedLeft S.derivedRight ≅ S` fixing `S.K` and `S.B`. -/
noncomputable def splitExtIso :
    NonAssocSemidirect.splitExt S.derivedLeft S.derivedRight ≅ S where
  hom :=
    { τK := 𝟙 S.K, τA := S.semidirectIso.hom, τB := 𝟙 S.B,
      comm_k := NonAssocAlgCat.hom_ext fun x ↦ by
        change S.k x = S.s 0 + S.k x; rw [show S.s (0 : S.B) = 0 from map_zero S.s.hom, zero_add],
      comm_f := NonAssocAlgCat.hom_ext fun u ↦ by
        change S.f.hom (S.s u.fst + S.k u.snd) = u.fst
        rw [map_add, show S.f.hom (S.s u.fst) = u.fst from ConcreteCategory.congr_hom S.sec u.fst,
          show S.f.hom (S.k u.snd) = 0 from ConcreteCategory.congr_hom S.w u.snd, add_zero],
      comm_s := NonAssocAlgCat.hom_ext fun b ↦ by
        change S.s b = S.s b + S.k 0; rw [show S.k (0 : S.K) = 0 from map_zero S.k.hom, add_zero] }
  inv :=
    { τK := 𝟙 S.K, τA := S.semidirectIso.inv, τB := 𝟙 S.B,
      comm_k := NonAssocAlgCat.hom_ext fun x ↦
        NonAssocSemidirect.ext (ConcreteCategory.congr_hom S.w x).symm (S.kerRetract_k x).symm,
      comm_f := NonAssocAlgCat.hom_ext fun _ ↦ rfl,
      comm_s := NonAssocAlgCat.hom_ext fun b ↦
        NonAssocSemidirect.ext (ConcreteCategory.congr_hom S.sec b).symm (S.kerRetract_s b).symm }
  hom_inv_id := SplitShortExact.Hom.ext (Category.id_comp _) S.semidirectIso.hom_inv_id
    (Category.id_comp _)
  inv_hom_id := SplitShortExact.Hom.ext (Category.id_comp _) S.semidirectIso.inv_hom_id
    (Category.id_comp _)

/-- Morphisms of split extensions intertwine left derived actions. -/
theorem hom_derivedLeft {S₁ S₂ : SplitShortExact (NonAssocAlgCat.{v} R)} (φ : S₁ ⟶ S₂)
    (b : S₁.B) (x : S₁.K) : φ.τK (S₁.derivedLeft b x) = S₂.derivedLeft (φ.τB b) (φ.τK x) := by
  have := S₂.mono_k; refine NonAssocAlgCat.injective_of_mono S₂.k ?_
  have hs : φ.τA (S₁.s b) = S₂.s (φ.τB b) := (ConcreteCategory.congr_hom φ.comm_s b).symm
  have hk : φ.τA (S₁.k x) = S₂.k (φ.τK x) := (ConcreteCategory.congr_hom φ.comm_k x).symm
  calc S₂.k (φ.τK (S₁.derivedLeft b x))
      = φ.τA (S₁.k (S₁.derivedLeft b x)) := ConcreteCategory.congr_hom φ.comm_k _
    _ = φ.τA (S₁.s b) * φ.τA (S₁.k x) := by rw [S₁.k_derivedLeft]; exact map_mul φ.τA.hom _ _
    _ = S₂.s (φ.τB b) * S₂.k (φ.τK x) := by rw [hs, hk]
    _ = S₂.k (S₂.derivedLeft (φ.τB b) (φ.τK x)) := (S₂.k_derivedLeft _ _).symm

/-- Morphisms of split extensions intertwine right derived actions. -/
theorem hom_derivedRight {S₁ S₂ : SplitShortExact (NonAssocAlgCat.{v} R)} (φ : S₁ ⟶ S₂)
    (x : S₁.K) (b : S₁.B) : φ.τK (S₁.derivedRight x b) = S₂.derivedRight (φ.τK x) (φ.τB b) := by
  have := S₂.mono_k; refine NonAssocAlgCat.injective_of_mono S₂.k ?_
  have hs : φ.τA (S₁.s b) = S₂.s (φ.τB b) := (ConcreteCategory.congr_hom φ.comm_s b).symm
  have hk : φ.τA (S₁.k x) = S₂.k (φ.τK x) := (ConcreteCategory.congr_hom φ.comm_k x).symm
  calc S₂.k (φ.τK (S₁.derivedRight x b))
      = φ.τA (S₁.k (S₁.derivedRight x b)) := ConcreteCategory.congr_hom φ.comm_k _
    _ = φ.τA (S₁.k x) * φ.τA (S₁.s b) := by rw [S₁.k_derivedRight]; exact map_mul φ.τA.hom _ _
    _ = S₂.k (φ.τK x) * S₂.s (φ.τB b) := by rw [hk, hs]
    _ = S₂.k (S₂.derivedRight (φ.τK x) (φ.τB b)) := (S₂.k_derivedRight _ _).symm

/-- Canonical morphism `S.pullbackAlong φ ⟶ S` induced by `φ : E ⟶ S.B`. -/
noncomputable def pullbackAlongHom {E : NonAssocAlgCat.{v} R} (φ : E ⟶ S.B) :
    S.pullbackAlong φ ⟶ S :=
  { τK := 𝟙 S.K, τA := pullback.fst S.f φ, τB := φ,
    comm_k := by
      change 𝟙 S.K ≫ S.k = pullback.lift S.k 0 (by simp [S.w]) ≫ pullback.fst S.f φ; simp,
    comm_f := pullback.condition,
    comm_s := by
      change φ ≫ S.s = pullback.lift (φ ≫ S.s) (𝟙 E) (by simp [S.sec]) ≫ pullback.fst S.f φ; simp }

@[simp] theorem pullbackAlong_derivedLeft {E : NonAssocAlgCat.{v} R} (φ : E ⟶ S.B)
    (e : E) (x : S.K) : (S.pullbackAlong φ).derivedLeft e x = S.derivedLeft (φ e) x :=
  hom_derivedLeft (S.pullbackAlongHom φ) e x

@[simp] theorem pullbackAlong_derivedRight {E : NonAssocAlgCat.{v} R} (φ : E ⟶ S.B)
    (x : S.K) (e : E) : (S.pullbackAlong φ).derivedRight x e = S.derivedRight x (φ e) :=
  hom_derivedRight (S.pullbackAlongHom φ) x e
end CategoryTheory.SplitShortExact

namespace NonAssocSemidirect
section DerivedActionAndBijection
universe v u
variable {R : Type u} [CommRing R]

section DerivedActionCore
variable {B X : Type v}
  [NonUnitalNonAssocRing B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]
  [NonUnitalNonAssocRing X] [Module R X] [IsScalarTower R X X] [SMulCommClass R X X]
@[simp] theorem splitExt_derivedLeft (l : B →ₗ[R] X →ₗ[R] X) (r : X →ₗ[R] B →ₗ[R] X)
    (b : B) (x : X) : (splitExt l r).derivedLeft b x = l b x :=
  congr_arg NonAssocSemidirect.snd (((splitExt l r).k_derivedLeft b x).trans (inl_mul_inr b x))

@[simp] theorem splitExt_derivedRight (l : B →ₗ[R] X →ₗ[R] X) (r : X →ₗ[R] B →ₗ[R] X)
    (x : X) (b : B) : (splitExt l r).derivedRight x b = r x b :=
  congr_arg NonAssocSemidirect.snd (((splitExt l r).k_derivedRight x b).trans (inr_mul_inl x b))

/-- `(l, r)` is a derived action of `B` on `X` in `NonAssocVarietyCat R I` if it arises from some
split short exact sequence `0 → X → A ⇄ B → 0` whose middle algebra `A` satisfies `I`. -/
def IsDerivedAction (I : Set (Σ k : ℕ, FreeNonUnitalNonAssocAlgebra R (Fin k)))
    (l : B →ₗ[R] X →ₗ[R] X) (r : X →ₗ[R] B →ₗ[R] X) : Prop :=
  ∃ (S : SplitShortExact (NonAssocAlgCat.{v} R)) (eK : S.K ≅ NonAssocAlgCat.of R X)
    (eB : S.B ≅ NonAssocAlgCat.of R B), SatisfiesIdentities I S.A ∧
    (∀ b x, eK.hom (S.derivedLeft (eB.inv b) (eK.inv x)) = l b x) ∧
    (∀ x b, eK.hom (S.derivedRight (eK.inv x) (eB.inv b)) = r x b)

/-- `(l, r)` is a derived action of `B` on `X` in `I` iff `NonAssocSemidirect B X l r` satisfies
`I`. -/
theorem isDerivedAction_iff_satisfiesIdentities
    (I : Set (Σ k : ℕ, FreeNonUnitalNonAssocAlgebra R (Fin k)))
    (l : B →ₗ[R] X →ₗ[R] X) (r : X →ₗ[R] B →ₗ[R] X) :
    IsDerivedAction I l r ↔ SatisfiesIdentities I (NonAssocSemidirect B X l r) := by
  refine ⟨?_, fun hSemi ↦ ⟨splitExt l r, Iso.refl _, Iso.refl _, hSemi,
    splitExt_derivedLeft l r, splitExt_derivedRight l r⟩⟩
  rintro ⟨S, eK, eB, hSA, hl, hr⟩
  have hBK (b : S.B) : eB.inv (eB.hom b) = b := ConcreteCategory.congr_hom eB.hom_inv_id b
  have hKK (x : S.K) : eK.inv (eK.hom x) = x := ConcreteCategory.congr_hom eK.hom_inv_id x
  let e : NonAssocAlgCat.of R (NonAssocSemidirect S.B S.K S.derivedLeft S.derivedRight) ≅
      NonAssocAlgCat.of R (NonAssocSemidirect B X l r) :=
    NonAssocAlgCat.isoMk
      { toFun := fun u ↦ ⟨eB.hom u.fst, eK.hom u.snd⟩, map_zero' := by ext <;> simp,
        map_add' := fun _ _ ↦ by ext <;> exact map_add _ _ _,
        map_mul' := fun u v ↦ NonAssocSemidirect.ext (map_mul eB.hom.hom u.fst v.fst) <| by
          change eK.hom.hom (_ + _ + _) = _
          have h1 := hl (eB.hom u.fst) (eK.hom v.snd); rw [hBK, hKK] at h1
          have h2 := hr (eK.hom u.snd) (eB.hom v.fst); rw [hKK, hBK] at h2
          rw [map_add, map_add, map_mul, show eK.hom.hom (S.derivedLeft _ _) = _ from h1,
            show eK.hom.hom (S.derivedRight _ _) = _ from h2]; rfl,
        map_smul' := fun _ _ ↦ by ext <;> exact map_smul _ _ _ }
      { toFun := fun u ↦ ⟨eB.inv u.fst, eK.inv u.snd⟩, map_zero' := by ext <;> simp,
        map_add' := fun _ _ ↦ by ext <;> exact map_add _ _ _,
        map_mul' := fun u v ↦ NonAssocSemidirect.ext (map_mul eB.inv.hom u.fst v.fst) <| by
          change eK.inv.hom (_ + _ + _) = _
          rw [map_add, map_add, map_mul, ← hl u.fst v.snd, ← hr u.snd v.fst,
            show eK.inv.hom (eK.hom _) = _ from hKK _,
            show eK.inv.hom (eK.hom _) = _ from hKK _]; rfl,
        map_smul' := fun _ _ ↦ by ext <;> exact map_smul _ _ _ }
      (fun u ↦ NonAssocSemidirect.ext (hBK u.fst) (hKK u.snd))
      (fun u ↦ NonAssocSemidirect.ext (ConcreteCategory.congr_hom eB.inv_hom_id u.fst)
        (ConcreteCategory.congr_hom eK.inv_hom_id u.snd))
  exact (NonAssocAlgCat.satisfiesIdentities_congr e I).mp
    ((NonAssocAlgCat.satisfiesIdentities_congr S.semidirectIso I).mpr hSA)
end DerivedActionCore

section PullAction
variable {B' B X : Type v} [NonUnitalNonAssocSemiring B'] [Module R B']
  [NonUnitalNonAssocSemiring B] [Module R B] [AddCommMonoid X] [Module R X]
/-- Pullback restriction of a left derived action `l` along `φ : B' →ₙₐ[R] B`. -/
def pullLeft (φ : B' →ₙₐ[R] B) (l : B →ₗ[R] X →ₗ[R] X) : B' →ₗ[R] X →ₗ[R] X :=
  { toFun := fun b' ↦ l (φ b'), map_add' := fun _ _ ↦ by rw [map_add, map_add],
    map_smul' := fun _ _ ↦ by rw [map_smul, map_smul]; rfl }

/-- Pullback restriction of a right derived action `r` along `φ : B' →ₙₐ[R] B`. -/
def pullRight (φ : B' →ₙₐ[R] B) (r : X →ₗ[R] B →ₗ[R] X) : X →ₗ[R] B' →ₗ[R] X :=
  { toFun := fun x ↦ { toFun := fun b' ↦ r x (φ b'),
                       map_add' := fun _ _ ↦ by rw [map_add, map_add],
                       map_smul' := fun _ _ ↦ by rw [map_smul, map_smul]; rfl },
    map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp,
    map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp }

@[simp] theorem pullLeft_apply (φ : B' →ₙₐ[R] B) (l : B →ₗ[R] X →ₗ[R] X) (b' : B') (x : X) :
    pullLeft φ l b' x = l (φ b') x := rfl

@[simp] theorem pullRight_apply (φ : B' →ₙₐ[R] B) (r : X →ₗ[R] B →ₗ[R] X) (x : X) (b' : B') :
    pullRight φ r x b' = r x (φ b') := rfl
end PullAction
end DerivedActionAndBijection
end NonAssocSemidirect

/-! ### 3. Natural bijection between split extension classes and derived actions -/

namespace NonAssocVarietyCat
universe v u
variable {R : Type u} [CommRing R] {I : Set (Σ k : ℕ, FreeNonUnitalNonAssocAlgebra R (Fin k))}
/-- Split short exact sequence `0 → X → A ⇄ B → 0` in `NonAssocVarietyCat R I` over `B` by `X`. -/
structure SplitExtOver (B X : NonAssocVarietyCat.{v} R I) where
  /-- Middle algebra `A` in `NonAssocVarietyCat R I`. -/ A : NonAssocVarietyCat.{v} R I
  /-- Kernel inclusion `X ⟶ A`. -/ k : X ⟶ A
  /-- Split epimorphism `A ⟶ B`. -/ f : A ⟶ B
  /-- Splitting section `B ⟶ A`. -/ s : B ⟶ A
  /-- Exactness and splitting witness. -/ exact : IsSplitShortExact k f s

namespace SplitExtOver
variable {B X : NonAssocVarietyCat.{v} R I}
/-- Underlying `SplitShortExact (NonAssocAlgCat R)` of `E : SplitExtOver B X`. -/
noncomputable def toAlgSplitExt (E : SplitExtOver B X) : SplitShortExact (NonAssocAlgCat.{v} R) :=
  (isSplitShortExact_hom R I E.exact).toSplitShortExact

@[simp] theorem toAlgSplitExt_K (E : SplitExtOver B X) : E.toAlgSplitExt.K = X.obj := rfl

@[simp] theorem toAlgSplitExt_A (E : SplitExtOver B X) : E.toAlgSplitExt.A = E.A.obj := rfl

@[simp] theorem toAlgSplitExt_B (E : SplitExtOver B X) : E.toAlgSplitExt.B = B.obj := rfl

@[simp] theorem toAlgSplitExt_k (E : SplitExtOver B X) : E.toAlgSplitExt.k = E.k.hom := rfl

@[simp] theorem toAlgSplitExt_f (E : SplitExtOver B X) : E.toAlgSplitExt.f = E.f.hom := rfl

@[simp] theorem toAlgSplitExt_s (E : SplitExtOver B X) : E.toAlgSplitExt.s = E.s.hom := rfl

/-- Left derived action `B.obj →ₗ[R] X.obj →ₗ[R] X.obj` of `E : SplitExtOver B X`. -/
noncomputable def derivedLeft (E : SplitExtOver B X) : B.obj →ₗ[R] X.obj →ₗ[R] X.obj :=
  E.toAlgSplitExt.derivedLeft

/-- Right derived action `X.obj →ₗ[R] B.obj →ₗ[R] X.obj` of `E : SplitExtOver B X`. -/
noncomputable def derivedRight (E : SplitExtOver B X) : X.obj →ₗ[R] B.obj →ₗ[R] X.obj :=
  E.toAlgSplitExt.derivedRight

/-- Isomorphism relation on `SplitExtOver B X` via `e : E₁.A ≅ E₂.A` fixing `X` and `B`. -/
def IsIso (E₁ E₂ : SplitExtOver B X) : Prop :=
  ∃ e : E₁.A ≅ E₂.A, E₁.k ≫ e.hom = E₂.k ∧ e.hom ≫ E₂.f = E₁.f ∧ E₁.s ≫ e.hom = E₂.s

theorem isIso_iff (E₁ E₂ : SplitExtOver B X) : IsIso E₁ E₂ ↔
    ∃ e : E₁.A ≅ E₂.A, E₁.k ≫ e.hom = E₂.k ∧ e.hom ≫ E₂.f = E₁.f ∧ E₁.s ≫ e.hom = E₂.s := Iff.rfl

/-- Equivalence relation `Setoid (SplitExtOver B X)` induced by `IsIso`. -/
def setoid (B X : NonAssocVarietyCat.{v} R I) : Setoid (SplitExtOver B X) where
  r := IsIso
  iseqv :=
    ⟨fun E ↦ ⟨Iso.refl E.A, Category.comp_id _, Category.id_comp _, Category.comp_id _⟩,
     fun ⟨e, hk, hf, hs⟩ ↦ ⟨e.symm,
       by rw [Iso.symm_hom, ← hk, Category.assoc, e.hom_inv_id, Category.comp_id],
       by rw [Iso.symm_hom, ← hf, ← Category.assoc, e.inv_hom_id, Category.id_comp],
       by rw [Iso.symm_hom, ← hs, Category.assoc, e.hom_inv_id, Category.comp_id]⟩,
     fun ⟨e₁, hk₁, hf₁, hs₁⟩ ⟨e₂, hk₂, hf₂, hs₂⟩ ↦ ⟨e₁ ≪≫ e₂,
       by rw [Iso.trans_hom, ← Category.assoc, hk₁, hk₂],
       by rw [Iso.trans_hom, Category.assoc, hf₂, hf₁],
       by rw [Iso.trans_hom, ← Category.assoc, hs₁, hs₂]⟩⟩

/-- Construct a `SplitExtOver B X` from a derived action `(l, r)` in `NonAssocVarietyCat R I`. -/
noncomputable def ofDerivedAction (l : B.obj →ₗ[R] X.obj →ₗ[R] X.obj)
    (r : X.obj →ₗ[R] B.obj →ₗ[R] X.obj) (h : NonAssocSemidirect.IsDerivedAction I l r) :
    SplitExtOver B X :=
  ⟨NonAssocVarietyCat.of R I (NonAssocSemidirect B.obj X.obj l r)
    ((NonAssocSemidirect.isDerivedAction_iff_satisfiesIdentities I l r).mp h),
   homMk R I (NonAssocAlgCat.ofHom (NonAssocSemidirect.inr l r)),
   homMk R I (NonAssocAlgCat.ofHom (NonAssocSemidirect.fstHom l r)),
   homMk R I (NonAssocAlgCat.ofHom (NonAssocSemidirect.inl l r)),
   isSplitShortExact_of_hom R I (NonAssocSemidirect.splitExt l r).isSplitShortExact⟩

/-- The derived actions `(E.derivedLeft, E.derivedRight)` satisfy `IsDerivedAction I`. -/
theorem isDerivedAction_derived (E : SplitExtOver B X) :
    NonAssocSemidirect.IsDerivedAction I E.derivedLeft E.derivedRight :=
  ⟨E.toAlgSplitExt, Iso.refl _, Iso.refl _, E.A.property, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

@[simp] theorem ofDerivedAction_derivedLeft (l : B.obj →ₗ[R] X.obj →ₗ[R] X.obj)
    (r : X.obj →ₗ[R] B.obj →ₗ[R] X.obj) (h : NonAssocSemidirect.IsDerivedAction I l r) :
    (ofDerivedAction l r h).derivedLeft = l :=
  LinearMap.ext fun b ↦ LinearMap.ext fun x ↦ congr_arg NonAssocSemidirect.snd
    (((ofDerivedAction l r h).toAlgSplitExt.k_derivedLeft b x).trans
      (NonAssocSemidirect.inl_mul_inr b x))

@[simp] theorem ofDerivedAction_derivedRight (l : B.obj →ₗ[R] X.obj →ₗ[R] X.obj)
    (r : X.obj →ₗ[R] B.obj →ₗ[R] X.obj) (h : NonAssocSemidirect.IsDerivedAction I l r) :
    (ofDerivedAction l r h).derivedRight = r :=
  LinearMap.ext fun x ↦ LinearMap.ext fun b ↦ congr_arg NonAssocSemidirect.snd
    (((ofDerivedAction l r h).toAlgSplitExt.k_derivedRight x b).trans
      (NonAssocSemidirect.inr_mul_inl x b))

/-- Every `E : SplitExtOver B X` is isomorphic to `ofDerivedAction E.derivedLeft E.derivedRight`. -/
theorem isIso_ofDerivedAction (E : SplitExtOver B X) :
    IsIso (ofDerivedAction E.derivedLeft E.derivedRight E.isDerivedAction_derived) E := by
  let θ := E.toAlgSplitExt.splitExtIso
  refine ⟨⟨homMk R I θ.hom.τA, homMk R I θ.inv.τA,
      hom_ext R I (congr_arg SplitShortExact.Hom.τA θ.hom_inv_id),
      hom_ext R I (congr_arg SplitShortExact.Hom.τA θ.inv_hom_id)⟩,
    hom_ext R I ?_, hom_ext R I ?_, hom_ext R I ?_⟩
  · have h := θ.hom.comm_k; rw [show θ.hom.τK = 𝟙 X.obj from rfl] at h
    exact (Category.id_comp _).symm.trans h |>.symm
  · have h := θ.hom.comm_f; rw [show θ.hom.τB = 𝟙 B.obj from rfl] at h
    exact h.trans (Category.comp_id _)
  · have h := θ.hom.comm_s; rw [show θ.hom.τB = 𝟙 B.obj from rfl] at h
    exact (Category.id_comp _).symm.trans h |>.symm

/-- Two split extensions of `B` by `X` in `NonAssocVarietyCat R I` are isomorphic iff their derived
actions coincide. -/
theorem isIso_iff_derived_eq (E₁ E₂ : SplitExtOver B X) :
    IsIso E₁ E₂ ↔ E₁.derivedLeft = E₂.derivedLeft ∧ E₁.derivedRight = E₂.derivedRight := by
  refine ⟨fun ⟨e, hk, hf, hs⟩ ↦ ?_, fun ⟨hl, hr⟩ ↦ ?_⟩
  · let φ : E₁.toAlgSplitExt ⟶ E₂.toAlgSplitExt :=
      { τK := 𝟙 X.obj, τA := e.hom.hom, τB := 𝟙 B.obj,
        comm_k := by simpa using (congr_arg InducedCategory.Hom.hom hk).symm,
        comm_f := by simpa using congr_arg InducedCategory.Hom.hom hf,
        comm_s := by simpa using (congr_arg InducedCategory.Hom.hom hs).symm }
    exact ⟨LinearMap.ext fun b ↦ LinearMap.ext fun x ↦ SplitShortExact.hom_derivedLeft φ b x,
      LinearMap.ext fun x ↦ LinearMap.ext fun b ↦ SplitShortExact.hom_derivedRight φ x b⟩
  · have aux : ∀ {l₁ l₂ : B.obj →ₗ[R] X.obj →ₗ[R] X.obj} {r₁ r₂ : X.obj →ₗ[R] B.obj →ₗ[R] X.obj}
        (h₁ : NonAssocSemidirect.IsDerivedAction I l₁ r₁)
        (h₂ : NonAssocSemidirect.IsDerivedAction I l₂ r₂),
        l₁ = l₂ → r₁ = r₂ → IsIso (ofDerivedAction l₁ r₁ h₁) (ofDerivedAction l₂ r₂ h₂) := by
      rintro _ _ _ _ _ _ rfl rfl; exact (setoid B X).iseqv.refl _
    exact (setoid B X).iseqv.trans ((setoid B X).iseqv.symm (isIso_ofDerivedAction E₁))
      ((setoid B X).iseqv.trans (aux E₁.isDerivedAction_derived E₂.isDerivedAction_derived hl hr)
        (isIso_ofDerivedAction E₂))

/-- Pullback of `E : SplitExtOver B X` along `φ : B' ⟶ B` in `NonAssocVarietyCat R I`. -/
noncomputable def pullbackAlong {B' : NonAssocVarietyCat.{v} R I} (φ : B' ⟶ B)
    (E : SplitExtOver B X) : SplitExtOver B' X :=
  ⟨pullback E.f φ, pullback.lift E.k 0 (by simp [E.exact.w]), pullback.snd E.f φ,
    pullback.lift (φ ≫ E.s) (𝟙 B') (by simp [E.exact.sec]),
    (E.exact.toSplitShortExact.pullbackAlong φ).isSplitShortExact⟩

/-- Pulling back `E : SplitExtOver B X` along `φ : B' ⟶ B` precomposes its derived actions with
`φ`. -/
theorem derivedAction_pullbackAlong {B' : NonAssocVarietyCat.{v} R I} (φ : B' ⟶ B)
    (E : SplitExtOver B X) :
    (E.pullbackAlong φ).derivedLeft = NonAssocSemidirect.pullLeft φ.hom.hom E.derivedLeft ∧
    (E.pullbackAlong φ).derivedRight = NonAssocSemidirect.pullRight φ.hom.hom E.derivedRight := by
  let ψ : (E.pullbackAlong φ).toAlgSplitExt ⟶ E.toAlgSplitExt :=
    { τK := 𝟙 X.obj, τA := (pullback.fst E.f φ).hom, τB := φ.hom,
      comm_k := (Category.id_comp _).trans (congr_arg InducedCategory.Hom.hom
        (show E.k = pullback.lift E.k 0 _ ≫ pullback.fst E.f φ by simp)),
      comm_f := congr_arg InducedCategory.Hom.hom (pullback.condition (f := E.f) (g := φ)),
      comm_s := congr_arg InducedCategory.Hom.hom
        (show φ ≫ E.s = pullback.lift (φ ≫ E.s) (𝟙 B') _ ≫ pullback.fst E.f φ by simp) }
  exact ⟨LinearMap.ext fun b' ↦ LinearMap.ext fun x ↦ SplitShortExact.hom_derivedLeft ψ b' x,
    LinearMap.ext fun x ↦ LinearMap.ext fun b' ↦ SplitShortExact.hom_derivedRight ψ x b'⟩

/-- Natural bijection between isomorphism classes of split extensions of `B` by `X` in
`NonAssocVarietyCat R I` and derived actions of `B` on `X` in `NonAssocVarietyCat R I`. -/
noncomputable def equivDerivedAction (B X : NonAssocVarietyCat.{v} R I) :
    Quotient (setoid B X) ≃
      { lr : (B.obj →ₗ[R] X.obj →ₗ[R] X.obj) × (X.obj →ₗ[R] B.obj →ₗ[R] X.obj) //
        NonAssocSemidirect.IsDerivedAction I lr.1 lr.2 } where
  toFun := Quotient.lift (fun E ↦ ⟨(E.derivedLeft, E.derivedRight), E.isDerivedAction_derived⟩)
    fun E₁ E₂ h ↦ Subtype.ext (Prod.ext ((isIso_iff_derived_eq E₁ E₂).mp h).1
      ((isIso_iff_derived_eq E₁ E₂).mp h).2)
  invFun lr := Quotient.mk (setoid B X) (ofDerivedAction lr.val.1 lr.val.2 lr.property)
  left_inv q := Quotient.inductionOn q fun E ↦ Quotient.sound (isIso_ofDerivedAction E)
  right_inv lr := Subtype.ext (Prod.ext (ofDerivedAction_derivedLeft lr.val.1 lr.val.2 lr.property)
    (ofDerivedAction_derivedRight lr.val.1 lr.val.2 lr.property))

/-- Pullback naturality of `equivDerivedAction` along `φ : B' ⟶ B` in `NonAssocVarietyCat R I`. -/
theorem equivDerivedAction_pullbackAlong {B' : NonAssocVarietyCat.{v} R I} (φ : B' ⟶ B)
    (E : SplitExtOver B X) :
    (equivDerivedAction B' X (Quotient.mk (setoid B' X) (E.pullbackAlong φ))).val =
      (NonAssocSemidirect.pullLeft φ.hom.hom (equivDerivedAction B X (Quotient.mk _ E)).val.1,
       NonAssocSemidirect.pullRight φ.hom.hom (equivDerivedAction B X (Quotient.mk _ E)).val.2) :=
  Prod.ext (derivedAction_pullbackAlong φ E).1 (derivedAction_pullbackAlong φ E).2
end SplitExtOver
end NonAssocVarietyCat

/-! ### 4. Mixed tuples and operadic semidirect identity criterion -/

namespace NonAssocSemidirect
section MixedTuples
variable {R : Type*} [CommRing R] {B X : Type*}
  [NonUnitalNonAssocRing B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]
  [NonUnitalNonAssocRing X] [Module R X] [IsScalarTower R X X] [SMulCommClass R X X]
  {l : B →ₗ[R] X →ₗ[R] X} {r : X →ₗ[R] B →ₗ[R] X}
/-- A tuple `a : Fin k → B ⋉ X` is mixed if all entries lie in `inl B ∪ inr X` and both occur. -/
def IsMixedTuple {k : ℕ} (a : Fin k → NonAssocSemidirect B X l r) : Prop :=
  (∀ i, (∃ b : B, a i = inl l r b) ∨ (∃ x : X, a i = inr l r x)) ∧
  (∃ i, ∃ b : B, a i = inl l r b) ∧ (∃ j, ∃ x : X, a j = inr l r x)

@[grind =] theorem isMixedTuple_iff {k : ℕ} {a : Fin k → NonAssocSemidirect B X l r} :
    IsMixedTuple a ↔ (∀ i, (∃ b : B, a i = inl l r b) ∨ (∃ x : X, a i = inr l r x)) ∧
      (∃ i, ∃ b : B, a i = inl l r b) ∧ (∃ j, ∃ x : X, a j = inr l r x) := Iff.rfl

private def choiceTuple {k : ℕ} (a : Fin k → NonAssocSemidirect B X l r) (c : Fin k → Bool) :
    Fin k → NonAssocSemidirect B X l r :=
  fun i ↦ if c i then inl l r (a i).fst else inr l r (a i).snd

private lemma eval_eq_sum_choiceTuple {k : ℕ} {p : FreeNonUnitalNonAssocAlgebra R (Fin k)}
    (hp : IsMultilinear p) (a : Fin k → NonAssocSemidirect B X l r) :
    eval a p = ∑ c : Fin k → Bool, eval (choiceTuple a c) p := by
  let sel (u : Fin k → NonAssocSemidirect B X l r) (i : Fin k) (b : Bool) :=
    if b then inl l r (u i).fst else inr l r (u i).snd
  have hgen : ∀ (m : ℕ) (_ : m ≤ k) (u v : Fin k → NonAssocSemidirect B X l r),
      eval (fun i : Fin k ↦ if i.val < m then u i else v i) p =
        ∑ c : Fin m → Bool, eval (fun i : Fin k ↦
          if h : i.val < m then sel u i (c ⟨i.val, h⟩) else v i) p := by
    intro m; induction m with
    | zero =>
      intro _ u v
      have huniq : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
        ext c; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subsingleton.elim c Fin.elim0
      rw [huniq, Finset.sum_singleton]; congr 1
    | succ m ih =>
      intro hm u v; let idx : Fin k := ⟨m, hm⟩
      let base : Fin k → NonAssocSemidirect B X l r := fun i ↦ if i.val < m then u i else v i
      have hupd : (fun i : Fin k ↦ if i.val < m + 1 then u i else v i) =
          Function.update base idx (inl l r (u idx).fst + inr l r (u idx).snd) := by
        funext i; by_cases hi : i = idx
        · subst hi; simp only [idx, lt_add_iff_pos_right, zero_lt_one, ↓reduceIte,
            Function.update_self]; exact eq_inl_add_inr _
        · have : i.val ≠ m := fun heq ↦ hi (Fin.ext heq)
          simp [Function.update_of_ne hi, base, show (i.val < m + 1) ↔ (i.val < m) by omega]
      have hstep (z : NonAssocSemidirect B X l r) : Function.update base idx z =
          fun i ↦ if i.val < m then u i else Function.update v idx z i := by
        funext i; by_cases hi : i = idx <;> simp [hi, idx, base]
      rw [hupd, hp.eval_update_add, hstep, hstep,
        ih (Nat.le_of_succ_le hm), ih (Nat.le_of_succ_le hm)]
      let snocB (c : Fin m → Bool) (b : Bool) : Fin (m + 1) → Bool :=
        fun j ↦ if hj : j.val < m then c ⟨j.val, hj⟩ else b
      have hsplit : ∑ c : Fin (m + 1) → Bool, eval (fun i : Fin k ↦
            if h : i.val < m + 1 then sel u i (c ⟨i.val, h⟩) else v i) p =
          (∑ c : Fin m → Bool, eval (fun i : Fin k ↦
            if h : i.val < m + 1 then sel u i (snocB c true ⟨i.val, h⟩) else v i) p) +
          (∑ c : Fin m → Bool, eval (fun i : Fin k ↦
            if h : i.val < m + 1 then sel u i (snocB c false ⟨i.val, h⟩) else v i) p) := by
        let e : (Fin m → Bool) × Bool ≃ (Fin (m + 1) → Bool) :=
          { toFun := fun q ↦ snocB q.1 q.2,
            invFun := fun f ↦
              (fun j ↦ f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, f ⟨m, Nat.lt_succ_self m⟩),
            left_inv := fun ⟨_, _⟩ ↦
              Prod.ext (funext fun j ↦ by simp [snocB, j.isLt]) (by simp [snocB]),
            right_inv := fun f ↦ funext fun j ↦ by
              by_cases hj : j.val < m; · simp [snocB, hj]
              · have hj' : j = ⟨m, Nat.lt_succ_self m⟩ :=
                  Fin.ext (Nat.eq_of_lt_succ_of_not_lt j.isLt hj)
                subst hj'; simp [snocB] }
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right, Fintype.sum_bool]; rfl
      have hbr (b : Bool) (c : Fin m → Bool) :
          (fun i : Fin k ↦ if h : i.val < m then sel u i (c ⟨i.val, h⟩)
            else Function.update v idx (sel u idx b) i) =
          (fun i : Fin k ↦ if h : i.val < m + 1 then sel u i (snocB c b ⟨i.val, h⟩) else v i) := by
        funext i; by_cases hi : i.val < m
        · simp only [hi, Nat.lt_succ_of_lt hi, ↓reduceDIte, snocB]
        · by_cases heq : i.val = m
          · have hij : i = idx := Fin.ext heq; subst hij; simp [idx, snocB]
          · simp [hi, show ¬ i.val < m + 1 by omega,
              Function.update_of_ne (fun h : i = idx ↦ heq (congr_arg Fin.val h))]
      rw [hsplit]
      exact congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun c _ ↦ congr_arg (eval · p) (hbr true c))
        (Finset.sum_congr rfl fun c _ ↦ congr_arg (eval · p) (hbr false c))
  have h := hgen k le_rfl a a
  rw [show (fun i : Fin k ↦ if i.val < k then a i else a i) = a from
    funext fun i ↦ by simp [i.isLt]] at h
  exact h.trans (Finset.sum_congr rfl fun c _ ↦ by
    congr 1; funext i; simp [choiceTuple, sel, i.isLt])

/-- For operadic `I` and `B, X` satisfying `I`, `B ⋉ X` satisfies `I` iff every `p ∈ I` vanishes
on all mixed tuples. -/
theorem satisfiesIdentities_iff_eval_mixed_eq_zero
    {I : Set (Σ k : ℕ, FreeNonUnitalNonAssocAlgebra R (Fin k))} (hI : IsOperadicSet I)
    (hB : SatisfiesIdentities I B) (hX : SatisfiesIdentities I X) :
    SatisfiesIdentities I (NonAssocSemidirect B X l r) ↔
      ∀ x ∈ I, ∀ a : Fin x.1 → NonAssocSemidirect B X l r, IsMixedTuple a → eval a x.2 = 0 := by
  refine ⟨fun h x hx a _ ↦ h x hx a, fun hmix x hx a ↦ ?_⟩
  rw [eval_eq_sum_choiceTuple (hI x hx) a]; refine Finset.sum_eq_zero fun c _ ↦ ?_
  by_cases hallT : ∀ i, c i = true
  · rw [show choiceTuple a c = inl l r ∘ (fun i ↦ (a i).fst) from
      funext fun i ↦ by simp [choiceTuple, hallT i], ← map_eval, hB x hx _, map_zero]
  · by_cases hallF : ∀ i, c i = false
    · rw [show choiceTuple a c = inr l r ∘ (fun i ↦ (a i).snd) from
        funext fun i ↦ by simp [choiceTuple, hallF i], ← map_eval, hX x hx _, map_zero]
    · push Not at hallT hallF; obtain ⟨j, hj⟩ := hallT; obtain ⟨i, hi⟩ := hallF
      refine hmix x hx (choiceTuple a c) ⟨fun t ↦ ?_,
        ⟨i, (a i).fst, by simp [choiceTuple, Bool.eq_true_of_not_eq_false hi]⟩,
        ⟨j, (a j).snd, by simp [choiceTuple, Bool.eq_false_of_not_eq_true hj]⟩⟩
      cases ht : c t
      · exact Or.inr ⟨(a t).snd, by simp [choiceTuple, ht]⟩
      · exact Or.inl ⟨(a t).fst, by simp [choiceTuple, ht]⟩
end MixedTuples
end NonAssocSemidirect

/-! ### 5. `λ/μ`-rules, mixed semidirect conditions, and the `ε = ±1` specialization -/

namespace FreeNonUnitalNonAssocAlgebra
section LambdaMu
variable (R : Type*) [CommRing R]
/-- Coefficients `(λ, μ) : (Fin 8 → R) × (Fin 8 → R)` of the `λ/μ`-rules for Orzech varieties. -/
@[ext] structure LambdaMuRules where
  /-- Coefficients `λ₁, …, λ₈` expressing `x * (y * z)`. -/ lam : Fin 8 → R
  /-- Coefficients `μ₁, …, μ₈` expressing `(y * z) * x`. -/ mu : Fin 8 → R

/-- The eight degree-3 monomials `(xy)z, (yx)z, z(xy), z(yx), (xz)y, (zx)y, y(xz), y(zx)`. -/
noncomputable def lambdaMuBasisTerm : Fin 8 → FreeNonUnitalNonAssocAlgebra R (Fin 3)
  | 0 => (of R 0 * of R 1) * of R 2 | 1 => (of R 1 * of R 0) * of R 2
  | 2 => of R 2 * (of R 0 * of R 1) | 3 => of R 2 * (of R 1 * of R 0)
  | 4 => (of R 0 * of R 2) * of R 1 | 5 => (of R 2 * of R 0) * of R 1
  | 6 => of R 1 * (of R 0 * of R 2) | 7 => of R 1 * (of R 2 * of R 0)
variable {R}
/-- Evaluation of the eight `λ/μ` basis terms at `(x, y, z) : A × A × A`. -/
def lambdaMuBasisEval {A : Type*} [Mul A] (x y z : A) : Fin 8 → A
  | 0 => (x * y) * z | 1 => (y * x) * z | 2 => z * (x * y) | 3 => z * (y * x)
  | 4 => (x * z) * y | 5 => (z * x) * y | 6 => y * (x * z) | 7 => y * (z * x)

@[simp] theorem eval_lambdaMuBasisTerm {A : Type*} [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] (a : Fin 3 → A) (j : Fin 8) :
    eval a (lambdaMuBasisTerm R j) = lambdaMuBasisEval (a 0) (a 1) (a 2) j := by
  fin_cases j <;> simp [lambdaMuBasisTerm, lambdaMuBasisEval]

/-- The `λ`-rule polynomial `x * (y * z) - ∑ j, λ_j * term_j(x, y, z)`. -/
noncomputable def lambdaRulePoly (rules : LambdaMuRules R) :
    FreeNonUnitalNonAssocAlgebra R (Fin 3) :=
  of R 0 * (of R 1 * of R 2) - ∑ j : Fin 8, rules.lam j • lambdaMuBasisTerm R j

/-- The `μ`-rule polynomial `(y * z) * x - ∑ j, μ_j * term_j(x, y, z)`. -/
noncomputable def muRulePoly (rules : LambdaMuRules R) : FreeNonUnitalNonAssocAlgebra R (Fin 3) :=
  (of R 1 * of R 2) * of R 0 - ∑ j : Fin 8, rules.mu j • lambdaMuBasisTerm R j

/-- The two-element identity set `{λ-rule, μ-rule}` associated with `rules : LambdaMuRules R`. -/
noncomputable def LambdaMuRules.identities (rules : LambdaMuRules R) :
    Set (Σ k : ℕ, FreeNonUnitalNonAssocAlgebra R (Fin k)) :=
  {⟨3, lambdaRulePoly rules⟩, ⟨3, muRulePoly rules⟩}

private lemma isMultilinear_triple_r (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    IsMultilinear (of R a * (of R b * of R c)) := by
  have h1 : (of R a : FreeNonUnitalNonAssocAlgebra R (Fin 3)) * (of R b * of R c) =
      MonoidAlgebra.single (FreeMagma.of a * (FreeMagma.of b * FreeMagma.of c)) 1 := by
    change MonoidAlgebra.single _ 1 * (MonoidAlgebra.single _ 1 * MonoidAlgebra.single _ 1) = _
    simp [MonoidAlgebra.single_mul_single]
  exact h1 ▸ isMultilinear_single
    (fun j ↦ by fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases j <;> simp_all) _

private lemma isMultilinear_triple_l (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    IsMultilinear ((of R a * of R b) * of R c) := by
  have h1 : ((of R a : FreeNonUnitalNonAssocAlgebra R (Fin 3)) * of R b) * of R c =
      MonoidAlgebra.single ((FreeMagma.of a * FreeMagma.of b) * FreeMagma.of c) 1 := by
    change (MonoidAlgebra.single _ 1 * MonoidAlgebra.single _ 1) * MonoidAlgebra.single _ 1 = _
    simp [MonoidAlgebra.single_mul_single]
  exact h1 ▸ isMultilinear_single
    (fun j ↦ by fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases j <;> simp_all) _

/-- Each of the eight `λ/μ` basis terms is multilinear. -/
theorem isMultilinear_lambdaMuBasisTerm (j : Fin 8) : IsMultilinear (lambdaMuBasisTerm R j) := by
  fin_cases j <;> dsimp [lambdaMuBasisTerm]
  exacts [isMultilinear_triple_l 0 1 2 (by decide) (by decide) (by decide),
    isMultilinear_triple_l 1 0 2 (by decide) (by decide) (by decide),
    isMultilinear_triple_r 2 0 1 (by decide) (by decide) (by decide),
    isMultilinear_triple_r 2 1 0 (by decide) (by decide) (by decide),
    isMultilinear_triple_l 0 2 1 (by decide) (by decide) (by decide),
    isMultilinear_triple_l 2 0 1 (by decide) (by decide) (by decide),
    isMultilinear_triple_r 1 0 2 (by decide) (by decide) (by decide),
    isMultilinear_triple_r 1 2 0 (by decide) (by decide) (by decide)]

/-- Every `lambdaRulePoly` is multilinear. -/
theorem isMultilinear_lambdaRulePoly (rules : LambdaMuRules R) :
    IsMultilinear (lambdaRulePoly rules) :=
  (isMultilinear_triple_r 0 1 2 (by decide) (by decide) (by decide)).sub
    (isMultilinear_sum Finset.univ _ fun j _ ↦ (isMultilinear_lambdaMuBasisTerm j).smul _)

/-- Every `muRulePoly` is multilinear. -/
theorem isMultilinear_muRulePoly (rules : LambdaMuRules R) : IsMultilinear (muRulePoly rules) :=
  (isMultilinear_triple_l 1 2 0 (by decide) (by decide) (by decide)).sub
    (isMultilinear_sum Finset.univ _ fun j _ ↦ (isMultilinear_lambdaMuBasisTerm j).smul _)

/-- `rules.identities` is an operadic identity set. -/
theorem isOperadicSet_lambdaMuRules (rules : LambdaMuRules R) : IsOperadicSet rules.identities := by
  rintro x (rfl | rfl); exacts [isMultilinear_lambdaRulePoly rules, isMultilinear_muRulePoly rules]

theorem satisfiesIdentities_lambdaMuRules_iff {A : Type*} [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] (rules : LambdaMuRules R) :
    SatisfiesIdentities rules.identities A ↔
      (∀ x y z : A, x * (y * z) = ∑ j : Fin 8, rules.lam j • lambdaMuBasisEval x y z j) ∧
      (∀ x y z : A, (y * z) * x = ∑ j : Fin 8, rules.mu j • lambdaMuBasisEval x y z j) := by
  rw [LambdaMuRules.identities, satisfiesIdentities_insert_iff, satisfiesIdentities_singleton_iff]
  refine and_congr ⟨fun h x y z ↦ by simpa [lambdaRulePoly, sub_eq_zero] using h ![x, y, z],
      fun h a ↦ by simp [lambdaRulePoly, h (a 0) (a 1) (a 2)]⟩
    ⟨fun h x y z ↦ by simpa [muRulePoly, sub_eq_zero] using h ![x, y, z],
      fun h a ↦ by simp [muRulePoly, h (a 0) (a 1) (a 2)]⟩

/-- `(anti-)commutative` `ε`-reduced `λ/μ`-rules (`x(yz) = α(xy)z + β(xz)y`). -/
def LambdaMuRules.ofEpsComm (ε α β : R) : LambdaMuRules R where
  lam | 0 => α | 4 => β | _ => 0
  mu  | 0 => ε * α | 4 => ε * β | _ => 0

theorem satisfiesIdentities_ofEpsComm_iff {A : Type*} [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] (ε α β : R) :
    SatisfiesIdentities (LambdaMuRules.ofEpsComm ε α β).identities A ↔
      (∀ x y z : A, x * (y * z) = α • ((x * y) * z) + β • ((x * z) * y)) ∧
      (∀ x y z : A, (y * z) * x = (ε * α) • ((x * y) * z) + (ε * β) • ((x * z) * y)) := by
  rw [satisfiesIdentities_lambdaMuRules_iff]
  simp [LambdaMuRules.ofEpsComm, Fin.sum_univ_eight, lambdaMuBasisEval]

/-- If `y * x = ε • (x * y)` with `ε * ε = 1` and `A` satisfies `rules`, then `A` satisfies
`LambdaMuRules.ofEpsComm ε α β` with `α = λ₁ + ελ₂ + ελ₃ + λ₄`, `β = λ₅ + ελ₆ + ελ₇ + λ₈`. -/
theorem satisfiesIdentities_ofEpsComm_of_epsComm {A : Type*} [NonUnitalNonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] {ε : R} (hε : ε * ε = 1)
    (hcomm : ∀ x y : A, y * x = ε • (x * y)) {rules : LambdaMuRules R}
    (hR : SatisfiesIdentities rules.identities A) :
    let α := rules.lam 0 + ε * rules.lam 1 + ε * rules.lam 2 + rules.lam 3
    let β := rules.lam 4 + ε * rules.lam 5 + ε * rules.lam 6 + rules.lam 7
    SatisfiesIdentities (LambdaMuRules.ofEpsComm ε α β).identities A := by
  dsimp only; rw [satisfiesIdentities_ofEpsComm_iff]
  have hlam := (satisfiesIdentities_lambdaMuRules_iff rules).mp hR |>.1
  have h1 : ∀ x y z : A, x * (y * z) =
      (rules.lam 0 + ε * rules.lam 1 + ε * rules.lam 2 + rules.lam 3) • ((x * y) * z) +
      (rules.lam 4 + ε * rules.lam 5 + ε * rules.lam 6 + rules.lam 7) • ((x * z) * y) := by
    intro x y z; have h0 := hlam x y z; rw [Fin.sum_univ_eight] at h0
    have e1 : (y * x) * z = ε • ((x * y) * z) := by rw [hcomm x y, smul_mul_assoc]
    have e3 : z * (y * x) = (x * y) * z := by
      rw [hcomm x y, mul_smul_comm, hcomm (x * y) z, smul_smul, hε, one_smul]
    have e5 : (z * x) * y = ε • ((x * z) * y) := by rw [hcomm x z, smul_mul_assoc]
    have e7 : y * (z * x) = (x * z) * y := by
      rw [hcomm x z, mul_smul_comm, hcomm (x * z) y, smul_smul, hε, one_smul]
    simp only [lambdaMuBasisEval, e1, hcomm (x * y) z, e3, e5, hcomm (x * z) y, e7,
      smul_smul, add_smul] at h0 ⊢
    rw [h0]; simp only [mul_comm ε]; abel
  exact ⟨h1, fun x y z ↦ by rw [hcomm x (y * z), h1 x y z, smul_add, smul_smul, smul_smul]⟩

/-- Commutative specialization (`ε = 1`) of the `λ/μ`-rule reduction. -/
theorem satisfiesIdentities_ofEpsComm_of_comIdentities {A : Type*} [NonUnitalNonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (hC : SatisfiesIdentities (comIdentities R) A) {rules : LambdaMuRules R}
    (hR : SatisfiesIdentities rules.identities A) :
    let α := rules.lam 0 + rules.lam 1 + rules.lam 2 + rules.lam 3
    let β := rules.lam 4 + rules.lam 5 + rules.lam 6 + rules.lam 7
    SatisfiesIdentities (LambdaMuRules.ofEpsComm 1 α β).identities A := by
  simpa only [one_mul] using satisfiesIdentities_ofEpsComm_of_epsComm (ε := (1 : R)) (one_mul 1)
    (fun x y ↦ by rw [one_smul]; exact satisfiesIdentities_comIdentities_iff.mp hC y x) hR

/-- Anti-commutative specialization (`ε = -1`) of the `λ/μ`-rule reduction. -/
theorem satisfiesIdentities_ofEpsComm_of_acomIdentities {A : Type*} [NonUnitalNonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (hA : SatisfiesIdentities (acomIdentities R) A) {rules : LambdaMuRules R}
    (hR : SatisfiesIdentities rules.identities A) :
    let α := rules.lam 0 - rules.lam 1 - rules.lam 2 + rules.lam 3
    let β := rules.lam 4 - rules.lam 5 - rules.lam 6 + rules.lam 7
    SatisfiesIdentities (LambdaMuRules.ofEpsComm (-1) α β).identities A := by
  have h := satisfiesIdentities_ofEpsComm_of_epsComm (ε := (-1 : R)) (by ring)
    (fun x y ↦ by
      rw [neg_one_smul]
      exact eq_neg_of_add_eq_zero_left (satisfiesIdentities_acomIdentities_iff.mp hA y x)) hR
  simpa only [show rules.lam 0 + -1 * rules.lam 1 + -1 * rules.lam 2 + rules.lam 3 =
      rules.lam 0 - rules.lam 1 - rules.lam 2 + rules.lam 3 by ring,
    show rules.lam 4 + -1 * rules.lam 5 + -1 * rules.lam 6 + rules.lam 7 =
      rules.lam 4 - rules.lam 5 - rules.lam 6 + rules.lam 7 by ring] using h
end LambdaMu
end FreeNonUnitalNonAssocAlgebra

namespace NonAssocSemidirect
section CorollaryLambdaMu
variable {R : Type*} [CommRing R] {B X : Type*}
  [NonUnitalNonAssocRing B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]
  [NonUnitalNonAssocRing X] [Module R X] [IsScalarTower R X X] [SMulCommClass R X X]
  {l : B →ₗ[R] X →ₗ[R] X} {r : X →ₗ[R] B →ₗ[R] X}
/-- Both `lambdaRulePoly rules` and `muRulePoly rules` vanish at `(u, v, w)` in `B ⋉ X`. -/
def VanishesOnLambdaMu (rules : LambdaMuRules R) (u v w : NonAssocSemidirect B X l r) : Prop :=
  eval ![u, v, w] (lambdaRulePoly rules) = 0 ∧ eval ![u, v, w] (muRulePoly rules) = 0

@[simp, grind =] theorem vanishesOnLambdaMu_iff (rules : LambdaMuRules R)
    (u v w : NonAssocSemidirect B X l r) : VanishesOnLambdaMu rules u v w ↔
      eval ![u, v, w] (lambdaRulePoly rules) = 0 ∧ eval ![u, v, w] (muRulePoly rules) = 0 := Iff.rfl

/-- The 12 mixed `λ/μ`-identities for `(B, X, l, r)` across all six mixed triples. -/
def SatisfiesSemidirectConditions (rules : LambdaMuRules R)
    (l : B →ₗ[R] X →ₗ[R] X) (r : X →ₗ[R] B →ₗ[R] X) : Prop :=
  (∀ b : B, ∀ x x' : X,
    VanishesOnLambdaMu rules (inl l r b) (inr l r x) (inr l r x') ∧
    VanishesOnLambdaMu rules (inr l r x) (inr l r x') (inl l r b) ∧
    VanishesOnLambdaMu rules (inr l r x) (inl l r b) (inr l r x')) ∧
  (∀ b b' : B, ∀ x : X,
    VanishesOnLambdaMu rules (inr l r x) (inl l r b) (inl l r b') ∧
    VanishesOnLambdaMu rules (inl l r b) (inl l r b') (inr l r x) ∧
    VanishesOnLambdaMu rules (inl l r b) (inr l r x) (inl l r b'))

theorem satisfiesSemidirectConditions_iff (rules : LambdaMuRules R)
    (l : B →ₗ[R] X →ₗ[R] X) (r : X →ₗ[R] B →ₗ[R] X) :
    SatisfiesSemidirectConditions rules l r ↔
      (∀ b : B, ∀ x x' : X,
        VanishesOnLambdaMu rules (inl l r b) (inr l r x) (inr l r x') ∧
        VanishesOnLambdaMu rules (inr l r x) (inr l r x') (inl l r b) ∧
        VanishesOnLambdaMu rules (inr l r x) (inl l r b) (inr l r x')) ∧
      (∀ b b' : B, ∀ x : X,
        VanishesOnLambdaMu rules (inr l r x) (inl l r b) (inl l r b') ∧
        VanishesOnLambdaMu rules (inl l r b) (inl l r b') (inr l r x) ∧
        VanishesOnLambdaMu rules (inl l r b) (inr l r x) (inl l r b')) := Iff.rfl

/-- If `B` and `X` satisfy `rules.identities`, then `B ⋉ X` satisfies `rules.identities` iff
`SatisfiesSemidirectConditions rules l r` holds. -/
theorem satisfiesIdentities_semidirect_iff (rules : LambdaMuRules R)
    (hB : SatisfiesIdentities rules.identities B) (hX : SatisfiesIdentities rules.identities X) :
    SatisfiesIdentities rules.identities (NonAssocSemidirect B X l r) ↔
      SatisfiesSemidirectConditions rules l r := by
  rw [satisfiesIdentities_iff_eval_mixed_eq_zero (isOperadicSet_lambdaMuRules rules) hB hX]
  have hmk {u v w : NonAssocSemidirect B X l r} (hm : IsMixedTuple ![u, v, w])
      (h : ∀ x ∈ rules.identities, ∀ a : Fin x.1 → _, IsMixedTuple a → eval a x.2 = 0) :
      VanishesOnLambdaMu rules u v w := ⟨h _ (Or.inl rfl) _ hm, h _ (Or.inr rfl) _ hm⟩
  refine ⟨fun h ↦ ⟨fun b x x' ↦ ⟨hmk ⟨fun i ↦ by fin_cases i <;> simp, ⟨0, b, rfl⟩, ⟨1, x, rfl⟩⟩ h,
      hmk ⟨fun i ↦ by fin_cases i <;> simp, ⟨2, b, rfl⟩, ⟨0, x, rfl⟩⟩ h,
      hmk ⟨fun i ↦ by fin_cases i <;> simp, ⟨1, b, rfl⟩, ⟨0, x, rfl⟩⟩ h⟩,
    fun b b' x ↦ ⟨hmk ⟨fun i ↦ by fin_cases i <;> simp, ⟨1, b, rfl⟩, ⟨0, x, rfl⟩⟩ h,
      hmk ⟨fun i ↦ by fin_cases i <;> simp, ⟨0, b, rfl⟩, ⟨2, x, rfl⟩⟩ h,
      hmk ⟨fun i ↦ by fin_cases i <;> simp, ⟨0, b, rfl⟩, ⟨1, x, rfl⟩⟩ h⟩⟩,
    fun ⟨h1, h2⟩ z hz a hmix ↦ ?_⟩
  rcases hz with rfl | rfl
  all_goals
    rw [show a = ![a 0, a 1, a 2] by funext i; fin_cases i <;> rfl]
    rcases hmix.1 0 with ⟨b0, h0⟩ | ⟨x0, h0⟩ <;> rcases hmix.1 1 with ⟨b1, h1'⟩ | ⟨x1, h1'⟩ <;>
      rcases hmix.1 2 with ⟨b2, h2'⟩ | ⟨x2, h2'⟩ <;> rw [h0, h1', h2']
    · rw [show (![inl l r b0, inl l r b1, inl l r b2] : Fin 3 → _) = inl l r ∘ ![b0, b1, b2] by
        funext i; fin_cases i <;> rfl, ← map_eval]
      first | rw [hB _ (Or.inl rfl) _, map_zero] | rw [hB _ (Or.inr rfl) _, map_zero]
    · first | exact (h2 b0 b1 x2).2.1.1 | exact (h2 b0 b1 x2).2.1.2
    · first | exact (h2 b0 b2 x1).2.2.1 | exact (h2 b0 b2 x1).2.2.2
    · first | exact (h1 b0 x1 x2).1.1 | exact (h1 b0 x1 x2).1.2
    · first | exact (h2 b1 b2 x0).1.1 | exact (h2 b1 b2 x0).1.2
    · first | exact (h1 b1 x0 x2).2.2.1 | exact (h1 b1 x0 x2).2.2.2
    · first | exact (h1 b2 x0 x1).2.1.1 | exact (h1 b2 x0 x1).2.1.2
    · rw [show (![inr l r x0, inr l r x1, inr l r x2] : Fin 3 → _) = inr l r ∘ ![x0, x1, x2] by
        funext i; fin_cases i <;> rfl, ← map_eval]
      first | rw [hX _ (Or.inl rfl) _, map_zero] | rw [hX _ (Or.inr rfl) _, map_zero]

/-- Explicit coordinate form of `eval ![inl b, inr x, inr x'] (lambdaRulePoly rules) = 0`. -/
theorem eval_lambdaRulePoly_b_x_x' (rules : LambdaMuRules R) (b : B) (x x' : X) :
    (eval ![inl l r b, inr l r x, inr l r x'] (lambdaRulePoly rules) = 0) ↔
      l b (x * x') =
        rules.lam 0 • (l b x * x') + rules.lam 1 • (r x b * x') +
        rules.lam 2 • (x' * l b x) + rules.lam 3 • (x' * r x b) +
        rules.lam 4 • (l b x' * x) + rules.lam 5 • (r x' b * x) +
        rules.lam 6 • (x * l b x') + rules.lam 7 • (x * r x' b) := by
  rw [lambdaRulePoly, eval_sub, eval_mul, eval_mul, eval_of, eval_of, eval_of, eval_sum,
    sub_eq_zero, Fin.sum_univ_eight]
  simp only [eval_smul, eval_lambdaMuBasisTerm, lambdaMuBasisEval, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, NonAssocSemidirect.ext_iff, mul_fst, mul_snd, inl_apply,
    inr_apply, add_fst, add_snd, smul_fst, smul_snd, zero_mul, mul_zero, add_zero, zero_add,
    map_zero, LinearMap.zero_apply, smul_zero, true_and]
end CorollaryLambdaMu

/-! ### 6. Nontrivial separation witnesses -/

section Witnesses
variable (R : Type*) [CommRing R] [Nontrivial R]

/-- Regular multiplication `(mul, mul)` on `R` is a derived action in `assocIdentities R`, whereas
`(0, mul)` is not. -/
theorem witness_derivedAction_assoc :
    IsDerivedAction (assocIdentities R) (LinearMap.mul R R) (LinearMap.mul R R) ∧
    ¬ IsDerivedAction (assocIdentities R) (0 : R →ₗ[R] R →ₗ[R] R) (LinearMap.mul R R) := by
  rw [isDerivedAction_iff_satisfiesIdentities, isDerivedAction_iff_satisfiesIdentities,
    satisfiesIdentities_assocIdentities_iff, satisfiesIdentities_assocIdentities_iff]
  refine ⟨fun _ _ _ ↦ by ext <;> simp <;> ring, fun h ↦ ?_⟩
  have h1 := congr_arg NonAssocSemidirect.snd (h ⟨0, (1 : R)⟩ ⟨(1 : R), 0⟩ ⟨0, (1 : R)⟩); simp at h1

/-- `![inl 1, inr 1]` is a mixed tuple in `R ⋉ R`, whereas `![inl 1, inl 1]` is not. -/
theorem witness_isMixedTuple :
    IsMixedTuple (l := LinearMap.mul R R) (r := LinearMap.mul R R)
      ![inl _ _ (1 : R), inr _ _ (1 : R)] ∧
    ¬ IsMixedTuple (l := LinearMap.mul R R) (r := LinearMap.mul R R)
      ![inl _ _ (1 : R), inl _ _ (1 : R)] := by
  refine ⟨⟨fun i ↦ by fin_cases i <;> simp, ⟨0, 1, rfl⟩, ⟨1, 1, rfl⟩⟩, fun h ↦ ?_⟩
  rcases h.2.2 with ⟨j, _, hj⟩
  fin_cases j <;> exact one_ne_zero (congr_arg NonAssocSemidirect.fst hj)

/-- Associative `λ/μ`-rules satisfy `SatisfiesSemidirectConditions` for `(mul, mul)` and fail it
for `(0, mul)`. -/
theorem witness_satisfiesSemidirectConditions :
    let rules := LambdaMuRules.ofEpsComm (1 : R) 1 0
    SatisfiesSemidirectConditions rules (LinearMap.mul R R) (LinearMap.mul R R) ∧
    ¬ SatisfiesSemidirectConditions rules (0 : R →ₗ[R] R →ₗ[R] R) (LinearMap.mul R R) := by
  dsimp only
  have hR : SatisfiesIdentities (LambdaMuRules.ofEpsComm (1 : R) 1 0).identities R := by
    rw [satisfiesIdentities_ofEpsComm_iff]
    exact ⟨fun _ _ _ ↦ by simp [mul_assoc], fun _ _ _ ↦ by simp; ring⟩
  rw [← satisfiesIdentities_semidirect_iff _ hR hR, ← satisfiesIdentities_semidirect_iff _ hR hR,
    satisfiesIdentities_ofEpsComm_iff, satisfiesIdentities_ofEpsComm_iff]
  refine ⟨⟨fun _ _ _ ↦ by ext <;> simp <;> ring, fun _ _ _ ↦ by ext <;> simp <;> ring⟩, fun h ↦ ?_⟩
  have h1 := congr_arg NonAssocSemidirect.snd (h.1 ⟨0, (1 : R)⟩ ⟨(1 : R), 0⟩ ⟨0, (1 : R)⟩)
  simp at h1
end Witnesses
end NonAssocSemidirect
