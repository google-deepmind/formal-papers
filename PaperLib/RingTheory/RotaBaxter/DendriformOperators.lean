module

public import PaperLib.RingTheory.RotaBaxter.Dendriform
public import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Rota-Type Operators and Equivalences on Dendriform Algebras

Universe-polymorphic theory of dendriform algebra isomorphisms and Rota-type linear operators
on dendriform algebras over a commutative semiring or ring `R`, placed in namespace
`DendriformAlgebra`:
- basis construction (`DendriformAlgebra.ofBasis`, `DendriformAlgebra.isDendriformPair_of_basis`),
- dendriform algebra equivalences (`DendriformAlgebra.Equiv`),
- Rota–Baxter operators of weight `lam ∈ R` (`DendriformAlgebra.IsRotaBaxter`),
- Reynolds operators (`DendriformAlgebra.IsReynolds`),
- Nijenhuis operators (`DendriformAlgebra.IsNijenhuis`), and
- averaging operators (`DendriformAlgebra.IsAveraging`).

We provide defining characterizations, universal zero/identity/scalar instances, basis reduction
theorems on free modules, and invariance under dendriform algebra equivalences.

## Main declarations

- `DendriformAlgebra.isDendriformPair_of_basis`, `DendriformAlgebra.ofBasis`: constructs a
  `DendriformAlgebra` from two `R`-bilinear maps satisfying Loday's three identities on a basis,
  together with `ofBasis_def`, `ofBasis_prec`, `ofBasis_succ`, `ofBasis_prec_apply`, and
  `ofBasis_succ_apply`.
- `DendriformAlgebra.Equiv`: bundled `R`-linear isomorphism between dendriform algebras preserving
  `prec` and `succ`, with `refl`, `symm`, `trans`, `symm_symm`, `toLinearEquiv_symm`,
  `toDendriformHom`, and `toDendriformHom_refl`.
- `DendriformAlgebra.IsRotaBaxter`, `DendriformAlgebra.isRotaBaxter_iff`: Rota–Baxter operators of
  weight `lam` on a dendriform algebra.
- `DendriformAlgebra.IsReynolds`, `DendriformAlgebra.isReynolds_iff`: Reynolds operators on a
  dendriform algebra.
- `DendriformAlgebra.IsNijenhuis`, `DendriformAlgebra.isNijenhuis_iff`: Nijenhuis operators on a
  dendriform algebra.
- `DendriformAlgebra.IsAveraging`, `DendriformAlgebra.isAveraging_iff`: averaging operators on a
  dendriform algebra.
- `DendriformAlgebra.isRotaBaxter_zero`, `DendriformAlgebra.isRotaBaxter_neg_id`,
  `DendriformAlgebra.isReynolds_zero`, `DendriformAlgebra.isReynolds_id`,
  `DendriformAlgebra.isNijenhuis_zero`, `DendriformAlgebra.isNijenhuis_id`,
  `DendriformAlgebra.isNijenhuis_smul_id`, `DendriformAlgebra.isAveraging_zero`,
  `DendriformAlgebra.isAveraging_id`: canonical operator instances on any dendriform algebra.
- `DendriformAlgebra.isRotaBaxter_iff_basis`, `DendriformAlgebra.isReynolds_iff_basis`,
  `DendriformAlgebra.isNijenhuis_iff_basis`, `DendriformAlgebra.isAveraging_iff_basis`: basis
  reduction criteria.
- `DendriformAlgebra.Equiv.isRotaBaxter_conj_iff`,
  `DendriformAlgebra.Equiv.isReynolds_conj_iff`,
  `DendriformAlgebra.Equiv.isNijenhuis_conj_iff`,
  `DendriformAlgebra.Equiv.isAveraging_conj_iff`: invariance under dendriform equivalences.

## References

* Imed Basdouri, Bouzid Mosbahi, *Rota-type operators on 2-dimensional dendriform algebras*,
  arXiv:2411.15358 (2025) (source licensed under CC BY 4.0).
-/

public section

universe u v w z

namespace DendriformAlgebra

section BasisConstruction

variable {R : Type u} {E : Type v} {ι : Type*}
  [CommSemiring R] [AddCommMonoid E] [Module R E]

private theorem trilinear_eq_of_basis (b : Module.Basis ι R E)
    (T₁ T₂ : E →ₗ[R] E →ₗ[R] E →ₗ[R] E)
    (h : ∀ i j k : ι, T₁ (b i) (b j) (b k) = T₂ (b i) (b j) (b k)) (u v w : E) :
    T₁ u v w = T₂ u v w := by
  have h1 : T₁ = T₂ := b.ext fun i ↦ b.ext fun j ↦ b.ext fun k ↦ h i j k
  exact DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun h1 u) v) w

/-- Two `R`-bilinear maps `prec` and `succ` form a dendriform pair whenever Loday's three
identities hold on all triples of elements from a basis `b`. -/
theorem isDendriformPair_of_basis (b : Module.Basis ι R E)
    (prec succ : E →ₗ[R] E →ₗ[R] E)
    (h1 : ∀ i j k : ι,
      prec (prec (b i) (b j)) (b k) =
        prec (b i) (prec (b j) (b k) + succ (b j) (b k)))
    (h2 : ∀ i j k : ι,
      prec (succ (b i) (b j)) (b k) = succ (b i) (prec (b j) (b k)))
    (h3 : ∀ i j k : ι,
      succ (b i) (succ (b j) (b k)) =
        succ (prec (b i) (b j) + succ (b i) (b j)) (b k)) :
    IsDendriformPair prec succ := by
  refine ⟨?_, ?_, ?_⟩
  · let L : E →ₗ[R] E →ₗ[R] E →ₗ[R] E :=
      { toFun := fun u ↦
          { toFun := fun v ↦ prec (prec u v)
            map_add' := fun v₁ v₂ ↦ by simp
            map_smul' := fun r v ↦ by simp }
        map_add' := fun u₁ u₂ ↦ by ext v w; simp
        map_smul' := fun r u ↦ by ext v w; simp }
    let R' : E →ₗ[R] E →ₗ[R] E →ₗ[R] E :=
      { toFun := fun u ↦
          { toFun := fun v ↦ (prec u).comp (prec v + succ v)
            map_add' := fun v₁ v₂ ↦ by
              ext w
              simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
              ac_rfl
            map_smul' := fun r v ↦ by
              ext w
              simp only [RingHom.id_apply, LinearMap.comp_apply, LinearMap.add_apply,
                LinearMap.smul_apply, map_smul]
              rw [← smul_add, map_smul] }
        map_add' := fun u₁ u₂ ↦ by
          ext v w
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
            LinearMap.add_apply, map_add]
          ac_rfl
        map_smul' := fun r u ↦ by
          ext v w
          simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
            LinearMap.add_apply, LinearMap.smul_apply, map_smul] }
    exact trilinear_eq_of_basis b L R' h1
  · let L : E →ₗ[R] E →ₗ[R] E →ₗ[R] E :=
      { toFun := fun u ↦
          { toFun := fun v ↦ prec (succ u v)
            map_add' := fun v₁ v₂ ↦ by simp
            map_smul' := fun r v ↦ by simp }
        map_add' := fun u₁ u₂ ↦ by ext v w; simp
        map_smul' := fun r u ↦ by ext v w; simp }
    let R' : E →ₗ[R] E →ₗ[R] E →ₗ[R] E :=
      { toFun := fun u ↦
          { toFun := fun v ↦ (succ u).comp (prec v)
            map_add' := fun v₁ v₂ ↦ by ext w; simp
            map_smul' := fun r v ↦ by ext w; simp }
        map_add' := fun u₁ u₂ ↦ by ext v w; simp
        map_smul' := fun r u ↦ by ext v w; simp }
    exact trilinear_eq_of_basis b L R' h2
  · let L : E →ₗ[R] E →ₗ[R] E →ₗ[R] E :=
      { toFun := fun u ↦
          { toFun := fun v ↦ (succ u).comp (succ v)
            map_add' := fun v₁ v₂ ↦ by ext w; simp
            map_smul' := fun r v ↦ by ext w; simp }
        map_add' := fun u₁ u₂ ↦ by ext v w; simp
        map_smul' := fun r u ↦ by ext v w; simp }
    let R' : E →ₗ[R] E →ₗ[R] E →ₗ[R] E :=
      { toFun := fun u ↦
          { toFun := fun v ↦ succ (prec u v + succ u v)
            map_add' := fun v₁ v₂ ↦ by
              ext w
              simp only [LinearMap.add_apply, map_add]
              ac_rfl
            map_smul' := fun r v ↦ by
              ext w
              simp only [RingHom.id_apply, LinearMap.smul_apply, map_smul]
              rw [← smul_add, map_smul]
              rfl }
        map_add' := fun u₁ u₂ ↦ by
          ext v w
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
          ac_rfl
        map_smul' := fun r u ↦ by
          ext v w
          simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.smul_apply, map_smul]
          rw [← smul_add, map_smul]
          rfl }
    exact trilinear_eq_of_basis b L R' h3

/-- Constructs a `DendriformAlgebra R E` from two `R`-bilinear maps `prec` and `succ` that
satisfy Loday's three identities on all triples of elements from a basis `b`. -/
def ofBasis (b : Module.Basis ι R E)
    (prec succ : E →ₗ[R] E →ₗ[R] E)
    (h1 : ∀ i j k : ι,
      prec (prec (b i) (b j)) (b k) =
        prec (b i) (prec (b j) (b k) + succ (b j) (b k)))
    (h2 : ∀ i j k : ι,
      prec (succ (b i) (b j)) (b k) = succ (b i) (prec (b j) (b k)))
    (h3 : ∀ i j k : ι,
      succ (b i) (succ (b j) (b k)) =
        succ (prec (b i) (b j) + succ (b i) (b j)) (b k)) :
    DendriformAlgebra R E :=
  ofIsDendriformPair prec succ (isDendriformPair_of_basis b prec succ h1 h2 h3)

/-- Unfolding identity for `DendriformAlgebra.ofBasis`. -/
theorem ofBasis_def (b : Module.Basis ι R E)
    (prec succ : E →ₗ[R] E →ₗ[R] E)
    (h1 : ∀ i j k : ι,
      prec (prec (b i) (b j)) (b k) =
        prec (b i) (prec (b j) (b k) + succ (b j) (b k)))
    (h2 : ∀ i j k : ι,
      prec (succ (b i) (b j)) (b k) = succ (b i) (prec (b j) (b k)))
    (h3 : ∀ i j k : ι,
      succ (b i) (succ (b j) (b k)) =
        succ (prec (b i) (b j) + succ (b i) (b j)) (b k)) :
    ofBasis b prec succ h1 h2 h3 =
      ofIsDendriformPair prec succ (isDendriformPair_of_basis b prec succ h1 h2 h3) := by
  unfold ofBasis
  rfl

/-- Left dendriform multiplication of `DendriformAlgebra.ofBasis`. -/
@[simp, grind =]
theorem ofBasis_prec (b : Module.Basis ι R E)
    (prec succ : E →ₗ[R] E →ₗ[R] E)
    (h1 : ∀ i j k : ι,
      prec (prec (b i) (b j)) (b k) =
        prec (b i) (prec (b j) (b k) + succ (b j) (b k)))
    (h2 : ∀ i j k : ι,
      prec (succ (b i) (b j)) (b k) = succ (b i) (prec (b j) (b k)))
    (h3 : ∀ i j k : ι,
      succ (b i) (succ (b j) (b k)) =
        succ (prec (b i) (b j) + succ (b i) (b j)) (b k)) :
    (ofBasis b prec succ h1 h2 h3).prec = prec := by
  rw [ofBasis_def, ofIsDendriformPair_prec]

/-- Right dendriform multiplication of `DendriformAlgebra.ofBasis`. -/
@[simp, grind =]
theorem ofBasis_succ (b : Module.Basis ι R E)
    (prec succ : E →ₗ[R] E →ₗ[R] E)
    (h1 : ∀ i j k : ι,
      prec (prec (b i) (b j)) (b k) =
        prec (b i) (prec (b j) (b k) + succ (b j) (b k)))
    (h2 : ∀ i j k : ι,
      prec (succ (b i) (b j)) (b k) = succ (b i) (prec (b j) (b k)))
    (h3 : ∀ i j k : ι,
      succ (b i) (succ (b j) (b k)) =
        succ (prec (b i) (b j) + succ (b i) (b j)) (b k)) :
    (ofBasis b prec succ h1 h2 h3).succ = succ := by
  rw [ofBasis_def, ofIsDendriformPair_succ]

/-- Pointwise evaluation of the left operation of `DendriformAlgebra.ofBasis`. -/
@[grind =]
theorem ofBasis_prec_apply (b : Module.Basis ι R E)
    (prec succ : E →ₗ[R] E →ₗ[R] E)
    (h1 : ∀ i j k : ι,
      prec (prec (b i) (b j)) (b k) =
        prec (b i) (prec (b j) (b k) + succ (b j) (b k)))
    (h2 : ∀ i j k : ι,
      prec (succ (b i) (b j)) (b k) = succ (b i) (prec (b j) (b k)))
    (h3 : ∀ i j k : ι,
      succ (b i) (succ (b j) (b k)) =
        succ (prec (b i) (b j) + succ (b i) (b j)) (b k)) (u v : E) :
    (ofBasis b prec succ h1 h2 h3).prec u v = prec u v := by
  simp

/-- Pointwise evaluation of the right operation of `DendriformAlgebra.ofBasis`. -/
@[grind =]
theorem ofBasis_succ_apply (b : Module.Basis ι R E)
    (prec succ : E →ₗ[R] E →ₗ[R] E)
    (h1 : ∀ i j k : ι,
      prec (prec (b i) (b j)) (b k) =
        prec (b i) (prec (b j) (b k) + succ (b j) (b k)))
    (h2 : ∀ i j k : ι,
      prec (succ (b i) (b j)) (b k) = succ (b i) (prec (b j) (b k)))
    (h3 : ∀ i j k : ι,
      succ (b i) (succ (b j) (b k)) =
        succ (prec (b i) (b j) + succ (b i) (b j)) (b k)) (u v : E) :
    (ofBasis b prec succ h1 h2 h3).succ u v = succ u v := by
  simp

end BasisConstruction

section Equivalence

variable {R : Type u} {E : Type v} {F : Type w} {G : Type z}
  [CommSemiring R] [AddCommMonoid E] [Module R E] [AddCommMonoid F] [Module R F]
  [AddCommMonoid G] [Module R G]

/-- Bundled `R`-linear isomorphism between dendriform algebras `A` and `B` preserving both
`prec` and `succ`. -/
structure Equiv (A : DendriformAlgebra R E) (B : DendriformAlgebra R F)
    extends E ≃ₗ[R] F where
  /-- Compatibility with the left dendriform operation `prec`. -/
  map_prec' : ∀ u v : E,
    toLinearEquiv (A.prec u v) = B.prec (toLinearEquiv u) (toLinearEquiv v)
  /-- Compatibility with the right dendriform operation `succ`. -/
  map_succ' : ∀ u v : E,
    toLinearEquiv (A.succ u v) = B.succ (toLinearEquiv u) (toLinearEquiv v)

namespace Equiv

variable {A : DendriformAlgebra R E} {B : DendriformAlgebra R F} {C : DendriformAlgebra R G}

/-- Equivalence-like coercion from `DendriformAlgebra.Equiv A B` to functions `E → F`. -/
instance instEquivLike : EquivLike (Equiv A B) E F where
  coe e := e.toLinearEquiv
  inv e := e.toLinearEquiv.symm
  left_inv e := e.toLinearEquiv.left_inv
  right_inv e := e.toLinearEquiv.right_inv
  coe_injective' e₁ e₂ h _ := by
    rcases e₁ with ⟨f₁, _, _⟩
    rcases e₂ with ⟨f₂, _, _⟩
    obtain rfl : f₁ = f₂ := DFunLike.coe_injective h
    rfl

/-- Linear equivalence class instance on `DendriformAlgebra.Equiv A B`. -/
instance instLinearEquivClass : LinearEquivClass (Equiv A B) R E F where
  map_add e := e.toLinearEquiv.map_add'
  map_smulₛₗ e := e.toLinearEquiv.map_smul'

/-- Two dendriform equivalences are equal if they agree pointwise on `E`. -/
@[ext]
theorem ext {e₁ e₂ : Equiv A B} (h : ∀ u : E, e₁ u = e₂ u) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Applying a `DendriformAlgebra.Equiv` agrees with its underlying linear equivalence. -/
@[simp]
theorem coe_toLinearEquiv (e : Equiv A B) (u : E) : e.toLinearEquiv u = e u :=
  rfl

/-- `DendriformAlgebra.Equiv` preserves the left dendriform operation `prec`. -/
@[simp]
theorem map_prec (e : Equiv A B) (u v : E) : e (A.prec u v) = B.prec (e u) (e v) :=
  e.map_prec' u v

/-- `DendriformAlgebra.Equiv` preserves the right dendriform operation `succ`. -/
@[simp]
theorem map_succ (e : Equiv A B) (u v : E) : e (A.succ u v) = B.succ (e u) (e v) :=
  e.map_succ' u v

/-- `DendriformAlgebra.Equiv` preserves the total associative product `totalMul`. -/
theorem map_totalMul (e : Equiv A B) (u v : E) :
    e (A.totalMul u v) = B.totalMul (e u) (e v) := by
  simp

/-- Identity dendriform equivalence on `A`. -/
def refl (A : DendriformAlgebra R E) : Equiv A A where
  toLinearEquiv := LinearEquiv.refl R E
  map_prec' _ _ := rfl
  map_succ' _ _ := rfl

/-- Pointwise evaluation of the identity dendriform equivalence. -/
@[simp]
theorem refl_apply (A : DendriformAlgebra R E) (u : E) : refl A u = u := by
  rw [← coe_toLinearEquiv]
  rfl

/-- Inverse of a dendriform equivalence. -/
def symm (e : Equiv A B) : Equiv B A where
  toLinearEquiv := e.toLinearEquiv.symm
  map_prec' u v := e.toLinearEquiv.injective (by
    rw [LinearEquiv.apply_symm_apply, coe_toLinearEquiv, map_prec, ← coe_toLinearEquiv,
      ← coe_toLinearEquiv, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply])
  map_succ' u v := e.toLinearEquiv.injective (by
    rw [LinearEquiv.apply_symm_apply, coe_toLinearEquiv, map_succ, ← coe_toLinearEquiv,
      ← coe_toLinearEquiv, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply])

/-- Taking the inverse twice returns the original dendriform equivalence. -/
@[simp]
theorem symm_symm (e : Equiv A B) : e.symm.symm = e :=
  ext fun u ↦ by
    rw [← coe_toLinearEquiv, ← coe_toLinearEquiv]
    rfl

/-- Underlying linear equivalence of `e.symm` equals `e.toLinearEquiv.symm`. -/
@[simp]
theorem toLinearEquiv_symm (e : Equiv A B) : e.symm.toLinearEquiv = e.toLinearEquiv.symm := by
  unfold symm
  rfl

/-- Left inverse law for `DendriformAlgebra.Equiv`. -/
@[simp]
theorem symm_apply_apply (e : Equiv A B) (u : E) : e.symm (e u) = u :=
  e.toLinearEquiv.symm_apply_apply u

/-- Right inverse law for `DendriformAlgebra.Equiv`. -/
@[simp]
theorem apply_symm_apply (e : Equiv A B) (v : F) : e (e.symm v) = v :=
  e.toLinearEquiv.apply_symm_apply v

/-- Composition of two dendriform equivalences. -/
def trans (e₁ : Equiv A B) (e₂ : Equiv B C) : Equiv A C where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_prec' u v := by
    simp only [LinearEquiv.trans_apply, coe_toLinearEquiv, map_prec]
  map_succ' u v := by
    simp only [LinearEquiv.trans_apply, coe_toLinearEquiv, map_succ]

/-- Pointwise evaluation of a composed dendriform equivalence. -/
@[simp]
theorem trans_apply (e₁ : Equiv A B) (e₂ : Equiv B C) (u : E) :
    (e₁.trans e₂) u = e₂ (e₁ u) := by
  rw [← coe_toLinearEquiv]
  rfl

/-- Underlying `DendriformHom` of a `DendriformAlgebra.Equiv`. -/
def toDendriformHom (e : Equiv A B) : DendriformHom A B where
  toLinearMap := e.toLinearEquiv.toLinearMap
  map_prec' := e.map_prec'
  map_succ' := e.map_succ'

/-- Pointwise evaluation of `toDendriformHom`. -/
@[simp]
theorem toDendriformHom_apply (e : Equiv A B) (u : E) : e.toDendriformHom u = e u := by
  simp [toDendriformHom]

/-- `toDendriformHom` sends the identity equivalence to `DendriformHom.id`. -/
@[simp]
theorem toDendriformHom_refl (A : DendriformAlgebra R E) :
    (refl A).toDendriformHom = DendriformHom.id A :=
  DendriformHom.ext fun _ ↦ by simp

end Equiv

end Equivalence

section Definitions

variable {R : Type u} {E : Type v}

/-- An `R`-linear endomorphism `P : E →ₗ[R] E` of a dendriform algebra `A` is a *Rota–Baxter
operator of weight `lam`* if `A.prec (P u) (P v) = P (A.prec (P u) v + A.prec u (P v) +
lam • A.prec u v)` and `A.succ (P u) (P v) = P (A.succ (P u) v + A.succ u (P v) +
lam • A.succ u v)` for all `u, v ∈ E`. -/
structure IsRotaBaxter [CommSemiring R] [AddCommMonoid E] [Module R E]
    (A : DendriformAlgebra R E) (lam : R) (P : E →ₗ[R] E) : Prop where
  /-- Left Rota–Baxter identity for `A.prec`. -/
  prec_eq : ∀ u v : E,
    A.prec (P u) (P v) = P (A.prec (P u) v + A.prec u (P v) + lam • A.prec u v)
  /-- Right Rota–Baxter identity for `A.succ`. -/
  succ_eq : ∀ u v : E,
    A.succ (P u) (P v) = P (A.succ (P u) v + A.succ u (P v) + lam • A.succ u v)

/-- Unfolding characterization of `DendriformAlgebra.IsRotaBaxter`. -/
theorem isRotaBaxter_iff [CommSemiring R] [AddCommMonoid E] [Module R E]
    (A : DendriformAlgebra R E) (lam : R) (P : E →ₗ[R] E) :
    IsRotaBaxter A lam P ↔
      (∀ u v : E, A.prec (P u) (P v) = P (A.prec (P u) v + A.prec u (P v) + lam • A.prec u v)) ∧
      (∀ u v : E, A.succ (P u) (P v) = P (A.succ (P u) v + A.succ u (P v) + lam • A.succ u v)) :=
  ⟨fun h ↦ ⟨h.prec_eq, h.succ_eq⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- An `R`-linear endomorphism `P : E →ₗ[R] E` of a dendriform algebra `A` is a *Reynolds
operator* if `A.prec (P u) (P v) = P (A.prec u (P v) + A.prec (P u) v - A.prec (P u) (P v))`
and `A.succ (P u) (P v) = P (A.succ u (P v) + A.succ (P u) v - A.succ (P u) (P v))` for all
`u, v ∈ E`. -/
structure IsReynolds [CommRing R] [AddCommGroup E] [Module R E]
    (A : DendriformAlgebra R E) (P : E →ₗ[R] E) : Prop where
  /-- Left Reynolds identity for `A.prec`. -/
  prec_eq : ∀ u v : E,
    A.prec (P u) (P v) = P (A.prec u (P v) + A.prec (P u) v - A.prec (P u) (P v))
  /-- Right Reynolds identity for `A.succ`. -/
  succ_eq : ∀ u v : E,
    A.succ (P u) (P v) = P (A.succ u (P v) + A.succ (P u) v - A.succ (P u) (P v))

/-- Unfolding characterization of `DendriformAlgebra.IsReynolds`. -/
theorem isReynolds_iff [CommRing R] [AddCommGroup E] [Module R E]
    (A : DendriformAlgebra R E) (P : E →ₗ[R] E) :
    IsReynolds A P ↔
      (∀ u v : E, A.prec (P u) (P v) = P (A.prec u (P v) + A.prec (P u) v - A.prec (P u) (P v))) ∧
      (∀ u v : E, A.succ (P u) (P v) = P (A.succ u (P v) + A.succ (P u) v - A.succ (P u) (P v))) :=
  ⟨fun h ↦ ⟨h.prec_eq, h.succ_eq⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- An `R`-linear endomorphism `P : E →ₗ[R] E` of a dendriform algebra `A` is a *Nijenhuis
operator* if `A.prec (P u) (P v) = P (A.prec (P u) v + A.prec u (P v) - P (A.prec u v))` and
`A.succ (P u) (P v) = P (A.succ (P u) v + A.succ u (P v) - P (A.succ u v))` for all
`u, v ∈ E`. -/
structure IsNijenhuis [CommRing R] [AddCommGroup E] [Module R E]
    (A : DendriformAlgebra R E) (P : E →ₗ[R] E) : Prop where
  /-- Left Nijenhuis identity for `A.prec`. -/
  prec_eq : ∀ u v : E,
    A.prec (P u) (P v) = P (A.prec (P u) v + A.prec u (P v) - P (A.prec u v))
  /-- Right Nijenhuis identity for `A.succ`. -/
  succ_eq : ∀ u v : E,
    A.succ (P u) (P v) = P (A.succ (P u) v + A.succ u (P v) - P (A.succ u v))

/-- Unfolding characterization of `DendriformAlgebra.IsNijenhuis`. -/
theorem isNijenhuis_iff [CommRing R] [AddCommGroup E] [Module R E]
    (A : DendriformAlgebra R E) (P : E →ₗ[R] E) :
    IsNijenhuis A P ↔
      (∀ u v : E, A.prec (P u) (P v) = P (A.prec (P u) v + A.prec u (P v) - P (A.prec u v))) ∧
      (∀ u v : E, A.succ (P u) (P v) = P (A.succ (P u) v + A.succ u (P v) - P (A.succ u v))) :=
  ⟨fun h ↦ ⟨h.prec_eq, h.succ_eq⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- An `R`-linear endomorphism `P : E →ₗ[R] E` of a dendriform algebra `A` is an *averaging
operator* if `A.prec (P u) (P v) = P (A.prec u (P v)) = P (A.prec (P u) v)` and
`A.succ (P u) (P v) = P (A.succ u (P v)) = P (A.succ (P u) v)` for all `u, v ∈ E`. -/
structure IsAveraging [CommSemiring R] [AddCommMonoid E] [Module R E]
    (A : DendriformAlgebra R E) (P : E →ₗ[R] E) : Prop where
  /-- Right-inner left averaging identity. -/
  prec_right : ∀ u v : E, A.prec (P u) (P v) = P (A.prec u (P v))
  /-- Left-inner left averaging identity. -/
  prec_left : ∀ u v : E, A.prec (P u) (P v) = P (A.prec (P u) v)
  /-- Right-inner right averaging identity. -/
  succ_right : ∀ u v : E, A.succ (P u) (P v) = P (A.succ u (P v))
  /-- Left-inner right averaging identity. -/
  succ_left : ∀ u v : E, A.succ (P u) (P v) = P (A.succ (P u) v)

/-- Unfolding characterization of `DendriformAlgebra.IsAveraging`. -/
theorem isAveraging_iff [CommSemiring R] [AddCommMonoid E] [Module R E]
    (A : DendriformAlgebra R E) (P : E →ₗ[R] E) :
    IsAveraging A P ↔
      (∀ u v : E, A.prec (P u) (P v) = P (A.prec u (P v))) ∧
      (∀ u v : E, A.prec (P u) (P v) = P (A.prec (P u) v)) ∧
      (∀ u v : E, A.succ (P u) (P v) = P (A.succ u (P v))) ∧
      (∀ u v : E, A.succ (P u) (P v) = P (A.succ (P u) v)) :=
  ⟨fun h ↦ ⟨h.prec_right, h.prec_left, h.succ_right, h.succ_left⟩,
   fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

end Definitions

section CanonicalInstances

variable {R : Type u} {E : Type v}

/-- The zero endomorphism is a Rota–Baxter operator of arbitrary weight `lam`. -/
theorem isRotaBaxter_zero [CommSemiring R] [AddCommMonoid E] [Module R E]
    (A : DendriformAlgebra R E) (lam : R) :
    IsRotaBaxter A lam (0 : E →ₗ[R] E) where
  prec_eq _ _ := by simp
  succ_eq _ _ := by simp

/-- The negated identity `-LinearMap.id` is a Rota–Baxter operator of weight `1` on any
dendriform algebra. -/
theorem isRotaBaxter_neg_id [CommRing R] [AddCommGroup E] [Module R E]
    (A : DendriformAlgebra R E) :
    IsRotaBaxter A (1 : R) (-LinearMap.id : E →ₗ[R] E) where
  prec_eq u v := by simp
  succ_eq u v := by simp

/-- The zero endomorphism is a Reynolds operator on any dendriform algebra. -/
theorem isReynolds_zero [CommRing R] [AddCommGroup E] [Module R E]
    (A : DendriformAlgebra R E) :
    IsReynolds A (0 : E →ₗ[R] E) where
  prec_eq _ _ := by simp
  succ_eq _ _ := by simp

/-- The identity endomorphism is a Reynolds operator on any dendriform algebra. -/
theorem isReynolds_id [CommRing R] [AddCommGroup E] [Module R E]
    (A : DendriformAlgebra R E) :
    IsReynolds A (LinearMap.id : E →ₗ[R] E) where
  prec_eq _ _ := by simp
  succ_eq _ _ := by simp

/-- The zero endomorphism is a Nijenhuis operator on any dendriform algebra. -/
theorem isNijenhuis_zero [CommRing R] [AddCommGroup E] [Module R E]
    (A : DendriformAlgebra R E) :
    IsNijenhuis A (0 : E →ₗ[R] E) where
  prec_eq _ _ := by simp
  succ_eq _ _ := by simp

/-- Every scalar multiple `c • LinearMap.id` of the identity is a Nijenhuis operator on any
dendriform algebra. -/
theorem isNijenhuis_smul_id [CommRing R] [AddCommGroup E] [Module R E]
    (A : DendriformAlgebra R E) (c : R) :
    IsNijenhuis A (c • LinearMap.id : E →ₗ[R] E) where
  prec_eq u v := by
    simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul,
      ← smul_assoc, smul_eq_mul, add_sub_cancel_right]
  succ_eq u v := by
    simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul,
      ← smul_assoc, smul_eq_mul, add_sub_cancel_right]

/-- The identity endomorphism is a Nijenhuis operator on any dendriform algebra. -/
theorem isNijenhuis_id [CommRing R] [AddCommGroup E] [Module R E]
    (A : DendriformAlgebra R E) :
    IsNijenhuis A (LinearMap.id : E →ₗ[R] E) where
  prec_eq _ _ := by simp
  succ_eq _ _ := by simp

/-- The zero endomorphism is an averaging operator on any dendriform algebra. -/
theorem isAveraging_zero [CommSemiring R] [AddCommMonoid E] [Module R E]
    (A : DendriformAlgebra R E) :
    IsAveraging A (0 : E →ₗ[R] E) where
  prec_right _ _ := by simp
  prec_left _ _ := by simp
  succ_right _ _ := by simp
  succ_left _ _ := by simp

/-- The identity endomorphism is an averaging operator on any dendriform algebra. -/
theorem isAveraging_id [CommSemiring R] [AddCommMonoid E] [Module R E]
    (A : DendriformAlgebra R E) :
    IsAveraging A (LinearMap.id : E →ₗ[R] E) where
  prec_right _ _ := rfl
  prec_left _ _ := rfl
  succ_right _ _ := rfl
  succ_left _ _ := rfl

end CanonicalInstances

section BasisCriteria

private theorem bilinear_eq_of_basis {R : Type u} {E : Type v} {ι : Type*}
    [CommSemiring R] [AddCommMonoid E] [Module R E]
    (b : Module.Basis ι R E) (B₁ B₂ : E →ₗ[R] E →ₗ[R] E)
    (h : ∀ i j : ι, B₁ (b i) (b j) = B₂ (b i) (b j)) (u v : E) :
    B₁ u v = B₂ u v := by
  have h1 : B₁ = B₂ := b.ext fun i ↦ b.ext fun j ↦ h i j
  exact DFunLike.congr_fun (DFunLike.congr_fun h1 u) v

private def compOpBilinear {R : Type u} {E : Type v}
    [CommSemiring R] [AddCommMonoid E] [Module R E]
    (m : E →ₗ[R] E →ₗ[R] E) (P : E →ₗ[R] E) : E →ₗ[R] E →ₗ[R] E where
  toFun u := (m (P u)).comp P
  map_add' u₁ u₂ := by ext v; simp
  map_smul' r u := by ext v; simp

/-- Basis criterion for `DendriformAlgebra.IsRotaBaxter`: a linear map `P` is Rota–Baxter of
weight `lam` if and only if its defining identities hold on all pairs of basis elements. -/
theorem isRotaBaxter_iff_basis {R : Type u} {E : Type v} {ι : Type*}
    [CommSemiring R] [AddCommMonoid E] [Module R E]
    (A : DendriformAlgebra R E) (b : Module.Basis ι R E) (lam : R) (P : E →ₗ[R] E) :
    IsRotaBaxter A lam P ↔
      (∀ i j : ι,
        A.prec (P (b i)) (P (b j)) =
          P (A.prec (P (b i)) (b j) + A.prec (b i) (P (b j)) + lam • A.prec (b i) (b j))) ∧
      (∀ i j : ι,
        A.succ (P (b i)) (P (b j)) =
          P (A.succ (P (b i)) (b j) + A.succ (b i) (P (b j)) + lam • A.succ (b i) (b j))) := by
  refine ⟨fun h ↦ ⟨fun i j ↦ h.prec_eq _ _, fun i j ↦ h.succ_eq _ _⟩, fun ⟨hp, hs⟩ ↦ ?_⟩
  let R₁ : E →ₗ[R] E →ₗ[R] E :=
    { toFun := fun u ↦ P.comp (A.prec (P u) + (A.prec u).comp P + lam • A.prec u)
      map_add' := fun u₁ u₂ ↦ by
        ext v
        simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
          map_add, smul_add]
        ac_rfl
      map_smul' := fun r u ↦ by
        ext v
        simp only [RingHom.id_apply, LinearMap.comp_apply, LinearMap.add_apply,
          LinearMap.smul_apply, map_smul]
        rw [smul_comm lam r, ← smul_add, ← smul_add, map_smul] }
  let R₂ : E →ₗ[R] E →ₗ[R] E :=
    { toFun := fun u ↦ P.comp (A.succ (P u) + (A.succ u).comp P + lam • A.succ u)
      map_add' := fun u₁ u₂ ↦ by
        ext v
        simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
          map_add, smul_add]
        ac_rfl
      map_smul' := fun r u ↦ by
        ext v
        simp only [RingHom.id_apply, LinearMap.comp_apply, LinearMap.add_apply,
          LinearMap.smul_apply, map_smul]
        rw [smul_comm lam r, ← smul_add, ← smul_add, map_smul] }
  exact ⟨bilinear_eq_of_basis b (compOpBilinear A.prec P) R₁ hp,
    bilinear_eq_of_basis b (compOpBilinear A.succ P) R₂ hs⟩

/-- Basis criterion for `DendriformAlgebra.IsReynolds`. -/
theorem isReynolds_iff_basis {R : Type u} {E : Type v} {ι : Type*}
    [CommRing R] [AddCommGroup E] [Module R E]
    (A : DendriformAlgebra R E) (b : Module.Basis ι R E) (P : E →ₗ[R] E) :
    IsReynolds A P ↔
      (∀ i j : ι,
        A.prec (P (b i)) (P (b j)) =
          P (A.prec (b i) (P (b j)) + A.prec (P (b i)) (b j) - A.prec (P (b i)) (P (b j)))) ∧
      (∀ i j : ι,
        A.succ (P (b i)) (P (b j)) =
          P (A.succ (b i) (P (b j)) + A.succ (P (b i)) (b j) - A.succ (P (b i)) (P (b j)))) := by
  refine ⟨fun h ↦ ⟨fun i j ↦ h.prec_eq _ _, fun i j ↦ h.succ_eq _ _⟩, fun ⟨hp, hs⟩ ↦ ?_⟩
  let R₁ : E →ₗ[R] E →ₗ[R] E :=
    { toFun := fun u ↦
        P.comp ((A.prec u).comp P + A.prec (P u) - (A.prec (P u)).comp P)
      map_add' := fun u₁ u₂ ↦ by
        ext v
        simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
          map_add, map_sub]
        abel
      map_smul' := fun r u ↦ by
        ext v
        simp only [RingHom.id_apply, LinearMap.comp_apply, LinearMap.add_apply,
          LinearMap.sub_apply, LinearMap.smul_apply, map_smul]
        rw [← smul_add, ← smul_sub, map_smul] }
  let R₂ : E →ₗ[R] E →ₗ[R] E :=
    { toFun := fun u ↦
        P.comp ((A.succ u).comp P + A.succ (P u) - (A.succ (P u)).comp P)
      map_add' := fun u₁ u₂ ↦ by
        ext v
        simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
          map_add, map_sub]
        abel
      map_smul' := fun r u ↦ by
        ext v
        simp only [RingHom.id_apply, LinearMap.comp_apply, LinearMap.add_apply,
          LinearMap.sub_apply, LinearMap.smul_apply, map_smul]
        rw [← smul_add, ← smul_sub, map_smul] }
  exact ⟨bilinear_eq_of_basis b (compOpBilinear A.prec P) R₁ hp,
    bilinear_eq_of_basis b (compOpBilinear A.succ P) R₂ hs⟩

/-- Basis criterion for `DendriformAlgebra.IsNijenhuis`. -/
theorem isNijenhuis_iff_basis {R : Type u} {E : Type v} {ι : Type*}
    [CommRing R] [AddCommGroup E] [Module R E]
    (A : DendriformAlgebra R E) (b : Module.Basis ι R E) (P : E →ₗ[R] E) :
    IsNijenhuis A P ↔
      (∀ i j : ι,
        A.prec (P (b i)) (P (b j)) =
          P (A.prec (P (b i)) (b j) + A.prec (b i) (P (b j)) - P (A.prec (b i) (b j)))) ∧
      (∀ i j : ι,
        A.succ (P (b i)) (P (b j)) =
          P (A.succ (P (b i)) (b j) + A.succ (b i) (P (b j)) - P (A.succ (b i) (b j)))) := by
  refine ⟨fun h ↦ ⟨fun i j ↦ h.prec_eq _ _, fun i j ↦ h.succ_eq _ _⟩, fun ⟨hp, hs⟩ ↦ ?_⟩
  let R₁ : E →ₗ[R] E →ₗ[R] E :=
    { toFun := fun u ↦
        P.comp (A.prec (P u) + (A.prec u).comp P - P.comp (A.prec u))
      map_add' := fun u₁ u₂ ↦ by
        ext v
        simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
          map_add, map_sub]
        abel
      map_smul' := fun r u ↦ by
        ext v
        simp only [RingHom.id_apply, LinearMap.comp_apply, LinearMap.add_apply,
          LinearMap.sub_apply, LinearMap.smul_apply, map_smul]
        rw [← smul_add, ← smul_sub, map_smul] }
  let R₂ : E →ₗ[R] E →ₗ[R] E :=
    { toFun := fun u ↦
        P.comp (A.succ (P u) + (A.succ u).comp P - P.comp (A.succ u))
      map_add' := fun u₁ u₂ ↦ by
        ext v
        simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
          map_add, map_sub]
        abel
      map_smul' := fun r u ↦ by
        ext v
        simp only [RingHom.id_apply, LinearMap.comp_apply, LinearMap.add_apply,
          LinearMap.sub_apply, LinearMap.smul_apply, map_smul]
        rw [← smul_add, ← smul_sub, map_smul] }
  exact ⟨bilinear_eq_of_basis b (compOpBilinear A.prec P) R₁ hp,
    bilinear_eq_of_basis b (compOpBilinear A.succ P) R₂ hs⟩

/-- Basis criterion for `DendriformAlgebra.IsAveraging`. -/
theorem isAveraging_iff_basis {R : Type u} {E : Type v} {ι : Type*}
    [CommSemiring R] [AddCommMonoid E] [Module R E]
    (A : DendriformAlgebra R E) (b : Module.Basis ι R E) (P : E →ₗ[R] E) :
    IsAveraging A P ↔
      (∀ i j : ι, A.prec (P (b i)) (P (b j)) = P (A.prec (b i) (P (b j)))) ∧
      (∀ i j : ι, A.prec (P (b i)) (P (b j)) = P (A.prec (P (b i)) (b j))) ∧
      (∀ i j : ι, A.succ (P (b i)) (P (b j)) = P (A.succ (b i) (P (b j)))) ∧
      (∀ i j : ι, A.succ (P (b i)) (P (b j)) = P (A.succ (P (b i)) (b j))) := by
  refine ⟨fun h ↦ ⟨fun i j ↦ h.prec_right _ _, fun i j ↦ h.prec_left _ _,
      fun i j ↦ h.succ_right _ _, fun i j ↦ h.succ_left _ _⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ?_⟩
  let R₁r : E →ₗ[R] E →ₗ[R] E :=
    { toFun := fun u ↦ P.comp ((A.prec u).comp P)
      map_add' := fun u₁ u₂ ↦ by ext v; simp
      map_smul' := fun r u ↦ by ext v; simp }
  let R₁l : E →ₗ[R] E →ₗ[R] E :=
    { toFun := fun u ↦ P.comp (A.prec (P u))
      map_add' := fun u₁ u₂ ↦ by ext v; simp
      map_smul' := fun r u ↦ by ext v; simp }
  let R₂r : E →ₗ[R] E →ₗ[R] E :=
    { toFun := fun u ↦ P.comp ((A.succ u).comp P)
      map_add' := fun u₁ u₂ ↦ by ext v; simp
      map_smul' := fun r u ↦ by ext v; simp }
  let R₂l : E →ₗ[R] E →ₗ[R] E :=
    { toFun := fun u ↦ P.comp (A.succ (P u))
      map_add' := fun u₁ u₂ ↦ by ext v; simp
      map_smul' := fun r u ↦ by ext v; simp }
  exact ⟨bilinear_eq_of_basis b (compOpBilinear A.prec P) R₁r h1,
    bilinear_eq_of_basis b (compOpBilinear A.prec P) R₁l h2,
    bilinear_eq_of_basis b (compOpBilinear A.succ P) R₂r h3,
    bilinear_eq_of_basis b (compOpBilinear A.succ P) R₂l h4⟩

end BasisCriteria

namespace Equiv

variable {R : Type u} {E : Type v} {F : Type w}

/-- Conjugating by a dendriform equivalence preserves Rota–Baxter operators of weight `lam`. -/
theorem isRotaBaxter_conj_iff [CommSemiring R] [AddCommMonoid E] [Module R E]
    [AddCommMonoid F] [Module R F]
    {A : DendriformAlgebra R E} {B : DendriformAlgebra R F}
    (e : Equiv A B) (lam : R) (P : E →ₗ[R] E) :
    IsRotaBaxter B lam
        ((e.toLinearEquiv.toLinearMap.comp P).comp e.symm.toLinearEquiv.toLinearMap) ↔
      IsRotaBaxter A lam P := by
  constructor
  · intro h
    refine ⟨fun u v ↦ ?_, fun u v ↦ ?_⟩
    · have hp := h.prec_eq (e u) (e v)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, coe_toLinearEquiv,
        symm_apply_apply, ← e.map_prec] at hp
      rw [← map_smul, ← map_add, ← map_add, symm_apply_apply] at hp
      exact e.toLinearEquiv.injective hp
    · have hs := h.succ_eq (e u) (e v)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, coe_toLinearEquiv,
        symm_apply_apply, ← e.map_succ] at hs
      rw [← map_smul, ← map_add, ← map_add, symm_apply_apply] at hs
      exact e.toLinearEquiv.injective hs
  · intro h
    refine ⟨fun u v ↦ ?_, fun u v ↦ ?_⟩
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, coe_toLinearEquiv, ← e.map_prec]
      have h' := congrArg e (h.prec_eq (e.symm u) (e.symm v))
      simp only [map_add, map_smul, e.symm.map_prec, symm_apply_apply] at h' ⊢
      exact h'
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, coe_toLinearEquiv, ← e.map_succ]
      have h' := congrArg e (h.succ_eq (e.symm u) (e.symm v))
      simp only [map_add, map_smul, e.symm.map_succ, symm_apply_apply] at h' ⊢
      exact h'

/-- Conjugating by a dendriform equivalence preserves Reynolds operators. -/
theorem isReynolds_conj_iff [CommRing R] [AddCommGroup E] [Module R E]
    [AddCommGroup F] [Module R F]
    {A : DendriformAlgebra R E} {B : DendriformAlgebra R F}
    (e : Equiv A B) (P : E →ₗ[R] E) :
    IsReynolds B
        ((e.toLinearEquiv.toLinearMap.comp P).comp e.symm.toLinearEquiv.toLinearMap) ↔
      IsReynolds A P := by
  constructor
  · intro h
    refine ⟨fun u v ↦ ?_, fun u v ↦ ?_⟩
    · have hp := h.prec_eq (e u) (e v)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, coe_toLinearEquiv,
        symm_apply_apply, ← e.map_prec, ← map_add, ← map_sub] at hp
      exact e.toLinearEquiv.injective hp
    · have hs := h.succ_eq (e u) (e v)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, coe_toLinearEquiv,
        symm_apply_apply, ← e.map_succ, ← map_add, ← map_sub] at hs
      exact e.toLinearEquiv.injective hs
  · intro h
    refine ⟨fun u v ↦ ?_, fun u v ↦ ?_⟩
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, coe_toLinearEquiv, ← e.map_prec]
      have h' := congrArg e (h.prec_eq (e.symm u) (e.symm v))
      simp only [map_add, map_sub, e.symm.map_prec, symm_apply_apply] at h' ⊢
      exact h'
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, coe_toLinearEquiv, ← e.map_succ]
      have h' := congrArg e (h.succ_eq (e.symm u) (e.symm v))
      simp only [map_add, map_sub, e.symm.map_succ, symm_apply_apply] at h' ⊢
      exact h'

/-- Conjugating by a dendriform equivalence preserves Nijenhuis operators. -/
theorem isNijenhuis_conj_iff [CommRing R] [AddCommGroup E] [Module R E]
    [AddCommGroup F] [Module R F]
    {A : DendriformAlgebra R E} {B : DendriformAlgebra R F}
    (e : Equiv A B) (P : E →ₗ[R] E) :
    IsNijenhuis B
        ((e.toLinearEquiv.toLinearMap.comp P).comp e.symm.toLinearEquiv.toLinearMap) ↔
      IsNijenhuis A P := by
  constructor
  · intro h
    refine ⟨fun u v ↦ ?_, fun u v ↦ ?_⟩
    · have hp := h.prec_eq (e u) (e v)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, coe_toLinearEquiv,
        symm_apply_apply, ← e.map_prec, ← map_add, ← map_sub] at hp
      exact e.toLinearEquiv.injective hp
    · have hs := h.succ_eq (e u) (e v)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, coe_toLinearEquiv,
        symm_apply_apply, ← e.map_succ, ← map_add, ← map_sub] at hs
      exact e.toLinearEquiv.injective hs
  · intro h
    refine ⟨fun u v ↦ ?_, fun u v ↦ ?_⟩
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, coe_toLinearEquiv, ← e.map_prec]
      have h' := congrArg e (h.prec_eq (e.symm u) (e.symm v))
      simp only [map_add, map_sub, e.symm.map_prec, symm_apply_apply] at h' ⊢
      exact h'
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, coe_toLinearEquiv, ← e.map_succ]
      have h' := congrArg e (h.succ_eq (e.symm u) (e.symm v))
      simp only [map_add, map_sub, e.symm.map_succ, symm_apply_apply] at h' ⊢
      exact h'

/-- Conjugating by a dendriform equivalence preserves averaging operators. -/
theorem isAveraging_conj_iff [CommSemiring R] [AddCommMonoid E] [Module R E]
    [AddCommMonoid F] [Module R F]
    {A : DendriformAlgebra R E} {B : DendriformAlgebra R F}
    (e : Equiv A B) (P : E →ₗ[R] E) :
    IsAveraging B
        ((e.toLinearEquiv.toLinearMap.comp P).comp e.symm.toLinearEquiv.toLinearMap) ↔
      IsAveraging A P := by
  constructor
  · intro h
    refine ⟨fun u v ↦ ?_, fun u v ↦ ?_, fun u v ↦ ?_, fun u v ↦ ?_⟩
    · have h1 := h.prec_right (e u) (e v)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, coe_toLinearEquiv,
        symm_apply_apply, ← e.map_prec] at h1
      exact e.toLinearEquiv.injective h1
    · have h2 := h.prec_left (e u) (e v)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, coe_toLinearEquiv,
        symm_apply_apply, ← e.map_prec] at h2
      exact e.toLinearEquiv.injective h2
    · have h3 := h.succ_right (e u) (e v)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, coe_toLinearEquiv,
        symm_apply_apply, ← e.map_succ] at h3
      exact e.toLinearEquiv.injective h3
    · have h4 := h.succ_left (e u) (e v)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, coe_toLinearEquiv,
        symm_apply_apply, ← e.map_succ] at h4
      exact e.toLinearEquiv.injective h4
  · intro h
    refine ⟨fun u v ↦ ?_, fun u v ↦ ?_, fun u v ↦ ?_, fun u v ↦ ?_⟩
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, coe_toLinearEquiv,
        ← e.map_prec, e.symm.map_prec, symm_apply_apply]
      exact congrArg e (h.prec_right (e.symm u) (e.symm v))
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, coe_toLinearEquiv,
        ← e.map_prec, e.symm.map_prec, symm_apply_apply]
      exact congrArg e (h.prec_left (e.symm u) (e.symm v))
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, coe_toLinearEquiv,
        ← e.map_succ, e.symm.map_succ, symm_apply_apply]
      exact congrArg e (h.succ_right (e.symm u) (e.symm v))
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, coe_toLinearEquiv,
        ← e.map_succ, e.symm.map_succ, symm_apply_apply]
      exact congrArg e (h.succ_left (e.symm u) (e.symm v))

end Equiv

end DendriformAlgebra
