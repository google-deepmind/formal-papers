module

public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Algebra.PresentedMonoid.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.GroupTheory.Congruence.Basic
public import Mathlib.GroupTheory.CoprodI

import Mathlib.Data.Finset.NoncommProd

/-!
# Graph Products of Monoids: Universal Property, Specializations, and Normal Forms

For a simple graph `Γ : SimpleGraph V` and a family of vertex monoids `M : V → Type*`, this module
constructs `Γ.MonoidGraphProduct M` as the quotient of `Monoid.CoprodI M` by edge commutators of
`Γ`, establishes its universal property, presentation equivalence, functoriality, induced-subgraph
retractions, and free-product / restricted-direct-product specializations, and proves the Green–da
Costa normal form theorem via the van der Waerden representation on shuffle classes of reduced
syllable words.

## Main declarations

- `SimpleGraph.MonoidGraphProduct.Rel`, `SimpleGraph.MonoidGraphProduct`,
  `SimpleGraph.MonoidGraphProduct.mk`, `SimpleGraph.MonoidGraphProduct.of`,
  `SimpleGraph.MonoidGraphProduct.lift`, `SimpleGraph.MonoidGraphProduct.liftEquiv`,
  `SimpleGraph.MonoidGraphProduct.monoHom`, `SimpleGraph.MonoidGraphProduct.map`,
  `SimpleGraph.MonoidGraphProduct.mapVertexEquiv`,
  `SimpleGraph.MonoidGraphProduct.induceHom`, `SimpleGraph.MonoidGraphProduct.retractHom`,
  `SimpleGraph.MonoidGraphProduct.induceHom_injective`.
- `SimpleGraph.MonoidGraphProduct.botEquivCoprodI`,
  `SimpleGraph.MonoidGraphProduct.RestrictedProd`,
  `SimpleGraph.MonoidGraphProduct.topEquivRestrictedProd`,
  `SimpleGraph.MonoidGraphProduct.topEquivPi`,
  `SimpleGraph.MonoidGraphProduct.presentationRels`,
  `SimpleGraph.MonoidGraphProduct.presentationEquiv`.
- `SimpleGraph.MonoidGraphProduct.Syllable`, `SimpleGraph.MonoidGraphProduct.evalWord`,
  `SimpleGraph.MonoidGraphProduct.ShuffleStep`, `SimpleGraph.MonoidGraphProduct.ShuffleEquiv`,
  `SimpleGraph.MonoidGraphProduct.IsReducedWord`,
  `SimpleGraph.MonoidGraphProduct.ReducedWord`,
  `SimpleGraph.MonoidGraphProduct.ReducedQuotient`,
  `SimpleGraph.MonoidGraphProduct.actionHom`,
  `SimpleGraph.MonoidGraphProduct.evalWord_eq_evalWord_iff`,
  `SimpleGraph.MonoidGraphProduct.reducedQuotientEquiv`,
  `SimpleGraph.MonoidGraphProduct.wordSupport`, `SimpleGraph.MonoidGraphProduct.syllableLength`,
  `SimpleGraph.MonoidGraphProduct.support`, `SimpleGraph.MonoidGraphProduct.of_injective`.

## References

* Jung Won Cho, Victoria Gould, Nik Ruškuc, Dandan Yang, *Graph products of residually finite
  monoids are residually finite*, arXiv:2403.13614 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

section Defs

variable {V : Type*}

/-- Inter-vertex commutation relations in `Monoid.CoprodI M` along edges of `Γ`. -/
inductive MonoidGraphProduct.Rel (Γ : SimpleGraph V) (M : V → Type*) [∀ v, Monoid (M v)] :
    Monoid.CoprodI M → Monoid.CoprodI M → Prop
  | adj {u v : V} (h : Γ.Adj u v) (x : M u) (y : M v) :
      MonoidGraphProduct.Rel Γ M
        (Monoid.CoprodI.of x * Monoid.CoprodI.of y)
        (Monoid.CoprodI.of y * Monoid.CoprodI.of x)

/-- The graph product `Γ.MonoidGraphProduct M` of vertex monoids `M` over a simple graph `Γ`. -/
def MonoidGraphProduct (Γ : SimpleGraph V) (M : V → Type*) [∀ v, Monoid (M v)] : Type _ :=
  (conGen (MonoidGraphProduct.Rel Γ M)).Quotient
deriving Monoid, Inhabited

end Defs

namespace MonoidGraphProduct

section UniversalProperty

variable {V : Type*} {Γ : SimpleGraph V} {M : V → Type*} [∀ v, Monoid (M v)]

/-- Canonical quotient homomorphism from `Monoid.CoprodI M` onto `MonoidGraphProduct Γ M`. -/
def mk (Γ : SimpleGraph V) (M : V → Type*) [∀ v, Monoid (M v)] :
    Monoid.CoprodI M →* MonoidGraphProduct Γ M where
  toFun := Quotient.mk (conGen (Rel Γ M)).toSetoid
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The canonical quotient map `mk Γ M : Monoid.CoprodI M →* MonoidGraphProduct Γ M` is surjective.
-/
theorem mk_surjective (Γ : SimpleGraph V) (M : V → Type*) [∀ v, Monoid (M v)] :
    Function.Surjective (mk Γ M) :=
  Quotient.mk_surjective

/-- Canonical homomorphism `ι_v : M v →* MonoidGraphProduct Γ M` from the vertex monoid at `v`. -/
def of (Γ : SimpleGraph V) (M : V → Type*) [∀ v, Monoid (M v)] (v : V) :
    M v →* MonoidGraphProduct Γ M :=
  (mk Γ M).comp (Monoid.CoprodI.of (i := v))

/-- Definitional factorization of the vertex homomorphism `of Γ M v`. -/
theorem of_def (Γ : SimpleGraph V) (M : V → Type*) [∀ v, Monoid (M v)] (v : V) :
    of Γ M v = (mk Γ M).comp (Monoid.CoprodI.of (i := v)) := rfl

/-- Applying the quotient map `mk Γ M` to `Monoid.CoprodI.of x` yields `of Γ M v x`. -/
@[simp, grind =] theorem mk_coprodI_of (v : V) (x : M v) :
    mk Γ M (Monoid.CoprodI.of x) = of Γ M v x := rfl

/-- Elements coming from adjacent vertices commute in `MonoidGraphProduct Γ M`. -/
theorem commute_of_adj {u v : V} (h : Γ.Adj u v) (x : M u) (y : M v) :
    Commute (of Γ M u x) (of Γ M v y) :=
  Quotient.sound (ConGen.Rel.of _ _ (.adj h x y))

/-- Multiplication of vertex images across an edge of `Γ` commutes. -/
theorem of_mul_of_comm {u v : V} (h : Γ.Adj u v) (x : M u) (y : M v) :
    of Γ M u x * of Γ M v y = of Γ M v y * of Γ M u x :=
  (commute_of_adj h x y).eq

section Hom

variable {N : Type*} [Monoid N]

/-- Two monoid homomorphisms out of `MonoidGraphProduct Γ M` agree iff they agree on `of Γ M v`. -/
@[ext] theorem hom_ext {f₁ f₂ : MonoidGraphProduct Γ M →* N}
    (h : ∀ v, f₁.comp (of Γ M v) = f₂.comp (of Γ M v)) : f₁ = f₂ :=
  (MonoidHom.cancel_right (mk_surjective Γ M)).mp (Monoid.CoprodI.ext_hom _ _ h)

/-- Pointwise extensionality for monoid homomorphisms out of `MonoidGraphProduct Γ M`. -/
theorem hom_ext' {f₁ f₂ : MonoidGraphProduct Γ M →* N}
    (h : ∀ v x, f₁ (of Γ M v x) = f₂ (of Γ M v x)) : f₁ = f₂ :=
  hom_ext fun v ↦ MonoidHom.ext (h v)

/-- Universal property of `MonoidGraphProduct Γ M`: vertex homomorphisms `φ v : M v →* N`
commuting across edges of `Γ` descend to `MonoidGraphProduct Γ M →* N`. -/
def lift (φ : ∀ v, M v →* N)
    (hφ : ∀ ⦃u v : V⦄, Γ.Adj u v → ∀ (x : M u) (y : M v), Commute (φ u x) (φ v y)) :
    MonoidGraphProduct Γ M →* N where
  toFun := Con.lift _ (Monoid.CoprodI.lift φ) <| Con.conGen_le.2 fun _ _ hrel ↦ by
    rcases hrel with ⟨hadj, x, y⟩
    simp only [Con.ker_rel, map_mul, Monoid.CoprodI.lift_of]
    exact (hφ hadj x y).eq
  map_one' := rfl
  map_mul' q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun w₁ w₂ ↦ map_mul (Monoid.CoprodI.lift φ) w₁ w₂

/-- Evaluating `lift φ hφ` on a vertex generator `of Γ M v x` recovers `φ v x`. -/
@[simp, grind =] theorem lift_of (φ : ∀ v, M v →* N)
    (hφ : ∀ ⦃u v : V⦄, Γ.Adj u v → ∀ (x : M u) (y : M v), Commute (φ u x) (φ v y))
    (v : V) (x : M v) : lift φ hφ (of Γ M v x) = φ v x := rfl

/-- Precomposing `lift φ hφ` with `of Γ M v` recovers `φ v`. -/
@[simp] theorem lift_comp_of (φ : ∀ v, M v →* N)
    (hφ : ∀ ⦃u v : V⦄, Γ.Adj u v → ∀ (x : M u) (y : M v), Commute (φ u x) (φ v y))
    (v : V) : (lift φ hφ).comp (of Γ M v) = φ v :=
  MonoidHom.ext (lift_of φ hφ v)

/-- Bundled equivalence form of the universal property of `MonoidGraphProduct Γ M`. -/
def liftEquiv :
    {φ : ∀ v, M v →* N //
      ∀ ⦃u v : V⦄, Γ.Adj u v → ∀ (x : M u) (y : M v), Commute (φ u x) (φ v y)} ≃
      (MonoidGraphProduct Γ M →* N) where
  toFun φ := lift φ.val φ.property
  invFun Φ := ⟨fun v ↦ Φ.comp (of Γ M v),
    fun _ _ hadj x y ↦ by
      change Φ (of Γ M _ x) * Φ (of Γ M _ y) = Φ (of Γ M _ y) * Φ (of Γ M _ x)
      rw [← map_mul, ← map_mul, of_mul_of_comm hadj]⟩
  left_inv φ := Subtype.ext (funext fun v ↦ lift_comp_of φ.val φ.property v)
  right_inv _ := hom_ext fun v ↦ lift_comp_of _ _ v

/-- Forward evaluation of `liftEquiv` equals `lift`. -/
@[simp] theorem liftEquiv_apply
    (φ : {φ : ∀ v, M v →* N //
      ∀ ⦃u v : V⦄, Γ.Adj u v → ∀ (x : M u) (y : M v), Commute (φ u x) (φ v y)}) :
    liftEquiv φ = lift φ.val φ.property := rfl

/-- Inverse evaluation of `liftEquiv` at vertex `v` restricts `Φ` along `of Γ M v`. -/
@[simp] theorem liftEquiv_symm_apply_coe (Φ : MonoidGraphProduct Γ M →* N) (v : V) :
    ((liftEquiv (Γ := Γ) (M := M)).symm Φ).val v = Φ.comp (of Γ M v) := rfl

/-- Existence and uniqueness of the homomorphism induced by edge-commuting vertex maps. -/
theorem existsUnique_lift (φ : ∀ v, M v →* N)
    (hφ : ∀ ⦃u v : V⦄, Γ.Adj u v → ∀ (x : M u) (y : M v), Commute (φ u x) (φ v y)) :
    ∃! Φ : MonoidGraphProduct Γ M →* N, ∀ v, Φ.comp (of Γ M v) = φ v :=
  ⟨lift φ hφ, lift_comp_of φ hφ, fun _ hΦ ↦ hom_ext fun v ↦ (hΦ v).trans (lift_comp_of φ hφ v).symm⟩

end Hom

/-- Left-multiplication induction principle for `MonoidGraphProduct Γ M`. -/
@[elab_as_elim] theorem induction_left {motive : MonoidGraphProduct Γ M → Prop}
    (x : MonoidGraphProduct Γ M)
    (one : motive 1) (mul_of : ∀ v (x : M v) y, motive y → motive (of Γ M v x * y)) : motive x := by
  obtain ⟨w, rfl⟩ := mk_surjective Γ M x
  induction w using Monoid.CoprodI.induction_left with
  | one => simpa only [map_one] using one
  | mul x y ihy => rw [map_mul, mk_coprodI_of]; exact mul_of _ x _ ihy

/-- Generator-and-multiplication induction principle for `MonoidGraphProduct Γ M`. -/
@[elab_as_elim] theorem induction_on {motive : MonoidGraphProduct Γ M → Prop}
    (x : MonoidGraphProduct Γ M)
    (one : motive 1) (of : ∀ v (x : M v), motive (MonoidGraphProduct.of Γ M v x))
    (mul : ∀ x y, motive x → motive y → motive (x * y)) : motive x :=
  induction_left x one fun v x _ hy ↦ mul _ _ (of v x) hy

/-- The images of the vertex homomorphisms `of Γ M v` generate `MonoidGraphProduct Γ M`. -/
@[simp] theorem mclosure_iUnion_range_of :
    Submonoid.closure (⋃ v, Set.range (of Γ M v)) = ⊤ := by
  ext x; simp only [Submonoid.mem_top, iff_true]
  induction x using induction_on with
  | one => exact Submonoid.one_mem _
  | of v x => exact Submonoid.subset_closure (Set.mem_iUnion.mpr ⟨v, x, rfl⟩)
  | mul _ _ hx hy => exact Submonoid.mul_mem _ hx hy

/-- Monotonicity of monoid graph products with respect to subgraph inclusion `Γ₁ ≤ Γ₂`. -/
def monoHom {Γ₁ Γ₂ : SimpleGraph V} (h : Γ₁ ≤ Γ₂) :
    MonoidGraphProduct Γ₁ M →* MonoidGraphProduct Γ₂ M :=
  lift (fun v ↦ of Γ₂ M v) fun _ _ hadj x y ↦ commute_of_adj (h hadj) x y

/-- `monoHom h` maps each vertex generator `of Γ₁ M v x` to `of Γ₂ M v x`. -/
@[simp, grind =] theorem monoHom_of {Γ₁ Γ₂ : SimpleGraph V} (h : Γ₁ ≤ Γ₂) (v : V) (x : M v) :
    monoHom h (of Γ₁ M v x) = of Γ₂ M v x := lift_of _ _ v x

/-- Functoriality of `MonoidGraphProduct` with respect to a family of vertex monoid
homomorphisms `φ : ∀ v, M₁ v →* M₂ v`. -/
def map {M₁ M₂ : V → Type*} [∀ v, Monoid (M₁ v)] [∀ v, Monoid (M₂ v)]
    (φ : ∀ v, M₁ v →* M₂ v) : MonoidGraphProduct Γ M₁ →* MonoidGraphProduct Γ M₂ :=
  lift (fun v ↦ (of Γ M₂ v).comp (φ v)) fun _ _ hadj x y ↦
    commute_of_adj hadj (φ _ x) (φ _ y)

/-- `map φ` applies `φ v` on each vertex generator `of Γ M₁ v x`. -/
@[simp, grind =] theorem map_of {M₁ M₂ : V → Type*} [∀ v, Monoid (M₁ v)] [∀ v, Monoid (M₂ v)]
    (φ : ∀ v, M₁ v →* M₂ v) (v : V) (x : M₁ v) :
    map (Γ := Γ) φ (of Γ M₁ v x) = of Γ M₂ v (φ v x) :=
  lift_of _ _ v x

/-- Functorial isomorphism of monoid graph products induced by vertex monoid isomorphisms. -/
def mapVertexEquiv {M₁ M₂ : V → Type*} [∀ v, Monoid (M₁ v)] [∀ v, Monoid (M₂ v)]
    (e : ∀ v, M₁ v ≃* M₂ v) : MonoidGraphProduct Γ M₁ ≃* MonoidGraphProduct Γ M₂ :=
  MonoidHom.toMulEquiv
    (map (Γ := Γ) fun v ↦ (e v).toMonoidHom)
    (map (Γ := Γ) fun v ↦ (e v).symm.toMonoidHom)
    (by ext; simp) (by ext; simp)

/-- `mapVertexEquiv e` applies `e v` on each vertex monoid `M₁ v`. -/
@[simp, grind =] theorem mapVertexEquiv_of {M₁ M₂ : V → Type*} [∀ v, Monoid (M₁ v)]
    [∀ v, Monoid (M₂ v)] (e : ∀ v, M₁ v ≃* M₂ v) (v : V) (x : M₁ v) :
    mapVertexEquiv (Γ := Γ) e (of Γ M₁ v x) = of Γ M₂ v (e v x) := by
  simp [mapVertexEquiv]

/-- The inverse of `mapVertexEquiv e` applies `(e v).symm` pointwise. -/
@[simp] theorem mapVertexEquiv_symm {M₁ M₂ : V → Type*} [∀ v, Monoid (M₁ v)]
    [∀ v, Monoid (M₂ v)] (e : ∀ v, M₁ v ≃* M₂ v) :
    (mapVertexEquiv (Γ := Γ) e).symm = mapVertexEquiv (Γ := Γ) fun v ↦ (e v).symm := rfl

end UniversalProperty

section Specializations

variable {V : Type*} (M : V → Type*) [∀ v, Monoid (M v)]

/-- Over the edgeless graph `⊥`, `MonoidGraphProduct ⊥ M` is canonically isomorphic to the free
product `Monoid.CoprodI M`. -/
def botEquivCoprodI : (⊥ : SimpleGraph V).MonoidGraphProduct M ≃* Monoid.CoprodI M :=
  MonoidHom.toMulEquiv
    (lift (fun _ ↦ Monoid.CoprodI.of) fun _ _ hadj _ _ ↦ ((SimpleGraph.bot_adj _ _).mp hadj).elim)
    (mk (⊥ : SimpleGraph V) M)
    (by ext v x; simp)
    (by ext v x; simp)

/-- Forward evaluation of `botEquivCoprodI` on vertex generators. -/
@[simp, grind =] theorem botEquivCoprodI_of (v : V) (x : M v) :
    botEquivCoprodI M (of (⊥ : SimpleGraph V) M v x) = Monoid.CoprodI.of x := rfl

/-- Inverse evaluation of `botEquivCoprodI` on vertex generators. -/
@[simp, grind =] theorem botEquivCoprodI_symm_of (v : V) (x : M v) :
    (botEquivCoprodI M).symm (Monoid.CoprodI.of x) = of (⊥ : SimpleGraph V) M v x := rfl

/-- The restricted direct product of vertex monoids `M v`, consisting of finitely supported
dependent functions `f : ∀ v, M v`. -/
def RestrictedProd : Submonoid (∀ v, M v) where
  carrier := {f | {v | f v ≠ 1}.Finite}
  one_mem' := by simp
  mul_mem' {f g} hf hg := by
    refine (hf.union hg).subset fun v hv ↦ ?_
    simp only [Set.mem_ofPred_eq, Pi.mul_apply, ne_eq] at hv
    simp only [Set.mem_union, Set.mem_ofPred_eq, ne_eq]
    by_contra h
    push Not at h
    exact hv (by rw [h.1, h.2, mul_one])

/-- Membership in `RestrictedProd M` holds iff `{v | f v ≠ 1}` is finite. -/
@[simp, grind =] theorem mem_restrictedProd_iff {f : ∀ v, M v} :
    f ∈ RestrictedProd M ↔ {v | f v ≠ 1}.Finite := Iff.rfl

/-- Canonical single-coordinate injection `M v →* RestrictedProd M`. -/
noncomputable def restrictedProdSingle (v : V) : M v →* RestrictedProd M := by
  classical
  exact
    { toFun := fun x ↦ ⟨Pi.mulSingle v x, (Set.finite_singleton v).subset fun u hu ↦ by
        simp only [Set.mem_ofPred_eq, ne_eq] at hu
        by_contra huv
        exact hu (Pi.mulSingle_eq_of_ne huv x)⟩
      map_one' := Subtype.ext (Pi.mulSingle_one v)
      map_mul' := fun x y ↦ Subtype.ext (Pi.mulSingle_mul v x y) }

@[simp, grind =] theorem restrictedProdSingle_apply_same (v : V) (x : M v) :
    (restrictedProdSingle M v x).val v = x := by
  classical simp [restrictedProdSingle]

@[simp, grind =] theorem restrictedProdSingle_apply_of_ne {u v : V} (h : u ≠ v) (x : M v) :
    (restrictedProdSingle M v x).val u = 1 := by
  classical simp [restrictedProdSingle, Pi.mulSingle_eq_of_ne h]

end Specializations

end MonoidGraphProduct

end SimpleGraph

end

public section

namespace SimpleGraph.MonoidGraphProduct

section TopSpecialization

variable {V : Type*} (M : V → Type*) [∀ v, Monoid (M v)]

private noncomputable def restrictedProdSupp {M : V → Type*} [∀ v, Monoid (M v)]
    (f : RestrictedProd M) : Finset V :=
  ((mem_restrictedProd_iff M).mp f.property).toFinset

private lemma mem_restrictedProdSupp_iff {M : V → Type*} [∀ v, Monoid (M v)]
    (f : RestrictedProd M) (v : V) : v ∈ restrictedProdSupp f ↔ f.val v ≠ 1 := by
  simp [restrictedProdSupp]

private lemma commute_top_of (f : ∀ v, M v) (s : Finset V) :
    Set.Pairwise (s : Set V) fun u v ↦
      Commute (of (⊤ : SimpleGraph V) M u (f u)) (of (⊤ : SimpleGraph V) M v (f v)) :=
  fun _ _ _ _ huv ↦ commute_of_adj (Γ := (⊤ : SimpleGraph V)) (by simpa using huv) _ _

private lemma apply_noncommProd
    (φ : (⊤ : SimpleGraph V).MonoidGraphProduct M →* RestrictedProd M)
    (f : ∀ v, M v) (s : Finset V) (w : V)
    (hs₁ : Set.Pairwise (s : Set V) fun u v ↦
      Commute (of (⊤ : SimpleGraph V) M u (f u)) (of (⊤ : SimpleGraph V) M v (f v)))
    (hs₂ : Set.Pairwise (s : Set V)
      (Function.onFun Commute fun v ↦ (φ (of (⊤ : SimpleGraph V) M v (f v))).val w)) :
    (φ (s.noncommProd (fun v ↦ of (⊤ : SimpleGraph V) M v (f v)) hs₁)).val w =
      s.noncommProd (fun v ↦ (φ (of (⊤ : SimpleGraph V) M v (f v))).val w) hs₂ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, map_mul, Submonoid.coe_mul,
      Pi.mul_apply, ih, Finset.noncommProd_insert_of_notMem _ _ _ _ ha]

/-- Over the complete graph `⊤`, `MonoidGraphProduct ⊤ M` is canonically isomorphic to the
restricted direct product `RestrictedProd M`. -/
noncomputable def topEquivRestrictedProd :
    (⊤ : SimpleGraph V).MonoidGraphProduct M ≃* RestrictedProd M := by
  classical
  let toRP : (⊤ : SimpleGraph V).MonoidGraphProduct M →* RestrictedProd M :=
    lift (restrictedProdSingle M) fun u v hadj x y ↦ by
      rw [commute_iff_eq]; ext w
      change (restrictedProdSingle M u x).val w * (restrictedProdSingle M v y).val w =
        (restrictedProdSingle M v y).val w * (restrictedProdSingle M u x).val w
      by_cases hwu : w = u
      · subst hwu; simp [hadj.ne]
      · simp [hwu]
  let fromRP : RestrictedProd M →* (⊤ : SimpleGraph V).MonoidGraphProduct M :=
    { toFun := fun f ↦
        (restrictedProdSupp f).noncommProd (fun v ↦ of (⊤ : SimpleGraph V) M v (f.val v))
          (commute_top_of M f.val _)
      map_one' := by
        have hemp : restrictedProdSupp (1 : RestrictedProd M) = ∅ := by
          ext v; simp [mem_restrictedProdSupp_iff]
        rw [hemp, Finset.noncommProd_empty]
      map_mul' := fun f g ↦ by
        let S : Finset V := restrictedProdSupp f ∪ restrictedProdSupp g
        have hfg : restrictedProdSupp (f * g) ⊆ S := fun v hv ↦ by
          rw [mem_restrictedProdSupp_iff] at hv
          simp only [S, Finset.mem_union, mem_restrictedProdSupp_iff]
          by_contra h; push Not at h; exact hv (by simp [h.1, h.2])
        have hprod_eq (h : RestrictedProd M) (hh : restrictedProdSupp h ⊆ S) :
            (restrictedProdSupp h).noncommProd (fun v ↦ of (⊤ : SimpleGraph V) M v (h.val v))
              (commute_top_of M h.val _) =
            S.noncommProd (fun v ↦ of (⊤ : SimpleGraph V) M v (h.val v))
              (commute_top_of M h.val S) := by
          have hunion : restrictedProdSupp h ∪ (S \ restrictedProdSupp h) = S :=
            Finset.union_sdiff_of_subset hh
          have hrest : (S \ restrictedProdSupp h).noncommProd
              (fun v ↦ of (⊤ : SimpleGraph V) M v (h.val v))
              ((commute_top_of M h.val S).mono (by simp)) = 1 := by
            rw [Finset.noncommProd_eq_pow_card _ _ _ 1 fun v hv ↦ ?_, one_pow]
            simp [not_not.mp ((mem_restrictedProdSupp_iff h v).not.mp (Finset.mem_sdiff.mp hv).2)]
          calc
            (restrictedProdSupp h).noncommProd (fun v ↦ of (⊤ : SimpleGraph V) M v (h.val v))
                (commute_top_of M h.val _)
              = (restrictedProdSupp h).noncommProd (fun v ↦ of (⊤ : SimpleGraph V) M v (h.val v))
                  ((commute_top_of M h.val S).mono (hunion ▸ Finset.subset_union_left)) *
                (S \ restrictedProdSupp h).noncommProd
                  (fun v ↦ of (⊤ : SimpleGraph V) M v (h.val v))
                  ((commute_top_of M h.val S).mono (by simp)) := by rw [hrest, mul_one]
            _ = (restrictedProdSupp h ∪ (S \ restrictedProdSupp h)).noncommProd
                  (fun v ↦ of (⊤ : SimpleGraph V) M v (h.val v))
                  (by rw [hunion]; exact commute_top_of M h.val S) :=
                (Finset.noncommProd_union_of_disjoint Finset.disjoint_sdiff _ _).symm
            _ = S.noncommProd (fun v ↦ of (⊤ : SimpleGraph V) M v (h.val v))
                  (commute_top_of M h.val S) := by congr 1
        rw [hprod_eq (f * g) hfg, hprod_eq f Finset.subset_union_left,
          hprod_eq g Finset.subset_union_right]
        simp only [Submonoid.coe_mul, Pi.mul_apply, map_mul]
        exact Finset.noncommProd_mul_distrib (fun v ↦ of (⊤ : SimpleGraph V) M v (f.val v))
          (fun v ↦ of (⊤ : SimpleGraph V) M v (g.val v)) (commute_top_of M f.val S)
          (commute_top_of M g.val S)
          (fun u _ v _ huv ↦ commute_of_adj (Γ := (⊤ : SimpleGraph V)) (by simpa using huv) _ _) }
  refine MonoidHom.toMulEquiv toRP fromRP ?_ ?_
  · ext v x
    change fromRP (toRP (of (⊤ : SimpleGraph V) M v x)) = of (⊤ : SimpleGraph V) M v x
    rw [show toRP (of (⊤ : SimpleGraph V) M v x) = restrictedProdSingle M v x from
      lift_of (Γ := (⊤ : SimpleGraph V)) _ _ v x]
    change (restrictedProdSupp (restrictedProdSingle M v x)).noncommProd
      (fun u ↦ of (⊤ : SimpleGraph V) M u ((restrictedProdSingle M v x).val u))
      (commute_top_of M (restrictedProdSingle M v x).val _) = of (⊤ : SimpleGraph V) M v x
    by_cases hx : x = 1
    · subst hx
      have hemp : restrictedProdSupp (restrictedProdSingle M v 1) = ∅ := by
        ext u; simp [mem_restrictedProdSupp_iff]
      rw [hemp, Finset.noncommProd_empty, map_one]
    · have hsing : restrictedProdSupp (restrictedProdSingle M v x) = {v} := by
        ext u; simp only [mem_restrictedProdSupp_iff, Finset.mem_singleton]
        by_cases huv : u = v
        · subst huv; simp [hx]
        · simp [huv]
      rw [hsing, Finset.noncommProd_singleton]; simp
  · ext f w
    have hto : ∀ v, (toRP (of (⊤ : SimpleGraph V) M v (f.val v))).val w =
        (restrictedProdSingle M v (f.val v)).val w := fun v ↦
      congrArg (fun g : RestrictedProd M ↦ g.val w)
        (lift_of (Γ := (⊤ : SimpleGraph V)) _ _ v (f.val v))
    have hcomm1 : ((restrictedProdSupp f : Finset V) : Set V).Pairwise
        (Function.onFun Commute fun v ↦ (toRP (of (⊤ : SimpleGraph V) M v (f.val v))).val w) := by
      intro a _ b _ _; simp only [Function.onFun, hto]
      by_cases haw : a = w
      · subst haw; by_cases hbw : b = a
        · subst hbw; exact Commute.refl _
        · rw [restrictedProdSingle_apply_of_ne M (Ne.symm hbw)]; exact Commute.one_right _
      · rw [restrictedProdSingle_apply_of_ne M (Ne.symm haw)]; exact Commute.one_left _
    change (toRP ((restrictedProdSupp f).noncommProd
      (fun v ↦ of (⊤ : SimpleGraph V) M v (f.val v)) (commute_top_of M f.val _))).val w = f.val w
    rw [apply_noncommProd M toRP f.val (restrictedProdSupp f) w (commute_top_of M f.val _) hcomm1]
    by_cases hw : w ∈ restrictedProdSupp f
    · have herase : ((restrictedProdSupp f).erase w).noncommProd
          (fun v ↦ (toRP (of (⊤ : SimpleGraph V) M v (f.val v))).val w)
          (hcomm1.mono (by simp)) = 1 := by
        rw [Finset.noncommProd_eq_pow_card _ _ _ 1 fun v hv ↦ ?_, one_pow]
        rw [hto, restrictedProdSingle_apply_of_ne M (Finset.mem_erase.mp hv).1.symm]
      rw [← Finset.noncommProd_erase_mul (restrictedProdSupp f) hw _ hcomm1, herase, one_mul, hto,
        restrictedProdSingle_apply_same]
    · rw [Finset.noncommProd_eq_pow_card _ _ _ 1 fun v hv ↦ ?_, one_pow]
      · exact (not_not.mp ((mem_restrictedProdSupp_iff f w).not.mp hw)).symm
      · rw [hto, restrictedProdSingle_apply_of_ne M (fun h : w = v ↦ hw (h ▸ hv))]

/-- When `V` is finite, `RestrictedProd M` is canonically isomorphic to `∀ v, M v`. -/
def restrictedProdEquivPi [Finite V] : RestrictedProd M ≃* ∀ v, M v :=
  (Submonoid.topEquiv.symm.trans
    (MulEquiv.submonoidCongr (by ext f; simp [Set.toFinite]))).symm

/-- Over the complete graph `⊤` on a finite vertex type `V`, `MonoidGraphProduct ⊤ M` is
canonically isomorphic to the direct product `∀ v, M v`. -/
noncomputable def topEquivPi [Finite V] :
    (⊤ : SimpleGraph V).MonoidGraphProduct M ≃* ∀ v, M v :=
  (topEquivRestrictedProd M).trans (restrictedProdEquivPi M)

end TopSpecialization

end SimpleGraph.MonoidGraphProduct

end

@[expose] public section

namespace SimpleGraph.MonoidGraphProduct

section Presentation

variable {V : Type*}

/-- Presentation relations `R_id ∪ R_v ∪ R_e` on `FreeMonoid (Σ v, M v)` defining the graph
product `Γ.MonoidGraphProduct M`. -/
inductive presentationRels (Γ : SimpleGraph V) (M : V → Type*) [∀ v, Monoid (M v)] :
    FreeMonoid (Σ v, M v) → FreeMonoid (Σ v, M v) → Prop
  | of_one (v : V) : presentationRels Γ M (FreeMonoid.of ⟨v, 1⟩) 1
  | of_mul {v : V} (x y : M v) :
      presentationRels Γ M
        (FreeMonoid.of ⟨v, x⟩ * FreeMonoid.of ⟨v, y⟩) (FreeMonoid.of ⟨v, x * y⟩)
  | of_adj {u v : V} (h : Γ.Adj u v) (x : M u) (y : M v) :
      presentationRels Γ M
        (FreeMonoid.of ⟨u, x⟩ * FreeMonoid.of ⟨v, y⟩)
        (FreeMonoid.of ⟨v, y⟩ * FreeMonoid.of ⟨u, x⟩)

/-- Canonical isomorphism between `PresentedMonoid (presentationRels Γ M)` and
`MonoidGraphProduct Γ M`. -/
def presentationEquiv (Γ : SimpleGraph V) (M : V → Type*) [∀ v, Monoid (M v)] :
    PresentedMonoid (presentationRels Γ M) ≃* MonoidGraphProduct Γ M := by
  let toGP : PresentedMonoid (presentationRels Γ M) →* MonoidGraphProduct Γ M :=
    PresentedMonoid.lift (fun p : Σ v, M v ↦ of Γ M p.1 p.2) fun a b hrel ↦ by
      rcases hrel with v | ⟨x, y⟩ | ⟨hadj, x, y⟩
      · simp
      · simp
      · simp only [FreeMonoid.lift_eval_of, map_mul]; exact of_mul_of_comm hadj x y
  let fromGP : MonoidGraphProduct Γ M →* PresentedMonoid (presentationRels Γ M) :=
    lift (fun v ↦
      { toFun := fun x ↦ PresentedMonoid.of (presentationRels Γ M) ⟨v, x⟩
        map_one' := (PresentedMonoid.mk_eq_mk_of_rel (.of_one v)).trans
          (map_one (PresentedMonoid.mk (presentationRels Γ M)))
        map_mul' := fun x y ↦ (PresentedMonoid.mk_eq_mk_of_rel (.of_mul x y)).symm })
      fun u v hadj x y ↦ PresentedMonoid.mk_eq_mk_of_rel (.of_adj hadj x y)
  refine MonoidHom.toMulEquiv toGP fromGP ?_ ?_
  · ext ⟨v, x⟩
    change fromGP (toGP (PresentedMonoid.of (presentationRels Γ M) ⟨v, x⟩)) =
      PresentedMonoid.of (presentationRels Γ M) ⟨v, x⟩
    rw [show toGP (PresentedMonoid.of (presentationRels Γ M) ⟨v, x⟩) = of Γ M v x from
      PresentedMonoid.lift_of _ _]
    exact lift_of (Γ := Γ) _ _ v x
  · ext v x
    change toGP (fromGP (of Γ M v x)) = of Γ M v x
    rw [show fromGP (of Γ M v x) = PresentedMonoid.of (presentationRels Γ M) ⟨v, x⟩ from
      lift_of (Γ := Γ) _ _ v x]
    exact PresentedMonoid.lift_of _ _

end Presentation

section Syllables

variable {V : Type*}

/-- The syllable alphabet `Σ v : V, {x : M v // x ≠ 1}` of non-identity vertex elements. -/
abbrev Syllable (M : V → Type*) [∀ v, One (M v)] : Type _ := Σ v : V, {x : M v // x ≠ 1}

/-- Evaluates a syllable word in `MonoidGraphProduct Γ M` as the product of its vertex images. -/
def evalWord (Γ : SimpleGraph V) {M : V → Type*} [∀ v, Monoid (M v)] :
    List (Syllable M) → MonoidGraphProduct Γ M
  | [] => 1
  | s :: W => of Γ M s.1 s.2.val * evalWord Γ W

/-- Evaluation of the empty syllable word returns `1`. -/
@[simp, grind =] theorem evalWord_nil (Γ : SimpleGraph V) {M : V → Type*} [∀ v, Monoid (M v)] :
    evalWord Γ ([] : List (Syllable M)) = 1 := rfl

/-- Evaluation of `s :: W` multiplies `of Γ M s.1 s.2.1` on the left of `evalWord Γ W`. -/
@[simp, grind =] theorem evalWord_cons (Γ : SimpleGraph V) {M : V → Type*} [∀ v, Monoid (M v)]
    (s : Syllable M) (W : List (Syllable M)) :
    evalWord Γ (s :: W) = of Γ M s.1 s.2.val * evalWord Γ W := rfl

/-- Evaluation of a single-syllable word returns the corresponding vertex generator. -/
@[grind =] theorem evalWord_singleton (Γ : SimpleGraph V) {M : V → Type*} [∀ v, Monoid (M v)]
    (s : Syllable M) : evalWord Γ [s] = of Γ M s.1 s.2.val := mul_one _

/-- Word evaluation distributes multiplicatively over list concatenation. -/
@[simp, grind =] theorem evalWord_append (Γ : SimpleGraph V) {M : V → Type*} [∀ v, Monoid (M v)]
    (W₁ W₂ : List (Syllable M)) :
    evalWord Γ (W₁ ++ W₂) = evalWord Γ W₁ * evalWord Γ W₂ := by
  induction W₁ with | nil => simp | cons _ _ ih => simp [ih, mul_assoc]

/-- An elementary shuffle swaps two adjacent syllables whose vertices span an edge of `Γ`. -/
inductive ShuffleStep (Γ : SimpleGraph V) {M : V → Type*} [∀ v, One (M v)] :
    List (Syllable M) → List (Syllable M) → Prop
  | swap (pre suf : List (Syllable M)) (s t : Syllable M) (h : Γ.Adj s.1 t.1) :
      ShuffleStep Γ (pre ++ s :: t :: suf) (pre ++ t :: s :: suf)

/-- Shuffle equivalence `≡_sh` on syllable words generated by `ShuffleStep Γ`. -/
def ShuffleEquiv (Γ : SimpleGraph V) {M : V → Type*} [∀ v, One (M v)] :
    List (Syllable M) → List (Syllable M) → Prop :=
  Relation.EqvGen (ShuffleStep Γ)

/-- Definitional equation for `ShuffleEquiv Γ W₁ W₂`. -/
theorem shuffleEquiv_def (Γ : SimpleGraph V) {M : V → Type*} [∀ v, One (M v)]
    (W₁ W₂ : List (Syllable M)) :
    ShuffleEquiv Γ W₁ W₂ = Relation.EqvGen (ShuffleStep Γ) W₁ W₂ := rfl

/-- The `Setoid` of syllable words modulo shuffle equivalence `ShuffleEquiv Γ`. -/
def shuffleSetoid (Γ : SimpleGraph V) (M : V → Type*) [∀ v, One (M v)] :
    Setoid (List (Syllable M)) :=
  ⟨ShuffleEquiv Γ, Relation.EqvGen.equivalence _⟩

/-- A syllable word `W` is reduced with respect to `Γ` if between any `i < j` with equal vertex `v`,
some intermediate `i < k < j` has vertex non-adjacent to `v`. -/
def IsReducedWord (Γ : SimpleGraph V) {M : V → Type*} [∀ v, One (M v)] (W : List (Syllable M)) :
    Prop :=
  ∀ i j : Fin W.length, i < j → (W[i]).1 = (W[j]).1 →
    ∃ k : Fin W.length, i < k ∧ k < j ∧ ¬ Γ.Adj (W[i]).1 (W[k]).1

/-- Definitional characterization of `IsReducedWord Γ W`. -/
theorem isReducedWord_def (Γ : SimpleGraph V) {M : V → Type*} [∀ v, One (M v)]
    (W : List (Syllable M)) :
    IsReducedWord Γ W ↔
      ∀ i j : Fin W.length, i < j → (W[i]).1 = (W[j]).1 →
        ∃ k : Fin W.length, i < k ∧ k < j ∧ ¬ Γ.Adj (W[i]).1 (W[k]).1 :=
  Iff.rfl

/-- The empty syllable word is reduced. -/
@[simp] theorem isReducedWord_nil (Γ : SimpleGraph V) {M : V → Type*} [∀ v, One (M v)] :
    IsReducedWord Γ ([] : List (Syllable M)) := fun i ↦ Fin.elim0 i

/-- Every single-syllable word is reduced. -/
@[simp] theorem isReducedWord_singleton (Γ : SimpleGraph V) {M : V → Type*} [∀ v, One (M v)]
    (s : Syllable M) : IsReducedWord Γ [s] := by
  intro i j hij; have : i.val < 1 := i.isLt; have : j.val < 1 :=
    j.isLt; change i.val < j.val at hij; omega

section ShuffleLemmas

variable {Γ : SimpleGraph V} {M : V → Type*} [∀ v, One (M v)]

/-- `ShuffleStep Γ` is symmetric. -/
theorem ShuffleStep.symm {W₁ W₂ : List (Syllable M)} : ShuffleStep Γ W₁ W₂ → ShuffleStep Γ W₂ W₁
  | .swap pre suf s t hadj => .swap pre suf t s hadj.symm

/-- `ShuffleStep Γ` is preserved by prepending a syllable. -/
theorem ShuffleStep.cons (a : Syllable M) {W₁ W₂ : List (Syllable M)} :
    ShuffleStep Γ W₁ W₂ → ShuffleStep Γ (a :: W₁) (a :: W₂)
  | .swap pre suf s t hadj => by simpa using ShuffleStep.swap (a :: pre) suf s t hadj

/-- `ShuffleStep Γ` is preserved by appending a suffix word on the right. -/
theorem ShuffleStep.append_right (R : List (Syllable M)) {W₁ W₂ : List (Syllable M)} :
    ShuffleStep Γ W₁ W₂ → ShuffleStep Γ (W₁ ++ R) (W₂ ++ R)
  | .swap pre suf s t hadj => by
      simpa only [List.append_assoc, List.cons_append] using ShuffleStep.swap pre (suf ++ R) s t
        hadj

/-- An elementary shuffle yields a list permutation. -/
theorem ShuffleStep.perm {W₁ W₂ : List (Syllable M)} : ShuffleStep Γ W₁ W₂ → W₁.Perm W₂
  | .swap pre suf s t _ => List.Perm.append_left pre (List.Perm.swap t s suf)

/-- Reflexivity of `ShuffleEquiv Γ`. -/
@[refl] theorem ShuffleEquiv.refl (W : List (Syllable M)) :
    ShuffleEquiv Γ W W := Relation.EqvGen.refl W

/-- Inclusion of an elementary shuffle into `ShuffleEquiv Γ`. -/
theorem ShuffleEquiv.of_step {W₁ W₂ : List (Syllable M)} (h : ShuffleStep Γ W₁ W₂) :
    ShuffleEquiv Γ W₁ W₂ := .rel _ _ h

/-- Symmetry of `ShuffleEquiv Γ`. -/
@[symm] theorem ShuffleEquiv.symm {W₁ W₂ : List (Syllable M)} (h : ShuffleEquiv Γ W₁ W₂) :
    ShuffleEquiv Γ W₂ W₁ := Relation.EqvGen.symm _ _ h

/-- Transitivity of `ShuffleEquiv Γ`. -/
@[trans] theorem ShuffleEquiv.trans {W₁ W₂ W₃ : List (Syllable M)} (h₁ : ShuffleEquiv Γ W₁ W₂)
    (h₂ : ShuffleEquiv Γ W₂ W₃) : ShuffleEquiv Γ W₁ W₃ :=
  Relation.EqvGen.trans _ _ _ h₁ h₂

/-- `ShuffleEquiv Γ` coincides with the reflexive-transitive closure of `ShuffleStep Γ`. -/
theorem shuffleEquiv_iff_reflTransGen {W₁ W₂ : List (Syllable M)} :
    ShuffleEquiv Γ W₁ W₂ ↔ Relation.ReflTransGen (ShuffleStep Γ) W₁ W₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | rel _ _ hs => exact .single hs
    | refl _ => exact .refl
    | symm _ _ _ ih =>
      clear * - ih; induction ih with
      | refl => exact .refl
      | tail _ hstep ih₂ => exact (Relation.ReflTransGen.single hstep.symm).trans ih₂
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · induction h with | refl => exact .refl _ | tail _ hstep ih => exact ih.trans (.of_step hstep)

/-- Prepending a syllable preserves `ShuffleEquiv Γ`. -/
theorem ShuffleEquiv.cons (a : Syllable M) {W₁ W₂ : List (Syllable M)} (h : ShuffleEquiv Γ W₁ W₂) :
    ShuffleEquiv Γ (a :: W₁) (a :: W₂) := by
  induction h with
  | rel _ _ hs => exact .of_step (hs.cons a) | refl _ => exact .refl _
  | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Appending a prefix word on the left preserves `ShuffleEquiv Γ`. -/
theorem ShuffleEquiv.append_left (L : List (Syllable M)) {W₁ W₂ : List (Syllable M)}
    (h : ShuffleEquiv Γ W₁ W₂) : ShuffleEquiv Γ (L ++ W₁) (L ++ W₂) := by
  induction L with | nil => simpa using h | cons a _ ih => simpa using ih.cons a

/-- Appending a suffix word on the right preserves `ShuffleEquiv Γ`. -/
theorem ShuffleEquiv.append_right (R : List (Syllable M)) {W₁ W₂ : List (Syllable M)}
    (h : ShuffleEquiv Γ W₁ W₂) : ShuffleEquiv Γ (W₁ ++ R) (W₂ ++ R) := by
  induction h with
  | rel _ _ hs => exact .of_step (hs.append_right R) | refl _ => exact .refl _
  | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Concatenation respects `ShuffleEquiv Γ` in both arguments. -/
theorem ShuffleEquiv.append {A₁ A₂ B₁ B₂ : List (Syllable M)} (hA : ShuffleEquiv Γ A₁ A₂)
    (hB : ShuffleEquiv Γ B₁ B₂) : ShuffleEquiv Γ (A₁ ++ B₁) (A₂ ++ B₂) :=
  (hA.append_right B₁).trans (hB.append_left A₂)

/-- Shuffle-equivalent syllable words are permutations of one another. -/
theorem ShuffleEquiv.perm {W₁ W₂ : List (Syllable M)} (h : ShuffleEquiv Γ W₁ W₂) : W₁.Perm W₂ := by
  induction h with
  | rel _ _ hs => exact hs.perm | refl _ => exact .refl _
  | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Shuffle-equivalent syllable words have the same length. -/
theorem ShuffleEquiv.length_eq {W₁ W₂ : List (Syllable M)} (h : ShuffleEquiv Γ W₁ W₂) :
    W₁.length = W₂.length := h.perm.length_eq

/-- Only the empty word is shuffle-equivalent to `[]`. -/
@[simp] theorem shuffleEquiv_nil_iff {W : List (Syllable M)} : ShuffleEquiv Γ [] W ↔ W = [] :=
  ⟨fun h ↦ List.eq_nil_of_length_eq_zero h.length_eq.symm, by rintro rfl; exact .refl []⟩

/-- Moving a syllable `s` past a prefix `pre` of adjacent-vertex syllables preserves shuffle
equivalence. -/
theorem shuffleEquiv_cons_append_of_adj (s : Syllable M) {pre : List (Syllable M)}
    (suf : List (Syllable M)) (hpre : ∀ a ∈ pre, Γ.Adj s.1 a.1) :
    ShuffleEquiv Γ (s :: (pre ++ suf)) (pre ++ s :: suf) := by
  induction pre with
  | nil => exact .refl _
  | cons a pre ih =>
    refine (ShuffleEquiv.of_step (.swap [] (pre ++ suf) s a (hpre a List.mem_cons_self))).trans ?_
    simpa using (ih fun b hb ↦ hpre b (List.mem_cons_of_mem a hb)).cons a

private lemma split_swap_aux {s x y : Syllable M} {hadj : Γ.Adj x.1 y.1}
    {A B pre suf : List (Syllable M)} (hU' : A ++ x :: y :: B = pre ++ s :: suf)
    (hpre : ∀ a ∈ pre, Γ.Adj s.1 a.1) :
    ∃ pre' suf' : List (Syllable M), A ++ y :: x :: B = pre' ++ s :: suf' ∧
      (∀ a ∈ pre', Γ.Adj s.1 a.1) ∧ ShuffleEquiv (Γ := Γ) (pre ++ suf) (pre' ++ suf') := by
  induction A generalizing pre with
  | nil =>
    rcases pre with _ | ⟨a, _ | ⟨b, pre₂⟩⟩
    · simp only [List.nil_append, List.cons.injEq] at hU'; rcases hU' with ⟨rfl, rfl⟩
      exact ⟨[y], B, rfl, fun a ha ↦ (List.mem_singleton.mp ha) ▸ hadj, .refl _⟩
    · simp only [List.nil_append, List.cons_append, List.cons.injEq] at hU'
      rcases hU' with ⟨rfl, rfl, rfl⟩; exact ⟨[], x :: B, rfl, by simp, .refl _⟩
    · simp only [List.nil_append, List.cons_append, List.cons.injEq] at hU'
      rcases hU' with ⟨rfl, rfl, rfl⟩
      refine ⟨y :: x :: pre₂, suf, rfl, fun c hc ↦ hpre c (by simp at hc ⊢; tauto), ?_⟩
      simpa using ShuffleEquiv.of_step (.swap [] (pre₂ ++ suf) x y hadj)
  | cons c A ih =>
    rcases pre with _ | ⟨a, pre₁⟩
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hU'
      rcases hU' with ⟨rfl, rfl⟩
      exact ⟨[], A ++ y :: x :: B, rfl, by simp, by simpa using .of_step (.swap A B x y hadj)⟩
    · simp only [List.cons_append, List.cons.injEq] at hU'; rcases hU' with ⟨rfl, hrest⟩
      obtain ⟨pre', suf', heq', hpre', hsh'⟩ := ih hrest fun d hd ↦ hpre d (List.mem_cons_of_mem _
        hd)
      exact ⟨_ :: pre', suf', by simp [heq'], fun d hd ↦ (List.mem_cons.mp hd).elim (fun h ↦ h ▸
        hpre _ List.mem_cons_self) (hpre' d), hsh'.cons _⟩

/-- Characterization of `ShuffleEquiv Γ (s :: U) U'` by splitting `U'` around an occurrence of `s`
preceded only by syllables adjacent to `s.1`. -/
theorem shuffleEquiv_cons_iff {s : Syllable M} {U U' : List (Syllable M)} :
    ShuffleEquiv Γ (s :: U) U' ↔
      ∃ pre suf : List (Syllable M), U' = pre ++ s :: suf ∧
        (∀ a ∈ pre, Γ.Adj s.1 a.1) ∧ ShuffleEquiv Γ U (pre ++ suf) := by
  refine ⟨fun h ↦ ?_, fun ⟨pre, suf, hU', hpre, hsh⟩ ↦ hU' ▸ (hsh.cons s).trans
    (shuffleEquiv_cons_append_of_adj s suf hpre)⟩
  rw [shuffleEquiv_iff_reflTransGen] at h
  induction h with
  | refl => exact ⟨[], U, rfl, by simp, .refl U⟩
  | tail _ hstep ih =>
    rcases ih with ⟨pre, suf, hU', hpre, hsh⟩; rcases hstep with ⟨A, B, x, y, hadj⟩
    obtain ⟨pre', suf', hU'', hpre', hsh'⟩ := split_swap_aux (hadj := hadj) hU' hpre
    exact ⟨pre', suf', hU'', hpre', hsh.trans hsh'⟩

/-- Cancellation of leading equal-vertex syllables under `ShuffleEquiv Γ`. -/
theorem shuffleEquiv_cons_cons_of_fst_eq {s s' : Syllable M} {U U' : List (Syllable M)}
    (hv : s'.1 = s.1) (h : ShuffleEquiv Γ (s :: U) (s' :: U')) :
    s = s' ∧ ShuffleEquiv Γ U U' := by
  obtain ⟨_ | ⟨_, _⟩, _, heq, hpre, hsh⟩ := shuffleEquiv_cons_iff.mp h
  · obtain ⟨rfl, rfl⟩ := List.cons.inj heq; exact ⟨rfl, hsh⟩
  · obtain ⟨rfl, _⟩ := List.cons.inj heq
    exact (Γ.loopless.irrefl s.1 (hv ▸ hpre s' List.mem_cons_self)).elim

/-- **Token-Deletion Cancellation Lemma**: if `s :: U` is shuffle-equivalent to `U'`, then the
positions in `U'` of vertex `s.1` have a least index `q`, with `U'[q] = s` and `ShuffleEquiv Γ U
(U'.eraseIdx q)`. -/
theorem exists_isLeast_eraseIdx_of_shuffleEquiv_cons {s : Syllable M} {U U' : List (Syllable M)}
    (h : ShuffleEquiv Γ (s :: U) U') :
    ∃ q : Fin U'.length, IsLeast {r : Fin U'.length | (U'[r]).1 = s.1} q ∧ U'[q] = s ∧
      (∀ r : Fin U'.length, r < q →
        Γ.Adj s.1 (U'[r]).1) ∧ ShuffleEquiv Γ U (U'.eraseIdx q.val) := by
  rcases shuffleEquiv_cons_iff.mp h with ⟨pre, suf, rfl, hpre, hsh⟩
  refine ⟨⟨pre.length, by simp⟩, ⟨by simp, fun r hr ↦ ?_⟩, by simp, fun r hr ↦ ?_, by
    simpa [List.eraseIdx_append_of_length_le (Nat.le_refl pre.length)] using hsh⟩
  · by_contra hlt; have hlt' : r.val < pre.length := Nat.lt_of_not_ge hlt
    have hmem : (pre ++ s :: suf)[r.val] ∈ pre := by
      rw [List.getElem_append_left hlt']; exact List.getElem_mem hlt'
    exact (hpre _ hmem).ne' hr
  · have hlt' : r.val < pre.length := hr; change Γ.Adj s.1 (pre ++ s :: suf)[r.val].1
    rw [List.getElem_append_left hlt']; exact hpre _ (List.getElem_mem hlt')

/-- Dropping the leading syllable of a reduced word preserves reducedness. -/
theorem IsReducedWord.tail {s : Syllable M} {W : List (Syllable M)}
    (hW : IsReducedWord Γ (s :: W)) : IsReducedWord Γ W := fun i j hij hv ↦ by
  obtain ⟨k, hik, hkj, hnotadj⟩ := hW i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij) hv
  cases k using Fin.cases with
  | zero => exact (Nat.not_lt_zero _ hik).elim
  | succ k' => exact ⟨k', Fin.succ_lt_succ_iff.mp hik, Fin.succ_lt_succ_iff.mp hkj, hnotadj⟩

/-- Suffixes of reduced words are reduced. -/
theorem IsReducedWord.of_isSuffix {W₁ W₂ : List (Syllable M)} (hsuf : W₁ <:+ W₂)
    (hW : IsReducedWord Γ W₂) : IsReducedWord Γ W₁ := by
  rcases hsuf with ⟨pre, rfl⟩
  induction pre with | nil => exact hW | cons _ _ ih => exact ih hW.tail

/-- Prefixes of reduced words are reduced. -/
theorem IsReducedWord.of_isPrefix {W₁ W₂ : List (Syllable M)} (hpre : W₁ <+: W₂)
    (hW : IsReducedWord Γ W₂) : IsReducedWord Γ W₁ := by
  rcases hpre with ⟨suf, rfl⟩; intro i j hij hv
  let i' : Fin (W₁ ++ suf).length := ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by simp)⟩
  let j' : Fin (W₁ ++ suf).length := ⟨j.val, Nat.lt_of_lt_of_le j.isLt (by simp)⟩
  have hgi : (W₁ ++ suf)[i'] = W₁[i] := List.getElem_append_left i.isLt
  have hgj : (W₁ ++ suf)[j'] = W₁[j] := List.getElem_append_left j.isLt
  obtain ⟨k, hik, hkj, hnotadj⟩ := hW i' j' hij (by simpa [hgi, hgj] using hv)
  have hk_lt : k.val < W₁.length := Nat.lt_trans hkj j.isLt
  exact ⟨⟨k.val, hk_lt⟩, hik, hkj, by simpa [hgi, List.getElem_append_left hk_lt] using hnotadj⟩

/-- Contiguous subwords (`List.IsInfix`) of reduced words are reduced. -/
theorem IsReducedWord.of_isInfix {W₁ W₂ : List (Syllable M)} (hinf : W₁ <:+: W₂)
    (hW : IsReducedWord Γ W₂) : IsReducedWord Γ W₁ := by
  rcases hinf with ⟨pre, suf, rfl⟩; exact (hW.of_isPrefix ⟨suf, rfl⟩).of_isSuffix ⟨pre, rfl⟩

/-- Adjacent syllables in a reduced word lie over distinct vertices. -/
theorem IsReducedWord.isChain {W : List (Syllable M)} (hW : IsReducedWord Γ W) :
    W.IsChain fun s t ↦ s.1 ≠ t.1 := by
  induction W with
  | nil => exact .nil
  | cons s W ih =>
    rcases W with _ | ⟨t, W'⟩
    · exact .singleton s
    · refine .cons_cons (fun hst ↦ ?_) (ih hW.tail)
      obtain ⟨k, hk0, hk1, _⟩ := hW ⟨0, by simp⟩ ⟨1, by simp⟩ Nat.zero_lt_one hst
      change 0 < k.val at hk0; change k.val < 1 at hk1; omega

/-- Inductive characterization of `IsReducedWord Γ (s :: U)` in terms of `ShuffleEquiv`. -/
theorem isReducedWord_cons_iff_not_exists_shuffleEquiv {s : Syllable M} {U : List (Syllable M)} :
    IsReducedWord Γ (s :: U) ↔
      IsReducedWord Γ U ∧ ¬ ∃ (t : Syllable M) (Z : List (Syllable M)),
        t.1 = s.1 ∧ ShuffleEquiv Γ U (t :: Z) := by
  refine ⟨fun h ↦ ⟨h.tail, fun ⟨t, Z, htv, hsh⟩ ↦ ?_⟩, fun ⟨hU, hno⟩ i j hij hv ↦ ?_⟩
  · rcases shuffleEquiv_cons_iff.mp hsh.symm with ⟨pre, suf, rfl, hpre, _⟩
    obtain ⟨k, hk0, hkj, hnotadj⟩ := h ⟨0, by simp⟩ ⟨pre.length + 1, by simp⟩ (Nat.succ_pos _) (by
      simp [htv])
    cases k using Fin.cases with
    | zero => exact Nat.lt_irrefl 0 hk0
    | succ k' =>
      have hk'_lt : k'.val < pre.length := Nat.lt_of_succ_lt_succ hkj
      have hgk : (s :: (pre ++ t :: suf))[k'.succ] = pre[k'.val] := List.getElem_append_left hk'_lt
      exact hnotadj (by simpa [hgk] using (htv ▸ hpre _ (List.getElem_mem hk'_lt)))
  · cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (Nat.lt_irrefl 0 hij).elim
      | succ j' =>
        classical by_contra! hall; apply hno
        have hsp : U = U.take j'.val ++ U[j'.val] :: U.drop (j'.val + 1) := by
          simp [List.take_append_drop]
        refine ⟨U[j'.val], U.take j'.val ++ U.drop (j'.val + 1), by simpa using hv.symm,
          (shuffleEquiv_cons_iff.mpr ⟨U.take j'.val, U.drop (j'.val + 1), hsp, fun a ha ↦ ?_, .refl
          _⟩).symm⟩
        obtain ⟨k', hk', rfl⟩ := List.mem_iff_getElem.mp ha
        have hk'_lt : k' < j'.val := by
          simpa [List.length_take, Nat.min_eq_left j'.isLt.le] using hk'
        rw [show (U.take j'.val)[k'] = U[k'] from List.getElem_take]
        simpa [show (U[j'.val]).1 = s.1 by simpa using hv.symm] using hall ⟨k' + 1, Nat.succ_lt_succ
          (hk'_lt.trans j'.isLt)⟩ (Nat.succ_pos _) (Nat.succ_lt_succ hk'_lt)
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact (Nat.not_lt_zero _ hij).elim
      | succ j' =>
        obtain ⟨k', hik', hkj', hnotadj⟩ :=
          hU i' j' (Fin.succ_lt_succ_iff.mp hij) hv
        exact ⟨k'.succ, Fin.succ_lt_succ_iff.mpr hik', Fin.succ_lt_succ_iff.mpr hkj', hnotadj⟩

/-- Reducedness is preserved by a single `ShuffleStep Γ`. -/
theorem ShuffleStep.isReducedWord {W₁ W₂ : List (Syllable M)} (hstep : ShuffleStep Γ W₁ W₂)
    (hW : IsReducedWord Γ W₁) : IsReducedWord Γ W₂ := by
  rcases hstep with ⟨pre, suf, s, t, hadj⟩
  induction pre with
  | nil =>
    simp only [List.nil_append, isReducedWord_cons_iff_not_exists_shuffleEquiv] at hW ⊢
    rcases hW with ⟨⟨hsuf, hno_t⟩, hno_s⟩
    refine ⟨⟨hsuf, fun ⟨x, Z, hxv, hsh⟩ ↦ hno_s ⟨x, t :: Z, hxv, (hsh.cons t).trans (.of_step (.swap
      [] Z t x (hxv ▸ hadj.symm)))⟩⟩, fun ⟨y, Z, hyv, hsh⟩ ↦ ?_⟩
    obtain ⟨_ | ⟨_, pre'⟩, suf', heq, _, hsh'⟩ := shuffleEquiv_cons_iff.mp hsh
    · obtain ⟨rfl, _⟩ := List.cons.inj heq; exact hadj.ne hyv
    · obtain ⟨rfl, _⟩ := List.cons.inj heq; exact hno_t ⟨y, pre' ++ suf', hyv, hsh'⟩
  | cons _ pre ih =>
    simp only [List.cons_append, isReducedWord_cons_iff_not_exists_shuffleEquiv] at hW ⊢
    exact ⟨ih hW.1, fun ⟨x, Z, hxv, hsh⟩ ↦ hW.2 ⟨x, Z, hxv, (ShuffleEquiv.of_step (.swap pre suf s t
      hadj)).trans hsh⟩⟩

/-- Reducedness is invariant under shuffle equivalence (`≡_sh`-saturation of `R`). -/
theorem ShuffleEquiv.isReducedWord_iff {W₁ W₂ : List (Syllable M)} (h : ShuffleEquiv Γ W₁ W₂) :
    IsReducedWord Γ W₁ ↔ IsReducedWord Γ W₂ := by
  rw [shuffleEquiv_iff_reflTransGen] at h
  induction h with
  | refl => exact Iff.rfl
  | tail _ hstep ih => exact ih.trans ⟨hstep.isReducedWord, hstep.symm.isReducedWord⟩

/-- **Shuffle Characterization of Reduced Words**: `W` is reduced iff every shuffle-equivalent word
`W'` has distinct vertices on adjacent syllables. -/
theorem isReducedWord_iff_forall_shuffleEquiv_isChain {W : List (Syllable M)} :
    IsReducedWord Γ W ↔ ∀ W', ShuffleEquiv Γ W W' → W'.IsChain fun s t ↦ s.1 ≠ t.1 := by
  refine ⟨fun hW _ hsh ↦ ((hsh.isReducedWord_iff).mp hW).isChain, ?_⟩
  induction W with
  | nil => intro _; exact isReducedWord_nil Γ
  | cons s U ih =>
    intro hall; rw [isReducedWord_cons_iff_not_exists_shuffleEquiv]
    refine ⟨ih fun U' hsh ↦ (hall (s :: U') (hsh.cons s)).tail, fun ⟨t, Z, htv, hsh⟩ ↦ ?_⟩
    cases hall (s :: t :: Z) (hsh.cons s) with | cons_cons hne _ => exact hne htv.symm

end ShuffleLemmas

section EvalAndReduction

variable {Γ : SimpleGraph V} {M : V → Type*} [∀ v, Monoid (M v)]

/-- An elementary shuffle preserves `evalWord Γ`. -/
theorem ShuffleStep.evalWord_eq {W₁ W₂ : List (Syllable M)} (h : ShuffleStep Γ W₁ W₂) :
    evalWord Γ W₁ = evalWord Γ W₂ := by
  rcases h with ⟨pre, suf, s, t, hadj⟩
  simp only [evalWord_append, evalWord_cons, ← mul_assoc]
  rw [mul_assoc (evalWord Γ pre), of_mul_of_comm hadj, ← mul_assoc (evalWord Γ pre)]

/-- Shuffle-equivalent syllable words evaluate to the same element in `MonoidGraphProduct Γ M`. -/
theorem ShuffleEquiv.evalWord_eq {W₁ W₂ : List (Syllable M)} (h : ShuffleEquiv Γ W₁ W₂) :
    evalWord Γ W₁ = evalWord Γ W₂ := by
  induction h with
  | rel _ _ hs => exact hs.evalWord_eq
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma not_isChain_split {W : List (Syllable M)}
    (h : ¬ W.IsChain fun s t ↦ s.1 ≠ t.1) :
    ∃ (pre : List (Syllable M)) (s t : Syllable M) (suf : List (Syllable M)),
      W = pre ++ s :: t :: suf ∧ s.1 = t.1 := by
  induction W with
  | nil => exact (h .nil).elim
  | cons a W ih =>
    rcases W with _ | ⟨b, W'⟩
    · exact (h (.singleton a)).elim
    · classical
      if hab : a.1 = b.1 then exact ⟨[], a, b, W', rfl, hab⟩
      else
        obtain ⟨pre, s, t, suf, heq, hst⟩ := ih fun hc ↦ h (.cons_cons hab hc)
        exact ⟨a :: pre, s, t, suf, by simp [heq], hst⟩

/-- Every syllable word `W` admits a reduced word `W'` with `W'.length ≤ W.length` evaluating to
the same element of `MonoidGraphProduct Γ M`. -/
theorem exists_isReducedWord_le_length_evalWord_eq (W : List (Syllable M)) :
    ∃ W' : List (Syllable M), IsReducedWord Γ W' ∧ W'.length ≤ W.length ∧
      evalWord Γ W' = evalWord Γ W := by classical
  suffices ∀ n : ℕ, ∀ W : List (Syllable M), W.length = n → ∃ W' : List (Syllable M),
      IsReducedWord Γ W' ∧ W'.length ≤ W.length ∧ evalWord Γ W' = evalWord Γ W from
    this W.length W rfl
  intro n; refine Nat.strong_induction_on n fun n ih W hlen ↦ ?_
  if hred : IsReducedWord Γ W then exact ⟨W, hred, Nat.le_refl _, rfl⟩
  else
    rw [isReducedWord_iff_forall_shuffleEquiv_isChain] at hred; push Not at hred
    obtain ⟨W₁, hsh, hnotchain⟩ := hred
    obtain ⟨pre, ⟨v, x, _⟩, ⟨v', y, _⟩, suf, hW₁, hv⟩ := not_isChain_split hnotchain
    dsimp only at hv; subst hv; have hlen₁ : W₁.length = n := hsh.length_eq.symm.trans hlen
    if hxy : x * y = 1 then
      have hlt : (pre ++ suf).length < n := by simp [← hlen₁, hW₁]
      obtain ⟨W', hW', hlen', heval'⟩ := ih _ hlt (pre ++ suf) rfl
      exact ⟨W', hW', hlen'.trans (hlen ▸ hlt).le, heval'.trans <| by
        rw [← hsh.symm.evalWord_eq, hW₁]; simp [← mul_assoc, ← map_mul, hxy]⟩
    else
      let W₂ := pre ++ ⟨v, ⟨x * y, hxy⟩⟩ :: suf
      have hlt : W₂.length < n := by simp [W₂, ← hlen₁, hW₁]
      obtain ⟨W', hW', hlen', heval'⟩ := ih W₂.length hlt W₂ rfl
      exact ⟨W', hW', hlen'.trans (hlen ▸ hlt).le, heval'.trans <| by
        rw [← hsh.symm.evalWord_eq, hW₁]
        simp only [W₂, evalWord_append, evalWord_cons, map_mul, mul_assoc]⟩

/-- Every element of `MonoidGraphProduct Γ M` is the evaluation of at least one reduced syllable
word. -/
theorem exists_isReducedWord_evalWord_eq (g : MonoidGraphProduct Γ M) :
    ∃ W : List (Syllable M), IsReducedWord Γ W ∧ evalWord Γ W = g := by
  have ⟨W₀, hW₀⟩ : ∃ W : List (Syllable M), evalWord Γ W = g := by
    induction g using induction_left with
    | one => exact ⟨[], rfl⟩
    | mul_of v x _ ih =>
      obtain ⟨W, rfl⟩ := ih; classical
      exact if hx : x = 1 then ⟨W, by simp [hx]⟩ else ⟨⟨v, ⟨x, hx⟩⟩ :: W, rfl⟩
  obtain ⟨W', hW', _, heval⟩ := exists_isReducedWord_le_length_evalWord_eq (Γ := Γ) W₀
  exact ⟨W', hW', heval.trans hW₀⟩

end EvalAndReduction

section NormalForm

variable {V : Type*}

/-- The subtype of reduced syllable words over `Γ` and `M`. -/
abbrev ReducedWord (Γ : SimpleGraph V) (M : V → Type*) [∀ v, One (M v)] : Type _ :=
  {W : List (Syllable M) // IsReducedWord Γ W}

/-- Setoid on `ReducedWord Γ M` induced by shuffle equivalence `ShuffleEquiv Γ`. -/
instance instSetoidReducedWord (Γ : SimpleGraph V) (M : V → Type*) [∀ v, One (M v)] :
    Setoid (ReducedWord Γ M) where
  r W₁ W₂ := ShuffleEquiv Γ W₁.val W₂.val
  iseqv := ⟨fun W ↦ .refl W.val, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Quotient `R / ≡_sh` of reduced words modulo shuffle equivalence. -/
abbrev ReducedQuotient (Γ : SimpleGraph V) (M : V → Type*) [∀ v, One (M v)] : Type _ :=
  Quotient (instSetoidReducedWord Γ M)

section VanDerWaerden

variable {Γ : SimpleGraph V} {M : V → Type*} [∀ v, Monoid (M v)]

private def NoHeadWord (Γ : SimpleGraph V) (v : V) (W : List (Syllable M)) : Prop :=
  ¬ ∃ (s : Syllable M) (Z : List (Syllable M)), s.1 = v ∧ ShuffleEquiv Γ W (s :: Z)

private lemma noHeadWord_iff_of_shuffleEquiv {v : V} {W₁ W₂ : List (Syllable M)}
    (h : ShuffleEquiv Γ W₁ W₂) : NoHeadWord Γ v W₁ ↔ NoHeadWord Γ v W₂ :=
  not_congr ⟨fun ⟨s, Z, hv, h₁⟩ ↦ ⟨s, Z, hv, h.symm.trans h₁⟩,
    fun ⟨s, Z, hv, h₂⟩ ↦ ⟨s, Z, hv, h.trans h₂⟩⟩

private def NoHead (Γ : SimpleGraph V) (v : V) : ReducedQuotient Γ M → Prop :=
  Quotient.lift (fun W : ReducedWord Γ M ↦ NoHeadWord Γ v W.val)
    fun _ _ h ↦ propext (noHeadWord_iff_of_shuffleEquiv h)

private def consReduced {v : V} {x : M v} (hx : x ≠ 1) (Z : ReducedWord Γ M)
    (hZ : NoHead Γ v ⟦Z⟧) : ReducedWord Γ M :=
  ⟨⟨v, ⟨x, hx⟩⟩ :: Z.val, isReducedWord_cons_iff_not_exists_shuffleEquiv.mpr ⟨Z.property, hZ⟩⟩

private noncomputable def psiFun (v : V) (x : M v)
    (z : {ω : ReducedQuotient Γ M // NoHead Γ v ω}) : ReducedQuotient Γ M := by
  classical
  exact if hx : x = 1 then z.val
    else Quotient.hrecOn z.val (motive := fun ω ↦ NoHead Γ v ω → ReducedQuotient Γ M)
      (fun Z hZ ↦ ⟦consReduced hx Z hZ⟧)
      (fun _ _ h ↦ Function.hfunext (propext (noHeadWord_iff_of_shuffleEquiv h))
        fun _ _ _ ↦ heq_of_eq (Quotient.sound (h.cons ⟨v, ⟨x, hx⟩⟩))) z.property

private lemma psiFun_one (v : V) (z : {ω : ReducedQuotient Γ M // NoHead Γ v ω}) :
    psiFun v 1 z = z.val := by
  simp [psiFun]

private lemma psiFun_ne_one {v : V} {x : M v} (hx : x ≠ 1) (Z : ReducedWord Γ M)
    (hZ : NoHead Γ v ⟦Z⟧) : psiFun v x ⟨⟦Z⟧, hZ⟩ = ⟦consReduced hx Z hZ⟧ := by
  simp only [psiFun, hx, ↓reduceDIte]; rfl

private lemma noHead_psiFun_iff (v : V) (x : M v)
    (z : {ω : ReducedQuotient Γ M // NoHead Γ v ω}) :
    NoHead Γ v (psiFun v x z) ↔ x = 1 := by
  classical
  if hx : x = 1 then subst hx; simpa [psiFun_one] using z.property
  else
    refine ⟨fun hno ↦ False.elim ?_, fun h ↦ (hx h).elim⟩
    rcases z with ⟨ω, hω⟩
    refine Quotient.inductionOn ω (fun Z hZ hno ↦ ?_) hω hno
    rw [psiFun_ne_one hx Z hZ] at hno
    exact hno ⟨⟨v, ⟨x, hx⟩⟩, Z.val, rfl, .refl _⟩

private lemma psiFun_bijective (v : V) :
    Function.Bijective
      (fun p : M v × {ω : ReducedQuotient Γ M // NoHead Γ v ω} ↦ psiFun v p.1 p.2) := by
  classical
  refine ⟨?_, fun ω ↦ ?_⟩
  · rintro ⟨x₁, z₁, hz₁⟩ ⟨x₂, z₂, hz₂⟩ heq; dsimp only at heq
    have hx_iff : x₁ = 1 ↔ x₂ = 1 := by
      rw [← noHead_psiFun_iff v x₁ ⟨z₁, hz₁⟩, heq, noHead_psiFun_iff v x₂ ⟨z₂, hz₂⟩]
    if hx₁ : x₁ = 1 then
      have hx₂ : x₂ = 1 := hx_iff.mp hx₁
      subst hx₁; subst hx₂; simp only [psiFun_one] at heq; subst heq; rfl
    else
      have hx₂ : x₂ ≠ 1 := fun h ↦ hx₁ (hx_iff.mpr h)
      refine Quotient.inductionOn₂ z₁ z₂ (fun Z₁ Z₂ hz₁ hz₂ heq ↦ ?_) hz₁ hz₂ heq
      rw [psiFun_ne_one hx₁ Z₁ hz₁, psiFun_ne_one hx₂ Z₂ hz₂] at heq
      obtain ⟨hs_eq, hZ_sh⟩ := shuffleEquiv_cons_cons_of_fst_eq (s := ⟨v, ⟨x₁, hx₁⟩⟩) (s' := ⟨v,
        ⟨x₂, hx₂⟩⟩) rfl (Quotient.exact heq)
      have hx_eq : x₁ = x₂ := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj hs_eq).2)
      subst hx_eq; exact Prod.ext rfl (Subtype.ext (Quotient.sound hZ_sh))
  · if hω : NoHead Γ v ω then exact ⟨(1, ⟨ω, hω⟩), psiFun_one v ⟨ω, hω⟩⟩
    else
      refine Quotient.inductionOn ω (fun W hnot ↦ ?_) hω
      change ¬ NoHeadWord Γ v W.val at hnot; dsimp only [NoHeadWord] at hnot; push Not at hnot
      obtain ⟨⟨v', x, hx⟩, Z, hv', hsh⟩ := hnot; dsimp only at hv'; cases hv'
      obtain ⟨hZ_red, hZ_no⟩ := isReducedWord_cons_iff_not_exists_shuffleEquiv.mp
        ((hsh.isReducedWord_iff).mp W.property)
      exact ⟨(x, ⟨⟦⟨Z, hZ_red⟩⟧, hZ_no⟩), (psiFun_ne_one hx ⟨Z, hZ_red⟩ hZ_no).trans (Quotient.sound
        hsh.symm)⟩

private noncomputable def psiEquiv (Γ : SimpleGraph V) (M : V → Type*) [∀ v, Monoid (M v)] (v : V) :
    M v × {ω : ReducedQuotient Γ M // NoHead Γ v ω} ≃ ReducedQuotient Γ M :=
  Equiv.ofBijective (fun p ↦ psiFun v p.1 p.2) (psiFun_bijective v)

private noncomputable def stepHom (Γ : SimpleGraph V) (M : V → Type*) [∀ v, Monoid (M v)] (v : V) :
    M v →* Function.End (ReducedQuotient Γ M) where
  toFun g ω :=
    let p := (psiEquiv Γ M v).symm ω
    psiEquiv Γ M v (g * p.1, p.2)
  map_one' := funext fun ω ↦ by
    dsimp only
    rw [one_mul, (psiEquiv Γ M v).apply_symm_apply]
    rfl
  map_mul' g₁ g₂ := funext fun ω ↦ by
    change psiEquiv Γ M v (g₁ * g₂ * ((psiEquiv Γ M v).symm ω).1,
      ((psiEquiv Γ M v).symm ω).2) =
      psiEquiv Γ M v (g₁ * ((psiEquiv Γ M v).symm
        (psiEquiv Γ M v (g₂ * ((psiEquiv Γ M v).symm ω).1,
          ((psiEquiv Γ M v).symm ω).2))).1,
        ((psiEquiv Γ M v).symm
          (psiEquiv Γ M v (g₂ * ((psiEquiv Γ M v).symm ω).1,
            ((psiEquiv Γ M v).symm ω).2))).2)
    rw [(psiEquiv Γ M v).symm_apply_apply, mul_assoc]

private lemma stepHom_psiFun (v : V) (g x : M v) (z : {ω : ReducedQuotient Γ M // NoHead Γ v ω}) :
    stepHom Γ M v g (psiFun v x z) = psiFun v (g * x) z := by
  change (psiEquiv Γ M v) ((g * ((psiEquiv Γ M v).symm (psiEquiv Γ M v (x, z))).1),
    ((psiEquiv Γ M v).symm (psiEquiv Γ M v (x, z))).2) = psiFun v (g * x) z
  rw [(psiEquiv Γ M v).symm_apply_apply]; rfl

private lemma noHead_psiFun_of_adj {u v : V} (hadj : Γ.Adj u v) (x : M u) {z : ReducedQuotient Γ M}
    (hu : NoHead Γ u z) (hv : NoHead Γ v z) : NoHead Γ v (psiFun u x ⟨z, hu⟩) := by
  classical
  if hx : x = 1 then subst hx; simpa [psiFun_one] using hv
  else
    refine Quotient.inductionOn z (fun Z hu hv ↦ ?_) hu hv
    rw [psiFun_ne_one hx Z hu]; rintro ⟨t, W', htv, hsh⟩
    obtain ⟨_ | ⟨_, pre⟩, suf, heq, _, hsh'⟩ := shuffleEquiv_cons_iff.mp hsh
    · obtain ⟨rfl, _⟩ := List.cons.inj heq; exact hadj.ne htv
    · obtain ⟨rfl, _⟩ := List.cons.inj heq; exact hv ⟨t, pre ++ suf, htv, hsh'⟩

private lemma psiFun_psiFun_comm_of_adj {u v : V} (hadj : Γ.Adj u v) (x : M u) (y : M v)
    {z : ReducedQuotient Γ M} (hu : NoHead Γ u z) (hv : NoHead Γ v z) :
    psiFun u x ⟨psiFun v y ⟨z, hv⟩, noHead_psiFun_of_adj hadj.symm y hv hu⟩ =
      psiFun v y ⟨psiFun u x ⟨z, hu⟩, noHead_psiFun_of_adj hadj x hu hv⟩ := by
  classical
  if hx : x = 1 then subst hx; simp [psiFun_one]
  else if hy : y = 1 then subst hy; simp [psiFun_one]
  else
    refine Quotient.inductionOn z (fun Z hu hv ↦ ?_) hu hv
    have hvu' : NoHead Γ u ⟦consReduced hy Z hv⟧ := psiFun_ne_one hy Z hv ▸ noHead_psiFun_of_adj
      hadj.symm y hv hu
    have huv' : NoHead Γ v ⟦consReduced hx Z hu⟧ := psiFun_ne_one hx Z hu ▸ noHead_psiFun_of_adj
      hadj x hu hv
    rw [show (⟨psiFun v y ⟨⟦Z⟧, hv⟩, _⟩ : {ω // NoHead Γ u ω}) = ⟨⟦consReduced hy Z hv⟧, hvu'⟩ from
      Subtype.ext (psiFun_ne_one hy Z hv), show (⟨psiFun u x ⟨⟦Z⟧, hu⟩, _⟩ : {ω // NoHead Γ v ω}) =
      ⟨⟦consReduced hx Z hu⟧, huv'⟩ from Subtype.ext (psiFun_ne_one hx Z hu), psiFun_ne_one hx _
      hvu', psiFun_ne_one hy _ huv']
    exact Quotient.sound (.of_step (.swap [] Z.val ⟨u, ⟨x, hx⟩⟩ ⟨v, ⟨y, hy⟩⟩ hadj))

private lemma exists_double_psiFun_of_adj {u v : V} (hadj : Γ.Adj u v) (ω : ReducedQuotient Γ M) :
    ∃ (x : M u) (y : M v) (z : ReducedQuotient Γ M) (hu : NoHead Γ u z) (hv : NoHead Γ v z),
      ω = psiFun u x ⟨psiFun v y ⟨z, hv⟩, noHead_psiFun_of_adj hadj.symm y hv hu⟩ := by
  classical
  obtain ⟨⟨x, ω₁, hu₁⟩, rfl⟩ := (psiEquiv Γ M u).surjective ω
  obtain ⟨⟨y, z, hv⟩, hω₁⟩ := (psiEquiv Γ M v).surjective ω₁
  change psiFun v y ⟨z, hv⟩ = ω₁ at hω₁; subst hω₁; refine ⟨x, y, z, ?_, hv, rfl⟩
  if hy : y = 1 then subst hy; simpa [psiFun_one] using hu₁
  else
    refine Quotient.inductionOn z (fun Z hv hu₁ ↦ ?_) hv hu₁
    rintro ⟨t, Z', htu, hsh⟩; rw [psiFun_ne_one hy Z hv] at hu₁
    exact hu₁ ⟨t, ⟨v, ⟨y, hy⟩⟩ :: Z', htu, (hsh.cons ⟨v, ⟨y, hy⟩⟩).trans (.of_step (.swap [] Z' ⟨v,
      ⟨y, hy⟩⟩ t (htu ▸ hadj.symm)))⟩

private lemma commute_stepHom_of_adj {u v : V} (hadj : Γ.Adj u v) (g : M u) (k : M v) :
    Commute (stepHom Γ M v k) (stepHom Γ M u g) := by
  rw [commute_iff_eq]; refine funext fun ω ↦ ?_
  obtain ⟨x, y, z, hu, hv, rfl⟩ := exists_double_psiFun_of_adj hadj ω
  change stepHom Γ M v k (stepHom Γ M u g
      (psiFun u x ⟨psiFun v y ⟨z, hv⟩, noHead_psiFun_of_adj hadj.symm y hv hu⟩)) =
    stepHom Γ M u g (stepHom Γ M v k
      (psiFun u x ⟨psiFun v y ⟨z, hv⟩, noHead_psiFun_of_adj hadj.symm y hv hu⟩))
  rw [stepHom_psiFun u g x, psiFun_psiFun_comm_of_adj hadj (g * x) y hu hv, stepHom_psiFun v k y,
    psiFun_psiFun_comm_of_adj hadj x y hu hv, stepHom_psiFun v k y, ← psiFun_psiFun_comm_of_adj hadj
    x (k * y) hu hv, stepHom_psiFun u g x, psiFun_psiFun_comm_of_adj hadj (g * x) (k * y) hu hv]

end VanDerWaerden

end NormalForm

end Syllables

end SimpleGraph.MonoidGraphProduct

end

public section

namespace SimpleGraph.MonoidGraphProduct

section ActionHomDef

variable {V : Type*} {Γ : SimpleGraph V} {M : V → Type*} [∀ v, Monoid (M v)]

/-- Van der Waerden left-regular action of `MonoidGraphProduct Γ M` on `ReducedQuotient Γ M`. -/
noncomputable def actionHom (Γ : SimpleGraph V) (M : V → Type*) [∀ v, Monoid (M v)] :
    MonoidGraphProduct Γ M →* Function.End (ReducedQuotient Γ M) :=
  lift (stepHom Γ M) fun _ _ hadj g k ↦ (commute_stepHom_of_adj hadj g k).symm

/-- Evaluating `actionHom Γ M (evalWord Γ W)` on the empty word class recovers `⟦⟨W, hW⟩⟧`. -/
theorem actionHom_evalWord_nil {W : List (Syllable M)} (hW : IsReducedWord Γ W) :
    actionHom Γ M (evalWord Γ W) ⟦⟨[], isReducedWord_nil Γ⟩⟧ = ⟦⟨W, hW⟩⟧ := by
  induction W with
  | nil => rw [evalWord_nil, map_one]; rfl
  | cons s U ih =>
    obtain ⟨v, x, hx⟩ := s
    obtain ⟨hU, hno⟩ := isReducedWord_cons_iff_not_exists_shuffleEquiv.mp hW
    rw [evalWord_cons, map_mul]
    change actionHom Γ M (of Γ M v x) (actionHom Γ M (evalWord Γ U) ⟦⟨[], isReducedWord_nil Γ⟩⟧) =
      ⟦⟨⟨v, ⟨x, hx⟩⟩ :: U, hW⟩⟧
    rw [ih hU]
    have hact : actionHom Γ M (of Γ M v x) = stepHom Γ M v x := lift_of _ _ v x
    rw [hact]
    let zU : {ω : ReducedQuotient Γ M // NoHead Γ v ω} := ⟨⟦⟨U, hU⟩⟧, hno⟩
    have h1 : (⟦⟨U, hU⟩⟧ : ReducedQuotient Γ M) = psiFun v 1 zU := (psiFun_one v zU).symm
    rw [h1, stepHom_psiFun, mul_one, psiFun_ne_one hx ⟨U, hU⟩ hno]; rfl

end ActionHomDef

end SimpleGraph.MonoidGraphProduct

end

@[expose] public section

namespace SimpleGraph.MonoidGraphProduct

section Syllables

section NormalForm

section VanDerWaerden

variable {V : Type*} {Γ : SimpleGraph V} {M : V → Type*} [∀ v, Monoid (M v)]

/-- **Green–da Costa Normal Form Theorem**: two reduced syllable words evaluate to the same
element in `MonoidGraphProduct Γ M` if and only if they are shuffle-equivalent. -/
theorem evalWord_eq_evalWord_iff {W₁ W₂ : List (Syllable M)} (h₁ : IsReducedWord Γ W₁)
    (h₂ : IsReducedWord Γ W₂) : evalWord Γ W₁ = evalWord Γ W₂ ↔ ShuffleEquiv Γ W₁ W₂ := by
  refine ⟨fun heq ↦ ?_, ShuffleEquiv.evalWord_eq⟩
  have hact := congrArg (fun g ↦ actionHom Γ M g ⟦⟨[], isReducedWord_nil Γ⟩⟧) heq
  rw [actionHom_evalWord_nil h₁, actionHom_evalWord_nil h₂] at hact
  exact Quotient.exact hact

/-- A reduced syllable word evaluates to `1` in `MonoidGraphProduct Γ M` iff it is empty. -/
theorem evalWord_eq_one_iff {W : List (Syllable M)} (hW : IsReducedWord Γ W) :
    evalWord Γ W = 1 ↔ W = [] := by
  rw [← evalWord_nil Γ, evalWord_eq_evalWord_iff hW (isReducedWord_nil Γ)]
  exact ⟨fun h ↦ shuffleEquiv_nil_iff.mp h.symm, by rintro rfl; exact .refl []⟩

/-- Canonical bijection `R / ≡_sh ≃ MonoidGraphProduct Γ M` induced by syllable-word evaluation. -/
noncomputable def reducedQuotientEquiv (Γ : SimpleGraph V) (M : V → Type*) [∀ v, Monoid (M v)] :
    ReducedQuotient Γ M ≃ MonoidGraphProduct Γ M where
  toFun := Quotient.lift (fun W : ReducedWord Γ M ↦ evalWord Γ W.val)
    fun _ _ (h : ShuffleEquiv Γ _ _) ↦ h.evalWord_eq
  invFun g := actionHom Γ M g ⟦⟨[], isReducedWord_nil Γ⟩⟧
  left_inv := Quotient.ind fun W ↦ actionHom_evalWord_nil W.property
  right_inv g := by
    obtain ⟨W, hW, rfl⟩ := exists_isReducedWord_evalWord_eq (Γ := Γ) g
    exact congrArg (Quotient.lift (fun W : ReducedWord Γ M ↦ evalWord Γ W.val)
      fun _ _ (h : ShuffleEquiv Γ _ _) ↦ h.evalWord_eq) (actionHom_evalWord_nil hW)

/-- Evaluating a reduced-word quotient representative agrees with `evalWord`. -/
@[simp, grind =] theorem reducedQuotientEquiv_mk (W : ReducedWord Γ M) :
    reducedQuotientEquiv Γ M ⟦W⟧ = evalWord Γ W.val := rfl

/-- Applying `(reducedQuotientEquiv Γ M).symm` to an evaluated reduced word recovers its class. -/
@[simp, grind =] theorem reducedQuotientEquiv_symm_evalWord {W : List (Syllable M)}
    (hW : IsReducedWord Γ W) : (reducedQuotientEquiv Γ M).symm (evalWord Γ W) = ⟦⟨W, hW⟩⟧ :=
  (reducedQuotientEquiv Γ M).symm_apply_apply ⟦⟨W, hW⟩⟧

/-- `(reducedQuotientEquiv Γ M).symm` sends `1` to the class of the empty reduced word. -/
@[simp] theorem reducedQuotientEquiv_symm_one :
    (reducedQuotientEquiv Γ M).symm 1 = ⟦⟨[], isReducedWord_nil Γ⟩⟧ := by
  simpa using reducedQuotientEquiv_symm_evalWord (M := M) (isReducedWord_nil Γ)

end VanDerWaerden

section LengthAndSupport

variable {V : Type*} {Γ : SimpleGraph V} {M : V → Type*}

/-- The finite set of vertices occurring in a syllable word `W`. -/
noncomputable def wordSupport [∀ v, One (M v)] (W : List (Syllable M)) : Finset V := by
  classical exact (W.map Sigma.fst).toFinset

/-- Membership characterization of `wordSupport W`. -/
@[simp, grind =] theorem mem_wordSupport_iff [∀ v, One (M v)] {v : V} {W : List (Syllable M)} :
    v ∈ wordSupport W ↔ ∃ s ∈ W, s.1 = v := by
  classical simp [wordSupport]

/-- The vertex support of the empty syllable word is `∅`. -/
@[simp, grind =] theorem wordSupport_nil [∀ v, One (M v)] :
    wordSupport ([] : List (Syllable M)) = ∅ := by ext v; simp

/-- The vertex support of a single-syllable word `[s]` is `{s.1}`. -/
@[simp, grind =] theorem wordSupport_singleton [∀ v, One (M v)] (s : Syllable M) :
    wordSupport [s] = {s.1} := by ext v; simp [eq_comm]

/-- Shuffle-equivalent syllable words have the same vertex support. -/
theorem ShuffleEquiv.wordSupport_eq [∀ v, One (M v)] {W₁ W₂ : List (Syllable M)}
    (h : ShuffleEquiv Γ W₁ W₂) : wordSupport W₁ = wordSupport W₂ := by
  ext v; simp only [mem_wordSupport_iff]
  exact ⟨fun ⟨s, hs, hv⟩ ↦ ⟨s, h.perm.mem_iff.mp hs, hv⟩,
    fun ⟨s, hs, hv⟩ ↦ ⟨s, h.perm.mem_iff.mpr hs, hv⟩⟩

section Monoid

variable [∀ v, Monoid (M v)]

/-- Well-defined syllable length `ℓ_syl(g)` of `g : MonoidGraphProduct Γ M`. -/
noncomputable def syllableLength (g : MonoidGraphProduct Γ M) : ℕ :=
  Quotient.lift (fun W : ReducedWord Γ M ↦ W.val.length)
    (fun _ _ h ↦ ShuffleEquiv.length_eq h) ((reducedQuotientEquiv Γ M).symm g)

/-- Definitional formula for `syllableLength g`. -/
theorem syllableLength_def (g : MonoidGraphProduct Γ M) :
    syllableLength g = Quotient.lift (fun W ↦ W.val.length) (fun _ _ ↦ ShuffleEquiv.length_eq)
      ((reducedQuotientEquiv Γ M).symm g) := rfl

/-- The syllable length of the evaluation of a reduced word `W` equals `W.length`. -/
@[simp, grind =] theorem syllableLength_evalWord_of_isReducedWord {W : List (Syllable M)}
    (hW : IsReducedWord Γ W) : syllableLength (evalWord Γ W) = W.length := by
  simp [syllableLength_def, reducedQuotientEquiv_symm_evalWord hW]

/-- Every syllable word `W` evaluates to an element of syllable length at most `W.length`. -/
theorem syllableLength_evalWord_le (W : List (Syllable M)) :
    syllableLength (evalWord Γ W) ≤ W.length := by
  obtain ⟨W', hW', hlen, heval⟩ := exists_isReducedWord_le_length_evalWord_eq (Γ := Γ) W
  rwa [← heval, syllableLength_evalWord_of_isReducedWord hW']

/-- The identity element `1 : MonoidGraphProduct Γ M` has syllable length `0`. -/
@[simp, grind =] theorem syllableLength_one : syllableLength (1 : MonoidGraphProduct Γ M) = 0 := by
  simpa using syllableLength_evalWord_of_isReducedWord (isReducedWord_nil Γ (M := M))

/-- An element of `MonoidGraphProduct Γ M` has syllable length `0` if and only if it equals `1`. -/
@[simp, grind =] theorem syllableLength_eq_zero_iff {g : MonoidGraphProduct Γ M} :
    syllableLength g = 0 ↔ g = 1 := by
  obtain ⟨W, hW, rfl⟩ := exists_isReducedWord_evalWord_eq (Γ := Γ) g
  rw [syllableLength_evalWord_of_isReducedWord hW, List.length_eq_zero_iff, evalWord_eq_one_iff hW]

/-- Every nontrivial vertex element `of Γ M v x` (`x ≠ 1`) has syllable length `1`. -/
@[simp, grind =] theorem syllableLength_of_ne_one {v : V} {x : M v} (hx : x ≠ 1) :
    syllableLength (of Γ M v x) = 1 := by
  simpa using syllableLength_evalWord_of_isReducedWord
    (isReducedWord_singleton Γ (⟨v, ⟨x, hx⟩⟩ : Syllable M))

/-- Well-defined finite vertex support `supp(g) : Finset V` of `g : MonoidGraphProduct Γ M`. -/
noncomputable def support (g : MonoidGraphProduct Γ M) : Finset V :=
  Quotient.lift (fun W : ReducedWord Γ M ↦ wordSupport W.val)
    (fun _ _ h ↦ ShuffleEquiv.wordSupport_eq h) ((reducedQuotientEquiv Γ M).symm g)

/-- Definitional formula for `support g`. -/
theorem support_def (g : MonoidGraphProduct Γ M) :
    support g = Quotient.lift (fun W ↦ wordSupport W.val) (fun _ _ ↦ ShuffleEquiv.wordSupport_eq)
      ((reducedQuotientEquiv Γ M).symm g) := rfl

/-- The vertex support of the evaluation of a reduced word `W` equals `wordSupport W`. -/
@[simp, grind =] theorem support_evalWord_of_isReducedWord {W : List (Syllable M)}
    (hW : IsReducedWord Γ W) : support (evalWord Γ W) = wordSupport W := by
  simp [support_def, reducedQuotientEquiv_symm_evalWord hW]

/-- The identity element `1 : MonoidGraphProduct Γ M` has empty vertex support. -/
@[simp, grind =] theorem support_one : support (1 : MonoidGraphProduct Γ M) = ∅ := by
  simpa using support_evalWord_of_isReducedWord (isReducedWord_nil Γ (M := M))

/-- An element of `MonoidGraphProduct Γ M` has empty vertex support iff it equals `1`. -/
@[simp, grind =] theorem support_eq_empty_iff {g : MonoidGraphProduct Γ M} :
    support g = ∅ ↔ g = 1 := by
  obtain ⟨W, hW, rfl⟩ := exists_isReducedWord_evalWord_eq (Γ := Γ) g
  rw [support_evalWord_of_isReducedWord hW, evalWord_eq_one_iff hW]
  refine ⟨fun hemp ↦ ?_, fun h ↦ h ▸ wordSupport_nil⟩
  rcases W with _ | ⟨s, W'⟩; · rfl
  have hmem : s.1 ∈ wordSupport (s :: W') := mem_wordSupport_iff.mpr ⟨s, List.mem_cons_self, rfl⟩
  rw [hemp] at hmem; exact (Finset.notMem_empty _ hmem).elim

/-- Every nontrivial vertex element `of Γ M v x` (`x ≠ 1`) has vertex support `{v}`. -/
@[simp, grind =] theorem support_of_ne_one {v : V} {x : M v} (hx : x ≠ 1) :
    support (of Γ M v x) = {v} := by
  simpa using support_evalWord_of_isReducedWord
    (isReducedWord_singleton Γ (⟨v, ⟨x, hx⟩⟩ : Syllable M))

/-- Every canonical vertex homomorphism `of Γ M v : M v →* MonoidGraphProduct Γ M` is injective. -/
theorem of_injective (Γ : SimpleGraph V) (M : V → Type*) [∀ v, Monoid (M v)] (v : V) :
    Function.Injective (of Γ M v) := by
  intro x y hxy
  by_cases hx : x = 1
  · subst hx; rw [map_one] at hxy; by_contra hy
    have hlen := syllableLength_of_ne_one (Γ := Γ) (Ne.symm hy)
    rw [← hxy, syllableLength_one] at hlen; exact (one_ne_zero hlen.symm).elim
  · by_cases hy : y = 1
    · subst hy; rw [map_one] at hxy
      have hlen := syllableLength_of_ne_one (Γ := Γ) hx
      rw [hxy, syllableLength_one] at hlen; exact (one_ne_zero hlen.symm).elim
    · have heval : evalWord Γ ([⟨v, ⟨x, hx⟩⟩] : List (Syllable M)) =
          evalWord Γ ([⟨v, ⟨y, hy⟩⟩] : List (Syllable M)) := by simpa [evalWord_singleton] using hxy
      have hsh := (evalWord_eq_evalWord_iff
        (isReducedWord_singleton Γ _) (isReducedWord_singleton Γ _)).mp heval
      obtain ⟨hs, _⟩ := shuffleEquiv_cons_cons_of_fst_eq (Γ := Γ)
        (s := ⟨v, ⟨x, hx⟩⟩) (s' := ⟨v, ⟨y, hy⟩⟩) (U := []) (U' := []) rfl hsh
      exact congrArg Subtype.val (eq_of_heq (Sigma.mk.inj hs).2)

/-- Injectivity equivalence for the canonical vertex homomorphism `of Γ M v`. -/
@[simp, grind =] theorem of_inj {v : V} {x y : M v} : of Γ M v x = of Γ M v y ↔ x = y :=
  (of_injective Γ M v).eq_iff

/-- Kernel characterization for the canonical vertex homomorphism `of Γ M v`. -/
@[simp, grind =] theorem of_eq_one_iff {v : V} {x : M v} : of Γ M v x = 1 ↔ x = 1 := by
  simpa using of_inj (Γ := Γ) (M := M) (v := v) (x := x) (y := 1)

/-- If at least one vertex monoid `M v` is nontrivial, then `MonoidGraphProduct Γ M` is nontrivial.
-/
theorem nontrivial_of_nontrivial (v : V) [Nontrivial (M v)] :
    Nontrivial (MonoidGraphProduct Γ M) :=
  (of_injective Γ M v).nontrivial

end Monoid
end LengthAndSupport
end NormalForm
end Syllables

section InducedSubgraph

variable {V : Type*} (Γ : SimpleGraph V) (M : V → Type*) [∀ v, Monoid (M v)]

/-- Canonical homomorphism induced by the full subgraph on `U : Set V`. -/
def induceHom (U : Set V) :
    MonoidGraphProduct (SimpleGraph.induce U Γ) (fun u : U ↦ M u) →* MonoidGraphProduct Γ M :=
  lift (fun u : U ↦ of Γ M u.val) fun _ _ hadj x y ↦ commute_of_adj (Γ := Γ) (M := M) hadj x y

/-- Applying `induceHom Γ M U` to a vertex element `of _ u x` recovers `of Γ M u.1 x`. -/
@[simp, grind =] theorem induceHom_of (U : Set V) (u : U) (x : M u) :
    induceHom Γ M U (of (SimpleGraph.induce U Γ) (fun w : U ↦ M w) u x) = of Γ M u.val x :=
  lift_of (Γ := SimpleGraph.induce U Γ) (M := fun w : U ↦ M w) _ _ u x

/-- Canonical split retraction onto the induced-subgraph product over `U : Set V`. -/
noncomputable def retractHom (U : Set V) :
    MonoidGraphProduct Γ M →* MonoidGraphProduct (SimpleGraph.induce U Γ) (fun u : U ↦ M u) := by
  classical
  exact lift (fun v ↦ if hv : v ∈ U then
      of (SimpleGraph.induce U Γ) (fun u : U ↦ M u) ⟨v, hv⟩ else 1)
    fun u v hadj x y ↦ by
      if hu : u ∈ U then
        if hv : v ∈ U then
          simp only [hu, hv, ↓reduceDIte]
          exact commute_of_adj (Γ := SimpleGraph.induce U Γ) (M := fun w : U ↦ M w)
            (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) hadj x y
        else simp [hu, hv]
      else simp [hu]

/-- On vertices `u ∈ U`, `retractHom Γ M U` acts as the identity into the induced product. -/
@[simp, grind =] theorem retractHom_of_mem {U : Set V} {u : V} (hu : u ∈ U) (x : M u) :
    retractHom Γ M U (of Γ M u x) = of (SimpleGraph.induce U Γ) (fun w : U ↦ M w) ⟨u, hu⟩ x := by
  dsimp only [retractHom]; rw [lift_of (Γ := Γ)]; simp [hu]

/-- On vertices `w ∉ U`, `retractHom Γ M U` kills the vertex monoid `M w`. -/
@[simp, grind =] theorem retractHom_of_notMem {U : Set V} {w : V} (hw : w ∉ U) (x : M w) :
    retractHom Γ M U (of Γ M w x) = 1 := by
  dsimp only [retractHom]; rw [lift_of (Γ := Γ)]; simp [hw]

/-- `retractHom Γ M U` is a left inverse to `induceHom Γ M U` as a homomorphism. -/
@[simp] theorem retractHom_comp_induceHom (U : Set V) :
    (retractHom Γ M U).comp (induceHom Γ M U) = MonoidHom.id _ := by ext u x; simp

/-- `retractHom Γ M U` is a left inverse to `induceHom Γ M U`. -/
@[simp, grind =] theorem retractHom_induceHom (U : Set V)
    (x : MonoidGraphProduct (SimpleGraph.induce U Γ) (fun u : U ↦ M u)) :
    retractHom Γ M U (induceHom Γ M U x) = x :=
  DFunLike.congr_fun (retractHom_comp_induceHom Γ M U) x

/-- The canonical homomorphism `induceHom Γ M U` is injective. -/
theorem induceHom_injective (U : Set V) : Function.Injective (induceHom Γ M U) :=
  Function.LeftInverse.injective (retractHom_induceHom Γ M U)

end InducedSubgraph
end SimpleGraph.MonoidGraphProduct
