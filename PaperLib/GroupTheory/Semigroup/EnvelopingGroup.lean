module

public import PaperLib.Algebra.Group.InverseSemigroup
public import Mathlib.Data.PNat.Basic
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
public import Mathlib.GroupTheory.PresentedGroup

/-!
# Universal Enveloping Groups and Minimum Group Congruences of Semigroups

This module constructs the universal enveloping group $\mathcal{G}(S)$ (`Semigroup.EnvelopingGroup`)
of an arbitrary semigroup $S$ via group presentations, establishes its universal property,
functoriality, and canonical specializations to groups, commutative semigroups, the Grothendieck
group of a commutative monoid, and the additive semigroups $\mathbb{N}$ and $\mathbb{N}_+$, and
develops the minimum group congruence $\sigma$ (`InverseSemigroup.minGroupCon`) and maximal group
quotient $S / \sigma$ (`InverseSemigroup.MaxGroupQuotient`) on inverse semigroups together with
Lallement's idempotent-lifting lemma, Wagner's inverse-quotient compatibility, the canonical group
isomorphism $S / \sigma \simeq^* \mathcal{G}(S)$, and the characterization of idempotent-purity of
$\sigma$ via $E$-unitarity.

## Main declarations

- `Semigroup.envelopingGroupRels`, `Semigroup.EnvelopingGroup`, `Semigroup.EnvelopingGroup.of`,
  `Semigroup.EnvelopingGroup.ofMonoidHom`: the universal enveloping group $\mathcal{G}(S)$ of any
  semigroup $S$ and its canonical semigroup (and monoid) homomorphism.
- `Semigroup.EnvelopingGroup.lift`, `Semigroup.EnvelopingGroup.liftEquiv`,
  `Semigroup.EnvelopingGroup.liftMonoidHomEquiv`, `Semigroup.EnvelopingGroup.map`,
  `Semigroup.EnvelopingGroup.congr`: universal mapping property and functoriality of
  $\mathcal{G}(S)$.
- `Semigroup.EnvelopingGroup.mulEquivSelf`, `Semigroup.EnvelopingGroup.commGroup`,
  `Semigroup.EnvelopingGroup.mulEquivGrothendieckGroup`,
  `Semigroup.EnvelopingGroup.mulEquivMultiplicativeInt`,
  `Semigroup.EnvelopingGroup.pnatMulEquivMultiplicativeInt`,
  `Semigroup.EnvelopingGroup.not_surjective_of_multiplicative_nat`: canonical specializations and
  evaluations of $\mathcal{G}(S)$.
- `InverseSemigroup.minGroupCon`, `InverseSemigroup.MaxGroupQuotient`,
  `InverseSemigroup.mkMaxGroupQuotient`, `InverseSemigroup.instGroupMaxGroupQuotient`,
  `InverseSemigroup.MaxGroupQuotient.liftEquiv`,
  `InverseSemigroup.MaxGroupQuotient.mulEquivEnvelopingGroup`: the minimum group congruence
  $\sigma$, the maximal group quotient $S / \sigma$, and its canonical isomorphism with
  $\mathcal{G}(S)$.
- `Con.IsIdempotentPure`, `InverseSemigroup.exists_mem_idempotents_rel_of_mul_self_rel`,
  `InverseSemigroup.star_rel_of_rel`, `InverseSemigroup.isIdempotentPure_minGroupCon_iff`:
  idempotent-pure congruences, Lallement's idempotent-lifting lemma, automatic star-compatibility of
  multiplicative congruences on inverse semigroups, and the $E$-unitary criterion for $\sigma$.
-/

@[expose] public section

section EnvelopingGroup

namespace Semigroup

/-- Defining relators $\widetilde{x}\,\widetilde{y}\,(\widetilde{x y})^{-1}$ in `FreeGroup S` for
the universal enveloping group of a semigroup $S$. -/
def envelopingGroupRels (S : Type*) [Semigroup S] : Set (FreeGroup S) :=
  {w : FreeGroup S | ∃ x y : S, w = FreeGroup.of x * FreeGroup.of y * (FreeGroup.of (x * y))⁻¹}

/-- Definitional expansion of `Semigroup.envelopingGroupRels`. -/
lemma envelopingGroupRels_def (S : Type*) [Semigroup S] :
    envelopingGroupRels S =
      {w : FreeGroup S |
        ∃ x y : S, w = FreeGroup.of x * FreeGroup.of y * (FreeGroup.of (x * y))⁻¹} := rfl

/-- Membership criterion for `Semigroup.envelopingGroupRels`. -/
@[simp, grind =]
lemma mem_envelopingGroupRels_iff {S : Type*} [Semigroup S] {w : FreeGroup S} :
    w ∈ envelopingGroupRels S ↔
      ∃ x y : S, w = FreeGroup.of x * FreeGroup.of y * (FreeGroup.of (x * y))⁻¹ := Iff.rfl

/-- The universal enveloping group $\mathcal{G}(S)$ of a semigroup $S$, presented by generators
$x \in S$ and multiplicative relators $\widetilde{x}\,\widetilde{y}\,(\widetilde{x y})^{-1}$. -/
def EnvelopingGroup (S : Type*) [Semigroup S] : Type _ :=
  PresentedGroup (envelopingGroupRels S)

/-- Definitional equality between `EnvelopingGroup S` and its underlying `PresentedGroup`. -/
lemma EnvelopingGroup.def_eq (S : Type*) [Semigroup S] :
    EnvelopingGroup S = PresentedGroup (envelopingGroupRels S) := rfl

namespace EnvelopingGroup

/-- Group structure on the universal enveloping group $\mathcal{G}(S)$ of a semigroup $S$. -/
instance instGroup {S : Type*} [Semigroup S] : Group (EnvelopingGroup S) :=
  inferInstanceAs (Group (PresentedGroup (envelopingGroupRels S)))

/-- `Semigroup.EnvelopingGroup S` is inhabited by its identity element $1$. -/
instance instInhabited {S : Type*} [Semigroup S] : Inhabited (EnvelopingGroup S) := ⟨1⟩

/-- The canonical semigroup homomorphism $\eta_S : S \to \mathcal{G}(S)$ into the universal
enveloping group. -/
def of {S : Type*} [Semigroup S] : S →ₙ* EnvelopingGroup S where
  toFun := PresentedGroup.of (rels := envelopingGroupRels S)
  map_mul' x y :=
    (PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := envelopingGroupRels S) ⟨x, y, rfl⟩).symm

/-- Definitional evaluation of `Semigroup.EnvelopingGroup.of` via `PresentedGroup.of`. -/
lemma of_def {S : Type*} [Semigroup S] (x : S) :
    of x = PresentedGroup.of (rels := envelopingGroupRels S) x := rfl

private lemma map_one_of_mulHom_group {M G : Type*} [MulOneClass M] [Group G] (f : M →ₙ* G) :
    f 1 = 1 := by
  apply mul_left_cancel (a := f 1)
  rw [← f.map_mul, mul_one, mul_one]

/-- For a monoid $M$, the canonical homomorphism `of` maps $1_M$ to $1_{\mathcal{G}(M)}$. -/
@[simp, grind =]
lemma of_one {M : Type*} [Monoid M] : (of (1 : M) : EnvelopingGroup M) = 1 :=
  map_one_of_mulHom_group (of (S := M))

/-- For a monoid $M$, the canonical map $\eta_M : M \to \mathcal{G}(M)$ promoted to a monoid
homomorphism, using cancellation of the idempotent $\eta_M(1_M)$ in $\mathcal{G}(M)$. -/
def ofMonoidHom {M : Type*} [Monoid M] : M →* EnvelopingGroup M where
  toFun := of
  map_one' := of_one
  map_mul' := of.map_mul

/-- The underlying `MulHom` of `ofMonoidHom` is `of`. -/
lemma ofMonoidHom_def {M : Type*} [Monoid M] :
    (ofMonoidHom : M →* EnvelopingGroup M).toMulHom = of := rfl

/-- Pointwise evaluation of `ofMonoidHom` agrees with `of`. -/
@[simp, grind =]
lemma ofMonoidHom_apply {M : Type*} [Monoid M] (x : M) :
    ofMonoidHom x = of x := rfl

/-- The image of $\eta_S : S \to \mathcal{G}(S)$ generates $\mathcal{G}(S)$ as a group. -/
@[simp]
theorem closure_range_of (S : Type*) [Semigroup S] :
    Subgroup.closure (Set.range (of (S := S))) = ⊤ :=
  PresentedGroup.closure_range_of (envelopingGroupRels S)

/-- Subgroup induction principle for `Semigroup.EnvelopingGroup`: any subgroup of $\mathcal{G}(S)$
containing $\eta_S(x)$ for every $x \in S$ contains every element of $\mathcal{G}(S)$. -/
theorem mem_of_forall_of_mem {S : Type*} [Semigroup S] (H : Subgroup (EnvelopingGroup S))
    (hH : ∀ x : S, of x ∈ H) (g : EnvelopingGroup S) : g ∈ H :=
  PresentedGroup.generated_by (envelopingGroupRels S) H hH g

/-- Group homomorphisms out of $\mathcal{G}(S)$ are uniquely determined by their values on
`Semigroup.EnvelopingGroup.of`. -/
@[ext]
theorem hom_ext {S G : Type*} [Semigroup S] [Group G] {φ ψ : EnvelopingGroup S →* G}
    (h : ∀ x : S, φ (of x) = ψ (of x)) : φ = ψ :=
  PresentedGroup.ext h

private lemma lift_rels {S G : Type*} [Semigroup S] [Group G] (f : S →ₙ* G) :
    ∀ r ∈ envelopingGroupRels S, FreeGroup.lift f r = 1 := by
  rintro r ⟨x, y, rfl⟩
  rw [map_mul, map_mul, map_inv, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
    FreeGroup.lift_apply_of, ← f.map_mul, mul_inv_cancel]

/-- Universal lift of a semigroup homomorphism $f : S \to_{\mathrm{n}*} G$ into a group $G$ to a
group homomorphism $\mathcal{G}(S) \to^* G$. -/
def lift {S G : Type*} [Semigroup S] [Group G] (f : S →ₙ* G) : EnvelopingGroup S →* G :=
  PresentedGroup.toGroup (f := f) (rels := envelopingGroupRels S) (by exact lift_rels f)

/-- Definitional characterization of `EnvelopingGroup.lift` via `PresentedGroup.toGroup`. -/
lemma lift_def {S G : Type*} [Semigroup S] [Group G] (f : S →ₙ* G)
    (h : ∀ r ∈ envelopingGroupRels S, FreeGroup.lift f r = 1) :
    lift f = PresentedGroup.toGroup h := rfl

/-- Evaluating `Semigroup.EnvelopingGroup.lift f` on a generator `Semigroup.EnvelopingGroup.of x`
recovers $f(x)$. -/
@[simp, grind =]
theorem lift_of {S G : Type*} [Semigroup S] [Group G] (f : S →ₙ* G) (x : S) :
    lift f (of x) = f x :=
  PresentedGroup.toGroup.of (lift_rels f) (x := x)

/-- Precomposing `lift f` with `of` recovers the semigroup homomorphism $f$. -/
@[simp, grind =]
lemma lift_comp_of {S G : Type*} [Semigroup S] [Group G] (f : S →ₙ* G) :
    (lift f).toMulHom.comp of = f :=
  MulHom.ext (lift_of f)

/-- Uniqueness in the universal property of $\mathcal{G}(S)$: any group homomorphism
$g : \mathcal{G}(S) \to^* G$ satisfying $g(\eta_S(x)) = f(x)$ for all $x \in S$ equals `lift f`. -/
theorem lift_unique {S G : Type*} [Semigroup S] [Group G] {f : S →ₙ* G}
    {g : EnvelopingGroup S →* G} (hg : ∀ x : S, g (of x) = f x) :
    g = lift f :=
  hom_ext fun x ↦ (hg x).trans (lift_of f x).symm

/-- Lifting the generator map `of` yields the identity homomorphism on $\mathcal{G}(S)$. -/
@[simp, grind =]
lemma lift_of_self (S : Type*) [Semigroup S] :
    lift (of (S := S)) = MonoidHom.id (EnvelopingGroup S) :=
  (lift_unique fun _ ↦ rfl).symm

/-- Universal bijection between semigroup homomorphisms $S \to_{\mathrm{n}*} G$ into a group $G$ and
group homomorphisms $\mathcal{G}(S) \to^* G$. -/
def liftEquiv (S G : Type*) [Semigroup S] [Group G] :
    (S →ₙ* G) ≃ (EnvelopingGroup S →* G) where
  toFun := lift
  invFun g := g.toMulHom.comp of
  left_inv := lift_comp_of
  right_inv _ := (lift_unique fun _ ↦ rfl).symm

/-- Forward evaluation of `Semigroup.EnvelopingGroup.liftEquiv`. -/
@[simp, grind =]
lemma liftEquiv_apply {S G : Type*} [Semigroup S] [Group G] (f : S →ₙ* G) :
    liftEquiv S G f = lift f := rfl

/-- Inverse evaluation of `Semigroup.EnvelopingGroup.liftEquiv` via precomposition with `of`. -/
@[simp, grind =]
lemma liftEquiv_symm_apply {S G : Type*} [Semigroup S] [Group G] (g : EnvelopingGroup S →* G) :
    (liftEquiv S G).symm g = g.toMulHom.comp of := rfl

/-- Universal bijection between monoid homomorphisms $M \to^* G$ from a monoid $M$ into a group $G$
and group homomorphisms $\mathcal{G}(M) \to^* G$. -/
def liftMonoidHomEquiv (M G : Type*) [Monoid M] [Group G] :
    (M →* G) ≃ (EnvelopingGroup M →* G) where
  toFun f := lift f.toMulHom
  invFun g := g.comp ofMonoidHom
  left_inv f := MonoidHom.ext fun x ↦ lift_of f.toMulHom x
  right_inv _ := (lift_unique fun _ ↦ rfl).symm

/-- Forward evaluation of `Semigroup.EnvelopingGroup.liftMonoidHomEquiv`. -/
@[simp, grind =]
lemma liftMonoidHomEquiv_apply {M G : Type*} [Monoid M] [Group G] (f : M →* G) :
    liftMonoidHomEquiv M G f = lift f.toMulHom := rfl

/-- Inverse evaluation of `liftMonoidHomEquiv` via precomposition with `ofMonoidHom`. -/
@[simp, grind =]
lemma liftMonoidHomEquiv_symm_apply {M G : Type*} [Monoid M] [Group G]
    (g : EnvelopingGroup M →* G) :
    (liftMonoidHomEquiv M G).symm g = g.comp ofMonoidHom := rfl

/-- Functorial action of `Semigroup.EnvelopingGroup` on a semigroup homomorphism
$f : S \to_{\mathrm{n}*} T$. -/
def map {S T : Type*} [Semigroup S] [Semigroup T] (f : S →ₙ* T) :
    EnvelopingGroup S →* EnvelopingGroup T :=
  lift (of.comp f)

/-- Definitional expansion of `Semigroup.EnvelopingGroup.map`. -/
lemma map_def {S T : Type*} [Semigroup S] [Semigroup T] (f : S →ₙ* T) :
    map f = lift (of.comp f) := rfl

/-- Evaluating `Semigroup.EnvelopingGroup.map f` on `of x` yields `of (f x)`. -/
@[simp, grind =]
lemma map_of {S T : Type*} [Semigroup S] [Semigroup T] (f : S →ₙ* T) (x : S) :
    map f (of x) = of (f x) :=
  lift_of (of.comp f) x

/-- Functoriality on identity morphisms: `map (MulHom.id S)` is the identity on $\mathcal{G}(S)$. -/
@[simp, grind =]
lemma map_id (S : Type*) [Semigroup S] :
    map (MulHom.id S) = MonoidHom.id (EnvelopingGroup S) :=
  lift_of_self S

/-- Functoriality on compositions: `map (g.comp f) = (map g).comp (map f)`. -/
@[simp]
lemma map_comp {S T U : Type*} [Semigroup S] [Semigroup T] [Semigroup U]
    (g : T →ₙ* U) (f : S →ₙ* T) :
    map (g.comp f) = (map g).comp (map f) :=
  (lift_unique fun x ↦ by simp only [MonoidHom.comp_apply, map_of, MulHom.comp_apply]).symm

/-- Functorial group isomorphism $\mathcal{G}(S) \simeq^* \mathcal{G}(T)$ induced by a semigroup
isomorphism $e : S \simeq^* T$. -/
def congr {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T) :
    EnvelopingGroup S ≃* EnvelopingGroup T :=
  MonoidHom.toMulEquiv (map e.toMulHom) (map e.symm.toMulHom)
    (by
      rw [← map_comp]
      have hcomp : e.symm.toMulHom.comp e.toMulHom = MulHom.id S := MulHom.ext e.symm_apply_apply
      rw [hcomp, map_id])
    (by
      rw [← map_comp]
      have hcomp : e.toMulHom.comp e.symm.toMulHom = MulHom.id T := MulHom.ext e.apply_symm_apply
      rw [hcomp, map_id])

/-- Forward evaluation of `Semigroup.EnvelopingGroup.congr`. -/
@[simp, grind =]
lemma congr_apply {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T) (g : EnvelopingGroup S) :
    congr e g = map e.toMulHom g := rfl

/-- Inverse evaluation of `Semigroup.EnvelopingGroup.congr`. -/
@[simp, grind =]
lemma congr_symm_apply {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T)
    (g : EnvelopingGroup T) :
    (congr e).symm g = map e.symm.toMulHom g := rfl

/-- When $G$ is already a group, its universal enveloping group $\mathcal{G}(G)$ is canonically
isomorphic to $G$. -/
def mulEquivSelf (G : Type*) [Group G] : EnvelopingGroup G ≃* G :=
  MonoidHom.toMulEquiv (lift (MulHom.id G)) ofMonoidHom
    (hom_ext fun x ↦ by
      simp only [MonoidHom.comp_apply, lift_of, MulHom.id_apply, ofMonoidHom_apply,
        MonoidHom.id_apply])
    (MonoidHom.ext fun x ↦ lift_of (MulHom.id G) x)

/-- Forward evaluation of `Semigroup.EnvelopingGroup.mulEquivSelf`. -/
@[simp, grind =]
lemma mulEquivSelf_apply {G : Type*} [Group G] (x : EnvelopingGroup G) :
    mulEquivSelf G x = lift (MulHom.id G) x := rfl

/-- Inverse evaluation of `Semigroup.EnvelopingGroup.mulEquivSelf` via `of`. -/
@[simp, grind =]
lemma mulEquivSelf_symm_apply {G : Type*} [Group G] (g : G) :
    (mulEquivSelf G).symm g = of g := rfl

/-- In the universal enveloping group $\mathcal{G}(S)$ of a commutative semigroup $S$, all elements
commute. -/
theorem mul_comm_of_commSemigroup {S : Type*} [CommSemigroup S] (x y : EnvelopingGroup S) :
    x * y = y * x := by
  have h_gen : ∀ a : S, ∀ z : EnvelopingGroup S, of a * z = z * of a := by
    intro a
    refine mem_of_forall_of_mem
      { carrier := {z : EnvelopingGroup S | of a * z = z * of a}
        one_mem' := by simp only [Set.mem_ofPred_eq, mul_one, one_mul]
        mul_mem' := fun {u v} hu hv ↦ by
          simp only [Set.mem_ofPred_eq] at hu hv ⊢
          rw [← mul_assoc, hu, mul_assoc, hv, ← mul_assoc]
        inv_mem' := fun {u} hu ↦ by
          simp only [Set.mem_ofPred_eq] at hu ⊢
          calc of a * u⁻¹ = u⁻¹ * (u * of a) * u⁻¹ := by rw [inv_mul_cancel_left]
            _ = u⁻¹ * (of a * u) * u⁻¹ := by rw [← hu]
            _ = u⁻¹ * of a := by rw [mul_assoc, mul_inv_cancel_right] }
      (fun b ↦ by
        change of a * of b = of b * of a
        rw [← of.map_mul, ← of.map_mul, mul_comm a b])
  exact mem_of_forall_of_mem
    { carrier := {w : EnvelopingGroup S | w * y = y * w}
      one_mem' := by simp only [Set.mem_ofPred_eq, one_mul, mul_one]
      mul_mem' := fun {u v} hu hv ↦ by
        simp only [Set.mem_ofPred_eq] at hu hv ⊢
        rw [mul_assoc, hv, ← mul_assoc, hu, mul_assoc]
      inv_mem' := fun {u} hu ↦ by
        simp only [Set.mem_ofPred_eq] at hu ⊢
        calc u⁻¹ * y = (u⁻¹ * y) * u * u⁻¹ := (mul_inv_cancel_right (u⁻¹ * y) u).symm
          _ = u⁻¹ * (u * y) * u⁻¹ := by rw [mul_assoc u⁻¹ y u, ← hu]
          _ = y * u⁻¹ := by rw [inv_mul_cancel_left] }
    (fun a ↦ h_gen a y) x

/-- Induced `CommGroup` structure on $\mathcal{G}(S)$ when $S$ is a commutative semigroup. -/
@[instance_reducible]
def commGroup {S : Type*} [CommSemigroup S] : CommGroup (EnvelopingGroup S) :=
  { instGroup with mul_comm := mul_comm_of_commSemigroup }

/-- For a commutative monoid $M$, the universal enveloping group $\mathcal{G}(M)$ is canonically
isomorphic to Mathlib's Grothendieck group `Algebra.GrothendieckGroup M`. -/
noncomputable def mulEquivGrothendieckGroup (M : Type*) [CommMonoid M] :
    EnvelopingGroup M ≃* Algebra.GrothendieckGroup M := by
  let : CommGroup (EnvelopingGroup M) := commGroup
  exact MonoidHom.toMulEquiv
    (lift Algebra.GrothendieckGroup.of.toMulHom)
    (Algebra.GrothendieckGroup.lift ofMonoidHom)
    (hom_ext fun x ↦ by
      rw [MonoidHom.comp_apply, lift_of, MonoidHom.id_apply]
      change (Algebra.GrothendieckGroup.lift ofMonoidHom) (Algebra.GrothendieckGroup.of x) = of x
      exact DFunLike.congr_fun (Algebra.GrothendieckGroup.lift.symm_apply_apply ofMonoidHom) x)
    (by
      apply Algebra.GrothendieckGroup.lift.symm.injective
      ext x
      have hl := DFunLike.congr_fun (Algebra.GrothendieckGroup.lift.symm_apply_apply ofMonoidHom) x
      simp only [Algebra.GrothendieckGroup.lift_symm_apply, MonoidHom.comp_apply,
        ofMonoidHom_apply, MonoidHom.id_apply] at hl ⊢
      rw [hl, lift_of]
      rfl)

/-- Forward evaluation of `Semigroup.EnvelopingGroup.mulEquivGrothendieckGroup`. -/
@[simp]
lemma mulEquivGrothendieckGroup_apply {M : Type*} [CommMonoid M] (x : EnvelopingGroup M) :
    mulEquivGrothendieckGroup M x = lift Algebra.GrothendieckGroup.of.toMulHom x := rfl

/-- Inverse evaluation of `Semigroup.EnvelopingGroup.mulEquivGrothendieckGroup`. -/
@[simp]
lemma mulEquivGrothendieckGroup_symm_apply {M : Type*} [CommMonoid M]
    (y : Algebra.GrothendieckGroup M) :
    (mulEquivGrothendieckGroup M).symm y =
      @Algebra.GrothendieckGroup.lift M (EnvelopingGroup M) _ commGroup ofMonoidHom y := rfl

/-- Canonical semigroup homomorphism $\mathrm{Multiplicative}\,\mathbb{N} \to_{\mathrm{n}*}
\mathrm{Multiplicative}\,\mathbb{Z}$ induced by $\mathbb{N} \hookrightarrow \mathbb{Z}$. -/
def multiplicativeNatToIntHom : Multiplicative ℕ →ₙ* Multiplicative ℤ :=
  ⟨fun a ↦ Multiplicative.ofAdd ((Multiplicative.toAdd a : ℕ) : ℤ),
    fun a b ↦ by rw [toAdd_mul, Nat.cast_add, ofAdd_add]⟩

/-- Canonical group homomorphism $\mathrm{Multiplicative}\,\mathbb{Z} \to^*
\mathcal{G}(\mathrm{Multiplicative}\,\mathbb{N})$ mapping $\mathrm{ofAdd}(z) \mapsto
\eta(\mathrm{ofAdd}(1))^z$. -/
def multiplicativeIntToNatEnvelopingHom :
    Multiplicative ℤ →* EnvelopingGroup (Multiplicative ℕ) :=
  MonoidHom.mk' (fun z ↦ (of (Multiplicative.ofAdd (1 : ℕ))) ^ Multiplicative.toAdd z)
    fun a b ↦ by rw [toAdd_mul, zpow_add]

private lemma of_multiplicative_nat_eq_pow (n : ℕ) :
    (of (Multiplicative.ofAdd n) : EnvelopingGroup (Multiplicative ℕ)) =
      (of (Multiplicative.ofAdd (1 : ℕ))) ^ n := by
  induction n with
  | zero =>
    have h0 : Multiplicative.ofAdd (0 : ℕ) = 1 := rfl
    rw [h0, of_one, pow_zero]
  | succ k ih =>
    rw [ofAdd_add, of.map_mul, ih, pow_add, pow_one]

/-- The universal enveloping group of `Multiplicative ℕ` is canonically isomorphic to
`Multiplicative ℤ`. -/
def mulEquivMultiplicativeInt :
    EnvelopingGroup (Multiplicative ℕ) ≃* Multiplicative ℤ :=
  MonoidHom.toMulEquiv (lift multiplicativeNatToIntHom) multiplicativeIntToNatEnvelopingHom
    (hom_ext fun a ↦ by
      let n : ℕ := Multiplicative.toAdd a
      have ha : a = Multiplicative.ofAdd n := (ofAdd_toAdd a).symm
      rw [ha, MonoidHom.comp_apply, lift_of, MonoidHom.id_apply]
      exact (zpow_natCast _ n).trans (of_multiplicative_nat_eq_pow n).symm)
    (MonoidHom.ext fun z ↦ by
      let m : ℤ := Multiplicative.toAdd z
      have hz : z = Multiplicative.ofAdd m := (ofAdd_toAdd z).symm
      rw [hz, MonoidHom.comp_apply, MonoidHom.id_apply]
      change lift multiplicativeNatToIntHom ((of (Multiplicative.ofAdd (1 : ℕ))) ^ m) =
        Multiplicative.ofAdd m
      rw [map_zpow, lift_of]
      apply Multiplicative.toAdd.injective
      change m • (1 : ℤ) = m
      exact mul_one m)

/-- Evaluation of `mulEquivMultiplicativeInt` on `of (Multiplicative.ofAdd n)`. -/
@[simp, grind =]
lemma mulEquivMultiplicativeInt_of (n : ℕ) :
    mulEquivMultiplicativeInt (of (Multiplicative.ofAdd n)) = Multiplicative.ofAdd (n : ℤ) :=
  lift_of multiplicativeNatToIntHom (Multiplicative.ofAdd n)

/-- Inverse evaluation of `mulEquivMultiplicativeInt` on `Multiplicative.ofAdd z`. -/
@[simp, grind =]
lemma mulEquivMultiplicativeInt_symm_ofAdd (z : ℤ) :
    mulEquivMultiplicativeInt.symm (Multiplicative.ofAdd z) =
      (of (Multiplicative.ofAdd (1 : ℕ))) ^ z := rfl

/-- Canonical semigroup homomorphism $\mathrm{Multiplicative}\,\mathbb{N}_+ \to_{\mathrm{n}*}
\mathrm{Multiplicative}\,\mathbb{Z}$ induced by $\mathbb{N}_+ \hookrightarrow \mathbb{Z}$. -/
def multiplicativePNatToIntHom : Multiplicative ℕ+ →ₙ* Multiplicative ℤ :=
  ⟨fun a ↦ Multiplicative.ofAdd (((Multiplicative.toAdd a : ℕ+) : ℕ) : ℤ),
    fun a b ↦ by rw [toAdd_mul, PNat.add_coe, Nat.cast_add, ofAdd_add]⟩

/-- Canonical group homomorphism $\mathrm{Multiplicative}\,\mathbb{Z} \to^*
\mathcal{G}(\mathrm{Multiplicative}\,\mathbb{N}_+)$ mapping $\mathrm{ofAdd}(z) \mapsto
\eta(\mathrm{ofAdd}(1))^z$. -/
def multiplicativeIntToPNatEnvelopingHom :
    Multiplicative ℤ →* EnvelopingGroup (Multiplicative ℕ+) :=
  MonoidHom.mk' (fun z ↦ (of (Multiplicative.ofAdd (1 : ℕ+))) ^ Multiplicative.toAdd z)
    fun a b ↦ by rw [toAdd_mul, zpow_add]

private lemma of_multiplicative_pnat_eq_pow (n : ℕ+) :
    (of (Multiplicative.ofAdd n) : EnvelopingGroup (Multiplicative ℕ+)) =
      (of (Multiplicative.ofAdd (1 : ℕ+))) ^ (n : ℕ) := by
  induction n using PNat.recOn with
  | one =>
    rw [PNat.one_coe, pow_one]
  | succ m ih =>
    rw [ofAdd_add, of.map_mul, ih, PNat.add_coe, PNat.one_coe, pow_succ]

/-- The universal enveloping group of `Multiplicative ℕ+` is canonically isomorphic to
`Multiplicative ℤ`. -/
def pnatMulEquivMultiplicativeInt :
    EnvelopingGroup (Multiplicative ℕ+) ≃* Multiplicative ℤ :=
  MonoidHom.toMulEquiv (lift multiplicativePNatToIntHom) multiplicativeIntToPNatEnvelopingHom
    (hom_ext fun a ↦ by
      let n : ℕ+ := Multiplicative.toAdd a
      have ha : a = Multiplicative.ofAdd n := (ofAdd_toAdd a).symm
      rw [ha, MonoidHom.comp_apply, lift_of, MonoidHom.id_apply]
      exact (zpow_natCast _ (n : ℕ)).trans (of_multiplicative_pnat_eq_pow n).symm)
    (MonoidHom.ext fun z ↦ by
      let m : ℤ := Multiplicative.toAdd z
      have hz : z = Multiplicative.ofAdd m := (ofAdd_toAdd z).symm
      rw [hz, MonoidHom.comp_apply, MonoidHom.id_apply]
      change lift multiplicativePNatToIntHom ((of (Multiplicative.ofAdd (1 : ℕ+))) ^ m) =
        Multiplicative.ofAdd m
      rw [map_zpow, lift_of]
      apply Multiplicative.toAdd.injective
      change m • (1 : ℤ) = m
      exact mul_one m)

/-- Evaluation of `pnatMulEquivMultiplicativeInt` on `of (Multiplicative.ofAdd n)`. -/
@[simp, grind =]
lemma pnatMulEquivMultiplicativeInt_of (n : ℕ+) :
    pnatMulEquivMultiplicativeInt (of (Multiplicative.ofAdd n)) =
      Multiplicative.ofAdd ((n : ℕ) : ℤ) :=
  lift_of multiplicativePNatToIntHom (Multiplicative.ofAdd n)

/-- Inverse evaluation of `pnatMulEquivMultiplicativeInt` on `Multiplicative.ofAdd z`. -/
@[simp, grind =]
lemma pnatMulEquivMultiplicativeInt_symm_ofAdd (z : ℤ) :
    pnatMulEquivMultiplicativeInt.symm (Multiplicative.ofAdd z) =
      (of (Multiplicative.ofAdd (1 : ℕ+))) ^ z := rfl

/-- The canonical map $\eta : \mathrm{Multiplicative}\,\mathbb{N} \to
\mathcal{G}(\mathrm{Multiplicative}\,\mathbb{N})$ is not surjective. -/
theorem not_surjective_of_multiplicative_nat :
    ¬ Function.Surjective (of (S := Multiplicative ℕ)) := by
  intro hsurj
  obtain ⟨a, ha⟩ := hsurj (mulEquivMultiplicativeInt.symm (Multiplicative.ofAdd (-1 : ℤ)))
  have h1 := congrArg mulEquivMultiplicativeInt ha
  have ha_eq : a = Multiplicative.ofAdd (Multiplicative.toAdd a) := (ofAdd_toAdd a).symm
  rw [ha_eq, mulEquivMultiplicativeInt_of, MulEquiv.apply_symm_apply] at h1
  have h2 : ((Multiplicative.toAdd a : ℕ) : ℤ) = -1 := congrArg Multiplicative.toAdd h1
  omega

end EnvelopingGroup

end Semigroup

end EnvelopingGroup

section MinGroupCongruence

namespace Con

/-- A multiplicative congruence $c$ on a magma $S$ is *idempotent-pure* if every congruence class
containing an idempotent element consists solely of idempotent elements. -/
def IsIdempotentPure {S : Type*} [Mul S] (c : Con S) : Prop :=
  ∀ ⦃x e : S⦄, c x e → IsIdempotentElem e → IsIdempotentElem x

/-- Definitional criterion for `Con.IsIdempotentPure`. -/
@[simp, grind =]
lemma isIdempotentPure_iff {S : Type*} [Mul S] {c : Con S} :
    c.IsIdempotentPure ↔ ∀ ⦃x e : S⦄, c x e → IsIdempotentElem e → IsIdempotentElem x := Iff.rfl

end Con

namespace InverseSemigroup

section LallementAndQuotient

variable {S : Type*} [InverseSemigroup S]

/-- **Lallement's idempotent-lifting lemma** for congruences on an inverse semigroup: if
$c : \mathrm{Con}\,S$ is any multiplicative congruence (not assumed a priori to preserve `star`) and
$a \in S$ satisfies $c (a * a) a$, then $e = a * \mathrm{star}(a * a) * a$ is an idempotent of $S$
satisfying $c e a$. -/
theorem exists_mem_idempotents_rel_of_mul_self_rel (c : Con S) {a : S} (ha : c (a * a) a) :
    ∃ e ∈ idempotents S, c e a := by
  refine ⟨a * star (a * a) * a, ?_, ?_⟩
  · rw [mem_idempotents_iff]
    calc
      (a * star (a * a) * a) * (a * star (a * a) * a) =
          a * (star (a * a) * (a * a) * star (a * a)) * a := by simp only [mul_assoc]
      _ = a * star (a * a) * a := by rw [star_mul_self_mul_star (a * a)]
  · have ha' : c a (a * a) := c.symm ha
    have h1 : c (a * star (a * a) * a) ((a * a) * star (a * a) * (a * a)) :=
      c.mul (c.mul ha' (c.refl (star (a * a)))) ha'
    rw [InverseSemigroup.mul_star_mul_self (a * a)] at h1
    exact c.trans h1 ha

/-- Every idempotent in the quotient semigroup $S / c$ of an inverse semigroup $S$ by a
multiplicative congruence $c$ is the image of an idempotent in $E(S)$. -/
theorem exists_mem_idempotents_mk_eq_of_isIdempotentElem (c : Con S) {q : c.Quotient}
    (hq : IsIdempotentElem q) :
    ∃ e ∈ idempotents S, (e : c.Quotient) = q := by
  induction q using Con.induction_on with
  | H a =>
    have ha : c (a * a) a := c.eq.mp hq.eq
    obtain ⟨e, he, hea⟩ := exists_mem_idempotents_rel_of_mul_self_rel c ha
    exact ⟨e, he, c.eq.mpr hea⟩

/-- Idempotents in any multiplicative congruence quotient $S / c$ of an inverse semigroup $S$
commute. -/
theorem comm_of_isIdempotentElem_quotient (c : Con S) {u v : c.Quotient}
    (hu : IsIdempotentElem u) (hv : IsIdempotentElem v) :
    u * v = v * u := by
  obtain ⟨e, he, rfl⟩ := exists_mem_idempotents_mk_eq_of_isIdempotentElem c hu
  obtain ⟨f, hf, rfl⟩ := exists_mem_idempotents_mk_eq_of_isIdempotentElem c hv
  rw [← Con.coe_mul, ← Con.coe_mul, InverseSemigroup.comm_of_idempotent he hf]

/-- In any multiplicative congruence quotient $S / c$ of an inverse semigroup $S$, every element
$[x]_c$ has $[\mathrm{star}\,x]_c$ as its unique semigroup inverse. -/
theorem isSemigroupInverse_quotient_iff (c : Con S) (x : S) (q : c.Quotient) :
    IsSemigroupInverse (x : c.Quotient) q ↔ q = ((star x : S) : c.Quotient) := by
  let sx : c.Quotient := ((star x : S) : c.Quotient)
  let cx : c.Quotient := (x : c.Quotient)
  have hs : IsSemigroupInverse cx sx :=
    ⟨by change (↑(x * star x * x) : c.Quotient) = ↑x; rw [InverseSemigroup.mul_star_mul_self],
     by change (↑(star x * x * star x) : c.Quotient) = ↑(star x); rw [star_mul_self_mul_star]⟩
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hs⟩
  have hcomm1 : (q * cx) * (sx * cx) = (sx * cx) * (q * cx) :=
    comm_of_isIdempotentElem_quotient c h.mul_left_idempotent hs.mul_left_idempotent
  have hcomm2 : (cx * sx) * (cx * q) = (cx * q) * (cx * sx) :=
    comm_of_isIdempotentElem_quotient c hs.mul_right_idempotent h.mul_right_idempotent
  calc
    q = q * cx * q := h.2.symm
    _ = q * (cx * sx * cx) * q := by rw [hs.1]
    _ = (q * cx) * (sx * cx) * q := by simp only [mul_assoc]
    _ = (sx * cx) * (q * cx) * q := by rw [hcomm1]
    _ = sx * (cx * q * cx) * q := by simp only [mul_assoc]
    _ = sx * cx * q := by rw [h.1]
    _ = sx * (cx * sx * cx) * q := by rw [hs.1]
    _ = sx * ((cx * sx) * (cx * q)) := by simp only [mul_assoc]
    _ = sx * ((cx * q) * (cx * sx)) := by rw [hcomm2]
    _ = sx * (cx * q * cx) * sx := by simp only [mul_assoc]
    _ = sx * cx * sx := by rw [h.1]
    _ = sx := hs.2

/-- **Wagner's congruence star-preservation theorem**: every multiplicative congruence $c$ on an
inverse semigroup $S$ automatically preserves `star`. -/
theorem star_rel_of_rel (c : Con S) {x y : S} (h : c x y) : c (star x) (star y) := by
  rw [← c.eq] at h ⊢
  have hy : IsSemigroupInverse (x : c.Quotient) ((star y : S) : c.Quotient) := by
    rw [h]
    exact (isSemigroupInverse_quotient_iff c y ((star y : S) : c.Quotient)).mpr rfl
  exact ((isSemigroupInverse_quotient_iff c x ((star y : S) : c.Quotient)).mp hy).symm

end LallementAndQuotient

section MinGroupConAndMaxGroupQuotient

/-- The minimum group congruence $\sigma$ on an inverse semigroup $S$, defined by
$x \mathrel{\sigma} y \iff \exists e \in E(S),\; x e = y e$. -/
def minGroupCon (S : Type*) [InverseSemigroup S] : Con S where
  r x y := ∃ e ∈ idempotents S, x * e = y * e
  iseqv :=
    { refl := fun x ↦ ⟨star x * x, star_mul_self_mem_idempotents x, rfl⟩
      symm := fun ⟨e, he, hxy⟩ ↦ ⟨e, he, hxy.symm⟩
      trans := fun {x y z} ⟨e, he, hxy⟩ ⟨f, hf, hyz⟩ ↦
        ⟨e * f, mul_mem_idempotents he hf, by
          calc
            x * (e * f) = (x * e) * f := (mul_assoc x e f).symm
            _ = (y * e) * f := by rw [hxy]
            _ = y * (f * e) := by rw [mul_assoc, InverseSemigroup.comm_of_idempotent he hf]
            _ = (y * f) * e := (mul_assoc y f e).symm
            _ = (z * f) * e := by rw [hyz]
            _ = z * (e * f) := by rw [mul_assoc, InverseSemigroup.comm_of_idempotent hf he]⟩ }
  mul' := by
    rintro x₁ y₁ x₂ y₂ ⟨e, he, h₁⟩ ⟨f, hf, h₂⟩
    have hr : star x₂ * e * x₂ ∈ idempotents S := conj_mem_idempotents x₂ he
    have hleft : (x₁ * x₂) * (star x₂ * e * x₂) = (y₁ * x₂) * (star x₂ * e * x₂) := by
      calc
        (x₁ * x₂) * (star x₂ * e * x₂) = x₁ * (x₂ * (star x₂ * e * x₂)) := mul_assoc _ _ _
        _ = (x₁ * e) * x₂ := by rw [← idempotent_mul_eq_mul_conj x₂ he, mul_assoc]
        _ = (y₁ * e) * x₂ := by rw [h₁]
        _ = y₁ * (x₂ * (star x₂ * e * x₂)) := by rw [mul_assoc, idempotent_mul_eq_mul_conj x₂ he]
        _ = (y₁ * x₂) * (star x₂ * e * x₂) := (mul_assoc _ _ _).symm
    have hright : (y₁ * x₂) * f = (y₁ * y₂) * f := by
      rw [mul_assoc, h₂, ← mul_assoc]
    exact ⟨(star x₂ * e * x₂) * f, mul_mem_idempotents hr hf, by
      calc
        (x₁ * x₂) * ((star x₂ * e * x₂) * f) = ((x₁ * x₂) * (star x₂ * e * x₂)) * f :=
          (mul_assoc _ _ _).symm
        _ = (y₁ * x₂) * ((star x₂ * e * x₂) * f) := by rw [hleft, mul_assoc]
        _ = (y₁ * x₂) * (f * (star x₂ * e * x₂)) := by
          rw [InverseSemigroup.comm_of_idempotent hr hf]
        _ = ((y₁ * x₂) * f) * (star x₂ * e * x₂) := (mul_assoc _ _ _).symm
        _ = (y₁ * y₂) * (f * (star x₂ * e * x₂)) := by rw [hright, mul_assoc]
        _ = (y₁ * y₂) * ((star x₂ * e * x₂) * f) := by
          rw [InverseSemigroup.comm_of_idempotent hf hr]⟩

/-- Definitional expansion of `InverseSemigroup.minGroupCon`. -/
lemma minGroupCon_def (S : Type*) [InverseSemigroup S] (x y : S) :
    minGroupCon S x y ↔ ∃ e ∈ idempotents S, x * e = y * e := Iff.rfl

/-- Right-idempotent characterization of `InverseSemigroup.minGroupCon`. -/
@[simp, grind =]
lemma minGroupCon_iff {S : Type*} [InverseSemigroup S] {x y : S} :
    minGroupCon S x y ↔ ∃ e ∈ idempotents S, x * e = y * e := Iff.rfl

/-- Any two idempotents $e, f \in E(S)$ are related by the minimum group congruence $\sigma$. -/
theorem minGroupCon_of_mem_idempotents {S : Type*} [InverseSemigroup S] {e f : S}
    (he : e ∈ idempotents S) (hf : f ∈ idempotents S) :
    minGroupCon S e f :=
  ⟨e * f, mul_mem_idempotents he hf, by
    rw [← mul_assoc, mem_idempotents_iff.mp he, InverseSemigroup.comm_of_idempotent he hf,
      ← mul_assoc, mem_idempotents_iff.mp hf]⟩

/-- Left-idempotent characterization of the minimum group congruence $\sigma$:
$x \mathrel{\sigma} y \iff \exists e \in E(S),\; e x = e y$. -/
theorem minGroupCon_iff_exists_left {S : Type*} [InverseSemigroup S] {x y : S} :
    minGroupCon S x y ↔ ∃ e ∈ idempotents S, e * x = e * y := by
  refine ⟨fun h ↦ ?_, fun ⟨e, he, hxy⟩ ↦ ?_⟩
  · obtain ⟨e, he, hxy⟩ := minGroupCon_iff.mp (star_rel_of_rel (minGroupCon S) h)
    refine ⟨e, he, ?_⟩
    have hst := congrArg star hxy
    simpa only [star_mul, star_star, star_eq_self_of_mem_idempotents he] using hst
  · have hst : star x * e = star y * e := by
      simpa only [star_mul, star_eq_self_of_mem_idempotents he] using congrArg star hxy
    have hrel : minGroupCon S (star x) (star y) := ⟨e, he, hst⟩
    simpa only [star_star] using star_rel_of_rel (minGroupCon S) hrel

/-- Minimality of $\sigma$: any multiplicative congruence $c$ on $S$ that identifies all idempotents
contains `minGroupCon S`. -/
theorem minGroupCon_le_of_idempotents {S : Type*} [InverseSemigroup S] {c : Con S}
    (hc : ∀ e ∈ idempotents S, ∀ f ∈ idempotents S, c e f) :
    minGroupCon S ≤ c := by
  rintro x y ⟨e, he, hxy⟩
  have hx : c x (x * e) := by
    have h1 := c.mul (c.refl x) (hc (star x * x) (star_mul_self_mem_idempotents x) e he)
    rwa [← mul_assoc, InverseSemigroup.mul_star_mul_self] at h1
  have hy : c (y * e) y := by
    have h1 := c.mul (c.refl y) (hc e he (star y * y) (star_mul_self_mem_idempotents y))
    rwa [← mul_assoc, InverseSemigroup.mul_star_mul_self] at h1
  exact c.trans (hxy ▸ hx) hy

/-- The maximal group quotient $S / \sigma$ of an inverse semigroup $S$. -/
def MaxGroupQuotient (S : Type*) [InverseSemigroup S] : Type _ :=
  (minGroupCon S).Quotient

/-- Definitional equality between `MaxGroupQuotient S` and `(minGroupCon S).Quotient`. -/
lemma MaxGroupQuotient.def_eq (S : Type*) [InverseSemigroup S] :
    MaxGroupQuotient S = (minGroupCon S).Quotient := rfl

/-- Semigroup structure on the maximal group quotient $S / \sigma$. -/
instance instSemigroupMaxGroupQuotient {S : Type*} [InverseSemigroup S] :
    Semigroup (MaxGroupQuotient S) :=
  inferInstanceAs (Semigroup (minGroupCon S).Quotient)

/-- The canonical projection $\pi_\sigma : S \to_{\mathrm{n}*} S / \sigma$. -/
def mkMaxGroupQuotient {S : Type*} [InverseSemigroup S] : S →ₙ* MaxGroupQuotient S :=
  (minGroupCon S).mkMulHom

/-- Definitional evaluation of `mkMaxGroupQuotient` as quotient coercion. -/
lemma mkMaxGroupQuotient_def {S : Type*} [InverseSemigroup S] (x : S) :
    mkMaxGroupQuotient x = (x : (minGroupCon S).Quotient) := rfl

/-- The canonical projection $\pi_\sigma : S \to S / \sigma$ is surjective. -/
theorem mkMaxGroupQuotient_surjective {S : Type*} [InverseSemigroup S] :
    Function.Surjective (mkMaxGroupQuotient (S := S)) :=
  Quotient.mk''_surjective

/-- Two elements of $S$ have equal images in $S / \sigma$ if and only if they agree after right
multiplication by some idempotent $e \in E(S)$. -/
theorem mkMaxGroupQuotient_eq_iff {S : Type*} [InverseSemigroup S] {x y : S} :
    mkMaxGroupQuotient x = mkMaxGroupQuotient y ↔ ∃ e ∈ idempotents S, x * e = y * e :=
  (minGroupCon S).eq

/-- Group structure on $S / \sigma$ for a nonempty inverse semigroup $S$. -/
noncomputable instance instGroupMaxGroupQuotient {S : Type*} [InverseSemigroup S] [Nonempty S] :
    Group (MaxGroupQuotient S) where
  one := mkMaxGroupQuotient (star (Classical.arbitrary S) * Classical.arbitrary S)
  inv := Quotient.map' star fun _ _ h ↦ star_rel_of_rel (minGroupCon S) h
  one_mul q := Quotient.inductionOn q fun x ↦ by
    let a₀ : S := Classical.arbitrary S
    change mkMaxGroupQuotient ((star a₀ * a₀) * x) = mkMaxGroupQuotient x
    rw [mkMaxGroupQuotient_eq_iff]
    have hx : minGroupCon S (star a₀ * a₀) (x * star x) :=
      minGroupCon_of_mem_idempotents (star_mul_self_mem_idempotents a₀)
        (mul_star_self_mem_idempotents x)
    have hmul : minGroupCon S ((star a₀ * a₀) * x) ((x * star x) * x) :=
      (minGroupCon S).mul hx ((minGroupCon S).refl x)
    rwa [InverseSemigroup.mul_star_mul_self] at hmul
  mul_one q := Quotient.inductionOn q fun x ↦ by
    let a₀ : S := Classical.arbitrary S
    change mkMaxGroupQuotient (x * (star a₀ * a₀)) = mkMaxGroupQuotient x
    rw [mkMaxGroupQuotient_eq_iff]
    have hx : minGroupCon S (star a₀ * a₀) (star x * x) :=
      minGroupCon_of_mem_idempotents (star_mul_self_mem_idempotents a₀)
        (star_mul_self_mem_idempotents x)
    have hmul : minGroupCon S (x * (star a₀ * a₀)) (x * (star x * x)) :=
      (minGroupCon S).mul ((minGroupCon S).refl x) hx
    have hself : x * (star x * x) = x :=
      (mul_assoc x (star x) x).symm.trans (InverseSemigroup.mul_star_mul_self x)
    rwa [hself] at hmul
  inv_mul_cancel q := Quotient.inductionOn q fun x ↦ by
    let a₀ : S := Classical.arbitrary S
    change mkMaxGroupQuotient (star x * x) = mkMaxGroupQuotient (star a₀ * a₀)
    rw [mkMaxGroupQuotient_eq_iff]
    exact minGroupCon_of_mem_idempotents (star_mul_self_mem_idempotents x)
      (star_mul_self_mem_idempotents a₀)

/-- Every idempotent $e \in E(S)$ maps to the identity element $1 \in S / \sigma$. -/
@[simp, grind =]
theorem mkMaxGroupQuotient_eq_one_of_mem_idempotents {S : Type*} [InverseSemigroup S] [Nonempty S]
    {e : S} (he : e ∈ idempotents S) :
    mkMaxGroupQuotient e = 1 := by
  apply mul_left_cancel (a := mkMaxGroupQuotient e)
  rw [← mkMaxGroupQuotient.map_mul, mem_idempotents_iff.mp he, mul_one]

/-- The quotient map $\pi_\sigma : S \to S / \sigma$ maps `star x` to the group inverse of
$\pi_\sigma(x)$. -/
@[simp, grind =]
theorem mkMaxGroupQuotient_star {S : Type*} [InverseSemigroup S] [Nonempty S] (x : S) :
    mkMaxGroupQuotient (star x) = (mkMaxGroupQuotient x)⁻¹ := rfl

namespace MaxGroupQuotient

/-- Group homomorphisms out of $S / \sigma$ are uniquely determined by their precomposition with
`mkMaxGroupQuotient`. -/
@[ext]
theorem hom_ext {S G : Type*} [InverseSemigroup S] [Nonempty S] [Group G]
    {φ ψ : MaxGroupQuotient S →* G}
    (h : ∀ x : S, φ (mkMaxGroupQuotient x) = ψ (mkMaxGroupQuotient x)) :
    φ = ψ :=
  MonoidHom.ext fun q ↦ by
    obtain ⟨x, rfl⟩ := mkMaxGroupQuotient_surjective q
    exact h x

/-- Every semigroup homomorphism from $S$ into a group $G$ is constant on $\sigma$-congruence
classes. -/
theorem map_eq_of_minGroupCon {S G : Type*} [InverseSemigroup S] [Group G] (f : S →ₙ* G)
    {x y : S} (h : minGroupCon S x y) :
    f x = f y := by
  obtain ⟨e, he, hxy⟩ := h
  have hfe : f e = 1 := by
    apply mul_left_cancel (a := f e)
    rw [← f.map_mul, mem_idempotents_iff.mp he, mul_one]
  calc
    f x = f x * f e := by rw [hfe, mul_one]
    _ = f (x * e) := (f.map_mul x e).symm
    _ = f (y * e) := by rw [hxy]
    _ = f y * f e := f.map_mul y e
    _ = f y := by rw [hfe, mul_one]

/-- Universal lift of a semigroup homomorphism $f : S \to_{\mathrm{n}*} G$ from a nonempty inverse
semigroup $S$ into a group $G$ to a group homomorphism $S / \sigma \to^* G$. -/
noncomputable def lift {S G : Type*} [InverseSemigroup S] [Nonempty S] [Group G] (f : S →ₙ* G) :
    MaxGroupQuotient S →* G :=
  MonoidHom.mk'
    (fun q ↦ Con.liftOn (c := minGroupCon S) q f fun _ _ h ↦ map_eq_of_minGroupCon f h)
    (fun q₁ q₂ ↦ Con.induction_on₂ (c := minGroupCon S) (d := minGroupCon S) q₁ q₂
      fun x y ↦ f.map_mul x y)

/-- Evaluating `MaxGroupQuotient.lift f` on `mkMaxGroupQuotient x` recovers $f(x)$. -/
@[simp, grind =]
lemma lift_mk {S G : Type*} [InverseSemigroup S] [Nonempty S] [Group G] (f : S →ₙ* G) (x : S) :
    lift f (mkMaxGroupQuotient x) = f x := rfl

/-- Universal bijection between semigroup homomorphisms $S \to_{\mathrm{n}*} G$ into a group $G$ and
group homomorphisms $S / \sigma \to^* G$. -/
noncomputable def liftEquiv (S G : Type*) [InverseSemigroup S] [Nonempty S] [Group G] :
    (S →ₙ* G) ≃ (MaxGroupQuotient S →* G) where
  toFun := lift
  invFun g := g.toMulHom.comp mkMaxGroupQuotient
  left_inv f := MulHom.ext (lift_mk f)
  right_inv _ := hom_ext fun _ ↦ rfl

/-- Forward evaluation of `MaxGroupQuotient.liftEquiv`. -/
@[simp, grind =]
lemma liftEquiv_apply {S G : Type*} [InverseSemigroup S] [Nonempty S] [Group G] (f : S →ₙ* G) :
    liftEquiv S G f = lift f := rfl

/-- Inverse evaluation of `MaxGroupQuotient.liftEquiv` via `mkMaxGroupQuotient`. -/
@[simp, grind =]
lemma liftEquiv_symm_apply {S G : Type*} [InverseSemigroup S] [Nonempty S] [Group G]
    (g : MaxGroupQuotient S →* G) :
    (liftEquiv S G).symm g = g.toMulHom.comp mkMaxGroupQuotient := rfl

/-- Canonical group isomorphism $S / \sigma \simeq^* \mathcal{G}(S)$ between the maximal group
quotient and the universal enveloping group of a nonempty inverse semigroup $S$. -/
noncomputable def mulEquivEnvelopingGroup (S : Type*) [InverseSemigroup S] [Nonempty S] :
    MaxGroupQuotient S ≃* Semigroup.EnvelopingGroup S :=
  MonoidHom.toMulEquiv
    (lift Semigroup.EnvelopingGroup.of)
    (Semigroup.EnvelopingGroup.lift mkMaxGroupQuotient)
    (hom_ext fun x ↦ by
      simp only [MonoidHom.comp_apply, lift_mk, Semigroup.EnvelopingGroup.lift_of,
        MonoidHom.id_apply])
    (Semigroup.EnvelopingGroup.hom_ext fun x ↦ by
      simp only [MonoidHom.comp_apply, Semigroup.EnvelopingGroup.lift_of, lift_mk,
        MonoidHom.id_apply])

/-- Forward evaluation of `mulEquivEnvelopingGroup` on `mkMaxGroupQuotient x`. -/
@[simp, grind =]
lemma mulEquivEnvelopingGroup_mk {S : Type*} [InverseSemigroup S] [Nonempty S] (x : S) :
    mulEquivEnvelopingGroup S (mkMaxGroupQuotient x) = Semigroup.EnvelopingGroup.of x := rfl

/-- Inverse evaluation of `mulEquivEnvelopingGroup` on `Semigroup.EnvelopingGroup.of x`. -/
@[simp, grind =]
lemma mulEquivEnvelopingGroup_symm_of {S : Type*} [InverseSemigroup S] [Nonempty S] (x : S) :
    (mulEquivEnvelopingGroup S).symm (Semigroup.EnvelopingGroup.of x) = mkMaxGroupQuotient x :=
  Semigroup.EnvelopingGroup.lift_of (mkMaxGroupQuotient (S := S)) x

end MaxGroupQuotient

/-- The minimum group congruence $\sigma$ on an inverse semigroup $S$ is idempotent-pure if and only
if $S$ is $E$-unitary ($\forall e, s \in S,\; e^2 = e \to (e s)^2 = e s \to s^2 = s$). -/
theorem isIdempotentPure_minGroupCon_iff (S : Type*) [InverseSemigroup S] :
    (minGroupCon S).IsIdempotentPure ↔
      ∀ ⦃e s : S⦄, IsIdempotentElem e → IsIdempotentElem (e * s) → IsIdempotentElem s := by
  refine ⟨fun hp e s he hes ↦ ?_, fun hu x e hxe he ↦ ?_⟩
  · have hrel : minGroupCon S s (e * s) :=
      minGroupCon_iff_exists_left.mpr ⟨e, he, by rw [← mul_assoc, he.eq]⟩
    exact hp hrel hes
  · obtain ⟨f, hf, hxf⟩ := hxe
    have hfx_star : IsIdempotentElem (f * star x) := by
      have hef : e * f ∈ idempotents S := mul_mem_idempotents he hf
      have hst : f * star x = e * f := by
        calc
          f * star x = star (x * f) := by rw [star_mul, star_eq_self_of_mem_idempotents hf]
          _ = star (e * f) := by rw [hxf]
          _ = e * f := star_eq_self_of_mem_idempotents hef
      rw [hst]
      exact hef
    have hx_star : star x ∈ idempotents S := hu hf hfx_star
    have hx_eq : x = star x := by
      calc
        x = star (star x) := (star_star x).symm
        _ = star x := star_eq_self_of_mem_idempotents hx_star
    rw [hx_eq]
    exact hx_star

/-- Every group carries a canonical `InverseSemigroup` structure via group inversion. -/
@[instance_reducible]
private def inverseSemigroupOfGroup (G : Type*) [Group G] : InverseSemigroup G where
  star x := x⁻¹
  star_involutive := inv_inv
  star_mul := mul_inv_rev
  mul_star_mul_self x := by rw [mul_inv_cancel, one_mul]
  comm_of_idempotent {e f} he hf := by
    have he1 : e = 1 := mul_left_cancel (he.trans (mul_one e).symm)
    have hf1 : f = 1 := mul_left_cancel (hf.trans (mul_one f).symm)
    rw [he1, hf1]

/-- Adjoining an absorbing zero to a group yields a canonical `InverseSemigroup` structure. -/
@[instance_reducible]
private def inverseSemigroupWithZeroOfGroup (G : Type*) [Group G] :
    InverseSemigroup (WithZero G) where
  star x := WithZero.recZeroCoe 0 (fun g : G ↦ (g⁻¹ : G)) x
  star_involutive x := by
    cases x with
    | zero => rfl
    | coe g => exact congrArg WithZero.coe (inv_inv g)
  star_mul x y := by
    cases x <;> cases y <;> try rfl
    rename_i g h
    exact (congrArg WithZero.coe (mul_inv_rev g h)).trans (WithZero.coe_mul _ _)
  mul_star_mul_self x := by
    cases x with
    | zero => rfl
    | coe g =>
      change ((g : WithZero G) * (g⁻¹ : G)) * (g : WithZero G) = (g : WithZero G)
      rw [← WithZero.coe_mul, ← WithZero.coe_mul, mul_inv_cancel, one_mul]
  comm_of_idempotent {e f} he hf := by
    cases e <;> cases f <;> try rfl
    rename_i g h
    have hg1 : g = 1 :=
      mul_left_cancel ((WithZero.coe_inj.mp (WithZero.coe_mul g g ▸ he)).trans (mul_one g).symm)
    have hh1 : h = 1 :=
      mul_left_cancel ((WithZero.coe_inj.mp (WithZero.coe_mul h h ▸ hf)).trans (mul_one h).symm)
    rw [hg1, hh1]

/-- Positive non-vacuity witness: `Multiplicative ℤ` equipped with group inversion is a nontrivial
inverse semigroup whose minimum group congruence is idempotent-pure. -/
theorem exists_nontrivial_isIdempotentPure_minGroupCon :
    ∃ (S : Type) (_ : InverseSemigroup S) (_ : Nontrivial S),
      (minGroupCon S).IsIdempotentPure := by
  let inst : InverseSemigroup (Multiplicative ℤ) := inverseSemigroupOfGroup (Multiplicative ℤ)
  refine ⟨Multiplicative ℤ, inst, inferInstance, ?_⟩
  rw [@isIdempotentPure_minGroupCon_iff (Multiplicative ℤ) inst]
  intro e s he hes
  have he1 : e = (1 : Multiplicative ℤ) := by
    have hmul : e * e = e * (1 : Multiplicative ℤ) := he.eq.trans (mul_one e).symm
    exact mul_left_cancel hmul
  rwa [he1, one_mul] at hes

/-- Negative non-tautology witness: `WithZero (Multiplicative ℤ)` is a nontrivial inverse semigroup
whose minimum group congruence is not idempotent-pure. -/
theorem exists_nontrivial_not_isIdempotentPure_minGroupCon :
    ∃ (S : Type) (_ : InverseSemigroup S) (_ : Nontrivial S),
      ¬ (minGroupCon S).IsIdempotentPure := by
  let inst : InverseSemigroup (WithZero (Multiplicative ℤ)) :=
    inverseSemigroupWithZeroOfGroup (Multiplicative ℤ)
  refine ⟨WithZero (Multiplicative ℤ), inst, inferInstance, ?_⟩
  rw [@isIdempotentPure_minGroupCon_iff (WithZero (Multiplicative ℤ)) inst]
  intro h
  let g₁ : Multiplicative ℤ := Multiplicative.ofAdd (1 : ℤ)
  let s : WithZero (Multiplicative ℤ) := (g₁ : WithZero (Multiplicative ℤ))
  have h0 : IsIdempotentElem (0 : WithZero (Multiplicative ℤ)) := zero_mul 0
  have h0s : IsIdempotentElem ((0 : WithZero (Multiplicative ℤ)) * s) := by
    rw [zero_mul]
    exact h0
  have hs : IsIdempotentElem s := h h0 h0s
  have h1 : g₁ * g₁ = g₁ := WithZero.coe_inj.mp ((WithZero.coe_mul g₁ g₁).symm.trans hs.eq)
  have h2 : (1 : ℤ) + 1 = 1 := congrArg Multiplicative.toAdd h1
  omega

end MinGroupConAndMaxGroupQuotient

end InverseSemigroup

end MinGroupCongruence
