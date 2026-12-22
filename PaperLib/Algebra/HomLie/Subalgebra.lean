module

public import PaperLib.Algebra.HomLie.Basic
public import Mathlib.Algebra.Lie.Ideal

/-!
# Hom-Lie Subalgebras, Ideals, and Bracket Submodules

Substructures and bracket operations for Hom-Lie algebras over an arbitrary commutative ring `R`,
including `HomLieSubalgebra`, `HomLieIdeal`, complete lattice structures, pushforward and pullback
along `HomLieHom`, kernels, products, bracket submodules `[U, V]`, the theorem that `[H, K]` is
a Hom-Lie subalgebra and an ideal of both `H` and `K` (and of `L` when `twist` is surjective),
and bridges to Mathlib's `LieSubalgebra` and `LieIdeal`.

## Main declarations

- `HomLieSubalgebra`: `R`-submodules closed under `twist` and `bracket`, with `CompleteLattice`,
  induced `HomLieAlgebra`, `HomLieSubalgebra.incl`, `HomLieSubalgebra.map`,
  `HomLieSubalgebra.comap`, and `HomLieHom.range`.
- `HomLieIdeal`: `R`-submodules closed under `twist` and ambient brackets, with `CompleteLattice`,
  `HomLieIdeal.toHomLieSubalgebra`, `HomLieIdeal.incl`, `HomLieIdeal.idealSpan`,
  `HomLieIdeal.map`, `HomLieIdeal.comap`, `HomLieHom.ker`, and `HomLieIdeal.prod`.
- `HomLieAlgebra.bracketSubmodule`: the `R`-submodule `[U, V]` spanned by brackets of `U` and `V`.
- `HomLieAlgebra.bracketSubalgebra`, `HomLieAlgebra.bracketIdealLeft`,
  `HomLieAlgebra.bracketIdealRight`, `HomLieAlgebra.bracketIdeal`: `[H, K]` for Hom-Lie ideals
  `H, K` of a multiplicative Hom-Lie algebra as a subalgebra of `L`, an ideal of `H` and of `K`,
  and an ideal of `L` when `H.twist` is surjective.
- `LieSubalgebra.toHomLieSubalgebra`, `LieIdeal.toHomLieIdeal`, `HomLieIdeal.toLieIdeal`:
  bridges with `Mathlib.Algebra.Lie`.

## References

* Shadi Shaqaqha, Nadeen Kdaisat, *Extraction Algorithm of Hom-Lie Algebras Based on Solvable
  and Nilpotent Groups*, arXiv:2303.14826 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open PaperLib

universe u v w

/-! ### 1. Hom-Lie Subalgebras -/

/-- A *Hom-Lie subalgebra* of a Hom-Lie `R`-algebra `H = (L, [·, ·], α)` is an `R`-submodule of `L`
closed under the twisting map `α` and under the Hom-Lie bracket `[·, ·]`. -/
structure HomLieSubalgebra {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]
    (H : HomLieAlgebra R L) extends Submodule R L where
  /-- Closure under the twisting endomorphism `α`. -/
  twist_mem' : ∀ {x : L}, x ∈ carrier → H.twist x ∈ carrier
  /-- Closure under the Hom-Lie bracket. -/
  bracket_mem' : ∀ {x y : L}, x ∈ carrier → y ∈ carrier → H.bracket x y ∈ carrier

namespace HomLieSubalgebra

section Basic

variable {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]
variable {H : HomLieAlgebra R L}

/-- `SetLike` instance on `HomLieSubalgebra H`. -/
instance instSetLike : SetLike (HomLieSubalgebra H) L where
  coe S := S.carrier
  coe_injective S₁ S₂ h := by
    rcases S₁ with ⟨⟨⟩⟩; rcases S₂ with ⟨⟨⟩⟩
    congr
    exact SetLike.coe_injective h

/-- Coercion from a Hom-Lie subalgebra to its underlying `R`-submodule. -/
instance (priority := mid) instCoeOutSubmodule :
    CoeOut (HomLieSubalgebra H) (Submodule R L) :=
  ⟨HomLieSubalgebra.toSubmodule⟩

/-- `PartialOrder` instance on `HomLieSubalgebra H`. -/
instance instPartialOrder : PartialOrder (HomLieSubalgebra H) :=
  .ofSetLike (HomLieSubalgebra H)

/-- `AddSubgroupClass` instance on `HomLieSubalgebra H`. -/
instance instAddSubgroupClass : AddSubgroupClass (HomLieSubalgebra H) L where
  add_mem := Submodule.add_mem _
  zero_mem S := S.zero_mem'
  neg_mem {S} _ hx := show -_ ∈ S.toSubmodule from neg_mem hx

/-- `SMulMemClass` instance on `HomLieSubalgebra H`. -/
instance instSMulMemClass : SMulMemClass (HomLieSubalgebra H) R L where
  smul_mem {S} := SMulMemClass.smul_mem (s := S.toSubmodule)

/-- Membership in `S.toSubmodule` agrees with membership in `S`. -/
@[simp]
theorem mem_toSubmodule (S : HomLieSubalgebra H) {x : L} : x ∈ S.toSubmodule ↔ x ∈ S :=
  Iff.rfl

/-- Membership in `⟨p, ht, hb⟩`. -/
@[simp]
theorem mem_mk_iff (p : Submodule R L) (ht hb) {x : L} :
    x ∈ (⟨p, ht, hb⟩ : HomLieSubalgebra H) ↔ x ∈ p := Iff.rfl

/-- Underlying submodule of `⟨p, ht, hb⟩`. -/
@[simp]
theorem toSubmodule_mk (p : Submodule R L) (ht hb) :
    (⟨p, ht, hb⟩ : HomLieSubalgebra H).toSubmodule = p := rfl

/-- Extensionality for Hom-Lie subalgebras. -/
@[ext]
theorem ext {S₁ S₂ : HomLieSubalgebra H} (h : ∀ x : L, x ∈ S₁ ↔ x ∈ S₂) : S₁ = S₂ :=
  SetLike.ext h

/-- Injectivity of `toSubmodule` on `HomLieSubalgebra H`. -/
theorem toSubmodule_injective :
    Function.Injective (toSubmodule : HomLieSubalgebra H → Submodule R L) :=
  fun _ _ h ↦ by ext x; rw [← mem_toSubmodule, ← mem_toSubmodule, h]

/-- `toSubmodule` equality characterizes Hom-Lie subalgebra equality. -/
@[simp]
theorem toSubmodule_inj {S₁ S₂ : HomLieSubalgebra H} :
    S₁.toSubmodule = S₂.toSubmodule ↔ S₁ = S₂ :=
  toSubmodule_injective.eq_iff

/-- Ordering on Hom-Lie subalgebras agrees with set inclusion. -/
theorem le_def {S₁ S₂ : HomLieSubalgebra H} : S₁ ≤ S₂ ↔ (S₁ : Set L) ⊆ S₂ := Iff.rfl

/-- Ordering on Hom-Lie subalgebras agrees with submodule inclusion. -/
@[simp]
theorem toSubmodule_le_toSubmodule {S₁ S₂ : HomLieSubalgebra H} :
    S₁.toSubmodule ≤ S₂.toSubmodule ↔ S₁ ≤ S₂ := Iff.rfl

/-- Closure of a Hom-Lie subalgebra under the twisting map. -/
theorem twist_mem (S : HomLieSubalgebra H) {x : L} (hx : x ∈ S) : H.twist x ∈ S :=
  S.twist_mem' hx

/-- Closure of a Hom-Lie subalgebra under the Hom-Lie bracket. -/
theorem bracket_mem (S : HomLieSubalgebra H) {x y : L} (hx : x ∈ S) (hy : y ∈ S) :
    H.bracket x y ∈ S :=
  S.bracket_mem' hx hy

/-- Induced Hom-Lie algebra structure on a Hom-Lie subalgebra `S`. -/
def toHomLieAlgebra (S : HomLieSubalgebra H) : HomLieAlgebra R ↥S where
  twist :=
    { toFun := fun x ↦ ⟨H.twist x.val, S.twist_mem x.property⟩
      map_add' := fun x y ↦ Subtype.ext (map_add H.twist x.val y.val)
      map_smul' := fun r x ↦ Subtype.ext (map_smul H.twist r x.val) }
  bracket :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ⟨H.bracket x.val y.val, S.bracket_mem x.property y.property⟩
          map_add' := fun y₁ y₂ ↦ Subtype.ext (map_add (H.bracket x.val) y₁.val y₂.val)
          map_smul' := fun r y ↦ Subtype.ext (map_smul (H.bracket x.val) r y.val) }
      map_add' :=
        fun x₁ x₂ ↦ LinearMap.ext fun y ↦ Subtype.ext (H.bracket_add_left x₁.val x₂.val y.val)
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ Subtype.ext (by simp) }
  bracket_skew' x y := Subtype.ext (H.bracket_skew x.val y.val)
  hom_jacobi' x y z := Subtype.ext (H.hom_jacobi x.val y.val z.val)

/-- Coercion of `S.toHomLieAlgebra.twist x` to `L`. -/
@[simp, norm_cast]
theorem coe_twist (S : HomLieSubalgebra H) (x : S) :
    ((S.toHomLieAlgebra.twist x : S) : L) = H.twist x := rfl

/-- Coercion of `S.toHomLieAlgebra.bracket x y` to `L`. -/
@[simp, norm_cast]
theorem coe_bracket (S : HomLieSubalgebra H) (x y : S) :
    ((S.toHomLieAlgebra.bracket x y : S) : L) = H.bracket x y := rfl

/-- Every Hom-Lie subalgebra of a multiplicative Hom-Lie algebra is multiplicative. -/
instance instIsMultiplicative (S : HomLieSubalgebra H) [H.IsMultiplicative] :
    S.toHomLieAlgebra.IsMultiplicative where
  map_bracket' x y := Subtype.ext (HomLieAlgebra.IsMultiplicative.map_bracket x.val y.val)

/-- Every Hom-Lie subalgebra of an abelian Hom-Lie algebra is abelian. -/
instance instIsAbelian (S : HomLieSubalgebra H) [H.IsAbelian] :
    S.toHomLieAlgebra.IsAbelian where
  bracket_eq_zero x y := Subtype.ext (HomLieAlgebra.IsAbelian.bracket_apply x.val y.val)

/-- Bottom Hom-Lie subalgebra `{0}`. -/
instance instBot : Bot (HomLieSubalgebra H) where
  bot :=
    { toSubmodule := ⊥
      twist_mem' := fun hx ↦ by
        rw [(Submodule.mem_bot R).mp hx, map_zero]; exact Submodule.zero_mem _
      bracket_mem' := fun hx _ ↦ by
        rw [(Submodule.mem_bot R).mp hx, H.bracket_zero_left]; exact Submodule.zero_mem _ }

/-- Zero element `⊥` of `HomLieSubalgebra H`. -/
instance instZero : Zero (HomLieSubalgebra H) := ⟨⊥⟩

/-- `HomLieSubalgebra H` is inhabited by `⊥`. -/
instance instInhabited : Inhabited (HomLieSubalgebra H) := ⟨⊥⟩

/-- Top Hom-Lie subalgebra `L`. -/
instance instTop : Top (HomLieSubalgebra H) where
  top :=
    { toSubmodule := ⊤
      twist_mem' := fun _ ↦ Set.mem_univ _
      bracket_mem' := fun _ _ ↦ Set.mem_univ _ }

/-- Binary infimum `S₁ ⊓ S₂` of Hom-Lie subalgebras. -/
instance instMin : Min (HomLieSubalgebra H) where
  min S₁ S₂ :=
    { toSubmodule := S₁.toSubmodule ⊓ S₂.toSubmodule
      twist_mem' := fun hx ↦ ⟨S₁.twist_mem hx.1, S₂.twist_mem hx.2⟩
      bracket_mem' := fun hx hy ↦ ⟨S₁.bracket_mem hx.1 hy.1, S₂.bracket_mem hx.2 hy.2⟩ }

/-- Arbitrary infimum `sInf S` of a set of Hom-Lie subalgebras. -/
instance instInfSet : InfSet (HomLieSubalgebra H) where
  sInf S :=
    { toSubmodule := sInf (toSubmodule '' S)
      twist_mem' := fun {x} hx ↦ by
        simp only [Submodule.mem_carrier, Submodule.coe_sInf, Set.mem_iInter,
          Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hx ⊢
        exact fun K hK ↦ K.twist_mem (hx K hK)
      bracket_mem' := fun {x y} hx hy ↦ by
        simp only [Submodule.mem_carrier, Submodule.coe_sInf, Set.mem_iInter,
          Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hx hy ⊢
        exact fun K hK ↦ K.bracket_mem (hx K hK) (hy K hK) }

/-- Underlying submodule of `⊥ : HomLieSubalgebra H`. -/
@[simp]
theorem bot_toSubmodule : (⊥ : HomLieSubalgebra H).toSubmodule = ⊥ := rfl

/-- Membership in `⊥ : HomLieSubalgebra H`. -/
@[simp]
theorem mem_bot {x : L} : x ∈ (⊥ : HomLieSubalgebra H) ↔ x = 0 := Submodule.mem_bot R

/-- Underlying submodule of `⊤ : HomLieSubalgebra H`. -/
@[simp]
theorem top_toSubmodule : (⊤ : HomLieSubalgebra H).toSubmodule = ⊤ := rfl

/-- Every element belongs to `⊤ : HomLieSubalgebra H`. -/
@[simp]
theorem mem_top (x : L) : x ∈ (⊤ : HomLieSubalgebra H) := trivial

/-- Underlying submodule of `S₁ ⊓ S₂`. -/
@[simp]
theorem inf_toSubmodule (S₁ S₂ : HomLieSubalgebra H) :
    (S₁ ⊓ S₂).toSubmodule = S₁.toSubmodule ⊓ S₂.toSubmodule := rfl

/-- Membership in `S₁ ⊓ S₂`. -/
@[simp]
theorem mem_inf {S₁ S₂ : HomLieSubalgebra H} {x : L} :
    x ∈ S₁ ⊓ S₂ ↔ x ∈ S₁ ∧ x ∈ S₂ := Iff.rfl

/-- Underlying submodule of `sInf S`. -/
@[simp]
theorem sInf_toSubmodule (S : Set (HomLieSubalgebra H)) :
    (sInf S).toSubmodule = sInf (toSubmodule '' S) := rfl

/-- Carrier set of `sInf S`. -/
@[simp]
theorem coe_sInf (S : Set (HomLieSubalgebra H)) :
    ((sInf S : HomLieSubalgebra H) : Set L) = ⋂ K ∈ S, (K : Set L) := by
  ext x
  simp only [SetLike.mem_coe, ← mem_toSubmodule, sInf_toSubmodule, Submodule.mem_sInf,
    Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Set.mem_iInter]

/-- Complete lattice instance on `HomLieSubalgebra H`. -/
instance instCompleteLattice : CompleteLattice (HomLieSubalgebra H) :=
  { completeLatticeOfInf _ fun S ↦ by
      have h : ∀ K K' : HomLieSubalgebra H, (K : Set L) ≤ K' ↔ K ≤ K' := fun _ _ ↦ Iff.rfl
      apply IsGLB.of_image @h
      simp only [coe_sInf]
      exact isGLB_biInf with
    bot := ⊥
    bot_le := fun K _ hx ↦ by rw [mem_bot.mp hx]; exact zero_mem K
    top := ⊤
    le_top := fun _ _ _ ↦ trivial
    inf := (· ⊓ ·)
    le_inf := fun _ _ _ h₁ h₂ _ hx ↦ ⟨h₁ hx, h₂ hx⟩
    inf_le_left := fun _ _ _ ↦ And.left
    inf_le_right := fun _ _ _ ↦ And.right }

/-- Canonical inclusion morphism `S → H` of a Hom-Lie subalgebra. -/
def incl (S : HomLieSubalgebra H) : HomLieHom S.toHomLieAlgebra H where
  toLinearMap := S.toSubmodule.subtype
  map_twist' _ := rfl
  map_bracket' _ _ := rfl

/-- Evaluation of `HomLieSubalgebra.incl`. -/
@[simp, grind =]
theorem incl_apply (S : HomLieSubalgebra H) (x : S) : S.incl x = x := rfl

/-- Injectivity of `S.incl`. -/
theorem incl_injective (S : HomLieSubalgebra H) : Function.Injective S.incl :=
  Subtype.coe_injective

/-- Inclusion morphism `S₁ → S₂` induced by `S₁ ≤ S₂`. -/
def ofLe {S₁ S₂ : HomLieSubalgebra H} (h : S₁ ≤ S₂) :
    HomLieHom S₁.toHomLieAlgebra S₂.toHomLieAlgebra where
  toLinearMap := Submodule.inclusion h
  map_twist' _ := rfl
  map_bracket' _ _ := rfl

/-- Evaluation of `HomLieSubalgebra.ofLe`. -/
@[simp, grind =]
theorem ofLe_apply {S₁ S₂ : HomLieSubalgebra H} (h : S₁ ≤ S₂) (x : S₁) :
    (ofLe h x : L) = x := rfl

/-- Canonical Hom-Lie equivalence between `⊤ : HomLieSubalgebra H` and `H`. -/
def topEquiv (H : HomLieAlgebra R L) :
    HomLieEquiv (⊤ : HomLieSubalgebra H).toHomLieAlgebra H where
  toLinearEquiv := Submodule.topEquiv
  map_twist' _ := rfl
  map_bracket' _ _ := rfl

/-- Evaluation of `HomLieSubalgebra.topEquiv`. -/
@[simp, grind =]
theorem topEquiv_apply (H : HomLieAlgebra R L) (x : (⊤ : HomLieSubalgebra H)) :
    topEquiv H x = x := rfl

/-- Inverse evaluation of `HomLieSubalgebra.topEquiv`. -/
@[simp, grind =]
theorem topEquiv_symm_apply (H : HomLieAlgebra R L) (x : L) :
    ((topEquiv H).symm x : L) = x := rfl

end Basic

section Hom

variable {R : Type u} {L : Type v} {L₂ : Type w} [CommRing R]
variable [AddCommGroup L] [Module R L] [AddCommGroup L₂] [Module R L₂]
variable {H : HomLieAlgebra R L} {H₂ : HomLieAlgebra R L₂}

/-- Preimage of a Hom-Lie subalgebra under a `HomLieHom`. -/
def comap (f : HomLieHom H H₂) (S₂ : HomLieSubalgebra H₂) : HomLieSubalgebra H where
  toSubmodule := S₂.toSubmodule.comap f.toLinearMap
  twist_mem' {x} hx := by
    change f (H.twist x) ∈ S₂
    rw [f.map_twist]
    exact S₂.twist_mem hx
  bracket_mem' {x y} hx hy := by
    change f (H.bracket x y) ∈ S₂
    rw [f.map_bracket]
    exact S₂.bracket_mem hx hy

/-- Membership in `S₂.comap f`. -/
@[simp]
theorem mem_comap (f : HomLieHom H H₂) (S₂ : HomLieSubalgebra H₂) {x : L} :
    x ∈ S₂.comap f ↔ f x ∈ S₂ := Iff.rfl

/-- Underlying submodule of `S₂.comap f`. -/
@[simp]
theorem comap_toSubmodule (f : HomLieHom H H₂) (S₂ : HomLieSubalgebra H₂) :
    (S₂.comap f).toSubmodule = S₂.toSubmodule.comap f.toLinearMap := rfl

/-- Forward image of a Hom-Lie subalgebra under a `HomLieHom`. -/
def map (f : HomLieHom H H₂) (S : HomLieSubalgebra H) : HomLieSubalgebra H₂ where
  toSubmodule := S.toSubmodule.map f.toLinearMap
  twist_mem' {x} hx := by
    obtain ⟨x', hx', rfl⟩ := hx
    exact ⟨H.twist x', S.twist_mem hx', f.map_twist x'⟩
  bracket_mem' {x y} hx hy := by
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hy
    exact ⟨H.bracket x' y', S.bracket_mem hx' hy', f.map_bracket x' y'⟩

/-- Membership in `S.map f`. -/
@[simp]
theorem mem_map (f : HomLieHom H H₂) (S : HomLieSubalgebra H) {y : L₂} :
    y ∈ S.map f ↔ ∃ x ∈ S, f x = y := Submodule.mem_map

/-- Underlying submodule of `S.map f`. -/
@[simp]
theorem map_toSubmodule (f : HomLieHom H H₂) (S : HomLieSubalgebra H) :
    (S.map f).toSubmodule = S.toSubmodule.map f.toLinearMap := rfl

/-- Monotonicity of `HomLieSubalgebra.map f`. -/
theorem map_mono (f : HomLieHom H H₂) {S₁ S₂ : HomLieSubalgebra H} (h : S₁ ≤ S₂) :
    S₁.map f ≤ S₂.map f :=
  Submodule.map_mono h

/-- Functoriality of `HomLieSubalgebra.map` under composition. -/
theorem map_comp {L₃ : Type*} [AddCommGroup L₃] [Module R L₃] {H₃ : HomLieAlgebra R L₃}
    (g : HomLieHom H₂ H₃) (f : HomLieHom H H₂) (S : HomLieSubalgebra H) :
    S.map (g.comp f) = (S.map f).map g := by
  ext z
  simp only [mem_map, HomLieHom.comp_apply]
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨f x, ⟨x, hx, rfl⟩, h⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, h⟩⟩

/-- Canonical equivalence `S ≃ S.map e.toHomLieHom` induced by a `HomLieEquiv`. -/
def equivMapOfEquiv (e : HomLieEquiv H H₂) (S : HomLieSubalgebra H) :
    HomLieEquiv S.toHomLieAlgebra (S.map e.toHomLieHom).toHomLieAlgebra where
  toLinearEquiv :=
    { toFun := fun x ↦ ⟨e x.val, mem_map e.toHomLieHom S |>.mpr ⟨x.val, x.property, rfl⟩⟩
      invFun := fun y ↦ ⟨e.symm y.val, by
        obtain ⟨x, hx, hxy⟩ := (mem_map e.toHomLieHom S).mp y.property
        have h : e.symm y.val = x := by rw [← hxy]; exact e.symm_apply_apply x
        rwa [h]⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val)
      map_add' := fun x₁ x₂ ↦ Subtype.ext (map_add e x₁.val x₂.val)
      map_smul' := fun r x ↦ Subtype.ext (map_smul e r x.val) }
  map_twist' x := Subtype.ext (e.map_twist x.val)
  map_bracket' x y := Subtype.ext (e.map_bracket x.val y.val)

end Hom

end HomLieSubalgebra

namespace HomLieHom

variable {R : Type u} {L : Type v} {L₂ : Type w} [CommRing R]
variable [AddCommGroup L] [Module R L] [AddCommGroup L₂] [Module R L₂]
variable {H : HomLieAlgebra R L} {H₂ : HomLieAlgebra R L₂}

/-- The image (range) of a Hom-Lie morphism as a Hom-Lie subalgebra of the codomain. -/
def range (f : HomLieHom H H₂) : HomLieSubalgebra H₂ :=
  (⊤ : HomLieSubalgebra H).map f

/-- Membership in `f.range`. -/
@[simp]
theorem mem_range (f : HomLieHom H H₂) {y : L₂} : y ∈ range f ↔ ∃ x : L, f x = y := by
  simp [range]

/-- Underlying submodule of `f.range`. -/
@[simp]
theorem range_toSubmodule (f : HomLieHom H H₂) :
    (range f).toSubmodule = LinearMap.range f.toLinearMap := by
  rw [range, HomLieSubalgebra.map_toSubmodule, HomLieSubalgebra.top_toSubmodule,
    LinearMap.range_eq_map]

/-- If `f` is surjective, then `f.range = ⊤`. -/
theorem range_eq_top_of_surjective (f : HomLieHom H H₂) (hf : Function.Surjective f) :
    range f = ⊤ := by
  ext y; simp [hf y]

end HomLieHom

/-! ### 2. Hom-Lie Ideals and Kernels -/

/-- A *Hom-Lie ideal* of a Hom-Lie `R`-algebra `H = (L, [·, ·], α)` is an `R`-submodule of `L`
closed under `α` and under brackets with arbitrary ambient elements of `L`. -/
structure HomLieIdeal {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]
    (H : HomLieAlgebra R L) extends Submodule R L where
  /-- Closure under the twisting endomorphism `α`. -/
  twist_mem' : ∀ {x : L}, x ∈ carrier → H.twist x ∈ carrier
  /-- Closure under bracketing with arbitrary elements of `L`. -/
  bracket_mem_left' : ∀ {x y : L}, x ∈ carrier → H.bracket x y ∈ carrier

namespace HomLieIdeal

section Basic

variable {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]
variable {H : HomLieAlgebra R L}

/-- `SetLike` instance on `HomLieIdeal H`. -/
instance instSetLike : SetLike (HomLieIdeal H) L where
  coe I := I.carrier
  coe_injective I₁ I₂ h := by
    rcases I₁ with ⟨⟨⟩⟩; rcases I₂ with ⟨⟨⟩⟩
    congr
    exact SetLike.coe_injective h

/-- Coercion from a Hom-Lie ideal to its underlying `R`-submodule. -/
instance (priority := mid) instCoeOutSubmodule : CoeOut (HomLieIdeal H) (Submodule R L) :=
  ⟨HomLieIdeal.toSubmodule⟩

/-- View a Hom-Lie ideal as a Hom-Lie subalgebra. -/
@[coe]
def toHomLieSubalgebra (I : HomLieIdeal H) : HomLieSubalgebra H where
  toSubmodule := I.toSubmodule
  twist_mem' := I.twist_mem'
  bracket_mem' hx _ := I.bracket_mem_left' hx

/-- Coercion from a Hom-Lie ideal to a Hom-Lie subalgebra. -/
instance (priority := mid) instCoeOutSubalgebra : CoeOut (HomLieIdeal H) (HomLieSubalgebra H) :=
  ⟨toHomLieSubalgebra⟩

/-- `PartialOrder` instance on `HomLieIdeal H`. -/
instance instPartialOrder : PartialOrder (HomLieIdeal H) :=
  .ofSetLike (HomLieIdeal H)

/-- `AddSubgroupClass` instance on `HomLieIdeal H`. -/
instance instAddSubgroupClass : AddSubgroupClass (HomLieIdeal H) L where
  add_mem := Submodule.add_mem _
  zero_mem I := I.zero_mem'
  neg_mem {I} _ hx := show -_ ∈ I.toSubmodule from neg_mem hx

/-- `SMulMemClass` instance on `HomLieIdeal H`. -/
instance instSMulMemClass : SMulMemClass (HomLieIdeal H) R L where
  smul_mem {I} := SMulMemClass.smul_mem (s := I.toSubmodule)

/-- Membership in `I.toSubmodule` agrees with membership in `I`. -/
@[simp]
theorem mem_toSubmodule (I : HomLieIdeal H) {x : L} : x ∈ I.toSubmodule ↔ x ∈ I := Iff.rfl

/-- Membership in `I.toHomLieSubalgebra` agrees with membership in `I`. -/
@[simp]
theorem mem_toHomLieSubalgebra (I : HomLieIdeal H) {x : L} :
    x ∈ I.toHomLieSubalgebra ↔ x ∈ I := Iff.rfl

/-- Underlying submodule of `I.toHomLieSubalgebra`. -/
@[simp]
theorem toHomLieSubalgebra_toSubmodule (I : HomLieIdeal H) :
    I.toHomLieSubalgebra.toSubmodule = I.toSubmodule := rfl

/-- Extensionality for Hom-Lie ideals. -/
@[ext]
theorem ext {I₁ I₂ : HomLieIdeal H} (h : ∀ x : L, x ∈ I₁ ↔ x ∈ I₂) : I₁ = I₂ :=
  SetLike.ext h

/-- Injectivity of `toSubmodule` on `HomLieIdeal H`. -/
theorem toSubmodule_injective :
    Function.Injective (toSubmodule : HomLieIdeal H → Submodule R L) :=
  fun _ _ h ↦ by ext x; rw [← mem_toSubmodule, ← mem_toSubmodule, h]

/-- `toSubmodule` equality characterizes Hom-Lie ideal equality. -/
@[simp]
theorem toSubmodule_inj {I₁ I₂ : HomLieIdeal H} :
    I₁.toSubmodule = I₂.toSubmodule ↔ I₁ = I₂ :=
  toSubmodule_injective.eq_iff

/-- Ordering on Hom-Lie ideals agrees with submodule inclusion. -/
@[simp]
theorem toSubmodule_le_toSubmodule {I₁ I₂ : HomLieIdeal H} :
    I₁.toSubmodule ≤ I₂.toSubmodule ↔ I₁ ≤ I₂ := Iff.rfl

/-- Closure of a Hom-Lie ideal under `H.twist`. -/
theorem twist_mem (I : HomLieIdeal H) {x : L} (hx : x ∈ I) : H.twist x ∈ I :=
  I.twist_mem' hx

/-- Left ideal closure: if `x ∈ I`, then `[x, y] ∈ I`. -/
theorem bracket_mem_left (I : HomLieIdeal H) {x y : L} (hx : x ∈ I) : H.bracket x y ∈ I :=
  I.bracket_mem_left' hx

/-- Right ideal closure (from skew-symmetry): if `y ∈ I`, then `[x, y] ∈ I`. -/
theorem bracket_mem_right (I : HomLieIdeal H) {x y : L} (hy : y ∈ I) : H.bracket x y ∈ I := by
  rw [H.bracket_skew x y]
  exact neg_mem (I.bracket_mem_left hy)

/-- Induced Hom-Lie algebra structure on a Hom-Lie ideal `I`. -/
def toHomLieAlgebra (I : HomLieIdeal H) : HomLieAlgebra R ↥I :=
  I.toHomLieSubalgebra.toHomLieAlgebra

/-- Every Hom-Lie ideal of a multiplicative Hom-Lie algebra is multiplicative. -/
instance instIsMultiplicative (I : HomLieIdeal H) [H.IsMultiplicative] :
    I.toHomLieAlgebra.IsMultiplicative :=
  HomLieSubalgebra.instIsMultiplicative I.toHomLieSubalgebra

/-- Every Hom-Lie ideal of an abelian Hom-Lie algebra is abelian. -/
instance instIsAbelian (I : HomLieIdeal H) [H.IsAbelian] :
    I.toHomLieAlgebra.IsAbelian :=
  HomLieSubalgebra.instIsAbelian I.toHomLieSubalgebra

/-- Bottom Hom-Lie ideal `{0}`. -/
instance instBot : Bot (HomLieIdeal H) where
  bot :=
    { toSubmodule := ⊥
      twist_mem' := fun hx ↦ by
        rw [(Submodule.mem_bot R).mp hx, map_zero]; exact Submodule.zero_mem _
      bracket_mem_left' := fun hx ↦ by
        rw [(Submodule.mem_bot R).mp hx, H.bracket_zero_left]; exact Submodule.zero_mem _ }

/-- Zero element `⊥` of `HomLieIdeal H`. -/
instance instZero : Zero (HomLieIdeal H) := ⟨⊥⟩

/-- `HomLieIdeal H` is inhabited by `⊥`. -/
instance instInhabited : Inhabited (HomLieIdeal H) := ⟨⊥⟩

/-- Top Hom-Lie ideal `L`. -/
instance instTop : Top (HomLieIdeal H) where
  top :=
    { toSubmodule := ⊤
      twist_mem' := fun _ ↦ Set.mem_univ _
      bracket_mem_left' := fun _ ↦ Set.mem_univ _ }

/-- Binary infimum `I ⊓ J` of Hom-Lie ideals. -/
instance instMin : Min (HomLieIdeal H) where
  min I J :=
    { toSubmodule := I.toSubmodule ⊓ J.toSubmodule
      twist_mem' := fun hx ↦ ⟨I.twist_mem hx.1, J.twist_mem hx.2⟩
      bracket_mem_left' := fun hx ↦ ⟨I.bracket_mem_left hx.1, J.bracket_mem_left hx.2⟩ }

/-- Binary supremum `I ⊔ J` of Hom-Lie ideals. -/
instance instMax : Max (HomLieIdeal H) where
  max I J :=
    { toSubmodule := I.toSubmodule ⊔ J.toSubmodule
      twist_mem' := fun {x} hx ↦ by
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
        rw [map_add]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (I.twist_mem ha))
          (Submodule.mem_sup_right (J.twist_mem hb))
      bracket_mem_left' := fun {x y} hx ↦ by
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
        rw [H.bracket_add_left]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (I.bracket_mem_left ha))
          (Submodule.mem_sup_right (J.bracket_mem_left hb)) }

/-- Arbitrary infimum `sInf S` of Hom-Lie ideals. -/
instance instInfSet : InfSet (HomLieIdeal H) where
  sInf S :=
    { toSubmodule := sInf (toSubmodule '' S)
      twist_mem' := fun {x} hx ↦ by
        simp only [Submodule.mem_carrier, Submodule.coe_sInf, Set.mem_iInter,
          Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hx ⊢
        exact fun I hI ↦ I.twist_mem (hx I hI)
      bracket_mem_left' := fun {x y} hx ↦ by
        simp only [Submodule.mem_carrier, Submodule.coe_sInf, Set.mem_iInter,
          Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hx ⊢
        exact fun I hI ↦ I.bracket_mem_left (hx I hI) }

/-- Arbitrary supremum `sSup S` of Hom-Lie ideals. -/
instance instSupSet : SupSet (HomLieIdeal H) where
  sSup S :=
    let aux : ∀ {x : L}, x ∈ sSup (toSubmodule '' S) → ∀ (f : L → L),
        f 0 = 0 → (∀ a b, f (a + b) = f a + f b) → (∀ I ∈ S, ∀ a ∈ I, f a ∈ I) →
        f x ∈ sSup (toSubmodule '' S) := by
      intro x hx f hf0 hfadd hmem
      obtain ⟨s, hs, hxs⟩ := Submodule.mem_sSup_iff_exists_finset.mp hx
      have hsub : ∀ t : Finset (Submodule R L), ↑t ⊆ toSubmodule '' S →
          ∀ y ∈ ⨆ q ∈ t, q, f y ∈ sSup (toSubmodule '' S) := by
        intro t
        induction t using Finset.induction_on with
        | empty =>
          intro _ y hy
          have hy0 : y = 0 := by simpa using hy
          rw [hy0, hf0]
          exact Submodule.zero_mem _
        | insert q t _ ih =>
          intro ht y hy
          rw [Finset.iSup_insert] at hy
          obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
          rw [hfadd]
          refine Submodule.add_mem _ ?_ (ih (fun p hp ↦ ht (Finset.mem_insert_of_mem hp)) b hb)
          obtain ⟨I, hI, rfl⟩ : ∃ I ∈ S, I.toSubmodule = q := ht (Finset.mem_insert_self q t)
          exact (le_sSup (Set.mem_image_of_mem toSubmodule hI) : I.toSubmodule ≤ _)
            (hmem I hI a ha)
      exact hsub s hs x hxs
    { toSubmodule := sSup (toSubmodule '' S)
      twist_mem' := fun {_} hx ↦
        aux hx H.twist (map_zero H.twist) (map_add H.twist) fun I _ _ ha ↦ I.twist_mem ha
      bracket_mem_left' := fun {_ y} hx ↦
        aux hx (fun a ↦ H.bracket a y) (H.bracket_zero_left y)
          (fun a b ↦ H.bracket_add_left a b y) fun I _ _ ha ↦ I.bracket_mem_left ha }

/-- Underlying submodule of `⊥ : HomLieIdeal H`. -/
@[simp]
theorem bot_toSubmodule : (⊥ : HomLieIdeal H).toSubmodule = ⊥ := rfl

/-- Membership in `⊥ : HomLieIdeal H`. -/
@[simp]
theorem mem_bot {x : L} : x ∈ (⊥ : HomLieIdeal H) ↔ x = 0 := Submodule.mem_bot R

/-- Underlying submodule of `⊤ : HomLieIdeal H`. -/
@[simp]
theorem top_toSubmodule : (⊤ : HomLieIdeal H).toSubmodule = ⊤ := rfl

/-- Every element belongs to `⊤ : HomLieIdeal H`. -/
@[simp]
theorem mem_top (x : L) : x ∈ (⊤ : HomLieIdeal H) := trivial

/-- Underlying submodule of `I ⊓ J`. -/
@[simp]
theorem inf_toSubmodule (I J : HomLieIdeal H) :
    (I ⊓ J).toSubmodule = I.toSubmodule ⊓ J.toSubmodule := rfl

/-- Membership in `I ⊓ J`. -/
@[simp]
theorem mem_inf {I J : HomLieIdeal H} {x : L} : x ∈ I ⊓ J ↔ x ∈ I ∧ x ∈ J := Iff.rfl

/-- Underlying submodule of `I ⊔ J`. -/
@[simp]
theorem sup_toSubmodule (I J : HomLieIdeal H) :
    (I ⊔ J).toSubmodule = I.toSubmodule ⊔ J.toSubmodule := rfl

/-- Membership in `I ⊔ J`. -/
theorem mem_sup {I J : HomLieIdeal H} {x : L} :
    x ∈ I ⊔ J ↔ ∃ y ∈ I, ∃ z ∈ J, y + z = x := Submodule.mem_sup

/-- Underlying submodule of `sInf S`. -/
@[simp]
theorem sInf_toSubmodule (S : Set (HomLieIdeal H)) :
    (sInf S).toSubmodule = sInf (toSubmodule '' S) := rfl

/-- Underlying submodule of `sSup S`. -/
@[simp]
theorem sSup_toSubmodule (S : Set (HomLieIdeal H)) :
    (sSup S).toSubmodule = sSup (toSubmodule '' S) := rfl

/-- Full complete lattice instance on `HomLieIdeal H`. -/
instance instCompleteLattice : CompleteLattice (HomLieIdeal H) :=
  toSubmodule_injective.completeLattice toSubmodule .rfl .rfl sup_toSubmodule inf_toSubmodule
    (fun S ↦ by rw [sSup_toSubmodule, sSup_image])
    (fun S ↦ by rw [sInf_toSubmodule, sInf_image]) rfl rfl

/-- Canonical inclusion morphism `I → H` of a Hom-Lie ideal. -/
def incl (I : HomLieIdeal H) : HomLieHom I.toHomLieAlgebra H :=
  I.toHomLieSubalgebra.incl

/-- Evaluation of `HomLieIdeal.incl`. -/
@[simp, grind =]
theorem incl_apply (I : HomLieIdeal H) (x : I) : I.incl x = x := rfl

/-- Injectivity of `I.incl`. -/
theorem incl_injective (I : HomLieIdeal H) : Function.Injective I.incl :=
  Subtype.coe_injective

variable (H) in
/-- Smallest Hom-Lie ideal of `H` containing a subset `s : Set L`. -/
def idealSpan (s : Set L) : HomLieIdeal H := sInf {I : HomLieIdeal H | s ⊆ I}

/-- A subset `s` is contained in `idealSpan H s`. -/
theorem subset_idealSpan {s : Set L} : s ⊆ idealSpan H s := fun _ hx ↦ by
  rw [idealSpan, SetLike.mem_coe, ← mem_toSubmodule, sInf_toSubmodule, Submodule.mem_sInf]
  rintro _ ⟨I, hI, rfl⟩
  exact hI hx

/-- `idealSpan H s ≤ I` if and only if `s ⊆ I`. -/
theorem idealSpan_le {s : Set L} {I : HomLieIdeal H} : idealSpan H s ≤ I ↔ s ⊆ I :=
  ⟨fun h ↦ Set.Subset.trans subset_idealSpan h,
    fun h ↦ sInf_le (s := {J : HomLieIdeal H | s ⊆ J}) h⟩

end Basic

section Hom

variable {R : Type u} {L : Type v} {L₂ : Type w} [CommRing R]
variable [AddCommGroup L] [Module R L] [AddCommGroup L₂] [Module R L₂]
variable {H : HomLieAlgebra R L} {H₂ : HomLieAlgebra R L₂}

/-- Preimage of a Hom-Lie ideal under a `HomLieHom`. -/
def comap (f : HomLieHom H H₂) (J : HomLieIdeal H₂) : HomLieIdeal H where
  toSubmodule := J.toSubmodule.comap f.toLinearMap
  twist_mem' {x} hx := by
    change f (H.twist x) ∈ J
    rw [f.map_twist]
    exact J.twist_mem hx
  bracket_mem_left' {x y} hx := by
    change f (H.bracket x y) ∈ J
    rw [f.map_bracket]
    exact J.bracket_mem_left hx

/-- Membership in `J.comap f`. -/
@[simp]
theorem mem_comap (f : HomLieHom H H₂) (J : HomLieIdeal H₂) {x : L} :
    x ∈ J.comap f ↔ f x ∈ J := Iff.rfl

/-- Underlying submodule of `J.comap f`. -/
@[simp]
theorem comap_toSubmodule (f : HomLieHom H H₂) (J : HomLieIdeal H₂) :
    (J.comap f).toSubmodule = J.toSubmodule.comap f.toLinearMap := rfl

/-- Pushforward ideal generated by the image of `I` under `f : HomLieHom H H₂`. -/
def map (f : HomLieHom H H₂) (I : HomLieIdeal H) : HomLieIdeal H₂ :=
  idealSpan H₂ (f '' I)

/-- Galois connection between `HomLieIdeal.map f` and `HomLieIdeal.comap f`. -/
theorem map_le_iff_le_comap {f : HomLieHom H H₂} {I : HomLieIdeal H} {J : HomLieIdeal H₂} :
    I.map f ≤ J ↔ I ≤ J.comap f := by
  rw [map, idealSpan_le, Set.image_subset_iff]
  rfl

/-- Every element `f x` with `x ∈ I` lies in `I.map f`. -/
theorem mem_map (f : HomLieHom H H₂) {I : HomLieIdeal H} {x : L} (hx : x ∈ I) :
    f x ∈ I.map f :=
  subset_idealSpan ⟨x, hx, rfl⟩

/-- When `f` is surjective, the underlying submodule of `I.map f` is `I.toSubmodule.map f`. -/
theorem map_toSubmodule_of_surjective {f : HomLieHom H H₂} (hf : Function.Surjective f)
    (I : HomLieIdeal H) : (I.map f).toSubmodule = I.toSubmodule.map f.toLinearMap := by
  let J : HomLieIdeal H₂ :=
    { toSubmodule := I.toSubmodule.map f.toLinearMap
      twist_mem' := fun {x} hx ↦ by
        obtain ⟨x', hx', rfl⟩ := hx
        exact ⟨H.twist x', I.twist_mem hx', f.map_twist x'⟩
      bracket_mem_left' := fun {x y} hx ↦ by
        obtain ⟨x', hx', rfl⟩ := hx
        obtain ⟨y', rfl⟩ := hf y
        exact ⟨H.bracket x' y', I.bracket_mem_left hx', f.map_bracket x' y'⟩ }
  refine le_antisymm (idealSpan_le (I := J) |>.mpr fun _ ⟨x, hx, hfx⟩ ↦ ⟨x, hx, hfx⟩) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact mem_map f hx

/-- Membership in `I.map f` when `f` is surjective. -/
theorem mem_map_of_surjective {f : HomLieHom H H₂} (hf : Function.Surjective f)
    {I : HomLieIdeal H} {y : L₂} : y ∈ I.map f ↔ ∃ x ∈ I, f x = y := by
  rw [← mem_toSubmodule, map_toSubmodule_of_surjective hf I, Submodule.mem_map]
  rfl

end Hom

section Prod

variable {R : Type u} {L₁ : Type v} {L₂ : Type w} [CommRing R]
variable [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
variable {H₁ : HomLieAlgebra R L₁} {H₂ : HomLieAlgebra R L₂}

/-- Product `I₁ × I₂` of two Hom-Lie ideals as a Hom-Lie ideal of `H₁.prod H₂`. -/
def prod (I₁ : HomLieIdeal H₁) (I₂ : HomLieIdeal H₂) : HomLieIdeal (H₁.prod H₂) where
  carrier := {x : L₁ × L₂ | x.1 ∈ I₁ ∧ x.2 ∈ I₂}
  zero_mem' := ⟨zero_mem I₁, zero_mem I₂⟩
  add_mem' hx hy := ⟨add_mem hx.1 hy.1, add_mem hx.2 hy.2⟩
  smul_mem' r _ hx := ⟨Submodule.smul_mem _ r hx.1, Submodule.smul_mem _ r hx.2⟩
  twist_mem' hx := ⟨I₁.twist_mem hx.1, I₂.twist_mem hx.2⟩
  bracket_mem_left' hx := ⟨I₁.bracket_mem_left hx.1, I₂.bracket_mem_left hx.2⟩

/-- Membership in `I₁.prod I₂`. -/
@[simp, grind =]
theorem mem_prod {I₁ : HomLieIdeal H₁} {I₂ : HomLieIdeal H₂} {x : L₁ × L₂} :
    x ∈ I₁.prod I₂ ↔ x.1 ∈ I₁ ∧ x.2 ∈ I₂ := Iff.rfl

/-- Canonical Hom-Lie equivalence between `H₁` and
`(⊤ : HomLieIdeal H₁).prod (⊥ : HomLieIdeal H₂)`. -/
def leftProdBotEquiv (H₁ : HomLieAlgebra R L₁) (H₂ : HomLieAlgebra R L₂) :
    HomLieEquiv H₁ ((⊤ : HomLieIdeal H₁).prod (⊥ : HomLieIdeal H₂)).toHomLieAlgebra where
  toLinearEquiv :=
    { toFun := fun x ↦ ⟨(x, 0), ⟨trivial, rfl⟩⟩
      invFun := fun y ↦ y.val.1
      left_inv := fun _ ↦ rfl
      right_inv := fun y ↦ Subtype.ext (Prod.ext rfl (mem_bot.mp y.property.2).symm)
      map_add' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (add_zero 0).symm)
      map_smul' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (smul_zero _).symm) }
  map_twist' _ := Subtype.ext (Prod.ext rfl (map_zero H₂.twist).symm)
  map_bracket' _ _ := Subtype.ext (Prod.ext rfl (H₂.bracket_zero_left 0).symm)

/-- Evaluation of `leftProdBotEquiv`. -/
@[simp, grind =]
theorem leftProdBotEquiv_apply (H₁ : HomLieAlgebra R L₁) (H₂ : HomLieAlgebra R L₂) (x : L₁) :
    ((leftProdBotEquiv H₁ H₂ x : ((⊤ : HomLieIdeal H₁).prod (⊥ : HomLieIdeal H₂))) : L₁ × L₂) =
      (x, 0) := rfl

end Prod

end HomLieIdeal

namespace HomLieHom

variable {R : Type u} {L : Type v} {L₂ : Type w} [CommRing R]
variable [AddCommGroup L] [Module R L] [AddCommGroup L₂] [Module R L₂]
variable {H : HomLieAlgebra R L} {H₂ : HomLieAlgebra R L₂}

/-- The kernel of a Hom-Lie morphism as a Hom-Lie ideal of the domain. -/
def ker (f : HomLieHom H H₂) : HomLieIdeal H := HomLieIdeal.comap f ⊥

/-- Underlying submodule of `f.ker`. -/
@[simp]
theorem ker_toSubmodule (f : HomLieHom H H₂) :
    (ker f).toSubmodule = LinearMap.ker f.toLinearMap := by
  simp [ker]

/-- Membership in `f.ker`. -/
@[simp, grind =]
theorem mem_ker (f : HomLieHom H H₂) {x : L} : x ∈ ker f ↔ f x = 0 := by
  rw [← HomLieIdeal.mem_toSubmodule, ker_toSubmodule, LinearMap.mem_ker]
  rfl

/-- `f.ker = ⊥` if and only if `f` is injective. -/
theorem ker_eq_bot (f : HomLieHom H H₂) : ker f = ⊥ ↔ Function.Injective f := by
  rw [← HomLieIdeal.toSubmodule_inj, ker_toSubmodule, HomLieIdeal.bot_toSubmodule,
    LinearMap.ker_eq_bot]
  rfl

end HomLieHom

/-! ### 3. Bracket Submodules and the Bracket of Two Ideals -/

namespace HomLieAlgebra

section BracketSubmodule

variable {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]

/-- The `R`-submodule `[U, V]` spanned by all brackets `H.bracket u v` with `u ∈ U` and
`v ∈ V`. -/
def bracketSubmodule (H : HomLieAlgebra R L) (U V : Submodule R L) : Submodule R L :=
  Submodule.span R {w : L | ∃ u ∈ U, ∃ v ∈ V, H.bracket u v = w}

/-- Definitional span expression for `H.bracketSubmodule U V`. -/
theorem bracketSubmodule_def (H : HomLieAlgebra R L) (U V : Submodule R L) :
    bracketSubmodule H U V = Submodule.span R {w : L | ∃ u ∈ U, ∃ v ∈ V, H.bracket u v = w} :=
  rfl

/-- Every bracket `H.bracket u v` with `u ∈ U` and `v ∈ V` lies in `H.bracketSubmodule U V`. -/
theorem bracket_mem_bracketSubmodule (H : HomLieAlgebra R L) {U V : Submodule R L}
    {u v : L} (hu : u ∈ U) (hv : v ∈ V) : H.bracket u v ∈ bracketSubmodule H U V :=
  Submodule.subset_span ⟨u, hu, v, hv, rfl⟩

/-- `H.bracketSubmodule U V ≤ W` iff `H.bracket u v ∈ W` for all `u ∈ U` and `v ∈ V`. -/
theorem bracketSubmodule_le_iff (H : HomLieAlgebra R L) {U V W : Submodule R L} :
    bracketSubmodule H U V ≤ W ↔ ∀ u ∈ U, ∀ v ∈ V, H.bracket u v ∈ W := by
  rw [bracketSubmodule_def, Submodule.span_le]
  exact ⟨fun h u hu v hv ↦ h ⟨u, hu, v, hv, rfl⟩,
    fun h _ ⟨u, hu, v, hv, hw⟩ ↦ hw ▸ h u hu v hv⟩

/-- Monotonicity of `bracketSubmodule` in both arguments. -/
theorem bracketSubmodule_mono (H : HomLieAlgebra R L) {U₁ U₂ V₁ V₂ : Submodule R L}
    (hU : U₁ ≤ U₂) (hV : V₁ ≤ V₂) :
    bracketSubmodule H U₁ V₁ ≤ bracketSubmodule H U₂ V₂ :=
  (bracketSubmodule_le_iff H).mpr fun _ hu _ hv ↦
    bracket_mem_bracketSubmodule H (hU hu) (hV hv)

/-- Symmetry `[U, V] = [V, U]` from skew-symmetry of the Hom-Lie bracket. -/
theorem bracketSubmodule_comm (H : HomLieAlgebra R L) (U V : Submodule R L) :
    bracketSubmodule H U V = bracketSubmodule H V U := by
  refine le_antisymm ?_ ?_ <;> rw [bracketSubmodule_le_iff H]
  · intro u hu v hv
    rw [H.bracket_skew]
    exact neg_mem (bracket_mem_bracketSubmodule H hv hu)
  · intro v hv u hu
    rw [H.bracket_skew]
    exact neg_mem (bracket_mem_bracketSubmodule H hu hv)

/-- `[⊥, V] = ⊥`. -/
@[simp]
theorem bracketSubmodule_bot_left (H : HomLieAlgebra R L) (V : Submodule R L) :
    bracketSubmodule H ⊥ V = ⊥ :=
  eq_bot_iff.mpr <| (bracketSubmodule_le_iff H).mpr fun _ hu _ _ ↦ by
    rw [(Submodule.mem_bot R).mp hu, H.bracket_zero_left]
    exact Submodule.zero_mem _

/-- `[U, ⊥] = ⊥`. -/
@[simp]
theorem bracketSubmodule_bot_right (H : HomLieAlgebra R L) (U : Submodule R L) :
    bracketSubmodule H U ⊥ = ⊥ := by
  rw [bracketSubmodule_comm, bracketSubmodule_bot_left]

/-- `bracketSubmodule` distributes over `⊔` in the first argument. -/
theorem bracketSubmodule_sup_left (H : HomLieAlgebra R L) (U₁ U₂ V : Submodule R L) :
    bracketSubmodule H (U₁ ⊔ U₂) V = bracketSubmodule H U₁ V ⊔ bracketSubmodule H U₂ V := by
  refine le_antisymm ((bracketSubmodule_le_iff H).mpr fun u hu v hv ↦ ?_)
    (sup_le (bracketSubmodule_mono H le_sup_left le_rfl)
      (bracketSubmodule_mono H le_sup_right le_rfl))
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hu
  rw [H.bracket_add_left]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (bracket_mem_bracketSubmodule H hu₁ hv))
    (Submodule.mem_sup_right (bracket_mem_bracketSubmodule H hu₂ hv))

/-- `bracketSubmodule` distributes over `⊔` in the second argument. -/
theorem bracketSubmodule_sup_right (H : HomLieAlgebra R L) (U V₁ V₂ : Submodule R L) :
    bracketSubmodule H U (V₁ ⊔ V₂) = bracketSubmodule H U V₁ ⊔ bracketSubmodule H U V₂ := by
  rw [bracketSubmodule_comm, bracketSubmodule_sup_left,
    bracketSubmodule_comm H V₁ U, bracketSubmodule_comm H V₂ U]

/-- Forward image of `bracketSubmodule` under a Hom-Lie morphism. -/
theorem map_bracketSubmodule {L₂ : Type w} [AddCommGroup L₂] [Module R L₂]
    {H : HomLieAlgebra R L} {H₂ : HomLieAlgebra R L₂}
    (f : HomLieHom H H₂) (U V : Submodule R L) :
    (bracketSubmodule H U V).map f.toLinearMap =
      bracketSubmodule H₂ (U.map f.toLinearMap) (V.map f.toLinearMap) := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.map_le_iff_le_comap, bracketSubmodule_le_iff H]
    intro u hu v hv
    rw [Submodule.mem_comap, HomLieHom.coe_toLinearMap, f.map_bracket]
    exact bracket_mem_bracketSubmodule H₂ (Submodule.mem_map_of_mem hu)
      (Submodule.mem_map_of_mem hv)
  · rw [bracketSubmodule_le_iff H₂]
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    change H₂.bracket (f u) (f v) ∈ _
    rw [← f.map_bracket]
    exact Submodule.mem_map_of_mem (bracket_mem_bracketSubmodule H hu hv)

/-- Stability of `bracketSubmodule U V` under `H.twist` when `H` is multiplicative and `U, V` are
`H.twist`-invariant. -/
theorem bracketSubmodule_twist_le (H : HomLieAlgebra R L) [H.IsMultiplicative]
    {U V : Submodule R L} (hU : U.map H.twist ≤ U) (hV : V.map H.twist ≤ V) :
    (bracketSubmodule H U V).map H.twist ≤ bracketSubmodule H U V := by
  rw [Submodule.map_le_iff_le_comap, bracketSubmodule_le_iff H]
  intro u hu v hv
  change H.twist (H.bracket u v) ∈ bracketSubmodule H U V
  rw [PaperLib.HomLieAlgebra.IsMultiplicative.map_bracket]
  exact bracket_mem_bracketSubmodule H (hU (Submodule.mem_map_of_mem hu))
    (hV (Submodule.mem_map_of_mem hv))

/-- Bracket of product submodules in `H₁.prod H₂`. -/
theorem bracketSubmodule_prod {L₁ : Type v} {L₂ : Type w} [AddCommGroup L₁] [Module R L₁]
    [AddCommGroup L₂] [Module R L₂] (H₁ : HomLieAlgebra R L₁) (H₂ : HomLieAlgebra R L₂)
    (U₁ V₁ : Submodule R L₁) (U₂ V₂ : Submodule R L₂) :
    bracketSubmodule (H₁.prod H₂) (U₁.prod U₂) (V₁.prod V₂) =
      (bracketSubmodule H₁ U₁ V₁).prod (bracketSubmodule H₂ U₂ V₂) := by
  refine le_antisymm ?_ ?_
  · rw [bracketSubmodule_le_iff]
    intro u hu v hv
    exact ⟨bracket_mem_bracketSubmodule H₁ hu.1 hv.1,
      bracket_mem_bracketSubmodule H₂ hu.2 hv.2⟩
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    dsimp only at hx hy
    rw [show (x, y) = (x, (0 : L₂)) + ((0 : L₁), y) from by ext <;> simp]
    refine Submodule.add_mem _ ?_ ?_
    · rw [bracketSubmodule_def] at hx ⊢
      induction hx using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨u, hu, v, hv, rfl⟩ := h
        exact Submodule.subset_span ⟨(u, 0), ⟨hu, zero_mem _⟩, (v, 0), ⟨hv, zero_mem _⟩,
          by ext <;> simp⟩
      | zero => exact Submodule.zero_mem _
      | add a b _ _ ha hb =>
        simpa only [Prod.mk_add_mk, add_zero] using Submodule.add_mem _ ha hb
      | smul r a _ ha =>
        simpa only [Prod.smul_mk, smul_zero] using Submodule.smul_mem _ r ha
    · rw [bracketSubmodule_def] at hy ⊢
      induction hy using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨u, hu, v, hv, rfl⟩ := h
        exact Submodule.subset_span ⟨(0, u), ⟨zero_mem _, hu⟩, (0, v), ⟨zero_mem _, hv⟩,
          by ext <;> simp⟩
      | zero => exact Submodule.zero_mem _
      | add a b _ _ ha hb =>
        simpa only [Prod.mk_add_mk, add_zero] using Submodule.add_mem _ ha hb
      | smul r a _ ha =>
        simpa only [Prod.smul_mk, smul_zero] using Submodule.smul_mem _ r ha

end BracketSubmodule

section IdealBracketTheorem

variable {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]

/-- For Hom-Lie ideals `I, J` of a multiplicative Hom-Lie algebra `H`, `[I, J] ≤ I ⊓ J` as
submodules. -/
theorem bracketSubmodule_ideal_le_inf (H : HomLieAlgebra R L) (I J : HomLieIdeal H) :
    bracketSubmodule H I.toSubmodule J.toSubmodule ≤ I.toSubmodule ⊓ J.toSubmodule := by
  rw [bracketSubmodule_le_iff H]
  intro x hx y hy
  exact ⟨I.bracket_mem_left hx, J.bracket_mem_right hy⟩

/-- **Theorem (Bracket of two ideals, part (i))**: `[I, J]` is a Hom-Lie subalgebra of a
multiplicative Hom-Lie algebra `H`. -/
def bracketSubalgebra (H : HomLieAlgebra R L) [H.IsMultiplicative] (I J : HomLieIdeal H) :
    HomLieSubalgebra H where
  toSubmodule := bracketSubmodule H I.toSubmodule J.toSubmodule
  twist_mem' {x} hx := bracketSubmodule_twist_le H
    (Submodule.map_le_iff_le_comap.mpr fun _ ha ↦ I.twist_mem ha)
    (Submodule.map_le_iff_le_comap.mpr fun _ hb ↦ J.twist_mem hb)
    (Submodule.mem_map_of_mem hx)
  bracket_mem' {x y} hx hy := by
    have hinf := bracketSubmodule_ideal_le_inf H I J
    exact bracket_mem_bracketSubmodule H (hinf hx).1 (hinf hy).2

/-- Underlying submodule of `H.bracketSubalgebra I J`. -/
@[simp]
theorem bracketSubalgebra_toSubmodule (H : HomLieAlgebra R L) [H.IsMultiplicative]
    (I J : HomLieIdeal H) :
    (bracketSubalgebra H I J).toSubmodule = bracketSubmodule H I.toSubmodule J.toSubmodule :=
  rfl

/-- `[I, J] ≤ I.toHomLieSubalgebra ⊓ J.toHomLieSubalgebra`. -/
theorem bracketSubalgebra_le_inf (H : HomLieAlgebra R L) [H.IsMultiplicative]
    (I J : HomLieIdeal H) :
    bracketSubalgebra H I J ≤ I.toHomLieSubalgebra ⊓ J.toHomLieSubalgebra :=
  bracketSubmodule_ideal_le_inf H I J

/-- **Theorem (Bracket of two ideals, part (ii), left)**: `[I, J]` viewed as a Hom-Lie ideal of
`I`. -/
def bracketIdealLeft (H : HomLieAlgebra R L) [H.IsMultiplicative] (I J : HomLieIdeal H) :
    HomLieIdeal I.toHomLieAlgebra where
  toSubmodule := (bracketSubmodule H I.toSubmodule J.toSubmodule).comap I.toSubmodule.subtype
  twist_mem' {x} hx := by
    change H.twist x.val ∈ bracketSubmodule H I.toSubmodule J.toSubmodule
    exact (bracketSubalgebra H I J).twist_mem hx
  bracket_mem_left' {x y} hx := by
    change H.bracket x.val y.val ∈ bracketSubmodule H I.toSubmodule J.toSubmodule
    have hxJ : x.val ∈ J := (bracketSubmodule_ideal_le_inf H I J hx).2
    rw [bracketSubmodule_comm]
    exact bracket_mem_bracketSubmodule H hxJ y.property

/-- Underlying carrier membership in `H.bracketIdealLeft I J`. -/
@[simp]
theorem mem_bracketIdealLeft_iff (H : HomLieAlgebra R L) [H.IsMultiplicative]
    (I J : HomLieIdeal H) (x : I) :
    x ∈ bracketIdealLeft H I J ↔ (x : L) ∈ bracketSubmodule H I.toSubmodule J.toSubmodule :=
  Iff.rfl

/-- **Theorem (Bracket of two ideals, part (ii), right)**: `[I, J]` viewed as a Hom-Lie ideal of
`J`. -/
def bracketIdealRight (H : HomLieAlgebra R L) [H.IsMultiplicative] (I J : HomLieIdeal H) :
    HomLieIdeal J.toHomLieAlgebra where
  toSubmodule := (bracketSubmodule H I.toSubmodule J.toSubmodule).comap J.toSubmodule.subtype
  twist_mem' {x} hx := by
    change H.twist x.val ∈ bracketSubmodule H I.toSubmodule J.toSubmodule
    exact (bracketSubalgebra H I J).twist_mem hx
  bracket_mem_left' {x y} hx := by
    change H.bracket x.val y.val ∈ bracketSubmodule H I.toSubmodule J.toSubmodule
    have hxI : x.val ∈ I := (bracketSubmodule_ideal_le_inf H I J hx).1
    exact bracket_mem_bracketSubmodule H hxI y.property

/-- Underlying carrier membership in `H.bracketIdealRight I J`. -/
@[simp]
theorem mem_bracketIdealRight_iff (H : HomLieAlgebra R L) [H.IsMultiplicative]
    (I J : HomLieIdeal H) (x : J) :
    x ∈ bracketIdealRight H I J ↔ (x : L) ∈ bracketSubmodule H I.toSubmodule J.toSubmodule :=
  Iff.rfl

/-- **Theorem (Bracket of two ideals, part (iii))**: when `H.twist` is surjective, `[I, J]` is a
Hom-Lie ideal of the ambient multiplicative Hom-Lie algebra `H`. -/
def bracketIdeal (H : HomLieAlgebra R L) [H.IsMultiplicative]
    (hsurj : Function.Surjective H.twist) (I J : HomLieIdeal H) : HomLieIdeal H where
  toSubmodule := (bracketSubalgebra H I J).toSubmodule
  twist_mem' hx := (bracketSubalgebra H I J).twist_mem hx
  bracket_mem_left' {x y} hx := by
    obtain ⟨w, rfl⟩ := hsurj y
    change x ∈ bracketSubmodule H I.toSubmodule J.toSubmodule at hx
    change H.bracket x (H.twist w) ∈ bracketSubmodule H I.toSubmodule J.toSubmodule
    have hmap : ∀ u : L, u ∈ bracketSubmodule H I.toSubmodule J.toSubmodule →
        H.bracket u (H.twist w) ∈ bracketSubmodule H I.toSubmodule J.toSubmodule := by
      intro u hu
      rw [bracketSubmodule_def] at hu
      induction hu using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨a, ha, b, hb, rfl⟩ := h
        have hj := H.hom_jacobi w a b
        have heq : H.bracket (H.bracket a b) (H.twist w) =
            H.bracket (H.twist a) (H.bracket b w) + H.bracket (H.twist b) (H.bracket w a) := by
          rw [H.bracket_skew (H.bracket a b) (H.twist w)]
          exact add_eq_zero_iff_neg_eq.mp (by rw [← add_assoc]; exact hj)
        rw [heq]
        refine Submodule.add_mem _ ?_ ?_
        · exact bracket_mem_bracketSubmodule H (I.twist_mem ha) (J.bracket_mem_left hb)
        · rw [bracketSubmodule_comm]
          exact bracket_mem_bracketSubmodule H (J.twist_mem hb) (I.bracket_mem_right ha)
      | zero => simp
      | add a b _ _ ha hb =>
        rw [H.bracket_add_left]
        exact Submodule.add_mem _ ha hb
      | smul r a _ ha =>
        change H.bracket (r • a) (H.twist w) ∈ _
        simp only [LinearMap.map_smul, LinearMap.smul_apply]
        exact Submodule.smul_mem _ r ha
    exact hmap x hx

/-- Underlying submodule of `H.bracketIdeal hsurj I J`. -/
@[simp]
theorem bracketIdeal_toSubmodule (H : HomLieAlgebra R L) [H.IsMultiplicative]
    (hsurj : Function.Surjective H.twist) (I J : HomLieIdeal H) :
    (bracketIdeal H hsurj I J).toSubmodule = bracketSubmodule H I.toSubmodule J.toSubmodule :=
  rfl

end IdealBracketTheorem

end HomLieAlgebra

/-! ### 4. Bridges with Mathlib Lie Subalgebras and Ideals -/

section LieBridges

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- View a `LieSubalgebra R L` as a `HomLieSubalgebra (HomLieAlgebra.ofLieAlgebra R L)`. -/
def LieSubalgebra.toHomLieSubalgebra (K : LieSubalgebra R L) :
    HomLieSubalgebra (HomLieAlgebra.ofLieAlgebra R L) where
  toSubmodule := K.toSubmodule
  twist_mem' hx := hx
  bracket_mem' hx hy := K.lie_mem hx hy

/-- Membership in `K.toHomLieSubalgebra`. -/
@[simp]
theorem LieSubalgebra.mem_toHomLieSubalgebra (K : LieSubalgebra R L) {x : L} :
    x ∈ K.toHomLieSubalgebra ↔ x ∈ K := Iff.rfl

/-- View a `LieIdeal R L` as a `HomLieIdeal (HomLieAlgebra.ofLieAlgebra R L)`. -/
def LieIdeal.toHomLieIdeal (I : LieIdeal R L) :
    HomLieIdeal (HomLieAlgebra.ofLieAlgebra R L) where
  toSubmodule := I.toSubmodule
  twist_mem' hx := hx
  bracket_mem_left' {x y} hx := _root_.lie_mem_left R L I x y hx

/-- Membership in `I.toHomLieIdeal`. -/
@[simp]
theorem LieIdeal.mem_toHomLieIdeal (I : LieIdeal R L) {x : L} :
    x ∈ I.toHomLieIdeal ↔ x ∈ I := Iff.rfl

/-- View a `HomLieIdeal (HomLieAlgebra.ofLieAlgebra R L)` as a `LieIdeal R L`. -/
def HomLieIdeal.toLieIdeal (I : HomLieIdeal (HomLieAlgebra.ofLieAlgebra R L)) : LieIdeal R L where
  toSubmodule := I.toSubmodule
  lie_mem {x _} hy := I.bracket_mem_right (x := x) hy

/-- Membership in `I.toLieIdeal`. -/
@[simp]
theorem HomLieIdeal.mem_toLieIdeal (I : HomLieIdeal (HomLieAlgebra.ofLieAlgebra R L)) {x : L} :
    x ∈ I.toLieIdeal ↔ x ∈ I := Iff.rfl

end LieBridges
