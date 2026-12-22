module

public import PaperLib.Algebra.NonAssociative.FreeAnticommutative.Ideal
public import PaperLib.Algebra.NonAssoc.Novikov

/-!
# Ideal Calculus, Variety Quotients, and Isomorphism Theorems for `NonAssocIdeal`

Reusable subobject, ideal-multiplication, pushforward/pullback, Novikov variety inheritance,
isomorphism, and correspondence API extending `NonAssocAlgebra.Ideal` (re-exported via
`PaperLib.NonAssocIdeal`):

1. **Subobject and Novikov inheritance**: `PaperLib.NonAssocIdeal.toNonUnitalSubalgebra`,
   `PaperLib.NonAssocIdeal.subtype`, `PaperLib.NonAssocIdeal.inclusion`,
   `PaperLib.NonAssocIdeal.instLeftPreLieRing`, `PaperLib.NonAssocIdeal.instLeftPreLieAlgebra`,
   `PaperLib.NonAssocIdeal.instLeftNovikovRing`, `PaperLib.NonAssocIdeal.instLeftNovikovAlgebra`,
   `PaperLib.NonAssocIdeal.instRightPreLieRing`, `PaperLib.NonAssocIdeal.instRightPreLieAlgebra`,
   `PaperLib.NonAssocIdeal.instRightNovikovRing`, `PaperLib.NonAssocIdeal.instRightNovikovAlgebra`.
2. **Lattice, multiplication, and functoriality**: `PaperLib.NonAssocIdeal.mem_sup`,
   `PaperLib.NonAssocIdeal.mem_sSup_of_directed`, `PaperLib.NonAssocIdeal.eq_bot_iff`,
   `PaperLib.NonAssocIdeal.eq_top_iff`, `PaperLib.NonAssocIdeal.instIsModularLattice`,
   `PaperLib.NonAssocIdeal.instMul`, `PaperLib.NonAssocIdeal.mul_le`,
   `PaperLib.NonAssocIdeal.mul_sup`, `PaperLib.NonAssocIdeal.sup_mul`, `comap` lattice identities,
   `PaperLib.NonAssocIdeal.injective_iff_ker_eq_bot`, `PaperLib.NonAssocIdeal.map` pushforward
   calculus, and surjective correspondence identities.
3. **Quotient variety inheritance and isomorphism theorems**:
   `PaperLib.NonUnitalAlgEquiv.ofNonUnitalAlgHom`, inherited pre-Lie and Novikov structures on
   `A ⧸ I`, First/Second/Third Isomorphism Theorems
   (`PaperLib.NonAssocIdeal.quotientKerEquivOfSurjective`,
   `PaperLib.NonAssocIdeal.quotientKerEquivRange`,
   `PaperLib.NonAssocIdeal.quotientInfEquivSupQuotient`,
   `PaperLib.NonAssocIdeal.quotientComapEquivMap`,
   `PaperLib.NonAssocIdeal.quotientQuotientEquivQuotient`), lattice correspondence
   (`PaperLib.NonAssocIdeal.correspondenceOrderIsoOfSurjective`,
   `PaperLib.NonAssocIdeal.quotientOrderIsoIci`), and
   `PaperLib.NonUnitalAlgEquiv.mapNonAssocIdeal`.

## Main declarations

- `PaperLib.NonAssocIdeal.toNonUnitalSubalgebra`, `PaperLib.NonAssocIdeal.subtype`,
  `PaperLib.NonAssocIdeal.inclusion`, `PaperLib.NonAssocIdeal.instLeftPreLieRing`,
  `PaperLib.NonAssocIdeal.instLeftPreLieAlgebra`, `PaperLib.NonAssocIdeal.instLeftNovikovRing`,
  `PaperLib.NonAssocIdeal.instLeftNovikovAlgebra`.
- `PaperLib.NonAssocIdeal.instIsModularLattice`, `PaperLib.NonAssocIdeal.mem_sSup_of_directed`,
  `PaperLib.NonAssocIdeal.instMul`, `PaperLib.NonAssocIdeal.mul_le`,
  `PaperLib.NonAssocIdeal.mul_sup`, `PaperLib.NonAssocIdeal.sup_mul`.
- `PaperLib.NonAssocIdeal.map`, `PaperLib.NonAssocIdeal.map_comap_of_surjective`,
  `PaperLib.NonAssocIdeal.comap_map_of_surjective`,
  `PaperLib.NonAssocIdeal.comap_map_eq_self_of_ker_le`,
  `PaperLib.NonAssocIdeal.injective_iff_ker_eq_bot`.
- `PaperLib.NonUnitalAlgEquiv.ofNonUnitalAlgHom`,
  `PaperLib.NonAssocIdeal.Quotient.instLeftPreLieRing`,
  `PaperLib.NonAssocIdeal.Quotient.instLeftPreLieAlgebra`,
  `PaperLib.NonAssocIdeal.Quotient.instLeftNovikovRing`,
  `PaperLib.NonAssocIdeal.Quotient.instLeftNovikovAlgebra`,
  `PaperLib.NonAssocIdeal.quotEquivOfEq`, `PaperLib.NonAssocIdeal.quotientKerEquivOfSurjective`,
  `PaperLib.NonAssocIdeal.quotientKerEquivRange`,
  `PaperLib.NonAssocIdeal.quotientInfEquivSupQuotient`,
  `PaperLib.NonAssocIdeal.quotientComapEquivMap`,
  `PaperLib.NonAssocIdeal.quotientQuotientEquivQuotient`,
  `PaperLib.NonAssocIdeal.correspondenceOrderIsoOfSurjective`,
  `PaperLib.NonAssocIdeal.quotientOrderIsoIci`,
  `PaperLib.NonUnitalAlgEquiv.mapNonAssocIdeal`.

## References

* Alexander S. Panasenko, *The Kothe Radical in Novikov Algebras*, arXiv:2610.36903 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open scoped NonUnitalAlgEquiv

namespace PaperLib

namespace NonUnitalAlgEquiv

section Constructors

variable {R A B : Type*} [Monoid R] [NonUnitalNonAssocSemiring A] [DistribMulAction R A]
  [NonUnitalNonAssocSemiring B] [DistribMulAction R B]

/-- Construct a `NonUnitalAlgEquiv` from mutually inverse `NonUnitalAlgHom`s. -/
@[expose, simps -isSimp]
def ofNonUnitalAlgHom (hom : A →ₙₐ[R] B) (inv : B →ₙₐ[R] A)
    (hom_inv_id : inv.comp hom = .id R A) (inv_hom_id : hom.comp inv = .id R B) :
    A ≃ₙₐ[R] B where
  toFun := hom
  invFun := inv
  left_inv := DFunLike.congr_fun hom_inv_id
  right_inv := DFunLike.congr_fun inv_hom_id
  map_mul' := map_mul hom
  map_add' := map_add hom
  map_smul' := map_smul hom

@[simp, grind =]
theorem ofNonUnitalAlgHom_apply (hom : A →ₙₐ[R] B) (inv : B →ₙₐ[R] A)
    (h1 : inv.comp hom = .id R A) (h2 : hom.comp inv = .id R B) (a : A) :
    ofNonUnitalAlgHom hom inv h1 h2 a = hom a := rfl

@[simp, grind =]
theorem symm_ofNonUnitalAlgHom (hom : A →ₙₐ[R] B) (inv : B →ₙₐ[R] A)
    (h1 : inv.comp hom = .id R A) (h2 : hom.comp inv = .id R B) :
    (ofNonUnitalAlgHom hom inv h1 h2).symm = ofNonUnitalAlgHom inv hom h2 h1 := rfl

end Constructors

end NonUnitalAlgEquiv

namespace NonAssocIdeal

section SubobjectAndLattice

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]

@[simp, grind =]
theorem coe_mul_subtype (I : NonAssocIdeal R A) (x y : ↥I) :
    ((x * y : ↥I) : A) = (x : A) * (y : A) := rfl

/-- `0` belongs to every two-sided ideal `I`. -/
protected theorem zero_mem (I : NonAssocIdeal R A) : (0 : A) ∈ I :=
  _root_.NonAssocAlgebra.Ideal.zero_mem I

/-- Addition closure in a two-sided ideal `I`. -/
protected theorem add_mem {I : NonAssocIdeal R A} {x y : A} (hx : x ∈ I) (hy : y ∈ I) :
    x + y ∈ I := _root_.NonAssocAlgebra.Ideal.add_mem hx hy

/-- Negation closure in a two-sided ideal `I`. -/
protected theorem neg_mem {I : NonAssocIdeal R A} {x : A} (hx : x ∈ I) : -x ∈ I :=
  _root_.NonAssocAlgebra.Ideal.neg_mem hx

/-- Subtraction closure in a two-sided ideal `I`. -/
protected theorem sub_mem {I : NonAssocIdeal R A} {x y : A} (hx : x ∈ I) (hy : y ∈ I) :
    x - y ∈ I := _root_.NonAssocAlgebra.Ideal.sub_mem hx hy

/-- Scalar closure in a two-sided ideal `I`. -/
theorem smul_mem (I : NonAssocIdeal R A) (r : R) {x : A} (hx : x ∈ I) : r • x ∈ I :=
  _root_.NonAssocAlgebra.Ideal.smul_mem I r hx

/-- View a `NonAssocIdeal R A` as a `NonUnitalSubalgebra R A`. -/
abbrev toNonUnitalSubalgebra (I : NonAssocIdeal R A) : NonUnitalSubalgebra R A :=
  _root_.NonAssocAlgebra.Ideal.toNonUnitalSubalgebra I

/-- Membership in `I.toNonUnitalSubalgebra` agrees with membership in `I`. -/
theorem mem_toNonUnitalSubalgebra {I : NonAssocIdeal R A} {x : A} :
    x ∈ I.toNonUnitalSubalgebra ↔ x ∈ I := Iff.rfl

/-- Underlying set of `I.toNonUnitalSubalgebra` agrees with `I`. -/
theorem coe_toNonUnitalSubalgebra (I : NonAssocIdeal R A) :
    (I.toNonUnitalSubalgebra : Set A) = I := rfl

/-- Forgetting ideal absorption from `NonAssocIdeal R A` to `NonUnitalSubalgebra R A` is
injective. -/
theorem toNonUnitalSubalgebra_injective :
    Function.Injective (toNonUnitalSubalgebra : NonAssocIdeal R A → NonUnitalSubalgebra R A) :=
  fun _ _ h ↦ SetLike.ext fun x ↦ by
    rw [← mem_toNonUnitalSubalgebra, ← mem_toNonUnitalSubalgebra, h]

/-- Canonical non-unital `R`-algebra embedding of a two-sided ideal `I` into `A`. -/
abbrev subtype (I : NonAssocIdeal R A) : ↥I →ₙₐ[R] A :=
  _root_.NonAssocAlgebra.Ideal.subtype I

/-- Evaluation of `I.subtype` as subtype coercion. -/
theorem subtype_apply (I : NonAssocIdeal R A) (x : ↥I) : I.subtype x = x := rfl

@[simp]
theorem coe_subtype (I : NonAssocIdeal R A) : (I.subtype : ↥I → A) = ((↑) : ↥I → A) := rfl

/-- The canonical embedding `I.subtype : ↥I →ₙₐ[R] A` is injective. -/
theorem subtype_injective (I : NonAssocIdeal R A) : Function.Injective I.subtype :=
  Subtype.coe_injective

/-- Canonical non-unital `R`-algebra inclusion `↥I →ₙₐ[R] ↥K` for `I ≤ K`. -/
@[expose] def inclusion {I K : NonAssocIdeal R A} (h : I ≤ K) : ↥I →ₙₐ[R] ↥K where
  toFun := Set.inclusion h
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem inclusion_apply {I K : NonAssocIdeal R A} (h : I ≤ K) (x : ↥I) :
    (inclusion h x : A) = x := rfl

/-- Membership in `I ⊔ J` is decomposability as `y + z` with `y ∈ I` and `z ∈ J`. -/
@[simp, grind =]
theorem mem_sup {I J : NonAssocIdeal R A} {x : A} :
    x ∈ I ⊔ J ↔ ∃ y ∈ I, ∃ z ∈ J, y + z = x := by
  rw [← mem_toSubmodule, toSubmodule_sup, Submodule.mem_sup]
  rfl

/-- Left injection into the join `I ⊔ J`. -/
theorem mem_sup_left {I J : NonAssocIdeal R A} {x : A} (hx : x ∈ I) : x ∈ I ⊔ J :=
  mem_sup.mpr ⟨x, hx, 0, J.zero_mem, add_zero x⟩

/-- Right injection into the join `I ⊔ J`. -/
theorem mem_sup_right {I J : NonAssocIdeal R A} {x : A} (hx : x ∈ J) : x ∈ I ⊔ J :=
  mem_sup.mpr ⟨0, I.zero_mem, x, hx, zero_add x⟩

/-- Sum of elements in `I` and `J` lies in `I ⊔ J`. -/
theorem add_mem_sup {I J : NonAssocIdeal R A} {x y : A} (hx : x ∈ I) (hy : y ∈ J) :
    x + y ∈ I ⊔ J :=
  mem_sup.mpr ⟨x, hx, y, hy, rfl⟩

/-- Membership in an indexed infimum `⨅ i, I i`. -/
theorem mem_iInf {ι : Sort*} {I : ι → NonAssocIdeal R A} {x : A} :
    x ∈ ⨅ i, I i ↔ ∀ i, x ∈ I i := _root_.NonAssocAlgebra.Ideal.mem_iInf

/-- Underlying set of `sInf S` is the intersection of the carriers in `S`. -/
@[simp, norm_cast, grind =]
theorem coe_sInf (S : Set (NonAssocIdeal R A)) :
    ((sInf S : NonAssocIdeal R A) : Set A) = ⋂ I ∈ S, (I : Set A) := by
  ext x; simp

/-- Underlying set of an indexed infimum `⨅ i, I i`. -/
@[simp, norm_cast, grind =]
theorem coe_iInf {ι : Sort*} (I : ι → NonAssocIdeal R A) :
    ((⨅ i, I i : NonAssocIdeal R A) : Set A) = ⋂ i, (I i : Set A) := by
  ext x; simp

/-- Directed suprema of two-sided ideals preserve set-theoretic unions. -/
theorem mem_sSup_of_directed {S : Set (NonAssocIdeal R A)} (hne : S.Nonempty)
    (hdir : DirectedOn (· ≤ ·) S) {x : A} : x ∈ sSup S ↔ ∃ I ∈ S, x ∈ I := by
  rw [← mem_toSubmodule, toSubmodule_sSup, ← sSup_image]
  have hdir' : DirectedOn (· ≤ ·) (toSubmodule '' S) := by
    rintro _ ⟨I, hI, rfl⟩ _ ⟨J, hJ, rfl⟩
    obtain ⟨K, hK, hIK, hJK⟩ := hdir I hI J hJ
    exact ⟨K.toSubmodule, Set.mem_image_of_mem toSubmodule hK, hIK, hJK⟩
  rw [Submodule.mem_sSup_of_directed (hne.image toSubmodule) hdir']
  simp only [Set.mem_image, exists_exists_and_eq_and, mem_toSubmodule]

/-- Extensionality characterization of `⊥`: `I = ⊥ ↔ ∀ x ∈ I, x = 0`. -/
protected theorem eq_bot_iff (I : NonAssocIdeal R A) : I = ⊥ ↔ ∀ x ∈ I, x = 0 :=
  ⟨fun h _ hx ↦ mem_bot.mp (h ▸ hx), fun h ↦ le_bot_iff.mp fun x hx ↦ mem_bot.mpr (h x hx)⟩

/-- Extensionality characterization of `⊤`: `I = ⊤ ↔ ∀ x : A, x ∈ I`. -/
protected theorem eq_top_iff (I : NonAssocIdeal R A) : I = ⊤ ↔ ∀ x : A, x ∈ I :=
  ⟨fun h _ ↦ h ▸ mem_top, fun h ↦ top_le_iff.mp fun x _ ↦ h x⟩

/-- The lattice `NonAssocIdeal R A` is modular. -/
instance instIsModularLattice : IsModularLattice (NonAssocIdeal R A) where
  sup_inf_le_assoc_of_le {I} J {K} h := by
    change (I ⊔ J) ⊓ K ≤ I ⊔ J ⊓ K
    rw [← toSubmodule_le_toSubmodule, toSubmodule_inf, toSubmodule_sup, toSubmodule_sup,
      toSubmodule_inf]
    exact IsModularLattice.sup_inf_le_assoc_of_le (J.toSubmodule) (toSubmodule_le_toSubmodule.mpr h)

/-- Dedekind's modular law for two-sided ideals: if `I ≤ K`, then
`(I ⊔ J) ⊓ K = I ⊔ (J ⊓ K)`. -/
theorem sup_inf_assoc_of_le {I K : NonAssocIdeal R A} (J : NonAssocIdeal R A) (h : I ≤ K) :
    (I ⊔ J) ⊓ K = I ⊔ (J ⊓ K) := _root_.sup_inf_assoc_of_le J h

end SubobjectAndLattice

section NovikovSubtype

/-- Every two-sided ideal `I` of a left pre-Lie ring `A` inherits a `LeftPreLieRing`
structure. -/
instance instLeftPreLieRing {R A : Type*} [CommRing R] [LeftPreLieRing A]
    [Module R A] (I : NonAssocIdeal R A) : LeftPreLieRing ↥I where
  __ := (inferInstance : NonUnitalNonAssocRing ↥I)
  assoc_symm' x y z := Subtype.ext <| LeftPreLieRing.assoc_symm (x : A) (y : A) (z : A)

/-- Every two-sided ideal `I` of a left pre-Lie `R`-algebra `A` inherits a `LeftPreLieAlgebra R`
structure. -/
instance instLeftPreLieAlgebra {R A : Type*} [CommRing R] [LeftPreLieRing A]
    [LeftPreLieAlgebra R A] (I : NonAssocIdeal R A) : LeftPreLieAlgebra R ↥I where
  __ := (inferInstance : Module R ↥I)
  smul_assoc r x y := Subtype.ext <| smul_mul_assoc r (x : A) (y : A)
  smul_comm r x y := Subtype.ext <| (mul_smul_comm r (x : A) (y : A)).symm

/-- Every two-sided ideal `I` of a left Novikov ring `A` inherits a `LeftNovikovRing`
structure. -/
instance instLeftNovikovRing {R A : Type*} [CommRing R] [LeftNovikovRing A]
    [Module R A] (I : NonAssocIdeal R A) : LeftNovikovRing ↥I where
  __ := instLeftPreLieRing I
  mul_right_comm' x y z := Subtype.ext <| LeftNovikovRing.mul_right_comm (x : A) (y : A) (z : A)

/-- Every two-sided ideal `I` of a left Novikov `R`-algebra `A` inherits a `LeftNovikovAlgebra R`
structure. -/
instance instLeftNovikovAlgebra {R A : Type*} [CommRing R] [LeftNovikovRing A]
    [LeftNovikovAlgebra R A] (I : NonAssocIdeal R A) : LeftNovikovAlgebra R ↥I where
  __ := instLeftPreLieAlgebra I

/-- Every two-sided ideal `I` of a right pre-Lie ring `A` inherits a `RightPreLieRing`
structure. -/
instance instRightPreLieRing {R A : Type*} [CommRing R] [RightPreLieRing A]
    [Module R A] (I : NonAssocIdeal R A) : RightPreLieRing ↥I where
  __ := (inferInstance : NonUnitalNonAssocRing ↥I)
  assoc_symm' x y z := Subtype.ext <| RightPreLieRing.assoc_symm (x : A) (y : A) (z : A)

/-- Every two-sided ideal `I` of a right pre-Lie `R`-algebra `A` inherits a `RightPreLieAlgebra R`
structure. -/
instance instRightPreLieAlgebra {R A : Type*} [CommRing R] [RightPreLieRing A]
    [RightPreLieAlgebra R A] (I : NonAssocIdeal R A) : RightPreLieAlgebra R ↥I where
  __ := (inferInstance : Module R ↥I)
  smul_assoc r x y := Subtype.ext <| smul_mul_assoc r (x : A) (y : A)
  smul_comm r x y := Subtype.ext <| (mul_smul_comm r (x : A) (y : A)).symm

/-- Every two-sided ideal `I` of a right Novikov ring `A` inherits a `RightNovikovRing`
structure. -/
instance instRightNovikovRing {R A : Type*} [CommRing R] [RightNovikovRing A]
    [Module R A] (I : NonAssocIdeal R A) : RightNovikovRing ↥I where
  __ := instRightPreLieRing I
  mul_left_comm' x y z := Subtype.ext <| RightNovikovRing.mul_left_comm (x : A) (y : A) (z : A)

/-- Every two-sided ideal `I` of a right Novikov `R`-algebra `A` inherits a `RightNovikovAlgebra R`
structure. -/
instance instRightNovikovAlgebra {R A : Type*} [CommRing R] [RightNovikovRing A]
    [RightNovikovAlgebra R A] (I : NonAssocIdeal R A) : RightNovikovAlgebra R ↥I where
  __ := instRightPreLieAlgebra I

end NovikovSubtype

section Mul

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]

/-- Multiplicative notation `I * J` on `NonAssocIdeal R A` backed by `NonAssocIdeal.mul`. -/
instance instMul : Mul (NonAssocIdeal R A) := ⟨mul⟩

theorem mul_eq_span (I J : NonAssocIdeal R A) :
    I * J = span R {z : A | ∃ x ∈ I, ∃ y ∈ J, z = x * y} := mul_def I J

/-- Universal property of ideal multiplication: `I * J ≤ K ↔ ∀ x ∈ I, ∀ y ∈ J, x * y ∈ K`. -/
@[grind =]
theorem mul_le {I J K : NonAssocIdeal R A} : I * J ≤ K ↔ ∀ x ∈ I, ∀ y ∈ J, x * y ∈ K := by
  change mul I J ≤ K ↔ _
  rw [mul_def, span_le]
  exact ⟨fun h x hx y hy ↦ h ⟨x, hx, y, hy, rfl⟩, fun h _ ⟨x, hx, y, hy, hz⟩ ↦ hz ▸ h x hx y hy⟩

/-- Right-absorption upper bound: `I * J ≤ I`. -/
theorem mul_le_left {I J : NonAssocIdeal R A} : I * J ≤ I :=
  mul_le.mpr fun _ hx y _ ↦ I.mul_mem_right y hx

/-- Left-absorption upper bound: `I * J ≤ J`. -/
theorem mul_le_right {I J : NonAssocIdeal R A} : I * J ≤ J :=
  mul_le.mpr fun x _ _ hy ↦ J.mul_mem_left x hy

@[simp, grind =]
theorem bot_mul (I : NonAssocIdeal R A) : (⊥ : NonAssocIdeal R A) * I = ⊥ :=
  le_bot_iff.mp <| mul_le.mpr fun x hx _ _ ↦ by rw [mem_bot.mp hx, zero_mul]; exact mem_bot.mpr rfl

@[simp, grind =]
theorem mul_bot (I : NonAssocIdeal R A) : I * (⊥ : NonAssocIdeal R A) = ⊥ :=
  le_bot_iff.mp <| mul_le.mpr fun _ _ y hy ↦ by rw [mem_bot.mp hy, mul_zero]; exact mem_bot.mpr rfl

/-- Monotonicity of ideal multiplication in both arguments. -/
@[gcongr]
theorem mul_mono {I₁ I₂ J₁ J₂ : NonAssocIdeal R A} (hI : I₁ ≤ I₂) (hJ : J₁ ≤ J₂) :
    I₁ * J₁ ≤ I₂ * J₂ :=
  mul_le.mpr fun _ hx _ hy ↦ mul_mem_mul (hI hx) (hJ hy)

/-- Left ideal multiplication is monotone in the right factor. -/
@[gcongr]
theorem mul_le_mul_left {J₁ J₂ : NonAssocIdeal R A} (hJ : J₁ ≤ J₂) (I : NonAssocIdeal R A) :
    I * J₁ ≤ I * J₂ := mul_mono le_rfl hJ

/-- Right ideal multiplication is monotone in the left factor. -/
@[gcongr]
theorem mul_le_mul_right {I₁ I₂ : NonAssocIdeal R A} (hI : I₁ ≤ I₂) (J : NonAssocIdeal R A) :
    I₁ * J ≤ I₂ * J := mul_mono hI le_rfl

/-- Ideal multiplication distributes on the left over binary joins. -/
theorem mul_sup (I J K : NonAssocIdeal R A) : I * (J ⊔ K) = I * J ⊔ I * K := by
  refine le_antisymm (mul_le.mpr fun x hx yz hyz ↦ ?_)
    (sup_le (mul_le_mul_left le_sup_left I) (mul_le_mul_left le_sup_right I))
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.mp hyz
  rw [mul_add]
  exact add_mem_sup (mul_mem_mul hx hy) (mul_mem_mul hx hz)

/-- Ideal multiplication distributes on the right over binary joins. -/
theorem sup_mul (I J K : NonAssocIdeal R A) : (I ⊔ J) * K = I * K ⊔ J * K := by
  refine le_antisymm (mul_le.mpr fun xy hxy z hz ↦ ?_)
    (sup_le (mul_le_mul_right le_sup_left K) (mul_le_mul_right le_sup_right K))
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_sup.mp hxy
  rw [add_mul]
  exact add_mem_sup (mul_mem_mul hx hz) (mul_mem_mul hy hz)

end Mul

section MapComap

variable {R A B : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [NonUnitalNonAssocRing B] [Module R B]

@[simp, grind =]
theorem comap_bot_eq_ker (f : A →ₙₐ[R] B) : (⊥ : NonAssocIdeal R B).comap f = ker f := rfl

@[simp, grind =]
theorem comap_top (f : A →ₙₐ[R] B) : (⊤ : NonAssocIdeal R B).comap f = ⊤ := by
  ext x; simp

@[simp, grind =]
theorem comap_inf (f : A →ₙₐ[R] B) (J₁ J₂ : NonAssocIdeal R B) :
    (J₁ ⊓ J₂).comap f = J₁.comap f ⊓ J₂.comap f := by ext x; simp

@[simp]
theorem comap_sInf (f : A →ₙₐ[R] B) (S : Set (NonAssocIdeal R B)) :
    (sInf S).comap f = ⨅ J ∈ S, J.comap f := by
  ext x; change x ∈ (sInf S).comap f ↔ x ∈ ⨅ J ∈ S, J.comap f
  simp only [mem_comap, mem_sInf, mem_iInf]

@[simp, grind =]
theorem comap_iInf {ι : Sort*} (f : A →ₙₐ[R] B) (J : ι → NonAssocIdeal R B) :
    (⨅ i, J i).comap f = ⨅ i, (J i).comap f := by ext x; simp

/-- A non-unital `R`-algebra homomorphism is injective if and only if its kernel is `⊥`. -/
theorem injective_iff_ker_eq_bot (f : A →ₙₐ[R] B) : Function.Injective f ↔ ker f = ⊥ := by
  refine ⟨fun h ↦ le_bot_iff.mp fun x hx ↦ mem_bot.mpr (h (((mem_ker).mp hx).trans
    (map_zero f).symm)), fun h x y hxy ↦ ?_⟩
  have hsub : x - y ∈ ker f := by rw [mem_ker, map_sub, hxy, sub_self]
  rw [h, mem_bot, sub_eq_zero] at hsub
  exact hsub

/-- Pushforward of a two-sided ideal along `f : A →ₙₐ[R] B`, defined as `span R (f '' I)`. -/
def map (f : A →ₙₐ[R] B) (I : NonAssocIdeal R A) : NonAssocIdeal R B := span R (f '' I)

theorem map_def (f : A →ₙₐ[R] B) (I : NonAssocIdeal R A) : I.map f = span R (f '' I) := by rfl

/-- Pushforward along `f` is monotone. -/
@[gcongr]
theorem map_mono (f : A →ₙₐ[R] B) {I₁ I₂ : NonAssocIdeal R A} (h : I₁ ≤ I₂) :
    I₁.map f ≤ I₂.map f := span_mono (Set.image_mono h)

/-- `map f` and `comap f` form a Galois connection. -/
theorem map_le_iff_le_comap (f : A →ₙₐ[R] B) {I : NonAssocIdeal R A} {J : NonAssocIdeal R B} :
    I.map f ≤ J ↔ I ≤ J.comap f := by
  rw [map_def, span_le, Set.image_subset_iff]; rfl

/-- Galois connection between `NonAssocIdeal.map f` and `NonAssocIdeal.comap f`. -/
theorem gc_map_comap (f : A →ₙₐ[R] B) : GaloisConnection (map f) (comap f) :=
  fun _ _ ↦ map_le_iff_le_comap f

@[simp]
theorem map_bot (f : A →ₙₐ[R] B) : (⊥ : NonAssocIdeal R A).map f = ⊥ :=
  (gc_map_comap f).l_bot

@[simp]
theorem map_sup (f : A →ₙₐ[R] B) (I J : NonAssocIdeal R A) :
    (I ⊔ J).map f = I.map f ⊔ J.map f := (gc_map_comap f).l_sup

/-- Under a surjective homomorphism `f`, `I.map f` has underlying set `f '' I`. -/
theorem coe_map_of_surjective (f : A →ₙₐ[R] B) (hf : Function.Surjective f)
    (I : NonAssocIdeal R A) : ((I.map f : NonAssocIdeal R B) : Set B) = f '' I := by
  have heq : I.map f = I.mapOfSurjective hf := by
    refine le_antisymm (span_le.mpr ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact _root_.NonAssocAlgebra.Ideal.mem_mapOfSurjective.mpr ⟨x, hx, rfl⟩
    · intro y hy
      rcases _root_.NonAssocAlgebra.Ideal.mem_mapOfSurjective.mp hy with ⟨x, hx, rfl⟩
      exact subset_span ⟨x, hx, rfl⟩
  rw [heq]
  ext y
  exact _root_.NonAssocAlgebra.Ideal.mem_mapOfSurjective

/-- Membership in `I.map f` for surjective `f` reduces to membership in `f '' I`. -/
theorem mem_map_iff_of_surjective (f : A →ₙₐ[R] B) (hf : Function.Surjective f)
    {I : NonAssocIdeal R A} {y : B} : y ∈ I.map f ↔ ∃ x ∈ I, f x = y := by
  rw [← SetLike.mem_coe, coe_map_of_surjective f hf I, Set.mem_image]; rfl

/-- Pushforward of `⊤` along a surjective homomorphism `f` is `⊤`. -/
theorem map_top_of_surjective (f : A →ₙₐ[R] B) (hf : Function.Surjective f) :
    (⊤ : NonAssocIdeal R A).map f = ⊤ := by
  ext y
  rw [mem_map_iff_of_surjective f hf]; simpa using hf y

/-- Pushing forward the pullback of `J` along a surjective homomorphism `f` recovers `J`. -/
theorem map_comap_of_surjective (f : A →ₙₐ[R] B) (hf : Function.Surjective f)
    (J : NonAssocIdeal R B) : (J.comap f).map f = J := by
  ext y; rw [mem_map_iff_of_surjective f hf]
  refine ⟨fun ⟨x, hx, hy⟩ ↦ hy ▸ mem_comap.mp hx, fun hy ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hf y; exact ⟨x, mem_comap.mpr hy, rfl⟩

/-- Pulling back the pushforward of `I` along a surjective homomorphism `f` gives `I ⊔ ker f`. -/
theorem comap_map_of_surjective (f : A →ₙₐ[R] B) (hf : Function.Surjective f)
    (I : NonAssocIdeal R A) : (I.map f).comap f = I ⊔ ker f := by
  ext x
  rw [mem_comap, mem_map_iff_of_surjective f hf, mem_sup]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy, hyx⟩
    exact ⟨y, hy, x - y, mem_ker.mpr (by rw [map_sub, hyx, sub_self]), add_sub_cancel y x⟩
  · rintro ⟨y, hy, k, hk, rfl⟩
    exact ⟨y, hy, by rw [map_add, mem_ker.mp hk, add_zero]⟩

/-- For a surjective homomorphism `f` and ideal `I` containing `ker f`, `(I.map f).comap f = I`. -/
theorem comap_map_eq_self_of_ker_le (f : A →ₙₐ[R] B) (hf : Function.Surjective f)
    {I : NonAssocIdeal R A} (hI : ker f ≤ I) : (I.map f).comap f = I := by
  rw [comap_map_of_surjective f hf, sup_eq_left.mpr hI]

/-- Pushforward of ideals is submultiplicative: `(I * J).map f ≤ I.map f * J.map f`. -/
theorem map_mul_le (f : A →ₙₐ[R] B) (I J : NonAssocIdeal R A) :
    (I * J).map f ≤ I.map f * J.map f := by
  rw [map_le_iff_le_comap, mul_le]; intro x hx y hy; rw [mem_comap, map_mul]
  exact mul_mem_mul (subset_span ⟨x, hx, rfl⟩) (subset_span ⟨y, hy, rfl⟩)

/-- Pushforward along a surjective homomorphism preserves ideal multiplication. -/
theorem map_mul_of_surjective (f : A →ₙₐ[R] B) (hf : Function.Surjective f)
    (I J : NonAssocIdeal R A) : (I * J).map f = I.map f * J.map f := by
  refine le_antisymm (map_mul_le f I J) (mul_le.mpr fun u hu v hv ↦ ?_)
  obtain ⟨x, hx, rfl⟩ := (mem_map_iff_of_surjective f hf).mp hu
  obtain ⟨y, hy, rfl⟩ := (mem_map_iff_of_surjective f hf).mp hv
  rw [← map_mul]; exact subset_span ⟨x * y, mul_mem_mul hx hy, rfl⟩

end MapComap

namespace Quotient

section VarietyInheritance

variable {R A : Type*} [CommRing R]

/-- Quotients of left pre-Lie rings inherit a `LeftPreLieRing` structure. -/
instance instLeftPreLieRing [LeftPreLieRing A] [Module R A] (I : NonAssocIdeal R A) :
    LeftPreLieRing (A ⧸ I) where
  __ := (inferInstance : NonUnitalNonAssocRing (A ⧸ I))
  assoc_symm' x y z := by
    obtain ⟨a, rfl⟩ := mk_surjective I x
    obtain ⟨b, rfl⟩ := mk_surjective I y
    obtain ⟨c, rfl⟩ := mk_surjective I z
    simpa only [associator_apply, map_sub, map_mul] using
      congrArg (mk I) (LeftPreLieRing.assoc_symm a b c)

/-- Quotients of left pre-Lie `R`-algebras inherit a `LeftPreLieAlgebra R` structure. -/
instance instLeftPreLieAlgebra [LeftPreLieRing A] [LeftPreLieAlgebra R A]
    (I : NonAssocIdeal R A) : LeftPreLieAlgebra R (A ⧸ I) where
  __ := (inferInstance : Module R (A ⧸ I))
  __ := (inferInstance : IsScalarTower R (A ⧸ I) (A ⧸ I))
  __ := (inferInstance : SMulCommClass R (A ⧸ I) (A ⧸ I))

/-- Quotients of left Novikov rings inherit a `LeftNovikovRing` structure. -/
instance instLeftNovikovRing [LeftNovikovRing A] [Module R A] (I : NonAssocIdeal R A) :
    LeftNovikovRing (A ⧸ I) where
  __ := instLeftPreLieRing I
  mul_right_comm' x y z := by
    obtain ⟨a, rfl⟩ := mk_surjective I x
    obtain ⟨b, rfl⟩ := mk_surjective I y
    obtain ⟨c, rfl⟩ := mk_surjective I z
    simp only [← map_mul, LeftNovikovRing.mul_right_comm]

/-- Quotients of left Novikov `R`-algebras inherit a `LeftNovikovAlgebra R` structure. -/
instance instLeftNovikovAlgebra [LeftNovikovRing A] [LeftNovikovAlgebra R A]
    (I : NonAssocIdeal R A) : LeftNovikovAlgebra R (A ⧸ I) where
  __ := instLeftPreLieAlgebra I

/-- Quotients of right pre-Lie rings inherit a `RightPreLieRing` structure. -/
instance instRightPreLieRing [RightPreLieRing A] [Module R A] (I : NonAssocIdeal R A) :
    RightPreLieRing (A ⧸ I) where
  __ := (inferInstance : NonUnitalNonAssocRing (A ⧸ I))
  assoc_symm' x y z := by
    obtain ⟨a, rfl⟩ := mk_surjective I x
    obtain ⟨b, rfl⟩ := mk_surjective I y
    obtain ⟨c, rfl⟩ := mk_surjective I z
    simpa only [associator_apply, map_sub, map_mul] using
      congrArg (mk I) (RightPreLieRing.assoc_symm a b c)

/-- Quotients of right pre-Lie `R`-algebras inherit a `RightPreLieAlgebra R` structure. -/
instance instRightPreLieAlgebra [RightPreLieRing A] [RightPreLieAlgebra R A]
    (I : NonAssocIdeal R A) : RightPreLieAlgebra R (A ⧸ I) where
  __ := (inferInstance : Module R (A ⧸ I))
  __ := (inferInstance : IsScalarTower R (A ⧸ I) (A ⧸ I))
  __ := (inferInstance : SMulCommClass R (A ⧸ I) (A ⧸ I))

/-- Quotients of right Novikov rings inherit a `RightNovikovRing` structure. -/
instance instRightNovikovRing [RightNovikovRing A] [Module R A] (I : NonAssocIdeal R A) :
    RightNovikovRing (A ⧸ I) where
  __ := instRightPreLieRing I
  mul_left_comm' x y z := by
    obtain ⟨a, rfl⟩ := mk_surjective I x
    obtain ⟨b, rfl⟩ := mk_surjective I y
    obtain ⟨c, rfl⟩ := mk_surjective I z
    simp only [← map_mul, RightNovikovRing.mul_left_comm]

/-- Quotients of right Novikov `R`-algebras inherit a `RightNovikovAlgebra R` structure. -/
instance instRightNovikovAlgebra [RightNovikovRing A] [RightNovikovAlgebra R A]
    (I : NonAssocIdeal R A) : RightNovikovAlgebra R (A ⧸ I) where
  __ := instRightPreLieAlgebra I

end VarietyInheritance

section UniversalCriteria

variable {R A B : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]

theorem lift_surjective_of_surjective {I : NonAssocIdeal R A} [NonUnitalNonAssocRing B]
    [Module R B] {f : A →ₙₐ[R] B} (hf : ∀ a ∈ I, f a = 0)
    (hsurj : Function.Surjective f) : Function.Surjective (lift I f hf) := fun b ↦
  let ⟨a, ha⟩ := hsurj b
  ⟨mk I a, (lift_mk I f hf a).trans ha⟩

theorem lift_injective_of_ker_le {I : NonAssocIdeal R A} [NonUnitalNonAssocRing B] [Module R B]
    {f : A →ₙₐ[R] B} (hf : ∀ a ∈ I, f a = 0) (hker : NonAssocIdeal.ker f ≤ I) :
    Function.Injective (lift I f hf) := (injective_iff_map_eq_zero _).mpr <| by
  intro q hq
  obtain ⟨a, rfl⟩ := mk_surjective I q
  rw [lift_mk] at hq
  exact mk_eq_zero_iff.mpr (hker (mem_ker.mpr hq))

end UniversalCriteria

end Quotient

section IsomorphismAndCorrespondence

variable {R A B : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [NonUnitalNonAssocRing B] [Module R B]

/-- Non-unital `R`-algebra equivalence between quotients by equal two-sided ideals. -/
def quotEquivOfEq {I J : NonAssocIdeal R A} (h : I = J) : A ⧸ I ≃ₙₐ[R] A ⧸ J :=
  NonUnitalAlgEquiv.ofNonUnitalAlgHom (Quotient.factor h.le) (Quotient.factor h.ge)
    (by ext; simp) (by ext; simp)

@[simp, grind =]
theorem quotEquivOfEq_mk {I J : NonAssocIdeal R A} (h : I = J) (a : A) :
    quotEquivOfEq h (Quotient.mk I a) = Quotient.mk J a := by rfl

@[simp, grind =]
theorem quotEquivOfEq_symm {I J : NonAssocIdeal R A} (h : I = J) :
    (quotEquivOfEq h).symm = quotEquivOfEq h.symm := by rfl

@[simp]
theorem quotEquivOfEq_refl (I : NonAssocIdeal R A) :
    quotEquivOfEq (rfl : I = I) = _root_.NonUnitalAlgEquiv.refl R (A ⧸ I) := by
  ext x; obtain ⟨a, rfl⟩ := Quotient.mk_surjective I x; rfl

/-- Universal descent of a non-unital `R`-algebra homomorphism `f : A →ₙₐ[R] B` to
`A ⧸ ker f →ₙₐ[R] B`. -/
def kerLift (f : A →ₙₐ[R] B) : A ⧸ ker f →ₙₐ[R] B :=
  Quotient.lift (ker f) f fun _ hx ↦ mem_ker.mp hx

theorem kerLift_def (f : A →ₙₐ[R] B) :
    kerLift f = Quotient.lift (ker f) f (fun _ hx ↦ mem_ker.mp hx) := by rfl

@[simp, grind =]
theorem kerLift_mk (f : A →ₙₐ[R] B) (a : A) : kerLift f (Quotient.mk (ker f) a) = f a := by rfl

theorem kerLift_injective (f : A →ₙₐ[R] B) : Function.Injective (kerLift f) :=
  Quotient.lift_injective_of_ker_le _ le_rfl

/-- Computable First Isomorphism Theorem given an explicit right inverse `g` to `f`. -/
def quotientKerEquivOfRightInverse {f : A →ₙₐ[R] B} {g : B → A}
    (hf : Function.RightInverse g f) : A ⧸ ker f ≃ₙₐ[R] B where
  toFun := kerLift f
  invFun b := Quotient.mk (ker f) (g b)
  left_inv x := by
    obtain ⟨a, rfl⟩ := Quotient.mk_surjective (ker f) x
    exact kerLift_injective f (by simp [hf (f a)])
  right_inv b := by simp [hf b]
  map_mul' := map_mul _
  map_add' := map_add _
  map_smul' := map_smul _

@[simp, grind =]
theorem quotientKerEquivOfRightInverse_mk {f : A →ₙₐ[R] B} {g : B → A}
    (hf : Function.RightInverse g f) (a : A) :
    quotientKerEquivOfRightInverse hf (Quotient.mk (ker f) a) = f a := by rfl

@[simp, grind =]
theorem quotientKerEquivOfRightInverse_symm_apply {f : A →ₙₐ[R] B} {g : B → A}
    (hf : Function.RightInverse g f) (b : B) :
    (quotientKerEquivOfRightInverse hf).symm b = Quotient.mk (ker f) (g b) := by rfl

/-- **First Isomorphism Theorem** (surjective case): `A ⧸ ker f ≃ₙₐ[R] B`. -/
noncomputable def quotientKerEquivOfSurjective (f : A →ₙₐ[R] B) (hf : Function.Surjective f) :
    A ⧸ ker f ≃ₙₐ[R] B :=
  quotientKerEquivOfRightInverse (Classical.choose_spec hf.hasRightInverse)

@[simp, grind =]
theorem quotientKerEquivOfSurjective_mk (f : A →ₙₐ[R] B) (hf : Function.Surjective f) (a : A) :
    quotientKerEquivOfSurjective f hf (Quotient.mk (ker f) a) = f a := by rfl

@[simp, grind =]
theorem quotientKerEquivOfSurjective_symm_apply (f : A →ₙₐ[R] B) (hf : Function.Surjective f)
    (a : A) : (quotientKerEquivOfSurjective f hf).symm (f a) = Quotient.mk (ker f) a := by
  apply (quotientKerEquivOfSurjective f hf).injective; simp

@[simp]
theorem ker_rangeRestrict (f : A →ₙₐ[R] B) : ker f.rangeRestrict = ker f :=
  SetLike.ext fun _ ↦ by simp [Subtype.ext_iff]

/-- **First Isomorphism Theorem**: for any `f : A →ₙₐ[R] B`, `A ⧸ ker f ≃ₙₐ[R] f.range`. -/
noncomputable def quotientKerEquivRange (f : A →ₙₐ[R] B) : A ⧸ ker f ≃ₙₐ[R] f.range :=
  (quotEquivOfEq (ker_rangeRestrict f).symm).trans
    (quotientKerEquivOfSurjective f.rangeRestrict f.rangeRestrict_surjective)

@[simp, grind =]
theorem quotientKerEquivRange_mk (f : A →ₙₐ[R] B) (a : A) :
    quotientKerEquivRange f (Quotient.mk (ker f) a) = f.rangeRestrict a := by rfl

@[grind =]
theorem coe_quotientKerEquivRange_mk (f : A →ₙₐ[R] B) (a : A) :
    (quotientKerEquivRange f (Quotient.mk (ker f) a) : B) = f a := by rfl

/-- The sum `S + J` of a non-unital subalgebra `S` and a two-sided ideal `J`. -/
def supNonUnitalSubalgebra (S : NonUnitalSubalgebra R A) (J : NonAssocIdeal R A) :
    NonUnitalSubalgebra R A where
  carrier := {x | ∃ s ∈ S, ∃ j ∈ J, s + j = x}
  zero_mem' := ⟨0, S.zero_mem, 0, J.zero_mem, add_zero 0⟩
  add_mem' := by
    rintro _ _ ⟨s₁, hs₁, j₁, hj₁, rfl⟩ ⟨s₂, hs₂, j₂, hj₂, rfl⟩
    exact ⟨s₁ + s₂, S.add_mem hs₁ hs₂, j₁ + j₂, J.add_mem hj₁ hj₂, by abel⟩
  smul_mem' := by
    rintro r _ ⟨s, hs, j, hj, rfl⟩
    exact ⟨r • s, SMulMemClass.smul_mem r hs, r • j, J.smul_mem r hj, (smul_add r s j).symm⟩
  mul_mem' := by
    rintro _ _ ⟨s₁, hs₁, j₁, hj₁, rfl⟩ ⟨s₂, hs₂, j₂, hj₂, rfl⟩
    refine ⟨s₁ * s₂, S.mul_mem hs₁ hs₂, s₁ * j₂ + (j₁ * s₂ + j₁ * j₂),
      J.add_mem (J.mul_mem_left s₁ hj₂)
        (J.add_mem (J.mul_mem_right s₂ hj₁) (J.mul_mem_left j₁ hj₂)), ?_⟩
    rw [add_mul, mul_add, mul_add, add_assoc]

theorem supNonUnitalSubalgebra_def (S : NonUnitalSubalgebra R A) (J : NonAssocIdeal R A) :
    (supNonUnitalSubalgebra S J : Set A) = {x | ∃ s ∈ S, ∃ j ∈ J, s + j = x} := by rfl

@[simp, grind =]
theorem mem_supNonUnitalSubalgebra {S : NonUnitalSubalgebra R A} {J : NonAssocIdeal R A} {x : A} :
    x ∈ supNonUnitalSubalgebra S J ↔ ∃ s ∈ S, ∃ j ∈ J, s + j = x := by rfl

theorem le_supNonUnitalSubalgebra (S : NonUnitalSubalgebra R A) (J : NonAssocIdeal R A) :
    S ≤ supNonUnitalSubalgebra S J := fun s hs ↦ ⟨s, hs, 0, J.zero_mem, add_zero s⟩

@[simp]
theorem supNonUnitalSubalgebra_toNonUnitalSubalgebra (I J : NonAssocIdeal R A) :
    supNonUnitalSubalgebra I.toNonUnitalSubalgebra J = (I ⊔ J).toNonUnitalSubalgebra := by
  ext x; simp [mem_supNonUnitalSubalgebra, mem_sup]

/-- **Second (Diamond) Isomorphism Theorem**: `S ⧸ (S ∩ J) ≃ₙₐ[R] (S + J) ⧸ ((S + J) ∩ J)`. -/
noncomputable def quotientComapEquivSupQuotient (S : NonUnitalSubalgebra R A)
    (J : NonAssocIdeal R A) :
    ↥S ⧸ J.comap (NonUnitalSubalgebraClass.subtype S) ≃ₙₐ[R]
      ↥(supNonUnitalSubalgebra S J) ⧸
        J.comap (NonUnitalSubalgebraClass.subtype (supNonUnitalSubalgebra S J)) :=
  let f : ↥S →ₙₐ[R] ↥(supNonUnitalSubalgebra S J) ⧸
      J.comap (NonUnitalSubalgebraClass.subtype (supNonUnitalSubalgebra S J)) :=
    (Quotient.mk _).comp (NonUnitalSubalgebra.inclusion (le_supNonUnitalSubalgebra S J))
  (quotEquivOfEq (SetLike.ext fun _ ↦ by
    rw [mem_ker, _root_.NonUnitalAlgHom.comp_apply, Quotient.mk_eq_zero_iff, mem_comap, mem_comap]
    rfl : ker f = _).symm).trans
    (quotientKerEquivOfSurjective f fun q ↦ by
      obtain ⟨⟨_, s, hs, j, hj, hEq⟩, rfl⟩ := Quotient.mk_surjective _ q
      refine ⟨⟨s, hs⟩, ?_⟩
      subst hEq
      rw [_root_.NonUnitalAlgHom.comp_apply, Quotient.mk_eq_mk_iff, mem_comap]
      change (s - (s + j) : A) ∈ J
      simpa using J.neg_mem hj)

@[simp, grind =]
theorem quotientComapEquivSupQuotient_mk (S : NonUnitalSubalgebra R A)
    (J : NonAssocIdeal R A) (s : S) :
    quotientComapEquivSupQuotient S J
      (Quotient.mk (J.comap (NonUnitalSubalgebraClass.subtype S)) s) =
      Quotient.mk (J.comap (NonUnitalSubalgebraClass.subtype (supNonUnitalSubalgebra S J)))
        (NonUnitalSubalgebra.inclusion (le_supNonUnitalSubalgebra S J) s) := by rfl

/-- **Second Isomorphism Theorem** specialized to two-sided ideals `I` and `J` of `A`. -/
noncomputable def quotientInfEquivSupQuotient (I J : NonAssocIdeal R A) :
    ↥I ⧸ J.comap I.subtype ≃ₙₐ[R] ↥(I ⊔ J) ⧸ J.comap (I ⊔ J).subtype :=
  let f : ↥I →ₙₐ[R] ↥(I ⊔ J) ⧸ J.comap (I ⊔ J).subtype :=
    (Quotient.mk _).comp (inclusion le_sup_left)
  (quotEquivOfEq (SetLike.ext fun _ ↦ by
    rw [mem_ker, _root_.NonUnitalAlgHom.comp_apply, Quotient.mk_eq_zero_iff, mem_comap, mem_comap]
    rfl : ker f = _).symm).trans
    (quotientKerEquivOfSurjective f fun q ↦ by
      obtain ⟨⟨_, hx⟩, rfl⟩ := Quotient.mk_surjective _ q
      obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.mp hx
      refine ⟨⟨y, hy⟩, ?_⟩
      rw [_root_.NonUnitalAlgHom.comp_apply, Quotient.mk_eq_mk_iff, mem_comap]
      change (y - (y + z) : A) ∈ J
      simpa using J.neg_mem hz)

@[simp, grind =]
theorem quotientInfEquivSupQuotient_mk (I J : NonAssocIdeal R A) (x : ↥I) :
    quotientInfEquivSupQuotient I J (Quotient.mk (J.comap I.subtype) x) =
      Quotient.mk (J.comap (I ⊔ J).subtype) (inclusion le_sup_left x) := by rfl

/-- Canonical identification of `↥I ⧸ J.comap I.subtype` with `↥(I.map (Quotient.mk J))`. -/
noncomputable def quotientComapEquivMap (I J : NonAssocIdeal R A) :
    ↥I ⧸ J.comap I.subtype ≃ₙₐ[R] ↥(I.map (Quotient.mk J)) :=
  let f : ↥I →ₙₐ[R] ↥(I.map (Quotient.mk J)) :=
    { toFun := fun x ↦ ⟨Quotient.mk J x.val, subset_span ⟨x.val, x.property, rfl⟩⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  (quotEquivOfEq (SetLike.ext fun _ ↦ by
    rw [mem_ker, mem_comap, subtype_apply, Subtype.ext_iff]
    exact Quotient.mk_eq_zero_iff : ker f = _).symm).trans
    (quotientKerEquivOfSurjective f fun ⟨_, hy⟩ ↦ by
      obtain ⟨x, hx, rfl⟩ := (mem_map_iff_of_surjective _ (Quotient.mk_surjective J)).mp hy
      exact ⟨⟨x, hx⟩, rfl⟩)

@[simp, grind =]
theorem coe_quotientComapEquivMap_mk (I J : NonAssocIdeal R A) (x : ↥I) :
    (quotientComapEquivMap I J (Quotient.mk (J.comap I.subtype) x) : A ⧸ J) =
      Quotient.mk J x := by rfl

/-- **Third Isomorphism Theorem** (computable): for `I ≤ J`,
`(A ⧸ I) ⧸ J.map (Quotient.mk I) ≃ₙₐ[R] A ⧸ J`. -/
def quotientQuotientEquivQuotient {I J : NonAssocIdeal R A} (h : I ≤ J) :
    (A ⧸ I) ⧸ J.map (Quotient.mk I) ≃ₙₐ[R] A ⧸ J :=
  NonUnitalAlgEquiv.ofNonUnitalAlgHom
    (Quotient.lift (J.map (Quotient.mk I)) (Quotient.factor h) fun z hz ↦ by
      rw [mem_map_iff_of_surjective (Quotient.mk I) (Quotient.mk_surjective I)] at hz
      rcases hz with ⟨a, ha, rfl⟩
      rw [Quotient.factor_mk, Quotient.mk_eq_zero_iff]
      exact ha)
    (Quotient.lift J ((Quotient.mk (J.map (Quotient.mk I))).comp (Quotient.mk I)) fun a ha ↦ by
      rw [_root_.NonUnitalAlgHom.comp_apply, Quotient.mk_eq_zero_iff]
      exact subset_span ⟨a, ha, rfl⟩)
    (by ext x; obtain ⟨a, rfl⟩ := Quotient.mk_surjective I x; simp) (by ext a; simp)

@[simp, grind =]
theorem quotientQuotientEquivQuotient_mk_mk {I J : NonAssocIdeal R A} (h : I ≤ J) (a : A) :
    quotientQuotientEquivQuotient h (Quotient.mk (J.map (Quotient.mk I)) (Quotient.mk I a)) =
      Quotient.mk J a := by rfl

@[simp, grind =]
theorem quotientQuotientEquivQuotient_symm_mk {I J : NonAssocIdeal R A} (h : I ≤ J) (a : A) :
    (quotientQuotientEquivQuotient h).symm (Quotient.mk J a) =
      Quotient.mk (J.map (Quotient.mk I)) (Quotient.mk I a) := by rfl

/-- Lattice correspondence between two-sided ideals of `A` containing `ker f` and two-sided ideals
of `B` along a surjective non-unital `R`-algebra homomorphism `f : A →ₙₐ[R] B`. -/
def correspondenceOrderIsoOfSurjective {f : A →ₙₐ[R] B} (hf : Function.Surjective f) :
    {I : NonAssocIdeal R A // ker f ≤ I} ≃o NonAssocIdeal R B where
  toFun I := I.val.map f
  invFun L := ⟨L.comap f, by rw [← comap_bot_eq_ker f]; exact comap_mono f bot_le⟩
  left_inv I := Subtype.ext (comap_map_eq_self_of_ker_le f hf I.property)
  right_inv L := map_comap_of_surjective f hf L
  map_rel_iff' {I J} := ⟨fun (h : I.val.map f ≤ J.val.map f) ↦ by
    have h' := comap_mono f h
    rwa [comap_map_eq_self_of_ker_le f hf I.property, comap_map_eq_self_of_ker_le f hf J.property]
        at h',
    fun h ↦ map_mono f h⟩

@[simp, grind =]
theorem correspondenceOrderIsoOfSurjective_apply {f : A →ₙₐ[R] B}
    (hf : Function.Surjective f) (I : {I : NonAssocIdeal R A // ker f ≤ I}) :
    correspondenceOrderIsoOfSurjective hf I = I.val.map f := by rfl

@[simp, grind =]
theorem coe_correspondenceOrderIsoOfSurjective_symm_apply {f : A →ₙₐ[R] B}
    (hf : Function.Surjective f) (L : NonAssocIdeal R B) :
    ((correspondenceOrderIsoOfSurjective hf).symm L : NonAssocIdeal R A) = L.comap f := by rfl

/-- **Lattice Correspondence Theorem**: `NonAssocIdeal R (A ⧸ I) ≃o Set.Ici I`. -/
def quotientOrderIsoIci (I : NonAssocIdeal R A) : NonAssocIdeal R (A ⧸ I) ≃o Set.Ici I where
  toFun L := ⟨L.comap (Quotient.mk I), fun x hx ↦
    mem_comap.mpr ((Quotient.mk_eq_zero_iff.mpr hx).symm ▸ L.zero_mem)⟩
  invFun J := J.val.map (Quotient.mk I)
  left_inv L := map_comap_of_surjective (Quotient.mk I) (Quotient.mk_surjective I) L
  right_inv J := Subtype.ext <| comap_map_eq_self_of_ker_le (Quotient.mk I)
    (Quotient.mk_surjective I) ((Quotient.ker_mk I).trans_le J.property)
  map_rel_iff' {L₁ L₂} :=
    ⟨fun (h : L₁.comap (Quotient.mk I) ≤ L₂.comap (Quotient.mk I)) ↦ by
      rw [← map_comap_of_surjective (Quotient.mk I) (Quotient.mk_surjective I) L₁,
        ← map_comap_of_surjective (Quotient.mk I) (Quotient.mk_surjective I) L₂]
      exact map_mono (Quotient.mk I) h, fun h ↦ comap_mono (Quotient.mk I) h⟩

@[simp, grind =]
theorem coe_quotientOrderIsoIci_apply (I : NonAssocIdeal R A) (L : NonAssocIdeal R (A ⧸ I)) :
    (quotientOrderIsoIci I L : NonAssocIdeal R A) = L.comap (Quotient.mk I) := by rfl

@[simp, grind =]
theorem quotientOrderIsoIci_symm_apply (I : NonAssocIdeal R A) (J : Set.Ici I) :
    (quotientOrderIsoIci I).symm J = J.val.map (Quotient.mk I) := by rfl

theorem subsingleton_quotient_iff {I : NonAssocIdeal R A} : Subsingleton (A ⧸ I) ↔ I = ⊤ :=
  ⟨fun _ ↦ (NonAssocIdeal.eq_top_iff I).mpr fun x ↦
      Quotient.mk_eq_zero_iff.mp (Subsingleton.elim (Quotient.mk I x) 0),
   fun h ↦ h ▸ ⟨fun x y ↦ by
      obtain ⟨a, rfl⟩ := Quotient.mk_surjective ⊤ x
      obtain ⟨b, rfl⟩ := Quotient.mk_surjective ⊤ y
      exact Quotient.mk_eq_mk_iff.mpr mem_top⟩⟩

theorem nontrivial_quotient_iff {I : NonAssocIdeal R A} : Nontrivial (A ⧸ I) ↔ I ≠ ⊤ := by
  rw [← not_subsingleton_iff_nontrivial, subsingleton_quotient_iff]

end IsomorphismAndCorrespondence

end NonAssocIdeal

namespace NonUnitalAlgEquiv

section IdealTransfer

variable {R A B : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [NonUnitalNonAssocRing B] [Module R B]

/-- Order isomorphism `NonAssocIdeal R A ≃o NonAssocIdeal R B` induced by a non-unital `R`-algebra
equivalence `e : A ≃ₙₐ[R] B`. -/
def mapNonAssocIdeal (e : A ≃ₙₐ[R] B) : NonAssocIdeal R A ≃o NonAssocIdeal R B where
  toFun I := I.comap e.symm.toNonUnitalAlgHom
  invFun J := J.comap e.toNonUnitalAlgHom
  left_inv I := SetLike.ext fun x ↦ by simp
  right_inv J := SetLike.ext fun y ↦ by simp
  map_rel_iff' {I₁ I₂} := ⟨fun h x hx ↦ by
    have h' := h (show e x ∈ I₁.comap e.symm.toNonUnitalAlgHom by simpa using hx)
    simpa using h', fun h ↦ NonAssocIdeal.comap_mono _ h⟩

@[simp, grind =]
theorem mapNonAssocIdeal_apply (e : A ≃ₙₐ[R] B) (I : NonAssocIdeal R A) :
    NonUnitalAlgEquiv.mapNonAssocIdeal e I = I.comap e.symm.toNonUnitalAlgHom := by rfl

@[simp, grind =]
theorem mapNonAssocIdeal_symm (e : A ≃ₙₐ[R] B) :
    (NonUnitalAlgEquiv.mapNonAssocIdeal e).symm =
      NonUnitalAlgEquiv.mapNonAssocIdeal e.symm := by rfl

theorem mapNonAssocIdeal_eq_map (e : A ≃ₙₐ[R] B) (I : NonAssocIdeal R A) :
    NonUnitalAlgEquiv.mapNonAssocIdeal e I = I.map e.toNonUnitalAlgHom := SetLike.ext fun y ↦ by
  rw [mapNonAssocIdeal_apply, NonAssocIdeal.mem_comap,
    NonAssocIdeal.mem_map_iff_of_surjective _ e.surjective]
  exact ⟨fun hy ↦ ⟨e.symm y, hy, by simp⟩, fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx⟩

end IdealTransfer

end NonUnitalAlgEquiv

end PaperLib
