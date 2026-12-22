module

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.NonAssoc.PreLie.Basic

/-!
# Post-Lie Algebras, Sub-Adjacent Lie Algebras, and Abelian-Bracket Pre-Lie Algebras

This module defines post-Lie rings and algebras over an arbitrary commutative ring `R`, constructs
the sub-adjacent Lie algebra `SubAdjacentLie L` and its left-multiplication Lie representation
`PostLieAlgebra.triLieHom`, and embeds left pre-Lie rings and algebras into post-Lie rings and
algebras via the abelian Lie bracket synonym `AbelianLie`.

## Main declarations

- `PostLieRing`, `PostLieAlgebra`: post-Lie rings and `R`-algebras.
- `PostLieRing.triAssociator`, `PostLieRing.lie_tri_eq_triAssociator_sub`: associator of the
  post-Lie product `tri` and the second post-Lie identity.
- `SubAdjacentLie`, `SubAdjacentLie.ofSubAdjacent`: sub-adjacent Lie bracket
  `{x, y} = ⁅x, y⁆ + x ▷ y - y ▷ x` on a post-Lie ring or algebra.
- `PostLieAlgebra.triLinear`, `PostLieAlgebra.triLieHom`: left post-Lie multiplication as a Lie
  algebra homomorphism from `SubAdjacentLie L` into `Module.End R L`.
- `AbelianLie`, `AbelianLie.ofAbelian`: abelian Lie bracket synonym turning every left pre-Lie
  ring or algebra into a post-Lie ring or algebra.

## References

* Renato Fehlberg Júnior, Ivan Kaygorodov, *On the Kantor product, II*, arXiv:2201.00174 (2022)
  (source licensed under CC0 1.0).
-/

@[expose] public section

/-- A post-Lie ring is a Lie ring `(L, ⁅·, ·⁆)` equipped with bi-additive `tri` (`x ▷ y`)
acting by Lie derivations and measuring the associator defect on brackets. -/
class PostLieRing (L : Type*) extends LieRing L where
  /-- The post-Lie product `x ▷ y`. -/
  tri : L → L → L
  /-- Left additivity of `tri`. -/
  add_tri (x y z : L) : tri (x + y) z = tri x z + tri y z
  /-- Right additivity of `tri`. -/
  tri_add (x y z : L) : tri x (y + z) = tri x y + tri x z
  /-- Derivation identity for `tri x` over `⁅·, ·⁆`. -/
  tri_lie (x y z : L) : tri x ⁅y, z⁆ = ⁅tri x y, z⁆ + ⁅y, tri x z⁆
  /-- Bracket-associator identity for `tri`. -/
  lie_tri (x y z : L) :
    tri ⁅x, y⁆ z = (tri (tri y x) z - tri y (tri x z)) - (tri (tri x y) z - tri x (tri y z))

/-- A post-Lie algebra over `R` is a post-Lie ring `L` with an `R`-bilinear `tri` over
`LieAlgebra R L`. -/
class PostLieAlgebra (R L : Type*) [CommRing R] [PostLieRing L] extends LieAlgebra R L where
  /-- Left `R`-linearity of `PostLieRing.tri`. -/
  smul_tri (r : R) (x y : L) : PostLieRing.tri (r • x) y = r • PostLieRing.tri x y
  /-- Right `R`-linearity of `PostLieRing.tri`. -/
  tri_smul (r : R) (x y : L) : PostLieRing.tri x (r • y) = r • PostLieRing.tri x y

namespace PostLieRing
variable {L : Type*} [PostLieRing L]

/-- Left post-Lie multiplication by `0` vanishes. -/
@[simp, grind =] theorem zero_tri (x : L) : tri 0 x = 0 :=
  (AddMonoidHom.mk' (fun y : L ↦ tri y x) fun y z ↦ add_tri y z x).map_zero

/-- Right post-Lie multiplication by `0` vanishes. -/
@[simp, grind =] theorem tri_zero (x : L) : tri x 0 = 0 :=
  (AddMonoidHom.mk' (tri x) (tri_add x)).map_zero

/-- Subtraction distributes over the left argument of `PostLieRing.tri`. -/
@[simp, grind =] theorem sub_tri (x y z : L) : tri (x - y) z = tri x z - tri y z :=
  eq_sub_of_add_eq (by rw [← add_tri, sub_add_cancel])

/-- Subtraction distributes over the right argument of `PostLieRing.tri`. -/
@[simp, grind =] theorem tri_sub (x y z : L) : tri x (y - z) = tri x y - tri x z :=
  eq_sub_of_add_eq (by rw [← tri_add, sub_add_cancel])

/-- Negation pulls out of the left argument of `PostLieRing.tri`. -/
@[simp, grind =] theorem neg_tri (x y : L) : tri (-x) y = -tri x y := by simpa using sub_tri 0 x y

/-- Negation pulls out of the right argument of `PostLieRing.tri`. -/
@[simp, grind =] theorem tri_neg (x y : L) : tri x (-y) = -tri x y := by simpa using tri_sub x 0 y

/-- The associator `(x ▷ y) ▷ z - x ▷ (y ▷ z)` of `PostLieRing.tri`. -/
def triAssociator (x y z : L) : L := tri (tri x y) z - tri x (tri y z)

/-- Explicit formula for `PostLieRing.triAssociator`. -/
theorem triAssociator_def :
    (triAssociator : L → L → L → L) = fun x y z ↦ tri (tri x y) z - tri x (tri y z) := by rfl

/-- Evaluation formula for `PostLieRing.triAssociator x y z`. -/
@[simp, grind =] theorem triAssociator_apply (x y z : L) :
    triAssociator x y z = tri (tri x y) z - tri x (tri y z) := rfl

/-- Second post-Lie identity expressed in terms of `triAssociator`. -/
theorem lie_tri_eq_triAssociator_sub (x y z : L) :
    tri ⁅x, y⁆ z = triAssociator y x z - triAssociator x y z := lie_tri x y z
end PostLieRing

/-- Type synonym equipping a post-Lie algebra `L` with its sub-adjacent Lie bracket
`{x, y} = ⁅x, y⁆ + x ▷ y - y ▷ x`. -/
def SubAdjacentLie (L : Type*) : Type _ := L

namespace SubAdjacentLie

/-- Canonical equivalence between `L` and `SubAdjacentLie L`. -/
def ofSubAdjacent {L : Type*} : L ≃ SubAdjacentLie L := Equiv.refl L

section Ring
variable {L : Type*} [PostLieRing L]

/-- Additive group structure on `SubAdjacentLie L` inherited from `L`. -/
instance instAddCommGroup : AddCommGroup (SubAdjacentLie L) := inferInstanceAs (AddCommGroup L)

/-- The sub-adjacent Lie bracket `{x, y} = ⁅x, y⁆ + x ▷ y - y ▷ x`. -/
instance instBracket : Bracket (SubAdjacentLie L) (SubAdjacentLie L) where
  bracket x y := ofSubAdjacent (⁅ofSubAdjacent.symm x, ofSubAdjacent.symm y⁆ +
    PostLieRing.tri (ofSubAdjacent.symm x) (ofSubAdjacent.symm y) -
    PostLieRing.tri (ofSubAdjacent.symm y) (ofSubAdjacent.symm x))

/-- The equivalence `ofSubAdjacent.symm` sends `0` to `0`. -/
@[simp, grind =] theorem symm_zero : ofSubAdjacent.symm (0 : SubAdjacentLie L) = 0 := rfl

/-- The equivalence `ofSubAdjacent.symm` preserves addition. -/
@[simp, grind =] theorem symm_add (x y : SubAdjacentLie L) :
    ofSubAdjacent.symm (x + y) = ofSubAdjacent.symm x + ofSubAdjacent.symm y := rfl

/-- The equivalence `ofSubAdjacent.symm` preserves subtraction. -/
@[simp, grind =] theorem symm_sub (x y : SubAdjacentLie L) :
    ofSubAdjacent.symm (x - y) = ofSubAdjacent.symm x - ofSubAdjacent.symm y := rfl

/-- Formula for the sub-adjacent Lie bracket under `ofSubAdjacent.symm`. -/
@[simp, grind =] theorem symm_lie (x y : SubAdjacentLie L) :
    ofSubAdjacent.symm ⁅x, y⁆ = ⁅ofSubAdjacent.symm x, ofSubAdjacent.symm y⁆ +
      PostLieRing.tri (ofSubAdjacent.symm x) (ofSubAdjacent.symm y) -
      PostLieRing.tri (ofSubAdjacent.symm y) (ofSubAdjacent.symm x) := rfl

/-- Every post-Lie ring `L` induces a sub-adjacent Lie ring structure on `SubAdjacentLie L`. -/
instance instLieRing : LieRing (SubAdjacentLie L) where
  add_lie x y z := ofSubAdjacent.symm.injective <| by
    simp only [symm_lie, symm_add, add_lie, PostLieRing.add_tri, PostLieRing.tri_add]; abel
  lie_add x y z := ofSubAdjacent.symm.injective <| by
    simp only [symm_lie, symm_add, lie_add, PostLieRing.add_tri, PostLieRing.tri_add]; abel
  lie_self x := ofSubAdjacent.symm.injective <| by simp [symm_lie]
  leibniz_lie x y z := ofSubAdjacent.symm.injective <| by
    let u := ofSubAdjacent.symm x; let v := ofSubAdjacent.symm y; let w := ofSubAdjacent.symm z
    simp only [symm_lie, symm_add, lie_add, lie_sub, add_lie, sub_lie,
      PostLieRing.tri_add, PostLieRing.tri_sub, PostLieRing.add_tri, PostLieRing.sub_tri]
    have hj := leibniz_lie u v w
    have h1 := PostLieRing.tri_lie u v w; have h2 := PostLieRing.tri_lie v u w
    have h3 := PostLieRing.tri_lie w u v; have h4 := PostLieRing.lie_tri u v w
    have h5 := PostLieRing.lie_tri v w u; have h6 := PostLieRing.lie_tri u w v
    have hs : ⁅v, PostLieRing.tri w u⁆ = -⁅PostLieRing.tri w u, v⁆ := (lie_skew _ _).symm
    grind

variable {R : Type*} [CommRing R] [PostLieAlgebra R L]

/-- `R`-module structure on `SubAdjacentLie L` inherited from `L`. -/
instance instModule : Module R (SubAdjacentLie L) := inferInstanceAs (Module R L)

/-- The equivalence `ofSubAdjacent.symm` preserves scalar multiplication. -/
@[simp, grind =] theorem symm_smul (r : R) (x : SubAdjacentLie L) :
    ofSubAdjacent.symm (r • x) = r • ofSubAdjacent.symm x := rfl

/-- Every post-Lie `R`-algebra `L` equips `SubAdjacentLie L` with a `LieAlgebra R` structure. -/
instance instLieAlgebra : LieAlgebra R (SubAdjacentLie L) where
  lie_smul r x y := ofSubAdjacent.symm.injective <| by
    simp only [symm_lie, symm_smul, lie_smul, PostLieAlgebra.tri_smul, PostLieAlgebra.smul_tri,
      smul_sub, smul_add]
end Ring
end SubAdjacentLie

namespace PostLieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R L : Type*} [CommRing R] [PostLieRing L] [PostLieAlgebra R L]

variable (R L) in
/-- Left post-Lie multiplication `x ↦ (y ↦ x ▷ y)` as an `R`-linear map into `Module.End R L`. -/
def triLinear : L →ₗ[R] Module.End R L :=
  LinearMap.mk₂ R PostLieRing.tri PostLieRing.add_tri PostLieAlgebra.smul_tri
    PostLieRing.tri_add PostLieAlgebra.tri_smul

/-- Applying `triLinear R L x` to `y` computes `PostLieRing.tri x y`. -/
@[simp, grind =] theorem triLinear_apply (x y : L) : triLinear R L x y = PostLieRing.tri x y := rfl

variable (R L) in
/-- Left post-Lie multiplication `x ↦ (y ↦ x ▷ y)` is a Lie algebra homomorphism from
`SubAdjacentLie L` into `Module.End R L`. -/
def triLieHom : SubAdjacentLie L →ₗ⁅R⁆ Module.End R L where
  toFun x := triLinear R L (SubAdjacentLie.ofSubAdjacent.symm x)
  map_add' _ _ := map_add (triLinear R L) _ _
  map_smul' r _ := map_smul (triLinear R L) r _
  map_lie' {x y} := by
    ext z; have h := PostLieRing.lie_tri (SubAdjacentLie.ofSubAdjacent.symm x)
      (SubAdjacentLie.ofSubAdjacent.symm y) z
    simp only [SubAdjacentLie.symm_lie, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply,
      triLinear_apply, LieRing.of_associative_ring_bracket, mul_apply_eq_comp]; grind

/-- Applying `triLieHom R L x` to `y` computes `PostLieRing.tri (ofSubAdjacent.symm x) y`. -/
@[simp, grind =] theorem triLieHom_apply (x : SubAdjacentLie L) (y : L) :
    triLieHom R L x y = PostLieRing.tri (SubAdjacentLie.ofSubAdjacent.symm x) y := rfl
end PostLieAlgebra

/-- Type synonym equipping `A` with the abelian Lie bracket; when `A` is left pre-Lie,
`AbelianLie A` becomes a post-Lie algebra via `x ▷ y = x * y`. -/
def AbelianLie (A : Type*) : Type _ := A

namespace AbelianLie

/-- Canonical equivalence between `A` and `AbelianLie A`. -/
def ofAbelian {A : Type*} : A ≃ AbelianLie A := Equiv.refl A

section Abelian
variable {A : Type*} [AddCommGroup A]

/-- Additive group structure on `AbelianLie A` inherited from `A`. -/
instance instAddCommGroup : AddCommGroup (AbelianLie A) := inferInstanceAs (AddCommGroup A)

/-- Zero Lie bracket on `AbelianLie A`. -/
instance instBracket : Bracket (AbelianLie A) (AbelianLie A) := ⟨fun _ _ ↦ 0⟩

/-- The Lie bracket on `AbelianLie A` is identically zero. -/
@[simp, grind =] theorem lie_eq_zero (x y : AbelianLie A) : ⁅x, y⁆ = 0 := rfl

/-- Abelian Lie ring structure on `AbelianLie A`. -/
instance instLieRing : LieRing (AbelianLie A) :=
  ⟨fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ ↦ rfl, fun _ _ _ ↦ by simp⟩

/-- The Lie bracket on `AbelianLie A` is abelian. -/
instance instIsLieAbelian : IsLieAbelian (AbelianLie A) := ⟨fun _ _ ↦ rfl⟩

variable {R : Type*} [CommRing R] [Module R A]

/-- `R`-module structure on `AbelianLie A` inherited from `A`. -/
instance instModule : Module R (AbelianLie A) := inferInstanceAs (Module R A)

/-- Abelian `LieAlgebra R` structure on `AbelianLie A`. -/
instance instLieAlgebra : LieAlgebra R (AbelianLie A) := ⟨fun _ _ _ ↦ (smul_zero _).symm⟩
end Abelian

section PreLie
variable {R A : Type*} [CommRing R] [LeftPreLieRing A]

/-- Every left pre-Lie ring `A` with zero initial Lie bracket is post-Lie (`tri x y = x * y`). -/
instance instPostLieRing : PostLieRing (AbelianLie A) where
  tri x y := ofAbelian (ofAbelian.symm x * ofAbelian.symm y)
  add_tri x y z := add_mul (ofAbelian.symm x) (ofAbelian.symm y) (ofAbelian.symm z)
  tri_add x y z := mul_add (ofAbelian.symm x) (ofAbelian.symm y) (ofAbelian.symm z)
  tri_lie x _ _ := by
    change ofAbelian (ofAbelian.symm x * ofAbelian.symm (0 : AbelianLie A)) = 0 + 0
    have hz : ofAbelian.symm (0 : AbelianLie A) = 0 := rfl
    rw [hz, mul_zero, zero_add]; rfl
  lie_tri x y z := by
    let u := ofAbelian.symm x; let v := ofAbelian.symm y; let w := ofAbelian.symm z
    have h := LeftPreLieRing.assoc_symm u v w; simp only [associator_apply] at h
    change (0 : A) * w = ((v * u) * w - v * (u * w)) - ((u * v) * w - u * (v * w))
    rw [zero_mul]; grind

/-- The post-Lie operation on `AbelianLie A` recovers the left pre-Lie multiplication under
`ofAbelian.symm`. -/
@[simp, grind =] theorem symm_tri (x y : AbelianLie A) :
    ofAbelian.symm (PostLieRing.tri x y) = ofAbelian.symm x * ofAbelian.symm y := rfl

/-- Every left pre-Lie `R`-algebra `A` with zero initial Lie bracket forms a `PostLieAlgebra R`. -/
instance instPostLieAlgebra [LeftPreLieAlgebra R A] : PostLieAlgebra R (AbelianLie A) :=
  ⟨fun r x y ↦ smul_mul_assoc r (ofAbelian.symm x) (ofAbelian.symm y),
    fun r x y ↦ mul_smul_comm r (ofAbelian.symm x) (ofAbelian.symm y)⟩
end PreLie
end AbelianLie
