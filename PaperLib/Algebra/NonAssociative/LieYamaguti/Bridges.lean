module

public import PaperLib.Algebra.NonAssociative.LieYamaguti.Ideal
public import PaperLib.Geometry.Lie.ReductiveConnection

/-!
# Lie, Reductive Decomposition, and Separating Bridges for Lie-Yamaguti Algebras

This module complements `PaperLib.Algebra.NonAssociative.LieYamaguti.Basic` (which supplies the
trivial, zero-ternary Lie algebra, and Lie triple system bridges) with three additional canonical
constructions on the bundled carrier `LieYamaguti.Algebra R G`:

1. **Nested-bracket Lie algebra bridge**: `LieYamaguti.Algebra.ofLieAlgebraNested`, equipping any
   Lie `R`-algebra `G` with `[x, y] = ⁅x, y⁆` and `{x, y, z} = ⁅⁅x, y⁆, z⁆`.
2. **Reductive Lie decomposition bridge (Nomizu / Kinyon–Weinstein)**:
   `LieYamaguti.Algebra.ofReductiveDecomposition`, equipping the reductive complement `P` of a
   reductive decomposition `L = H ⊕ P` with `[p, q] = h.torsionMap p q` and
   `{p, q, r} = -h.isotropyRep (h.curvatureMap p q) r = h.isotropyRep (h.projLeft ⁅p, q⁆) r`,
   recovering zero binary bracket and the canonical symmetric-pair Lie triple system when the
   decomposition is symmetric.
3. **Four-dimensional non-Lie-induced separating witness**: `LieYamaguti.FourDimNonLie`, a
   4-dimensional free `R`-module equipped with `FourDimNonLie.algebra R` whose center is
   `span_R {e₃, e₄}` over every commutative ring `R`, whose derived ideal lies in its center, and
   which satisfies `{e₁, e₂, e₁} = e₄ ≠ 0 = [[e₁, e₂], e₁]` over every nontrivial commutative
   ring `R` (ruling out both `Algebra.ofLieAlgebra` and `Algebra.ofLieAlgebraNested`).

All results are proved under standard Lean axioms.

## Main declarations

- `LieYamaguti.Algebra.ofLieAlgebraNested`,
  `LieYamaguti.Algebra.ofLieAlgebraNested_bracket_apply`,
  `LieYamaguti.Algebra.ofLieAlgebraNested_triple_apply`.
- `LieYamaguti.Algebra.ofReductiveDecomposition`,
  `LieYamaguti.Algebra.ofReductiveDecomposition_bracket_apply`,
  `LieYamaguti.Algebra.ofReductiveDecomposition_triple_apply`,
  `LieYamaguti.Algebra.ofReductiveDecomposition_bracket_eq_zero_of_isSymmetric`,
  `LieYamaguti.Algebra.ofReductiveDecomposition_triple_of_isSymmetric`.
- `LieYamaguti.FourDimNonLie`, `LieYamaguti.FourDimNonLie.algebra`,
  `LieYamaguti.FourDimNonLie.mem_center_iff`, `LieYamaguti.FourDimNonLie.derived_le_center`,
  `LieYamaguti.FourDimNonLie.bracket_bracket_eq_zero`,
  `LieYamaguti.FourDimNonLie.triple_e₁_e₂_e₁_ne_zero`,
  `LieYamaguti.FourDimNonLie.triple_ne_nested_bracket`.

## References

* Jia Zhao, Senrong Xu, Yu Qiao, *Post Lie-Yamaguti algebras, relative Rota-Baxter operators of
  nonzero weights, and their deformations*, arXiv:2304.06324 (2023) (source licensed under CC BY
  4.0).
-/

public section

universe u v

namespace LieYamaguti

/-! ### 1. Nested-bracket Lie algebra bridge -/

namespace Algebra

section NestedLie

private lemma lie_jacobi_left {G : Type v} [LieRing G] (x y z : G) :
    ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0 := by
  have h := congrArg Neg.neg (lie_jacobi x y z)
  rw [neg_zero] at h
  rw [← h, ← lie_skew z ⁅x, y⁆, ← lie_skew x ⁅y, z⁆, ← lie_skew y ⁅z, x⁆]
  abel

/-- Canonical nested-bracket Lie-Yamaguti algebra structure on any Lie `R`-algebra `G`, with
binary bracket `[x, y] = ⁅x, y⁆` and ternary bracket `{x, y, z} = ⁅⁅x, y⁆, z⁆`. -/
def ofLieAlgebraNested (R : Type u) (G : Type v) [CommRing R] [LieRing G] [LieAlgebra R G] :
    Algebra R G where
  bracket := LieAlgebra.lieBracket R G
  triple := LinearMap.mk₂ R (fun x y : G ↦ LieAlgebra.lieBracket R G ⁅x, y⁆)
    (fun _ _ _ ↦ by ext _; simp [add_lie])
    (fun _ _ _ ↦ by ext _; simp [smul_lie])
    (fun _ _ _ ↦ by ext _; simp [lie_add])
    (fun _ _ _ ↦ by ext _; simp [lie_smul])
  bracket_skew x y := by simp [lie_skew]
  triple_skew_left x y z := by
    change ⁅⁅x, y⁆, z⁆ = -⁅⁅y, x⁆, z⁆
    rw [← lie_skew y x, neg_lie, neg_neg]
  jacobi_add_triple x y z := by
    change ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ +
      (⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆) = 0
    rw [lie_jacobi_left x y z, add_zero]
  triple_bracket_cycle x y z w := by
    change ⁅⁅⁅x, y⁆, z⁆, w⁆ + ⁅⁅⁅y, z⁆, x⁆, w⁆ + ⁅⁅⁅z, x⁆, y⁆, w⁆ = 0
    have hw := congrArg (fun u ↦ ⁅u, w⁆) (lie_jacobi_left x y z)
    simpa only [add_lie, zero_lie] using hw
  triple_bracket_right x y u v := by
    change ⁅⁅x, y⁆, ⁅u, v⁆⁆ = ⁅⁅⁅x, y⁆, u⁆, v⁆ + ⁅u, ⁅⁅x, y⁆, v⁆⁆
    exact leibniz_lie ⁅x, y⁆ u v
  triple_triple u v x y z := by
    change ⁅⁅u, v⁆, ⁅⁅x, y⁆, z⁆⁆ =
      ⁅⁅⁅⁅u, v⁆, x⁆, y⁆, z⁆ + ⁅⁅x, ⁅⁅u, v⁆, y⁆⁆, z⁆ + ⁅⁅x, y⁆, ⁅⁅u, v⁆, z⁆⁆
    rw [leibniz_lie ⁅u, v⁆ ⁅x, y⁆ z, leibniz_lie ⁅u, v⁆ x y, add_lie]

variable {R : Type u} {G : Type v} [CommRing R] [LieRing G] [LieAlgebra R G]

/-- Definitional equality for the binary bracket of `Algebra.ofLieAlgebraNested R G`. -/
theorem ofLieAlgebraNested_bracket :
    (ofLieAlgebraNested R G).bracket = LieAlgebra.lieBracket R G := by rfl

/-- Evaluating the binary bracket of `Algebra.ofLieAlgebraNested R G` recovers `⁅x, y⁆`. -/
@[simp, grind =] theorem ofLieAlgebraNested_bracket_apply (x y : G) :
    (ofLieAlgebraNested R G).bracket x y = ⁅x, y⁆ := by rfl

/-- Evaluating the ternary bracket of `Algebra.ofLieAlgebraNested R G` recovers `⁅⁅x, y⁆, z⁆`. -/
@[simp, grind =] theorem ofLieAlgebraNested_triple_apply (x y z : G) :
    (ofLieAlgebraNested R G).triple x y z = ⁅⁅x, y⁆, z⁆ := by rfl

end NestedLie

/-! ### 2. Reductive Lie algebra decomposition bridge (Nomizu / Kinyon–Weinstein) -/

section Reductive

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]
variable {H : LieSubalgebra R L} {P : Submodule R L}

private lemma redTriple_eq (h : LieAlgebra.IsReductiveDecomposition H P) (p q r : P) :
    -h.isotropyRep (h.curvatureMap p q) r = h.isotropyRep (h.projLeft ⁅(p : L), (q : L)⁆) r := by
  rw [h.curvatureMap_apply, map_neg, LinearMap.neg_apply, neg_neg]

private lemma redTriple_coe (h : LieAlgebra.IsReductiveDecomposition H P) (p q r : P) :
    ((-h.isotropyRep (h.curvatureMap p q) r : P) : L) =
      ⁅(h.projLeft ⁅(p : L), (q : L)⁆ : L), (r : L)⁆ := by
  rw [redTriple_eq, h.coe_isotropyRep_apply]

private lemma lie_split_red (h : LieAlgebra.IsReductiveDecomposition H P) (x y z : P) :
    ⁅⁅(x : L), (y : L)⁆, (z : L)⁆ =
      (h.torsionMap (h.torsionMap x y) z : L) +
        (h.projLeft ⁅(h.torsionMap x y : L), (z : L)⁆ : L) +
        ((-h.isotropyRep (h.curvatureMap x y) z : P) : L) := by
  have hxy := h.projLeft_add_projRight ⁅(x : L), (y : L)⁆
  rw [← h.torsionMap_apply x y] at hxy
  have hbr := h.projLeft_add_projRight ⁅(h.torsionMap x y : L), (z : L)⁆
  rw [← h.torsionMap_apply] at hbr
  have hbr' : ⁅(h.torsionMap x y : L), (z : L)⁆ =
      (h.torsionMap (h.torsionMap x y) z : L) +
        (h.projLeft ⁅(h.torsionMap x y : L), (z : L)⁆ : L) := by
    rw [add_comm]; exact hbr.symm
  conv_lhs => rw [← hxy, add_lie, ← redTriple_coe, hbr']
  abel

private lemma cyclic_split_red (h : LieAlgebra.IsReductiveDecomposition H P) (x y z : P) :
    (((h.torsionMap (h.torsionMap x y) z +
        h.torsionMap (h.torsionMap y z) x +
        h.torsionMap (h.torsionMap z x) y +
        ((-h.isotropyRep (h.curvatureMap x y) z) +
          (-h.isotropyRep (h.curvatureMap y z) x) +
          (-h.isotropyRep (h.curvatureMap z x) y)) : P) : L) = 0) ∧
      ((h.projLeft ⁅(h.torsionMap x y : L), (z : L)⁆ : H) : L) +
        ((h.projLeft ⁅(h.torsionMap y z : L), (x : L)⁆ : H) : L) +
        ((h.projLeft ⁅(h.torsionMap z x : L), (y : L)⁆ : H) : L) = 0 := by
  have hj' := lie_jacobi_left (x : L) (y : L) (z : L)
  have h1 := lie_split_red h x y z
  have h2 := lie_split_red h y z x
  have h3 := lie_split_red h z x y
  set pPart : P :=
    h.torsionMap (h.torsionMap x y) z +
      h.torsionMap (h.torsionMap y z) x +
      h.torsionMap (h.torsionMap z x) y +
      ((-h.isotropyRep (h.curvatureMap x y) z) +
        (-h.isotropyRep (h.curvatureMap y z) x) +
        (-h.isotropyRep (h.curvatureMap z x) y))
  have hsum : (pPart : L) =
      -((h.projLeft ⁅(h.torsionMap x y : L), (z : L)⁆ : L) +
        (h.projLeft ⁅(h.torsionMap y z : L), (x : L)⁆ : L) +
        (h.projLeft ⁅(h.torsionMap z x : L), (y : L)⁆ : L)) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← hj', h1, h2, h3]
    simp only [pPart, Submodule.coe_add]
    abel
  have hmemH : (pPart : L) ∈ H := by
    rw [hsum]
    exact H.neg_mem (H.add_mem
      (H.add_mem (h.projLeft _).property (h.projLeft _).property) (h.projLeft _).property)
  have hzero : (pPart : L) = 0 :=
    (Submodule.disjoint_def.mp h.isCompl.disjoint) _ hmemH pPart.property
  refine ⟨hzero, ?_⟩
  rw [hzero] at hsum
  exact neg_eq_zero.mp hsum.symm

/-- **Nomizu–Kinyon–Weinstein construction**: the reductive complement `P` of a reductive Lie
algebra decomposition `L = H ⊕ P` carries a canonical Lie-Yamaguti algebra structure with binary
bracket `[p, q] = h.torsionMap p q = h.projRight ⁅p, q⁆` and ternary bracket
`{p, q, r} = -h.isotropyRep (h.curvatureMap p q) r = h.isotropyRep (h.projLeft ⁅p, q⁆) r`. -/
noncomputable def ofReductiveDecomposition (h : LieAlgebra.IsReductiveDecomposition H P) :
    Algebra R P where
  bracket := h.torsionMap
  triple := LinearMap.mk₂ R (fun p q : P ↦ -h.isotropyRep (h.curvatureMap p q))
    (fun _ _ _ ↦ by ext _; simp; abel)
    (fun _ _ _ ↦ by ext _; simp)
    (fun _ _ _ ↦ by ext _; simp)
    (fun _ _ _ ↦ by ext _; simp)
  bracket_skew p q := h.torsionMap_skew p q
  triple_skew_left p q r := by
    change -h.isotropyRep (h.curvatureMap p q) r = -(-h.isotropyRep (h.curvatureMap q p) r)
    rw [h.curvatureMap_skew p q, map_neg, LinearMap.neg_apply]
  jacobi_add_triple x y z := Subtype.ext (by
    have hc := (cyclic_split_red h x y z).1
    simpa only [LinearMap.mk₂_apply, LinearMap.neg_apply, Submodule.coe_add,
      Submodule.coe_zero] using hc)
  triple_bracket_cycle x y z w := Subtype.ext (by
    change ((-h.isotropyRep (h.curvatureMap (h.torsionMap x y) z) w : P) : L) +
      ((-h.isotropyRep (h.curvatureMap (h.torsionMap y z) x) w : P) : L) +
      ((-h.isotropyRep (h.curvatureMap (h.torsionMap z x) y) w : P) : L) = 0
    simp only [redTriple_coe]
    have hbr := congrArg (fun u ↦ ⁅u, (w : L)⁆) (cyclic_split_red h x y z).2
    simpa only [add_lie, zero_lie] using hbr)
  triple_bracket_right x y u v := by
    change -h.isotropyRep (h.curvatureMap x y) (h.torsionMap u v) =
      h.torsionMap (-h.isotropyRep (h.curvatureMap x y) u) v +
        h.torsionMap u (-h.isotropyRep (h.curvatureMap x y) v)
    simp only [redTriple_eq]
    exact h.isotropyRep_torsionMap _ u v
  triple_triple u v x y z := Subtype.ext (by
    change ((-h.isotropyRep (h.curvatureMap u v)
        (-h.isotropyRep (h.curvatureMap x y) z) : P) : L) =
      ((-h.isotropyRep (h.curvatureMap (-h.isotropyRep (h.curvatureMap u v) x) y) z : P) : L) +
      ((-h.isotropyRep (h.curvatureMap x (-h.isotropyRep (h.curvatureMap u v) y)) z : P) : L) +
      ((-h.isotropyRep (h.curvatureMap x y) (-h.isotropyRep (h.curvatureMap u v) z) : P) : L)
    simp only [redTriple_coe]
    set a := h.projLeft ⁅(u : L), (v : L)⁆
    set b := h.projLeft ⁅(x : L), (y : L)⁆
    have hc := congrArg (fun w : H ↦ (w : L)) (h.lie_curvatureMap a x y)
    simp only [h.curvatureMap_apply, LieSubalgebra.coe_bracket, AddMemClass.coe_add,
      NegMemClass.coe_neg, lie_neg, LieAlgebra.IsReductiveDecomposition.coe_isotropyRep_apply] at hc
    have hct := congrArg (fun w ↦ ⁅w, (z : L)⁆) hc
    simp only [neg_lie, add_lie] at hct
    have hct' : ⁅⁅(a : L), (b : L)⁆, (z : L)⁆ =
        ⁅(h.projLeft ⁅⁅(a : L), (x : L)⁆, (y : L)⁆ : L), (z : L)⁆ +
          ⁅(h.projLeft ⁅(x : L), ⁅(a : L), (y : L)⁆⁆ : L), (z : L)⁆ :=
      neg_inj.mp (by rw [neg_add]; exact hct)
    rw [leibniz_lie (a : L) (b : L) (z : L), hct'])

/-- Definitional equality for the binary bracket of `Algebra.ofReductiveDecomposition h`. -/
theorem ofReductiveDecomposition_bracket (h : LieAlgebra.IsReductiveDecomposition H P) :
    (ofReductiveDecomposition h).bracket = h.torsionMap := by rfl

/-- Evaluating the binary bracket of `Algebra.ofReductiveDecomposition h` recovers
`h.torsionMap p q`. -/
@[simp, grind =] theorem ofReductiveDecomposition_bracket_apply
    (h : LieAlgebra.IsReductiveDecomposition H P) (p q : P) :
    (ofReductiveDecomposition h).bracket p q = h.torsionMap p q := by rfl

/-- Evaluating the ternary bracket of `Algebra.ofReductiveDecomposition h` recovers
`-h.isotropyRep (h.curvatureMap p q) r`. -/
@[simp, grind =] theorem ofReductiveDecomposition_triple_apply
    (h : LieAlgebra.IsReductiveDecomposition H P) (p q r : P) :
    (ofReductiveDecomposition h).triple p q r = -h.isotropyRep (h.curvatureMap p q) r := by rfl

/-- Equivalent form of the ternary bracket of `Algebra.ofReductiveDecomposition h` in terms of
`h.projLeft`. -/
theorem ofReductiveDecomposition_triple_eq_projLeft
    (h : LieAlgebra.IsReductiveDecomposition H P) (p q r : P) :
    (ofReductiveDecomposition h).triple p q r =
      h.isotropyRep (h.projLeft ⁅(p : L), (q : L)⁆) r := by
  rw [ofReductiveDecomposition_triple_apply, redTriple_eq]

/-- For a symmetric Lie decomposition, the induced Nomizu–Kinyon–Weinstein binary bracket vanishes
identically. -/
theorem ofReductiveDecomposition_bracket_eq_zero_of_isSymmetric
    (hs : LieAlgebra.IsSymmetricDecomposition H P) (p q : P) :
    (ofReductiveDecomposition hs.isReductiveDecomposition).bracket p q = 0 := by
  simp [hs.isReductiveDecomposition.torsionMap_eq_zero_iff_isSymmetricDecomposition.mpr hs]

/-- For a symmetric Lie decomposition, the induced Nomizu–Kinyon–Weinstein ternary bracket
coincides with `IsSymmetricDecomposition.lieTriple`. -/
theorem ofReductiveDecomposition_triple_of_isSymmetric
    (hs : LieAlgebra.IsSymmetricDecomposition H P) (p q r : P) :
    (ofReductiveDecomposition hs.isReductiveDecomposition).triple p q r =
      hs.lieTriple p q r := by
  apply Subtype.ext
  rw [ofReductiveDecomposition_triple_eq_projLeft,
    hs.isReductiveDecomposition.coe_isotropyRep_apply, hs.coe_lieTriple_apply]
  have heq : hs.isReductiveDecomposition.projLeft ⁅(p : L), (q : L)⁆ =
      ⟨⁅(p : L), (q : L)⁆, hs.lie_mem_left p.property q.property⟩ :=
    hs.isReductiveDecomposition.projLeft_apply_of_mem_left (hs.lie_mem_left p.property q.property)
  exact congrArg (fun a : H ↦ ⁅(a : L), (r : L)⁆) heq

end Reductive

end Algebra

/-! ### 3. Four-dimensional non-Lie-induced Lie-Yamaguti algebra witness -/

/-- Four-dimensional free `R`-module `R⁴` carrying the standard non-Lie-induced Lie-Yamaguti
algebra with basis `{e₁, e₂, e₃, e₄}` and nonzero brackets `[e₁, e₂] = 2 e₄` and
`{e₁, e₂, e₁} = e₄`. -/
@[ext]
structure FourDimNonLie (R : Type u) where
  /-- Coordinate along `e₁`. -/
  c₁ : R
  /-- Coordinate along `e₂`. -/
  c₂ : R
  /-- Coordinate along `e₃`. -/
  c₃ : R
  /-- Coordinate along `e₄`. -/
  c₄ : R

namespace FourDimNonLie

section Operations

variable {R : Type u}

/-- Construct an element of `FourDimNonLie R` from its four coordinates. -/
def ofCoords (x₁ x₂ x₃ x₄ : R) : FourDimNonLie R := ⟨x₁, x₂, x₃, x₄⟩

/-- First coordinate of `ofCoords x₁ x₂ x₃ x₄`. -/
@[simp] theorem ofCoords_c₁ (x₁ x₂ x₃ x₄ : R) : (ofCoords x₁ x₂ x₃ x₄).c₁ = x₁ := by rfl

/-- Second coordinate of `ofCoords x₁ x₂ x₃ x₄`. -/
@[simp] theorem ofCoords_c₂ (x₁ x₂ x₃ x₄ : R) : (ofCoords x₁ x₂ x₃ x₄).c₂ = x₂ := by rfl

/-- Third coordinate of `ofCoords x₁ x₂ x₃ x₄`. -/
@[simp] theorem ofCoords_c₃ (x₁ x₂ x₃ x₄ : R) : (ofCoords x₁ x₂ x₃ x₄).c₃ = x₃ := by rfl

/-- Fourth coordinate of `ofCoords x₁ x₂ x₃ x₄`. -/
@[simp] theorem ofCoords_c₄ (x₁ x₂ x₃ x₄ : R) : (ofCoords x₁ x₂ x₃ x₄).c₄ = x₄ := by rfl

/-- Additive commutative group structure on `FourDimNonLie R`. -/
instance instAddCommGroup [CommRing R] : AddCommGroup (FourDimNonLie R) :=
  ({ toFun := fun x ↦ (x.c₁, x.c₂, x.c₃, x.c₄)
     invFun := fun p ↦ ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
     left_inv := fun _ ↦ rfl
     right_inv := fun _ ↦ rfl } :
    FourDimNonLie R ≃ R × R × R × R).addCommGroup

/-- Inhabited instance on `FourDimNonLie R`. -/
instance instInhabited [CommRing R] : Inhabited (FourDimNonLie R) := ⟨0⟩

/-- `R`-module structure on `FourDimNonLie R`. -/
instance instModule [CommRing R] : Module R (FourDimNonLie R) :=
  ({ toFun := fun x ↦ (x.c₁, x.c₂, x.c₃, x.c₄)
     invFun := fun p ↦ ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
     left_inv := fun _ ↦ rfl
     right_inv := fun _ ↦ rfl
     map_add' := fun _ _ ↦ rfl } :
    FourDimNonLie R ≃+ R × R × R × R).module R

/-- First coordinate of `0 : FourDimNonLie R`. -/
@[simp] theorem zero_c₁ [CommRing R] : (0 : FourDimNonLie R).c₁ = 0 := by rfl

/-- Second coordinate of `0 : FourDimNonLie R`. -/
@[simp] theorem zero_c₂ [CommRing R] : (0 : FourDimNonLie R).c₂ = 0 := by rfl

/-- Third coordinate of `0 : FourDimNonLie R`. -/
@[simp] theorem zero_c₃ [CommRing R] : (0 : FourDimNonLie R).c₃ = 0 := by rfl

/-- Fourth coordinate of `0 : FourDimNonLie R`. -/
@[simp] theorem zero_c₄ [CommRing R] : (0 : FourDimNonLie R).c₄ = 0 := by rfl

/-- First coordinate of `x + y`. -/
@[simp] theorem add_c₁ [CommRing R] (x y : FourDimNonLie R) : (x + y).c₁ = x.c₁ + y.c₁ := by rfl

/-- Second coordinate of `x + y`. -/
@[simp] theorem add_c₂ [CommRing R] (x y : FourDimNonLie R) : (x + y).c₂ = x.c₂ + y.c₂ := by rfl

/-- Third coordinate of `x + y`. -/
@[simp] theorem add_c₃ [CommRing R] (x y : FourDimNonLie R) : (x + y).c₃ = x.c₃ + y.c₃ := by rfl

/-- Fourth coordinate of `x + y`. -/
@[simp] theorem add_c₄ [CommRing R] (x y : FourDimNonLie R) : (x + y).c₄ = x.c₄ + y.c₄ := by rfl

/-- First coordinate of `-x`. -/
@[simp] theorem neg_c₁ [CommRing R] (x : FourDimNonLie R) : (-x).c₁ = -x.c₁ := by rfl

/-- Second coordinate of `-x`. -/
@[simp] theorem neg_c₂ [CommRing R] (x : FourDimNonLie R) : (-x).c₂ = -x.c₂ := by rfl

/-- Third coordinate of `-x`. -/
@[simp] theorem neg_c₃ [CommRing R] (x : FourDimNonLie R) : (-x).c₃ = -x.c₃ := by rfl

/-- Fourth coordinate of `-x`. -/
@[simp] theorem neg_c₄ [CommRing R] (x : FourDimNonLie R) : (-x).c₄ = -x.c₄ := by rfl

/-- First coordinate of `x - y`. -/
@[simp] theorem sub_c₁ [CommRing R] (x y : FourDimNonLie R) : (x - y).c₁ = x.c₁ - y.c₁ := by rfl

/-- Second coordinate of `x - y`. -/
@[simp] theorem sub_c₂ [CommRing R] (x y : FourDimNonLie R) : (x - y).c₂ = x.c₂ - y.c₂ := by rfl

/-- Third coordinate of `x - y`. -/
@[simp] theorem sub_c₃ [CommRing R] (x y : FourDimNonLie R) : (x - y).c₃ = x.c₃ - y.c₃ := by rfl

/-- Fourth coordinate of `x - y`. -/
@[simp] theorem sub_c₄ [CommRing R] (x y : FourDimNonLie R) : (x - y).c₄ = x.c₄ - y.c₄ := by rfl

/-- First coordinate of `r • x`. -/
@[simp] theorem smul_c₁ [CommRing R] (r : R) (x : FourDimNonLie R) :
    (r • x).c₁ = r • x.c₁ := by rfl

/-- Second coordinate of `r • x`. -/
@[simp] theorem smul_c₂ [CommRing R] (r : R) (x : FourDimNonLie R) :
    (r • x).c₂ = r • x.c₂ := by rfl

/-- Third coordinate of `r • x`. -/
@[simp] theorem smul_c₃ [CommRing R] (r : R) (x : FourDimNonLie R) :
    (r • x).c₃ = r • x.c₃ := by rfl

/-- Fourth coordinate of `r • x`. -/
@[simp] theorem smul_c₄ [CommRing R] (r : R) (x : FourDimNonLie R) :
    (r • x).c₄ = r • x.c₄ := by rfl

/-- Standard basis vector `e₁ = (1, 0, 0, 0)`. -/
def e₁ [Zero R] [One R] : FourDimNonLie R := ofCoords 1 0 0 0

/-- Standard basis vector `e₂ = (0, 1, 0, 0)`. -/
def e₂ [Zero R] [One R] : FourDimNonLie R := ofCoords 0 1 0 0

/-- Standard basis vector `e₃ = (0, 0, 1, 0)`. -/
def e₃ [Zero R] [One R] : FourDimNonLie R := ofCoords 0 0 1 0

/-- Standard basis vector `e₄ = (0, 0, 0, 1)`. -/
def e₄ [Zero R] [One R] : FourDimNonLie R := ofCoords 0 0 0 1

/-- First coordinate of `e₁`. -/
@[simp] theorem e₁_c₁ [Zero R] [One R] : (e₁ : FourDimNonLie R).c₁ = 1 := by rfl

/-- Second coordinate of `e₁`. -/
@[simp] theorem e₁_c₂ [Zero R] [One R] : (e₁ : FourDimNonLie R).c₂ = 0 := by rfl

/-- Third coordinate of `e₁`. -/
@[simp] theorem e₁_c₃ [Zero R] [One R] : (e₁ : FourDimNonLie R).c₃ = 0 := by rfl

/-- Fourth coordinate of `e₁`. -/
@[simp] theorem e₁_c₄ [Zero R] [One R] : (e₁ : FourDimNonLie R).c₄ = 0 := by rfl

/-- First coordinate of `e₂`. -/
@[simp] theorem e₂_c₁ [Zero R] [One R] : (e₂ : FourDimNonLie R).c₁ = 0 := by rfl

/-- Second coordinate of `e₂`. -/
@[simp] theorem e₂_c₂ [Zero R] [One R] : (e₂ : FourDimNonLie R).c₂ = 1 := by rfl

/-- Third coordinate of `e₂`. -/
@[simp] theorem e₂_c₃ [Zero R] [One R] : (e₂ : FourDimNonLie R).c₃ = 0 := by rfl

/-- Fourth coordinate of `e₂`. -/
@[simp] theorem e₂_c₄ [Zero R] [One R] : (e₂ : FourDimNonLie R).c₄ = 0 := by rfl

/-- First coordinate of `e₃`. -/
@[simp] theorem e₃_c₁ [Zero R] [One R] : (e₃ : FourDimNonLie R).c₁ = 0 := by rfl

/-- Second coordinate of `e₃`. -/
@[simp] theorem e₃_c₂ [Zero R] [One R] : (e₃ : FourDimNonLie R).c₂ = 0 := by rfl

/-- Third coordinate of `e₃`. -/
@[simp] theorem e₃_c₃ [Zero R] [One R] : (e₃ : FourDimNonLie R).c₃ = 1 := by rfl

/-- Fourth coordinate of `e₃`. -/
@[simp] theorem e₃_c₄ [Zero R] [One R] : (e₃ : FourDimNonLie R).c₄ = 0 := by rfl

/-- First coordinate of `e₄`. -/
@[simp] theorem e₄_c₁ [Zero R] [One R] : (e₄ : FourDimNonLie R).c₁ = 0 := by rfl

/-- Second coordinate of `e₄`. -/
@[simp] theorem e₄_c₂ [Zero R] [One R] : (e₄ : FourDimNonLie R).c₂ = 0 := by rfl

/-- Third coordinate of `e₄`. -/
@[simp] theorem e₄_c₃ [Zero R] [One R] : (e₄ : FourDimNonLie R).c₃ = 0 := by rfl

/-- Fourth coordinate of `e₄`. -/
@[simp] theorem e₄_c₄ [Zero R] [One R] : (e₄ : FourDimNonLie R).c₄ = 1 := by rfl

/-- Bundled Lie-Yamaguti algebra structure on `FourDimNonLie R` defined by
`[x, y] = (0, 0, 0, 2 (x₁ y₂ - x₂ y₁))` and `{x, y, z} = (0, 0, 0, (x₁ y₂ - x₂ y₁) z₁)`. -/
def algebra (R : Type u) [CommRing R] : Algebra R (FourDimNonLie R) where
  bracket := LinearMap.mk₂ R (fun x y : FourDimNonLie R ↦
      ⟨0, 0, 0, 2 * (x.c₁ * y.c₂ - x.c₂ * y.c₁)⟩)
    (fun _ _ _ ↦ by ext <;> simp; ring)
    (fun _ _ _ ↦ by ext <;> simp [smul_eq_mul]; ring)
    (fun _ _ _ ↦ by ext <;> simp; ring)
    (fun _ _ _ ↦ by ext <;> simp [smul_eq_mul]; ring)
  triple := LinearMap.mk₂ R
    (fun x y : FourDimNonLie R ↦
      { toFun := fun z : FourDimNonLie R ↦ ⟨0, 0, 0, (x.c₁ * y.c₂ - x.c₂ * y.c₁) * z.c₁⟩
        map_add' := fun _ _ ↦ by ext <;> simp; ring
        map_smul' := fun _ _ ↦ by ext <;> simp [smul_eq_mul]; ring })
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp; ring)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp [smul_eq_mul]; ring)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp; ring)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp [smul_eq_mul]; ring)
  bracket_skew _ _ := by ext <;> simp; ring
  triple_skew_left _ _ _ := by ext <;> simp; ring
  jacobi_add_triple _ _ _ := by ext <;> simp; ring
  triple_bracket_cycle _ _ _ _ := by ext <;> simp
  triple_bracket_right _ _ _ _ := by ext <;> simp
  triple_triple _ _ _ _ _ := by ext <;> simp

/-- Evaluating the binary bracket of `FourDimNonLie.algebra R`. -/
@[simp, grind =] theorem algebra_bracket_apply [CommRing R] (x y : FourDimNonLie R) :
    (algebra R).bracket x y = ⟨0, 0, 0, 2 * (x.c₁ * y.c₂ - x.c₂ * y.c₁)⟩ := by rfl

/-- Evaluating the ternary bracket of `FourDimNonLie.algebra R`. -/
@[simp, grind =] theorem algebra_triple_apply [CommRing R] (x y z : FourDimNonLie R) :
    (algebra R).triple x y z = ⟨0, 0, 0, (x.c₁ * y.c₂ - x.c₂ * y.c₁) * z.c₁⟩ := by rfl

/-- When `2` is a non-zero-divisor in `R`, the center of `FourDimNonLie.algebra R` is spanned by
`{e₃, e₄}` (`c₁ = 0` and `c₂ = 0`). -/
theorem mem_center_iff [CommRing R] (h2 : ∀ r : R, 2 * r = 0 → r = 0) (x : FourDimNonLie R) :
    x ∈ (algebra R).center ↔ x.c₁ = 0 ∧ x.c₂ = 0 := by
  rw [Algebra.mem_center_iff]
  refine ⟨fun ⟨hbr, _, _⟩ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2'⟩ ↦ ⟨?_, ?_, ?_⟩⟩
  · have hb₂ := congrArg FourDimNonLie.c₄ (hbr e₂)
    simp only [algebra_bracket_apply, e₂_c₁, e₂_c₂, mul_one, mul_zero, sub_zero, zero_c₄] at hb₂
    exact h2 x.c₁ hb₂
  · have hb₁ := congrArg FourDimNonLie.c₄ (hbr e₁)
    simp only [algebra_bracket_apply, e₁_c₁, e₁_c₂, mul_zero, mul_one, zero_sub, zero_c₄,
      mul_neg, neg_eq_zero] at hb₁
    exact h2 x.c₂ hb₁
  · intro y; ext <;> simp [h1, h2']
  · intro y z; ext <;> simp [h1, h2']
  · intro y z; ext <;> simp [h1]

/-- Over every commutative ring `R`, the derived ideal of `FourDimNonLie.algebra R` is contained in
its center (so `FourDimNonLie.algebra R` is 2-step nilpotent). -/
theorem derived_le_center [CommRing R] : (algebra R).derived ≤ (algebra R).center := by
  rw [Algebra.derived_le_iff]
  constructor
  · intro x y
    rw [Algebra.mem_center_iff]
    exact ⟨fun _ ↦ by ext <;> simp, fun _ _ ↦ by ext <;> simp, fun _ _ ↦ by ext <;> simp⟩
  · intro x y z
    rw [Algebra.mem_center_iff]
    exact ⟨fun _ ↦ by ext <;> simp, fun _ _ ↦ by ext <;> simp, fun _ _ ↦ by ext <;> simp⟩

/-- Over every nontrivial commutative ring `R`, `FourDimNonLie.algebra R` is not induced by any Lie
bracket on the same binary operation: `{e₁, e₂, e₁} = e₄ ≠ 0 = [[e₁, e₂], e₁]`. -/
theorem triple_ne_nested_bracket [CommRing R] [Nontrivial R] :
    (algebra R).triple (e₁ : FourDimNonLie R) e₂ e₁ ≠
      (algebra R).bracket ((algebra R).bracket e₁ e₂) e₁ := by
  intro h
  have hc₄ := congrArg FourDimNonLie.c₄ h
  simp only [algebra_triple_apply, algebra_bracket_apply, e₁_c₁, e₁_c₂, e₂_c₁, e₂_c₂,
    mul_one, mul_zero, sub_zero, one_ne_zero] at hc₄

end Operations

end FourDimNonLie

end LieYamaguti
