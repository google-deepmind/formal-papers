module

public import PaperLib.GroupTheory.Quotient.Hopfian
public import PaperLib.GroupTheory.TriangleGroup.Wallpaper
public import Mathlib.GroupTheory.Solvable

import PaperLib.GroupTheory.TriangleGroup.Symmetry

/-!
# Translation Subgroups, Solvability, Torus Quotients, and Hopfianity of Euclidean Triangle Groups

Building on `PaperLib.GroupTheory.TriangleGroup.Wallpaper` and
`PaperLib.GroupTheory.Quotient.Hopfian`, this module constructs the torsion-free rank-two
translation normal subgroup `euclideanTranslationSubgroup` of finite index `lcm(lcm(a, b), c)` for
every Euclidean triangle signature `IsEuclideanSignature a b c`, proves metabelian commutativity of
the derived subgroup and solvability, constructs parameterized modulo-`k` discrete torus quotients
of exact cardinality `lcm(lcm(a, b), c) * k ^ 2`, and establishes residual finiteness and
Hopfianity of all Euclidean triangle groups via Malcev's theorem.

## Main declarations

* `TauCeti.TriangleGroup.euclideanTranslationSubgroup`,
  `TauCeti.TriangleGroup.euclideanTranslationSubgroupEquiv`,
  `TauCeti.TriangleGroup.quotientEuclideanTranslationSubgroupEquiv`,
  `TauCeti.TriangleGroup.index_euclideanTranslationSubgroup`,
  `TauCeti.TriangleGroup.eq_one_of_isOfFinOrder_euclideanTranslationSubgroup`,
  `TauCeti.TriangleGroup.commutator_le_euclideanTranslationSubgroup`: torsion-free rank-two
  translation normal subgroup of finite index `lcm(lcm(a, b), c)`.
* `TauCeti.TriangleGroup.isMulCommutative_commutator_of_isEuclideanSignature`,
  `TauCeti.TriangleGroup.isSolvable_of_isEuclideanSignature`: metabelian commutativity of the
  derived subgroup and solvability of Euclidean triangle groups.
* `TauCeti.TriangleGroup.latticeModRotOfSignature`,
  `TauCeti.TriangleGroup.wallpaperModActOfEuclidean`, `TauCeti.TriangleGroup.torusQuotientHom`,
  `TauCeti.TriangleGroup.torusQuotientHom_surjective`,
  `TauCeti.TriangleGroup.natCard_torusSemidirect`,
  `TauCeti.TriangleGroup.residuallyFinite_of_isEuclideanSignature`,
  `TauCeti.TriangleGroup.isHopfian_of_isEuclideanSignature`,
  `TauCeti.TriangleGroup.injective_of_surjective_of_isEuclideanSignature`: finite torus quotients
  of cardinality `d * k ^ 2`, residual finiteness, and Hopfianity via Malcev's theorem.
-/

public section

namespace TauCeti.TriangleGroup

open Multiplicative

/-! ### Euclidean Structure: Translation Subgroup, Solvability, Torus Quotients, Hopfianity -/

/-- The torsion-free rank-two translation normal subgroup `T ◁ Δ(a, b, c)` of a Euclidean triangle
group, defined as the kernel of the rotation-class projection onto
`Multiplicative (ZMod (Nat.lcm (Nat.lcm a b) c))`. -/
def euclideanTranslationSubgroup {a b c : ℕ} (h : IsEuclideanSignature a b c) :
    Subgroup (TriangleGroup a b c) :=
  (SemidirectProduct.rightHom.comp (equivWallpaperOfEuclidean h).toMonoidHom).ker

/-- Defining kernel formula for `euclideanTranslationSubgroup h`. -/
theorem euclideanTranslationSubgroup_def {a b c : ℕ} (h : IsEuclideanSignature a b c) :
    euclideanTranslationSubgroup h =
      (SemidirectProduct.rightHom.comp (equivWallpaperOfEuclidean h).toMonoidHom).ker := (rfl)

/-- Membership in `euclideanTranslationSubgroup h` is equivalent to having trivial rotation
component under `equivWallpaperOfEuclidean h`. -/
@[simp, grind =]
theorem mem_euclideanTranslationSubgroup_iff {a b c : ℕ} (h : IsEuclideanSignature a b c)
    (g : TriangleGroup a b c) :
    g ∈ euclideanTranslationSubgroup h ↔ (equivWallpaperOfEuclidean h g).right = 1 :=
  Iff.rfl

/-- `euclideanTranslationSubgroup h` is a normal subgroup of `TriangleGroup a b c`. -/
instance instNormalEuclideanTranslationSubgroup {a b c : ℕ} (h : IsEuclideanSignature a b c) :
    (euclideanTranslationSubgroup h).Normal :=
  MonoidHom.normal_ker _

/-- Explicit group isomorphism `TriangleGroup a b c ⧸ euclideanTranslationSubgroup h ≃*
Multiplicative (ZMod (Nat.lcm (Nat.lcm a b) c))` induced by the rotation-class projection. -/
def quotientEuclideanTranslationSubgroupEquiv {a b c : ℕ} (h : IsEuclideanSignature a b c) :
    TriangleGroup a b c ⧸ euclideanTranslationSubgroup h ≃*
      Multiplicative (ZMod (Nat.lcm (Nat.lcm a b) c)) :=
  (QuotientGroup.quotientMulEquivOfEq (euclideanTranslationSubgroup_def h)).trans
    (QuotientGroup.quotientKerEquivOfRightInverse
      (SemidirectProduct.rightHom.comp (equivWallpaperOfEuclidean h).toMonoidHom)
      (fun r ↦ (equivWallpaperOfEuclidean h).symm (SemidirectProduct.inr r))
      (fun r ↦ by simp))

/-- Defining formula for `quotientEuclideanTranslationSubgroupEquiv h`. -/
theorem quotientEuclideanTranslationSubgroupEquiv_def {a b c : ℕ}
    (h : IsEuclideanSignature a b c) :
    quotientEuclideanTranslationSubgroupEquiv h =
      (QuotientGroup.quotientMulEquivOfEq (euclideanTranslationSubgroup_def h)).trans
        (QuotientGroup.quotientKerEquivOfRightInverse
          (SemidirectProduct.rightHom.comp (equivWallpaperOfEuclidean h).toMonoidHom)
          (fun r ↦ (equivWallpaperOfEuclidean h).symm (SemidirectProduct.inr r))
          (fun r ↦ by simp)) := (rfl)

/-- Evaluation of `quotientEuclideanTranslationSubgroupEquiv h` on a quotient coset extracts the
rotation component of `equivWallpaperOfEuclidean h`. -/
@[simp, grind =]
theorem quotientEuclideanTranslationSubgroupEquiv_mk {a b c : ℕ} (h : IsEuclideanSignature a b c)
    (g : TriangleGroup a b c) :
    quotientEuclideanTranslationSubgroupEquiv h (QuotientGroup.mk g) =
      (equivWallpaperOfEuclidean h g).right := (rfl)

/-- Evaluation of `(quotientEuclideanTranslationSubgroupEquiv h).symm` maps a rotation class `r`
to the coset of `(equivWallpaperOfEuclidean h).symm (SemidirectProduct.inr r)`. -/
@[simp, grind =]
theorem quotientEuclideanTranslationSubgroupEquiv_symm_apply {a b c : ℕ}
    (h : IsEuclideanSignature a b c)
    (r : Multiplicative (ZMod (Nat.lcm (Nat.lcm a b) c))) :
    (quotientEuclideanTranslationSubgroupEquiv h).symm r =
      QuotientGroup.mk ((equivWallpaperOfEuclidean h).symm (SemidirectProduct.inr r)) := (rfl)

/-- The index of `euclideanTranslationSubgroup h` in `TriangleGroup a b c` equals
`Nat.lcm (Nat.lcm a b) c`. -/
@[simp, grind =]
theorem index_euclideanTranslationSubgroup {a b c : ℕ} (h : IsEuclideanSignature a b c) :
    (euclideanTranslationSubgroup h).index = Nat.lcm (Nat.lcm a b) c := by
  have : NeZero (Nat.lcm (Nat.lcm a b) c) := ⟨(lcm_pos_of_isEuclideanSignature h).ne'⟩
  rw [Subgroup.index,
    Nat.card_congr (quotientEuclideanTranslationSubgroupEquiv h).toEquiv,
    Nat.card_congr toAdd, Nat.card_zmod]

/-- `euclideanTranslationSubgroup h` has finite index in `TriangleGroup a b c`. -/
instance instFiniteIndexEuclideanTranslationSubgroup {a b c : ℕ}
    (h : IsEuclideanSignature a b c) : (euclideanTranslationSubgroup h).FiniteIndex :=
  ⟨by rw [index_euclideanTranslationSubgroup]; exact (lcm_pos_of_isEuclideanSignature h).ne'⟩

/-- Explicit group isomorphism `euclideanTranslationSubgroup h ≃* Multiplicative (ℤ × ℤ)`
identifying the translation subgroup with the rank-two integer lattice. -/
def euclideanTranslationSubgroupEquiv {a b c : ℕ} (h : IsEuclideanSignature a b c) :
    euclideanTranslationSubgroup h ≃* Multiplicative (ℤ × ℤ) where
  toFun t := (equivWallpaperOfEuclidean h t.val).left
  invFun m := ⟨(equivWallpaperOfEuclidean h).symm (SemidirectProduct.inl m), by simp⟩
  left_inv t := by
    ext
    apply (equivWallpaperOfEuclidean h).injective
    rw [MulEquiv.apply_symm_apply]
    exact SemidirectProduct.ext rfl
        ((mem_euclideanTranslationSubgroup_iff h t.val).mp t.property).symm
  right_inv m := by simp
  map_mul' t₁ t₂ := by
    have ht₁ : (equivWallpaperOfEuclidean h t₁.val).right = 1 := t₁.property
    simp [map_mul, ht₁]

/-- Defining formula for the underlying map of `euclideanTranslationSubgroupEquiv h`. -/
theorem euclideanTranslationSubgroupEquiv_def {a b c : ℕ} (h : IsEuclideanSignature a b c) :
    (euclideanTranslationSubgroupEquiv h :
      euclideanTranslationSubgroup h → Multiplicative (ℤ × ℤ)) =
        fun t ↦ (equivWallpaperOfEuclidean h t.val).left := (rfl)

/-- Evaluation of `euclideanTranslationSubgroupEquiv h` extracts the lattice component of
`equivWallpaperOfEuclidean h`. -/
@[simp, grind =]
theorem euclideanTranslationSubgroupEquiv_apply {a b c : ℕ} (h : IsEuclideanSignature a b c)
    (t : euclideanTranslationSubgroup h) :
    euclideanTranslationSubgroupEquiv h t = (equivWallpaperOfEuclidean h t.val).left := (rfl)

/-- Coercion of `(euclideanTranslationSubgroupEquiv h).symm m` to `TriangleGroup a b c` equals
`(equivWallpaperOfEuclidean h).symm (SemidirectProduct.inl m)`. -/
@[simp, grind =]
theorem coe_euclideanTranslationSubgroupEquiv_symm_apply {a b c : ℕ}
    (h : IsEuclideanSignature a b c) (m : Multiplicative (ℤ × ℤ)) :
    ((euclideanTranslationSubgroupEquiv h).symm m : TriangleGroup a b c) =
      (equivWallpaperOfEuclidean h).symm (SemidirectProduct.inl m) := (rfl)

/-- `euclideanTranslationSubgroup h` is commutative. -/
instance instIsMulCommutativeEuclideanTranslationSubgroup {a b c : ℕ}
    (h : IsEuclideanSignature a b c) : IsMulCommutative (euclideanTranslationSubgroup h) :=
  ⟨⟨fun t₁ t₂ ↦ (euclideanTranslationSubgroupEquiv h).injective (by
    simp only [map_mul]; exact mul_comm _ _)⟩⟩

/-- Every element of finite order in `euclideanTranslationSubgroup h` is trivial (`t = 1`). -/
theorem eq_one_of_isOfFinOrder_euclideanTranslationSubgroup {a b c : ℕ}
    (h : IsEuclideanSignature a b c) {t : euclideanTranslationSubgroup h}
    (ht : IsOfFinOrder t) : t = 1 := by
  obtain ⟨n, hn, hpow⟩ := ht.exists_pow_eq_one
  have hm := congrArg (toAdd ∘ euclideanTranslationSubgroupEquiv h) hpow
  simp only [Function.comp_apply, map_pow, map_one, toAdd_pow, toAdd_one] at hm
  have hn0 : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn.ne'
  have hu : (n : ℤ) * (toAdd (euclideanTranslationSubgroupEquiv h t)).1 = 0 := by
    simpa [Prod.smul_fst] using congrArg Prod.fst hm
  have hv : (n : ℤ) * (toAdd (euclideanTranslationSubgroupEquiv h t)).2 = 0 := by
    simpa [Prod.smul_snd] using congrArg Prod.snd hm
  have h0 : toAdd (euclideanTranslationSubgroupEquiv h t) = (0, 0) :=
    Prod.ext ((mul_eq_zero.mp hu).resolve_left hn0) ((mul_eq_zero.mp hv).resolve_left hn0)
  exact (euclideanTranslationSubgroupEquiv h).injective
    ((toAdd.injective h0).trans (map_one _).symm)

/-- The commutator subgroup `[Δ(a, b, c), Δ(a, b, c)]` of a Euclidean triangle group is contained
in `euclideanTranslationSubgroup h`. -/
theorem commutator_le_euclideanTranslationSubgroup {a b c : ℕ}
    (h : IsEuclideanSignature a b c) :
    commutator (TriangleGroup a b c) ≤ euclideanTranslationSubgroup h := by
  rw [← Subgroup.Normal.quotient_commutative_iff_commutator_le]
  exact ⟨⟨fun q₁ q₂ ↦ (quotientEuclideanTranslationSubgroupEquiv h).injective (by
    simp only [map_mul]; exact mul_comm _ _)⟩⟩

/-- The commutator subgroup `[Δ(a, b, c), Δ(a, b, c)]` of any Euclidean triangle group is
commutative (so `Δ(a, b, c)` is metabelian). -/
theorem isMulCommutative_commutator_of_isEuclideanSignature {a b c : ℕ}
    (h : IsEuclideanSignature a b c) :
    IsMulCommutative (commutator (TriangleGroup a b c)) := by
  let inc := Subgroup.inclusion (commutator_le_euclideanTranslationSubgroup h)
  have hinj := Subgroup.inclusion_injective (commutator_le_euclideanTranslationSubgroup h)
  exact ⟨⟨fun g₁ g₂ ↦ hinj (by
    change inc (g₁ * g₂) = inc (g₂ * g₁)
    rw [map_mul, map_mul]
    exact mul_comm' (inc g₁) (inc g₂))⟩⟩

/-- Every Euclidean triangle group `Δ(a, b, c)` is solvable. -/
theorem isSolvable_of_isEuclideanSignature {a b c : ℕ}
    (h : IsEuclideanSignature a b c) :
    Group.IsSolvable (TriangleGroup a b c) := by
  have := isMulCommutative_commutator_of_isEuclideanSignature h
  exact Group.isSolvable_commutator_iff.mp inferInstance

/-! ### Modulo-`k` Finite Torus Quotients, Residual Finiteness, and Hopfianity -/

private def modLatticeHom (k : ℕ) : ℤ × ℤ →+ ZMod k × ZMod k :=
  (Int.castAddHom (ZMod k)).prodMap (Int.castAddHom (ZMod k))

private theorem modLatticeHom_apply (k : ℕ) (p : ℤ × ℤ) :
    modLatticeHom k p = ((p.1 : ZMod k), (p.2 : ZMod k)) := rfl

private theorem modLatticeHom_surjective (k : ℕ) :
    Function.Surjective (modLatticeHom k) :=
  (ZMod.intCast_surjective).prodMap (ZMod.intCast_surjective)

/-- Modulo-`k` planar lattice rotation automorphism on `ZMod k × ZMod k` selected by signature
parameters `(a, b)`. -/
def latticeModRotOfSignature (a b k : ℕ) :
    AddAut (ZMod k × ZMod k) :=
  if a = 3 then
    { toFun := fun p ↦ (-p.2, p.1 - p.2)
      invFun := fun p ↦ (p.2 - p.1, -p.1)
      left_inv := fun p ↦ by ext <;> dsimp <;> ring
      right_inv := fun p ↦ by ext <;> dsimp <;> ring
      map_add' := fun p q ↦ by ext <;> dsimp <;> ring }
  else if b = 4 then
    { toFun := fun p ↦ (-p.2, p.1)
      invFun := fun p ↦ (p.2, -p.1)
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun p ↦ by ext <;> simp
      map_add' := fun p q ↦ by ext <;> dsimp; ring }
  else
    { toFun := fun p ↦ (-p.2, p.1 + p.2)
      invFun := fun p ↦ (p.1 + p.2, -p.1)
      left_inv := fun p ↦ by ext <;> dsimp <;> ring
      right_inv := fun p ↦ by ext <;> dsimp <;> ring
      map_add' := fun p q ↦ by ext <;> dsimp <;> ring }

/-- Defining branch formula for `latticeModRotOfSignature a b k` on `p : ZMod k × ZMod k`. -/
theorem latticeModRotOfSignature_def (a b k : ℕ) (p : ZMod k × ZMod k) :
    latticeModRotOfSignature a b k p =
      if a = 3 then (-p.2, p.1 - p.2)
      else if b = 4 then (-p.2, p.1)
      else (-p.2, p.1 + p.2) := by
  by_cases ha : a = 3
  · simp [latticeModRotOfSignature, ha]
  · by_cases hb : b = 4 <;> simp [latticeModRotOfSignature, ha, hb]

/-- Evaluation of `latticeModRotOfSignature 3 3 k` on `p : ZMod k × ZMod k`. -/
@[simp, grind =]
theorem latticeModRotOfSignature_three_three_apply (k : ℕ) (p : ZMod k × ZMod k) :
    latticeModRotOfSignature 3 3 k p = (-p.2, p.1 - p.2) := (rfl)

/-- Evaluation of `latticeModRotOfSignature 2 4 k` on `p : ZMod k × ZMod k`. -/
@[simp, grind =]
theorem latticeModRotOfSignature_two_four_apply (k : ℕ) (p : ZMod k × ZMod k) :
    latticeModRotOfSignature 2 4 k p = (-p.2, p.1) := (rfl)

/-- Evaluation of `latticeModRotOfSignature 2 3 k` on `p : ZMod k × ZMod k`. -/
@[simp, grind =]
theorem latticeModRotOfSignature_two_three_apply (k : ℕ) (p : ZMod k × ZMod k) :
    latticeModRotOfSignature 2 3 k p = (-p.2, p.1 + p.2) := (rfl)

private theorem modLatticeHom_intertwines (a b k : ℕ) (p : ℤ × ℤ) :
    modLatticeHom k (latticeRotOfSignature a b p) =
      latticeModRotOfSignature a b k (modLatticeHom k p) := by
  rw [latticeRotOfSignature_def, latticeModRotOfSignature_def]
  by_cases ha : a = 3
  · simp [ha, modLatticeHom_apply]
  · by_cases hb : b = 4 <;> simp [ha, hb, modLatticeHom_apply]

private theorem modLatticeHom_intertwines_nsmul (a b k n : ℕ) (p : ℤ × ℤ) :
    modLatticeHom k (((n • latticeRotOfSignature a b) : AddAut (ℤ × ℤ)) p) =
      ((n • latticeModRotOfSignature a b k) : AddAut (ZMod k × ZMod k)) (modLatticeHom k p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul', AddAut.add_apply, modLatticeHom_intertwines, ih,
      succ_nsmul', AddAut.add_apply]

/-- `latticeModRotOfSignature a b k` has additive order dividing `Nat.lcm (Nat.lcm a b) c`. -/
theorem latticeModRotOfSignature_nsmul_lcm {a b c : ℕ} (h : IsEuclideanSignature a b c)
    (k : ℕ) :
    Nat.lcm (Nat.lcm a b) c • latticeModRotOfSignature a b k = 0 := by
  ext q
  · obtain ⟨p, rfl⟩ := modLatticeHom_surjective k q
    rw [← modLatticeHom_intertwines_nsmul, latticeRotOfSignature_nsmul_lcm h]; rfl
  · obtain ⟨p, rfl⟩ := modLatticeHom_surjective k q
    rw [← modLatticeHom_intertwines_nsmul, latticeRotOfSignature_nsmul_lcm h]; rfl

/-- Reduced modulo-`k` rotation action
`Multiplicative (ZMod (Nat.lcm (Nat.lcm a b) c)) →* MulAut (Multiplicative (ZMod k × ZMod k))` on
the finite discrete torus `(ℤ/kℤ)²` for any Euclidean signature `h : IsEuclideanSignature a b c`. -/
def wallpaperModActOfEuclidean {a b c : ℕ} (h : IsEuclideanSignature a b c) (k : ℕ) :
    Multiplicative (ZMod (Nat.lcm (Nat.lcm a b) c)) →*
      MulAut (Multiplicative (ZMod k × ZMod k)) :=
  liftZModAddAut (Nat.lcm (Nat.lcm a b) c) (latticeModRotOfSignature a b k)
    (latticeModRotOfSignature_nsmul_lcm h k)

/-- Evaluation of `wallpaperModActOfEuclidean h k r` on `ofAdd q`. -/
@[simp, grind =]
theorem wallpaperModActOfEuclidean_apply {a b c : ℕ} (h : IsEuclideanSignature a b c) (k : ℕ)
    (r : Multiplicative (ZMod (Nat.lcm (Nat.lcm a b) c))) (q : ZMod k × ZMod k) :
    wallpaperModActOfEuclidean h k r (ofAdd q) =
      ofAdd (((toAdd r).val • latticeModRotOfSignature a b k) q) := by
  have : NeZero (Nat.lcm (Nat.lcm a b) c) := ⟨(lcm_pos_of_isEuclideanSignature h).ne'⟩
  exact liftZModAddAut_apply _ _ _ r q

/-- Surjective modulo-`k` torus quotient homomorphism from `Δ(a, b, c)` onto
`Multiplicative (ZMod k × ZMod k) ⋊ Multiplicative (ZMod (Nat.lcm (Nat.lcm a b) c))`. -/
def torusQuotientHom {a b c : ℕ} (h : IsEuclideanSignature a b c) (k : ℕ) :
    TriangleGroup a b c →*
      Multiplicative (ZMod k × ZMod k) ⋊[wallpaperModActOfEuclidean h k]
        Multiplicative (ZMod (Nat.lcm (Nat.lcm a b) c)) :=
  (SemidirectProduct.map
    (AddMonoidHom.toMultiplicative (modLatticeHom k))
    (MonoidHom.id _)
    (fun r ↦ by
      refine DFunLike.ext _ _ fun m ↦ ?_
      change ofAdd (modLatticeHom k (toAdd (wallpaperActOfEuclidean h r (ofAdd (toAdd m))))) =
        wallpaperModActOfEuclidean h k r (ofAdd (modLatticeHom k (toAdd m)))
      rw [wallpaperActOfEuclidean_apply, wallpaperModActOfEuclidean_apply, toAdd_ofAdd,
        modLatticeHom_intertwines_nsmul])).comp
    (equivWallpaperOfEuclidean h).toMonoidHom

/-- Explicit formula for `torusQuotientHom h k g` in semidirect coordinates. -/
theorem torusQuotientHom_def {a b c : ℕ} (h : IsEuclideanSignature a b c) (k : ℕ)
    (g : TriangleGroup a b c) :
    torusQuotientHom h k g =
      ⟨ofAdd (((toAdd (equivWallpaperOfEuclidean h g).left).1 : ZMod k),
        ((toAdd (equivWallpaperOfEuclidean h g).left).2 : ZMod k)),
        (equivWallpaperOfEuclidean h g).right⟩ := (rfl)

/-- Lattice component of `torusQuotientHom h k g` is the modulo-`k` reduction of the lattice
component of `equivWallpaperOfEuclidean h g`. -/
@[simp, grind =]
theorem torusQuotientHom_left {a b c : ℕ} (h : IsEuclideanSignature a b c) (k : ℕ)
    (g : TriangleGroup a b c) :
    (torusQuotientHom h k g).left =
      ofAdd (((toAdd (equivWallpaperOfEuclidean h g).left).1 : ZMod k),
        ((toAdd (equivWallpaperOfEuclidean h g).left).2 : ZMod k)) := (rfl)

/-- Rotation component of `torusQuotientHom h k g` equals that of
`equivWallpaperOfEuclidean h g`. -/
@[simp, grind =]
theorem torusQuotientHom_right {a b c : ℕ} (h : IsEuclideanSignature a b c) (k : ℕ)
    (g : TriangleGroup a b c) :
    (torusQuotientHom h k g).right = (equivWallpaperOfEuclidean h g).right := (rfl)

/-- For every `k : ℕ`, the modulo-`k` torus quotient homomorphism `torusQuotientHom h k` is
surjective. -/
theorem torusQuotientHom_surjective {a b c : ℕ} (h : IsEuclideanSignature a b c) (k : ℕ) :
    Function.Surjective (torusQuotientHom h k) := by
  intro w
  obtain ⟨p, hp⟩ := modLatticeHom_surjective k (toAdd w.left)
  refine ⟨(equivWallpaperOfEuclidean h).symm ⟨ofAdd p, w.right⟩, ?_⟩
  refine SemidirectProduct.ext ?_ (by simp)
  change ofAdd (modLatticeHom k (toAdd ((equivWallpaperOfEuclidean h
    ((equivWallpaperOfEuclidean h).symm ⟨ofAdd p, w.right⟩)).left))) = w.left
  rw [MulEquiv.apply_symm_apply]; dsimp; rw [hp, ofAdd_toAdd]

/-- For `0 < k`, the modulo-`k` torus semidirect product is finite. -/
theorem finite_torusSemidirect_of_pos {a b c : ℕ} (h : IsEuclideanSignature a b c)
    {k : ℕ} (hk : 0 < k) :
    Finite (Multiplicative (ZMod k × ZMod k) ⋊[wallpaperModActOfEuclidean h k]
      Multiplicative (ZMod (Nat.lcm (Nat.lcm a b) c))) := by
  have : NeZero k := ⟨hk.ne'⟩
  have : NeZero (Nat.lcm (Nat.lcm a b) c) := ⟨(lcm_pos_of_isEuclideanSignature h).ne'⟩
  exact Finite.of_equiv _ SemidirectProduct.equivProd.symm

/-- Exact cardinality `Nat.lcm (Nat.lcm a b) c * k ^ 2` of the modulo-`k` torus semidirect
product. -/
theorem natCard_torusSemidirect {a b c : ℕ} (h : IsEuclideanSignature a b c) (k : ℕ) :
    Nat.card (Multiplicative (ZMod k × ZMod k) ⋊[wallpaperModActOfEuclidean h k]
      Multiplicative (ZMod (Nat.lcm (Nat.lcm a b) c))) =
        Nat.lcm (Nat.lcm a b) c * k ^ 2 := by
  rw [SemidirectProduct.card,
    Nat.card_congr (toAdd : Multiplicative (ZMod k × ZMod k) ≃ _),
    Nat.card_congr (toAdd : Multiplicative (ZMod _) ≃ _),
    Nat.card_prod, Nat.card_zmod, Nat.card_zmod, ← sq, mul_comm]

/-- Every Euclidean triangle group `Δ(a, b, c)` is residually finite. -/
theorem residuallyFinite_of_isEuclideanSignature {a b c : ℕ}
    (h : IsEuclideanSignature a b c) :
    Group.ResiduallyFinite (TriangleGroup a b c) := by
  refine Group.residuallyFinite_of_forall_exists_finite_monoidHom fun g hg ↦ ?_
  let w := equivWallpaperOfEuclidean h g
  have hw : w ≠ 1 :=
    fun h1 ↦ hg ((equivWallpaperOfEuclidean h).injective (h1.trans (map_one _).symm))
  by_cases hr : w.right ≠ 1
  · refine ⟨_, inferInstance, finite_torusSemidirect_of_pos h Nat.one_pos,
      torusQuotientHom h 1, fun h1 ↦ hr ?_⟩
    simpa [w] using congrArg SemidirectProduct.right h1
  · push Not at hr
    have hl : toAdd w.left ≠ (0, 0) :=
      fun h0 ↦ hw (SemidirectProduct.ext (toAdd.injective h0) hr)
    let u := (toAdd w.left).1
    let v := (toAdd w.left).2
    let k : ℕ := u.natAbs + v.natAbs + 1
    refine ⟨_, inferInstance, finite_torusSemidirect_of_pos h (by omega : 0 < k),
      torusQuotientHom h k, fun h1 ↦ ?_⟩
    have hleft := congrArg (toAdd ∘ SemidirectProduct.left) h1
    simp only [Function.comp_apply, torusQuotientHom_left, SemidirectProduct.one_left,
      toAdd_ofAdd, toAdd_one] at hleft
    have hdu : (k : ℤ) ∣ u :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd u k).mp (congrArg Prod.fst hleft)
    have hdv : (k : ℤ) ∣ v :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd v k).mp (congrArg Prod.snd hleft)
    have hu0 : u = 0 := by
      by_contra hne
      have := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natCast_dvd.mp hdu); omega
    have hv0 : v = 0 := by
      by_contra hne
      have := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natCast_dvd.mp hdv); omega
    exact hl (Prod.ext hu0 hv0)

/-- Every Euclidean triangle group `Δ(a, b, c)` is Hopfian (Malcev's theorem). -/
theorem isHopfian_of_isEuclideanSignature {a b c : ℕ}
    (h : IsEuclideanSignature a b c) :
    Group.IsHopfian (TriangleGroup a b c) :=
  Group.ResiduallyFinite.isHopfian (residuallyFinite_of_isEuclideanSignature h)

/-- Every surjective group endomorphism of a Euclidean triangle group `Δ(a, b, c)` is injective. -/
theorem injective_of_surjective_of_isEuclideanSignature {a b c : ℕ}
    (h : IsEuclideanSignature a b c) {f : TriangleGroup a b c →* TriangleGroup a b c}
    (hf : Function.Surjective f) :
    Function.Injective f := by
  have := isHopfian_of_isEuclideanSignature h
  exact Group.IsHopfian.injective_of_surjective hf

/-- Active witness that `Δ(3, 3, 3)` is infinite, non-abelian, solvable, residually finite, and
Hopfian. -/
theorem exists_euclidean_triangleGroup_witness :
    Infinite (TriangleGroup 3 3 3) ∧
      ¬ IsMulCommutative (TriangleGroup 3 3 3) ∧
      Group.IsSolvable (TriangleGroup 3 3 3) ∧
      Group.ResiduallyFinite (TriangleGroup 3 3 3) ∧
      Group.IsHopfian (TriangleGroup 3 3 3) := by
  have heuc : IsEuclideanSignature 3 3 3 := by rw [isEuclideanSignature_rows_iff]; simp
  refine ⟨infinite_of_not_isSphericalParameterSignature (by decide) (by decide) (by decide)
      (not_isSphericalParameterSignature_of_isEuclideanSignature heuc),
    fun hcomm ↦ ?_, isSolvable_of_isEuclideanSignature heuc,
    residuallyFinite_of_isEuclideanSignature heuc, isHopfian_of_isEuclideanSignature heuc⟩
  have hxy : equivWallpaper3 (x 3 3 3 * y 3 3 3) = equivWallpaper3 (y 3 3 3 * x 3 3 3) :=
    congrArg equivWallpaper3 (mul_comm' (x 3 3 3) (y 3 3 3))
  have hl := congrArg (toAdd ∘ SemidirectProduct.left) hxy
  simp only [Function.comp_apply, map_mul, equivWallpaper3_x, equivWallpaper3_y,
    SemidirectProduct.mul_left, wallpaperAct3_apply, toAdd_mul, toAdd_ofAdd] at hl
  have h1 : (ZMod.val (1 : ZMod 3) • latticeRot3) (0, 0) = (0, 0) := map_zero _
  have h2 : (ZMod.val (1 : ZMod 3) • latticeRot3) (1, 0) = (0, 1) := by
    change ((1 : ℕ) • latticeRot3) (1, 0) = (0, 1)
    simp
  rw [h1, h2] at hl
  exact absurd (congrArg Prod.fst hl) (by decide)

end TauCeti.TriangleGroup

end
