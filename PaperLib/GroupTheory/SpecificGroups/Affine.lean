module

public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.Metacyclic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.SpecificGroups.ZGroup
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic

/-!
# One-Dimensional Affine Groups: Functoriality and Subgroup Structure

For an associative unital ring $R$, the one-dimensional affine group $\mathrm{Aff}_1(R)$
(`TauCeti.AffineGroup R`) is the semidirect product $R \rtimes R^\times$ acting faithfully on $R$ by
$(b, u) \cdot x = b + u x$, with normal translation subgroup $T(R)$
(`TauCeti.affineTranslationSubgroup R`) and linear complement $L(R)$
(`TauCeti.affineLinearSubgroup R`).

Building on `TauCeti.AffineGroup.map` (`TauCeti.GroupTheory.SpecificGroups.Affine.Basic`), this
module develops additional functoriality lemmas and `congr`, product and Chinese Remainder
decompositions, the infinite dihedral specialization over $\mathbb{Z}$, explicit commutator and
derived-series structure, the center dichotomy over domains, abelianization and lower central
series over fields, and the equivalence of `IsZGroup`, `Group.IsMetacyclic`, and
`(Nat.card F).Prime` over finite fields.

## Main declarations

- `TauCeti.AffineGroup.map_id`, `TauCeti.AffineGroup.map_comp`, `TauCeti.AffineGroup.congr`:
  functoriality of `TauCeti.AffineGroup.map` along ring homomorphisms and isomorphisms.
- `TauCeti.AffineGroup.prodMulEquiv`, `TauCeti.AffineGroup.zmodMulEquivProd`,
  `TauCeti.AffineGroup.intMulEquivDihedralZero`: direct-product, Chinese Remainder, and
  $\mathrm{Aff}_1(\mathbb{Z}) \simeq* D_0$ isomorphisms.
- `TauCeti.AffineGroup.inv_mul_inv_mul_left_toAdd`, `TauCeti.AffineGroup.inv_mul_inv_mul_right`,
  `TauCeti.AffineGroup.commutatorElement_left_toAdd`, `TauCeti.AffineGroup.commutatorElement_right`,
  `TauCeti.AffineGroup.commutator_le_translation`, `TauCeti.AffineGroup.derivedSeries_two_eq_bot`,
  `TauCeti.AffineGroup.instIsSolvable`: commutator formulas and metabelian solvability.
- `TauCeti.AffineGroup.center_eq_bot_of_nontrivial_units`,
  `TauCeti.AffineGroup.mulEquivMultiplicativeOfSubsingletonUnits`,
  `TauCeti.AffineGroup.isMulCommutative_of_subsingleton_units`,
  `TauCeti.AffineGroup.center_eq_top_of_subsingleton_units`: center dichotomy over domains.
- `TauCeti.AffineGroup.commutator_eq_translation`,
  `TauCeti.AffineGroup.abelianizationMulEquivUnits`,
  `TauCeti.AffineGroup.lowerCentralSeries_top_eq_translation`,
  `TauCeti.AffineGroup.affineTranslationSubgroup_ne_bot`,
  `TauCeti.AffineGroup.isNilpotent_iff_subsingleton_units`: derived subgroup, abelianization,
  stationary lower central series, and nilpotency criterion over fields.
- `TauCeti.AffineGroup.isZGroup_isMetacyclic_prime_card_tfae`,
  `TauCeti.AffineGroup.isZGroup_iff_prime_card`,
  `TauCeti.AffineGroup.isMetacyclic_iff_prime_card`,
  `TauCeti.AffineGroup.isZGroup_iff_isMetacyclic`: equivalence of `IsZGroup`, `Group.IsMetacyclic`,
  and `(Nat.card F).Prime` over finite fields, with witnesses on `ZMod 2`, `ZMod 3`, and
  `GaloisField 2 2`.
-/

public section

open scoped commutatorElement

namespace TauCeti.AffineGroup

/-! ### Part 1(a): Ring functoriality and isomorphism transport -/

section Functoriality

/-- Left (translation) coordinate of `TauCeti.AffineGroup.map f g`. -/
@[simp, grind =]
theorem left_map {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (g : AffineGroup R) :
    (map f g).left = Multiplicative.ofAdd (f g.left.toAdd) :=
  Multiplicative.toAdd.injective (toAdd_map_left f g)

/-- Right (linear) coordinate of `TauCeti.AffineGroup.map f g`. -/
@[simp, grind =]
theorem right_map {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (g : AffineGroup R) :
    (map f g).right = Units.map f.toMonoidHom g.right :=
  Units.ext (coe_map_right f g)

/-- Explicit coordinate formula for `TauCeti.AffineGroup.map`. -/
theorem map_def {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (g : AffineGroup R) :
    map f g = ⟨Multiplicative.ofAdd (f g.left.toAdd), Units.map f.toMonoidHom g.right⟩ :=
  SemidirectProduct.ext (left_map f g) (right_map f g)

/-- Action of `TauCeti.AffineGroup.map f` on a pure translation `SemidirectProduct.inl x`. -/
@[simp, grind =]
theorem map_inl {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (x : Multiplicative R) :
    map f (SemidirectProduct.inl x) = SemidirectProduct.inl (Multiplicative.ofAdd (f x.toAdd)) := by
  ext <;> simp

/-- `TauCeti.AffineGroup.map` sends the identity ring homomorphism to `MonoidHom.id`. -/
@[simp, grind =]
theorem map_id (R : Type*) [Ring R] : map (RingHom.id R) = MonoidHom.id (AffineGroup R) := by
  ext g <;> simp

/-- `TauCeti.AffineGroup.map` respects composition of ring homomorphisms. -/
theorem map_comp {R S T : Type*} [Ring R] [Ring S] [Ring T] (f' : S →+* T) (f : R →+* S) :
    map (f'.comp f) = (map f').comp (map f) := by
  ext g <;> simp

/-- Pointwise composition law for `TauCeti.AffineGroup.map`. -/
@[simp, grind =]
theorem map_map {R S T : Type*} [Ring R] [Ring S] [Ring T] (f' : S →+* T) (f : R →+* S)
    (g : AffineGroup R) : map f' (map f g) = map (f'.comp f) g :=
  (DFunLike.congr_fun (map_comp f' f) g).symm

/-- Every unital ring isomorphism `e : R ≃+* S` induces a group isomorphism
`TauCeti.AffineGroup R ≃* TauCeti.AffineGroup S`. -/
def congr {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) : AffineGroup R ≃* AffineGroup S where
  toFun := map e.toRingHom
  invFun := map e.symm.toRingHom
  left_inv g := by simp
  right_inv g := by simp
  map_mul' := (map e.toRingHom).map_mul

/-- Explicit evaluation formula for `TauCeti.AffineGroup.congr`. -/
@[simp, grind =]
theorem congr_apply {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) (g : AffineGroup R) :
    congr e g = map e.toRingHom g := (rfl)

/-- Inverse of `TauCeti.AffineGroup.congr e` equals `TauCeti.AffineGroup.congr e.symm`. -/
@[simp, grind =]
theorem congr_symm {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) :
    (congr e).symm = congr e.symm := (rfl)

/-- Evaluation formula for `(TauCeti.AffineGroup.congr e).symm`. -/
@[grind =]
theorem congr_symm_apply {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) (g : AffineGroup S) :
    (congr e).symm g = map e.symm.toRingHom g := (rfl)

/-- `TauCeti.AffineGroup.congr` sends `RingEquiv.refl` to `MulEquiv.refl`. -/
@[simp, grind =]
theorem congr_refl (R : Type*) [Ring R] :
    congr (RingEquiv.refl R) = MulEquiv.refl (AffineGroup R) := by
  ext g <;> simp

/-- `TauCeti.AffineGroup.congr` respects composition (`trans`) of ring isomorphisms. -/
@[simp, grind =]
theorem congr_trans {R S T : Type*} [Ring R] [Ring S] [Ring T] (e₁ : R ≃+* S) (e₂ : S ≃+* T) :
    (congr e₁).trans (congr e₂) = congr (e₁.trans e₂) := by
  ext g <;> simp

end Functoriality

/-! ### Part 1(b): Product decomposition, Chinese Remainder isomorphism, and `Aff₁(ℤ) ≃* D₀` -/

section Decompositions

/-- Coordinatewise projection gives a group isomorphism
`TauCeti.AffineGroup (R × S) ≃* TauCeti.AffineGroup R × TauCeti.AffineGroup S`. -/
def prodMulEquiv (R S : Type*) [Ring R] [Ring S] :
    AffineGroup (R × S) ≃* AffineGroup R × AffineGroup S where
  toFun g := (map (RingHom.fst R S) g, map (RingHom.snd R S) g)
  invFun p := ⟨Multiplicative.ofAdd (p.1.left.toAdd, p.2.left.toAdd),
    MulEquiv.prodUnits.symm (p.1.right, p.2.right)⟩
  left_inv g := by ext <;> simp <;> rfl
  right_inv p := by
    rcases p with ⟨g₁, g₂⟩
    exact Prod.ext (ext (by simp) (by simp; rfl)) (ext (by simp) (by simp; rfl))
  map_mul' g₁ g₂ :=
    Prod.ext ((map (RingHom.fst R S)).map_mul g₁ g₂) ((map (RingHom.snd R S)).map_mul g₁ g₂)

/-- Explicit pair formula for `TauCeti.AffineGroup.prodMulEquiv`. -/
theorem prodMulEquiv_def (R S : Type*) [Ring R] [Ring S] (g : AffineGroup (R × S)) :
    prodMulEquiv R S g = (map (RingHom.fst R S) g, map (RingHom.snd R S) g) := (rfl)

/-- First projection of `TauCeti.AffineGroup.prodMulEquiv R S g`. -/
@[simp, grind =]
theorem fst_prodMulEquiv (R S : Type*) [Ring R] [Ring S] (g : AffineGroup (R × S)) :
    (prodMulEquiv R S g).1 = map (RingHom.fst R S) g := (rfl)

/-- Second projection of `TauCeti.AffineGroup.prodMulEquiv R S g`. -/
@[simp, grind =]
theorem snd_prodMulEquiv (R S : Type*) [Ring R] [Ring S] (g : AffineGroup (R × S)) :
    (prodMulEquiv R S g).2 = map (RingHom.snd R S) g := (rfl)

/-- Left coordinate of `(TauCeti.AffineGroup.prodMulEquiv R S).symm p`. -/
@[simp, grind =]
theorem left_prodMulEquiv_symm (R S : Type*) [Ring R] [Ring S]
    (p : AffineGroup R × AffineGroup S) :
    ((prodMulEquiv R S).symm p).left = Multiplicative.ofAdd (p.1.left.toAdd, p.2.left.toAdd) :=
  (rfl)

/-- Right coordinate of `(TauCeti.AffineGroup.prodMulEquiv R S).symm p`. -/
@[simp, grind =]
theorem right_prodMulEquiv_symm (R S : Type*) [Ring R] [Ring S]
    (p : AffineGroup R × AffineGroup S) :
    ((prodMulEquiv R S).symm p).right = MulEquiv.prodUnits.symm (p.1.right, p.2.right) := (rfl)

/-- **Chinese Remainder isomorphism for modular affine groups**: for coprime `m, n : ℕ`,
`TauCeti.AffineGroup (ZMod (m * n)) ≃* TauCeti.AffineGroup (ZMod m) × TauCeti.AffineGroup (ZMod n)`.
-/
def zmodMulEquivProd {m n : ℕ} (h : m.Coprime n) :
    AffineGroup (ZMod (m * n)) ≃* AffineGroup (ZMod m) × AffineGroup (ZMod n) :=
  (congr (ZMod.chineseRemainder h)).trans (prodMulEquiv (ZMod m) (ZMod n))

/-- Unfolded composition formula for `TauCeti.AffineGroup.zmodMulEquivProd`. -/
theorem zmodMulEquivProd_def {m n : ℕ} (h : m.Coprime n) :
    zmodMulEquivProd h =
      (congr (ZMod.chineseRemainder h)).trans (prodMulEquiv (ZMod m) (ZMod n)) := (rfl)

/-- First projection of `TauCeti.AffineGroup.zmodMulEquivProd h g`. -/
@[simp, grind =]
theorem fst_zmodMulEquivProd {m n : ℕ} (h : m.Coprime n) (g : AffineGroup (ZMod (m * n))) :
    (zmodMulEquivProd h g).1 =
      map ((RingHom.fst (ZMod m) (ZMod n)).comp (ZMod.chineseRemainder h).toRingHom) g := by
  simp [zmodMulEquivProd]

/-- Second projection of `TauCeti.AffineGroup.zmodMulEquivProd h g`. -/
@[simp, grind =]
theorem snd_zmodMulEquivProd {m n : ℕ} (h : m.Coprime n) (g : AffineGroup (ZMod (m * n))) :
    (zmodMulEquivProd h g).2 =
      map ((RingHom.snd (ZMod m) (ZMod n)).comp (ZMod.chineseRemainder h).toRingHom) g := by
  simp [zmodMulEquivProd]

private def intToDihedralZero (g : AffineGroup ℤ) : DihedralGroup 0 :=
  if (g.right : ℤ) = 1 then DihedralGroup.r (Int.castRingHom (ZMod 0) g.left.toAdd)
  else DihedralGroup.sr (Int.castRingHom (ZMod 0) (-g.left.toAdd))

private lemma intToDihedralZero_of_eq_one {g : AffineGroup ℤ} (h : (g.right : ℤ) = 1) :
    intToDihedralZero g = DihedralGroup.r (Int.castRingHom (ZMod 0) g.left.toAdd) :=
  ite_eq_left h

private lemma intToDihedralZero_of_ne_one {g : AffineGroup ℤ} (h : (g.right : ℤ) ≠ 1) :
    intToDihedralZero g = DihedralGroup.sr (Int.castRingHom (ZMod 0) (-g.left.toAdd)) :=
  ite_eq_right h

/-- **Integer affine isomorphism**: `TauCeti.AffineGroup ℤ` is isomorphic to the infinite dihedral
group `DihedralGroup 0`, sending `(b, 1)` to `r b` and `(b, -1)` to `sr (-b)`. -/
def intMulEquivDihedralZero : AffineGroup ℤ ≃* DihedralGroup 0 where
  toFun := intToDihedralZero
  invFun d := match d with
    | DihedralGroup.r i => ⟨Multiplicative.ofAdd (ZMod.cast i : ℤ), 1⟩
    | DihedralGroup.sr i => ⟨Multiplicative.ofAdd (-ZMod.cast i : ℤ), -1⟩
  left_inv g := by
    rcases Int.units_eq_one_or g.right with hr | hr
    · rw [intToDihedralZero_of_eq_one (congrArg Units.val hr)]
      exact SemidirectProduct.ext rfl hr.symm
    · rw [intToDihedralZero_of_ne_one (by rw [hr]; decide)]
      exact SemidirectProduct.ext (Multiplicative.toAdd.injective (neg_neg g.left.toAdd)) hr.symm
  right_inv d := by
    rcases d with i | i
    · exact intToDihedralZero_of_eq_one rfl
    · have hne : ((-1 : ℤˣ) : ℤ) ≠ 1 := by decide
      refine (intToDihedralZero_of_ne_one hne).trans ?_
      exact congrArg DihedralGroup.sr (neg_neg i)
  map_mul' g₁ g₂ := by
    rcases Int.units_eq_one_or g₁.right with h1 | h1 <;>
    rcases Int.units_eq_one_or g₂.right with h2 | h2
    · rw [intToDihedralZero_of_eq_one (by simp [h1, h2]),
        intToDihedralZero_of_eq_one (by simp [h1]), intToDihedralZero_of_eq_one (by simp [h2]),
        DihedralGroup.r_mul_r, ← map_add]
      apply congrArg (fun k : ℤ ↦ DihedralGroup.r (Int.castRingHom (ZMod 0) k))
      rw [SemidirectProduct.mul_left, toAdd_mul, affineAction_apply_toAdd, h1, Units.val_one,
        one_mul]
    · rw [intToDihedralZero_of_ne_one (by simp [h1, h2]),
        intToDihedralZero_of_eq_one (by simp [h1]), intToDihedralZero_of_ne_one (by simp [h2]),
        DihedralGroup.r_mul_sr, ← map_sub]
      apply congrArg (fun k : ℤ ↦ DihedralGroup.sr (Int.castRingHom (ZMod 0) k))
      rw [SemidirectProduct.mul_left, toAdd_mul, affineAction_apply_toAdd, h1, Units.val_one]
      ring
    · rw [intToDihedralZero_of_ne_one (by simp [h1, h2]),
        intToDihedralZero_of_ne_one (by simp [h1]), intToDihedralZero_of_eq_one (by simp [h2]),
        DihedralGroup.sr_mul_r, ← map_add]
      apply congrArg (fun k : ℤ ↦ DihedralGroup.sr (Int.castRingHom (ZMod 0) k))
      rw [SemidirectProduct.mul_left, toAdd_mul, affineAction_apply_toAdd, h1, Units.val_neg,
        Units.val_one]
      ring
    · rw [intToDihedralZero_of_eq_one (by simp [h1, h2]),
        intToDihedralZero_of_ne_one (by simp [h1]), intToDihedralZero_of_ne_one (by simp [h2]),
        DihedralGroup.sr_mul_sr, ← map_sub]
      apply congrArg (fun k : ℤ ↦ DihedralGroup.r (Int.castRingHom (ZMod 0) k))
      rw [SemidirectProduct.mul_left, toAdd_mul, affineAction_apply_toAdd, h1, Units.val_neg,
        Units.val_one]
      ring

/-- Evaluation of `TauCeti.AffineGroup.intMulEquivDihedralZero` on an element `g`. -/
theorem intMulEquivDihedralZero_apply (g : AffineGroup ℤ) :
    intMulEquivDihedralZero g =
      if (g.right : ℤ) = 1 then DihedralGroup.r (g.left.toAdd : ZMod 0)
      else DihedralGroup.sr ((-g.left.toAdd : ℤ) : ZMod 0) := (rfl)

/-- `intMulEquivDihedralZero` maps a pure integer translation `inl b` to the rotation `r b`. -/
@[simp, grind =]
theorem intMulEquivDihedralZero_inl (b : Multiplicative ℤ) :
    intMulEquivDihedralZero (SemidirectProduct.inl b) = DihedralGroup.r (b.toAdd : ZMod 0) := by
  change intToDihedralZero (SemidirectProduct.inl b) = _
  exact intToDihedralZero_of_eq_one rfl

/-- `intMulEquivDihedralZero` maps negation `inr (-1)` to the reflection `sr 0`. -/
@[simp, grind =]
theorem intMulEquivDihedralZero_inr_neg_one :
    intMulEquivDihedralZero (SemidirectProduct.inr (-1 : ℤˣ)) = DihedralGroup.sr 0 := by
  change intToDihedralZero (SemidirectProduct.inr (-1 : ℤˣ)) = DihedralGroup.sr 0
  have hne : (((SemidirectProduct.inr (-1 : ℤˣ) : AffineGroup ℤ).right : ℤ)) ≠ 1 := by decide
  exact intToDihedralZero_of_ne_one hne

/-- Inverse of `intMulEquivDihedralZero` on a rotation `r i`. -/
@[simp, grind =]
theorem intMulEquivDihedralZero_symm_r (i : ZMod 0) :
    intMulEquivDihedralZero.symm (DihedralGroup.r i) =
      ⟨Multiplicative.ofAdd (ZMod.cast i : ℤ), 1⟩ := (rfl)

/-- Inverse of `intMulEquivDihedralZero` on a reflection `sr i`. -/
@[simp, grind =]
theorem intMulEquivDihedralZero_symm_sr (i : ZMod 0) :
    intMulEquivDihedralZero.symm (DihedralGroup.sr i) =
      ⟨Multiplicative.ofAdd (-ZMod.cast i : ℤ), -1⟩ := (rfl)

end Decompositions

/-! ### Part 2(a): Commutator formulas and metabelian solvability -/

section Commutators

/-- Left (translation) coordinate of the group-theoretic commutator `g₁⁻¹ * g₂⁻¹ * g₁ * g₂` in
`TauCeti.AffineGroup R` over an arbitrary associative unital ring `R`:
`u₁⁻¹ u₂⁻¹ ((u₁ - 1) b₂ - (u₂ - 1) b₁)`. -/
theorem inv_mul_inv_mul_left_toAdd {R : Type*} [Ring R] (g₁ g₂ : AffineGroup R) :
    (g₁⁻¹ * g₂⁻¹ * g₁ * g₂).left.toAdd =
      ((g₁.right⁻¹ : Rˣ) : R) * ((g₂.right⁻¹ : Rˣ) : R) *
        (((g₁.right : R) - 1) * g₂.left.toAdd - ((g₂.right : R) - 1) * g₁.left.toAdd) := by
  have hmul : g₁⁻¹ * g₂⁻¹ * g₁ * g₂ = (g₂ * g₁)⁻¹ * (g₁ * g₂) := by group
  rw [hmul]
  simp only [SemidirectProduct.mul_left, SemidirectProduct.inv_left, SemidirectProduct.inv_right,
    SemidirectProduct.mul_right, toAdd_mul, toAdd_inv, affineAction_apply_toAdd, mul_inv_rev,
    Units.val_mul]
  have hcancel :
      ((g₂.right⁻¹ : Rˣ) : R) * ((g₂.right : R) * g₁.left.toAdd) = g₁.left.toAdd := by
    rw [← mul_assoc, Units.inv_mul, one_mul]
  calc
    ((g₁.right⁻¹ : Rˣ) : R) * -g₁.left.toAdd +
        ((g₁.right⁻¹ : Rˣ) : R) * (((g₂.right⁻¹ : Rˣ) : R) * -g₂.left.toAdd) +
        ((g₁.right⁻¹ : Rˣ) : R) * ((g₂.right⁻¹ : Rˣ) : R) *
          (g₁.left.toAdd + (g₁.right : R) * g₂.left.toAdd)
      = ((g₁.right⁻¹ : Rˣ) : R) *
          -(((g₂.right⁻¹ : Rˣ) : R) * ((g₂.right : R) * g₁.left.toAdd)) +
        ((g₁.right⁻¹ : Rˣ) : R) * (((g₂.right⁻¹ : Rˣ) : R) * -g₂.left.toAdd) +
        ((g₁.right⁻¹ : Rˣ) : R) * ((g₂.right⁻¹ : Rˣ) : R) *
          (g₁.left.toAdd + (g₁.right : R) * g₂.left.toAdd) := by rw [hcancel]
    _ = ((g₁.right⁻¹ : Rˣ) : R) * ((g₂.right⁻¹ : Rˣ) : R) *
          (((g₁.right : R) - 1) * g₂.left.toAdd - ((g₂.right : R) - 1) * g₁.left.toAdd) := by
        noncomm_ring

/-- Right (linear) coordinate of the commutator `g₁⁻¹ * g₂⁻¹ * g₁ * g₂` in
`TauCeti.AffineGroup R`. -/
theorem inv_mul_inv_mul_right {R : Type*} [Ring R] (g₁ g₂ : AffineGroup R) :
    (g₁⁻¹ * g₂⁻¹ * g₁ * g₂).right = g₁.right⁻¹ * g₂.right⁻¹ * g₁.right * g₂.right := rfl

/-- Left (translation) coordinate of Mathlib's bracket commutator `⁅g₁, g₂⁆ = g₁ * g₂ * g₁⁻¹ * g₂⁻¹`
in `TauCeti.AffineGroup R` over any associative unital ring `R`. -/
@[simp, grind =]
theorem commutatorElement_left_toAdd {R : Type*} [Ring R] (g₁ g₂ : AffineGroup R) :
    ⁅g₁, g₂⁆.left.toAdd =
      g₁.left.toAdd + (g₁.right : R) * g₂.left.toAdd -
        ((g₁.right : R) * (g₂.right : R) * ((g₁.right⁻¹ : Rˣ) : R) * ((g₂.right⁻¹ : Rˣ) : R)) *
          (g₂.left.toAdd + (g₂.right : R) * g₁.left.toAdd) := by
  have h : ⁅g₁, g₂⁆ = (g₁ * g₂) * (g₂ * g₁)⁻¹ := by group
  rw [h]
  simp only [SemidirectProduct.mul_left, SemidirectProduct.inv_left, SemidirectProduct.inv_right,
    SemidirectProduct.mul_right, toAdd_mul, toAdd_inv, affineAction_apply_toAdd, mul_inv_rev,
    Units.val_mul]
  have hcancel :
      ((g₂.right⁻¹ : Rˣ) : R) * ((g₂.right : R) * g₁.left.toAdd) = g₁.left.toAdd := by
    rw [← mul_assoc, Units.inv_mul, one_mul]
  calc
    g₁.left.toAdd + (g₁.right : R) * g₂.left.toAdd +
        (g₁.right : R) * (g₂.right : R) *
          (((g₁.right⁻¹ : Rˣ) : R) * -g₁.left.toAdd +
            ((g₁.right⁻¹ : Rˣ) : R) * (((g₂.right⁻¹ : Rˣ) : R) * -g₂.left.toAdd))
      = g₁.left.toAdd + (g₁.right : R) * g₂.left.toAdd +
        (g₁.right : R) * (g₂.right : R) *
          (((g₁.right⁻¹ : Rˣ) : R) *
            -(((g₂.right⁻¹ : Rˣ) : R) * ((g₂.right : R) * g₁.left.toAdd)) +
            ((g₁.right⁻¹ : Rˣ) : R) * (((g₂.right⁻¹ : Rˣ) : R) * -g₂.left.toAdd)) := by
        rw [hcancel]
    _ = g₁.left.toAdd + (g₁.right : R) * g₂.left.toAdd -
        ((g₁.right : R) * (g₂.right : R) * ((g₁.right⁻¹ : Rˣ) : R) * ((g₂.right⁻¹ : Rˣ) : R)) *
          (g₂.left.toAdd + (g₂.right : R) * g₁.left.toAdd) := by noncomm_ring

/-- Right (linear) coordinate of Mathlib's bracket commutator `⁅g₁, g₂⁆` in
`TauCeti.AffineGroup R`. -/
@[simp, grind =]
theorem commutatorElement_right {R : Type*} [Ring R] (g₁ g₂ : AffineGroup R) :
    ⁅g₁, g₂⁆.right = ⁅g₁.right, g₂.right⁆ := rfl

/-- Over a commutative ring `R`, the left coordinate of `⁅g₁, g₂⁆` simplifies to
`(u₁ - 1) b₂ - (u₂ - 1) b₁`. -/
theorem commutatorElement_left_toAdd_of_commRing {R : Type*} [CommRing R]
    (g₁ g₂ : AffineGroup R) :
    ⁅g₁, g₂⁆.left.toAdd =
      ((g₁.right : R) - 1) * g₂.left.toAdd - ((g₂.right : R) - 1) * g₁.left.toAdd := by
  rw [commutatorElement_left_toAdd]
  have h1 : (g₁.right : R) * (g₂.right : R) * ((g₁.right⁻¹ : Rˣ) : R) * ((g₂.right⁻¹ : Rˣ) : R) =
      ((g₁.right : R) * ((g₁.right⁻¹ : Rˣ) : R)) *
        ((g₂.right : R) * ((g₂.right⁻¹ : Rˣ) : R)) := by ring
  rw [h1, Units.mul_inv, Units.mul_inv, one_mul, one_mul]
  ring

/-- Over any commutative ring `R`, the derived subgroup of `TauCeti.AffineGroup R` is contained in
the normal translation subgroup `TauCeti.affineTranslationSubgroup R`. -/
theorem commutator_le_translation (R : Type*) [CommRing R] :
    commutator (AffineGroup R) ≤ affineTranslationSubgroup R := by
  rw [commutator_eq_closure, Subgroup.closure_le]
  rintro g ⟨g₁, g₂, rfl⟩
  rw [SetLike.mem_coe, mem_affineTranslationSubgroup_iff, commutatorElement_right,
    commutatorElement_eq_one_iff_mul_comm, mul_comm]

/-- Over any commutative ring `R`, `TauCeti.AffineGroup R` is metabelian: its second derived
subgroup is trivial. -/
theorem derivedSeries_two_eq_bot (R : Type*) [CommRing R] :
    Subgroup.derivedSeries (AffineGroup R) 2 = ⊥ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, Subgroup.derivedSeries_succ, Subgroup.derivedSeries_one,
    eq_bot_iff, Subgroup.commutator_le]
  intro g₁ hg₁ g₂ hg₂
  have ht₁ : g₁.right = 1 :=
    (mem_affineTranslationSubgroup_iff g₁).mp (commutator_le_translation R hg₁)
  have ht₂ : g₂.right = 1 :=
    (mem_affineTranslationSubgroup_iff g₂).mp (commutator_le_translation R hg₂)
  rw [Subgroup.mem_bot]
  apply SemidirectProduct.ext
  · apply Multiplicative.toAdd.injective
    rw [commutatorElement_left_toAdd_of_commRing, SemidirectProduct.one_left, toAdd_one, ht₁, ht₂]
    simp
  · rw [commutatorElement_right, SemidirectProduct.one_right, ht₁, ht₂, commutatorElement_self]

/-- Over any commutative ring `R`, `TauCeti.AffineGroup R` is solvable (of derived length at most
`2`). -/
instance instIsSolvable (R : Type*) [CommRing R] : Group.IsSolvable (AffineGroup R) :=
  ⟨⟨2, derivedSeries_two_eq_bot R⟩⟩

end Commutators

/-! ### Part 2(b): Center dichotomy over domains and trivial-unit rings -/

section Center

/-- When `Rˣ` is a subsingleton (i.e., `Rˣ = {1}`), `TauCeti.AffineGroup R` is canonically
isomorphic to the additive group `Multiplicative R` via `g ↦ g.left`. -/
def mulEquivMultiplicativeOfSubsingletonUnits (R : Type*) [Ring R] [Subsingleton Rˣ] :
    AffineGroup R ≃* Multiplicative R where
  toFun g := g.left
  invFun x := ⟨x, 1⟩
  left_inv g := SemidirectProduct.ext rfl (Subsingleton.elim 1 g.right)
  right_inv _ := rfl
  map_mul' g₁ g₂ := by
    rw [SemidirectProduct.mul_left, Subsingleton.elim g₁.right 1, map_one, MulAut.one_apply]

/-- Explicit evaluation formula for `mulEquivMultiplicativeOfSubsingletonUnits`. -/
@[simp, grind =]
theorem mulEquivMultiplicativeOfSubsingletonUnits_apply (R : Type*) [Ring R] [Subsingleton Rˣ]
    (g : AffineGroup R) : mulEquivMultiplicativeOfSubsingletonUnits R g = g.left := (rfl)

/-- Inverse evaluation formula for `mulEquivMultiplicativeOfSubsingletonUnits`. -/
@[simp, grind =]
theorem mulEquivMultiplicativeOfSubsingletonUnits_symm_apply (R : Type*) [Ring R]
    [Subsingleton Rˣ] (x : Multiplicative R) :
    (mulEquivMultiplicativeOfSubsingletonUnits R).symm x = SemidirectProduct.inl x := (rfl)

/-- When `Rˣ` is a subsingleton, `TauCeti.AffineGroup R` is commutative. -/
instance isMulCommutative_of_subsingleton_units (R : Type*) [Ring R] [Subsingleton Rˣ] :
    IsMulCommutative (AffineGroup R) :=
  ⟨⟨fun g₁ g₂ ↦ (mulEquivMultiplicativeOfSubsingletonUnits R).injective <| by
    rw [map_mul, map_mul, mul_comm]⟩⟩

/-- When `Rˣ` is a subsingleton, the center of `TauCeti.AffineGroup R` is the entire group `⊤`. -/
theorem center_eq_top_of_subsingleton_units (R : Type*) [Ring R] [Subsingleton Rˣ] :
    Subgroup.center (AffineGroup R) = ⊤ :=
  Subgroup.center_eq_top

/-- Over a domain `R` with nontrivial unit group `Rˣ`, the center of `TauCeti.AffineGroup R` is
trivial (`⊥`). -/
theorem center_eq_bot_of_nontrivial_units (R : Type*) [Ring R] [IsDomain R] [Nontrivial Rˣ] :
    Subgroup.center (AffineGroup R) = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_center_iff] at hg
  obtain ⟨v, hv⟩ := exists_ne (1 : Rˣ)
  have hv_val : (v : R) - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hv (Units.ext h)
  have hc1 := congrArg (fun x : AffineGroup R ↦ x.left.toAdd) (hg (SemidirectProduct.inr v))
  simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inr, SemidirectProduct.right_inr,
    toAdd_mul, toAdd_one, zero_add, add_zero, mul_zero, affineAction_apply_toAdd] at hc1
  have hb0 : ((v : R) - 1) * g.left.toAdd = 0 := by rw [sub_mul, one_mul, hc1, sub_self]
  have hb : g.left.toAdd = 0 := (mul_eq_zero.mp hb0).resolve_left hv_val
  have hc2 := congrArg (fun x : AffineGroup R ↦ x.left.toAdd)
    (hg (SemidirectProduct.inl (Multiplicative.ofAdd 1)))
  simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
    toAdd_mul, affineAction_apply_toAdd, toAdd_ofAdd, mul_one, map_one, MulAut.one_apply, hb,
    zero_add, add_zero] at hc2
  exact SemidirectProduct.ext (Multiplicative.toAdd.injective hb) (Units.ext hc2.symm)

end Center

/-! ### Part 2(c): Derived subgroup, abelianization, lower central series, and nilpotency -/

section FieldStructure

private theorem commutator_translation_top_eq_translation (F : Type*) [Field F] [Nontrivial Fˣ] :
    ⁅affineTranslationSubgroup F, (⊤ : Subgroup (AffineGroup F))⁆ =
      affineTranslationSubgroup F := by
  refine le_antisymm (Subgroup.commutator_le_left _ _) fun g hg ↦ ?_
  have hg1 : g.right = 1 := (mem_affineTranslationSubgroup_iff g).mp hg
  obtain ⟨u, hu⟩ := exists_ne (1 : Fˣ)
  have hu_sub : 1 - (u : F) ≠ 0 := sub_ne_zero.mpr fun h ↦ hu (Units.ext h.symm)
  let b : F := (1 - (u : F))⁻¹ * g.left.toAdd
  let t : AffineGroup F := SemidirectProduct.inl (Multiplicative.ofAdd b)
  have ht : t ∈ affineTranslationSubgroup F := by simp [t]
  have hcomm : ⁅t, SemidirectProduct.inr u⁆ = g := by
    apply SemidirectProduct.ext
    · apply Multiplicative.toAdd.injective
      rw [commutatorElement_left_toAdd_of_commRing]
      simp only [t, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
        SemidirectProduct.left_inr, SemidirectProduct.right_inr, Units.val_one, sub_self,
        toAdd_one, mul_zero, zero_sub, toAdd_ofAdd, b]
      calc
        -(((u : F) - 1) * ((1 - (u : F))⁻¹ * g.left.toAdd))
            = ((1 - (u : F)) * (1 - (u : F))⁻¹) * g.left.toAdd := by ring
        _ = g.left.toAdd := by rw [mul_inv_cancel₀ hu_sub, one_mul]
    · rw [commutatorElement_right, hg1, commutatorElement_eq_one_iff_mul_comm, mul_comm]
  exact hcomm ▸ Subgroup.commutator_mem_commutator ht (Subgroup.mem_top _)

/-- Over a field `F` with nontrivial multiplicative group `Fˣ`, the derived subgroup of
`TauCeti.AffineGroup F` equals the translation subgroup `TauCeti.affineTranslationSubgroup F`. -/
theorem commutator_eq_translation (F : Type*) [Field F] [Nontrivial Fˣ] :
    commutator (AffineGroup F) = affineTranslationSubgroup F := by
  refine le_antisymm (commutator_le_translation F) ?_
  rw [← commutator_translation_top_eq_translation F, commutator_def]
  exact Subgroup.commutator_mono le_top le_top

/-- Over a field `F` with nontrivial multiplicative group `Fˣ`, the right projection
`SemidirectProduct.rightHom` induces a canonical group isomorphism
`Abelianization (TauCeti.AffineGroup F) ≃* Fˣ`. -/
def abelianizationMulEquivUnits (F : Type*) [Field F] [Nontrivial Fˣ] :
    Group.Abelianization (AffineGroup F) ≃* Fˣ :=
  (QuotientGroup.quotientMulEquivOfEq (by
    rw [commutator_eq_translation F]; ext g; simp)).trans
    (QuotientGroup.quotientKerEquivOfRightInverse SemidirectProduct.rightHom
      SemidirectProduct.inr fun _ ↦ rfl)

/-- Explicit forward map formula for `abelianizationMulEquivUnits`. -/
theorem abelianizationMulEquivUnits_def (F : Type*) [Field F] [Nontrivial Fˣ]
    (x : Group.Abelianization (AffineGroup F)) :
    abelianizationMulEquivUnits F x = Group.Abelianization.lift SemidirectProduct.rightHom x := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  rfl

/-- Forward evaluation of `abelianizationMulEquivUnits` on `Abelianization.of g`. -/
@[simp, grind =]
theorem abelianizationMulEquivUnits_of (F : Type*) [Field F] [Nontrivial Fˣ]
    (g : AffineGroup F) : abelianizationMulEquivUnits F (Group.Abelianization.of g) = g.right :=
      (rfl)

/-- Inverse evaluation of `abelianizationMulEquivUnits` on a unit `u : Fˣ`. -/
@[simp, grind =]
theorem abelianizationMulEquivUnits_symm_apply (F : Type*) [Field F] [Nontrivial Fˣ] (u : Fˣ) :
    (abelianizationMulEquivUnits F).symm u = Group.Abelianization.of (SemidirectProduct.inr u) :=
      (rfl)

/-- Over a field `F` with nontrivial multiplicative group `Fˣ`, every positive term (`1 ≤ k`) of
the lower central series of `TauCeti.AffineGroup F` equals `TauCeti.affineTranslationSubgroup F`. -/
theorem lowerCentralSeries_top_eq_translation (F : Type*) [Field F] [Nontrivial Fˣ]
    {k : ℕ} (hk : 1 ≤ k) :
    (⊤ : Subgroup (AffineGroup F)).lowerCentralSeries k = affineTranslationSubgroup F := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => rw [add_zero, Subgroup.top_lowerCentralSeries_one, commutator_eq_translation F]
  | succ m ih =>
    rw [← add_assoc, Subgroup.lowerCentralSeries_succ, ih (Nat.le_add_right 1 m),
      commutator_translation_top_eq_translation F]

/-- Over any nontrivial ring `R` (in particular, any field `F`), the translation subgroup
`TauCeti.affineTranslationSubgroup R` is nontrivial (`≠ ⊥`). -/
theorem affineTranslationSubgroup_ne_bot (R : Type*) [Ring R] [Nontrivial R] :
    affineTranslationSubgroup R ≠ ⊥ := fun hbot ↦ by
  have hmem : SemidirectProduct.inl (Multiplicative.ofAdd (1 : R)) ∈
      affineTranslationSubgroup R := by simp
  rw [hbot, Subgroup.mem_bot] at hmem
  have h10 : (1 : R) = 0 := by
    simpa using congrArg (fun x : AffineGroup R ↦ x.left.toAdd) hmem
  exact one_ne_zero h10

/-- Over any field `F`, `TauCeti.AffineGroup F` is nilpotent if and only if `Fˣ` is trivial
(`Subsingleton Fˣ`). -/
theorem isNilpotent_iff_subsingleton_units (F : Type*) [Field F] :
    Group.IsNilpotent (AffineGroup F) ↔ Subsingleton Fˣ := by
  refine ⟨fun hnil ↦ ?_, fun _ ↦ inferInstance⟩
  by_contra hnot
  rw [not_subsingleton_iff_nontrivial] at hnot
  obtain ⟨n, hn⟩ := (Subgroup.nilpotent_iff_lowerCentralSeries (G := AffineGroup F)).mp hnil
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [Subgroup.lowerCentralSeries_zero] at hn
    exact affineTranslationSubgroup_ne_bot F (eq_bot_iff.mpr (hn ▸ le_top))
  · rw [lowerCentralSeries_top_eq_translation F (Nat.one_le_iff_ne_zero.mpr hn0)] at hn
    exact affineTranslationSubgroup_ne_bot F hn

end FieldStructure

/-! ### Part 2(d): Finite-field `Z`-group, metacyclic, and prime-cardinality equivalence -/

section FiniteField

private lemma isCyclic_translation_iff_prime_card (F : Type*) [Field F] [Finite F] :
    IsCyclic (affineTranslationSubgroup F) ↔ (Nat.card F).Prime := by
  have : Fintype F := Fintype.ofFinite F
  obtain ⟨p, hchar, n, hp, hcard⟩ := FiniteField.card' F
  have hcardF : Nat.card F = p ^ (n : ℕ) := by rw [Nat.card_eq_fintype_card, hcard]
  have hcardT : Nat.card (affineTranslationSubgroup F) = p ^ (n : ℕ) := by
    rw [card_affineTranslationSubgroup, hcardF]
  refine ⟨fun hcyc ↦ ?_, fun hprime ↦ ?_⟩
  · have hpow : ∀ x : affineTranslationSubgroup F, x ^ p = 1 := fun x ↦ by
      have hx1 : (x : AffineGroup F).right = 1 :=
          (mem_affineTranslationSubgroup_iff x.val).mp x.property
      have hgk : SemidirectProduct.inl (x : AffineGroup F).left = (x : AffineGroup F) :=
        SemidirectProduct.ext rfl hx1.symm
      apply Subtype.ext
      change (x : AffineGroup F) ^ p = 1
      rw [← hgk, ← map_pow]
      change SemidirectProduct.inl (Multiplicative.ofAdd (p • (x : AffineGroup F).left.toAdd)) = 1
      have hzero : p • (x : AffineGroup F).left.toAdd = 0 := by
        rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
      rw [hzero, ofAdd_zero, map_one]
    have hdvd := Monoid.exponent_dvd_of_forall_pow_eq_one hpow
    rw [hcyc.exponent_eq_card, hcardT] at hdvd
    have hle : p ^ (n : ℕ) ≤ p ^ 1 := by
      rw [pow_one]
      exact Nat.le_of_dvd hp.pos hdvd
    have hn1 : (n : ℕ) = 1 := le_antisymm ((Nat.pow_le_pow_iff_right hp.one_lt).mp hle) n.property
    rw [hcardF, hn1, pow_one]
    exact hp
  · have : Fact (Nat.card F).Prime := ⟨hprime⟩
    exact isCyclic_of_prime_card (card_affineTranslationSubgroup F)

/-- Over a finite field `F` of prime cardinality, `TauCeti.AffineGroup F` is a `Z`-group. -/
theorem isZGroup_of_prime_card (F : Type*) [Field F] [Finite F] (hp : (Nat.card F).Prime) :
    IsZGroup (AffineGroup F) := by
  have : IsCyclic (affineTranslationSubgroup F) := (isCyclic_translation_iff_prime_card F).mpr hp
  have : IsCyclic Fˣ := inferInstance
  have hcop : (Nat.card (affineTranslationSubgroup F)).Coprime (Nat.card Fˣ) := by
    rw [card_affineTranslationSubgroup, Nat.card_units]
    have h2 : 2 ≤ Nat.card F := hp.two_le
    exact (Nat.coprime_self_sub_right (by omega : 1 ≤ Nat.card F)).mpr (Nat.coprime_one_right _)
  exact isZGroup_of_coprime (f := (affineTranslationSubgroup F).subtype)
    (f' := SemidirectProduct.rightHom)
    (fun g hg ↦ by rw [Subgroup.range_subtype, mem_affineTranslationSubgroup_iff]; exact hg) hcop

/-- Over a finite field `F` of prime cardinality, `TauCeti.AffineGroup F` is metacyclic. -/
theorem isMetacyclic_of_prime_card (F : Type*) [Field F] [Finite F] (hp : (Nat.card F).Prime) :
    Group.IsMetacyclic (AffineGroup F) := by
  have : IsCyclic (affineTranslationSubgroup F) := (isCyclic_translation_iff_prime_card F).mpr hp
  have : IsCyclic Fˣ := inferInstance
  exact Group.IsMetacyclic.of_ker_le_range (affineTranslationSubgroup F).subtype
    SemidirectProduct.rightHom
    (fun g hg ↦ by rw [Subgroup.range_subtype, mem_affineTranslationSubgroup_iff]; exact hg)

/-- If `TauCeti.AffineGroup F` over a finite field `F` is a `Z`-group, then `Nat.card F` is
prime. -/
theorem prime_card_of_isZGroup (F : Type*) [Field F] [Finite F] [IsZGroup (AffineGroup F)] :
    (Nat.card F).Prime := by
  have : Fintype F := Fintype.ofFinite F
  obtain ⟨p, hchar, n, hp, hcard⟩ := FiniteField.card' F
  have : Fact p.Prime := ⟨hp⟩
  have hP : IsPGroup p (affineTranslationSubgroup F) := IsPGroup.iff_card.mpr
    ⟨n, by rw [card_affineTranslationSubgroup, Nat.card_eq_fintype_card, hcard]⟩
  have : IsCyclic (affineTranslationSubgroup F) := hP.isCyclic_of_isZGroup
  exact (isCyclic_translation_iff_prime_card F).mp inferInstance

/-- If `TauCeti.AffineGroup F` over a finite field `F` is metacyclic, then `Nat.card F` is
prime. -/
theorem prime_card_of_isMetacyclic (F : Type*) [Field F] [Finite F]
    [Group.IsMetacyclic (AffineGroup F)] : (Nat.card F).Prime := by
  rcases subsingleton_or_nontrivial Fˣ with hsub | hnontriv
  · have hcardU : Nat.card Fˣ = 1 := Nat.card_eq_one_iff_unique.mpr ⟨hsub, inferInstance⟩
    rw [Nat.card_units] at hcardU
    have hpos : 2 ≤ Nat.card F := Finite.one_lt_card
    exact (by omega : Nat.card F = 2) ▸ Nat.prime_two
  · have hcyc : IsCyclic (commutator (AffineGroup F)) :=
      Group.IsMetacyclic.isCyclic_commutator (AffineGroup F)
    have hcycT : IsCyclic (affineTranslationSubgroup F) :=
      (MulEquiv.subgroupCongr (commutator_eq_translation F)).isCyclic.mp hcyc
    exact (isCyclic_translation_iff_prime_card F).mp hcycT

/-- **Classification of finite-field affine `Z`-groups and metacyclic groups**: for any finite
field `F`, the following three conditions are equivalent:
1. `TauCeti.AffineGroup F` is a `Z`-group;
2. `TauCeti.AffineGroup F` is metacyclic;
3. `Nat.card F` is prime. -/
theorem isZGroup_isMetacyclic_prime_card_tfae (F : Type*) [Field F] [Finite F] :
    List.TFAE
      [IsZGroup (AffineGroup F), Group.IsMetacyclic (AffineGroup F), (Nat.card F).Prime] := by
  tfae_have 1 → 3 := fun h ↦ @prime_card_of_isZGroup F _ _ h
  tfae_have 3 → 1 := isZGroup_of_prime_card F
  tfae_have 2 → 3 := fun h ↦ @prime_card_of_isMetacyclic F _ _ h
  tfae_have 3 → 2 := isMetacyclic_of_prime_card F
  tfae_finish

/-- Over a finite field `F`, `TauCeti.AffineGroup F` is a `Z`-group iff `Nat.card F` is prime. -/
theorem isZGroup_iff_prime_card (F : Type*) [Field F] [Finite F] :
    IsZGroup (AffineGroup F) ↔ (Nat.card F).Prime :=
  ⟨fun h ↦ @prime_card_of_isZGroup F _ _ h, isZGroup_of_prime_card F⟩

/-- Over a finite field `F`, `TauCeti.AffineGroup F` is metacyclic iff `Nat.card F` is prime. -/
theorem isMetacyclic_iff_prime_card (F : Type*) [Field F] [Finite F] :
    Group.IsMetacyclic (AffineGroup F) ↔ (Nat.card F).Prime :=
  ⟨fun h ↦ @prime_card_of_isMetacyclic F _ _ h, isMetacyclic_of_prime_card F⟩

/-- Over a finite field `F`, `TauCeti.AffineGroup F` is a `Z`-group iff it is metacyclic. -/
theorem isZGroup_iff_isMetacyclic (F : Type*) [Field F] [Finite F] :
    IsZGroup (AffineGroup F) ↔ Group.IsMetacyclic (AffineGroup F) :=
  (isZGroup_iff_prime_card F).trans (isMetacyclic_iff_prime_card F).symm

end FiniteField

/-! ### Nontriviality and concrete separating witnesses -/

section Witnesses

/-- Over any nontrivial ring `R`, `TauCeti.AffineGroup R` is nontrivial. -/
instance instNontrivial {R : Type*} [Ring R] [Nontrivial R] : Nontrivial (AffineGroup R) :=
  ⟨⟨1, SemidirectProduct.inl (Multiplicative.ofAdd 1), fun h ↦
    zero_ne_one (congrArg (fun x : AffineGroup R ↦ x.left.toAdd) h)⟩⟩

/-- Positive witness (`|F| = 2`, trivial unit group): `TauCeti.AffineGroup (ZMod 2)` is nontrivial
and nilpotent. -/
theorem isNilpotent_zmod_two : Group.IsNilpotent (AffineGroup (ZMod 2)) :=
  (isNilpotent_iff_subsingleton_units (ZMod 2)).mpr inferInstance

/-- Negative witness (`|F| = 3`, nontrivial unit group): `TauCeti.AffineGroup (ZMod 3)` is
solvable and a `Z`-group, yet not nilpotent. -/
theorem not_isNilpotent_zmod_three : ¬ Group.IsNilpotent (AffineGroup (ZMod 3)) := by
  have hne : (1 : ZMod 3) ≠ -1 := by decide
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [isNilpotent_iff_subsingleton_units, not_subsingleton_iff_nontrivial]
  exact ⟨⟨1, -1, fun h ↦ hne (congrArg Units.val h)⟩⟩

/-- Positive witness (`|F| = 2` prime): `TauCeti.AffineGroup (ZMod 2)` is a `Z`-group. -/
theorem isZGroup_zmod_two : IsZGroup (AffineGroup (ZMod 2)) :=
  isZGroup_of_prime_card (ZMod 2) (by rw [Nat.card_zmod]; exact Nat.prime_two)

/-- Positive non-abelian witness (`|F| = 3` prime): `TauCeti.AffineGroup (ZMod 3)` is a
`Z`-group. -/
theorem isZGroup_zmod_three : IsZGroup (AffineGroup (ZMod 3)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact isZGroup_of_prime_card (ZMod 3) (by rw [Nat.card_zmod]; exact Nat.prime_three)

/-- Negative witness (`|F| = 4` non-prime): `TauCeti.AffineGroup (GaloisField 2 2)` is solvable
(of order `12`) but not metacyclic. -/
theorem not_isMetacyclic_galoisField_two_two :
    ¬ Group.IsMetacyclic (AffineGroup (GaloisField 2 2)) := by
  rw [isMetacyclic_iff_prime_card, GaloisField.card 2 2 (by decide)]
  decide

/-- Negative witness (`|F| = 4` non-prime): `TauCeti.AffineGroup (GaloisField 2 2)` is not a
`Z`-group. -/
theorem not_isZGroup_galoisField_two_two :
    ¬ IsZGroup (AffineGroup (GaloisField 2 2)) := by
  rw [isZGroup_iff_prime_card, GaloisField.card 2 2 (by decide)]
  decide

end Witnesses

end TauCeti.AffineGroup
