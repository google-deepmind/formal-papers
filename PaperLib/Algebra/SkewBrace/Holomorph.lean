module

public import PaperLib.Algebra.SkewBrace.Trifactorized
public import PaperLib.GroupTheory.Holomorph.RegularSubgroup

import Mathlib.Data.ZMod.Basic

/-!
# Skew Left Braces and Regular Subgroups of the Holomorph

This module establishes the Guarnieri--Vendramin correspondence between skew left braces on an
additive group $(G, +)$ and regular subgroups of the holomorph
$\mathrm{Hol}(G, +) = (G, +) \rtimes \mathrm{Aut}(G, +)$ (represented canonically as
`Holomorph (Multiplicative G)`), together with the resulting isomorphism-class bijections, Sylow
$p$-subgroup reduction for finite $p$-groups, and the exact classification of left braces on
$\mathbb{Z}/4\mathbb{Z}$.

## Main declarations

* `SkewLeftBrace.toHolomorphHom`, `SkewLeftBrace.regularSubgroup`,
  `SkewLeftBrace.isRegularSubgroup_regularSubgroup`,
  `SkewLeftBrace.mulEquivRegularSubgroup`: embedding $(B, \cdot) \hookrightarrow
  \mathrm{Hol}(B, +)$ sending $a \mapsto (a, \lambda_a)$ onto a regular subgroup.
* `SkewLeftBrace.RegularSubgroupBrace`, `SkewLeftBrace.RegularSubgroupBrace.instSkewLeftBrace`,
  `SkewLeftBrace.RegularSubgroupBrace.instLeftBrace`,
  `SkewLeftBrace.RegularSubgroupBrace.addEquiv`, `SkewLeftBrace.RegularSubgroupBrace.mulEquiv`:
  canonical skew left brace (and left brace when $(G, +)$ is abelian) carried by any regular
  subgroup $H \le \mathrm{Hol}(G, +)$.
* `SkewLeftBrace.regularSubgroupBraceEquiv`,
  `SkewLeftBrace.nonempty_skewLeftBraceEquiv_iff_exists_aut_conj`,
  `SkewLeftBrace.nonempty_skewLeftBraceEquiv_iff_exists_holomorph_conj`,
  `LeftBrace.nonempty_leftBraceEquiv_iff_exists_aut_conj`,
  `LeftBrace.nonempty_leftBraceEquiv_iff_exists_holomorph_conj`: round-trip equivalence and
  identification of brace isomorphism with $\mathrm{Aut}(G, +)$-conjugacy and
  $\mathrm{Hol}(G, +)$-conjugacy of regular subgroups.
* `SkewLeftBraceOn`, `SkewLeftBraceIsoClass`, `LeftBraceOn`, `LeftBraceIsoClass`,
  `Holomorph.RegularSubgroup`, `Holomorph.RegularSubgroupConjClass`,
  `Holomorph.SylowRegularSubgroupConjClass`, `Holomorph.SylowRegularSubgroupPConjClass`:
  canonical isomorphism-class and conjugacy-class types.
* `SkewLeftBrace.isoClassEquivRegularSubgroupConjClass`,
  `LeftBrace.isoClassEquivRegularSubgroupConjClass`,
  `Holomorph.regularSubgroupConjClassEquivSylow`,
  `Holomorph.sylowRegularSubgroupPConjClass_surjective`,
  `SkewLeftBrace.isoClassEquivSylowRegularSubgroupConjClass`,
  `SkewLeftBrace.natCard_isoClass_le_sylowPConj`,
  `LeftBrace.isoClassEquivSylowRegularSubgroupConjClass`,
  `LeftBrace.natCard_isoClass_le_sylowPConj`: canonical bijections between brace isomorphism
  classes, $\mathrm{Hol}$-conjugacy classes of regular subgroups, and $\mathrm{Hol}$-conjugacy
  classes of regular subgroups inside a fixed Sylow $p$-subgroup $P$, together with $P$-conjugacy
  upper bounds.
* `LeftBrace.natCard_isoClass_zmod_four`: exact witness that there are precisely $2$ isomorphism
  classes of left braces with additive group $\mathbb{Z}/4\mathbb{Z}$.

## References

* A. Ballester-Bolinches, R. Esteban-Romero, V. Pérez-Calabuig, *Enumeration of left braces with
  additive group $C_4 \times C_4 \times C_4$*, arXiv:2210.12823 (2022) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open PaperLib (SkewLeftBraceEquiv)

/-! ### 1. Embedding a skew left brace into its additive holomorph -/

namespace SkewLeftBrace

section HolomorphEmbedding

variable {B : Type*} [SkewLeftBrace B]

variable (B) in
/-- The canonical embedding $(B, \cdot) \hookrightarrow \mathrm{Hol}(B, +)$ sending
$a \mapsto (a, \lambda_a)$. -/
def toHolomorphHom : B →* Holomorph (Multiplicative B) where
  toFun a := SemidirectProduct.mk (Multiplicative.ofAdd a) (lambdaMulAut B a)
  map_one' := by
    apply SemidirectProduct.ext
    · exact congrArg Multiplicative.ofAdd (one_eq_zero (A := B))
    · exact map_one (lambdaMulAut B)
  map_mul' a b := by
    apply SemidirectProduct.ext
    · change Multiplicative.ofAdd (a * b) =
        Multiplicative.ofAdd a * lambdaMulAut B a (Multiplicative.ofAdd b)
      rw [lambdaMulAut_apply, toAdd_ofAdd, ← ofAdd_add]
      exact congrArg Multiplicative.ofAdd (mul_eq_add_lambdaFun a b)
    · exact map_mul (lambdaMulAut B) a b

variable (B) in
/-- Definitional equality for `SkewLeftBrace.toHolomorphHom`. -/
theorem toHolomorphHom_def (a : B) :
    toHolomorphHom B a = SemidirectProduct.mk (Multiplicative.ofAdd a) (lambdaMulAut B a) := rfl

@[simp, grind =]
theorem toHolomorphHom_left (a : B) :
    (toHolomorphHom B a).left = Multiplicative.ofAdd a := rfl

@[simp, grind =]
theorem toHolomorphHom_right (a : B) :
    (toHolomorphHom B a).right = lambdaMulAut B a := rfl

/-- The canonical holomorph embedding `toHolomorphHom B` is injective. -/
theorem toHolomorphHom_injective : Function.Injective (toHolomorphHom B) := by
  intro a b hab
  exact Multiplicative.ofAdd.injective (congrArg SemidirectProduct.left hab)

variable (B) in
/-- The regular subgroup $H_B = \{(a, \lambda_a) \mid a \in B\} \le \mathrm{Hol}(B, +)$
associated to a skew left brace $B$. -/
def regularSubgroup : Subgroup (Holomorph (Multiplicative B)) :=
  (toHolomorphHom B).range

variable (B) in
/-- Definitional equality for `SkewLeftBrace.regularSubgroup`. -/
theorem regularSubgroup_def : regularSubgroup B = (toHolomorphHom B).range := rfl

@[simp, grind =]
theorem mem_regularSubgroup_iff (z : Holomorph (Multiplicative B)) :
    z ∈ regularSubgroup B ↔ ∃ a : B, toHolomorphHom B a = z := Iff.rfl

/-- The subgroup `regularSubgroup B` is a regular subgroup of `Holomorph (Multiplicative B)`. -/
theorem isRegularSubgroup_regularSubgroup :
    Holomorph.IsRegularSubgroup (regularSubgroup B) := by
  rw [Holomorph.isRegularSubgroup_iff_inf_autSubgroup_eq_bot_and_surjective_projLeft]
  refine ⟨?_, ?_⟩
  · rw [eq_bot_iff]
    intro z hz
    rw [Subgroup.mem_inf, mem_regularSubgroup_iff, Holomorph.mem_autSubgroup_iff] at hz
    rcases hz with ⟨⟨a, rfl⟩, ha⟩
    have ha0 : a = 0 := Multiplicative.ofAdd.injective ha
    have ha1 : a = 1 := ha0.trans (one_eq_zero (A := B)).symm
    rw [ha1, map_one]
    rfl
  · intro g
    refine ⟨⟨toHolomorphHom B g.toAdd, ⟨g.toAdd, rfl⟩⟩, ?_⟩
    simp [Holomorph.projLeft_def]

/-- The $\lambda$-map of `regularSubgroup B` recovers `lambdaMulAut B`. -/
@[simp, grind =]
theorem lambda_regularSubgroup (g : Multiplicative B) :
    (isRegularSubgroup_regularSubgroup (B := B)).lambda g = lambdaMulAut B g.toAdd := by
  have hmem : toHolomorphHom B g.toAdd ∈ regularSubgroup B := ⟨g.toAdd, rfl⟩
  simpa using (isRegularSubgroup_regularSubgroup (B := B)).lambda_eq_right_of_mem hmem

variable (B) in
/-- The multiplicative group isomorphism $(B, \cdot) \simeq_* H_B$ onto the regular subgroup
`regularSubgroup B`. -/
noncomputable def mulEquivRegularSubgroup : B ≃* regularSubgroup B :=
  MulEquiv.ofBijective (toHolomorphHom B).rangeRestrict
    ⟨fun _ _ h ↦ toHolomorphHom_injective (congrArg Subtype.val h),
      (toHolomorphHom B).rangeRestrict_surjective⟩

@[simp, grind =]
theorem mulEquivRegularSubgroup_apply (a : B) :
    (mulEquivRegularSubgroup B a : Holomorph (Multiplicative B)) = toHolomorphHom B a := rfl

end HolomorphEmbedding

/-! ### 2. Constructing a skew left brace from a regular subgroup -/

section RegularSubgroupBraceSection

/-- Carrier type of the skew left brace constructed from a regular subgroup
$H \le \mathrm{Hol}(G, +)$ of an additive group $G$: addition is inherited from $G$ and
multiplication is transported from $H$ along the bijective first-coordinate projection
$\pi_G|_H : H \xrightarrow{\sim} G$. -/
structure RegularSubgroupBrace {G : Type*} [AddGroup G]
    (H : Subgroup (Holomorph (Multiplicative G)))
    (hH : Holomorph.IsRegularSubgroup H) where
  /-- Wrap an element of $G$ into `RegularSubgroupBrace H hH`. -/
  ofAdd ::
  /-- Extract the underlying element of $G$. -/
  toAdd : G

namespace RegularSubgroupBrace

section AddGroupPart

variable {G : Type*} [AddGroup G] {H : Subgroup (Holomorph (Multiplicative G))}
  {hH : Holomorph.IsRegularSubgroup H}

/-- Extensionality for `RegularSubgroupBrace H hH`. -/
@[ext]
theorem ext {x y : RegularSubgroupBrace H hH} (h : x.toAdd = y.toAdd) : x = y := by
  cases x
  cases y
  cases h
  rfl

/-- The underlying bijection `RegularSubgroupBrace H hH ≃ G`. -/
def equiv : RegularSubgroupBrace H hH ≃ G := ⟨toAdd, ofAdd, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Definitional equality for `RegularSubgroupBrace.equiv`. -/
theorem equiv_def : equiv (H := H) (hH := hH) = ⟨toAdd, ofAdd, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =]
theorem equiv_apply (x : RegularSubgroupBrace H hH) : equiv x = x.toAdd := rfl

@[simp, grind =]
theorem equiv_symm_apply (g : G) : (equiv (H := H) (hH := hH)).symm g = ofAdd g := rfl

/-- The additive group structure on `RegularSubgroupBrace H hH` inherited from $G$. -/
instance instAddGroup : AddGroup (RegularSubgroupBrace H hH) where
  zero := ofAdd 0
  add x y := ofAdd (x.toAdd + y.toAdd)
  neg x := ofAdd (-x.toAdd)
  sub x y := ofAdd (x.toAdd - y.toAdd)
  nsmul n x := ofAdd (n • x.toAdd)
  zsmul n x := ofAdd (n • x.toAdd)
  add_assoc x y z := ext (add_assoc x.toAdd y.toAdd z.toAdd)
  zero_add x := ext (zero_add x.toAdd)
  add_zero x := ext (add_zero x.toAdd)
  neg_add_cancel x := ext (neg_add_cancel x.toAdd)
  sub_eq_add_neg x y := ext (sub_eq_add_neg x.toAdd y.toAdd)
  nsmul_zero x := ext (zero_nsmul x.toAdd)
  nsmul_succ n x := ext (succ_nsmul x.toAdd n)
  zsmul_zero' x := ext (zero_zsmul x.toAdd)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.toAdd)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.toAdd)

@[simp, grind =]
theorem toAdd_zero : (0 : RegularSubgroupBrace H hH).toAdd = 0 := rfl

@[simp, grind =]
theorem toAdd_add (x y : RegularSubgroupBrace H hH) : (x + y).toAdd = x.toAdd + y.toAdd := rfl

@[simp, grind =]
theorem toAdd_neg (x : RegularSubgroupBrace H hH) : (-x).toAdd = -x.toAdd := rfl

@[simp, grind =]
theorem toAdd_sub (x y : RegularSubgroupBrace H hH) : (x - y).toAdd = x.toAdd - y.toAdd := rfl

/-- The canonical bijection `RegularSubgroupBrace H hH ≃ H` given by $\pi_G|_H$. -/
noncomputable def equivSubgroup : RegularSubgroupBrace H hH ≃ H :=
  equiv.trans (Multiplicative.ofAdd.trans hH.projLeftEquiv.symm)

@[simp, grind =]
theorem coe_equivSubgroup (x : RegularSubgroupBrace H hH) :
    (equivSubgroup x : Holomorph (Multiplicative G)) =
      SemidirectProduct.mk (Multiplicative.ofAdd x.toAdd)
        (hH.lambda (Multiplicative.ofAdd x.toAdd)) :=
  hH.coe_projLeftEquiv_symm (Multiplicative.ofAdd x.toAdd)

@[simp, grind =]
theorem equivSubgroup_symm_toAdd (h : H) :
    (equivSubgroup.symm h : RegularSubgroupBrace H hH).toAdd = h.val.left.toAdd := rfl

/-- The multiplicative group structure on `RegularSubgroupBrace H hH` transported from $H$ along
`equivSubgroup`. -/
noncomputable instance instGroup : Group (RegularSubgroupBrace H hH) where
  one := equivSubgroup.symm 1
  mul x y := equivSubgroup.symm (equivSubgroup x * equivSubgroup y)
  inv x := equivSubgroup.symm (equivSubgroup x)⁻¹
  mul_assoc x y z := by
    change equivSubgroup.symm
        (equivSubgroup (equivSubgroup.symm (equivSubgroup x * equivSubgroup y)) *
          equivSubgroup z) =
      equivSubgroup.symm (equivSubgroup x *
        equivSubgroup (equivSubgroup.symm (equivSubgroup y * equivSubgroup z)))
    simp [mul_assoc]
  one_mul x := by
    change equivSubgroup.symm (equivSubgroup (equivSubgroup.symm 1) * equivSubgroup x) = x
    simp
  mul_one x := by
    change equivSubgroup.symm (equivSubgroup x * equivSubgroup (equivSubgroup.symm 1)) = x
    simp
  inv_mul_cancel x := by
    change equivSubgroup.symm (equivSubgroup (equivSubgroup.symm (equivSubgroup x)⁻¹) *
      equivSubgroup x) = equivSubgroup.symm 1
    simp

/-- The underlying additive element of `1 : RegularSubgroupBrace H hH` is `0`. -/
@[simp, grind =]
theorem toAdd_one : (1 : RegularSubgroupBrace H hH).toAdd = 0 := rfl

/-- Multiplication formula in `RegularSubgroupBrace H hH`:
`x * y = x + λ_x(y)`. -/
theorem toAdd_mul (x y : RegularSubgroupBrace H hH) :
    (x * y).toAdd =
      x.toAdd +
        (hH.lambda (Multiplicative.ofAdd x.toAdd) (Multiplicative.ofAdd y.toAdd)).toAdd := by
  change (equivSubgroup x * equivSubgroup y : H).val.left.toAdd = _
  rw [Subgroup.coe_mul, Holomorph.mul_left, coe_equivSubgroup, coe_equivSubgroup]
  rfl

/-- `RegularSubgroupBrace H hH` is a skew left brace. -/
noncomputable instance instSkewLeftBrace : SkewLeftBrace (RegularSubgroupBrace H hH) where
  mul_add x y z := by
    apply ext
    simp only [toAdd_mul, toAdd_add, toAdd_sub]
    have hadd :
        (hH.lambda (Multiplicative.ofAdd x.toAdd)
          (Multiplicative.ofAdd (y.toAdd + z.toAdd))).toAdd =
          (hH.lambda (Multiplicative.ofAdd x.toAdd) (Multiplicative.ofAdd y.toAdd)).toAdd +
            (hH.lambda (Multiplicative.ofAdd x.toAdd) (Multiplicative.ofAdd z.toAdd)).toAdd := by
      rw [ofAdd_add, map_mul]
      rfl
    rw [hadd]
    simp only [sub_eq_add_neg, add_assoc, neg_add_cancel_left]

/-- The additive group isomorphism `(RegularSubgroupBrace H hH, +) ≃+ G`. -/
def addEquiv : RegularSubgroupBrace H hH ≃+ G where
  toEquiv := equiv
  map_add' _ _ := rfl

@[simp, grind =]
theorem addEquiv_apply (x : RegularSubgroupBrace H hH) : addEquiv x = x.toAdd := rfl

@[simp, grind =]
theorem addEquiv_symm_apply (g : G) :
    (addEquiv (H := H) (hH := hH)).symm g = ofAdd g := rfl

/-- The multiplicative group isomorphism `(RegularSubgroupBrace H hH, ·) ≃* H`. -/
noncomputable def mulEquiv : RegularSubgroupBrace H hH ≃* H where
  toEquiv := equivSubgroup
  map_mul' x y := by
    change equivSubgroup (equivSubgroup.symm (equivSubgroup x * equivSubgroup y)) = _
    simp

@[simp, grind =]
theorem mulEquiv_apply (x : RegularSubgroupBrace H hH) :
    (mulEquiv x : Holomorph (Multiplicative G)) =
      SemidirectProduct.mk (Multiplicative.ofAdd x.toAdd)
        (hH.lambda (Multiplicative.ofAdd x.toAdd)) :=
  coe_equivSubgroup x

@[simp, grind =]
theorem mulEquiv_symm_toAdd (h : H) :
    ((mulEquiv (H := H) (hH := hH)).symm h).toAdd = h.val.left.toAdd := rfl

/-- The $\lambda$-map of `RegularSubgroupBrace H hH` agrees with `hH.lambda`. -/
theorem lambdaFun_toAdd (x y : RegularSubgroupBrace H hH) :
    (SkewLeftBrace.lambdaFun x y).toAdd =
      (hH.lambda (Multiplicative.ofAdd x.toAdd) (Multiplicative.ofAdd y.toAdd)).toAdd := by
  rw [SkewLeftBrace.lambdaFun_apply, toAdd_add, toAdd_neg, toAdd_mul, neg_add_cancel_left]

/-- Pushing `regularSubgroup (RegularSubgroupBrace H hH)` along `addEquiv` recovers $H$. -/
theorem regularSubgroup_map_addEquiv :
    (SkewLeftBrace.regularSubgroup (RegularSubgroupBrace H hH)).map
      (Holomorph.congr addEquiv.toMultiplicative).toMonoidHom = H := by
  ext z
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, mem_regularSubgroup_iff]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    convert hH.mk_lambda_mem (Multiplicative.ofAdd a.toAdd) using 1
    apply SemidirectProduct.ext
    · rw [Holomorph.congr_left]; rfl
    · ext x; rw [Holomorph.congr_right, MulAut.congr_apply]
      change Multiplicative.ofAdd (SkewLeftBrace.lambdaFun a (ofAdd x.toAdd)).toAdd = _
      rw [lambdaFun_toAdd]; rfl
  · intro hz
    let a : RegularSubgroupBrace H hH := ofAdd z.left.toAdd
    refine ⟨toHolomorphHom _ a, ⟨a, rfl⟩, ?_⟩
    apply SemidirectProduct.ext
    · rw [Holomorph.congr_left]; rfl
    · ext x; rw [Holomorph.congr_right, MulAut.congr_apply]
      change Multiplicative.ofAdd (SkewLeftBrace.lambdaFun a (ofAdd x.toAdd)).toAdd = z.right x
      rw [lambdaFun_toAdd, show hH.lambda (Multiplicative.ofAdd a.toAdd) = z.right by
        simpa [a] using hH.lambda_eq_right_of_mem hz]
      rfl

/-- Finite instance for `RegularSubgroupBrace H hH` when $G$ is finite. -/
instance instFinite [Finite G] : Finite (RegularSubgroupBrace H hH) :=
  Finite.of_equiv G equiv.symm

end AddGroupPart

section AddCommGroupPart

variable {G : Type*} [AddCommGroup G] {H : Subgroup (Holomorph (Multiplicative G))}
  {hH : Holomorph.IsRegularSubgroup H}

/-- When $G$ is an additive commutative group, so is `RegularSubgroupBrace H hH`. -/
instance instAddCommGroup : AddCommGroup (RegularSubgroupBrace H hH) where
  add_comm x y := ext (add_comm x.toAdd y.toAdd)

/-- When $(G, +)$ is abelian, `RegularSubgroupBrace H hH` is a left brace. -/
noncomputable instance instLeftBrace : LeftBrace (RegularSubgroupBrace H hH) where
  mul_add_add_self x y z := by
    rw [SkewLeftBrace.mul_add x y z, sub_eq_add_neg, add_assoc (x * y), add_comm (-x) (x * z),
      add_assoc (x * y), add_assoc (x * z), neg_add_cancel, add_zero]

end AddCommGroupPart

end RegularSubgroupBrace

/-- Round-trip isomorphism between any skew left brace $B$ and the brace reconstructed from its
regular subgroup `regularSubgroup B`. -/
noncomputable def regularSubgroupBraceEquiv (B : Type*) [SkewLeftBrace B] :
    SkewLeftBraceEquiv B
      (RegularSubgroupBrace (regularSubgroup B) isRegularSubgroup_regularSubgroup) where
  toFun a := RegularSubgroupBrace.ofAdd a
  invFun x := x.toAdd
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' a b := RegularSubgroupBrace.ext <| by
    rw [RegularSubgroupBrace.toAdd_mul, lambda_regularSubgroup, lambdaMulAut_apply]
    exact mul_eq_add_lambdaFun a b

@[simp, grind =]
theorem regularSubgroupBraceEquiv_apply {B : Type*} [SkewLeftBrace B] (a : B) :
    regularSubgroupBraceEquiv B a = RegularSubgroupBrace.ofAdd a := rfl

@[simp, grind =]
theorem regularSubgroupBraceEquiv_symm_apply {B : Type*} [SkewLeftBrace B]
    (x : RegularSubgroupBrace (regularSubgroup B) isRegularSubgroup_regularSubgroup) :
    (regularSubgroupBraceEquiv B).symm x = x.toAdd := rfl

/-- Transporting `regularSubgroup A` along the additive part of a skew left brace isomorphism
$e : A \simeq B$ yields `regularSubgroup B`. -/
theorem regularSubgroup_map_skewLeftBraceEquiv {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B]
    (e : SkewLeftBraceEquiv A B) :
    (regularSubgroup A).map (Holomorph.congr e.toAddEquiv.toMultiplicative).toMonoidHom =
      regularSubgroup B := by
  ext z
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, mem_regularSubgroup_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    refine ⟨e a, SemidirectProduct.ext (by rw [Holomorph.congr_left]; rfl) ?_⟩
    ext x; rw [Holomorph.congr_right, MulAut.congr_apply]
    change Multiplicative.ofAdd (lambdaFun (e a) x.toAdd) =
      Multiplicative.ofAdd (e (lambdaFun a (e.symm x.toAdd)))
    rw [e.map_lambdaFun, e.apply_symm_apply]
  · rintro ⟨b, rfl⟩
    refine ⟨toHolomorphHom A (e.symm b), ⟨e.symm b, rfl⟩, SemidirectProduct.ext
      (by rw [Holomorph.congr_left]; exact congrArg Multiplicative.ofAdd (e.apply_symm_apply b)) ?_⟩
    ext x; rw [Holomorph.congr_right, MulAut.congr_apply]
    change Multiplicative.ofAdd (e (lambdaFun (e.symm b) (e.symm x.toAdd))) =
      Multiplicative.ofAdd (lambdaFun b x.toAdd)
    rw [e.map_lambdaFun, e.apply_symm_apply, e.apply_symm_apply]

end RegularSubgroupBraceSection

/-! ### 3. Conjugacy of regular subgroups equals isomorphism of skew left braces -/

section ConjugacyAndIsomorphism

variable {G : Type*} [AddGroup G]

/-- Auxiliary: conjugating by `SemidirectProduct.inr β` in `Holomorph G` coincides with applying
`Holomorph.congr β`. -/
theorem holomorph_conj_inr_eq_congr {M : Type*} [Group M] (β : MulAut M) :
    MulAut.conj (SemidirectProduct.inr β : Holomorph M) = Holomorph.congr β := by
  ext z
  · rw [Holomorph.congr_left]
    change (SemidirectProduct.inr β * z * (SemidirectProduct.inr β)⁻¹ : Holomorph M).left = β z.left
    simp
  · rw [Holomorph.congr_right]
    change ((SemidirectProduct.inr β * z * (SemidirectProduct.inr β)⁻¹ : Holomorph M).right) _ =
      (MulAut.congr β z.right) _
    simp

/-- Two regular subgroups $H_1, H_2 \le \mathrm{Hol}(G, +)$ yield isomorphic skew left braces if
and only if they are conjugate by an element of $\mathrm{Aut}(G, +)$. -/
theorem nonempty_skewLeftBraceEquiv_iff_exists_aut_conj
    {H₁ H₂ : Subgroup (Holomorph (Multiplicative G))}
    (h₁ : Holomorph.IsRegularSubgroup H₁) (h₂ : Holomorph.IsRegularSubgroup H₂) :
    Nonempty (SkewLeftBraceEquiv (RegularSubgroupBrace H₁ h₁) (RegularSubgroupBrace H₂ h₂)) ↔
      ∃ β : MulAut (Multiplicative G),
        H₁.map (MulAut.conj (SemidirectProduct.inr β : Holomorph (Multiplicative G))).toMonoidHom =
          H₂ := by
  constructor
  · rintro ⟨e⟩
    let φ : AddAut G :=
      { toFun := fun g ↦ (e (RegularSubgroupBrace.ofAdd g)).toAdd
        invFun := fun g ↦ (e.symm (RegularSubgroupBrace.ofAdd g)).toAdd
        left_inv := fun g ↦ congrArg RegularSubgroupBrace.toAdd
          (e.symm_apply_apply (RegularSubgroupBrace.ofAdd g))
        right_inv := fun g ↦ congrArg RegularSubgroupBrace.toAdd
          (e.apply_symm_apply (RegularSubgroupBrace.ofAdd g))
        map_add' := fun x y ↦ congrArg RegularSubgroupBrace.toAdd
          (e.map_add (RegularSubgroupBrace.ofAdd x) (RegularSubgroupBrace.ofAdd y)) }
    refine ⟨φ.toMultiplicative, ?_⟩
    rw [holomorph_conj_inr_eq_congr]
    have hlamEq : ∀ (a : RegularSubgroupBrace H₁ h₁) (x : Multiplicative G),
        h₂.lambda (φ.toMultiplicative (Multiplicative.ofAdd a.toAdd)) x =
          MulAut.congr φ.toMultiplicative (h₁.lambda (Multiplicative.ofAdd a.toAdd)) x := by
      intro a x; apply Multiplicative.toAdd.injective; rw [MulAut.congr_apply]
      have h1 := RegularSubgroupBrace.lambdaFun_toAdd (H := H₁) (hH := h₁)
        a (RegularSubgroupBrace.ofAdd (φ.symm x.toAdd))
      have h2 := RegularSubgroupBrace.lambdaFun_toAdd (H := H₂) (hH := h₂)
        (e a) (RegularSubgroupBrace.ofAdd x.toAdd)
      have he := congrArg RegularSubgroupBrace.toAdd
        (e.map_lambdaFun a (e.symm (RegularSubgroupBrace.ofAdd x.toAdd)))
      rw [e.apply_symm_apply] at he
      exact h2.symm.trans (he.symm.trans (congrArg φ h1))
    ext z; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]; refine ⟨?_, ?_⟩
    · rintro ⟨w, hw, rfl⟩
      convert h₂.mk_lambda_mem (φ.toMultiplicative w.left) using 1
      refine SemidirectProduct.ext (by rw [Holomorph.congr_left]) ?_
      rw [Holomorph.congr_right, ← h₁.lambda_eq_right_of_mem hw]
      ext x; exact (hlamEq (RegularSubgroupBrace.ofAdd w.left.toAdd) x).symm
    · intro hz
      let a : RegularSubgroupBrace H₁ h₁ := e.symm (RegularSubgroupBrace.ofAdd z.left.toAdd)
      have hleft : φ.toMultiplicative (Multiplicative.ofAdd a.toAdd) = z.left :=
        Multiplicative.toAdd.injective <| congrArg RegularSubgroupBrace.toAdd
          (e.apply_symm_apply (RegularSubgroupBrace.ofAdd z.left.toAdd))
      refine ⟨SemidirectProduct.mk (Multiplicative.ofAdd a.toAdd)
        (h₁.lambda (Multiplicative.ofAdd a.toAdd)), h₁.mk_lambda_mem _,
        SemidirectProduct.ext (by rw [Holomorph.congr_left]; exact hleft) ?_⟩
      rw [Holomorph.congr_right]; ext x
      rw [← h₂.lambda_eq_right_of_mem hz, ← hleft]; exact (hlamEq a x).symm
  · rintro ⟨β, hβ⟩
    let φ : AddAut G := MulAutMultiplicative G β
    have hφ : ∀ g : G, φ g = (β (Multiplicative.ofAdd g)).toAdd := fun _ ↦ rfl
    have hlam : ∀ g : G, h₂.lambda (Multiplicative.ofAdd (φ g)) =
        β * h₁.lambda (Multiplicative.ofAdd g) * β⁻¹ := fun g ↦ by
      have hmem : (SemidirectProduct.inr β : Holomorph (Multiplicative G)) *
          SemidirectProduct.mk (Multiplicative.ofAdd g) (h₁.lambda (Multiplicative.ofAdd g)) *
          (SemidirectProduct.inr β : Holomorph (Multiplicative G))⁻¹ ∈ H₂ := by
        rw [← hβ]; exact ⟨_, h₁.mk_lambda_mem (Multiplicative.ofAdd g), rfl⟩
      simpa [Holomorph.mul_left, Holomorph.inv_left, hφ] using h₂.lambda_eq_right_of_mem hmem
    refine ⟨{
      toFun := fun x ↦ RegularSubgroupBrace.ofAdd (φ x.toAdd)
      invFun := fun y ↦ RegularSubgroupBrace.ofAdd (φ.symm y.toAdd)
      left_inv := fun x ↦ RegularSubgroupBrace.ext (φ.symm_apply_apply x.toAdd)
      right_inv := fun y ↦ RegularSubgroupBrace.ext (φ.apply_symm_apply y.toAdd)
      map_add' := fun x y ↦ RegularSubgroupBrace.ext (map_add φ x.toAdd y.toAdd)
      map_mul' := fun x y ↦ RegularSubgroupBrace.ext <| by
        change φ (x * y).toAdd =
          (RegularSubgroupBrace.ofAdd (φ x.toAdd) * RegularSubgroupBrace.ofAdd (φ y.toAdd)).toAdd
        rw [RegularSubgroupBrace.toAdd_mul, RegularSubgroupBrace.toAdd_mul, map_add, hlam]
        congr 1
        have hβinv : β⁻¹ (Multiplicative.ofAdd (φ y.toAdd)) = Multiplicative.ofAdd y.toAdd :=
          β.symm_apply_apply _
        change (β (h₁.lambda (Multiplicative.ofAdd x.toAdd) (Multiplicative.ofAdd y.toAdd))).toAdd =
          ((β * h₁.lambda (Multiplicative.ofAdd x.toAdd) * β⁻¹)
            (Multiplicative.ofAdd (φ y.toAdd))).toAdd
        simp [hβinv] }⟩

/-- Two regular subgroups $H_1, H_2 \le \mathrm{Hol}(G, +)$ yield isomorphic skew left braces if
and only if they are conjugate in $\mathrm{Hol}(G, +)$. -/
theorem nonempty_skewLeftBraceEquiv_iff_exists_holomorph_conj
    {H₁ H₂ : Subgroup (Holomorph (Multiplicative G))}
    (h₁ : Holomorph.IsRegularSubgroup H₁) (h₂ : Holomorph.IsRegularSubgroup H₂) :
    Nonempty (SkewLeftBraceEquiv (RegularSubgroupBrace H₁ h₁) (RegularSubgroupBrace H₂ h₂)) ↔
      ∃ z : Holomorph (Multiplicative G), H₁.map (MulAut.conj z).toMonoidHom = H₂ := by
  rw [nonempty_skewLeftBraceEquiv_iff_exists_aut_conj,
    ← h₁.exists_holomorph_conj_iff_exists_aut_conj]

end ConjugacyAndIsomorphism

end SkewLeftBrace

namespace LeftBrace

section ConjugacyAndIsomorphism

variable {G : Type*} [AddCommGroup G]

/-- Conversion from `SkewLeftBraceEquiv` to `LeftBraceEquiv` between left braces. -/
def leftBraceEquivOfSkewLeftBraceEquiv {A B : Type*} [LeftBrace A] [LeftBrace B]
    (e : SkewLeftBraceEquiv A B) : LeftBraceEquiv A B where
  toAddEquiv := e.toAddEquiv
  map_mul' := e.map_mul'

@[simp, grind =]
theorem leftBraceEquivOfSkewLeftBraceEquiv_apply {A B : Type*} [LeftBrace A] [LeftBrace B]
    (e : SkewLeftBraceEquiv A B) (a : A) :
    leftBraceEquivOfSkewLeftBraceEquiv e a = e a := rfl

@[simp, grind =]
theorem leftBraceEquivOfSkewLeftBraceEquiv_symm_apply {A B : Type*} [LeftBrace A] [LeftBrace B]
    (e : SkewLeftBraceEquiv A B) (b : B) :
    (leftBraceEquivOfSkewLeftBraceEquiv e).symm b = e.symm b := rfl

/-- Conversion from `LeftBraceEquiv` to `SkewLeftBraceEquiv` between left braces. -/
def skewLeftBraceEquivOfLeftBraceEquiv {A B : Type*} [LeftBrace A] [LeftBrace B]
    (e : LeftBraceEquiv A B) : SkewLeftBraceEquiv A B where
  toAddEquiv := e.toAddEquiv
  map_mul' := e.map_mul'

@[simp, grind =]
theorem skewLeftBraceEquivOfLeftBraceEquiv_apply {A B : Type*} [LeftBrace A] [LeftBrace B]
    (e : LeftBraceEquiv A B) (a : A) :
    skewLeftBraceEquivOfLeftBraceEquiv e a = e a := rfl

@[simp, grind =]
theorem skewLeftBraceEquivOfLeftBraceEquiv_symm_apply {A B : Type*} [LeftBrace A] [LeftBrace B]
    (e : LeftBraceEquiv A B) (b : B) :
    (skewLeftBraceEquivOfLeftBraceEquiv e).symm b = e.symm b := rfl

/-- Two regular subgroups $H_1, H_2 \le \mathrm{Hol}(G, +)$ of an abelian group $G$ yield
isomorphic left braces if and only if they are conjugate by an element of $\mathrm{Aut}(G, +)$. -/
theorem nonempty_leftBraceEquiv_iff_exists_aut_conj
    {H₁ H₂ : Subgroup (Holomorph (Multiplicative G))}
    (h₁ : Holomorph.IsRegularSubgroup H₁) (h₂ : Holomorph.IsRegularSubgroup H₂) :
    Nonempty (LeftBraceEquiv (SkewLeftBrace.RegularSubgroupBrace H₁ h₁)
        (SkewLeftBrace.RegularSubgroupBrace H₂ h₂)) ↔
      ∃ β : MulAut (Multiplicative G),
        H₁.map (MulAut.conj (SemidirectProduct.inr β : Holomorph (Multiplicative G))).toMonoidHom =
          H₂ := by
  rw [← SkewLeftBrace.nonempty_skewLeftBraceEquiv_iff_exists_aut_conj h₁ h₂]
  exact ⟨fun ⟨e⟩ ↦ ⟨skewLeftBraceEquivOfLeftBraceEquiv e⟩,
    fun ⟨e⟩ ↦ ⟨leftBraceEquivOfSkewLeftBraceEquiv e⟩⟩

/-- Two regular subgroups $H_1, H_2 \le \mathrm{Hol}(G, +)$ of an abelian group $G$ yield
isomorphic left braces if and only if they are conjugate in $\mathrm{Hol}(G, +)$. -/
theorem nonempty_leftBraceEquiv_iff_exists_holomorph_conj
    {H₁ H₂ : Subgroup (Holomorph (Multiplicative G))}
    (h₁ : Holomorph.IsRegularSubgroup H₁) (h₂ : Holomorph.IsRegularSubgroup H₂) :
    Nonempty (LeftBraceEquiv (SkewLeftBrace.RegularSubgroupBrace H₁ h₁)
        (SkewLeftBrace.RegularSubgroupBrace H₂ h₂)) ↔
      ∃ z : Holomorph (Multiplicative G), H₁.map (MulAut.conj z).toMonoidHom = H₂ := by
  rw [nonempty_leftBraceEquiv_iff_exists_aut_conj,
    ← h₁.exists_holomorph_conj_iff_exists_aut_conj]

end ConjugacyAndIsomorphism

end LeftBrace

/-! ### 4. Canonical isomorphism-class and conjugacy-class bijections -/

section ClassBijections

/-- A skew left brace structure on a fixed additive group `(G, +)`: a multiplicative group
structure on `G` compatible with the fixed additive group structure of `G`. -/
structure SkewLeftBraceOn (G : Type*) [AddGroup G] where
  /-- The multiplicative group structure on `G`. -/
  mulGroup : Group G
  /-- Skew left distributivity $a \cdot (b + c) = a \cdot b - a + a \cdot c$. -/
  mul_add : ∀ a b c : G, @HMul.hMul _ _ _ (@instHMul _ mulGroup.toMul) a (b + c) =
    @HMul.hMul _ _ _ (@instHMul _ mulGroup.toMul) a b - a +
      @HMul.hMul _ _ _ (@instHMul _ mulGroup.toMul) a c

namespace SkewLeftBraceOn

/-- Extensionality for `SkewLeftBraceOn G`: two skew left brace structures on `(G, +)` are equal
when their multiplicative group structures coincide. -/
@[ext]
theorem ext {G : Type*} [AddGroup G] {B₁ B₂ : SkewLeftBraceOn G} (h : B₁.mulGroup = B₂.mulGroup) :
    B₁ = B₂ := by
  cases B₁; cases B₂; cases h; rfl

/-- Carrier wrapper equipping `G` with the `SkewLeftBrace` instance of `B : SkewLeftBraceOn G`. -/
structure Carrier {G : Type*} [AddGroup G] (B : SkewLeftBraceOn G) where
  /-- Wrap an element of `G`. -/
  ofAdd ::
  /-- Unwrap to `G`. -/
  toAdd : G

variable {G : Type*} [AddGroup G]

/-- Extensionality for `SkewLeftBraceOn.Carrier`. -/
@[ext]
theorem Carrier.ext {B : SkewLeftBraceOn G} {x y : B.Carrier} (h : x.toAdd = y.toAdd) : x = y := by
  cases x; cases y; cases h; rfl

/-- Additive group structure on `B.Carrier` inherited from `G`. -/
instance Carrier.instAddGroup (B : SkewLeftBraceOn G) : AddGroup B.Carrier where
  zero := ⟨0⟩
  add x y := ⟨x.toAdd + y.toAdd⟩
  neg x := ⟨-x.toAdd⟩
  sub x y := ⟨x.toAdd - y.toAdd⟩
  nsmul n x := ⟨n • x.toAdd⟩
  zsmul n x := ⟨n • x.toAdd⟩
  add_assoc _ _ _ := Carrier.ext (add_assoc _ _ _)
  zero_add _ := Carrier.ext (zero_add _)
  add_zero _ := Carrier.ext (add_zero _)
  neg_add_cancel _ := Carrier.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := Carrier.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := Carrier.ext (zero_nsmul _)
  nsmul_succ _ _ := Carrier.ext (succ_nsmul _ _)
  zsmul_zero' _ := Carrier.ext (zero_zsmul _)
  zsmul_succ' _ _ := Carrier.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := Carrier.ext (SubNegMonoid.zsmul_neg' _ _)

/-- Multiplicative group structure on `B.Carrier` from `B.mulGroup`. -/
instance Carrier.instGroup (B : SkewLeftBraceOn G) : Group B.Carrier :=
  let _ : Group G := B.mulGroup
  { one := ⟨1⟩
    mul x y := ⟨x.toAdd * y.toAdd⟩
    inv x := ⟨x.toAdd⁻¹⟩
    mul_assoc x y z := Carrier.ext (mul_assoc x.toAdd y.toAdd z.toAdd)
    one_mul x := Carrier.ext (one_mul x.toAdd)
    mul_one x := Carrier.ext (mul_one x.toAdd)
    inv_mul_cancel x := Carrier.ext (inv_mul_cancel x.toAdd) }

/-- Skew left brace instance on `B.Carrier`. -/
instance Carrier.instSkewLeftBrace (B : SkewLeftBraceOn G) : SkewLeftBrace B.Carrier where
  mul_add x y z := Carrier.ext (B.mul_add x.toAdd y.toAdd z.toAdd)

/-- The canonical additive group isomorphism `B.Carrier ≃+ G`. -/
def addEquiv (B : SkewLeftBraceOn G) : B.Carrier ≃+ G where
  toFun := Carrier.toAdd
  invFun := Carrier.ofAdd
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp, grind =]
theorem addEquiv_apply (B : SkewLeftBraceOn G) (x : B.Carrier) : B.addEquiv x = x.toAdd := rfl

@[simp, grind =]
theorem addEquiv_symm_apply (B : SkewLeftBraceOn G) (g : G) :
    B.addEquiv.symm g = Carrier.ofAdd g := rfl

/-- Regular subgroup in `Holomorph (Multiplicative G)` associated to `B : SkewLeftBraceOn G`. -/
def regularSubgroup (B : SkewLeftBraceOn G) : Subgroup (Holomorph (Multiplicative G)) :=
  (SkewLeftBrace.regularSubgroup B.Carrier).map
    (Holomorph.congr B.addEquiv.toMultiplicative).toMonoidHom

/-- The subgroup `B.regularSubgroup` is regular in `Holomorph (Multiplicative G)`. -/
theorem isRegularSubgroup_regularSubgroup (B : SkewLeftBraceOn G) :
    Holomorph.IsRegularSubgroup B.regularSubgroup := by
  rw [Holomorph.isRegularSubgroup_iff_inf_autSubgroup_eq_bot_and_surjective_projLeft]
  have hreg := SkewLeftBrace.isRegularSubgroup_regularSubgroup (B := B.Carrier)
  refine ⟨eq_bot_iff.mpr fun z hz ↦ ?_, fun g ↦ ?_⟩
  · rw [Subgroup.mem_inf, regularSubgroup, Subgroup.mem_map, Holomorph.mem_autSubgroup_iff] at hz
    rcases hz with ⟨⟨w, hw, rfl⟩, hleft⟩
    have hleft' : B.addEquiv.toMultiplicative w.left = 1 := by
      simpa [Holomorph.congr_left] using hleft
    have hw1 : w.left = 1 :=
      B.addEquiv.toMultiplicative.injective (hleft'.trans (map_one _).symm)
    have hwbot : w ∈ SkewLeftBrace.regularSubgroup B.Carrier ⊓ Holomorph.autSubgroup _ :=
      ⟨hw, (Holomorph.mem_autSubgroup_iff w).mpr hw1⟩
    rw [hreg.inf_autSubgroup_eq_bot, Subgroup.mem_bot] at hwbot
    simp [hwbot]
  · let a : B.Carrier := B.addEquiv.symm g.toAdd
    refine ⟨⟨Holomorph.congr B.addEquiv.toMultiplicative (SkewLeftBrace.toHolomorphHom _ a),
      ⟨SkewLeftBrace.toHolomorphHom _ a, ⟨a, rfl⟩, rfl⟩⟩, ?_⟩
    change (Holomorph.congr B.addEquiv.toMultiplicative (SkewLeftBrace.toHolomorphHom _ a)).left = g
    rw [Holomorph.congr_left]; rfl

/-- Transport any skew left brace `A` with additive isomorphism `e : A ≃+ G` into
`SkewLeftBraceOn G`. -/
def ofAddEquiv {A : Type*} [SkewLeftBrace A] (e : A ≃+ G) : SkewLeftBraceOn G where
  mulGroup :=
    { one := e 1
      mul x y := e (e.symm x * e.symm y)
      inv x := e (e.symm x)⁻¹
      mul_assoc x y z := by
        change e (e.symm (e (e.symm x * e.symm y)) * e.symm z) =
          e (e.symm x * e.symm (e (e.symm y * e.symm z)))
        simp [mul_assoc]
      one_mul x := by change e (e.symm (e 1) * e.symm x) = x; simp
      mul_one x := by change e (e.symm x * e.symm (e 1)) = x; simp
      inv_mul_cancel x := by change e (e.symm (e (e.symm x)⁻¹) * e.symm x) = e 1; simp }
  mul_add a b c := by
    change e (e.symm a * e.symm (b + c)) = e (e.symm a * e.symm b) - a + e (e.symm a * e.symm c)
    rw [map_add e.symm, SkewLeftBrace.mul_add, map_add, map_sub, e.apply_symm_apply]

/-- Canonical skew left brace isomorphism `A ≃ (ofAddEquiv e).Carrier`. -/
def equivOfAddEquiv {A : Type*} [SkewLeftBrace A] (e : A ≃+ G) :
    SkewLeftBraceEquiv A (ofAddEquiv e).Carrier where
  toFun a := Carrier.ofAdd (e a)
  invFun x := e.symm x.toAdd
  left_inv a := e.symm_apply_apply a
  right_inv x := Carrier.ext (e.apply_symm_apply x.toAdd)
  map_add' a b := Carrier.ext (map_add e a b)
  map_mul' a b := Carrier.ext (by change e (a * b) = e (e.symm (e a) * e.symm (e b)); simp)

@[simp, grind =]
theorem equivOfAddEquiv_apply {A : Type*} [SkewLeftBrace A] (e : A ≃+ G) (a : A) :
    equivOfAddEquiv e a = Carrier.ofAdd (e a) := rfl

@[simp, grind =]
theorem equivOfAddEquiv_symm_apply {A : Type*} [SkewLeftBrace A] (e : A ≃+ G)
    (x : (ofAddEquiv e).Carrier) :
    (equivOfAddEquiv e).symm x = e.symm x.toAdd := rfl

end SkewLeftBraceOn

/-- Isomorphism equivalence relation on `SkewLeftBraceOn G`. -/
def SkewLeftBraceOn.isoSetoid (G : Type*) [AddGroup G] : Setoid (SkewLeftBraceOn G) where
  r B₁ B₂ := Nonempty (SkewLeftBraceEquiv B₁.Carrier B₂.Carrier)
  iseqv := ⟨fun B ↦ ⟨SkewLeftBraceEquiv.refl B.Carrier⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩,
    fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- The type of isomorphism classes of skew left braces with additive group `(G, +)`. -/
def SkewLeftBraceIsoClass (G : Type*) [AddGroup G] : Type _ :=
  Quotient (SkewLeftBraceOn.isoSetoid G)

namespace SkewLeftBraceIsoClass

/-- Map any skew left brace `A` with additive isomorphism `e : A ≃+ G` to its class in
`SkewLeftBraceIsoClass G`. -/
def ofAddEquiv {G A : Type*} [AddGroup G] [SkewLeftBrace A] (e : A ≃+ G) :
    SkewLeftBraceIsoClass G :=
  Quotient.mk (SkewLeftBraceOn.isoSetoid G) (SkewLeftBraceOn.ofAddEquiv e)

/-- Two skew left braces map to the same class in `SkewLeftBraceIsoClass G` if and only if they
are isomorphic as skew left braces. -/
theorem ofAddEquiv_eq_iff {G A B : Type*} [AddGroup G] [SkewLeftBrace A] [SkewLeftBrace B]
    (eA : A ≃+ G) (eB : B ≃+ G) :
    ofAddEquiv eA = ofAddEquiv eB ↔ Nonempty (SkewLeftBraceEquiv A B) := by
  change Quotient.mk (SkewLeftBraceOn.isoSetoid G) (SkewLeftBraceOn.ofAddEquiv eA) =
    Quotient.mk (SkewLeftBraceOn.isoSetoid G) (SkewLeftBraceOn.ofAddEquiv eB) ↔ _
  rw [Quotient.eq]
  exact ⟨fun ⟨e⟩ ↦ ⟨(SkewLeftBraceOn.equivOfAddEquiv eA).trans
      (e.trans (SkewLeftBraceOn.equivOfAddEquiv eB).symm)⟩,
    fun ⟨e⟩ ↦ ⟨(SkewLeftBraceOn.equivOfAddEquiv eA).symm.trans
      (e.trans (SkewLeftBraceOn.equivOfAddEquiv eB))⟩⟩

end SkewLeftBraceIsoClass

/-- A left brace structure on a fixed abelian group `(G, +)`: a multiplicative group structure on
`G` satisfying $a \cdot (b + c) + a = a \cdot b + a \cdot c$. -/
structure LeftBraceOn (G : Type*) [AddCommGroup G] where
  /-- The multiplicative group structure on `G`. -/
  mulGroup : Group G
  /-- Left brace compatibility $a \cdot (b + c) + a = a \cdot b + a \cdot c$. -/
  mul_add_add_self : ∀ a b c : G,
    @HMul.hMul _ _ _ (@instHMul _ mulGroup.toMul) a (b + c) + a =
      @HMul.hMul _ _ _ (@instHMul _ mulGroup.toMul) a b +
        @HMul.hMul _ _ _ (@instHMul _ mulGroup.toMul) a c

namespace LeftBraceOn

/-- Extensionality for `LeftBraceOn G`: two left brace structures on `(G, +)` are equal when their
multiplicative group structures coincide. -/
@[ext]
theorem ext {G : Type*} [AddCommGroup G] {B₁ B₂ : LeftBraceOn G} (h : B₁.mulGroup = B₂.mulGroup) :
    B₁ = B₂ := by
  cases B₁; cases B₂; cases h; rfl

/-- Carrier wrapper equipping `G` with the `LeftBrace` instance of `B : LeftBraceOn G`. -/
structure Carrier {G : Type*} [AddCommGroup G] (B : LeftBraceOn G) where
  /-- Wrap an element of `G`. -/
  ofAdd ::
  /-- Unwrap to `G`. -/
  toAdd : G

variable {G : Type*} [AddCommGroup G]

/-- Extensionality for `LeftBraceOn.Carrier`. -/
@[ext]
theorem Carrier.ext {B : LeftBraceOn G} {x y : B.Carrier} (h : x.toAdd = y.toAdd) : x = y := by
  cases x; cases y; cases h; rfl

/-- Additive commutative group structure on `B.Carrier` inherited from `G`. -/
instance Carrier.instAddCommGroup (B : LeftBraceOn G) : AddCommGroup B.Carrier where
  zero := ⟨0⟩
  add x y := ⟨x.toAdd + y.toAdd⟩
  neg x := ⟨-x.toAdd⟩
  sub x y := ⟨x.toAdd - y.toAdd⟩
  nsmul n x := ⟨n • x.toAdd⟩
  zsmul n x := ⟨n • x.toAdd⟩
  add_assoc _ _ _ := Carrier.ext (add_assoc _ _ _)
  zero_add _ := Carrier.ext (zero_add _)
  add_zero _ := Carrier.ext (add_zero _)
  neg_add_cancel _ := Carrier.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := Carrier.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := Carrier.ext (zero_nsmul _)
  nsmul_succ _ _ := Carrier.ext (succ_nsmul _ _)
  zsmul_zero' _ := Carrier.ext (zero_zsmul _)
  zsmul_succ' _ _ := Carrier.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := Carrier.ext (SubNegMonoid.zsmul_neg' _ _)
  add_comm _ _ := Carrier.ext (add_comm _ _)

/-- Multiplicative group structure on `B.Carrier` from `B.mulGroup`. -/
instance Carrier.instGroup (B : LeftBraceOn G) : Group B.Carrier :=
  let _ : Group G := B.mulGroup
  { one := ⟨1⟩
    mul x y := ⟨x.toAdd * y.toAdd⟩
    inv x := ⟨x.toAdd⁻¹⟩
    mul_assoc x y z := Carrier.ext (mul_assoc x.toAdd y.toAdd z.toAdd)
    one_mul x := Carrier.ext (one_mul x.toAdd)
    mul_one x := Carrier.ext (mul_one x.toAdd)
    inv_mul_cancel x := Carrier.ext (inv_mul_cancel x.toAdd) }

/-- Left brace instance on `B.Carrier`. -/
instance Carrier.instLeftBrace (B : LeftBraceOn G) : LeftBrace B.Carrier where
  mul_add_add_self x y z := Carrier.ext (B.mul_add_add_self x.toAdd y.toAdd z.toAdd)

/-- Forget `LeftBraceOn G` to `SkewLeftBraceOn G`. -/
def toSkewLeftBraceOn (B : LeftBraceOn G) : SkewLeftBraceOn G where
  mulGroup := B.mulGroup
  mul_add a b c := by
    let _ : Group G := B.mulGroup
    rw [eq_sub_of_add_eq (B.mul_add_add_self a b c), sub_eq_add_neg, sub_eq_add_neg, add_assoc,
      add_comm (a * c) (-a), ← add_assoc]

/-- Transport any left brace `A` with additive isomorphism `e : A ≃+ G` into `LeftBraceOn G`. -/
def ofAddEquiv {A : Type*} [LeftBrace A] (e : A ≃+ G) : LeftBraceOn G where
  mulGroup :=
    { one := e 1
      mul x y := e (e.symm x * e.symm y)
      inv x := e (e.symm x)⁻¹
      mul_assoc x y z := by
        change e (e.symm (e (e.symm x * e.symm y)) * e.symm z) =
          e (e.symm x * e.symm (e (e.symm y * e.symm z)))
        simp [mul_assoc]
      one_mul x := by change e (e.symm (e 1) * e.symm x) = x; simp
      mul_one x := by change e (e.symm x * e.symm (e 1)) = x; simp
      inv_mul_cancel x := by change e (e.symm (e (e.symm x)⁻¹) * e.symm x) = e 1; simp }
  mul_add_add_self a b c := by
    change e (e.symm a * e.symm (b + c)) + a = e (e.symm a * e.symm b) + e (e.symm a * e.symm c)
    calc
      e (e.symm a * e.symm (b + c)) + a
          = e (e.symm a * (e.symm b + e.symm c)) + e (e.symm a) := by
              rw [map_add e.symm, e.apply_symm_apply]
      _ = e (e.symm a * (e.symm b + e.symm c) + e.symm a) := (map_add e _ _).symm
      _ = e (e.symm a * e.symm b + e.symm a * e.symm c) :=
            congrArg e (LeftBrace.mul_add_add_self (e.symm a) (e.symm b) (e.symm c))
      _ = e (e.symm a * e.symm b) + e (e.symm a * e.symm c) := map_add e _ _

/-- Canonical left brace isomorphism `A ≃ (ofAddEquiv e).Carrier`. -/
def equivOfAddEquiv {A : Type*} [LeftBrace A] (e : A ≃+ G) :
    LeftBraceEquiv A (ofAddEquiv e).Carrier where
  toFun a := Carrier.ofAdd (e a)
  invFun x := e.symm x.toAdd
  left_inv a := e.symm_apply_apply a
  right_inv x := Carrier.ext (e.apply_symm_apply x.toAdd)
  map_add' a b := Carrier.ext (map_add e a b)
  map_mul' a b := Carrier.ext (by change e (a * b) = e (e.symm (e a) * e.symm (e b)); simp)

@[simp, grind =]
theorem equivOfAddEquiv_apply {A : Type*} [LeftBrace A] (e : A ≃+ G) (a : A) :
    equivOfAddEquiv e a = Carrier.ofAdd (e a) := rfl

@[simp, grind =]
theorem equivOfAddEquiv_symm_apply {A : Type*} [LeftBrace A] (e : A ≃+ G)
    (x : (ofAddEquiv e).Carrier) :
    (equivOfAddEquiv e).symm x = e.symm x.toAdd := rfl

end LeftBraceOn

/-- Isomorphism equivalence relation on `LeftBraceOn G`. -/
def LeftBraceOn.isoSetoid (G : Type*) [AddCommGroup G] : Setoid (LeftBraceOn G) where
  r B₁ B₂ := Nonempty (LeftBraceEquiv B₁.Carrier B₂.Carrier)
  iseqv := ⟨fun B ↦ ⟨LeftBraceEquiv.refl B.Carrier⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩,
    fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- The type of isomorphism classes of left braces with additive group `(G, +)`. -/
def LeftBraceIsoClass (G : Type*) [AddCommGroup G] : Type _ :=
  Quotient (LeftBraceOn.isoSetoid G)

namespace LeftBraceIsoClass

/-- Map any left brace `A` with additive isomorphism `e : A ≃+ G` to its class in
`LeftBraceIsoClass G`. -/
def ofAddEquiv {G A : Type*} [AddCommGroup G] [LeftBrace A] (e : A ≃+ G) :
    LeftBraceIsoClass G :=
  Quotient.mk (LeftBraceOn.isoSetoid G) (LeftBraceOn.ofAddEquiv e)

/-- Two left braces map to the same class in `LeftBraceIsoClass G` if and only if they are
isomorphic as left braces. -/
theorem ofAddEquiv_eq_iff {G A B : Type*} [AddCommGroup G] [LeftBrace A] [LeftBrace B]
    (eA : A ≃+ G) (eB : B ≃+ G) :
    ofAddEquiv eA = ofAddEquiv eB ↔ Nonempty (LeftBraceEquiv A B) := by
  change Quotient.mk (LeftBraceOn.isoSetoid G) (LeftBraceOn.ofAddEquiv eA) =
    Quotient.mk (LeftBraceOn.isoSetoid G) (LeftBraceOn.ofAddEquiv eB) ↔ _
  rw [Quotient.eq]
  exact ⟨fun ⟨e⟩ ↦ ⟨(LeftBraceOn.equivOfAddEquiv eA).trans
      (e.trans (LeftBraceOn.equivOfAddEquiv eB).symm)⟩,
    fun ⟨e⟩ ↦ ⟨(LeftBraceOn.equivOfAddEquiv eA).symm.trans
      (e.trans (LeftBraceOn.equivOfAddEquiv eB))⟩⟩

end LeftBraceIsoClass

namespace Holomorph

/-- The subtype of regular subgroups of `Holomorph (Multiplicative G)` for an additive group `G`. -/
abbrev RegularSubgroup (G : Type*) [AddGroup G] : Type _ :=
  { H : Subgroup (Holomorph (Multiplicative G)) // IsRegularSubgroup H }

/-- Conjugacy equivalence relation in `Holomorph (Multiplicative G)` on regular subgroups. -/
def regularSubgroupConjSetoid (G : Type*) [AddGroup G] : Setoid (RegularSubgroup G) where
  r H₁ H₂ := ∃ z : Holomorph (Multiplicative G), H₁.val.map (MulAut.conj z).toMonoidHom = H₂.val
  iseqv :=
    ⟨fun H ↦ ⟨1, by
      rw [show (MulAut.conj (1 : Holomorph (Multiplicative G))).toMonoidHom = MonoidHom.id _ by
        apply MonoidHom.ext; intro x; simp, Subgroup.map_id]⟩,
     fun {H₁ H₂} ⟨z, hz⟩ ↦ ⟨z⁻¹, by
      rw [← hz, Subgroup.map_map, show (MulAut.conj z⁻¹).toMonoidHom.comp
        (MulAut.conj z).toMonoidHom = MonoidHom.id _ by
          apply MonoidHom.ext; intro x; simp [MulAut.conj_apply, mul_assoc], Subgroup.map_id]⟩,
     fun {H₁ H₂ H₃} ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ ↦ ⟨z₂ * z₁, by
      rw [← hz₂, ← hz₁, Subgroup.map_map]; congr 1
      apply MonoidHom.ext; intro x; simp [MulAut.conj_apply, mul_assoc]⟩⟩

/-- Conjugacy classes of regular subgroups of `Holomorph (Multiplicative G)`. -/
def RegularSubgroupConjClass (G : Type*) [AddGroup G] : Type _ :=
  Quotient (regularSubgroupConjSetoid G)

section SylowClasses

/-- Regular subgroups of `Holomorph (Multiplicative G)` contained in a fixed subgroup `P`. -/
abbrev RegularSubgroupLe (G : Type*) [AddGroup G]
    (P : Subgroup (Holomorph (Multiplicative G))) : Type _ :=
  { H : RegularSubgroup G // H.val ≤ P }

/-- `Holomorph`-conjugacy setoid on regular subgroups contained in `P`. -/
def sylowRegularSubgroupConjSetoid (G : Type*) [AddGroup G]
    (P : Subgroup (Holomorph (Multiplicative G))) : Setoid (RegularSubgroupLe G P) where
  r H₁ H₂ := (regularSubgroupConjSetoid G).r H₁.val H₂.val
  iseqv := ⟨fun H ↦ (regularSubgroupConjSetoid G).iseqv.refl H.val,
    fun h ↦ (regularSubgroupConjSetoid G).iseqv.symm h,
    fun h₁ h₂ ↦ (regularSubgroupConjSetoid G).iseqv.trans h₁ h₂⟩

/-- `P`-conjugacy setoid on regular subgroups contained in `P`. -/
def sylowRegularSubgroupPConjSetoid (G : Type*) [AddGroup G]
    (P : Subgroup (Holomorph (Multiplicative G))) : Setoid (RegularSubgroupLe G P) where
  r H₁ H₂ := ∃ z : P, H₁.val.val.map (MulAut.conj (z : Holomorph (Multiplicative G))).toMonoidHom =
    H₂.val.val
  iseqv :=
    ⟨fun H ↦ ⟨1, by
      rw [Subgroup.coe_one, show (MulAut.conj (1 : Holomorph (Multiplicative G))).toMonoidHom =
        MonoidHom.id _ by apply MonoidHom.ext; intro x; simp, Subgroup.map_id]⟩,
     fun {H₁ H₂} ⟨z, hz⟩ ↦ ⟨z⁻¹, by
      rw [← hz, Subgroup.map_map, show (MulAut.conj (z⁻¹ : P).val).toMonoidHom.comp
        (MulAut.conj z.val).toMonoidHom = MonoidHom.id _ by
          apply MonoidHom.ext; intro x; simp [MulAut.conj_apply, mul_assoc], Subgroup.map_id]⟩,
     fun {H₁ H₂ H₃} ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ ↦ ⟨z₂ * z₁, by
      rw [← hz₂, ← hz₁, Subgroup.map_map]; congr 1
      apply MonoidHom.ext; intro x; simp [MulAut.conj_apply, mul_assoc]⟩⟩

/-- `Holomorph`-conjugacy classes of regular subgroups contained in a Sylow $p$-subgroup `P`. -/
def SylowRegularSubgroupConjClass (G : Type*) [AddGroup G] {p : ℕ}
    (P : Sylow p (Holomorph (Multiplicative G))) : Type _ :=
  Quotient (sylowRegularSubgroupConjSetoid G P.toSubgroup)

/-- `P`-conjugacy classes of regular subgroups contained in a Sylow $p$-subgroup `P`. -/
def SylowRegularSubgroupPConjClass (G : Type*) [AddGroup G] {p : ℕ}
    (P : Sylow p (Holomorph (Multiplicative G))) : Type _ :=
  Quotient (sylowRegularSubgroupPConjSetoid G P.toSubgroup)

variable {G : Type*} [AddGroup G] {p : ℕ}

/-- When $G$ is a finite $p$-group and $P \in \mathrm{Syl}_p(\mathrm{Hol}(G, +))$,
`Holomorph`-conjugacy classes of all regular subgroups biject with `Holomorph`-conjugacy classes
of regular subgroups contained in $P$. -/
noncomputable def regularSubgroupConjClassEquivSylow [Finite G] [Fact p.Prime]
    (hG : IsPGroup p (Multiplicative G)) (P : Sylow p (Holomorph (Multiplicative G))) :
    SylowRegularSubgroupConjClass G P ≃ RegularSubgroupConjClass G :=
  Equiv.ofBijective
    (Quotient.lift (fun H : RegularSubgroupLe G P.toSubgroup ↦
        Quotient.mk (regularSubgroupConjSetoid G) H.val)
      (fun _ _ h ↦ Quotient.sound h))
    ⟨by
      intro a b hab
      induction a using Quotient.inductionOn with | h H₁ =>
      induction b using Quotient.inductionOn with | h H₂ =>
      exact Quotient.sound (Quotient.exact (s := regularSubgroupConjSetoid G) hab),
     by
      intro c
      induction c using Quotient.inductionOn with | h H =>
      obtain ⟨z, hz⟩ := H.property.exists_conj_le_sylow hG P
      exact ⟨Quotient.mk (sylowRegularSubgroupConjSetoid G P.toSubgroup)
        ⟨⟨H.val.map (MulAut.conj z).toMonoidHom, H.property.conj z⟩, hz⟩,
        Quotient.sound ((regularSubgroupConjSetoid G).iseqv.symm ⟨z, rfl⟩)⟩⟩

/-- Canonical surjection from $P$-conjugacy classes of regular subgroups inside $P$ to
`Holomorph`-conjugacy classes of regular subgroups inside $P$. -/
def sylowPConjToHolConj (P : Sylow p (Holomorph (Multiplicative G))) :
    SylowRegularSubgroupPConjClass G P → SylowRegularSubgroupConjClass G P :=
  Quotient.lift
    (fun H : RegularSubgroupLe G P.toSubgroup ↦
      Quotient.mk (sylowRegularSubgroupConjSetoid G P.toSubgroup) H)
    (fun _ _ ⟨z, hz⟩ ↦ Quotient.sound ⟨z.val, hz⟩)

/-- `sylowPConjToHolConj` is surjective. -/
theorem sylowPConjToHolConj_surjective (P : Sylow p (Holomorph (Multiplicative G))) :
    Function.Surjective (sylowPConjToHolConj P) := by
  intro c
  induction c using Quotient.inductionOn with | h H =>
  exact ⟨Quotient.mk (sylowRegularSubgroupPConjSetoid G P.toSubgroup) H, rfl⟩

/-- When $G$ is a finite $p$-group, the composite map from $P$-conjugacy classes of regular
subgroups inside $P$ to all `Holomorph`-conjugacy classes of regular subgroups is surjective. -/
theorem sylowRegularSubgroupPConjClass_surjective [Finite G] [Fact p.Prime]
    (hG : IsPGroup p (Multiplicative G)) (P : Sylow p (Holomorph (Multiplicative G))) :
    Function.Surjective
      (fun c : SylowRegularSubgroupPConjClass G P ↦
        regularSubgroupConjClassEquivSylow hG P (sylowPConjToHolConj P c)) :=
  (regularSubgroupConjClassEquivSylow hG P).surjective.comp (sylowPConjToHolConj_surjective P)

end SylowClasses

end Holomorph

namespace SkewLeftBrace

/-- Helper: every `B : SkewLeftBraceOn G` is isomorphic to the brace reconstructed from
`B.regularSubgroup`. -/
private noncomputable def skewLeftBraceOnEquivRegularSubgroupBrace {G : Type*} [AddGroup G]
    (B : SkewLeftBraceOn G) :
    SkewLeftBraceEquiv B.Carrier
      (RegularSubgroupBrace B.regularSubgroup B.isRegularSubgroup_regularSubgroup) :=
  (regularSubgroupBraceEquiv B.Carrier).trans {
    toFun := fun x ↦ RegularSubgroupBrace.ofAdd (B.addEquiv x.toAdd)
    invFun := fun y ↦ RegularSubgroupBrace.ofAdd (B.addEquiv.symm y.toAdd)
    left_inv := fun x ↦ RegularSubgroupBrace.ext (B.addEquiv.symm_apply_apply x.toAdd)
    right_inv := fun y ↦ RegularSubgroupBrace.ext (B.addEquiv.apply_symm_apply y.toAdd)
    map_add' := fun x y ↦ RegularSubgroupBrace.ext (map_add B.addEquiv x.toAdd y.toAdd)
    map_mul' := fun x y ↦ by
      apply RegularSubgroupBrace.ext
      change B.addEquiv (x * y).toAdd =
        (RegularSubgroupBrace.ofAdd (B.addEquiv x.toAdd) *
          RegularSubgroupBrace.ofAdd (B.addEquiv y.toAdd)).toAdd
      rw [RegularSubgroupBrace.toAdd_mul, RegularSubgroupBrace.toAdd_mul, map_add]
      congr 1
      have hmem : Holomorph.congr B.addEquiv.toMultiplicative
          (toHolomorphHom B.Carrier x.toAdd) ∈ B.regularSubgroup :=
        ⟨toHolomorphHom B.Carrier x.toAdd, (mem_regularSubgroup_iff _).mpr ⟨x.toAdd, rfl⟩, rfl⟩
      have hlam := B.isRegularSubgroup_regularSubgroup.lambda_eq_right_of_mem hmem
      have hleft : (Holomorph.congr B.addEquiv.toMultiplicative
          (toHolomorphHom B.Carrier x.toAdd)).left = Multiplicative.ofAdd (B.addEquiv x.toAdd) := by
        rw [Holomorph.congr_left]; rfl
      change B.addEquiv ((isRegularSubgroup_regularSubgroup.lambda (Multiplicative.ofAdd x.toAdd))
          (Multiplicative.ofAdd y.toAdd)).toAdd =
        (B.isRegularSubgroup_regularSubgroup.lambda (Multiplicative.ofAdd (B.addEquiv x.toAdd))
          (Multiplicative.ofAdd (B.addEquiv y.toAdd))).toAdd
      rw [← hleft, hlam, lambda_regularSubgroup, Holomorph.congr_right, MulAut.congr_apply]
      rfl }

/-- Canonical bijection between isomorphism classes of skew left braces on `(G, +)` and
`Holomorph`-conjugacy classes of regular subgroups of `Holomorph (Multiplicative G)`. -/
noncomputable def isoClassEquivRegularSubgroupConjClass (G : Type*) [AddGroup G] :
    Holomorph.RegularSubgroupConjClass G ≃ SkewLeftBraceIsoClass G :=
  Equiv.ofBijective
    (Quotient.lift
      (fun H : Holomorph.RegularSubgroup G ↦
        Quotient.mk (SkewLeftBraceOn.isoSetoid G)
          (SkewLeftBraceOn.ofAddEquiv
            (RegularSubgroupBrace.addEquiv (H := H.val) (hH := H.property))))
      (fun H₁ H₂ hconj ↦ by
        apply Quotient.sound
        obtain ⟨e⟩ :=
          (nonempty_skewLeftBraceEquiv_iff_exists_holomorph_conj H₁.property H₂.property).mpr hconj
        exact ⟨(SkewLeftBraceOn.equivOfAddEquiv _).symm.trans
          (e.trans (SkewLeftBraceOn.equivOfAddEquiv _))⟩))
    ⟨by
      intro a b hab
      induction a using Quotient.inductionOn with | h H₁ =>
      induction b using Quotient.inductionOn with | h H₂ =>
      apply Quotient.sound
      obtain ⟨e⟩ := Quotient.exact (s := SkewLeftBraceOn.isoSetoid G) hab
      exact (nonempty_skewLeftBraceEquiv_iff_exists_holomorph_conj H₁.property H₂.property).mp
        ⟨(SkewLeftBraceOn.equivOfAddEquiv _).trans
          (e.trans (SkewLeftBraceOn.equivOfAddEquiv _).symm)⟩,
     by
      intro c
      induction c using Quotient.inductionOn with | h B =>
      refine ⟨Quotient.mk (Holomorph.regularSubgroupConjSetoid G)
        ⟨B.regularSubgroup, B.isRegularSubgroup_regularSubgroup⟩, Quotient.sound ?_⟩
      exact ⟨(SkewLeftBraceOn.equivOfAddEquiv _).symm.trans
        (skewLeftBraceOnEquivRegularSubgroupBrace B).symm⟩⟩

/-- When $G$ is a finite $p$-group and $P \in \mathrm{Syl}_p(\mathrm{Hol}(G, +))$, isomorphism
classes of skew left braces on $(G, +)$ biject with `Holomorph`-conjugacy classes of regular
subgroups inside $P$. -/
noncomputable def isoClassEquivSylowRegularSubgroupConjClass {G : Type*} [AddGroup G]
    [Finite G] {p : ℕ} [Fact p.Prime] (hG : IsPGroup p (Multiplicative G))
    (P : Sylow p (Holomorph (Multiplicative G))) :
    Holomorph.SylowRegularSubgroupConjClass G P ≃ SkewLeftBraceIsoClass G :=
  (Holomorph.regularSubgroupConjClassEquivSylow hG P).trans
    (isoClassEquivRegularSubgroupConjClass G)

/-- Upper bound: for a finite $p$-group $(G, +)$ and $P \in \mathrm{Syl}_p(\mathrm{Hol}(G, +))$,
the number of isomorphism classes of skew left braces on $(G, +)$ is at most the number of
$P$-conjugacy classes of regular subgroups inside $P$. -/
theorem natCard_isoClass_le_sylowPConj {G : Type*} [AddGroup G] [Finite G] {p : ℕ}
    [Fact p.Prime] (hG : IsPGroup p (Multiplicative G))
    (P : Sylow p (Holomorph (Multiplicative G))) :
    Nat.card (SkewLeftBraceIsoClass G) ≤ Nat.card (Holomorph.SylowRegularSubgroupPConjClass G P) :=
  let _ : Finite (Holomorph.RegularSubgroupLe G P.toSubgroup) := inferInstance
  let _ : Finite (Holomorph.SylowRegularSubgroupPConjClass G P) := Quotient.finite _
  Nat.card_le_card_of_surjective _
    ((isoClassEquivSylowRegularSubgroupConjClass hG P).surjective.comp
      (Holomorph.sylowPConjToHolConj_surjective P))

end SkewLeftBrace

namespace LeftBrace

/-- Canonical bijection between isomorphism classes of left braces on an abelian group `(G, +)`
and `Holomorph`-conjugacy classes of regular subgroups of `Holomorph (Multiplicative G)`. -/
noncomputable def isoClassEquivRegularSubgroupConjClass (G : Type*) [AddCommGroup G] :
    Holomorph.RegularSubgroupConjClass G ≃ LeftBraceIsoClass G :=
  Equiv.ofBijective
    (Quotient.lift
      (fun H : Holomorph.RegularSubgroup G ↦
        Quotient.mk (LeftBraceOn.isoSetoid G)
          (LeftBraceOn.ofAddEquiv
            (SkewLeftBrace.RegularSubgroupBrace.addEquiv (H := H.val) (hH := H.property))))
      (fun H₁ H₂ hconj ↦ by
        apply Quotient.sound
        obtain ⟨e⟩ :=
          (nonempty_leftBraceEquiv_iff_exists_holomorph_conj H₁.property H₂.property).mpr hconj
        exact ⟨(LeftBraceOn.equivOfAddEquiv _).symm.trans
          (e.trans (LeftBraceOn.equivOfAddEquiv _))⟩))
    ⟨by
      intro a b hab
      induction a using Quotient.inductionOn with | h H₁ =>
      induction b using Quotient.inductionOn with | h H₂ =>
      apply Quotient.sound
      obtain ⟨e⟩ := Quotient.exact (s := LeftBraceOn.isoSetoid G) hab
      exact (nonempty_leftBraceEquiv_iff_exists_holomorph_conj H₁.property H₂.property).mp
        ⟨(LeftBraceOn.equivOfAddEquiv _).trans (e.trans (LeftBraceOn.equivOfAddEquiv _).symm)⟩,
     by
      intro c
      induction c using Quotient.inductionOn with | h B =>
      let B' : SkewLeftBraceOn G := B.toSkewLeftBraceOn
      let H : Holomorph.RegularSubgroup G :=
        ⟨B'.regularSubgroup, B'.isRegularSubgroup_regularSubgroup⟩
      refine ⟨Quotient.mk (Holomorph.regularSubgroupConjSetoid G) H, Quotient.sound ?_⟩
      let heB : SkewLeftBraceEquiv B.Carrier B'.Carrier :=
        { toFun := fun x ↦ ⟨x.toAdd⟩, invFun := fun y ↦ ⟨y.toAdd⟩,
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
          map_add' := fun _ _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
      exact ⟨(LeftBraceOn.equivOfAddEquiv _).symm.trans (leftBraceEquivOfSkewLeftBraceEquiv
        (heB.trans (SkewLeftBrace.skewLeftBraceOnEquivRegularSubgroupBrace B')).symm)⟩⟩

/-- When $G$ is a finite abelian $p$-group and $P \in \mathrm{Syl}_p(\mathrm{Hol}(G, +))$,
isomorphism classes of left braces on $G$ biject with `Holomorph`-conjugacy classes of regular
subgroups inside $P$. -/
noncomputable def isoClassEquivSylowRegularSubgroupConjClass {G : Type*} [AddCommGroup G]
    [Finite G] {p : ℕ} [Fact p.Prime] (hG : IsPGroup p (Multiplicative G))
    (P : Sylow p (Holomorph (Multiplicative G))) :
    Holomorph.SylowRegularSubgroupConjClass G P ≃ LeftBraceIsoClass G :=
  (Holomorph.regularSubgroupConjClassEquivSylow hG P).trans
    (isoClassEquivRegularSubgroupConjClass G)

/-- Upper bound: for a finite abelian $p$-group $G$ and $P \in \mathrm{Syl}_p(\mathrm{Hol}(G,+))$,
the number of isomorphism classes of left braces on $G$ is at most the number of $P$-conjugacy
classes of regular subgroups inside $P$. -/
theorem natCard_isoClass_le_sylowPConj {G : Type*} [AddCommGroup G] [Finite G] {p : ℕ}
    [Fact p.Prime] (hG : IsPGroup p (Multiplicative G))
    (P : Sylow p (Holomorph (Multiplicative G))) :
    Nat.card (LeftBraceIsoClass G) ≤ Nat.card (Holomorph.SylowRegularSubgroupPConjClass G P) :=
  let _ : Finite (Holomorph.RegularSubgroupLe G P.toSubgroup) := inferInstance
  let _ : Finite (Holomorph.SylowRegularSubgroupPConjClass G P) := Quotient.finite _
  Nat.card_le_card_of_surjective _
    ((isoClassEquivSylowRegularSubgroupConjClass hG P).surjective.comp
      (Holomorph.sylowPConjToHolConj_surjective P))

end LeftBrace

end ClassBijections

/-! ### 5. Exact classification of left braces on $\mathbb{Z}/4\mathbb{Z}$ -/

namespace LeftBrace

/-- The canonical additive equivalence `TrivialLeftBrace (ZMod 4) ≃+ ZMod 4`. -/
def trivialZMod4AddEquiv : TrivialLeftBrace (ZMod 4) ≃+ ZMod 4 where
  toFun := TrivialLeftBrace.toAdd
  invFun := TrivialLeftBrace.ofAdd
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp, grind =]
theorem trivialZMod4AddEquiv_apply (x : TrivialLeftBrace (ZMod 4)) :
    trivialZMod4AddEquiv x = x.toAdd := rfl

@[simp, grind =]
theorem trivialZMod4AddEquiv_symm_apply (x : ZMod 4) :
    trivialZMod4AddEquiv.symm x = TrivialLeftBrace.ofAdd x := rfl

/-- The canonical additive equivalence `ZMod4LeftBrace ≃+ ZMod 4`. -/
def zmod4LeftBraceAddEquiv : ZMod4LeftBrace ≃+ ZMod 4 where
  toFun := ZMod4LeftBrace.val
  invFun := ZMod4LeftBrace.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp, grind =]
theorem zmod4LeftBraceAddEquiv_apply (x : ZMod4LeftBrace) :
    zmod4LeftBraceAddEquiv x = x.val := rfl

@[simp, grind =]
theorem zmod4LeftBraceAddEquiv_symm_apply (x : ZMod 4) :
    zmod4LeftBraceAddEquiv.symm x = ZMod4LeftBrace.mk x := rfl

/-- Every automorphism of `Multiplicative (ZMod 4)` is either the identity or negation. -/
private theorem mulAut_zmod4_eq_one_or_neg (α : MulAut (Multiplicative (ZMod 4))) :
    α = 1 ∨ ∀ x : ZMod 4, (α (Multiplicative.ofAdd x)).toAdd = -x := by
  have h0 : (α (Multiplicative.ofAdd (0 : ZMod 4))).toAdd = 0 :=
    congrArg Multiplicative.toAdd (map_one α)
  have hadd : ∀ a b : ZMod 4, (α (Multiplicative.ofAdd (a + b))).toAdd =
      (α (Multiplicative.ofAdd a)).toAdd + (α (Multiplicative.ofAdd b)).toAdd := fun a b ↦ by
    rw [ofAdd_add, map_mul]; rfl
  have hne0 : (α (Multiplicative.ofAdd (1 : ZMod 4))).toAdd ≠ 0 := fun h0' ↦ by
    have hα1 : α (Multiplicative.ofAdd (1 : ZMod 4)) = α (Multiplicative.ofAdd (0 : ZMod 4)) :=
      Multiplicative.toAdd.injective (h0'.trans h0.symm)
    have h10 : (1 : ZMod 4) = 0 := congrArg Multiplicative.toAdd (α.injective hα1)
    revert h10; decide
  have hne2 : (α (Multiplicative.ofAdd (1 : ZMod 4))).toAdd ≠ 2 := fun h2 ↦ by
    have hsq : (α (Multiplicative.ofAdd ((1 : ZMod 4) + 1))).toAdd = 0 := by rw [hadd, h2]; decide
    have hα2 : α (Multiplicative.ofAdd (2 : ZMod 4)) = α (Multiplicative.ofAdd (0 : ZMod 4)) :=
      Multiplicative.toAdd.injective (hsq.trans h0.symm)
    have h20 : (2 : ZMod 4) = 0 := congrArg Multiplicative.toAdd (α.injective hα2)
    revert h20; decide
  have hall : ∀ y : ZMod 4, y ≠ 0 → y ≠ 2 → y = 1 ∨ y = 3 := by decide
  rcases hall _ hne0 hne2 with h1 | h3
  · left; ext x
    change (α (Multiplicative.ofAdd x.toAdd)).toAdd = x.toAdd
    generalize x.toAdd = y
    fin_cases y
    · exact h0
    · exact h1
    · change (α (Multiplicative.ofAdd ((1 : ZMod 4) + 1))).toAdd = 2; rw [hadd, h1]; decide
    · change (α (Multiplicative.ofAdd ((1 : ZMod 4) + (1 + 1)))).toAdd = 3
      rw [hadd, hadd, h1]; decide
  · right; intro y; fin_cases y
    · exact h0.trans (by decide)
    · exact h3.trans (by decide)
    · change (α (Multiplicative.ofAdd ((1 : ZMod 4) + 1))).toAdd = -(2 : ZMod 4)
      rw [hadd, h3]; decide
    · change (α (Multiplicative.ofAdd ((1 : ZMod 4) + (1 + 1)))).toAdd = -(3 : ZMod 4)
      rw [hadd, hadd, h3]; decide

/-- Every left brace with additive group $\mathbb{Z}/4\mathbb{Z}$ is isomorphic either to the
trivial left brace on $\mathbb{Z}/4\mathbb{Z}$ or to `ZMod4LeftBrace`. -/
theorem eq_trivial_or_zmod4LeftBrace (c : LeftBraceIsoClass (ZMod 4)) :
    c = LeftBraceIsoClass.ofAddEquiv trivialZMod4AddEquiv ∨
      c = LeftBraceIsoClass.ofAddEquiv zmod4LeftBraceAddEquiv := by
  obtain ⟨q, rfl⟩ := (isoClassEquivRegularSubgroupConjClass (ZMod 4)).surjective c
  induction q using Quotient.inductionOn with | h H =>
  rcases mulAut_zmod4_eq_one_or_neg (H.property.lambda (Multiplicative.ofAdd
      (1 : ZMod 4))) with h1 | hneg
  · left
    have h0 : H.property.lambda (Multiplicative.ofAdd (0 : ZMod 4)) = 1 := H.property.lambda_one
    have h2 : H.property.lambda (Multiplicative.ofAdd (2 : ZMod 4)) = 1 := by
      have hm := H.property.lambda_mul_apply (Multiplicative.ofAdd (1 : ZMod 4))
        (Multiplicative.ofAdd (1 : ZMod 4))
      rwa [h1, MulAut.one_apply, one_mul] at hm
    have h3 : H.property.lambda (Multiplicative.ofAdd (3 : ZMod 4)) = 1 := by
      have hm := H.property.lambda_mul_apply (Multiplicative.ofAdd (2 : ZMod 4))
        (Multiplicative.ofAdd (1 : ZMod 4))
      rwa [h2, MulAut.one_apply, one_mul, h1] at hm
    have hlam_all : ∀ x : ZMod 4, H.property.lambda (Multiplicative.ofAdd x) = 1 := fun x ↦ by
      fin_cases x <;> first | exact h0 | exact h1 | exact h2 | exact h3
    change LeftBraceIsoClass.ofAddEquiv
      (SkewLeftBrace.RegularSubgroupBrace.addEquiv (H := H.val) (hH := H.property)) = _
    rw [LeftBraceIsoClass.ofAddEquiv_eq_iff]
    exact ⟨{
      toFun := fun x ↦ TrivialLeftBrace.ofAdd x.toAdd
      invFun := fun y ↦ SkewLeftBrace.RegularSubgroupBrace.ofAdd y.toAdd
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl
      map_mul' := fun x y ↦ TrivialLeftBrace.ext <| by
        rw [SkewLeftBrace.RegularSubgroupBrace.toAdd_mul, hlam_all x.toAdd]; rfl }⟩
  · right
    have hlam0 : H.property.lambda (Multiplicative.ofAdd (0 : ZMod 4)) = 1 := H.property.lambda_one
    have hstep12 : Multiplicative.ofAdd (1 : ZMod 4) *
        (H.property.lambda (Multiplicative.ofAdd (1 : ZMod 4))) (Multiplicative.ofAdd
            (2 : ZMod 4)) =
        Multiplicative.ofAdd (3 : ZMod 4) := Multiplicative.toAdd.injective <| by
      change (1 : ZMod 4) + (H.property.lambda (Multiplicative.ofAdd (1 : ZMod 4))
        (Multiplicative.ofAdd (2 : ZMod 4))).toAdd = 3
      rw [hneg 2]; decide
    have hlam2 : H.property.lambda (Multiplicative.ofAdd (2 : ZMod 4)) = 1 := by
      rcases mulAut_zmod4_eq_one_or_neg (H.property.lambda (Multiplicative.ofAdd (2 : ZMod 4))) with
        h2one | h2neg
      · exact h2one
      · exfalso
        have hstep2 : Multiplicative.ofAdd (2 : ZMod 4) *
            (H.property.lambda (Multiplicative.ofAdd (2 : ZMod 4))) (Multiplicative.ofAdd
                (2 : ZMod 4)) =
            Multiplicative.ofAdd (0 : ZMod 4) := Multiplicative.toAdd.injective <| by
          change (2 : ZMod 4) + (H.property.lambda (Multiplicative.ofAdd (2 : ZMod 4))
            (Multiplicative.ofAdd (2 : ZMod 4))).toAdd = 0
          rw [h2neg 2]; decide
        have hsq := H.property.lambda_mul_apply (Multiplicative.ofAdd (2 : ZMod 4))
          (Multiplicative.ofAdd (2 : ZMod 4))
        rw [hstep2, hlam0] at hsq
        have hlam12 := H.property.lambda_mul_apply (Multiplicative.ofAdd (1 : ZMod 4))
          (Multiplicative.ofAdd (2 : ZMod 4))
        rw [hstep12] at hlam12
        have h12 : H.property.lambda (Multiplicative.ofAdd (1 : ZMod 4)) =
            H.property.lambda (Multiplicative.ofAdd (2 : ZMod 4)) := by
          ext u
          change (H.property.lambda (Multiplicative.ofAdd (1 : ZMod 4))
            (Multiplicative.ofAdd u.toAdd)).toAdd =
            (H.property.lambda (Multiplicative.ofAdd (2 : ZMod 4))
                (Multiplicative.ofAdd u.toAdd)).toAdd
          rw [hneg, h2neg]
        have hlam3_one : H.property.lambda (Multiplicative.ofAdd (3 : ZMod 4)) = 1 := by
          rw [hlam12, h12, ← hsq]
        have hstep31 : Multiplicative.ofAdd (3 : ZMod 4) *
            (H.property.lambda (Multiplicative.ofAdd (3 : ZMod 4))) (Multiplicative.ofAdd
                (1 : ZMod 4)) =
            Multiplicative.ofAdd (0 : ZMod 4) := by
          rw [hlam3_one, MulAut.one_apply]; exact Multiplicative.toAdd.injective (by decide)
        have hm31 := H.property.lambda_mul_apply (Multiplicative.ofAdd (3 : ZMod 4))
          (Multiplicative.ofAdd (1 : ZMod 4))
        rw [hstep31, hlam0, hlam3_one, one_mul] at hm31
        have hne := congrArg (fun α : MulAut (Multiplicative (ZMod 4)) ↦
          (α (Multiplicative.ofAdd (1 : ZMod 4))).toAdd) hm31.symm
        rw [hneg 1] at hne; revert hne; decide
    have hlam3 : ∀ x : ZMod 4,
        (H.property.lambda (Multiplicative.ofAdd (3 : ZMod 4)) (Multiplicative.ofAdd x)).toAdd =
            -x := by
      have hlam12 := H.property.lambda_mul_apply (Multiplicative.ofAdd (1 : ZMod 4))
        (Multiplicative.ofAdd (2 : ZMod 4))
      rw [hstep12, hlam2, mul_one] at hlam12
      intro x; rw [hlam12]; exact hneg x
    have hformula : ∀ a b : ZMod 4,
        (H.property.lambda (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)).toAdd =
          (1 + 2 * a) * b := fun a b ↦ by
      obtain ⟨n, hn⟩ := a
      interval_cases n
      · change (H.property.lambda (Multiplicative.ofAdd (0 : ZMod 4)) _).toAdd = (1 + 2 * 0) * b
        rw [hlam0]; simp
      · change (H.property.lambda (Multiplicative.ofAdd (1 : ZMod 4)) _).toAdd = (1 + 2 * 1) * b
        rw [hneg b, show (1 + 2 * 1 : ZMod 4) = -1 by decide]; simp
      · change (H.property.lambda (Multiplicative.ofAdd (2 : ZMod 4)) _).toAdd = (1 + 2 * 2) * b
        rw [hlam2, show (1 + 2 * 2 : ZMod 4) = 1 by decide]; simp
      · change (H.property.lambda (Multiplicative.ofAdd (3 : ZMod 4)) _).toAdd = (1 + 2 * 3) * b
        rw [hlam3 b, show (1 + 2 * 3 : ZMod 4) = -1 by decide]; simp
    change LeftBraceIsoClass.ofAddEquiv
      (SkewLeftBrace.RegularSubgroupBrace.addEquiv (H := H.val) (hH := H.property)) = _
    rw [LeftBraceIsoClass.ofAddEquiv_eq_iff]
    exact ⟨{
      toFun := fun x ↦ ZMod4LeftBrace.mk x.toAdd
      invFun := fun y ↦ SkewLeftBrace.RegularSubgroupBrace.ofAdd y.val
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl
      map_mul' := fun x y ↦ ZMod4LeftBrace.ext <| by
        rw [SkewLeftBrace.RegularSubgroupBrace.toAdd_mul]
        change x.toAdd + (H.property.lambda (Multiplicative.ofAdd x.toAdd)
            (Multiplicative.ofAdd y.toAdd)).toAdd = x.toAdd + (1 + 2 * x.toAdd) * y.toAdd
        rw [hformula] }⟩

/-- Exact count: there are precisely $2$ isomorphism classes of left braces with additive group
$\mathbb{Z}/4\mathbb{Z}$. -/
theorem natCard_isoClass_zmod_four : Nat.card (LeftBraceIsoClass (ZMod 4)) = 2 := by
  have hne : LeftBraceIsoClass.ofAddEquiv trivialZMod4AddEquiv ≠
      LeftBraceIsoClass.ofAddEquiv zmod4LeftBraceAddEquiv := by
    rw [ne_eq, LeftBraceIsoClass.ofAddEquiv_eq_iff]; rintro ⟨e⟩
    exact ZMod4LeftBrace.not_isTrivial fun a b ↦ by
      simpa [map_mul, map_add] using
        congrArg e (TrivialLeftBrace.isTrivial (G := ZMod 4) (e.symm a) (e.symm b))
  have hbij : Function.Bijective (fun b : Bool ↦
      if b then LeftBraceIsoClass.ofAddEquiv trivialZMod4AddEquiv
      else LeftBraceIsoClass.ofAddEquiv zmod4LeftBraceAddEquiv) :=
    ⟨fun b₁ b₂ hb ↦ by
      cases b₁ <;> cases b₂ <;> first | rfl | exact False.elim (hne hb) |
        exact False.elim (hne hb.symm),
     fun c ↦ by
      rcases eq_trivial_or_zmod4LeftBrace c with rfl | rfl
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij)]; simp

end LeftBrace

end
