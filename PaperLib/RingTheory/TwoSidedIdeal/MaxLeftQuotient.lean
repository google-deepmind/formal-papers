module

public import PaperLib.RingTheory.TwoSidedIdeal.Prime
public import Mathlib.Algebra.Group.Center
public import Mathlib.RingTheory.Ideal.Defs

import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.RingTheory.Ideal.Span

/-!
# Dense Left Ideals and the Utumi Maximal Left Ring of Quotients

This module defines dense (rational) left ideals of an associative unital ring `R` and constructs
the Utumi maximal left ring of quotients `Ring.MaxLeftQuotient R` using the right-composition
convention so that `R` embeds canonically as a ring homomorphism `Ring.MaxLeftQuotient.coeHom`.

## Main declarations

* `Ideal.IsDense`, `Ideal.isDense_def`, `Ideal.isDense_iff`, `Ideal.isDense_top`,
  `Ideal.IsDense.mono`, `Ideal.IsDense.inf`, `Ideal.IsDense.comap_mulRight`,
  `Ideal.IsDense.comap_linearMap`, `Ideal.IsDense.eq_zero_of_forall_mul_eq_zero`,
  `TwoSidedIdeal.isDense_asIdeal`.
* `Ring.MaxLeftQuotient`, `Ring.MaxLeftQuotient.instRing`,
  `Ring.MaxLeftQuotient.ofDenseLinearMap`, `Ring.MaxLeftQuotient.ofDenseLinearMap_eq_iff`,
  `Ring.MaxLeftQuotient.exists_dense_linearMap`, `Ring.MaxLeftQuotient.coeHom`,
  `Ring.MaxLeftQuotient.coeHom_apply`,
  `Ring.MaxLeftQuotient.coeHom_mul_ofDenseLinearMap`, `Ring.MaxLeftQuotient.coeHom_injective`,
  `Ring.MaxLeftQuotient.coeHom_inj`, `Ring.MaxLeftQuotient.exists_dense_mul_coeHom_mem`,
  `Ring.MaxLeftQuotient.exists_dense_forall_linearMap`,
  `Ring.MaxLeftQuotient.eq_zero_of_forall_coeHom_mul_eq_zero`,
  `Ring.MaxLeftQuotient.eq_of_forall_coeHom_mul_eq`,
  `Ring.MaxLeftQuotient.coeHom_mem_center_of_mem_center`,
  `Ring.MaxLeftQuotient.mem_center_of_coeHom_mem_center`,
  `Ring.MaxLeftQuotient.coeHom_mem_center_iff`,
  `Ring.MaxLeftQuotient.mem_center_iff_forall_mul_coeHom_eq`.
* `Ring.MaxLeftQuotient.instIsPrimeRing`,
  `Ring.MaxLeftQuotient.coeHom_mul_coeHom_mul_eq_zero_iff`,
  `Ring.MaxLeftQuotient.eq_zero_of_forall_coeHom_mul_coeHom_mul_eq_zero`,
  `Ring.MaxLeftQuotient.mul_coeHom_mul_coeHom_eq_zero_iff`,
  `Ring.MaxLeftQuotient.eq_zero_of_forall_mul_coeHom_mul_coeHom_eq_zero`,
  `Ring.MaxLeftQuotient.mul_coeHom_mul_eq_zero_iff`,
  `Ring.MaxLeftQuotient.eq_zero_or_eq_zero_of_forall_mul_coeHom_mul_eq_zero`.
* `Ring.MaxLeftQuotient.isPrimeRing_maxLeftQuotient_matrix_rat`,
  `Ring.MaxLeftQuotient.exists_coeHom_two_mul_eq_one_int`,
  `Ring.MaxLeftQuotient.not_isPrimeRing_prod_rat`,
  `Ring.MaxLeftQuotient.not_isPrimeRing_maxLeftQuotient_prod_rat`,
  `Ring.MaxLeftQuotient.coeHom_prod_rat_sandwich_zero`.

## References

* Xiaofei Qi, Jinchuan Hou, *Strong skew commutativity preserving maps on von Neumann algebras*,
  arXiv:1204.1841 (2012) (source licensed under CC BY 3.0).
-/

public section

namespace Ideal

section Dense

variable {R : Type*} [Ring R]

/-- A left ideal `L : Ideal R` is *dense* (rational) if for all `x, y : R` with `x ≠ 0`, there
exists `r : R` such that `r * y ∈ L` and `r * x ≠ 0`. -/
def IsDense (L : Ideal R) : Prop :=
  ∀ x y : R, x ≠ 0 → ∃ r : R, r * y ∈ L ∧ r * x ≠ 0

/-- Definitional unfolding of `Ideal.IsDense`. -/
theorem isDense_def (L : Ideal R) :
    L.IsDense = ∀ x y : R, x ≠ 0 → ∃ r : R, r * y ∈ L ∧ r * x ≠ 0 := by rfl

/-- Characterization of `Ideal.IsDense`. -/
theorem isDense_iff {L : Ideal R} :
    L.IsDense ↔ ∀ x y : R, x ≠ 0 → ∃ r : R, r * y ∈ L ∧ r * x ≠ 0 := by rfl

/-- The improper left ideal `⊤` is dense. -/
@[simp]
theorem isDense_top : (⊤ : Ideal R).IsDense := fun x _ hx ↦
  ⟨1, Submodule.mem_top, by simpa only [one_mul] using hx⟩

/-- Every left ideal containing a dense left ideal is dense. -/
theorem IsDense.mono {L₁ L₂ : Ideal R} (hL₁ : L₁.IsDense) (hle : L₁ ≤ L₂) : L₂.IsDense :=
  fun x y hx ↦ let ⟨r, hry, hrx⟩ := hL₁ x y hx; ⟨r, hle hry, hrx⟩

/-- The intersection `L₁ ⊓ L₂` of two dense left ideals is dense. -/
theorem IsDense.inf {L₁ L₂ : Ideal R} (h₁ : L₁.IsDense) (h₂ : L₂.IsDense) :
    (L₁ ⊓ L₂).IsDense := by
  intro x y hx
  obtain ⟨r₁, hr₁y, hr₁x⟩ := h₁ x y hx
  obtain ⟨r₂, hr₂y, hr₂x⟩ := h₂ (r₁ * x) (r₁ * y) hr₁x
  refine ⟨r₂ * r₁, Submodule.mem_inf.mpr ⟨?_, ?_⟩, by rwa [mul_assoc]⟩
  · rw [mul_assoc]; exact L₁.mul_mem_left r₂ hr₁y
  · rwa [mul_assoc]

/-- The colon left ideal `{r : R | r * y ∈ L}` of a dense left ideal `L` is dense. -/
theorem IsDense.comap_mulRight {L : Ideal R} (hL : L.IsDense) (y : R) :
    Ideal.IsDense (Submodule.comap (LinearMap.mulRight R y) L) := by
  intro x z hx
  obtain ⟨r, hrz, hrx⟩ := hL x (z * y) hx
  exact ⟨r, by change r * z * y ∈ L; rwa [mul_assoc], hrx⟩

/-- Pulling back a dense left ideal `L₂` along a left `R`-linear map `f : L₁ →ₗ[R] R` defined
on a dense left ideal `L₁` produces a dense left ideal `(Submodule.comap f L₂).map L₁.subtype`. -/
theorem IsDense.comap_linearMap {L₁ L₂ : Ideal R} (h₁ : L₁.IsDense) (h₂ : L₂.IsDense)
    (f : L₁ →ₗ[R] R) : Ideal.IsDense ((Submodule.comap f L₂).map L₁.subtype) := by
  intro x y hx
  obtain ⟨r₁, hr₁y, hr₁x⟩ := h₁ x y hx
  obtain ⟨r₂, hr₂f, hr₂x⟩ := h₂ (r₁ * x) (f ⟨r₁ * y, hr₁y⟩) hr₁x
  have hmem : (r₂ * r₁) * y ∈ L₁ := by rw [mul_assoc]; exact L₁.mul_mem_left r₂ hr₁y
  refine ⟨r₂ * r₁, Submodule.mem_map.mpr ⟨⟨(r₂ * r₁) * y, hmem⟩, ?_, rfl⟩, by rwa [mul_assoc]⟩
  change f ⟨(r₂ * r₁) * y, hmem⟩ ∈ L₂
  have heq : (⟨(r₂ * r₁) * y, hmem⟩ : L₁) = r₂ • ⟨r₁ * y, hr₁y⟩ := by ext; simp [mul_assoc]
  rw [heq, f.map_smul, smul_eq_mul]; exact hr₂f

/-- A dense left ideal has zero right annihilator: if `∀ l ∈ L, l * x = 0`, then `x = 0`. -/
theorem IsDense.eq_zero_of_forall_mul_eq_zero {L : Ideal R} (hL : L.IsDense) {x : R}
    (hx : ∀ l ∈ L, l * x = 0) : x = 0 := by
  by_contra hx0
  obtain ⟨r, hr1, hrx⟩ := hL x 1 hx0
  rw [mul_one] at hr1; exact hrx (hx r hr1)

end Dense

end Ideal

namespace TwoSidedIdeal

/-- In a unital prime ring `R`, the underlying left ideal `I.asIdeal` of every nonzero two-sided
ideal `I` is dense. -/
theorem isDense_asIdeal {R : Type*} [Ring R] [IsPrimeRing R] {I : TwoSidedIdeal R}
    (hI : I ≠ ⊥) : I.asIdeal.IsDense := by
  obtain ⟨z, hzI, hz0⟩ : ∃ z ∈ I, z ≠ 0 := by
    by_contra! hall
    exact hI (eq_bot_iff.mpr fun z hz ↦ (mem_bot R).mpr (hall z hz))
  intro x y hx0
  have hprod : ¬ ∀ s : R, z * s * x = 0 := fun hall ↦
    ((isPrimeRing_iff_forall_mul_mul_eq_zero.mp inferInstance).2 z x hall).elim hz0 hx0
  push Not at hprod
  obtain ⟨s, hs⟩ := hprod
  exact ⟨z * s, mem_asIdeal.mpr (I.mul_mem_right (z * s) y (I.mul_mem_right z s hzI)), hs⟩

end TwoSidedIdeal

namespace Ring

section MaxLeftQuotientConstruction

universe u

private structure MaxLeftQuotientRep (R : Type u) [Ring R] : Type u where
  ideal : Ideal R
  dense : ideal.IsDense
  toFun : ideal →ₗ[R] R

private def maxLeftQuotientRel {R : Type u} [Ring R]
    (p q : MaxLeftQuotientRep R) : Prop :=
  ∀ x (hx₁ : x ∈ p.ideal) (hx₂ : x ∈ q.ideal), p.toFun ⟨x, hx₁⟩ = q.toFun ⟨x, hx₂⟩

private lemma agree_on_dense {R : Type u} [Ring R] {p q : MaxLeftQuotientRep R}
    {K : Ideal R} (hK : K.IsDense) (hp : K ≤ p.ideal) (hq : K ≤ q.ideal)
    (h : ∀ x (hx : x ∈ K), p.toFun ⟨x, hp hx⟩ = q.toFun ⟨x, hq hx⟩) :
    maxLeftQuotientRel p q := by
  intro x hx₁ hx₂
  apply sub_eq_zero.mp
  apply (hK.comap_mulRight x).eq_zero_of_forall_mul_eq_zero
  intro r hr
  change r * x ∈ K at hr
  have hp_s : r * p.toFun ⟨x, hx₁⟩ = p.toFun ⟨r * x, hp hr⟩ := by
    have heq : (⟨r * x, hp hr⟩ : p.ideal) = r • ⟨x, hx₁⟩ := Subtype.ext rfl
    rw [heq, p.toFun.map_smul, smul_eq_mul]
  have hq_s : r * q.toFun ⟨x, hx₂⟩ = q.toFun ⟨r * x, hq hr⟩ := by
    have heq : (⟨r * x, hq hr⟩ : q.ideal) = r • ⟨x, hx₂⟩ := Subtype.ext rfl
    rw [heq, q.toFun.map_smul, smul_eq_mul]
  rw [mul_sub, hp_s, hq_s, h (r * x) hr, sub_self]

private def maxLeftQuotientSetoid (R : Type u) [Ring R] :
    Setoid (MaxLeftQuotientRep R) where
  r := maxLeftQuotientRel
  iseqv :=
    { refl := fun _ _ _ _ ↦ by congr 1
      symm := fun hpq x hx₂ hx₁ ↦ (hpq x hx₁ hx₂).symm
      trans := fun {p q r} hpq hqr ↦ agree_on_dense (p.dense.inf (q.dense.inf r.dense))
        inf_le_left (inf_le_right.trans inf_le_right) fun x hx ↦
        (hpq x hx.1 hx.2.1).trans (hqr x hx.2.1 hx.2.2) }

/-- The Utumi maximal left ring of quotients `Q_max^l(R)` of an associative unital ring `R`,
defined as the quotient of left `R`-linear maps `f : L →ₗ[R] R` on dense left ideals `L` under
agreement on dense intersections, with multiplication given by right composition so that `R`
embeds via `x ↦ (r ↦ r * x)`. -/
def MaxLeftQuotient (R : Type u) [Ring R] : Type u :=
  Quotient (maxLeftQuotientSetoid R)

namespace MaxLeftQuotient

private def repZero (R : Type u) [Ring R] : MaxLeftQuotientRep R := ⟨⊤, Ideal.isDense_top, 0⟩

private def repOne (R : Type u) [Ring R] : MaxLeftQuotientRep R :=
  ⟨⊤, Ideal.isDense_top, (⊤ : Ideal R).subtype⟩

private def repNeg {R : Type u} [Ring R] (p : MaxLeftQuotientRep R) : MaxLeftQuotientRep R :=
  ⟨p.ideal, p.dense, -p.toFun⟩

private def repAdd {R : Type u} [Ring R] (p q : MaxLeftQuotientRep R) : MaxLeftQuotientRep R where
  ideal := p.ideal ⊓ q.ideal
  dense := p.dense.inf q.dense
  toFun := p.toFun.comp (Submodule.inclusion inf_le_left) +
    q.toFun.comp (Submodule.inclusion inf_le_right)

private lemma repMul_mem_ideal {R : Type u} [Ring R] {p q : MaxLeftQuotientRep R} {x : R}
    (hx : x ∈ (Submodule.comap p.toFun q.ideal).map p.ideal.subtype) : x ∈ p.ideal := by
  obtain ⟨y, _, rfl⟩ := Submodule.mem_map.mp hx; exact y.property

private lemma repMul_mem_target {R : Type u} [Ring R] {p q : MaxLeftQuotientRep R} {x : R}
    (hx : x ∈ (Submodule.comap p.toFun q.ideal).map p.ideal.subtype) :
    p.toFun ⟨x, repMul_mem_ideal hx⟩ ∈ q.ideal := by
  obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hx
  have hy_eq : (⟨x, repMul_mem_ideal hx⟩ : p.ideal) = y := Subtype.ext hyx.symm
  rw [hy_eq]; exact hy

private def repMul {R : Type u} [Ring R] (p q : MaxLeftQuotientRep R) : MaxLeftQuotientRep R where
  ideal := (Submodule.comap p.toFun q.ideal).map p.ideal.subtype
  dense := p.dense.comap_linearMap q.dense p.toFun
  toFun :=
    { toFun := fun x ↦ q.toFun ⟨p.toFun ⟨x.val, repMul_mem_ideal x.property⟩, repMul_mem_target
        x.property⟩
      map_add' := fun x y ↦ by
        have h1 : (⟨(x + y).val, repMul_mem_ideal (x + y).property⟩ : p.ideal) =
            ⟨x.val, repMul_mem_ideal x.property⟩ + ⟨y.val, repMul_mem_ideal y.property⟩ := rfl
        have h2 : (⟨p.toFun ⟨(x + y).val, repMul_mem_ideal (x + y).property⟩,
            repMul_mem_target (x + y).property⟩ : q.ideal) =
            ⟨p.toFun ⟨x.val, repMul_mem_ideal x.property⟩, repMul_mem_target x.property⟩ +
              ⟨p.toFun ⟨y.val, repMul_mem_ideal y.property⟩, repMul_mem_target y.property⟩ := by
          ext; change p.toFun ⟨(x + y).val, _⟩ = p.toFun ⟨x.val, _⟩ + p.toFun ⟨y.val, _⟩
          rw [h1, p.toFun.map_add]
        rw [h2, q.toFun.map_add]
      map_smul' := fun r x ↦ by
        have h1 : (⟨(r • x).val, repMul_mem_ideal (r • x).property⟩ : p.ideal) =
            r • ⟨x.val, repMul_mem_ideal x.property⟩ := rfl
        have h2 : (⟨p.toFun ⟨(r • x).val, repMul_mem_ideal (r • x).property⟩,
            repMul_mem_target (r • x).property⟩ : q.ideal) =
            r • ⟨p.toFun ⟨x.val, repMul_mem_ideal x.property⟩, repMul_mem_target x.property⟩ := by
          ext; change p.toFun ⟨(r • x).val, _⟩ = r * p.toFun ⟨x.val, _⟩
          rw [h1, p.toFun.map_smul, smul_eq_mul]
        rw [h2, q.toFun.map_smul]; rfl }

private lemma repNeg_congr {R : Type u} [Ring R] {p₁ p₂ : MaxLeftQuotientRep R}
    (h : maxLeftQuotientSetoid R p₁ p₂) : maxLeftQuotientSetoid R (repNeg p₁) (repNeg p₂) :=
  fun x hx₁ hx₂ ↦ by change -p₁.toFun ⟨x, hx₁⟩ = -p₂.toFun ⟨x, hx₂⟩; rw [h x hx₁ hx₂]

private lemma repAdd_congr {R : Type u} [Ring R] {p₁ p₂ q₁ q₂ : MaxLeftQuotientRep R}
    (hp : maxLeftQuotientSetoid R p₁ p₂) (hq : maxLeftQuotientSetoid R q₁ q₂) :
    maxLeftQuotientSetoid R (repAdd p₁ q₁) (repAdd p₂ q₂) := by
  refine agree_on_dense ((p₁.dense.inf p₂.dense).inf (q₁.dense.inf q₂.dense))
    (fun _ hx ↦ ⟨hx.1.1, hx.2.1⟩) (fun _ hx ↦ ⟨hx.1.2, hx.2.2⟩) fun x hx ↦ ?_
  change p₁.toFun ⟨x, hx.1.1⟩ + q₁.toFun ⟨x, hx.2.1⟩ =
    p₂.toFun ⟨x, hx.1.2⟩ + q₂.toFun ⟨x, hx.2.2⟩
  rw [hp x hx.1.1 hx.1.2, hq x hx.2.1 hx.2.2]

private lemma repMul_congr {R : Type u} [Ring R] {p₁ p₂ q₁ q₂ : MaxLeftQuotientRep R}
    (hp : maxLeftQuotientSetoid R p₁ p₂) (hq : maxLeftQuotientSetoid R q₁ q₂) :
    maxLeftQuotientSetoid R (repMul p₁ q₁) (repMul p₂ q₂) := by
  refine agree_on_dense ((repMul p₁ q₁).dense.inf (repMul p₂ q₂).dense)
    inf_le_left inf_le_right fun x hx ↦ ?_
  have hp_eq : p₁.toFun ⟨x, repMul_mem_ideal hx.1⟩ = p₂.toFun ⟨x, repMul_mem_ideal hx.2⟩ :=
    hp x (repMul_mem_ideal hx.1) (repMul_mem_ideal hx.2)
  change q₁.toFun ⟨p₁.toFun ⟨x, repMul_mem_ideal hx.1⟩, repMul_mem_target hx.1⟩ =
    q₂.toFun ⟨p₂.toFun ⟨x, repMul_mem_ideal hx.2⟩, repMul_mem_target hx.2⟩
  have hmem₂ : p₁.toFun ⟨x, repMul_mem_ideal hx.1⟩ ∈ q₂.ideal := by
    rw [hp_eq]; exact repMul_mem_target hx.2
  exact (hq _ (repMul_mem_target hx.1) hmem₂).trans (by congr 1; exact Subtype.ext hp_eq)

private def qZero (R : Type u) [Ring R] : MaxLeftQuotient R :=
  Quotient.mk (maxLeftQuotientSetoid R) (repZero R)

private def qOne (R : Type u) [Ring R] : MaxLeftQuotient R :=
  Quotient.mk (maxLeftQuotientSetoid R) (repOne R)

private def qNeg {R : Type u} [Ring R] : MaxLeftQuotient R → MaxLeftQuotient R :=
  Quotient.map repNeg fun _ _ ↦ repNeg_congr

private def qAdd {R : Type u} [Ring R] :
    MaxLeftQuotient R → MaxLeftQuotient R → MaxLeftQuotient R :=
  Quotient.map₂ repAdd fun _ _ hp _ _ hq ↦ repAdd_congr hp hq

private def qMul {R : Type u} [Ring R] :
    MaxLeftQuotient R → MaxLeftQuotient R → MaxLeftQuotient R :=
  Quotient.map₂ repMul fun _ _ hp _ _ hq ↦ repMul_congr hp hq

private lemma qMul_mk {R : Type u} [Ring R] (p q : MaxLeftQuotientRep R) :
    qMul (Quotient.mk (maxLeftQuotientSetoid R) p)
      (Quotient.mk (maxLeftQuotientSetoid R) q) =
      Quotient.mk (maxLeftQuotientSetoid R) (repMul p q) :=
  rfl

/-- The maximal left ring of quotients `MaxLeftQuotient R` is an associative unital ring. -/
@[no_expose]
instance instRing {R : Type u} [Ring R] : Ring (MaxLeftQuotient R) where
  add := qAdd
  add_assoc a b c := Quotient.inductionOn₃ a b c fun p q r ↦ Quotient.sound <|
    agree_on_dense ((repAdd (repAdd p q) r).dense.inf (repAdd p (repAdd q r)).dense)
      inf_le_left inf_le_right fun x hx ↦ by
        change (p.toFun ⟨x, hx.1.1.1⟩ + q.toFun ⟨x, hx.1.1.2⟩) + r.toFun ⟨x, hx.1.2⟩ =
          p.toFun ⟨x, hx.2.1⟩ + (q.toFun ⟨x, hx.2.2.1⟩ + r.toFun ⟨x, hx.2.2.2⟩)
        simp only [_root_.add_assoc]
  zero := qZero R
  zero_add a := Quotient.inductionOn a fun p ↦ Quotient.sound <|
    agree_on_dense ((repAdd (repZero R) p).dense.inf p.dense)
      inf_le_left inf_le_right fun x hx ↦ by
        change (0 : R) + p.toFun ⟨x, hx.1.2⟩ = p.toFun ⟨x, hx.2⟩; rw [zero_add]
  add_zero a := Quotient.inductionOn a fun p ↦ Quotient.sound <|
    agree_on_dense ((repAdd p (repZero R)).dense.inf p.dense)
      inf_le_left inf_le_right fun x hx ↦ by
        change p.toFun ⟨x, hx.1.1⟩ + (0 : R) = p.toFun ⟨x, hx.2⟩; rw [add_zero]
  nsmul := @nsmulRec _ ⟨qZero R⟩ ⟨qAdd⟩
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  neg := qNeg
  zsmul := @zsmulRec _ ⟨qZero R⟩ ⟨qAdd⟩ ⟨qNeg⟩ (@nsmulRec _ ⟨qZero R⟩ ⟨qAdd⟩)
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel a := Quotient.inductionOn a fun p ↦ Quotient.sound <|
    agree_on_dense (repAdd (repNeg p) p).dense le_rfl (fun _ _ ↦ Submodule.mem_top) fun x hx ↦ by
      change -p.toFun ⟨x, hx.1⟩ + p.toFun ⟨x, hx.2⟩ = 0; rw [neg_add_cancel]
  add_comm a b := Quotient.inductionOn₂ a b fun p q ↦ Quotient.sound <|
    agree_on_dense ((repAdd p q).dense.inf (repAdd q p).dense)
      inf_le_left inf_le_right fun x hx ↦ by
        change p.toFun ⟨x, hx.1.1⟩ + q.toFun ⟨x, hx.1.2⟩ =
          q.toFun ⟨x, hx.2.1⟩ + p.toFun ⟨x, hx.2.2⟩; rw [add_comm]
  mul := qMul
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun p q r ↦ Quotient.sound <|
    agree_on_dense ((repMul (repMul p q) r).dense.inf (repMul p (repMul q r)).dense)
      inf_le_left inf_le_right fun x hx ↦ by
        change r.toFun ⟨q.toFun ⟨p.toFun ⟨x, _⟩, _⟩, _⟩ =
          r.toFun ⟨q.toFun ⟨p.toFun ⟨x, _⟩, _⟩, _⟩; congr 1
  zero_mul a := Quotient.inductionOn a fun p ↦ Quotient.sound <|
    agree_on_dense (repMul (repZero R) p).dense le_rfl (fun _ _ ↦ Submodule.mem_top) fun x hx ↦ by
      change p.toFun ⟨(0 : (⊤ : Ideal R) →ₗ[R] R) ⟨x, repMul_mem_ideal hx⟩, _⟩ = 0
      have h0 : (⟨(0 : (⊤ : Ideal R) →ₗ[R] R) ⟨x, repMul_mem_ideal hx⟩,
          repMul_mem_target hx⟩ : p.ideal) = 0 := by ext; simp
      rw [h0, p.toFun.map_zero]
  mul_zero a := Quotient.inductionOn a fun p ↦ Quotient.sound <|
    agree_on_dense (repMul p (repZero R)).dense le_rfl (fun _ _ ↦ Submodule.mem_top) fun _ _ ↦ rfl
  one := qOne R
  one_mul a := Quotient.inductionOn a fun p ↦ Quotient.sound <|
    agree_on_dense ((repMul (repOne R) p).dense.inf p.dense)
      inf_le_left inf_le_right fun x hx ↦ by
        change p.toFun ⟨x, repMul_mem_target hx.1⟩ = p.toFun ⟨x, hx.2⟩; congr 1
  mul_one a := Quotient.inductionOn a fun p ↦ Quotient.sound <|
    agree_on_dense ((repMul p (repOne R)).dense.inf p.dense)
      inf_le_left inf_le_right fun x hx ↦ by
        change p.toFun ⟨x, repMul_mem_ideal hx.1⟩ = p.toFun ⟨x, hx.2⟩; congr 1
  left_distrib a b c := Quotient.inductionOn₃ a b c fun p q r ↦ Quotient.sound <|
    agree_on_dense ((repMul p (repAdd q r)).dense.inf (repAdd (repMul p q) (repMul p r)).dense)
      inf_le_left inf_le_right fun x hx ↦ by
        change q.toFun ⟨p.toFun ⟨x, _⟩, _⟩ + r.toFun ⟨p.toFun ⟨x, _⟩, _⟩ =
          q.toFun ⟨p.toFun ⟨x, _⟩, _⟩ + r.toFun ⟨p.toFun ⟨x, _⟩, _⟩; congr 1
  right_distrib a b c := Quotient.inductionOn₃ a b c fun p q r ↦ Quotient.sound <|
    agree_on_dense ((repMul (repAdd p q) r).dense.inf (repAdd (repMul p r) (repMul q r)).dense)
      inf_le_left inf_le_right fun x hx ↦ by
        change r.toFun ⟨p.toFun ⟨x, _⟩ + q.toFun ⟨x, _⟩, _⟩ =
          r.toFun ⟨p.toFun ⟨x, _⟩, _⟩ + r.toFun ⟨q.toFun ⟨x, _⟩, _⟩
        have heq : (⟨p.toFun ⟨x, (repMul_mem_ideal hx.1).1⟩ +
            q.toFun ⟨x, (repMul_mem_ideal hx.1).2⟩, repMul_mem_target hx.1⟩ : r.ideal) =
            ⟨p.toFun ⟨x, repMul_mem_ideal hx.2.1⟩, repMul_mem_target hx.2.1⟩ +
              ⟨q.toFun ⟨x, repMul_mem_ideal hx.2.2⟩, repMul_mem_target hx.2.2⟩ := by ext; rfl
        rw [heq, r.toFun.map_add]

section API

variable {R : Type u} [Ring R]

/-- Construct an element of `MaxLeftQuotient R` from a dense left ideal `L` and a left
`R`-linear map `f : L →ₗ[R] R`. -/
def ofDenseLinearMap (L : Ideal R) (hL : L.IsDense) (f : L →ₗ[R] R) : MaxLeftQuotient R :=
  Quotient.mk (maxLeftQuotientSetoid R) ⟨L, hL, f⟩

/-- Equality criterion in `MaxLeftQuotient R`: two elements `ofDenseLinearMap L₁ h₁ f₁` and
`ofDenseLinearMap L₂ h₂ f₂` are equal iff `f₁` and `f₂` agree on `L₁ ⊓ L₂`. -/
theorem ofDenseLinearMap_eq_iff {L₁ L₂ : Ideal R} (h₁ : L₁.IsDense) (h₂ : L₂.IsDense)
    (f₁ : L₁ →ₗ[R] R) (f₂ : L₂ →ₗ[R] R) :
    ofDenseLinearMap L₁ h₁ f₁ = ofDenseLinearMap L₂ h₂ f₂ ↔
      ∀ x (hx₁ : x ∈ L₁) (hx₂ : x ∈ L₂), f₁ ⟨x, hx₁⟩ = f₂ ⟨x, hx₂⟩ := by
  change Quotient.mk (maxLeftQuotientSetoid R) ⟨L₁, h₁, f₁⟩ =
      Quotient.mk (maxLeftQuotientSetoid R) ⟨L₂, h₂, f₂⟩ ↔ _
  exact Quotient.eq (r := maxLeftQuotientSetoid R)

/-- Every element of `MaxLeftQuotient R` is represented by some dense left ideal `L` and a left
`R`-linear map `f : L →ₗ[R] R`. -/
theorem exists_dense_linearMap (q : MaxLeftQuotient R) :
    ∃ (L : Ideal R) (hL : L.IsDense) (f : L →ₗ[R] R), q = ofDenseLinearMap L hL f :=
  Quotient.inductionOn q fun p ↦ ⟨p.ideal, p.dense, p.toFun, rfl⟩

/-- Canonical embedding `R →+* MaxLeftQuotient R` sending `a` to right multiplication
`x ↦ x * a` on `⊤`. -/
def coeHom : R →+* MaxLeftQuotient R where
  toFun a := ofDenseLinearMap ⊤ Ideal.isDense_top
    ((LinearMap.mulRight R a).comp (⊤ : Ideal R).subtype)
  map_one' := by
    change Quotient.mk (maxLeftQuotientSetoid R) _ = qOne R
    exact Quotient.sound <| agree_on_dense Ideal.isDense_top le_top le_top fun x _ ↦
      by change x * (1 : R) = x; rw [mul_one]
  map_mul' a b := by
    change Quotient.mk (maxLeftQuotientSetoid R) _ =
      qMul (Quotient.mk (maxLeftQuotientSetoid R) _) (Quotient.mk (maxLeftQuotientSetoid R) _)
    exact Quotient.sound <| agree_on_dense
      (Ideal.isDense_top.comap_linearMap Ideal.isDense_top
        ((LinearMap.mulRight R a).comp (⊤ : Ideal R).subtype))
      le_top le_rfl fun x _ ↦ by change x * (a * b) = (x * a) * b; rw [mul_assoc]
  map_zero' := by
    change Quotient.mk (maxLeftQuotientSetoid R) _ = qZero R
    exact Quotient.sound <| agree_on_dense Ideal.isDense_top le_top le_top fun x _ ↦
      by change x * (0 : R) = 0; rw [mul_zero]
  map_add' a b := by
    change Quotient.mk (maxLeftQuotientSetoid R) _ =
      qAdd (Quotient.mk (maxLeftQuotientSetoid R) _) (Quotient.mk (maxLeftQuotientSetoid R) _)
    exact Quotient.sound <| agree_on_dense Ideal.isDense_top le_top
      (le_inf le_top le_top) fun x _ ↦ by change x * (a + b) = x * a + x * b; rw [mul_add]

/-- Definitional formula for `MaxLeftQuotient.coeHom` applied to `a : R`. -/
theorem coeHom_apply (a : R) :
    coeHom a = ofDenseLinearMap ⊤ Ideal.isDense_top
      ((LinearMap.mulRight R a).comp (⊤ : Ideal R).subtype) := by rfl

/-- Fundamental action of `coeHom` on representatives: for any `l ∈ L`,
`coeHom l * ofDenseLinearMap L hL f = coeHom (f l)`. -/
@[simp]
theorem coeHom_mul_ofDenseLinearMap (L : Ideal R) (hL : L.IsDense) (f : L →ₗ[R] R) (l : L) :
    coeHom (l : R) * ofDenseLinearMap L hL f = coeHom (f l) := by
  let p : MaxLeftQuotientRep R :=
    ⟨⊤, Ideal.isDense_top, (LinearMap.mulRight R (l : R)).comp (⊤ : Ideal R).subtype⟩
  let q : MaxLeftQuotientRep R := ⟨L, hL, f⟩
  let r : MaxLeftQuotientRep R :=
    ⟨⊤, Ideal.isDense_top, (LinearMap.mulRight R (f l)).comp (⊤ : Ideal R).subtype⟩
  change qMul (Quotient.mk (maxLeftQuotientSetoid R) p)
    (Quotient.mk (maxLeftQuotientSetoid R) q) =
    Quotient.mk (maxLeftQuotientSetoid R) r
  rw [qMul_mk]
  refine Quotient.sound <| agree_on_dense (repMul p q).dense le_rfl le_top fun x hx ↦ ?_
  change f ⟨x * (l : R), repMul_mem_target hx⟩ = x * f l
  have heq : (⟨x * (l : R), repMul_mem_target hx⟩ : L) = x • l := Subtype.ext rfl
  rw [heq, f.map_smul, smul_eq_mul]

/-- The canonical homomorphism `coeHom : R →+* MaxLeftQuotient R` is injective. -/
theorem coeHom_injective : Function.Injective (coeHom (R := R)) := by
  intro a b hab
  rw [coeHom_apply, coeHom_apply] at hab
  have h := (ofDenseLinearMap_eq_iff Ideal.isDense_top Ideal.isDense_top
    ((LinearMap.mulRight R a).comp (⊤ : Ideal R).subtype)
    ((LinearMap.mulRight R b).comp (⊤ : Ideal R).subtype)).mp hab (1 : R)
    Submodule.mem_top Submodule.mem_top
  change (1 : R) * a = (1 : R) * b at h
  rwa [one_mul, one_mul] at h

/-- Injectivity equivalence for `coeHom`. -/
@[simp]
theorem coeHom_inj {a b : R} : coeHom a = coeHom b ↔ a = b :=
  coeHom_injective.eq_iff

/-- Left denominator clearing for a single element `q : MaxLeftQuotient R`: there exists a dense
left ideal `L` such that `coeHom l * q ∈ Set.range coeHom` for all `l ∈ L`. -/
theorem exists_dense_mul_coeHom_mem (q : MaxLeftQuotient R) :
    ∃ L : Ideal R, L.IsDense ∧ ∀ l ∈ L, ∃ a : R, coeHom l * q = coeHom a := by
  obtain ⟨L, hL, f, rfl⟩ := exists_dense_linearMap q
  exact ⟨L, hL, fun l hl ↦ ⟨f ⟨l, hl⟩, coeHom_mul_ofDenseLinearMap L hL f ⟨l, hl⟩⟩⟩

/-- Simultaneous left denominator clearing for a finite tuple `q : Fin n → MaxLeftQuotient R`. -/
theorem exists_dense_forall_linearMap :
    ∀ {n : ℕ} (q : Fin n → MaxLeftQuotient R),
      ∃ (L : Ideal R) (_ : L.IsDense) (f : Fin n → L →ₗ[R] R),
        ∀ i (l : L), coeHom (l : R) * q i = coeHom (f i l)
  | 0, _ => ⟨⊤, Ideal.isDense_top, Fin.elim0, fun i ↦ Fin.elim0 i⟩
  | n + 1, q => by
    obtain ⟨L₁, hL₁, f₁, hf₁⟩ := exists_dense_forall_linearMap (fun i : Fin n ↦ q i.succ)
    obtain ⟨L₀, hL₀, f₀, rfl_q0⟩ := exists_dense_linearMap (q 0)
    refine ⟨L₀ ⊓ L₁, hL₀.inf hL₁, Fin.cases (f₀.comp (Submodule.inclusion inf_le_left))
      (fun i ↦ (f₁ i).comp (Submodule.inclusion inf_le_right)), fun i l ↦ ?_⟩
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [Fin.cases_zero, LinearMap.comp_apply, Submodule.inclusion_apply]
      rw [rfl_q0]; exact coeHom_mul_ofDenseLinearMap L₀ hL₀ f₀ ⟨l.val, l.property.1⟩
    · simp only [Fin.cases_succ, LinearMap.comp_apply, Submodule.inclusion_apply]
      exact hf₁ j ⟨l.val, l.property.2⟩

/-- Dense left cancellation in `MaxLeftQuotient R`: if `L.IsDense` and `coeHom l * q = 0` for
all `l ∈ L`, then `q = 0`. -/
theorem eq_zero_of_forall_coeHom_mul_eq_zero {L : Ideal R} (hL : L.IsDense)
    {q : MaxLeftQuotient R} (hq : ∀ l ∈ L, coeHom l * q = 0) : q = 0 := by
  obtain ⟨L', hL', f, rfl⟩ := exists_dense_linearMap q
  change Quotient.mk (maxLeftQuotientSetoid R) ⟨L', hL', f⟩ = qZero R
  apply Quotient.sound
  refine agree_on_dense (hL.inf hL') inf_le_right (fun _ _ ↦ Submodule.mem_top) fun x hx ↦ ?_
  have hmul : coeHom (f ⟨x, hx.2⟩) = coeHom (0 : R) := by
    rw [← coeHom_mul_ofDenseLinearMap L' hL' f ⟨x, hx.2⟩, map_zero]; exact hq x hx.1
  exact coeHom_injective hmul

/-- Dense left equality principle in `MaxLeftQuotient R`. -/
theorem eq_of_forall_coeHom_mul_eq {L : Ideal R} (hL : L.IsDense)
    {q₁ q₂ : MaxLeftQuotient R} (hq : ∀ l ∈ L, coeHom l * q₁ = coeHom l * q₂) :
    q₁ = q₂ := by
  apply sub_eq_zero.mp
  exact eq_zero_of_forall_coeHom_mul_eq_zero hL fun l hl ↦ by rw [mul_sub, hq l hl, sub_self]

/-- Central elements of `R` map into the center of `MaxLeftQuotient R`. -/
theorem coeHom_mem_center_of_mem_center {z : R} (hz : z ∈ Set.center R) :
    coeHom z ∈ Set.center (MaxLeftQuotient R) := by
  rw [Set.mem_center_iff]
  refine ⟨fun q ↦ ?_, fun _ _ ↦ (mul_assoc _ _ _).symm, fun _ _ ↦ mul_assoc _ _ _⟩
  obtain ⟨L, hL, f, rfl⟩ := exists_dense_linearMap q
  refine eq_of_forall_coeHom_mul_eq hL fun l hl ↦ ?_
  have hcomm_l : l * z = z * l := ((Set.mem_center_iff.mp hz).comm l).symm
  have hcomm_fl : z * f ⟨l, hl⟩ = f ⟨l, hl⟩ * z := (Set.mem_center_iff.mp hz).comm (f ⟨l, hl⟩)
  calc
    coeHom l * (coeHom z * ofDenseLinearMap L hL f)
        = coeHom (l * z) * ofDenseLinearMap L hL f := by rw [← mul_assoc, ← map_mul]
    _ = coeHom z * (coeHom l * ofDenseLinearMap L hL f) := by rw [hcomm_l, map_mul, mul_assoc]
    _ = coeHom (z * f ⟨l, hl⟩) := by
      rw [coeHom_mul_ofDenseLinearMap L hL f ⟨l, hl⟩, map_mul]
    _ = (coeHom l * ofDenseLinearMap L hL f) * coeHom z := by
      rw [hcomm_fl, map_mul, coeHom_mul_ofDenseLinearMap L hL f ⟨l, hl⟩]
    _ = coeHom l * (ofDenseLinearMap L hL f * coeHom z) := by rw [mul_assoc]

/-- If `coeHom z` is central in `MaxLeftQuotient R`, then `z` is central in `R`. -/
theorem mem_center_of_coeHom_mem_center {z : R}
    (hz : coeHom z ∈ Set.center (MaxLeftQuotient R)) : z ∈ Set.center R := by
  rw [Set.mem_center_iff]
  refine ⟨fun r ↦ coeHom_injective ?_, fun _ _ ↦ (mul_assoc _ _ _).symm,
    fun _ _ ↦ mul_assoc _ _ _⟩
  rw [map_mul, map_mul]
  exact (Set.mem_center_iff.mp hz).comm (coeHom r)

/-- An element `z : R` lies in `Set.center R` iff `coeHom z` lies in
`Set.center (MaxLeftQuotient R)`. -/
@[simp]
theorem coeHom_mem_center_iff {z : R} :
    coeHom z ∈ Set.center (MaxLeftQuotient R) ↔ z ∈ Set.center R :=
  ⟨mem_center_of_coeHom_mem_center, coeHom_mem_center_of_mem_center⟩

/-- An element `q : MaxLeftQuotient R` lies in the center iff it commutes with `coeHom r` for
all `r : R`. -/
theorem mem_center_iff_forall_mul_coeHom_eq {q : MaxLeftQuotient R} :
    q ∈ Set.center (MaxLeftQuotient R) ↔ ∀ r : R, q * coeHom r = coeHom r * q := by
  refine ⟨fun hq r ↦ ((Set.mem_center_iff.mp hq).comm (coeHom r)).eq, fun hq ↦ ?_⟩
  rw [Set.mem_center_iff]
  refine ⟨fun p ↦ ?_, fun _ _ ↦ (mul_assoc _ _ _).symm, fun _ _ ↦ mul_assoc _ _ _⟩
  obtain ⟨L, hL, f, rfl⟩ := exists_dense_linearMap p
  refine eq_of_forall_coeHom_mul_eq hL fun l hl ↦ ?_
  calc
    coeHom l * (q * ofDenseLinearMap L hL f)
        = (q * coeHom l) * ofDenseLinearMap L hL f := by rw [← mul_assoc, ← hq l]
    _ = q * coeHom (f ⟨l, hl⟩) := by
      rw [mul_assoc, coeHom_mul_ofDenseLinearMap L hL f ⟨l, hl⟩]
    _ = coeHom (f ⟨l, hl⟩) * q := hq (f ⟨l, hl⟩)
    _ = coeHom l * (ofDenseLinearMap L hL f * q) := by
      rw [← coeHom_mul_ofDenseLinearMap L hL f ⟨l, hl⟩, mul_assoc]

private lemma exists_apply_ne_zero {L : Ideal R} (hL : L.IsDense) (f : L →ₗ[R] R)
    (hq : ofDenseLinearMap L hL f ≠ 0) : ∃ l : L, f l ≠ 0 := by
  by_contra! hall
  exact hq (eq_zero_of_forall_coeHom_mul_eq_zero hL fun l hl ↦ by
    rw [coeHom_mul_ofDenseLinearMap L hL f ⟨l, hl⟩, hall ⟨l, hl⟩, map_zero])

end API

section PrimeRing

variable {R : Type u} [Ring R] [IsPrimeRing R]

/-- The maximal left ring of quotients of a prime ring is a prime ring. -/
instance instIsPrimeRing : IsPrimeRing (MaxLeftQuotient R) := by
  rw [isPrimeRing_iff_forall_mul_mul_eq_zero]
  refine ⟨⟨⟨coeHom 0, coeHom 1, fun h ↦ zero_ne_one (coeHom_injective h)⟩⟩, fun q₁ q₂ hq ↦ ?_⟩
  by_contra! hne
  obtain ⟨L₁, hL₁, f₁, rfl_q1⟩ := exists_dense_linearMap q₁
  obtain ⟨L₂, hL₂, f₂, rfl_q2⟩ := exists_dense_linearMap q₂
  obtain ⟨l₁, hl₁⟩ := exists_apply_ne_zero hL₁ f₁ (rfl_q1 ▸ hne.1)
  obtain ⟨l₂, hl₂⟩ := exists_apply_ne_zero hL₂ f₂ (rfl_q2 ▸ hne.2)
  have hzero : ∀ r : R, f₁ l₁ * r * f₂ l₂ = 0 := fun r ↦ coeHom_injective <| by
    rw [map_mul, map_mul, map_zero, ← coeHom_mul_ofDenseLinearMap L₁ hL₁ f₁ l₁,
      ← coeHom_mul_ofDenseLinearMap L₂ hL₂ f₂ l₂, ← rfl_q1, ← rfl_q2]
    calc
      (coeHom (l₁ : R) * q₁) * coeHom r * (coeHom (l₂ : R) * q₂)
          = coeHom (l₁ : R) * (q₁ * coeHom (r * l₂) * q₂) := by
        rw [map_mul]; simp only [mul_assoc]
      _ = 0 := by rw [hq (coeHom (r * l₂)), mul_zero]
  exact ((isPrimeRing_iff_forall_mul_mul_eq_zero.mp inferInstance).2
    (f₁ l₁) (f₂ l₂) hzero).elim hl₁ hl₂

/-- Sandwich cancellation in `MaxLeftQuotient R` over a prime ring `R` with an element of `R` on
the left: `(∀ X : R, coeHom a * coeHom X * q = 0) ↔ a = 0 ∨ q = 0`. -/
theorem coeHom_mul_coeHom_mul_eq_zero_iff {a : R} {q : MaxLeftQuotient R} :
    (∀ X : R, coeHom a * coeHom X * q = 0) ↔ a = 0 ∨ q = 0 := by
  refine ⟨fun h ↦ ?_, fun h X ↦ ?_⟩
  · by_cases ha : a = 0
    · exact Or.inl ha
    · right
      obtain ⟨L, hL, f, rfl⟩ := exists_dense_linearMap q
      refine eq_zero_of_forall_coeHom_mul_eq_zero hL fun l hl ↦ ?_
      have hzero : ∀ X : R, a * X * f ⟨l, hl⟩ = 0 := fun X ↦ coeHom_injective <| by
        rw [map_mul, map_mul, map_zero, ← coeHom_mul_ofDenseLinearMap L hL f ⟨l, hl⟩]
        calc
          coeHom a * coeHom X * (coeHom l * ofDenseLinearMap L hL f)
              = coeHom a * coeHom (X * l) * ofDenseLinearMap L hL f := by
            rw [map_mul]; simp only [mul_assoc]
          _ = 0 := h (X * l)
      have hf0 := ((isPrimeRing_iff_forall_mul_mul_eq_zero.mp inferInstance).2
        a (f ⟨l, hl⟩) hzero).resolve_left ha
      rw [coeHom_mul_ofDenseLinearMap L hL f ⟨l, hl⟩, hf0, map_zero]
  · rcases h with rfl | rfl <;> simp

/-- If `a ≠ 0` in a prime ring `R` and `∀ X : R, coeHom a * coeHom X * q = 0`, then `q = 0`. -/
theorem eq_zero_of_forall_coeHom_mul_coeHom_mul_eq_zero {a : R} {q : MaxLeftQuotient R}
    (ha : a ≠ 0) (h : ∀ X : R, coeHom a * coeHom X * q = 0) : q = 0 :=
  (coeHom_mul_coeHom_mul_eq_zero_iff.mp h).resolve_left ha

/-- Sandwich cancellation in `MaxLeftQuotient R` over a prime ring `R` with an element of `R` on
the right: `(∀ X : R, q * coeHom X * coeHom a = 0) ↔ q = 0 ∨ a = 0`. -/
theorem mul_coeHom_mul_coeHom_eq_zero_iff {q : MaxLeftQuotient R} {a : R} :
    (∀ X : R, q * coeHom X * coeHom a = 0) ↔ q = 0 ∨ a = 0 := by
  refine ⟨fun h ↦ ?_, fun h X ↦ ?_⟩
  · by_cases ha : a = 0
    · exact Or.inr ha
    · left
      obtain ⟨L, hL, f, rfl⟩ := exists_dense_linearMap q
      refine eq_zero_of_forall_coeHom_mul_eq_zero hL fun l hl ↦ ?_
      have hzero : ∀ X : R, f ⟨l, hl⟩ * X * a = 0 := fun X ↦ coeHom_injective <| by
        rw [map_mul, map_mul, map_zero, ← coeHom_mul_ofDenseLinearMap L hL f ⟨l, hl⟩]
        calc
          (coeHom l * ofDenseLinearMap L hL f) * coeHom X * coeHom a
              = coeHom l * (ofDenseLinearMap L hL f * coeHom X * coeHom a) := by
            simp only [mul_assoc]
          _ = 0 := by rw [h X, mul_zero]
      have hf0 := ((isPrimeRing_iff_forall_mul_mul_eq_zero.mp inferInstance).2
        (f ⟨l, hl⟩) a hzero).resolve_right ha
      rw [coeHom_mul_ofDenseLinearMap L hL f ⟨l, hl⟩, hf0, map_zero]
  · rcases h with rfl | rfl <;> simp

/-- If `a ≠ 0` in a prime ring `R` and `∀ X : R, q * coeHom X * coeHom a = 0`, then `q = 0`. -/
theorem eq_zero_of_forall_mul_coeHom_mul_coeHom_eq_zero {q : MaxLeftQuotient R} {a : R}
    (ha : a ≠ 0) (h : ∀ X : R, q * coeHom X * coeHom a = 0) : q = 0 :=
  (mul_coeHom_mul_coeHom_eq_zero_iff.mp h).resolve_right ha

/-- Two-sided sandwich cancellation in `MaxLeftQuotient R` over a prime ring `R`:
`(∀ X : R, p * coeHom X * q = 0) ↔ p = 0 ∨ q = 0`. -/
theorem mul_coeHom_mul_eq_zero_iff {p q : MaxLeftQuotient R} :
    (∀ X : R, p * coeHom X * q = 0) ↔ p = 0 ∨ q = 0 := by
  refine ⟨fun h ↦ ?_, fun h X ↦ ?_⟩
  · by_contra! hpq
    obtain ⟨L₁, hL₁, f₁, rfl_p⟩ := exists_dense_linearMap p
    obtain ⟨L₂, hL₂, f₂, rfl_q⟩ := exists_dense_linearMap q
    obtain ⟨l₁, hl₁⟩ := exists_apply_ne_zero hL₁ f₁ (rfl_p ▸ hpq.1)
    obtain ⟨l₂, hl₂⟩ := exists_apply_ne_zero hL₂ f₂ (rfl_q ▸ hpq.2)
    have hzero : ∀ X : R, f₁ l₁ * X * f₂ l₂ = 0 := fun X ↦ coeHom_injective <| by
      rw [map_mul, map_mul, map_zero, ← coeHom_mul_ofDenseLinearMap L₁ hL₁ f₁ l₁,
        ← coeHom_mul_ofDenseLinearMap L₂ hL₂ f₂ l₂, ← rfl_p, ← rfl_q]
      calc
        (coeHom (l₁ : R) * p) * coeHom X * (coeHom (l₂ : R) * q)
            = coeHom (l₁ : R) * (p * coeHom (X * l₂) * q) := by
          rw [map_mul]; simp only [mul_assoc]
        _ = 0 := by rw [h (X * l₂), mul_zero]
    exact ((isPrimeRing_iff_forall_mul_mul_eq_zero.mp inferInstance).2
      (f₁ l₁) (f₂ l₂) hzero).elim hl₁ hl₂
  · rcases h with rfl | rfl <;> simp

/-- If `∀ X : R, p * coeHom X * q = 0` in `MaxLeftQuotient R` over a prime ring `R`, then
`p = 0 ∨ q = 0`. -/
theorem eq_zero_or_eq_zero_of_forall_mul_coeHom_mul_eq_zero {p q : MaxLeftQuotient R}
    (h : ∀ X : R, p * coeHom X * q = 0) : p = 0 ∨ q = 0 :=
  mul_coeHom_mul_eq_zero_iff.mp h

end PrimeRing

section Witnesses

/-- Positive witness: `MaxLeftQuotient (Matrix (Fin 2) (Fin 2) ℚ)` is a prime ring. -/
theorem isPrimeRing_maxLeftQuotient_matrix_rat :
    IsPrimeRing (MaxLeftQuotient (Matrix (Fin 2) (Fin 2) ℚ)) :=
  @instIsPrimeRing _ _ <|
    matrix_isPrimeRing_iff.mpr (@IsSimpleRing.toIsPrimeRing ℚ _ (DivisionRing.isSimpleRing ℚ))

/-- Positive witness over `ℤ`: `MaxLeftQuotient ℤ` properly extends `ℤ` by adjoining `1 / 2`. -/
theorem exists_coeHom_two_mul_eq_one_int :
    ∃ q : MaxLeftQuotient ℤ, coeHom (2 : ℤ) * q = 1 ∧ q ∉ Set.range (coeHom (R := ℤ)) := by
  have hI : (Ideal.span {(2 : ℤ)}).IsDense := by
    have hbot : (Ideal.span {(2 : ℤ)}).toTwoSided ≠ ⊥ := fun h ↦ by
      have h2 : (2 : ℤ) ∈ (⊥ : TwoSidedIdeal ℤ) :=
        h ▸ Ideal.mem_toTwoSided.mpr (Ideal.subset_span rfl)
      rw [TwoSidedIdeal.mem_bot] at h2; omega
    have hprimeZ : IsPrimeRing ℤ := ⟨TwoSidedIdeal.isCompletelyPrime_bot_int.isPrime⟩
    simpa only [Ideal.asIdeal_toTwoSided] using @TwoSidedIdeal.isDense_asIdeal ℤ _ hprimeZ _ hbot
  let I : Ideal ℤ := Ideal.span {(2 : ℤ)}
  let f : I →ₗ[ℤ] ℤ :=
    { toFun := fun x ↦ x.val / 2
      map_add' := fun x y ↦ by
        obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp x.property
        obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp y.property
        change (x.val + y.val) / 2 = x.val / 2 + y.val / 2; omega
      map_smul' := fun r x ↦ by
        obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp x.property
        change (r * x.val) / 2 = r * (x.val / 2)
        have heq : r * (2 * a) = 2 * (r * a) := by ring
        rw [ha, heq, Int.mul_ediv_cancel_left _ (by decide),
          Int.mul_ediv_cancel_left _ (by decide)] }
  have h2I : (2 : ℤ) ∈ I := Ideal.subset_span rfl
  have h2q : coeHom (2 : ℤ) * ofDenseLinearMap I hI f = 1 := by
    have hm := coeHom_mul_ofDenseLinearMap I hI f ⟨2, h2I⟩
    have hf2 : f ⟨2, h2I⟩ = 1 := by change (2 : ℤ) / 2 = 1; norm_num
    change coeHom (2 : ℤ) * ofDenseLinearMap I hI f = coeHom (f ⟨2, h2I⟩) at hm
    rw [hm, hf2, map_one]
  refine ⟨ofDenseLinearMap I hI f, h2q, fun ⟨a, ha⟩ ↦ ?_⟩
  rw [← ha, ← map_mul, ← map_one coeHom] at h2q
  have h2a := coeHom_injective h2q; omega

/-- Sharpness witness: `ℚ × ℚ` is not a prime ring. -/
theorem not_isPrimeRing_prod_rat : ¬ IsPrimeRing (ℚ × ℚ) := by
  intro hprime
  have h := ((isPrimeRing_iff_forall_mul_mul_eq_zero (R := ℚ × ℚ)).mp hprime).2
    (1, 0) (0, 1) fun r ↦ by ext <;> simp
  exact h.elim (fun h1 ↦ one_ne_zero (congrArg Prod.fst h1))
    (fun h2 ↦ one_ne_zero (congrArg Prod.snd h2))

/-- Sharpness witness: `MaxLeftQuotient (ℚ × ℚ)` is not a prime ring. -/
theorem not_isPrimeRing_maxLeftQuotient_prod_rat : ¬ IsPrimeRing (MaxLeftQuotient (ℚ × ℚ)) := by
  intro hprime
  have h := ((isPrimeRing_iff_forall_mul_mul_eq_zero
    (R := MaxLeftQuotient (ℚ × ℚ))).mp hprime).2
    (coeHom (1, 0)) (coeHom (0, 1)) fun X ↦ by
      obtain ⟨L, hL, f, rfl⟩ := exists_dense_linearMap X
      refine eq_zero_of_forall_coeHom_mul_eq_zero hL fun l hl ↦ ?_
      have hl10 : ((1, 0) : ℚ × ℚ) * l ∈ L := L.mul_mem_left (1, 0) hl
      calc
        coeHom l * (coeHom ((1, 0) : ℚ × ℚ) * ofDenseLinearMap L hL f * coeHom ((0, 1) : ℚ × ℚ))
            = (coeHom (l * (1, 0)) * ofDenseLinearMap L hL f) * coeHom ((0, 1) : ℚ × ℚ) := by
          rw [map_mul]; simp only [mul_assoc]
        _ = (coeHom (((1, 0) : ℚ × ℚ) * l) * ofDenseLinearMap L hL f) *
              coeHom ((0, 1) : ℚ × ℚ) := by rw [mul_comm l ((1, 0) : ℚ × ℚ)]
        _ = coeHom (f ⟨((1, 0) : ℚ × ℚ) * l, hl10⟩) * coeHom ((0, 1) : ℚ × ℚ) := by
          rw [coeHom_mul_ofDenseLinearMap L hL f ⟨((1, 0) : ℚ × ℚ) * l, hl10⟩]
        _ = coeHom (((1, 0) : ℚ × ℚ) * f ⟨l, hl⟩ * (0, 1)) := by
          have heq : (⟨((1, 0) : ℚ × ℚ) * l, hl10⟩ : L) = ((1, 0) : ℚ × ℚ) • ⟨l, hl⟩ :=
            Subtype.ext rfl
          rw [heq, f.map_smul, smul_eq_mul, ← map_mul]
        _ = 0 := by
          have h0 : ((1, 0) * f ⟨l, hl⟩ * (0, 1) : ℚ × ℚ) = 0 := by ext <;> simp
          rw [h0, map_zero]
  exact h.elim
    (fun h1 ↦ one_ne_zero
      (congrArg Prod.fst (coeHom_injective (h1.trans (map_zero coeHom).symm))))
    (fun h2 ↦ one_ne_zero
      (congrArg Prod.snd (coeHom_injective (h2.trans (map_zero coeHom).symm))))

/-- Sharpness witness: sandwich cancellation fails in `MaxLeftQuotient (ℚ × ℚ)` because
`ℚ × ℚ` is not a prime ring. -/
theorem coeHom_prod_rat_sandwich_zero :
    coeHom ((1, 0) : ℚ × ℚ) ≠ 0 ∧ coeHom ((0, 1) : ℚ × ℚ) ≠ 0 ∧
      ∀ X : ℚ × ℚ, coeHom ((1, 0) : ℚ × ℚ) * coeHom X * coeHom ((0, 1) : ℚ × ℚ) = 0 := by
  refine ⟨?_, ?_, fun X ↦ ?_⟩
  · intro h
    exact one_ne_zero (congrArg Prod.fst (coeHom_injective (h.trans (map_zero coeHom).symm)))
  · intro h
    exact one_ne_zero (congrArg Prod.snd (coeHom_injective (h.trans (map_zero coeHom).symm)))
  · rw [← map_mul, ← map_mul]
    have h0 : ((1, 0) : ℚ × ℚ) * X * (0, 1) = 0 := by ext <;> simp
    rw [h0, map_zero]

end Witnesses

end MaxLeftQuotient

end MaxLeftQuotientConstruction

end Ring
