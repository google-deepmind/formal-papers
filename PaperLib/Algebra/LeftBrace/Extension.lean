module

public import PaperLib.Algebra.LeftBrace.CycleSetBridge

import Mathlib.Tactic.Abel

/-!
# Extensions of Left Braces, Admissible Actions, and Crossed Products

Formalizes extensions of left braces (`LeftBrace`) by trivial ideals (`TrivialLeftBrace`),
admissible extension actions $(\blackdiamond, \Yleft)$, crossed-product cocycles $(\beta, f)$, and
crossed-product left braces $I \times_{\beta, f}^{\blackdiamond, \Yleft} H$.

## Main declarations

- `LeftBrace.extRightAction`, `LeftBrace.IsExtensionAction`, `LeftBrace.isExtensionAction_iff`,
  `LeftBrace.IsExtensionAction.yl_bd_sigma`, `LeftBrace.IsExtensionAction.yl_bd_eq`: admissible
  extension actions and bilinear/cycle characterization.
- `LeftBrace.Extension`, `LeftBrace.Extension.Equiv`, `LeftBrace.Extension.bijective_of_hom`,
  `LeftBrace.Extension.leftBraceEquivOfHom`, `LeftBrace.Extension.equiv_equivalence`,
  `LeftBrace.Extension.InducesActions`, `LeftBrace.Extension.inducesActions_of_section`,
  `LeftBrace.Extension.InducesActions.isExtensionAction`,
  `LeftBrace.Extension.Equiv.inducesActions_iff`, `LeftBrace.ExtWithActions`,
  `LeftBrace.Extension.InducesActions.yl_eq_zero_iff_mem_socle`: extensions, equivalence, induced
  actions, section independence, extension classes, and socle criterion.
- `LeftBrace.IsCrossedProdCocycle`, `LeftBrace.IsCrossedProdCocycle.f_zero_right`,
  `LeftBrace.IsCrossedProdCocycle.f_zero_left`, `LeftBrace.CrossedProd`,
  `LeftBrace.CrossedProd.leftBrace`, `LeftBrace.CrossedProd.toExtension`,
  `LeftBrace.CrossedProd.isExtensionAction_and_isCrossedProdCocycle`,
  `LeftBrace.crossedProd_equiv_iff`, `LeftBrace.exists_equiv_crossedProd`: crossed-product
  cocycles, left braces, equivalence criterion, and realization of every extension.
- `LeftBrace.exists_nontrivial_isExtensionAction_both_nontrivial`,
  `LeftBrace.exists_nontrivial_not_isExtensionAction_cycle_fail`,
  `LeftBrace.exists_nontrivial_isCrossedProdCocycle`,
  `LeftBrace.exists_nontrivial_not_isCrossedProdCocycle`,
  `LeftBrace.CrossedProd.exists_nontrivial_leftBrace_not_isExtensionAction`: nontrivial witnesses.

## References

* Jorge A. Guccione, Juan J. Guccione, Christian Valqui, *Cohomology of linear cycle sets when
  the adjoint group is finite abelian*, arXiv:2506.12341 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open YangBaxter.CycleSet (sigma)

namespace LeftBrace

section LinearCycleSetHelpers

variable {A : Type*} [LeftBrace A]

private lemma sigma_zero_left (b : A) : sigma (0 : A) b = b := by
  rw [sigma_apply, ← one_eq_zero, inv_one, lambda_one_apply]

private lemma sigma_zero_right (a : A) : sigma a (0 : A) = 0 := by rw [sigma_apply, map_zero]

/-- In any left brace $A$, $\sigma_a(b + c) = \sigma_a(b) + \sigma_a(c)$. -/
theorem sigma_add_right (a b c : A) : sigma a (b + c) = sigma a b + sigma a c := by
  rw [sigma_apply, sigma_apply, sigma_apply, map_add]

private lemma sigma_mul (a b c : A) : sigma (a * b) c = sigma b (sigma a c) := by
  rw [sigma_apply, sigma_apply, sigma_apply, mul_inv_rev, lambda_mul_apply]

/-- In any left brace $A$, $\sigma_{a + b}(c) = \sigma_{\sigma_a(b)}(\sigma_a(c))$. -/
theorem sigma_add_left (a b c : A) : sigma (a + b) c = sigma (sigma a b) (sigma a c) := by
  rw [add_eq_mul_lambda_inv, ← sigma_apply, sigma_mul]

/-- In any left brace $A$, $\lambda_a(\sigma_a(b)) = b$. -/
theorem lambda_sigma (a b : A) : lambda a (sigma a b) = b := by
  rw [sigma_apply, apply_lambda_inv_self]

/-- In any left brace $A$, $\sigma_a(\lambda_a(b)) = b$. -/
theorem sigma_lambda (a b : A) : sigma a (lambda a b) = b := by
  rw [sigma_apply, lambda_inv_self_apply]

private lemma mem_socle_iff_sigma_apply {a : A} : a ∈ socle A ↔ ∀ b : A, sigma a b = b :=
  ⟨fun ha b ↦ by rw [sigma_apply]; exact mem_socle_iff_lambda_apply.mp (inv_mem ha) b,
    fun h ↦ by rw [← inv_inv a]; exact inv_mem (mem_socle_iff_lambda_apply.mpr h)⟩

private lemma hom_map_sigma {B : Type*} [LeftBrace B] (f : LeftBraceHom A B) (a b : A) :
    f (sigma a b) = sigma (f a) (f b) := f.toCycleSetHom.map_sigma a b

/-- Construct a `LeftBrace` from an additive commutative group $B$ and bijective additive left
translations $\sigma_a$ satisfying $\sigma_{a + b}(c) = \sigma_{\sigma_a(b)}(\sigma_a(c))$. -/
@[instance_reducible]
def ofLinearCycleSet {B : Type*} [AddCommGroup B] (σ : B → Equiv.Perm B)
    (hadd : ∀ a b c, σ a (b + c) = σ a b + σ a c)
    (hsum : ∀ a b c, σ (a + b) c = σ (σ a b) (σ a c)) : LeftBrace B :=
  have hσ0r : ∀ a, σ a 0 = 0 := fun a ↦
    (add_right_inj (σ a 0)).mp (by simpa [add_zero] using (hadd a 0 0).symm)
  have hσ0l : ∀ b, σ 0 b = b := fun b ↦
    ((σ 0).injective (by simpa [add_zero, hσ0r] using hsum 0 0 b)).symm
  have hsadd : ∀ a b c, (σ a).symm (b + c) = (σ a).symm b + (σ a).symm c := fun a b c ↦
    (σ a).injective (by simp only [hadd, Equiv.apply_symm_apply])
  have hsmul : ∀ a b c, (σ (a + (σ a).symm b)).symm c = (σ a).symm ((σ b).symm c) := fun a b c ↦
    (σ (a + (σ a).symm b)).injective (by rw [Equiv.apply_symm_apply, hsum, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  let mul : B → B → B := fun a b ↦ a + (σ a).symm b
  let inv : B → B := fun a ↦ σ a (-a)
  have hassoc : ∀ a b c, mul (mul a b) c = mul a (mul b c) := fun a b c ↦ by
    change a + (σ a).symm b + (σ (a + (σ a).symm b)).symm c = a + (σ a).symm (b + (σ b).symm c)
    rw [hsmul, hsadd, add_assoc]
  have h1m : ∀ a, mul 0 a = a := fun a ↦ by
    change 0 + (σ 0).symm a = a
    rw [(σ 0).injective (by rw [Equiv.apply_symm_apply, hσ0l] : σ 0 ((σ 0).symm a) = σ 0 a),
      zero_add]
  have hm1 : ∀ a, mul a 0 = a := fun a ↦ by
    change a + (σ a).symm 0 = a
    rw [(σ a).injective (by rw [Equiv.apply_symm_apply, hσ0r] : σ a ((σ a).symm 0) = σ a 0),
      add_zero]
  have hmi : ∀ a, mul a (inv a) = 0 := fun a ↦ by
    change a + (σ a).symm (σ a (-a)) = 0; rw [Equiv.symm_apply_apply, add_neg_cancel]
  { one := 0, mul := mul, inv := inv, mul_assoc := hassoc, one_mul := h1m, mul_one := hm1,
    inv_mul_cancel := fun a ↦ by
      calc mul (inv a) a = mul (mul (inv a) a) (mul (inv a) (inv (inv a))) := by
            rw [hmi (inv a), hm1]
        _ = mul (inv a) (mul (mul a (inv a)) (inv (inv a))) := by rw [hassoc, hassoc]
        _ = 0 := by rw [hmi a, h1m, hmi (inv a)],
    mul_add_add_self := fun a b c ↦ by
      change a + (σ a).symm (b + c) + a = a + (σ a).symm b + (a + (σ a).symm c); rw [hsadd]; abel }

private lemma ofLinearCycleSet_sigma_apply {B : Type*} [AddCommGroup B] (σ : B → Equiv.Perm B)
    (hadd : ∀ a b c, σ a (b + c) = σ a b + σ a c)
    (hsum : ∀ a b c, σ (a + b) c = σ (σ a b) (σ a c)) (a b : B) :
    @sigma B (@instCycleSet B (ofLinearCycleSet σ hadd hsum)) a b = σ a b := by
  let _ := ofLinearCycleSet σ hadd hsum
  have hlam : ∀ x y : B, lambda x y = (σ x).symm y := fun x y ↦ by
    rw [lambda_apply]; exact neg_add_cancel_left x ((σ x).symm y)
  calc sigma a b = lambda a⁻¹ (lambda a (σ a b)) := by
        rw [sigma_apply, hlam a, Equiv.symm_apply_apply]
    _ = σ a b := lambda_inv_self_apply a (σ a b)

end LinearCycleSetHelpers

end LeftBrace

namespace LeftBraceHom

open YangBaxter.CycleSet (sigma)

/-- Construct a `LeftBraceHom` from a map preserving addition and the cycle operation $\sigma$. -/
def ofAddSigma {B C : Type*} [LeftBrace B] [LeftBrace C]
    (f : B → C) (hadd : ∀ a b, f (a + b) = f a + f b)
    (hsigma : ∀ a b, f (sigma a b) = sigma (f a) (f b)) : LeftBraceHom B C :=
  have h0 : f 0 = 0 := (add_right_inj (f 0)).mp (by simpa [add_zero] using (hadd 0 0).symm)
  have hlam : ∀ a b, f (LeftBrace.lambda a b) = LeftBrace.lambda (f a) (f b) := fun a b ↦
    (sigma (f a)).injective (by
      rw [← hsigma, LeftBrace.sigma_lambda, LeftBrace.sigma_lambda])
  { toFun := f, map_zero' := h0, map_add' := hadd,
    map_one' := by rw [LeftBrace.one_eq_zero, LeftBrace.one_eq_zero, h0],
    map_mul' := fun a b ↦ by
      rw [LeftBrace.mul_eq_add_lambda, LeftBrace.mul_eq_add_lambda, hadd, hlam] }

end LeftBraceHom

namespace LeftBrace

section ExtensionActions

/-- Right action $y \triangleleft h := h \blackdiamond (y - y \Yleft h)$ for maps
$\blackdiamond : H \to I \to I$ and $\Yleft : I \to H \to I$. -/
def extRightAction {H I : Type*} [Sub I] (bd : H → I → I) (yl : I → H → I) (y : I) (h : H) : I :=
  bd h (y - yl y h)

theorem extRightAction_def {H I : Type*} [Sub I] (bd : H → I → I) (yl : I → H → I) :
    extRightAction bd yl = fun y h ↦ bd h (y - yl y h) := rfl

@[simp, grind =]
theorem extRightAction_apply {H I : Type*} [Sub I] (bd : H → I → I) (yl : I → H → I)
    (y : I) (h : H) : extRightAction bd yl y h = bd h (y - yl y h) := rfl

/-- Predicate that $(\blackdiamond, \Yleft)$ is an **admissible extension action pair** for a left
brace $H$ and an additive commutative group $I$. -/
def IsExtensionAction (H I : Type*) [LeftBrace H] [AddCommGroup I]
    (bd : H → I → I) (yl : I → H → I) : Prop :=
  ((∀ y h l, extRightAction bd yl y (h * l) = extRightAction bd yl (extRightAction bd yl y h) l) ∧
    (∀ y z h, extRightAction bd yl (y + z) h =
      extRightAction bd yl y h + extRightAction bd yl z h) ∧
    (∀ y, extRightAction bd yl y 0 = y)) ∧
  ((∀ l h y, bd (l * h) y = bd h (bd l y)) ∧ (∀ h y z, bd h (y + z) = bd h y + bd h z) ∧
    (∀ y, bd 0 y = y)) ∧
  ((∀ y h l, (y - yl y (h + l)) + y = (y - yl y h) + (y - yl y l)) ∧ (∀ h, (0 : I) - yl 0 h = 0))

theorem isExtensionAction_def (H I : Type*) [LeftBrace H] [AddCommGroup I]
    (bd : H → I → I) (yl : I → H → I) :
    IsExtensionAction H I bd yl =
      (((∀ y h l, extRightAction bd yl y (h * l) =
          extRightAction bd yl (extRightAction bd yl y h) l) ∧
        (∀ y z h, extRightAction bd yl (y + z) h =
          extRightAction bd yl y h + extRightAction bd yl z h) ∧
        (∀ y, extRightAction bd yl y 0 = y)) ∧
      ((∀ l h y, bd (l * h) y = bd h (bd l y)) ∧ (∀ h y z, bd h (y + z) = bd h y + bd h z) ∧
        (∀ y, bd 0 y = y)) ∧
      ((∀ y h l, (y - yl y (h + l)) + y = (y - yl y h) + (y - yl y l)) ∧
        (∀ h, (0 : I) - yl 0 h = 0))) := rfl

namespace IsExtensionAction

variable {H I : Type*} [LeftBrace H] [AddCommGroup I] {bd : H → I → I} {yl : I → H → I}
variable (hAct : IsExtensionAction H I bd yl)
include hAct

theorem bd_mul (l h : H) (y : I) : bd (l * h) y = bd h (bd l y) := hAct.2.1.1 l h y

theorem bd_add (h : H) (y z : I) : bd h (y + z) = bd h y + bd h z := hAct.2.1.2.1 h y z

theorem bd_zero_left (y : I) : bd 0 y = y := hAct.2.1.2.2 y

theorem bd_inv_apply (h : H) (y : I) : bd h⁻¹ (bd h y) = y := by
  rw [← hAct.bd_mul, mul_inv_cancel, one_eq_zero, hAct.bd_zero_left]

theorem bd_apply_inv (h : H) (y : I) : bd h (bd h⁻¹ y) = y := by
  rw [← hAct.bd_mul, inv_mul_cancel, one_eq_zero, hAct.bd_zero_left]

private def bdE (h : H) : I ≃+ I :=
  ⟨⟨bd h, bd h⁻¹, hAct.bd_inv_apply h, hAct.bd_apply_inv h⟩, hAct.bd_add h⟩

theorem bd_bijective (h : H) : Function.Bijective (bd h) := (hAct.bdE h).bijective

theorem bd_zero_right (h : H) : bd h 0 = 0 := map_zero (hAct.bdE h)

theorem bd_neg (h : H) (y : I) : bd h (-y) = -bd h y := map_neg (hAct.bdE h) y

theorem bd_sub (h : H) (y z : I) : bd h (y - z) = bd h y - bd h z := map_sub (hAct.bdE h) y z

theorem bd_nsmul (h : H) (n : ℕ) (y : I) : bd h (n • y) = n • bd h y := map_nsmul (hAct.bdE h) n y

theorem bd_zsmul (h : H) (n : ℤ) (y : I) : bd h (n • y) = n • bd h y := map_zsmul (hAct.bdE h) n y

theorem bd_add_left (h l : H) (y : I) : bd (h + l) y = bd (sigma h l) (bd h y) := by
  rw [add_eq_mul_lambda_inv, ← sigma_apply, hAct.bd_mul]

theorem yl_add_right (y : I) (h l : H) : yl y (h + l) = yl y h + yl y l :=
  sub_right_inj.mp (show (y + y) - yl y (h + l) = (y + y) - (yl y h + yl y l) by
    calc (y + y) - yl y (h + l) = (y - yl y (h + l)) + y := by abel
      _ = (y - yl y h) + (y - yl y l) := hAct.2.2.1 y h l
      _ = _ := by abel)

theorem yl_add_left (y z : I) (h : H) : yl (y + z) h = yl y h + yl z h :=
  sub_right_inj.mp (((hAct.bd_bijective h).1
    ((hAct.1.2.1 y z h).trans (hAct.bd_add h (y - yl y h) (z - yl z h)).symm)).trans (by abel))

private def ylL (h : H) : I →+ I :=
  AddMonoidHom.mk' (fun y ↦ yl y h) (fun y z ↦ hAct.yl_add_left y z h)

private def ylR (y : I) : H →+ I :=
  AddMonoidHom.mk' (fun h ↦ yl y h) (fun h l ↦ hAct.yl_add_right y h l)

theorem yl_zero_left (h : H) : yl 0 h = 0 := map_zero (hAct.ylL h)

theorem yl_zero_right (y : I) : yl y 0 = 0 := map_zero (hAct.ylR y)

theorem yl_neg_left (y : I) (h : H) : yl (-y) h = -yl y h := map_neg (hAct.ylL h) y

theorem yl_neg_right (y : I) (h : H) : yl y (-h) = -yl y h := map_neg (hAct.ylR y) h

theorem yl_sub_left (y z : I) (h : H) : yl (y - z) h = yl y h - yl z h := map_sub (hAct.ylL h) y z

theorem yl_sub_right (y : I) (h l : H) : yl y (h - l) = yl y h - yl y l := map_sub (hAct.ylR y) h l

theorem yl_nsmul_left (n : ℕ) (y : I) (h : H) : yl (n • y) h = n • yl y h :=
  map_nsmul (hAct.ylL h) n y

theorem yl_nsmul_right (y : I) (n : ℕ) (h : H) : yl y (n • h) = n • yl y h :=
  map_nsmul (hAct.ylR y) n h

theorem yl_zsmul_left (n : ℤ) (y : I) (h : H) : yl (n • y) h = n • yl y h :=
  map_zsmul (hAct.ylL h) n y

theorem yl_zsmul_right (y : I) (n : ℤ) (h : H) : yl y (n • h) = n • yl y h :=
  map_zsmul (hAct.ylR y) n h

/-- Action-compatibility law in $\lambda$-form. -/
theorem yl_bd_eq (h l : H) (y : I) :
    yl (bd h y) l = bd h (yl y (lambda h l)) + yl (bd h (yl y h)) l := by
  have h1 := hAct.1.1 y h l; simp only [extRightAction_apply] at h1; rw [hAct.bd_mul] at h1
  have h2 := (hAct.bd_bijective l).1 h1
  rw [hAct.bd_sub, hAct.bd_sub, hAct.yl_sub_left, mul_eq_add_lambda, hAct.yl_add_right,
    hAct.bd_add] at h2
  have h3 := sub_right_inj.mp (h2.trans (by abel) :
    bd h y - (bd h (yl y h) + bd h (yl y (lambda h l))) =
      bd h y - (bd h (yl y h) + yl (bd h y) l - yl (bd h (yl y h)) l))
  exact eq_add_of_sub_eq (add_left_cancel (show bd h (yl y h) + bd h (yl y (lambda h l)) =
    bd h (yl y h) + (yl (bd h y) l - yl (bd h (yl y h)) l) by rw [h3]; abel)).symm

/-- Action-compatibility law in cycle-set form. -/
theorem yl_bd_sigma (h l : H) (y : I) :
    yl (bd h y) (sigma h l) = bd h (yl y l) + yl (bd h (yl y h)) (sigma h l) := by
  simpa only [lambda_sigma] using hAct.yl_bd_eq h (sigma h l) y

end IsExtensionAction

/-- Characterization of admissible extension actions: `LeftBrace.IsExtensionAction` holds iff
$\Yleft$ is bi-additive, $\blackdiamond$ is a unital right multiplicative action by additive
endomorphisms of $I$, and the cycle-action compatibility identity holds. -/
theorem isExtensionAction_iff {H I : Type*} [LeftBrace H] [AddCommGroup I]
    {bd : H → I → I} {yl : I → H → I} :
    IsExtensionAction H I bd yl ↔
      (∀ y z h, yl (y + z) h = yl y h + yl z h) ∧ (∀ y h l, yl y (h + l) = yl y h + yl y l) ∧
      ((∀ l h y, bd (l * h) y = bd h (bd l y)) ∧ (∀ h y z, bd h (y + z) = bd h y + bd h z) ∧
        (∀ y, bd 0 y = y)) ∧
      (∀ h l y, yl (bd h y) (sigma h l) = bd h (yl y l) + yl (bd h (yl y h)) (sigma h l)) := by
  refine ⟨fun hAct ↦ ⟨hAct.yl_add_left, hAct.yl_add_right, hAct.2.1, hAct.yl_bd_sigma⟩, ?_⟩
  rintro ⟨hylL, hylR, ⟨hbdM, hbdA, hbd0⟩, hcompat⟩
  have hbdSub : ∀ h y z, bd h (y - z) = bd h y - bd h z := fun h ↦
    map_sub (AddMonoidHom.mk' (bd h) (hbdA h))
  have hylSubL : ∀ y z h, yl (y - z) h = yl y h - yl z h := fun y z h ↦
    map_sub (AddMonoidHom.mk' (fun a ↦ yl a h) (fun a b ↦ hylL a b h)) y z
  have hyl0L : ∀ h, yl 0 h = 0 := fun h ↦
    map_zero (AddMonoidHom.mk' (fun a ↦ yl a h) (fun a b ↦ hylL a b h))
  have hyl0R : ∀ y, yl y 0 = 0 := fun y ↦
    map_zero (AddMonoidHom.mk' (fun a ↦ yl y a) (fun a b ↦ hylR y a b))
  have hylBd : ∀ h l y, yl (bd h y) l = bd h (yl y (lambda h l)) + yl (bd h (yl y h)) l :=
    fun h l y ↦ by simpa only [sigma_lambda] using hcompat h (lambda h l) y
  refine ⟨⟨fun y h l ↦ ?_, fun y z h ↦ ?_, fun y ↦ ?_⟩, ⟨hbdM, hbdA, hbd0⟩,
    ⟨fun y h l ↦ by rw [hylR]; abel, fun h ↦ by rw [hyl0L, sub_zero]⟩⟩
  · simp only [extRightAction_apply]; rw [hbdM]; congr 1
    rw [hbdSub, hbdSub, hylSubL, mul_eq_add_lambda, hylR, hbdA, hylBd]; abel
  · simp only [extRightAction_apply]; rw [hylL, ← hbdA]; congr 1; abel
  · simp only [extRightAction_apply]; rw [hyl0R, sub_zero, hbd0]

end ExtensionActions

section Extensions

universe u

/-- A short exact sequence $0 \to I \xrightarrow{\iota} B \xrightarrow{\pi} H \to 0$ of left
braces, called an **extension** of $H$ by $I$. -/
structure Extension (I H : Type u) [LeftBrace I] [LeftBrace H] where
  /-- Middle left brace carrier $B$. -/
  carrier : Type u
  /-- Left brace structure on $B$. -/
  [leftBrace : LeftBrace carrier]
  /-- Injective left brace homomorphism $\iota : I \to B$. -/
  ι : LeftBraceHom I carrier
  /-- Surjective left brace homomorphism $\pi : B \to H$. -/
  π : LeftBraceHom carrier H
  /-- Injectivity of $\iota$. -/
  injective_ι : Function.Injective ι
  /-- Surjectivity of $\pi$. -/
  surjective_π : Function.Surjective π
  /-- Exactness $\ker(\pi) = \mathrm{range}(\iota)$. -/
  range_ι_eq_ker_π : ∀ b : carrier, π b = 0 ↔ b ∈ Set.range ι

namespace Extension

attribute [instance] Extension.leftBrace

section GeneralExtension

variable {I H : Type u} [LeftBrace I] [LeftBrace H]

@[simp, grind =]
theorem π_ι (E : Extension I H) (y : I) : E.π (E.ι y) = 0 :=
  (E.range_ι_eq_ker_π (E.ι y)).mpr ⟨y, rfl⟩

/-- Equivalence of extensions via a left brace homomorphism commuting with $\iota$ and $\pi$. -/
def Equiv (E₁ E₂ : Extension I H) : Prop :=
  ∃ φ : LeftBraceHom E₁.carrier E₂.carrier, φ.comp E₁.ι = E₂.ι ∧ E₂.π.comp φ = E₁.π

theorem equiv_def (E₁ E₂ : Extension I H) :
    Equiv E₁ E₂ =
      (∃ φ : LeftBraceHom E₁.carrier E₂.carrier, φ.comp E₁.ι = E₂.ι ∧ E₂.π.comp φ = E₁.π) := rfl

@[simp, grind =]
theorem equiv_iff {E₁ E₂ : Extension I H} :
    Equiv E₁ E₂ ↔
      ∃ φ : LeftBraceHom E₁.carrier E₂.carrier, φ.comp E₁.ι = E₂.ι ∧ E₂.π.comp φ = E₁.π := Iff.rfl

/-- Every morphism between left brace extensions is automatically bijective. -/
theorem bijective_of_hom {E₁ E₂ : Extension I H} (φ : LeftBraceHom E₁.carrier E₂.carrier)
    (hι : φ.comp E₁.ι = E₂.ι) (hπ : E₂.π.comp φ = E₁.π) : Function.Bijective φ := by
  have hι' : ∀ y, φ (E₁.ι y) = E₂.ι y := DFunLike.congr_fun hι
  have hπ' : ∀ b, E₂.π (φ b) = E₁.π b := DFunLike.congr_fun hπ
  refine ⟨fun a b hab ↦ ?_, fun b' ↦ ?_⟩
  · have hsub0 : φ (a - b) = 0 := by rw [map_sub, hab, sub_self]
    rcases (E₁.range_ι_eq_ker_π (a - b)).mp (by rw [← hπ', hsub0, map_zero]) with ⟨y, hy⟩
    have hyz : y = 0 := E₂.injective_ι (by rw [← hι', hy, hsub0, map_zero])
    exact sub_eq_zero.mp (by rw [← hy, hyz, map_zero])
  · rcases E₁.surjective_π (E₂.π b') with ⟨b, hb⟩
    rcases (E₂.range_ι_eq_ker_π (b' - φ b)).mp (by rw [map_sub, hπ', hb, sub_self]) with ⟨y, hy⟩
    exact ⟨E₁.ι y + b, by rw [map_add, hι', hy, sub_add_cancel]⟩

/-- Promote a morphism of left brace extensions to a bundled `LeftBraceEquiv`. -/
noncomputable def leftBraceEquivOfHom {E₁ E₂ : Extension I H}
    (φ : LeftBraceHom E₁.carrier E₂.carrier) (hι : φ.comp E₁.ι = E₂.ι)
    (hπ : E₂.π.comp φ = E₁.π) : LeftBraceEquiv E₁.carrier E₂.carrier :=
  ⟨⟨_root_.Equiv.ofBijective φ (bijective_of_hom φ hι hπ), map_add φ⟩, map_mul φ⟩

theorem leftBraceEquivOfHom_def {E₁ E₂ : Extension I H}
    (φ : LeftBraceHom E₁.carrier E₂.carrier) (hι : φ.comp E₁.ι = E₂.ι)
    (hπ : E₂.π.comp φ = E₁.π) :
    leftBraceEquivOfHom φ hι hπ =
      ⟨⟨_root_.Equiv.ofBijective φ (bijective_of_hom φ hι hπ), map_add φ⟩, map_mul φ⟩ := rfl

@[simp, grind =]
theorem leftBraceEquivOfHom_apply {E₁ E₂ : Extension I H}
    (φ : LeftBraceHom E₁.carrier E₂.carrier) (hι : φ.comp E₁.ι = E₂.ι)
    (hπ : E₂.π.comp φ = E₁.π) (b : E₁.carrier) : leftBraceEquivOfHom φ hι hπ b = φ b := rfl

/-- `LeftBrace.Extension.Equiv` is an equivalence relation on `LeftBrace.Extension` $I$ $H$. -/
theorem equiv_equivalence : Equivalence (@Extension.Equiv I H _ _) :=
  ⟨fun E ↦ ⟨LeftBraceHom.id E.carrier, LeftBraceHom.id_comp E.ι, LeftBraceHom.comp_id E.π⟩,
    fun {E₁ E₂} ⟨φ, hι, hπ⟩ ↦ by
      let e := leftBraceEquivOfHom φ hι hπ
      refine ⟨e.symm.toLeftBraceHom, ?_, ?_⟩
      · ext y
        exact e.injective ((e.apply_symm_apply (E₂.ι y)).trans (DFunLike.congr_fun hι y).symm)
      · ext b'; have h1 : E₂.π (e (e.symm b')) = E₁.π (e.symm b') := DFunLike.congr_fun hπ _
        rw [e.apply_symm_apply] at h1; exact h1.symm,
    fun ⟨φ₁, hι₁, hπ₁⟩ ⟨φ₂, hι₂, hπ₂⟩ ↦ ⟨φ₂.comp φ₁,
      by rw [← LeftBraceHom.comp_assoc, hι₁, hι₂], by rw [LeftBraceHom.comp_assoc, hπ₂, hπ₁]⟩⟩

/-- Every extension admits a normalized section $s : H \to E.\mathrm{carrier}$. -/
theorem exists_normalized_section (E : Extension I H) :
    ∃ s : H → E.carrier, (∀ h, E.π (s h) = h) ∧ s 0 = 0 := by
  choose s₀ hs₀ using E.surjective_π
  exact ⟨fun h ↦ s₀ h - s₀ 0, fun h ↦ by rw [map_sub, hs₀, hs₀, sub_zero], sub_self (s₀ 0)⟩

end GeneralExtension

section TrivialIdeal

variable {H I : Type u} [LeftBrace H] [AddCommGroup I]

private lemma sigma_ι_ι (E : Extension (TrivialLeftBrace I) H) (y z : TrivialLeftBrace I) :
    sigma (E.ι y) (E.ι z) = E.ι z := by
  rw [← hom_map_sigma E.ι, (isTrivial_iff_forall_sigma_eq (TrivialLeftBrace I)).mp
    TrivialLeftBrace.isTrivial]

private lemma sigma_add_ι_left (E : Extension (TrivialLeftBrace I) H) (b : E.carrier)
    (u y : TrivialLeftBrace I) : sigma (b + E.ι u) (E.ι y) = sigma b (E.ι y) := by
  have hmem : ∀ w, sigma b (E.ι w) ∈ Set.range E.ι := fun w ↦
    (E.range_ι_eq_ker_π _).mp (by rw [hom_map_sigma E.π, E.π_ι, sigma_zero_right])
  rw [sigma_add_left]; rcases hmem u with ⟨w₁, hw₁⟩; rcases hmem y with ⟨w₂, hw₂⟩
  rw [← hw₁, ← hw₂, sigma_ι_ι]

private lemma sigma_add_ι_right (E : Extension (TrivialLeftBrace I) H) (b : E.carrier)
    (u y : TrivialLeftBrace I) : sigma (E.ι y) (b + E.ι u) - (b + E.ι u) = sigma (E.ι y) b - b := by
  rw [sigma_add_right, sigma_ι_ι]; abel

/-- Predicate that $E$ induces $(\blackdiamond, \Yleft)$ on every normalized section. -/
def InducesActions (E : Extension (TrivialLeftBrace I) H)
    (bd : H → I → I) (yl : I → H → I) : Prop :=
  ∀ s : H → E.carrier, (∀ h, E.π (s h) = h) → s 0 = 0 →
    (∀ h y, E.ι (TrivialLeftBrace.ofAdd (bd h y)) = sigma (s h) (E.ι (TrivialLeftBrace.ofAdd y))) ∧
    (∀ y h, E.ι (TrivialLeftBrace.ofAdd (yl y h)) =
      sigma (E.ι (TrivialLeftBrace.ofAdd y)) (s h) - s h)

theorem inducesActions_def (E : Extension (TrivialLeftBrace I) H)
    (bd : H → I → I) (yl : I → H → I) :
    E.InducesActions bd yl =
      (∀ s : H → E.carrier, (∀ h, E.π (s h) = h) → s 0 = 0 →
        (∀ h y, E.ι (TrivialLeftBrace.ofAdd (bd h y)) =
          sigma (s h) (E.ι (TrivialLeftBrace.ofAdd y))) ∧
        (∀ y h, E.ι (TrivialLeftBrace.ofAdd (yl y h)) =
          sigma (E.ι (TrivialLeftBrace.ofAdd y)) (s h) - s h)) := rfl

/-- Section independence: action equations on one section imply them on every normalized section. -/
theorem inducesActions_of_section {E : Extension (TrivialLeftBrace I) H}
    {bd : H → I → I} {yl : I → H → I} (s : H → E.carrier) (hsπ : ∀ h, E.π (s h) = h)
    (hbd : ∀ h y, E.ι (TrivialLeftBrace.ofAdd (bd h y)) =
      sigma (s h) (E.ι (TrivialLeftBrace.ofAdd y)))
    (hyl : ∀ y h, E.ι (TrivialLeftBrace.ofAdd (yl y h)) =
      sigma (E.ι (TrivialLeftBrace.ofAdd y)) (s h) - s h) : E.InducesActions bd yl := by
  intro s' hs'π _
  have hdiff : ∀ h, ∃ u : TrivialLeftBrace I, s' h = s h + E.ι u := fun h ↦ by
    rcases (E.range_ι_eq_ker_π (s' h - s h)).mp (by rw [map_sub, hs'π, hsπ, sub_self]) with ⟨u, hu⟩
    exact ⟨u, by rw [hu, add_sub_cancel]⟩
  exact ⟨fun h y ↦ by rcases hdiff h with ⟨u, hu⟩; rw [hu, sigma_add_ι_left, hbd],
    fun y h ↦ by rcases hdiff h with ⟨u, hu⟩; rw [hu, sigma_add_ι_right, hyl]⟩

/-- An extension $E$ induces $(\blackdiamond, \Yleft)$ iff some normalized section realizes it. -/
theorem inducesActions_iff_exists_section {E : Extension (TrivialLeftBrace I) H}
    {bd : H → I → I} {yl : I → H → I} :
    E.InducesActions bd yl ↔
      ∃ s : H → E.carrier, (∀ h, E.π (s h) = h) ∧ s 0 = 0 ∧
        (∀ h y, E.ι (TrivialLeftBrace.ofAdd (bd h y)) =
          sigma (s h) (E.ι (TrivialLeftBrace.ofAdd y))) ∧
        (∀ y h, E.ι (TrivialLeftBrace.ofAdd (yl y h)) =
          sigma (E.ι (TrivialLeftBrace.ofAdd y)) (s h) - s h) := by
  refine ⟨fun hInd ↦ ?_, fun ⟨s, hsπ, _, hbd, hyl⟩ ↦ inducesActions_of_section s hsπ hbd hyl⟩
  rcases E.exists_normalized_section with ⟨s, hsπ, hs0⟩
  rcases hInd s hsπ hs0 with ⟨hbd, hyl⟩; exact ⟨s, hsπ, hs0, hbd, hyl⟩

/-- Every action pair induced by an extension of $H$ by `TrivialLeftBrace` $I$ is admissible. -/
theorem InducesActions.isExtensionAction {E : Extension (TrivialLeftBrace I) H}
    {bd : H → I → I} {yl : I → H → I} (hInd : E.InducesActions bd yl) :
    IsExtensionAction H I bd yl := by
  rcases E.exists_normalized_section with ⟨s, hsπ, hs0⟩; rcases hInd s hsπ hs0 with ⟨hbd0, hyl0⟩
  let ι₀ : I → E.carrier := fun x ↦ E.ι (TrivialLeftBrace.ofAdd x)
  have hbd : ∀ h y, ι₀ (bd h y) = sigma (s h) (ι₀ y) := hbd0
  have hyl : ∀ y h, ι₀ (yl y h) = sigma (ι₀ y) (s h) - s h := hyl0
  have hyl_s : ∀ w k, sigma (ι₀ w) (s k) = s k + ι₀ (yl w k) := fun w k ↦ by
    rw [hyl w k, add_sub_cancel]
  have hι_add : ∀ x y, ι₀ (x + y) = ι₀ x + ι₀ y := fun _ _ ↦ map_add E.ι _ _
  have hι_inj : ∀ {x y}, ι₀ x = ι₀ y → x = y := fun h ↦
    congrArg TrivialLeftBrace.toAdd (E.injective_ι h)
  have hsame : ∀ {b₁ b₂}, E.π b₁ = E.π b₂ → ∃ u, b₁ = b₂ + E.ι u := fun {b₁ b₂} hπ ↦ by
    rcases (E.range_ι_eq_ker_π (b₁ - b₂)).mp (by rw [map_sub, hπ, sub_self]) with ⟨u, hu⟩
    exact ⟨u, by rw [hu, add_sub_cancel]⟩
  rw [isExtensionAction_iff]
  refine ⟨fun y z h ↦ hι_inj ?_, fun y h l ↦ hι_inj ?_,
    ⟨fun l h y ↦ hι_inj ?_, fun h y z ↦ hι_inj ?_, fun y ↦ hι_inj ?_⟩, fun h l y ↦ hι_inj ?_⟩
  · rw [hyl, hι_add, sigma_add_left, sigma_ι_ι, hyl_s y, sigma_add_right, sigma_ι_ι, hyl_s z,
      hι_add]; abel
  · rcases hsame (by rw [map_add, hsπ, hsπ, hsπ] : E.π (s (h + l)) = E.π (s h + s l)) with ⟨u, hu⟩
    rw [hyl, hu, sigma_add_ι_right, sigma_add_right, hι_add, hyl y h, hyl y l]; abel
  · rcases hsame (by rw [map_mul, hsπ, hsπ, hsπ] : E.π (s (l * h)) = E.π (s l * s h)) with ⟨u, hu⟩
    rw [hbd, hu, sigma_add_ι_left, sigma_mul, ← hbd l y, ← hbd h (bd l y)]
  · rw [hbd, hι_add, sigma_add_right, ← hbd h y, ← hbd h z, hι_add]
  · rw [hbd, hs0, sigma_zero_left]
  · rcases hsame (by rw [hom_map_sigma E.π, hsπ, hsπ, hsπ] :
      E.π (sigma (s h) (s l)) = E.π (s (sigma h l))) with ⟨u, hu⟩
    have hway1 : ∀ w, sigma (s h + ι₀ w) (s l) = sigma (s h) (s l) + ι₀ (yl (bd h w) (sigma h l)) :=
      fun w ↦ by rw [sigma_add_left, ← hbd h w, hu, sigma_add_right, sigma_ι_ι,
        hyl (bd h w) (sigma h l)]; abel
    have hway2 : sigma (ι₀ y + s h) (s l) =
        sigma (s h) (s l) + ι₀ (bd h (yl y l) + yl (bd h (yl y h)) (sigma h l)) := by
      rw [sigma_add_left, hyl_s y h, hyl_s y l, sigma_add_right, hway1 (yl y h),
        sigma_add_ι_left, ← hbd h (yl y l), hι_add]; abel
    exact add_left_cancel ((hway1 y).symm.trans ((by rw [add_comm] :
      sigma (s h + ι₀ y) (s l) = sigma (ι₀ y + s h) (s l)).trans hway2))

/-- Equivalent extensions of $H$ by `TrivialLeftBrace` $I$ induce the same action pairs. -/
theorem Equiv.inducesActions_iff {E₁ E₂ : Extension (TrivialLeftBrace I) H}
    {bd : H → I → I} {yl : I → H → I} (h : E₁.Equiv E₂) :
    E₁.InducesActions bd yl ↔ E₂.InducesActions bd yl := by
  have hmp : ∀ {A B : Extension (TrivialLeftBrace I) H},
      A.Equiv B → A.InducesActions bd yl → B.InducesActions bd yl := by
    rintro A B ⟨φ, hι, hπ⟩ hInd; rcases A.exists_normalized_section with ⟨s, hsπ, hs0⟩
    rcases hInd s hsπ hs0 with ⟨hbd, hyl⟩
    have hι' : ∀ y, φ (A.ι y) = B.ι y := DFunLike.congr_fun hι
    have hπ' : ∀ b, B.π (φ b) = A.π b := DFunLike.congr_fun hπ
    exact inducesActions_of_section (fun h ↦ φ (s h)) (fun h ↦ by rw [hπ', hsπ])
      (fun h y ↦ by rw [← hι', hbd, hom_map_sigma φ, hι'])
      (fun y h ↦ by rw [← hι', hyl, map_sub, hom_map_sigma φ, hι'])
  exact ⟨hmp h, hmp (equiv_equivalence.symm h)⟩

/-- **Socle criterion**: $\Yleft = 0$ iff $\mathrm{range}(E.\iota) \subseteq \mathrm{socle}(E)$. -/
theorem InducesActions.yl_eq_zero_iff_mem_socle {E : Extension (TrivialLeftBrace I) H}
    {bd : H → I → I} {yl : I → H → I} (hInd : E.InducesActions bd yl) :
    yl = 0 ↔ ∀ y : TrivialLeftBrace I, E.ι y ∈ socle E.carrier := by
  rcases E.exists_normalized_section with ⟨s, hsπ, hs0⟩; rcases hInd s hsπ hs0 with ⟨_, hyl⟩
  refine ⟨fun h0 y ↦ mem_socle_iff_sigma_apply.mpr fun b ↦ ?_,
    fun hsoc ↦ funext fun y ↦ funext fun h ↦ ?_⟩
  · rcases (E.range_ι_eq_ker_π (b - s (E.π b))).mp (by rw [map_sub, hsπ, sub_self]) with ⟨z, hz⟩
    have hylb := hyl y.toAdd (E.π b); rw [congrFun (congrFun h0 y.toAdd) (E.π b)] at hylb
    have hfix : sigma (E.ι y) (s (E.π b)) = s (E.π b) :=
      sub_eq_zero.mp ((map_zero E.ι).symm.trans hylb).symm
    rw [show b = s (E.π b) + E.ι z by rw [hz, add_sub_cancel], sigma_add_right, hfix, sigma_ι_ι]
  · have h1 := (mem_socle_iff_sigma_apply.mp (hsoc (TrivialLeftBrace.ofAdd y))) (s h)
    have h2 := hyl y h; rw [h1, sub_self] at h2
    exact congrArg TrivialLeftBrace.toAdd (E.injective_ι (h2.trans (map_zero E.ι).symm))

end TrivialIdeal

end Extension

/-- Setoid of extensions inducing $(\blackdiamond, \Yleft)$ modulo `LeftBrace.Extension.Equiv`. -/
def extWithActionsSetoid (H I : Type u) [LeftBrace H] [AddCommGroup I]
    (bd : H → I → I) (yl : I → H → I) :
    Setoid {E : Extension (TrivialLeftBrace I) H // E.InducesActions bd yl} :=
  ⟨fun E₁ E₂ ↦ E₁.val.Equiv E₂.val, ⟨fun E ↦ Extension.equiv_equivalence.refl E.val,
    fun h ↦ Extension.equiv_equivalence.symm h,
    fun h₁ h₂ ↦ Extension.equiv_equivalence.trans h₁ h₂⟩⟩

/-- The set $\mathrm{Ext}_{\blackdiamond, \Yleft}(H; I)$ of equivalence classes of extensions of
$H$ by `TrivialLeftBrace` $I$ inducing $(\blackdiamond, \Yleft)$. -/
def ExtWithActions (H I : Type u) [LeftBrace H] [AddCommGroup I]
    (bd : H → I → I) (yl : I → H → I) : Type (u + 1) :=
  _root_.Quotient (extWithActionsSetoid H I bd yl)

theorem extWithActions_def (H I : Type u) [LeftBrace H] [AddCommGroup I]
    (bd : H → I → I) (yl : I → H → I) :
    ExtWithActions H I bd yl = _root_.Quotient (extWithActionsSetoid H I bd yl) := rfl

namespace ExtWithActions

variable {H I : Type u} [LeftBrace H] [AddCommGroup I] {bd : H → I → I} {yl : I → H → I}

/-- Canonical quotient map into `LeftBrace.ExtWithActions`. -/
def mk (E : Extension (TrivialLeftBrace I) H) (hInd : E.InducesActions bd yl) :
    ExtWithActions H I bd yl := _root_.Quotient.mk (extWithActionsSetoid H I bd yl) ⟨E, hInd⟩

theorem mk_def (E : Extension (TrivialLeftBrace I) H) (hInd : E.InducesActions bd yl) :
    ExtWithActions.mk E hInd = _root_.Quotient.mk (extWithActionsSetoid H I bd yl) ⟨E, hInd⟩ := rfl

@[simp, grind =]
theorem mk_eq_mk_iff {E₁ E₂ : Extension (TrivialLeftBrace I) H}
    {h₁ : E₁.InducesActions bd yl} {h₂ : E₂.InducesActions bd yl} :
    ExtWithActions.mk E₁ h₁ = ExtWithActions.mk E₂ h₂ ↔ E₁.Equiv E₂ :=
  _root_.Quotient.eq (r := extWithActionsSetoid H I bd yl)

/-- Induction principle for `LeftBrace.ExtWithActions`. -/
theorem ind {motive : ExtWithActions H I bd yl → Prop}
    (h : ∀ (E : Extension (TrivialLeftBrace I) H) (hInd : E.InducesActions bd yl),
      motive (ExtWithActions.mk E hInd)) (q : ExtWithActions H I bd yl) : motive q :=
  _root_.Quotient.ind (fun ⟨E, hInd⟩ ↦ h E hInd) q

end ExtWithActions

end Extensions

section CrossedProducts

/-- Predicate that $(\beta, f)$ satisfies the crossed-product cocycle equations for a left brace
$H$, additive commutative group $I$, and action maps $(\blackdiamond, \Yleft)$. -/
def IsCrossedProdCocycle {H I : Type*} [LeftBrace H] [AddCommGroup I]
    (bd : H → I → I) (yl : I → H → I) (β f : H → H → I) : Prop :=
  (∀ h l m, β h l + β (h + l) m = β l m + β h (l + m)) ∧
  ((∀ h, β h 0 = 0) ∧ (∀ h, β 0 h = 0)) ∧ (∀ h l, β h l = β l h) ∧
  (∀ h l m, bd h (β l m) + f h (l + m) = f h l + f h m + β (sigma h l) (sigma h m)) ∧
  (∀ h l m, f (h + l) m + yl (bd (h + l) (β h l)) (sigma (h + l) m) =
    bd (sigma h l) (f h m) + f (sigma h l) (sigma h m) +
      yl (bd (sigma h l) (f h l)) (sigma (sigma h l) (sigma h m)))

theorem isCrossedProdCocycle_def {H I : Type*} [LeftBrace H] [AddCommGroup I]
    (bd : H → I → I) (yl : I → H → I) (β f : H → H → I) :
    IsCrossedProdCocycle bd yl β f =
      ((∀ h l m, β h l + β (h + l) m = β l m + β h (l + m)) ∧
      ((∀ h, β h 0 = 0) ∧ (∀ h, β 0 h = 0)) ∧ (∀ h l, β h l = β l h) ∧
      (∀ h l m, bd h (β l m) + f h (l + m) = f h l + f h m + β (sigma h l) (sigma h m)) ∧
      (∀ h l m, f (h + l) m + yl (bd (h + l) (β h l)) (sigma (h + l) m) =
        bd (sigma h l) (f h m) + f (sigma h l) (sigma h m) +
          yl (bd (sigma h l) (f h l)) (sigma (sigma h l) (sigma h m)))) := rfl

@[simp, grind =]
theorem isCrossedProdCocycle_iff {H I : Type*} [LeftBrace H] [AddCommGroup I]
    (bd : H → I → I) (yl : I → H → I) (β f : H → H → I) :
    IsCrossedProdCocycle bd yl β f ↔
      (∀ h l m, β h l + β (h + l) m = β l m + β h (l + m)) ∧
      ((∀ h, β h 0 = 0) ∧ (∀ h, β 0 h = 0)) ∧ (∀ h l, β h l = β l h) ∧
      (∀ h l m, bd h (β l m) + f h (l + m) = f h l + f h m + β (sigma h l) (sigma h m)) ∧
      (∀ h l m, f (h + l) m + yl (bd (h + l) (β h l)) (sigma (h + l) m) =
        bd (sigma h l) (f h m) + f (sigma h l) (sigma h m) +
          yl (bd (sigma h l) (f h l)) (sigma (sigma h l) (sigma h m))) := Iff.rfl

namespace IsCrossedProdCocycle

variable {H I : Type*} [LeftBrace H] [AddCommGroup I]
  {bd : H → I → I} {yl : I → H → I} {β f : H → H → I}
variable (hCoc : IsCrossedProdCocycle bd yl β f)
include hCoc

theorem beta_assoc (h l m : H) : β h l + β (h + l) m = β l m + β h (l + m) := hCoc.1 h l m

theorem beta_zero_right (h : H) : β h 0 = 0 := hCoc.2.1.1 h

theorem beta_zero_left (h : H) : β 0 h = 0 := hCoc.2.1.2 h

theorem beta_comm (h l : H) : β h l = β l h := hCoc.2.2.1 h l

theorem eq_add (h l m : H) :
    bd h (β l m) + f h (l + m) = f h l + f h m + β (sigma h l) (sigma h m) := hCoc.2.2.2.1 h l m

theorem eq_sigma (h l m : H) :
    f (h + l) m + yl (bd (h + l) (β h l)) (sigma (h + l) m) =
      bd (sigma h l) (f h m) + f (sigma h l) (sigma h m) +
        yl (bd (sigma h l) (f h l)) (sigma (sigma h l) (sigma h m)) := hCoc.2.2.2.2 h l m

/-- Automatic right normalization $f(h, 0) = 0$ for any crossed-product cocycle. -/
theorem f_zero_right (hAct : IsExtensionAction H I bd yl) (h : H) : f h 0 = 0 := by
  have heq := hCoc.eq_add h 0 0
  rw [hCoc.beta_zero_left 0, hAct.bd_zero_right, zero_add, add_zero, sigma_zero_right,
    hCoc.beta_zero_left 0, add_zero] at heq
  exact (add_right_inj (f h 0)).mp (by simpa using heq.symm)

/-- Automatic left normalization $f(0, h) = 0$ for any crossed-product cocycle. -/
theorem f_zero_left (hAct : IsExtensionAction H I bd yl) (h : H) : f 0 h = 0 := by
  have heq := hCoc.eq_sigma 0 0 h
  rw [add_zero, hCoc.beta_zero_left 0, hAct.bd_zero_right, hAct.yl_zero_left, add_zero,
    sigma_zero_left, sigma_zero_left, hAct.bd_zero_left, hCoc.f_zero_right hAct 0,
    hAct.bd_zero_right, hAct.yl_zero_left, add_zero] at heq
  exact (add_right_inj (f 0 h)).mp (by simpa using heq.symm)

end IsCrossedProdCocycle

/-- Underlying product carrier $I \times H$ for $I \times_{\beta, f}^{\blackdiamond, \Yleft} H$. -/
@[ext]
structure CrossedProd {H I : Type*} (bd : H → I → I) (yl : I → H → I) (β f : H → H → I) where
  /-- First coordinate in $I$. -/
  fst : I
  /-- Second coordinate in $H$. -/
  snd : H

namespace CrossedProd

section Operations

variable {H I : Type*} [LeftBrace H] [AddCommGroup I]
  {bd : H → I → I} {yl : I → H → I} {β f : H → H → I}

/-- Crossed-product addition $(y, h) + (z, l) = (y + z + \beta(h, l), h + l)$. -/
def addOp (a b : CrossedProd bd yl β f) : CrossedProd bd yl β f :=
  ⟨a.fst + b.fst + β a.snd b.snd, a.snd + b.snd⟩

theorem addOp_def (a b : CrossedProd bd yl β f) :
    addOp a b = ⟨a.fst + b.fst + β a.snd b.snd, a.snd + b.snd⟩ := rfl

@[simp, grind =]
theorem addOp_fst (a b : CrossedProd bd yl β f) :
    (addOp a b).fst = a.fst + b.fst + β a.snd b.snd := rfl

@[simp, grind =]
theorem addOp_snd (a b : CrossedProd bd yl β f) : (addOp a b).snd = a.snd + b.snd := rfl

/-- Crossed-product cycle operation
$(y, h) \cdot (z, l) = (h \blackdiamond z + f(h, l) + (h \blackdiamond y) \Yleft \sigma_h(l),
\sigma_h(l))$. -/
def sigmaOp (a b : CrossedProd bd yl β f) : CrossedProd bd yl β f :=
  ⟨bd a.snd b.fst + f a.snd b.snd + yl (bd a.snd a.fst) (sigma a.snd b.snd), sigma a.snd b.snd⟩

theorem sigmaOp_def (a b : CrossedProd bd yl β f) :
    sigmaOp a b = ⟨bd a.snd b.fst + f a.snd b.snd + yl (bd a.snd a.fst) (sigma a.snd b.snd),
      sigma a.snd b.snd⟩ := rfl

@[simp, grind =]
theorem sigmaOp_fst (a b : CrossedProd bd yl β f) :
    (sigmaOp a b).fst =
      bd a.snd b.fst + f a.snd b.snd + yl (bd a.snd a.fst) (sigma a.snd b.snd) := rfl

@[simp, grind =]
theorem sigmaOp_snd (a b : CrossedProd bd yl β f) : (sigmaOp a b).snd = sigma a.snd b.snd := rfl

/-- Additive commutative group structure on `LeftBrace.CrossedProd` induced by a normalized
symmetric abelian $2$-cocycle $\beta$. -/
@[instance_reducible]
def addCommGroup (hassoc : ∀ h l m, β h l + β (h + l) m = β l m + β h (l + m))
    (h0r : ∀ h, β h 0 = 0) (h0l : ∀ h, β 0 h = 0) (hcomm : ∀ h l, β h l = β l h) :
    AddCommGroup (CrossedProd bd yl β f) :=
  let negOp : CrossedProd bd yl β f → CrossedProd bd yl β f :=
    fun a ↦ ⟨-a.fst - β a.snd (-a.snd), -a.snd⟩
  { zero := ⟨0, 0⟩, add := addOp, neg := negOp, sub := fun a b ↦ addOp a (negOp b),
    nsmul := @nsmulRec _ ⟨⟨0, 0⟩⟩ ⟨addOp⟩,
    zsmul := @zsmulRec _ ⟨⟨0, 0⟩⟩ ⟨addOp⟩ ⟨negOp⟩ (@nsmulRec _ ⟨⟨0, 0⟩⟩ ⟨addOp⟩),
    add_assoc := fun a b c ↦ CrossedProd.ext (by
      change a.fst + b.fst + β a.snd b.snd + c.fst + β (a.snd + b.snd) c.snd =
        a.fst + (b.fst + c.fst + β b.snd c.snd) + β a.snd (b.snd + c.snd)
      calc _ = a.fst + b.fst + c.fst + (β a.snd b.snd + β (a.snd + b.snd) c.snd) := by abel
        _ = a.fst + b.fst + c.fst + (β b.snd c.snd + β a.snd (b.snd + c.snd)) := by rw [hassoc]
        _ = _ := by abel) (add_assoc a.snd b.snd c.snd),
    zero_add := fun a ↦ CrossedProd.ext
      (by change 0 + a.fst + β 0 a.snd = a.fst; rw [h0l, zero_add, add_zero]) (zero_add a.snd),
    add_zero := fun a ↦ CrossedProd.ext
      (by change a.fst + 0 + β a.snd 0 = a.fst; rw [h0r, add_zero, add_zero]) (add_zero a.snd),
    sub_eq_add_neg := fun _ _ ↦ rfl, nsmul_zero := fun _ ↦ rfl, nsmul_succ := fun _ _ ↦ rfl,
    zsmul_zero' := fun _ ↦ rfl, zsmul_succ' := fun _ _ ↦ rfl, zsmul_neg' := fun _ _ ↦ rfl,
    neg_add_cancel := fun a ↦ CrossedProd.ext (by
      change -a.fst - β a.snd (-a.snd) + a.fst + β (-a.snd) a.snd = 0
      rw [hcomm (-a.snd) a.snd]; abel) (neg_add_cancel a.snd),
    add_comm := fun a b ↦ CrossedProd.ext (by
      change a.fst + b.fst + β a.snd b.snd = b.fst + a.fst + β b.snd a.snd
      rw [hcomm a.snd b.snd]; abel) (add_comm a.snd b.snd) }

/-- Left cycle translation on `LeftBrace.CrossedProd` packaged as an explicit permutation. -/
def sigmaPerm (hAct : IsExtensionAction H I bd yl) (a : CrossedProd bd yl β f) :
    Equiv.Perm (CrossedProd bd yl β f) :=
  ⟨sigmaOp a, fun b ↦
      ⟨bd a.snd⁻¹ (b.fst - f a.snd (lambda a.snd b.snd) - yl (bd a.snd a.fst) b.snd),
        lambda a.snd b.snd⟩,
    fun b ↦ CrossedProd.ext (by
      dsimp only; rw [sigmaOp_fst, sigmaOp_snd, lambda_sigma]
      have h : bd a.snd b.fst + f a.snd b.snd + yl (bd a.snd a.fst) (sigma a.snd b.snd) -
          f a.snd b.snd - yl (bd a.snd a.fst) (sigma a.snd b.snd) = bd a.snd b.fst := by abel
      rw [h, hAct.bd_inv_apply]) (lambda_sigma a.snd b.snd),
    fun b ↦ CrossedProd.ext (by
      simp only [sigmaOp_fst, sigma_lambda, hAct.bd_apply_inv]; abel) (sigma_lambda a.snd b.snd)⟩

/-- The crossed-product left brace structure on `LeftBrace.CrossedProd` associated to `hAct` and
`hCoc`. -/
@[instance_reducible]
def leftBrace (hAct : IsExtensionAction H I bd yl) (hCoc : IsCrossedProdCocycle bd yl β f) :
    LeftBrace (CrossedProd bd yl β f) :=
  @ofLinearCycleSet (CrossedProd bd yl β f)
    (addCommGroup hCoc.beta_assoc hCoc.beta_zero_right hCoc.beta_zero_left hCoc.beta_comm)
    (sigmaPerm hAct)
    (fun a b c ↦ CrossedProd.ext (by
      change (sigmaOp a (addOp b c)).fst = (addOp (sigmaOp a b) (sigmaOp a c)).fst
      simp only [sigmaOp_fst, sigmaOp_snd, addOp_fst, addOp_snd]
      rw [hAct.bd_add, hAct.bd_add, sigma_add_right, hAct.yl_add_right]
      let sb := sigma a.snd b.snd; let sc := sigma a.snd c.snd
      calc _ = bd a.snd b.fst + bd a.snd c.fst +
            (bd a.snd (β b.snd c.snd) + f a.snd (b.snd + c.snd)) +
            yl (bd a.snd a.fst) sb + yl (bd a.snd a.fst) sc := by abel
        _ = bd a.snd b.fst + bd a.snd c.fst + (f a.snd b.snd + f a.snd c.snd + β sb sc) +
            yl (bd a.snd a.fst) sb + yl (bd a.snd a.fst) sc := by rw [hCoc.eq_add]
        _ = _ := by abel) (sigma_add_right a.snd b.snd c.snd))
    (fun a b c ↦ CrossedProd.ext (by
      change (sigmaOp (addOp a b) c).fst = (sigmaOp (sigmaOp a b) (sigmaOp a c)).fst
      simp only [sigmaOp_fst, sigmaOp_snd, addOp_fst, addOp_snd]
      rw [hAct.bd_add, hAct.bd_add, hAct.yl_add_left, hAct.yl_add_left,
        hAct.bd_add, hAct.bd_add, hAct.bd_add, hAct.bd_add, hAct.yl_add_left, hAct.yl_add_left]
      let sb := sigma a.snd b.snd; let sc := sigma a.snd c.snd
      have hsig : sigma (a.snd + b.snd) c.snd = sigma sb sc := sigma_add_left a.snd b.snd c.snd
      have hyl_a : yl (bd (a.snd + b.snd) a.fst) (sigma (a.snd + b.snd) c.snd) =
          bd sb (yl (bd a.snd a.fst) sc) + yl (bd sb (yl (bd a.snd a.fst) sb)) (sigma sb sc) := by
        rw [hAct.bd_add_left a.snd b.snd a.fst, hsig]
        exact hAct.yl_bd_sigma sb sc (bd a.snd a.fst)
      calc _ = bd (a.snd + b.snd) c.fst + (f (a.snd + b.snd) c.snd +
            yl (bd (a.snd + b.snd) (β a.snd b.snd)) (sigma (a.snd + b.snd) c.snd)) +
            yl (bd (a.snd + b.snd) a.fst) (sigma (a.snd + b.snd) c.snd) +
            yl (bd (a.snd + b.snd) b.fst) (sigma (a.snd + b.snd) c.snd) := by abel
        _ = bd sb (bd a.snd c.fst) +
            (bd sb (f a.snd c.snd) + f sb sc + yl (bd sb (f a.snd b.snd)) (sigma sb sc)) +
            (bd sb (yl (bd a.snd a.fst) sc) + yl (bd sb (yl (bd a.snd a.fst) sb)) (sigma sb sc)) +
            yl (bd sb (bd a.snd b.fst)) (sigma sb sc) := by
            rw [hAct.bd_add_left a.snd b.snd c.fst, hCoc.eq_sigma a.snd b.snd c.snd, hyl_a,
              hAct.bd_add_left a.snd b.snd b.fst, hsig]
        _ = _ := by abel) (sigma_add_left a.snd b.snd c.snd))

/-- The canonical cycle operation of `LeftBrace.CrossedProd.leftBrace` equals `sigmaOp`. -/
theorem leftBrace_sigma_apply (hAct : IsExtensionAction H I bd yl)
    (hCoc : IsCrossedProdCocycle bd yl β f) (a b : CrossedProd bd yl β f) :
    @sigma (CrossedProd bd yl β f)
      (@instCycleSet (CrossedProd bd yl β f) (leftBrace hAct hCoc)) a b = sigmaOp a b :=
  @ofLinearCycleSet_sigma_apply (CrossedProd bd yl β f)
    (addCommGroup hCoc.beta_assoc hCoc.beta_zero_right hCoc.beta_zero_left hCoc.beta_comm)
    (sigmaPerm hAct) _ _ a b

end Operations

section ExtensionConstruction

universe u

variable {H I : Type u} [LeftBrace H] [AddCommGroup I]
  {bd : H → I → I} {yl : I → H → I} {β f : H → H → I}

/-- The crossed-product extension of $H$ by `TrivialLeftBrace` $I$ with carrier
`LeftBrace.CrossedProd` $\blackdiamond$ $\Yleft$ $\beta$ $f$. -/
def toExtension (hAct : IsExtensionAction H I bd yl)
    (hCoc : IsCrossedProdCocycle bd yl β f) : Extension (TrivialLeftBrace I) H :=
  let _ := leftBrace hAct hCoc
  { carrier := CrossedProd bd yl β f, leftBrace := leftBrace hAct hCoc
    ι := LeftBraceHom.ofAddSigma (fun y ↦ ⟨y.toAdd, 0⟩)
      (fun y z ↦ CrossedProd.ext (by
        change y.toAdd + z.toAdd = y.toAdd + z.toAdd + β 0 0; rw [hCoc.beta_zero_left, add_zero])
        (add_zero 0).symm)
      (fun y z ↦ by
        rw [(isTrivial_iff_forall_sigma_eq (TrivialLeftBrace I)).mp TrivialLeftBrace.isTrivial,
          leftBrace_sigma_apply hAct hCoc]
        refine CrossedProd.ext ?_ (sigma_zero_left 0).symm
        rw [sigmaOp_fst, hAct.bd_zero_left, hCoc.f_zero_left hAct 0, sigma_zero_left,
          hAct.yl_zero_right, add_zero, add_zero])
    π := LeftBraceHom.ofAddSigma (fun a ↦ a.snd) (fun _ _ ↦ rfl)
      (fun a b ↦ by rw [leftBrace_sigma_apply hAct hCoc, sigmaOp_snd])
    injective_ι := fun y z h ↦ TrivialLeftBrace.ext (congrArg CrossedProd.fst h)
    surjective_π := fun h ↦ ⟨⟨0, h⟩, rfl⟩
    range_ι_eq_ker_π := fun ⟨y, h⟩ ↦
      ⟨fun hh ↦ ⟨TrivialLeftBrace.ofAdd y, CrossedProd.ext rfl hh.symm⟩,
        fun hmem ↦ by rcases hmem with ⟨z, hz⟩; exact (congrArg CrossedProd.snd hz).symm⟩ }

@[grind =]
theorem toExtension_carrier (hAct : IsExtensionAction H I bd yl)
    (hCoc : IsCrossedProdCocycle bd yl β f) :
    (toExtension hAct hCoc).carrier = CrossedProd bd yl β f := rfl

@[simp, grind =]
theorem toExtension_ι_apply (hAct : IsExtensionAction H I bd yl)
    (hCoc : IsCrossedProdCocycle bd yl β f) (y : TrivialLeftBrace I) :
    (toExtension hAct hCoc).ι y = (⟨y.toAdd, 0⟩ : CrossedProd bd yl β f) := rfl

@[simp, grind =]
theorem toExtension_π_apply (hAct : IsExtensionAction H I bd yl)
    (hCoc : IsCrossedProdCocycle bd yl β f) (a : CrossedProd bd yl β f) :
    (toExtension hAct hCoc).π a = a.snd := rfl

theorem toExtension_sigma (hAct : IsExtensionAction H I bd yl)
    (hCoc : IsCrossedProdCocycle bd yl β f) (a b : (toExtension hAct hCoc).carrier) :
    sigma a b = sigmaOp a b := leftBrace_sigma_apply hAct hCoc a b

/-- The crossed-product extension `toExtension` induces $(\blackdiamond, \Yleft)$. -/
theorem toExtension_inducesActions (hAct : IsExtensionAction H I bd yl)
    (hCoc : IsCrossedProdCocycle bd yl β f) : (toExtension hAct hCoc).InducesActions bd yl := by
  let _ := leftBrace hAct hCoc
  refine Extension.inducesActions_of_section (E := toExtension hAct hCoc)
    (fun h ↦ (⟨0, h⟩ : CrossedProd bd yl β f)) (fun _ ↦ rfl) (fun h y ↦ ?_) (fun y h ↦ ?_)
  · change (⟨bd h y, 0⟩ : CrossedProd bd yl β f) =
      @sigma _ (@instCycleSet _ (leftBrace hAct hCoc)) ⟨0, h⟩ ⟨y, 0⟩
    rw [leftBrace_sigma_apply hAct hCoc]; refine CrossedProd.ext ?_ (sigma_zero_right h).symm
    rw [sigmaOp_fst, hCoc.f_zero_right hAct h, hAct.bd_zero_right, hAct.yl_zero_left, add_zero,
      add_zero]
  · apply eq_sub_of_add_eq
    change addOp (⟨yl y h, 0⟩ : CrossedProd bd yl β f) ⟨0, h⟩ =
      @sigma _ (@instCycleSet _ (leftBrace hAct hCoc)) ⟨y, 0⟩ ⟨0, h⟩
    rw [leftBrace_sigma_apply hAct hCoc]
    refine CrossedProd.ext ?_ (by rw [addOp_snd, sigmaOp_snd, zero_add, sigma_zero_left])
    rw [addOp_fst, sigmaOp_fst, hCoc.beta_zero_left, hAct.bd_zero_right, hCoc.f_zero_left hAct h,
      hAct.bd_zero_left, sigma_zero_left, add_zero, add_zero, zero_add, zero_add]

/-- Converse characterization: an ambient `LeftBrace` on `CrossedProd` with neutral $(0, 0)$,
addition `addOp`, cycle operation `sigmaOp`, and pointed actions $h \blackdiamond 0 = 0$,
$0 \Yleft h = 0$ forces `LeftBrace.IsExtensionAction` and `LeftBrace.IsCrossedProdCocycle`. -/
theorem isExtensionAction_and_isCrossedProdCocycle
    (inst : LeftBrace (CrossedProd bd yl β f)) (hzero : (0 : CrossedProd bd yl β f) = ⟨0, 0⟩)
    (hadd : ∀ a b : CrossedProd bd yl β f, a + b = addOp a b)
    (hsigma : ∀ a b : CrossedProd bd yl β f, sigma a b = sigmaOp a b)
    (hbd0 : ∀ h : H, bd h 0 = 0) (hyl0 : ∀ h : H, yl 0 h = 0) :
    IsExtensionAction H I bd yl ∧ IsCrossedProdCocycle bd yl β f := by
  have hβ0l : ∀ h, β 0 h = 0 := fun h ↦ by
    simpa [hzero, hadd, addOp_fst] using congrArg CrossedProd.fst
      (zero_add (⟨0, h⟩ : CrossedProd bd yl β f))
  have hβ0r : ∀ h, β h 0 = 0 := fun h ↦ by
    simpa [hzero, hadd, addOp_fst] using congrArg CrossedProd.fst
      (add_zero (⟨0, h⟩ : CrossedProd bd yl β f))
  have hβcomm : ∀ h l, β h l = β l h := fun h l ↦ by
    simpa [hadd, addOp_fst] using congrArg CrossedProd.fst
      (add_comm (⟨0, h⟩ : CrossedProd bd yl β f) ⟨0, l⟩)
  have hβassoc : ∀ h l m, β h l + β (h + l) m = β l m + β h (l + m) := fun h l m ↦ by
    simpa [hadd, addOp_fst, addOp_snd] using congrArg CrossedProd.fst
      (add_assoc (⟨0, h⟩ : CrossedProd bd yl β f) ⟨0, l⟩ ⟨0, m⟩)
  have hf0r : ∀ h, f h 0 = 0 := fun h ↦ by
    simpa [hzero, hsigma, sigmaOp_fst, hbd0, hyl0] using congrArg CrossedProd.fst
      (sigma_zero_right (⟨0, h⟩ : CrossedProd bd yl β f))
  have hf0l : ∀ h, f 0 h = 0 := fun h ↦ by
    simpa [hzero, hsigma, sigmaOp_fst, hbd0, hyl0] using congrArg CrossedProd.fst
      (sigma_zero_left (⟨0, h⟩ : CrossedProd bd yl β f))
  have hbd0l : ∀ y, bd 0 y = y := fun y ↦ by
    simpa [hzero, hsigma, sigmaOp_fst, hf0l, hbd0, hyl0] using congrArg CrossedProd.fst
      (sigma_zero_left (⟨y, 0⟩ : CrossedProd bd yl β f))
  have hyl0r : ∀ y, yl y 0 = 0 := fun y ↦ by
    simpa [hzero, hsigma, sigmaOp_fst, hbd0, hf0l, hbd0l, sigma_zero_left] using
      congrArg CrossedProd.fst (sigma_zero_right (⟨y, 0⟩ : CrossedProd bd yl β f))
  let E : Extension (TrivialLeftBrace I) H :=
    { carrier := CrossedProd bd yl β f, leftBrace := inst
      ι := LeftBraceHom.ofAddSigma (fun y ↦ ⟨y.toAdd, 0⟩)
        (fun y z ↦ by
          rw [hadd]; exact CrossedProd.ext (by simp only [addOp_fst, hβ0l, add_zero]; rfl)
            (add_zero 0).symm)
        (fun y z ↦ by
          rw [(isTrivial_iff_forall_sigma_eq (TrivialLeftBrace I)).mp TrivialLeftBrace.isTrivial,
            hsigma]; refine CrossedProd.ext ?_ (sigma_zero_left 0).symm
          rw [sigmaOp_fst, hbd0l, hf0l, hbd0l, sigma_zero_left, hyl0r, add_zero, add_zero])
      π := LeftBraceHom.ofAddSigma (fun a ↦ a.snd)
        (fun a b ↦ by rw [hadd, addOp_snd]) (fun a b ↦ by rw [hsigma, sigmaOp_snd])
      injective_ι := fun y z h ↦ TrivialLeftBrace.ext (congrArg CrossedProd.fst h)
      surjective_π := fun h ↦ ⟨⟨0, h⟩, rfl⟩
      range_ι_eq_ker_π := fun ⟨y, h⟩ ↦
        ⟨fun hh ↦ ⟨TrivialLeftBrace.ofAdd y, CrossedProd.ext rfl hh.symm⟩,
          fun hmem ↦ by rcases hmem with ⟨z, hz⟩; exact (congrArg CrossedProd.snd hz).symm⟩ }
  have hInd : E.InducesActions bd yl := Extension.inducesActions_of_section (E := E)
    (fun h ↦ (⟨0, h⟩ : CrossedProd bd yl β f)) (fun _ ↦ rfl)
    (fun h y ↦ by
      change (⟨bd h y, 0⟩ : CrossedProd bd yl β f) = sigma ⟨0, h⟩ ⟨y, 0⟩
      rw [hsigma]; refine CrossedProd.ext ?_ (sigma_zero_right h).symm
      rw [sigmaOp_fst, hf0r, hbd0, hyl0, add_zero, add_zero])
    (fun y h ↦ eq_sub_of_add_eq (by
      change (⟨yl y h, 0⟩ : CrossedProd bd yl β f) + ⟨0, h⟩ = sigma ⟨y, 0⟩ ⟨0, h⟩
      rw [hadd, hsigma]
      refine CrossedProd.ext ?_ (by rw [addOp_snd, sigmaOp_snd, zero_add, sigma_zero_left])
      rw [addOp_fst, sigmaOp_fst, hβ0l, hbd0, hf0l, hbd0l, sigma_zero_left, add_zero, add_zero,
        zero_add, zero_add]))
  refine ⟨hInd.isExtensionAction, ⟨hβassoc, ⟨hβ0r, hβ0l⟩, hβcomm, fun h l m ↦ ?_, fun h l m ↦ ?_⟩⟩
  · simpa [hadd, hsigma, addOp_fst, addOp_snd, sigmaOp_fst, sigmaOp_snd, hbd0, hyl0] using
      congrArg CrossedProd.fst (sigma_add_right (⟨0, h⟩ : CrossedProd bd yl β f) ⟨0, l⟩ ⟨0, m⟩)
  · simpa [hadd, hsigma, addOp_fst, addOp_snd, sigmaOp_fst, sigmaOp_snd, hbd0, hyl0] using
      congrArg CrossedProd.fst (sigma_add_left (⟨0, h⟩ : CrossedProd bd yl β f) ⟨0, l⟩ ⟨0, m⟩)

end ExtensionConstruction

end CrossedProd

section CrossedProdClassification

universe u

variable {H I : Type u} [LeftBrace H] [AddCommGroup I]

/-- Equivalence criterion for crossed-product extensions with the same admissible actions
$(\blackdiamond, \Yleft)$. -/
theorem crossedProd_equiv_iff {bd : H → I → I} {yl : I → H → I} {β f β' f' : H → H → I}
    (hAct : IsExtensionAction H I bd yl) (hCoc : IsCrossedProdCocycle bd yl β f)
    (hCoc' : IsCrossedProdCocycle bd yl β' f') :
    (CrossedProd.toExtension hAct hCoc).Equiv (CrossedProd.toExtension hAct hCoc') ↔
      ∃ φ : H → I, φ 0 = 0 ∧
        (∀ h l, φ h - φ (h + l) + φ l = β h l - β' h l) ∧
        (∀ h l, φ (sigma h l) + f h l = bd h (φ l) + f' h l + yl (bd h (φ h)) (sigma h l)) := by
  let E := CrossedProd.toExtension hAct hCoc; let E' := CrossedProd.toExtension hAct hCoc'
  have hsigE := CrossedProd.toExtension_sigma hAct hCoc
  have hsigE' := CrossedProd.toExtension_sigma hAct hCoc'
  constructor
  · rintro ⟨Φ, hι, hπ⟩
    let φ : H → I := fun h ↦ (Φ (⟨0, h⟩ : CrossedProd bd yl β f)).fst
    have hι' : ∀ y : I, Φ (⟨y, 0⟩ : E.carrier) = (⟨y, 0⟩ : E'.carrier) := fun y ↦
      DFunLike.congr_fun hι (TrivialLeftBrace.ofAdd y)
    have hπ' : ∀ a : E.carrier, (Φ a).snd = a.snd := DFunLike.congr_fun hπ
    have hΦ : ∀ (y : I) (h : H), Φ (⟨y, h⟩ : E.carrier) = (⟨y + φ h, h⟩ : E'.carrier) := by
      intro y h; let a₀ : E.carrier := (⟨y, 0⟩ : CrossedProd bd yl β f)
      let b₀ : E.carrier := (⟨0, h⟩ : CrossedProd bd yl β f)
      have hdec : (⟨y, h⟩ : E.carrier) = a₀ + b₀ := CrossedProd.ext
        (by change y = y + 0 + β 0 h; rw [hCoc.beta_zero_left, add_zero, add_zero])
        (zero_add h).symm
      rw [hdec, map_add, hι' y]
      exact CrossedProd.ext
        (by change y + φ h + β' 0 (Φ b₀).snd = y + φ h; rw [hCoc'.beta_zero_left, add_zero])
        (by change 0 + (Φ b₀).snd = h; rw [hπ' b₀, zero_add])
    refine ⟨φ, congrArg CrossedProd.fst (hι' 0), fun h l ↦ ?_, fun h l ↦ ?_⟩
    · let ah : E.carrier := (⟨0, h⟩ : CrossedProd bd yl β f)
      let al : E.carrier := (⟨0, l⟩ : CrossedProd bd yl β f)
      have hadd := congrArg CrossedProd.fst (map_add Φ ah al)
      have hs : ah + al = (⟨β h l, h + l⟩ : E.carrier) :=
        CrossedProd.ext (by change 0 + 0 + β h l = β h l; rw [zero_add, zero_add]) rfl
      rw [hs, hΦ, hΦ 0 h, hΦ 0 l] at hadd
      change β h l + φ (h + l) = (0 + φ h) + (0 + φ l) + β' h l at hadd
      rw [zero_add, zero_add] at hadd
      calc φ h - φ (h + l) + φ l = (φ h + φ l + β' h l) - φ (h + l) - β' h l := by abel
        _ = (β h l + φ (h + l)) - φ (h + l) - β' h l := by rw [← hadd]
        _ = β h l - β' h l := by abel
    · let ah : E.carrier := (⟨0, h⟩ : CrossedProd bd yl β f)
      let al : E.carrier := (⟨0, l⟩ : CrossedProd bd yl β f)
      have hsig := congrArg CrossedProd.fst (hom_map_sigma Φ ah al)
      have hs : sigma ah al = (⟨f h l, sigma h l⟩ : E.carrier) := by
        rw [hsigE]; exact CrossedProd.ext (by rw [CrossedProd.sigmaOp_fst, hAct.bd_zero_right,
          hAct.yl_zero_left, zero_add, add_zero]) rfl
      rw [hs, hsigE', hΦ, hΦ 0 h, hΦ 0 l, CrossedProd.sigmaOp_fst, zero_add, zero_add] at hsig
      rw [add_comm]; exact hsig
  · rintro ⟨φ, hφ0, hβ, hf⟩
    let Φ : LeftBraceHom E.carrier E'.carrier :=
      LeftBraceHom.ofAddSigma (fun a : E.carrier ↦ (⟨a.fst + φ a.snd, a.snd⟩ : E'.carrier))
        (fun a b ↦ CrossedProd.ext (by
          change a.fst + b.fst + β a.snd b.snd + φ (a.snd + b.snd) =
            (a.fst + φ a.snd) + (b.fst + φ b.snd) + β' a.snd b.snd
          calc _ = a.fst + b.fst + (β a.snd b.snd - β' a.snd b.snd) + β' a.snd b.snd +
                φ (a.snd + b.snd) := by abel
            _ = a.fst + b.fst + (φ a.snd - φ (a.snd + b.snd) + φ b.snd) + β' a.snd b.snd +
                φ (a.snd + b.snd) := by rw [← hβ a.snd b.snd]
            _ = _ := by abel) rfl)
        (fun a b ↦ by
          rw [hsigE a b,
            hsigE' (⟨a.fst + φ a.snd, a.snd⟩ : E'.carrier) (⟨b.fst + φ b.snd, b.snd⟩ : E'.carrier)]
          refine CrossedProd.ext ?_ rfl
          change bd a.snd b.fst + f a.snd b.snd + yl (bd a.snd a.fst) (sigma a.snd b.snd) +
              φ (sigma a.snd b.snd) =
            bd a.snd (b.fst + φ b.snd) + f' a.snd b.snd +
              yl (bd a.snd (a.fst + φ a.snd)) (sigma a.snd b.snd)
          rw [hAct.bd_add, hAct.bd_add, hAct.yl_add_left]
          calc _ = bd a.snd b.fst + (φ (sigma a.snd b.snd) + f a.snd b.snd) +
                yl (bd a.snd a.fst) (sigma a.snd b.snd) := by abel
            _ = bd a.snd b.fst + (bd a.snd (φ b.snd) + f' a.snd b.snd +
                  yl (bd a.snd (φ a.snd)) (sigma a.snd b.snd)) +
                yl (bd a.snd a.fst) (sigma a.snd b.snd) := by rw [hf a.snd b.snd]
            _ = _ := by abel)
    refine ⟨Φ, ?_, by ext a; rfl⟩
    ext y; exact CrossedProd.ext (by change y.toAdd + φ 0 = y.toAdd; rw [hφ0, add_zero]) rfl

/-- Every extension $E$ of $H$ by `TrivialLeftBrace` $I$ inducing $(\blackdiamond, \Yleft)$ is
equivalent to a crossed-product extension `LeftBrace.CrossedProd.toExtension`. -/
theorem exists_equiv_crossedProd {bd : H → I → I} {yl : I → H → I}
    (E : Extension (TrivialLeftBrace I) H) (hInd : E.InducesActions bd yl) :
    ∃ (β f : H → H → I) (hCoc : IsCrossedProdCocycle bd yl β f),
      E.Equiv (CrossedProd.toExtension hInd.isExtensionAction hCoc) := by
  have hAct := hInd.isExtensionAction
  rcases E.exists_normalized_section with ⟨s, hsπ, hs0⟩; rcases hInd s hsπ hs0 with ⟨hbd0, hyl0⟩
  let ι₀ : I → E.carrier := fun x ↦ E.ι (TrivialLeftBrace.ofAdd x)
  have hbd : ∀ h y, ι₀ (bd h y) = sigma (s h) (ι₀ y) := hbd0
  have hyl : ∀ y h, ι₀ (yl y h) = sigma (ι₀ y) (s h) - s h := hyl0
  have hι_add : ∀ x y, ι₀ (x + y) = ι₀ x + ι₀ y := fun _ _ ↦ map_add E.ι _ _
  have hι_zero : ι₀ 0 = 0 := map_zero E.ι
  have hι_inj : ∀ {x y}, ι₀ x = ι₀ y → x = y := fun h ↦
    congrArg TrivialLeftBrace.toAdd (E.injective_ι h)
  have hβex : ∀ h l, ∃ y, s h + s l = ι₀ y + s (h + l) := fun h l ↦ by
    rcases (E.range_ι_eq_ker_π (s h + s l - s (h + l))).mp
      (by rw [map_sub, map_add, hsπ, hsπ, hsπ, sub_self]) with ⟨z, hz⟩
    exact ⟨z.toAdd, by rw [show ι₀ z.toAdd = E.ι z from rfl, hz, sub_add_cancel]⟩
  choose β hβ using hβex
  have hfex : ∀ h l, ∃ y, sigma (s h) (s l) = ι₀ y + s (sigma h l) := fun h l ↦ by
    rcases (E.range_ι_eq_ker_π (sigma (s h) (s l) - s (sigma h l))).mp
      (by rw [map_sub, hom_map_sigma E.π, hsπ, hsπ, hsπ, sub_self]) with ⟨z, hz⟩
    exact ⟨z.toAdd, by rw [show ι₀ z.toAdd = E.ι z from rfl, hz, sub_add_cancel]⟩
  choose f hf using hfex
  have hsig_ι : ∀ y z, sigma (ι₀ y) (ι₀ z) = ι₀ z := fun y z ↦ by
    rw [show ι₀ y = E.ι (TrivialLeftBrace.ofAdd y) from rfl,
      show ι₀ z = E.ι (TrivialLeftBrace.ofAdd z) from rfl, ← hom_map_sigma E.ι,
      (isTrivial_iff_forall_sigma_eq (TrivialLeftBrace I)).mp TrivialLeftBrace.isTrivial]
  have hsig_form : ∀ y z h l, sigma (ι₀ y + s h) (ι₀ z + s l) =
      ι₀ (bd h z + f h l + yl (bd h y) (sigma h l)) + s (sigma h l) := fun y z h l ↦ by
    have h1 : sigma (ι₀ y + s h) (ι₀ z) = ι₀ (bd h z) := by
      rw [add_comm, sigma_add_left, ← hbd h y, ← hbd h z, hsig_ι]
    have h2 : sigma (ι₀ y + s h) (s l) = ι₀ (f h l + yl (bd h y) (sigma h l)) + s (sigma h l) := by
      rw [add_comm, sigma_add_left, ← hbd h y, hf h l, sigma_add_right, hsig_ι, hι_add]
      have hyl' : sigma (ι₀ (bd h y)) (s (sigma h l)) =
          s (sigma h l) + ι₀ (yl (bd h y) (sigma h l)) := by rw [hyl, add_sub_cancel]
      rw [hyl']; abel
    rw [sigma_add_right, h1, h2, hι_add, hι_add, hι_add]; abel
  have hCoc : IsCrossedProdCocycle bd yl β f := by
    refine ⟨fun h l m ↦ hι_inj ?_, ⟨fun h ↦ hι_inj ?_, fun h ↦ hι_inj ?_⟩, fun h l ↦ hι_inj ?_,
      fun h l m ↦ hι_inj ?_, fun h l m ↦ hι_inj ?_⟩
    · have hl : (s h + s l) + s m = ι₀ (β h l + β (h + l) m) + s (h + l + m) := by
        rw [hβ h l, add_assoc, hβ (h + l) m, hι_add]; abel
      have hr : s h + (s l + s m) = ι₀ (β l m + β h (l + m)) + s (h + l + m) := by
        rw [hβ l m, add_left_comm, hβ h (l + m), add_assoc h l m, hι_add]; abel
      exact add_right_cancel (hl.symm.trans ((add_assoc _ _ _).trans hr))
    · have h1 := hβ h 0; rw [hs0, add_zero, add_zero] at h1
      exact (add_right_cancel ((zero_add (s h)).trans h1)).symm.trans hι_zero.symm
    · have h1 := hβ 0 h; rw [hs0, zero_add, zero_add] at h1
      exact (add_right_cancel ((zero_add (s h)).trans h1)).symm.trans hι_zero.symm
    · have h1 := (hβ h l).symm.trans ((add_comm (s h) (s l)).trans (hβ l h))
      rw [add_comm l h] at h1; exact add_right_cancel h1
    · have hl : sigma (s h) (s l + s m) =
          ι₀ (bd h (β l m) + f h (l + m)) + s (sigma h (l + m)) := by
        rw [hβ l m, sigma_add_right, ← hbd h (β l m), hf h (l + m), hι_add]; abel
      have hr : sigma (s h) (s l) + sigma (s h) (s m) =
          ι₀ (f h l + f h m + β (sigma h l) (sigma h m)) + s (sigma h (l + m)) := by
        rw [hf h l, hf h m, hι_add, hι_add, sigma_add_right]
        calc _ = (ι₀ (f h l) + ι₀ (f h m)) + (s (sigma h l) + s (sigma h m)) := by abel
          _ = (ι₀ (f h l) + ι₀ (f h m)) +
                (ι₀ (β (sigma h l) (sigma h m)) + s (sigma h l + sigma h m)) := by rw [hβ]
          _ = _ := by abel
      exact add_right_cancel (hl.symm.trans ((sigma_add_right _ _ _).trans hr))
    · have hl : sigma (s h + s l) (s m) =
          ι₀ (f (h + l) m + yl (bd (h + l) (β h l)) (sigma (h + l) m)) + s (sigma (h + l) m) := by
        rw [hβ h l, show s m = ι₀ 0 + s m by rw [hι_zero, zero_add], hsig_form,
          hAct.bd_zero_right, zero_add]
      have hr : sigma (sigma (s h) (s l)) (sigma (s h) (s m)) =
          ι₀ (bd (sigma h l) (f h m) + f (sigma h l) (sigma h m) +
            yl (bd (sigma h l) (f h l)) (sigma (sigma h l) (sigma h m))) + s (sigma (h + l) m) := by
        rw [hf h l, hf h m, hsig_form, sigma_add_left]
      exact add_right_cancel (hl.symm.trans ((sigma_add_left _ _ _).trans hr))
  refine ⟨β, f, hCoc, Extension.equiv_equivalence.symm ?_⟩
  let Ecp := CrossedProd.toExtension hAct hCoc
  let Φ : LeftBraceHom Ecp.carrier E.carrier :=
    LeftBraceHom.ofAddSigma (fun a : CrossedProd bd yl β f ↦ ι₀ a.fst + s a.snd)
      (fun a b ↦ by
        change ι₀ (a.fst + b.fst + β a.snd b.snd) + s (a.snd + b.snd) =
          (ι₀ a.fst + s a.snd) + (ι₀ b.fst + s b.snd)
        rw [hι_add, hι_add]
        calc _ = ι₀ a.fst + ι₀ b.fst + (ι₀ (β a.snd b.snd) + s (a.snd + b.snd)) := by abel
          _ = ι₀ a.fst + ι₀ b.fst + (s a.snd + s b.snd) := by rw [← hβ]
          _ = _ := by abel)
      (fun a b ↦ by
        rw [CrossedProd.toExtension_sigma hAct hCoc]
        exact (hsig_form a.fst b.fst a.snd b.snd).symm)
  exact ⟨Φ, by ext y; change ι₀ y.toAdd + s 0 = E.ι y; rw [hs0, add_zero],
    by ext a; change E.π (ι₀ a.fst + s a.snd) = a.snd; rw [map_add, E.π_ι, hsπ, zero_add]⟩

end CrossedProdClassification

end CrossedProducts

section NonVacuityWitnesses

private lemma isExtensionAction_trivial_zmod2 :
    IsExtensionAction (TrivialLeftBrace (ZMod 2)) (ZMod 2) (fun _ y ↦ y) (fun _ _ ↦ 0) := by
  rw [isExtensionAction_iff]
  exact ⟨fun _ _ _ ↦ (add_zero 0).symm, fun _ _ _ ↦ (add_zero 0).symm,
    ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ _ ↦ (add_zero 0).symm⟩

/-- Positive witness for `LeftBrace.IsExtensionAction` on nontrivial carriers with both
$\blackdiamond \ne \mathrm{id}$ and $\Yleft \ne 0$: $H = \mathrm{ZMod4LeftBrace}$,
$I = \mathbb{Z}/4\mathbb{Z}$, $h \blackdiamond y = (1 + 2h)y$, $y \Yleft h = 2yh$. -/
theorem exists_nontrivial_isExtensionAction_both_nontrivial :
    ∃ (H I : Type) (instH : LeftBrace H) (instI : AddCommGroup I)
      (bd : H → I → I) (yl : I → H → I),
      Nontrivial H ∧ Nontrivial I ∧ @IsExtensionAction H I instH instI bd yl ∧
        (∃ h y, bd h y ≠ y) ∧ yl ≠ 0 := by
  let bd : ZMod4LeftBrace → ZMod 4 → ZMod 4 := fun h y ↦ (1 + 2 * h.val) * y
  let yl : ZMod 4 → ZMod4LeftBrace → ZMod 4 := fun y h ↦ 2 * y * h.val
  refine ⟨ZMod4LeftBrace, ZMod 4, inferInstance, inferInstance, bd, yl, inferInstance,
    ⟨⟨0, 1, by decide⟩⟩, ?_, ⟨ZMod4LeftBrace.mk 1, 1, by decide⟩, fun h0 ↦ ?_⟩
  · rw [isExtensionAction_iff]
    refine ⟨fun y z h ↦ by revert y z h; decide, fun y h l ↦ by revert y h l; decide,
      ⟨fun l h y ↦ by change (1 + 2 * (l * h).val) * y = _; rw [ZMod4LeftBrace.val_mul]
                      revert l h y; decide,
       fun h y z ↦ by revert h y z; decide, fun y ↦ by revert y; decide⟩,
      fun h l y ↦ by
        change 2 * ((1 + 2 * h.val) * y) * (sigma h l).val = (1 + 2 * h.val) * (2 * y * l.val) +
          2 * ((1 + 2 * h.val) * (2 * y * h.val)) * (sigma h l).val
        rw [ZMod4LeftBrace.sigma_apply_val]; revert h l y; decide⟩
  · have h1 : yl 1 (ZMod4LeftBrace.mk 1) = 0 := congrFun (congrFun h0 1) (ZMod4LeftBrace.mk 1)
    revert h1; decide

/-- Negative sharpness witness for `LeftBrace.IsExtensionAction`: bi-additive $\Yleft$ and valid
$\blackdiamond$ action violating the cycle-action compatibility identity. -/
theorem exists_nontrivial_not_isExtensionAction_cycle_fail :
    ∃ (H I : Type) (instH : LeftBrace H) (instI : AddCommGroup I)
      (bd : H → I → I) (yl : I → H → I),
      Nontrivial H ∧ Nontrivial I ∧
        (∀ y z h, yl (y + z) h = yl y h + yl z h) ∧ (∀ y h l, yl y (h + l) = yl y h + yl y l) ∧
        ((∀ l h y, bd (l * h) y = bd h (bd l y)) ∧ (∀ h y z, bd h (y + z) = bd h y + bd h z) ∧
          (∀ y, bd 0 y = y)) ∧ ¬ @IsExtensionAction H I instH instI bd yl := by
  let bd : TrivialLeftBrace (ZMod 2) → ZMod 2 → ZMod 2 := fun _ y ↦ y
  let yl : ZMod 2 → TrivialLeftBrace (ZMod 2) → ZMod 2 := fun y h ↦ y * h.toAdd
  have hnt2 : Nontrivial (ZMod 2) := ⟨⟨0, 1, by decide⟩⟩
  refine ⟨TrivialLeftBrace (ZMod 2), ZMod 2, inferInstance, inferInstance, bd, yl,
    TrivialLeftBrace.instNontrivial, hnt2, fun y z h ↦ _root_.add_mul y z h.toAdd,
    fun y h l ↦ _root_.mul_add y h.toAdd l.toAdd,
    ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ ↦ rfl⟩, fun hAct ↦ ?_⟩
  have h1 := hAct.yl_bd_sigma (TrivialLeftBrace.ofAdd 1) (TrivialLeftBrace.ofAdd 1) 1
  rw [(isTrivial_iff_forall_sigma_eq (TrivialLeftBrace (ZMod 2))).mp TrivialLeftBrace.isTrivial]
    at h1
  revert h1; decide

/-- Positive witness for `LeftBrace.IsCrossedProdCocycle` on nontrivial carriers with $\beta \ne 0$
and $f \ne 0$. -/
theorem exists_nontrivial_isCrossedProdCocycle :
    ∃ (H I : Type) (instH : LeftBrace H) (instI : AddCommGroup I)
      (bd : H → I → I) (yl : I → H → I) (β f : H → H → I),
      Nontrivial H ∧ Nontrivial I ∧ @IsExtensionAction H I instH instI bd yl ∧
        @IsCrossedProdCocycle H I instH instI bd yl β f ∧ β ≠ 0 ∧ f ≠ 0 := by
  let β : TrivialLeftBrace (ZMod 2) → TrivialLeftBrace (ZMod 2) → ZMod 2 :=
    fun h l ↦ h.toAdd * l.toAdd
  have htriv := (isTrivial_iff_forall_sigma_eq (TrivialLeftBrace (ZMod 2))).mp
    TrivialLeftBrace.isTrivial
  have hnt2 : Nontrivial (ZMod 2) := ⟨⟨0, 1, by decide⟩⟩
  have hne : β ≠ 0 := fun h0 ↦ by
    have h1 := congrFun (congrFun h0 (TrivialLeftBrace.ofAdd 1)) (TrivialLeftBrace.ofAdd 1)
    revert h1; decide
  refine ⟨TrivialLeftBrace (ZMod 2), ZMod 2, inferInstance, inferInstance, fun _ y ↦ y,
    fun _ _ ↦ 0, β, β, TrivialLeftBrace.instNontrivial, hnt2, isExtensionAction_trivial_zmod2,
    ?_, hne, hne⟩
  refine ⟨fun ⟨h⟩ ⟨l⟩ ⟨m⟩ ↦ by revert h l m; decide,
    ⟨fun ⟨h⟩ ↦ by revert h; decide, fun ⟨h⟩ ↦ by revert h; decide⟩, fun ⟨h⟩ ⟨l⟩ ↦ mul_comm h l,
    fun h l m ↦ by
      rw [htriv, htriv]; cases h with | ofAdd h => cases l with | ofAdd l =>
      cases m with | ofAdd m => revert h l m; decide,
    fun h l m ↦ by
      rw [htriv, htriv, htriv, htriv]; cases h with | ofAdd h => cases l with | ofAdd l =>
      cases m with | ofAdd m => revert h l m; decide⟩

/-- Negative witness for `LeftBrace.IsCrossedProdCocycle` on nontrivial carriers. -/
theorem exists_nontrivial_not_isCrossedProdCocycle :
    ∃ (H I : Type) (instH : LeftBrace H) (instI : AddCommGroup I)
      (bd : H → I → I) (yl : I → H → I) (β f : H → H → I),
      Nontrivial H ∧ Nontrivial I ∧ @IsExtensionAction H I instH instI bd yl ∧
        ¬ @IsCrossedProdCocycle H I instH instI bd yl β f := by
  have hnt2 : Nontrivial (ZMod 2) := ⟨⟨0, 1, by decide⟩⟩
  refine ⟨TrivialLeftBrace (ZMod 2), ZMod 2, inferInstance, inferInstance, fun _ y ↦ y,
    fun _ _ ↦ 0, 0, fun _ _ ↦ 1, TrivialLeftBrace.instNontrivial, hnt2,
    isExtensionAction_trivial_zmod2, fun hCoc ↦ ?_⟩
  have h0 : (1 : ZMod 2) = 0 := hCoc.f_zero_right isExtensionAction_trivial_zmod2 0
  revert h0; decide

/-- Sharpness witness for `LeftBrace.CrossedProd.isExtensionAction_and_isCrossedProdCocycle`:
without $h \blackdiamond 0 = 0$ and $0 \Yleft h = 0$, the crossed-product operations on $I \times H$
can define a genuine left brace while violating `LeftBrace.IsExtensionAction`. -/
theorem CrossedProd.exists_nontrivial_leftBrace_not_isExtensionAction :
    ∃ (H I : Type) (instH : LeftBrace H) (instI : AddCommGroup I)
      (bd : H → I → I) (yl : I → H → I) (β f : H → H → I)
      (instCP : LeftBrace (CrossedProd bd yl β f)),
      Nontrivial H ∧ Nontrivial I ∧
        @OfNat.ofNat (CrossedProd bd yl β f) 0 (@Zero.toOfNat0 _ instCP.toZero) = ⟨0, 0⟩ ∧
        (∀ a b : CrossedProd bd yl β f,
          @HAdd.hAdd _ _ _ (@instHAdd _ instCP.toAdd) a b = CrossedProd.addOp a b) ∧
        (∀ a b : CrossedProd bd yl β f,
          @sigma _ (@instCycleSet _ instCP) a b = CrossedProd.sigmaOp a b) ∧
        ¬ @IsExtensionAction H I instH instI bd yl := by
  let bd : TrivialLeftBrace (ZMod 2) → ZMod 2 → ZMod 2 := fun _ z ↦ z + 1
  let yl : ZMod 2 → TrivialLeftBrace (ZMod 2) → ZMod 2 := fun _ _ ↦ 1
  let β : TrivialLeftBrace (ZMod 2) → TrivialLeftBrace (ZMod 2) → ZMod 2 := 0
  let f : TrivialLeftBrace (ZMod 2) → TrivialLeftBrace (ZMod 2) → ZMod 2 := 0
  have hnt2 : Nontrivial (ZMod 2) := ⟨⟨0, 1, by decide⟩⟩
  let instAdd : AddCommGroup (CrossedProd bd yl β f) :=
    CrossedProd.addCommGroup (fun _ _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  let instCP : LeftBrace (CrossedProd bd yl β f) :=
    @ofLinearCycleSet _ instAdd (fun _ ↦ _root_.Equiv.refl _) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  refine ⟨TrivialLeftBrace (ZMod 2), ZMod 2, inferInstance, inferInstance, bd, yl, β, f, instCP,
    TrivialLeftBrace.instNontrivial, hnt2, rfl, fun _ _ ↦ rfl, fun a b ↦ ?_, fun hAct ↦ ?_⟩
  · rw [@ofLinearCycleSet_sigma_apply _ instAdd (fun _ ↦ _root_.Equiv.refl _)
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    refine CrossedProd.ext ?_ ((isTrivial_iff_forall_sigma_eq (TrivialLeftBrace (ZMod 2))).mp
      TrivialLeftBrace.isTrivial a.snd b.snd).symm
    cases b with | mk y _ => change y = y + 1 + 0 + 1; revert y; decide
  · have h0 : (1 : ZMod 2) = 0 := hAct.bd_zero_right 0
    revert h0; decide

end NonVacuityWitnesses

end LeftBrace
