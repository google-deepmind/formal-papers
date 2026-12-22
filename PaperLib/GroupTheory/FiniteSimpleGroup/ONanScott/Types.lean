module

public import PaperLib.GroupTheory.FiniteSimpleGroup.PrimitiveSocle
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic

import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Ker

/-!
# Affine General Linear Groups, Twisted Wreath Products, and O'Nan–Scott Structural Types

This module develops the (under standard Lean axioms) structural foundations for the
Liebeck–Praeger–Saxl O'Nan–Scott
classification of finite faithful primitive permutation groups:

1. **Affine general linear groups and twisted wreath products**:
   $\mathrm{AGL}_R(V) = V \rtimes \mathrm{GL}_R(V)$, irreducible linear subgroups, and B. H.
   Neumann's twisted wreath product $T \;\mathrm{twr}_\varphi\; P$ with its regular base action
   and faithfulness characterization.
2. **Permutation equivalence and the eight O'Nan–Scott types**: `MulAction.IsPermActionEquiv`,
   `MulAction.IsHolomorphAffine` ($\mathrm{HA}$), `MulAction.IsAlmostSimplePrimitive`
   ($\mathrm{AS}$), `MulAction.IsSimpleDiagonal` ($\mathrm{SD}$), `MulAction.IsHolomorphSimple`
   ($\mathrm{HS}$), `MulAction.ONanScottType`, `MulAction.IsOfONanScottType` (using
   `TauCeti.WreathProduct` product actions for $\mathrm{CD}$, $\mathrm{HC}$, and $\mathrm{PA}$),
   and `MulAction.ONanScottTheoremStatement`.

## Main declarations

- `AffineGeneralLinearGroup`, `AffineGeneralLinearGroup.linearHom`,
  `AffineGeneralLinearGroup.semidirectSubgroup`,
  `AffineGeneralLinearGroup.semidirectSubgroupBotMulEquiv`,
  `AffineGeneralLinearGroup.IsIrreducibleLinearSubgroup`,
  `AffineGeneralLinearGroup.isIrreducibleLinearSubgroup_fin_one`,
  `AffineGeneralLinearGroup.not_isIrreducibleLinearSubgroup_bot_fin_two`.
- `twistedWreathBase`, `twistedWreathShiftEquiv`, `twistedWreathConj`, `TwistedWreathProduct`,
  `TwistedWreathProduct.instMulActionBase`, `TwistedWreathProduct.isRegular_inl_range`,
  `TwistedWreathProduct.faithfulSMul_iff_injective`.
- `MulAction.IsPermActionEquiv`, `MulAction.IsHolomorphAffine`,
  `MulAction.IsAlmostSimplePrimitive`, `MulAction.IsSimpleDiagonal`,
  `MulAction.IsHolomorphSimple`, `MulAction.ONanScottType`, `MulAction.IsOfONanScottType`,
  `MulAction.ONanScottTheoremStatement`.
-/

@[expose] public section

/-! ### 1. Affine general linear groups and twisted wreath products -/

section AffineGeneralLinearGroupSection

/-- The affine general linear group $\mathrm{AGL}_R(V) = V \rtimes \mathrm{GL}_R(V)$ of an
$R$-module $V$, acting on $V$ by $(b, A) \cdot x = b + A \cdot x$. -/
@[ext]
structure AffineGeneralLinearGroup (R V : Type*) [Semiring R] [AddCommGroup V] [Module R V] where
  /-- The translation vector component $b \in V$. -/
  translation : V
  /-- The invertible $R$-linear transformation component $A \in \mathrm{GL}_R(V)$. -/
  linear : LinearMap.GeneralLinearGroup R V

namespace AffineGeneralLinearGroup

variable {R V : Type*} [Semiring R] [AddCommGroup V] [Module R V]

/-- Identity element $(0, 1)$ of `AffineGeneralLinearGroup R V`. -/
instance instOne : One (AffineGeneralLinearGroup R V) := ⟨⟨0, 1⟩⟩

/-- Semidirect multiplication $(b_1, A_1)(b_2, A_2) = (b_1 + A_1 \cdot b_2, A_1 A_2)$. -/
instance instMul : Mul (AffineGeneralLinearGroup R V) :=
  ⟨fun g₁ g₂ ↦ ⟨g₁.translation + g₁.linear • g₂.translation, g₁.linear * g₂.linear⟩⟩

/-- Semidirect inverse $(b, A)^{-1} = (-A^{-1} \cdot b, A^{-1})$. -/
instance instInv : Inv (AffineGeneralLinearGroup R V) :=
  ⟨fun g ↦ ⟨-(g.linear⁻¹ • g.translation), g.linear⁻¹⟩⟩

/-- Translation part of the identity element in `AffineGeneralLinearGroup R V`. -/
@[simp, grind =] lemma one_translation : (1 : AffineGeneralLinearGroup R V).translation = 0 := rfl

/-- Linear part of the identity element in `AffineGeneralLinearGroup R V`. -/
@[simp, grind =] lemma one_linear : (1 : AffineGeneralLinearGroup R V).linear = 1 := rfl

/-- Translation part of a product in `AffineGeneralLinearGroup R V`. -/
@[simp, grind =] lemma mul_translation (g₁ g₂ : AffineGeneralLinearGroup R V) :
    (g₁ * g₂).translation = g₁.translation + g₁.linear • g₂.translation := rfl

/-- Linear part of a product in `AffineGeneralLinearGroup R V`. -/
@[simp, grind =] lemma mul_linear (g₁ g₂ : AffineGeneralLinearGroup R V) :
    (g₁ * g₂).linear = g₁.linear * g₂.linear := rfl

/-- Translation part of an inverse in `AffineGeneralLinearGroup R V`. -/
@[simp, grind =] lemma inv_translation (g : AffineGeneralLinearGroup R V) :
    g⁻¹.translation = -(g.linear⁻¹ • g.translation) := rfl

/-- Linear part of an inverse in `AffineGeneralLinearGroup R V`. -/
@[simp, grind =] lemma inv_linear (g : AffineGeneralLinearGroup R V) :
    g⁻¹.linear = g.linear⁻¹ := rfl

/-- Semidirect product group structure on `AffineGeneralLinearGroup R V`. -/
instance instGroup : Group (AffineGeneralLinearGroup R V) where
  one_mul _ := AffineGeneralLinearGroup.ext
    (by simp only [mul_translation, one_translation, one_linear, zero_add, one_smul]) (one_mul _)
  mul_one _ := AffineGeneralLinearGroup.ext
    (by simp only [mul_translation, one_translation, smul_zero, add_zero]) (mul_one _)
  mul_assoc _ _ _ := AffineGeneralLinearGroup.ext
    (by simp only [mul_translation, mul_linear, smul_add, mul_smul, add_assoc]) (mul_assoc _ _ _)
  inv_mul_cancel _ := AffineGeneralLinearGroup.ext
    (by simp only [mul_translation, inv_translation, inv_linear, neg_add_cancel, one_translation])
    (inv_mul_cancel _)

/-- Natural affine scalar action $(b, A) \cdot x = b + A \cdot x$ on $V$. -/
instance instSMul : SMul (AffineGeneralLinearGroup R V) V :=
  ⟨fun g x ↦ g.translation + g.linear • x⟩

/-- Evaluation of the affine action of `g : AffineGeneralLinearGroup R V` on `x : V`. -/
@[simp, grind =] lemma smul_apply (g : AffineGeneralLinearGroup R V) (x : V) :
    g • x = g.translation + g.linear • x := rfl

/-- Natural affine `MulAction` of `AffineGeneralLinearGroup R V` on $V$. -/
instance instMulAction : MulAction (AffineGeneralLinearGroup R V) V where
  one_smul _ := by simp only [smul_apply, one_translation, one_linear, zero_add, one_smul]
  mul_smul _ _ _ := by
    simp only [smul_apply, mul_translation, mul_linear, smul_add, mul_smul, add_assoc]

/-- The natural affine action of `AffineGeneralLinearGroup R V` on $V$ is faithful. -/
instance instFaithfulSMul : FaithfulSMul (AffineGeneralLinearGroup R V) V where
  eq_of_smul_eq_smul {g₁ g₂} hEq := by
    have h0 : g₁.translation = g₂.translation := by
      simpa only [smul_apply, smul_zero, add_zero] using hEq 0
    refine AffineGeneralLinearGroup.ext h0 (Units.ext (LinearMap.ext fun v ↦ ?_))
    have hv : g₁.linear • v = g₂.linear • v := by
      simpa only [smul_apply, h0, add_right_inj] using hEq v
    exact hv

variable (R V) in
/-- Projection homomorphism $(b, A) \mapsto A$ from $\mathrm{AGL}_R(V)$ to $\mathrm{GL}_R(V)$. -/
def linearHom : AffineGeneralLinearGroup R V →* LinearMap.GeneralLinearGroup R V where
  toFun := linear
  map_one' := rfl
  map_mul' _ _ := rfl

variable (R V) in
/-- Definitional equality unfolding `linearHom R V`. -/
theorem linearHom_def (g : AffineGeneralLinearGroup R V) : linearHom R V g = g.linear := rfl

/-- Evaluation of `linearHom R V` at an element `g : AffineGeneralLinearGroup R V`. -/
@[simp, grind =] lemma linearHom_apply (g : AffineGeneralLinearGroup R V) :
    linearHom R V g = g.linear := rfl

/-- The affine semidirect subgroup $V \rtimes G_0 \le \mathrm{AGL}_R(V)$ associated to a linear
subgroup $G_0 \le \mathrm{GL}_R(V)$. -/
def semidirectSubgroup (G₀ : Subgroup (LinearMap.GeneralLinearGroup R V)) :
    Subgroup (AffineGeneralLinearGroup R V) :=
  G₀.comap (linearHom R V)

/-- Definitional equality unfolding `semidirectSubgroup G₀`. -/
theorem semidirectSubgroup_def (G₀ : Subgroup (LinearMap.GeneralLinearGroup R V)) :
    semidirectSubgroup G₀ = G₀.comap (linearHom R V) := rfl

/-- Membership characterization for `semidirectSubgroup G₀`. -/
@[simp, grind =] lemma mem_semidirectSubgroup_iff
    {G₀ : Subgroup (LinearMap.GeneralLinearGroup R V)} {g : AffineGeneralLinearGroup R V} :
    g ∈ semidirectSubgroup G₀ ↔ g.linear ∈ G₀ := Iff.rfl

variable (R V) in
/-- Canonical isomorphism between `semidirectSubgroup ⊥` and the additive translation group
`Multiplicative V`. -/
def semidirectSubgroupBotMulEquiv :
    semidirectSubgroup (⊥ : Subgroup (LinearMap.GeneralLinearGroup R V)) ≃* Multiplicative V where
  toFun g := Multiplicative.ofAdd g.val.translation
  invFun v := ⟨⟨Multiplicative.toAdd v, 1⟩, Subgroup.mem_bot.mpr rfl⟩
  left_inv g := by
    ext : 1
    exact AffineGeneralLinearGroup.ext rfl (Subgroup.mem_bot.mp g.property).symm
  right_inv _ := rfl
  map_mul' g₁ g₂ := by
    have h1 : g₁.val.linear = 1 := Subgroup.mem_bot.mp g₁.property
    simp only [Subgroup.coe_mul, mul_translation, h1, one_smul, ofAdd_add]

/-- Evaluation of `semidirectSubgroupBotMulEquiv R V` at an element of `semidirectSubgroup ⊥`. -/
@[simp, grind =] lemma semidirectSubgroupBotMulEquiv_apply
    (g : semidirectSubgroup (⊥ : Subgroup (LinearMap.GeneralLinearGroup R V))) :
    semidirectSubgroupBotMulEquiv R V g = Multiplicative.ofAdd g.val.translation := rfl

/-- Translation component of `(semidirectSubgroupBotMulEquiv R V).symm v`. -/
@[simp, grind =] lemma semidirectSubgroupBotMulEquiv_symm_translation (v : Multiplicative V) :
    ((semidirectSubgroupBotMulEquiv R V).symm v).val.translation = Multiplicative.toAdd v := rfl

/-- Linear component of `(semidirectSubgroupBotMulEquiv R V).symm v`. -/
@[simp, grind =] lemma semidirectSubgroupBotMulEquiv_symm_linear (v : Multiplicative V) :
    ((semidirectSubgroupBotMulEquiv R V).symm v).val.linear = 1 := rfl

/-- A subgroup $G_0 \le \mathrm{GL}_R(V)$ acts irreducibly on a nontrivial $R$-module $V$ if the
only $G_0$-invariant $R$-submodules of $V$ are $\bot$ and $\top$. -/
def IsIrreducibleLinearSubgroup (G₀ : Subgroup (LinearMap.GeneralLinearGroup R V)) : Prop :=
  Nontrivial V ∧ ∀ W : Submodule R V, (∀ g ∈ G₀, ∀ w ∈ W, g • w ∈ W) → W = ⊥ ∨ W = ⊤

/-- Characterization of `IsIrreducibleLinearSubgroup G₀` in terms of nontriviality and invariant
submodules of $V$. -/
@[grind =] lemma isIrreducibleLinearSubgroup_iff
    (G₀ : Subgroup (LinearMap.GeneralLinearGroup R V)) :
    IsIrreducibleLinearSubgroup G₀ ↔
      Nontrivial V ∧ ∀ W : Submodule R V, (∀ g ∈ G₀, ∀ w ∈ W, g • w ∈ W) → W = ⊥ ∨ W = ⊤ :=
  Iff.rfl

/-- Every subgroup $G_0 \le \mathrm{GL}_1(K)$ over a field $K$ acts irreducibly on
$\mathrm{Fin}(1) \to K$. -/
theorem isIrreducibleLinearSubgroup_fin_one {K : Type*} [Field K]
    (G₀ : Subgroup (LinearMap.GeneralLinearGroup K (Fin 1 → K))) :
    IsIrreducibleLinearSubgroup G₀ := by
  refine ⟨⟨0, 1, fun h ↦ zero_ne_one (congrFun h 0)⟩, fun W _ ↦ ?_⟩
  by_cases hW : ∀ w ∈ W, w 0 = 0
  · exact Or.inl (eq_bot_iff.mpr fun w hw ↦ (Submodule.mem_bot K).mpr (funext fun i ↦ by
      rw [Subsingleton.elim i 0, Pi.zero_apply]; exact hW w hw))
  · push Not at hW
    obtain ⟨w, hw, hw0⟩ := hW
    refine Or.inr (eq_top_iff.mpr fun v _ ↦ ?_)
    have hv : v = (v 0 * (w 0)⁻¹) • w := funext fun i ↦ by
      rw [Subsingleton.elim i 0, Pi.smul_apply, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hw0,
        mul_one]
    exact hv ▸ W.smul_mem _ hw

/-- Negative witness for `IsIrreducibleLinearSubgroup`: the trivial subgroup $\bot \le
\mathrm{GL}_2(\mathbb{F}_2)$ acts reducibly on $\mathrm{Fin}(2) \to \mathrm{ZMod}(2)$. -/
theorem not_isIrreducibleLinearSubgroup_bot_fin_two :
    ¬ IsIrreducibleLinearSubgroup
      (⊥ : Subgroup (LinearMap.GeneralLinearGroup (ZMod 2) (Fin 2 → ZMod 2))) := by
  intro ⟨_, hIrr⟩
  let W : Submodule (ZMod 2) (Fin 2 → ZMod 2) :=
    LinearMap.ker (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 2 ↦ ZMod 2) 1)
  have hInv : ∀ g ∈ (⊥ : Subgroup (LinearMap.GeneralLinearGroup (ZMod 2) (Fin 2 → ZMod 2))),
      ∀ w ∈ W, g • w ∈ W := fun g hg w hw ↦ by
    rw [Subgroup.mem_bot.mp hg, one_smul]; exact hw
  rcases hIrr W hInv with hbot | htop
  · have hmem : (fun i : Fin 2 ↦ if i = 0 then (1 : ZMod 2) else 0) ∈ W := by
      simp [W]
    rw [hbot, Submodule.mem_bot] at hmem
    exact (by decide : (1 : ZMod 2) ≠ 0) (congrFun hmem 0)
  · have hmem : (fun _ : Fin 2 ↦ (1 : ZMod 2)) ∈ W := htop.symm ▸ Submodule.mem_top
    simp [W] at hmem

end AffineGeneralLinearGroup
end AffineGeneralLinearGroupSection

section TwistedWreathSection
variable {T P : Type*} [Group T] [Group P] {Q : Subgroup P}

/-- Base group $\{f : P \to T \mid \forall p \in P,\, q \in Q,\, f(p q) = \varphi(q)^{-1}(f(p))\}$
of B. H. Neumann's twisted wreath product $T \;\mathrm{twr}_\varphi\; P$. -/
def twistedWreathBase (φ : Q →* MulAut T) : Subgroup (P → T) where
  carrier := {f : P → T | ∀ (p : P) (q : Q), f (p * q) = (φ q)⁻¹ (f p)}
  one_mem' _ _ := by simp only [Pi.one_apply, map_one]
  mul_mem' {f g} hf hg p q := by simp only [Pi.mul_apply, hf p q, hg p q, map_mul]
  inv_mem' {f} hf p q := by simp only [Pi.inv_apply, hf p q, map_inv]

/-- Definitional equality for the carrier set of `twistedWreathBase φ`. -/
theorem twistedWreathBase_def (φ : Q →* MulAut T) :
    (twistedWreathBase φ : Set (P → T)) =
      {f : P → T | ∀ (p : P) (q : Q), f (p * q) = (φ q)⁻¹ (f p)} := rfl

/-- Membership characterization for `twistedWreathBase φ`. -/
@[simp, grind =] lemma mem_twistedWreathBase_iff (φ : Q →* MulAut T) {f : P → T} :
    f ∈ twistedWreathBase φ ↔ ∀ (p : P) (q : Q), f (p * q) = (φ q)⁻¹ (f p) := Iff.rfl

/-- Left-shift automorphism $(x \cdot f)(p) = f(x^{-1} p)$ of `twistedWreathBase φ`. -/
def twistedWreathShiftEquiv (φ : Q →* MulAut T) (x : P) : MulAut (twistedWreathBase φ) where
  toFun f := ⟨fun p ↦ f.val (x⁻¹ * p), (mem_twistedWreathBase_iff φ).mpr fun p q ↦ by
    simpa only [mul_assoc] using (mem_twistedWreathBase_iff φ).mp f.property (x⁻¹ * p) q⟩
  invFun f := ⟨fun p ↦ f.val (x * p), (mem_twistedWreathBase_iff φ).mpr fun p q ↦ by
    simpa only [mul_assoc] using (mem_twistedWreathBase_iff φ).mp f.property (x * p) q⟩
  left_inv f := Subtype.ext (funext fun p ↦ congrArg f.val (inv_mul_cancel_left x p))
  right_inv f := Subtype.ext (funext fun p ↦ congrArg f.val (mul_inv_cancel_left x p))
  map_mul' _ _ := rfl

/-- Coordinate evaluation of `twistedWreathShiftEquiv φ x f`. -/
@[simp, grind =] lemma twistedWreathShiftEquiv_apply (φ : Q →* MulAut T) (x : P)
    (f : twistedWreathBase φ) (p : P) : (twistedWreathShiftEquiv φ x f).val p =
        f.val (x⁻¹ * p) := rfl

/-- Coordinate evaluation of `(twistedWreathShiftEquiv φ x).symm f`. -/
@[simp, grind =] lemma twistedWreathShiftEquiv_symm_apply (φ : Q →* MulAut T) (x : P)
    (f : twistedWreathBase φ) (p : P) :
    ((twistedWreathShiftEquiv φ x).symm f).val p = f.val (x * p) := rfl

/-- Left-shift conjugation action $(x \cdot f)(p) = f(x^{-1} p)$ of $P$ on `twistedWreathBase φ`. -/
def twistedWreathConj (φ : Q →* MulAut T) : P →* MulAut (twistedWreathBase φ) where
  toFun := twistedWreathShiftEquiv φ
  map_one' := MulEquiv.ext fun f ↦ Subtype.ext (funext fun p ↦ by
    simp only [twistedWreathShiftEquiv_apply, inv_one, one_mul, MulAut.one_apply])
  map_mul' x y := MulEquiv.ext fun f ↦ Subtype.ext (funext fun p ↦ by
    simp only [twistedWreathShiftEquiv_apply, mul_inv_rev, mul_assoc, MulAut.mul_apply])

/-- Definitional equality unfolding `twistedWreathConj φ x`. -/
theorem twistedWreathConj_def (φ : Q →* MulAut T) (x : P) :
    twistedWreathConj φ x = twistedWreathShiftEquiv φ x := rfl

/-- Coordinate evaluation of `twistedWreathConj φ x f`. -/
@[simp, grind =] lemma twistedWreathConj_apply (φ : Q →* MulAut T) (x : P)
    (f : twistedWreathBase φ) (p : P) : (twistedWreathConj φ x f).val p = f.val (x⁻¹ * p) := rfl

/-- B. H. Neumann's twisted wreath product $T \;\mathrm{twr}_\varphi\; P =
B_\varphi \rtimes P$. -/
abbrev TwistedWreathProduct (φ : Q →* MulAut T) : Type _ :=
  SemidirectProduct (twistedWreathBase φ) P (twistedWreathConj φ)

namespace TwistedWreathProduct

/-- Canonical holomorph-type `MulAction` of `TwistedWreathProduct φ` on `twistedWreathBase φ`,
given by $(g, p) \cdot b = g \cdot {}^{p} b$. -/
instance instMulActionBase (φ : Q →* MulAut T) :
    MulAction (TwistedWreathProduct φ) (twistedWreathBase φ) where
  smul x b := x.left * twistedWreathConj φ x.right b
  one_smul _ := by
    simp only [HSMul.hSMul, SMul.smul, SemidirectProduct.one_left, SemidirectProduct.one_right,
      map_one, MulAut.one_apply, one_mul]
  mul_smul _ _ _ := by
    simp only [HSMul.hSMul, SMul.smul, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      map_mul, MulAut.mul_apply, mul_assoc]

/-- Evaluation of the base action of `TwistedWreathProduct φ` on `twistedWreathBase φ`. -/
@[simp, grind =] lemma smul_apply (φ : Q →* MulAut T) (x : TwistedWreathProduct φ)
    (b : twistedWreathBase φ) : x • b = x.left * twistedWreathConj φ x.right b := rfl

/-- The embedded base group `SemidirectProduct.inl.range` acts regularly on `twistedWreathBase φ`.
-/
theorem isRegular_inl_range (φ : Q →* MulAut T) :
    MulAction.IsRegular
      ((SemidirectProduct.inl : twistedWreathBase φ →* TwistedWreathProduct φ).range)
      (twistedWreathBase φ) := by
  rw [MulAction.isRegular_iff_existsUnique_smul]
  refine ⟨⟨1⟩, fun b₁ b₂ ↦ ⟨⟨SemidirectProduct.inl (b₂ * b₁⁻¹), ⟨b₂ * b₁⁻¹, rfl⟩⟩, ?_, ?_⟩⟩
  · change (SemidirectProduct.inl (b₂ * b₁⁻¹) : TwistedWreathProduct φ) • b₁ = b₂
    simp only [smul_apply, SemidirectProduct.left_inl, SemidirectProduct.right_inl, map_one,
      MulAut.one_apply, inv_mul_cancel_right]
  · rintro ⟨_, ⟨g, rfl⟩⟩ hg
    have hg' : g * b₁ = b₂ := by
      change (SemidirectProduct.inl g : TwistedWreathProduct φ) • b₁ = b₂ at hg
      simpa only [smul_apply, SemidirectProduct.left_inl, SemidirectProduct.right_inl, map_one,
        MulAut.one_apply] using hg
    exact Subtype.ext (congrArg SemidirectProduct.inl (eq_mul_inv_of_mul_eq hg'))

/-- The base action of `TwistedWreathProduct φ` on `twistedWreathBase φ` is faithful if and only
if the left-shift homomorphism `twistedWreathConj φ` is injective. -/
theorem faithfulSMul_iff_injective (φ : Q →* MulAut T) :
    FaithfulSMul (TwistedWreathProduct φ) (twistedWreathBase φ) ↔
      Function.Injective (twistedWreathConj φ) := by
  refine ⟨fun h p₁ p₂ hp ↦ ?_, fun hinj ↦ ⟨fun {x y} hxy ↦ ?_⟩⟩
  · have hEq : (SemidirectProduct.inr p₁ : TwistedWreathProduct φ) = SemidirectProduct.inr p₂ :=
      h.eq_of_smul_eq_smul fun b ↦ by
        simp only [smul_apply, SemidirectProduct.left_inr, SemidirectProduct.right_inr, one_mul, hp]
    simpa only [SemidirectProduct.right_inr] using congrArg SemidirectProduct.right hEq
  · have hleft : x.left = y.left := by simpa only [smul_apply, map_one, mul_one] using hxy 1
    have hconj : twistedWreathConj φ x.right = twistedWreathConj φ y.right :=
      MulEquiv.ext fun b ↦ mul_left_cancel (by simpa only [smul_apply, hleft] using hxy b)
    exact SemidirectProduct.ext hleft (hinj hconj)

end TwistedWreathProduct
end TwistedWreathSection

/-! ### 2. Permutation equivalence and the eight Liebeck–Praeger–Saxl O'Nan–Scott types -/

namespace MulAction

section PermutationEquivalence

/-- Two group actions $(G_1, \Omega_1)$ and $(G_2, \Omega_2)$ are *permutationally equivalent* if
there exist a group isomorphism $e_G \colon G_1 \simeq^* G_2$ and a bijection
$e_\Omega \colon \Omega_1 \simeq \Omega_2$ intertwining the scalar actions. -/
def IsPermActionEquiv (G₁ Ω₁ G₂ Ω₂ : Type*) [Group G₁] [MulAction G₁ Ω₁]
    [Group G₂] [MulAction G₂ Ω₂] : Prop :=
  ∃ (eG : G₁ ≃* G₂) (eΩ : Ω₁ ≃ Ω₂), ∀ (g : G₁) (ω : Ω₁), eΩ (g • ω) = eG g • eΩ ω

/-- Characterization of `IsPermActionEquiv G₁ Ω₁ G₂ Ω₂` via intertwining isomorphisms. -/
@[grind =] lemma isPermActionEquiv_iff (G₁ Ω₁ G₂ Ω₂ : Type*) [Group G₁] [MulAction G₁ Ω₁]
    [Group G₂] [MulAction G₂ Ω₂] :
    IsPermActionEquiv G₁ Ω₁ G₂ Ω₂ ↔
      ∃ (eG : G₁ ≃* G₂) (eΩ : Ω₁ ≃ Ω₂), ∀ (g : G₁) (ω : Ω₁), eΩ (g • ω) = eG g • eΩ ω := Iff.rfl

/-- Permutation equivalence is reflexive. -/
theorem IsPermActionEquiv.refl (G Ω : Type*) [Group G] [MulAction G Ω] :
    IsPermActionEquiv G Ω G Ω := ⟨MulEquiv.refl G, Equiv.refl Ω, fun _ _ ↦ rfl⟩

section PermActionEquivProps
variable {G₁ Ω₁ G₂ Ω₂ : Type*} [Group G₁] [MulAction G₁ Ω₁] [Group G₂] [MulAction G₂ Ω₂]

/-- Permutation equivalence is symmetric. -/
theorem IsPermActionEquiv.symm (h : IsPermActionEquiv G₁ Ω₁ G₂ Ω₂) :
    IsPermActionEquiv G₂ Ω₂ G₁ Ω₁ := by
  obtain ⟨eG, eΩ, hEq⟩ := h
  refine ⟨eG.symm, eΩ.symm, fun g₂ ω₂ ↦ eΩ.injective ?_⟩
  rw [Equiv.apply_symm_apply, hEq, MulEquiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Permutation equivalence is transitive. -/
theorem IsPermActionEquiv.trans {G₃ Ω₃ : Type*} [Group G₃] [MulAction G₃ Ω₃]
    (h₁₂ : IsPermActionEquiv G₁ Ω₁ G₂ Ω₂) (h₂₃ : IsPermActionEquiv G₂ Ω₂ G₃ Ω₃) :
    IsPermActionEquiv G₁ Ω₁ G₃ Ω₃ := by
  obtain ⟨eG₁, eΩ₁, h₁⟩ := h₁₂; obtain ⟨eG₂, eΩ₂, h₂⟩ := h₂₃
  exact ⟨eG₁.trans eG₂, eΩ₁.trans eΩ₂, fun g ω ↦ by
    simp only [Equiv.trans_apply, MulEquiv.trans_apply, h₁, h₂]⟩

/-- Permutationally equivalent actions have equal carrier cardinalities. -/
theorem IsPermActionEquiv.natCard_carrier_eq (h : IsPermActionEquiv G₁ Ω₁ G₂ Ω₂) :
    Nat.card Ω₁ = Nat.card Ω₂ := let ⟨_, eΩ, _⟩ := h; Nat.card_congr eΩ

/-- Permutationally equivalent actions have equal group cardinalities. -/
theorem IsPermActionEquiv.natCard_group_eq (h : IsPermActionEquiv G₁ Ω₁ G₂ Ω₂) :
    Nat.card G₁ = Nat.card G₂ := let ⟨eG, _, _⟩ := h; Nat.card_congr eG.toEquiv

end PermActionEquivProps

/-- Negative witness for `IsPermActionEquiv`: $\mathrm{Sym}(3)$ on $\mathrm{Fin}(3)$ is not
permutationally equivalent to $A_5$ on $\mathrm{Fin}(5)$. -/
theorem not_isPermActionEquiv_perm_fin_three_alternatingGroup_fin_five :
    ¬ IsPermActionEquiv (Equiv.Perm (Fin 3)) (Fin 3)
      (alternatingGroup (Fin 5)) (Fin 5) := fun h ↦ by
  have hcard := h.natCard_carrier_eq; rw [Nat.card_fin, Nat.card_fin] at hcard; omega

end PermutationEquivalence

section FourBasicTypes
variable (G Ω : Type*) [Group G] [MulAction G Ω]

/-- O'Nan–Scott type $\mathrm{HA}$ (*holomorph affine*): $\mathrm{Soc}(G) \simeq^* (\mathrm{Fin}(k)
\to \mathrm{Multiplicative}(\mathbb{Z}/p\mathbb{Z}))$ ($p$ prime, $k \ge 1$) is the unique minimal
normal subgroup of $G$ and acts regularly on $\Omega$ ($|\Omega| = p^k$), and $(G, \Omega)$ is
permutationally equivalent to $\mathbb{F}_p^k \rtimes G_0 \le \mathrm{AGL}_k(\mathbb{F}_p)$ acting
on $\mathbb{F}_p^k$ for an irreducible linear subgroup $G_0 \le \mathrm{GL}_k(\mathbb{F}_p)$. -/
def IsHolomorphAffine : Prop :=
  PaperLib.Subgroup.IsMinimalNormal (Subgroup.socle G) ∧ IsMulCommutative (Subgroup.socle G) ∧
    IsRegular (Subgroup.socle G) Ω ∧
    ∃ (p k : ℕ), p.Prime ∧ 1 ≤ k ∧ Nat.card Ω = p ^ k ∧
      Nonempty (Subgroup.socle G ≃* (Fin k → Multiplicative (ZMod p))) ∧
      ∃ G₀ : Subgroup (LinearMap.GeneralLinearGroup (ZMod p) (Fin k → ZMod p)),
        AffineGeneralLinearGroup.IsIrreducibleLinearSubgroup G₀ ∧
        IsPermActionEquiv G Ω (AffineGeneralLinearGroup.semidirectSubgroup G₀) (Fin k → ZMod p)

/-- Characterization of O'Nan–Scott type $\mathrm{HA}$ (`IsHolomorphAffine G Ω`). -/
@[grind =] lemma isHolomorphAffine_iff :
    IsHolomorphAffine G Ω ↔
      PaperLib.Subgroup.IsMinimalNormal (Subgroup.socle G) ∧
        IsMulCommutative (Subgroup.socle G) ∧
        IsRegular (Subgroup.socle G) Ω ∧
        ∃ (p k : ℕ), p.Prime ∧ 1 ≤ k ∧ Nat.card Ω = p ^ k ∧
          Nonempty (Subgroup.socle G ≃* (Fin k → Multiplicative (ZMod p))) ∧
          ∃ G₀ : Subgroup (LinearMap.GeneralLinearGroup (ZMod p) (Fin k → ZMod p)),
            AffineGeneralLinearGroup.IsIrreducibleLinearSubgroup G₀ ∧
            IsPermActionEquiv G Ω (AffineGeneralLinearGroup.semidirectSubgroup G₀)
              (Fin k → ZMod p) := Iff.rfl

/-- O'Nan–Scott type $\mathrm{AS}$ (*almost simple*): $G$ is almost simple with nonabelian simple
socle $T = \mathrm{Soc}(G)$ ($\mathrm{Inn}(T) \le G \le \mathrm{Aut}(T)$), $\Omega$ is nonempty,
and every point stabilizer $G_\omega$ is a maximal proper subgroup of $G$ satisfying
$\mathrm{Soc}(G) \not\le G_\omega$. -/
def IsAlmostSimplePrimitive : Prop :=
  Group.IsAlmostSimple G ∧ Nonempty Ω ∧
    ∀ ω : Ω, IsCoatom (stabilizer G ω) ∧ ¬ Subgroup.socle G ≤ stabilizer G ω

/-- Characterization of O'Nan–Scott type $\mathrm{AS}$ (`IsAlmostSimplePrimitive G Ω`). -/
@[grind =] lemma isAlmostSimplePrimitive_iff :
    IsAlmostSimplePrimitive G Ω ↔
      Group.IsAlmostSimple G ∧ Nonempty Ω ∧
        ∀ ω : Ω, IsCoatom (stabilizer G ω) ∧ ¬ Subgroup.socle G ≤ stabilizer G ω := Iff.rfl

/-- O'Nan–Scott type $\mathrm{SD}$ (*simple diagonal*): $\mathrm{Soc}(G) \simeq^* T^k$ ($k \ge 2$,
$T$ nonabelian simple) is minimal normal in $G$, $|\Omega| = |T|^{k - 1}$, every point stabilizer
in $\mathrm{Soc}(G)$ is a full diagonal subgroup $\simeq^* T$, and $G$ permutes the $k$ simple
coordinate factors primitively. -/
def IsSimpleDiagonal : Prop :=
  PaperLib.Subgroup.IsMinimalNormal (Subgroup.socle G) ∧
    ∃ (k : ℕ) (T : Subgroup G), 2 ≤ k ∧ Group.IsNonabelianSimple T ∧
      Nat.card Ω = Nat.card T ^ (k - 1) ∧
      ∃ (e : Subgroup.socle G ≃* (Fin k → T)) (act : G →* Equiv.Perm (Fin k)),
        IsPreprimitive act.range (Fin k) ∧
        (∀ (g : G) (b : Subgroup.socle G) (i : Fin k), (∀ j ≠ i, e b j = 1) →
          ∀ j ≠ act g i,
            e ⟨g * b.val * g⁻¹, Subgroup.instNormalSocle.conj_mem b.val b.property g⟩ j = 1) ∧
        ∀ ω : Ω, ∃ α : Fin k → MulAut T, ∀ b : Subgroup.socle G,
          (b : G) ∈ stabilizer G ω ↔ ∃ t : T, ∀ i : Fin k, e b i = α i t

/-- Characterization of O'Nan–Scott type $\mathrm{SD}$ (`IsSimpleDiagonal G Ω`). -/
@[grind =] lemma isSimpleDiagonal_iff :
    IsSimpleDiagonal G Ω ↔
      PaperLib.Subgroup.IsMinimalNormal (Subgroup.socle G) ∧
        ∃ (k : ℕ) (T : Subgroup G), 2 ≤ k ∧ Group.IsNonabelianSimple T ∧
          Nat.card Ω = Nat.card T ^ (k - 1) ∧
          ∃ (e : Subgroup.socle G ≃* (Fin k → T)) (act : G →* Equiv.Perm (Fin k)),
            IsPreprimitive act.range (Fin k) ∧
            (∀ (g : G) (b : Subgroup.socle G) (i : Fin k), (∀ j ≠ i, e b j = 1) →
              ∀ j ≠ act g i,
                e ⟨g * b.val * g⁻¹, Subgroup.instNormalSocle.conj_mem b.val b.property g⟩ j = 1) ∧
            ∀ ω : Ω, ∃ α : Fin k → MulAut T, ∀ b : Subgroup.socle G,
              (b : G) ∈ stabilizer G ω ↔ ∃ t : T, ∀ i : Fin k, e b i = α i t := Iff.rfl

/-- O'Nan–Scott type $\mathrm{HS}$ (*holomorph simple*): $\mathrm{Soc}(G) = M \sqcup N \simeq^*
M \times N$ for two distinct minimal normal nonabelian simple subgroups $M \simeq^* N$ each acting
regularly on $\Omega$ ($|\Omega| = |M|$), with $G / \mathrm{Soc}(G)$ embedding into
$\mathrm{Out}(M)$. -/
def IsHolomorphSimple : Prop :=
  ∃ M N : Subgroup G,
    PaperLib.Subgroup.IsMinimalNormal M ∧ PaperLib.Subgroup.IsMinimalNormal N ∧ M ≠ N ∧
    Group.IsNonabelianSimple M ∧ Nonempty (M ≃* N) ∧ IsRegular M Ω ∧ IsRegular N Ω ∧
    Nat.card Ω = Nat.card M ∧ Subgroup.socle G = M ⊔ N ∧
    ∃ φ : (G ⧸ Subgroup.socle G) →* MulAut.OutAut M, Function.Injective φ

/-- Characterization of O'Nan–Scott type $\mathrm{HS}$ (`IsHolomorphSimple G Ω`). -/
@[grind =] lemma isHolomorphSimple_iff :
    IsHolomorphSimple G Ω ↔
      ∃ M N : Subgroup G,
        PaperLib.Subgroup.IsMinimalNormal M ∧ PaperLib.Subgroup.IsMinimalNormal N ∧ M ≠ N ∧
        Group.IsNonabelianSimple M ∧ Nonempty (M ≃* N) ∧ IsRegular M Ω ∧ IsRegular N Ω ∧
        Nat.card Ω = Nat.card M ∧ Subgroup.socle G = M ⊔ N ∧
        ∃ φ : (G ⧸ Subgroup.socle G) →* MulAut.OutAut M, Function.Injective φ := Iff.rfl

end FourBasicTypes

/-- The eight Liebeck–Praeger–Saxl structural types of finite faithful primitive permutation
groups. -/
inductive ONanScottType where
  /-- Holomorph affine ($\mathrm{HA}$): $G \le \mathrm{AGL}_k(\mathbb{F}_p)$ on $\mathbb{F}_p^k$. -/
  | holomorphAffine
  /-- Almost simple ($\mathrm{AS}$): $T \le G \le \mathrm{Aut}(T)$ with $T$ nonabelian simple. -/
  | almostSimple
  /-- Simple diagonal ($\mathrm{SD}$): $\mathrm{Soc}(G) \simeq^* T^k$, $|\Omega| = |T|^{k - 1}$. -/
  | simpleDiagonal
  /-- Compound diagonal ($\mathrm{CD}$): product action over type $\mathrm{SD}$. -/
  | compoundDiagonal
  /-- Holomorph simple ($\mathrm{HS}$): $\mathrm{Soc}(G) \simeq^* T^2$, $|\Omega| = |T|$. -/
  | holomorphSimple
  /-- Holomorph compound ($\mathrm{HC}$): product action over type $\mathrm{HS}$. -/
  | holomorphCompound
  /-- Product action ($\mathrm{PA}$): $G \le H \wr \mathrm{Sym}(k)$ acting on $\Delta^k$. -/
  | productAction
  /-- Twisted wreath ($\mathrm{TW}$): $T \;\mathrm{twr}_\varphi\; P$ acting on $B_\varphi$. -/
  | twistedWreath
  deriving DecidableEq

namespace ONanScottType

/-- `ONanScottType` is nontrivial (distinct constructors `holomorphAffine` and `almostSimple`). -/
instance instNontrivial : Nontrivial ONanScottType :=
  ⟨.holomorphAffine, .almostSimple, by decide⟩

end ONanScottType

/-- Predicate asserting that $(G, \Omega)$ belongs to the specified Liebeck–Praeger–Saxl
`MulAction.ONanScottType`, using `TauCeti.WreathProduct` product actions for the compound-diagonal,
holomorph-compound, and product-action types. -/
def IsOfONanScottType (t : ONanScottType) (G Ω : Type*) [Group G] [MulAction G Ω] : Prop :=
  match t with
  | .holomorphAffine => IsHolomorphAffine G Ω
  | .almostSimple => IsAlmostSimplePrimitive G Ω
  | .simpleDiagonal => IsSimpleDiagonal G Ω
  | .compoundDiagonal =>
      PaperLib.Subgroup.IsMinimalNormal (Subgroup.socle G) ∧
        ∃ (m ℓ d : ℕ) (T : Subgroup G) (H : Subgroup (Equiv.Perm (Fin d)))
          (G' : Subgroup (TauCeti.WreathProduct H (Fin m))),
          2 ≤ m ∧ 2 ≤ ℓ ∧ 2 ≤ d ∧ Group.IsNonabelianSimple T ∧
          Nonempty (Subgroup.socle G ≃* (Fin (m * ℓ) → T)) ∧
          Nat.card Ω = Nat.card T ^ (m * (ℓ - 1)) ∧ IsPreprimitive H (Fin d) ∧
          IsSimpleDiagonal H (Fin d) ∧ Nonempty (Subgroup.socle H ≃* (Fin ℓ → T)) ∧
          ∃ (eG : G ≃* G') (eΩ : Ω ≃ (Fin m → Fin d)),
            (∀ (g : G) (ω : Ω), eΩ (g • ω) = eG g • eΩ ω) ∧
            ∀ g : G, g ∈ Subgroup.socle G ↔
              (eG g).val.right = 1 ∧ ∀ i : Fin m, (eG g).val.left i ∈ Subgroup.socle H
  | .holomorphSimple => IsHolomorphSimple G Ω
  | .holomorphCompound =>
      ∃ (m d : ℕ) (T M N : Subgroup G) (H : Subgroup (Equiv.Perm (Fin d)))
        (G' : Subgroup (TauCeti.WreathProduct H (Fin m))),
        2 ≤ m ∧ 2 ≤ d ∧ Group.IsNonabelianSimple T ∧ PaperLib.Subgroup.IsMinimalNormal M ∧
        PaperLib.Subgroup.IsMinimalNormal N ∧ M ≠ N ∧ Nonempty (M ≃* (Fin m → T)) ∧
        Nonempty (N ≃* (Fin m → T)) ∧ Subgroup.socle G = M ⊔ N ∧ IsRegular M Ω ∧ IsRegular N Ω ∧
        Nat.card Ω = Nat.card T ^ m ∧ IsPreprimitive H (Fin d) ∧ IsHolomorphSimple H (Fin d) ∧
        d = Nat.card T ∧ IsPermActionEquiv G Ω G' (Fin m → Fin d)
  | .productAction =>
      PaperLib.Subgroup.IsMinimalNormal (Subgroup.socle G) ∧ ¬ IsRegular (Subgroup.socle G) Ω ∧
        ∃ (k d : ℕ) (T : Subgroup G) (H : Subgroup (Equiv.Perm (Fin d)))
          (G' : Subgroup (TauCeti.WreathProduct H (Fin k))),
          2 ≤ k ∧ 2 ≤ d ∧ Group.IsNonabelianSimple T ∧
          Nonempty (Subgroup.socle G ≃* (Fin k → T)) ∧ Nat.card Ω = d ^ k ∧
          IsPreprimitive H (Fin d) ∧ IsAlmostSimplePrimitive H (Fin d) ∧
          Nonempty (Subgroup.socle H ≃* T) ∧
          ∃ (eG : G ≃* G') (eΩ : Ω ≃ (Fin k → Fin d)),
            (∀ (g : G) (ω : Ω), eΩ (g • ω) = eG g • eΩ ω) ∧
            ∀ g : G, g ∈ Subgroup.socle G ↔
              (eG g).val.right = 1 ∧ ∀ i : Fin k, (eG g).val.left i ∈ Subgroup.socle H
  | .twistedWreath =>
      PaperLib.Subgroup.IsMinimalNormal (Subgroup.socle G) ∧ IsRegular (Subgroup.socle G) Ω ∧
        ∃ (k : ℕ) (T : Subgroup G) (P : Subgroup G) (act : P →* Equiv.Perm (Fin k)),
          2 ≤ k ∧ Group.IsNonabelianSimple T ∧ Nonempty (Subgroup.socle G ≃* (Fin k → T)) ∧
          Nat.card Ω = Nat.card T ^ k ∧ IsPretransitive act.range (Fin k) ∧
          ∃ (i₀ : Fin k) (Q : Subgroup P) (φ : Q →* MulAut T),
            (∀ p : P, p ∈ Q ↔ act p i₀ = i₀) ∧
            IsPermActionEquiv G Ω (TwistedWreathProduct φ) (twistedWreathBase φ)

section IsOfONanScottTypeAPI
variable (G Ω : Type*) [Group G] [MulAction G Ω]

/-- Reduction of `IsOfONanScottType .holomorphAffine G Ω` to `IsHolomorphAffine G Ω`. -/
@[simp, grind =] lemma isOfONanScottType_holomorphAffine_iff :
    IsOfONanScottType .holomorphAffine G Ω ↔ IsHolomorphAffine G Ω := Iff.rfl

/-- Reduction of `IsOfONanScottType .almostSimple G Ω` to `IsAlmostSimplePrimitive G Ω`. -/
@[simp, grind =] lemma isOfONanScottType_almostSimple_iff :
    IsOfONanScottType .almostSimple G Ω ↔ IsAlmostSimplePrimitive G Ω := Iff.rfl

/-- Reduction of `IsOfONanScottType .simpleDiagonal G Ω` to `IsSimpleDiagonal G Ω`. -/
@[simp, grind =] lemma isOfONanScottType_simpleDiagonal_iff :
    IsOfONanScottType .simpleDiagonal G Ω ↔ IsSimpleDiagonal G Ω := Iff.rfl

/-- Unfolding of `IsOfONanScottType .compoundDiagonal G Ω`. -/
@[grind =] lemma isOfONanScottType_compoundDiagonal_iff :
    IsOfONanScottType .compoundDiagonal G Ω ↔
      PaperLib.Subgroup.IsMinimalNormal (Subgroup.socle G) ∧
        ∃ (m ℓ d : ℕ) (T : Subgroup G) (H : Subgroup (Equiv.Perm (Fin d)))
          (G' : Subgroup (TauCeti.WreathProduct H (Fin m))),
          2 ≤ m ∧ 2 ≤ ℓ ∧ 2 ≤ d ∧ Group.IsNonabelianSimple T ∧
          Nonempty (Subgroup.socle G ≃* (Fin (m * ℓ) → T)) ∧
          Nat.card Ω = Nat.card T ^ (m * (ℓ - 1)) ∧ IsPreprimitive H (Fin d) ∧
          IsSimpleDiagonal H (Fin d) ∧ Nonempty (Subgroup.socle H ≃* (Fin ℓ → T)) ∧
          ∃ (eG : G ≃* G') (eΩ : Ω ≃ (Fin m → Fin d)),
            (∀ (g : G) (ω : Ω), eΩ (g • ω) = eG g • eΩ ω) ∧
            ∀ g : G, g ∈ Subgroup.socle G ↔
              (eG g).val.right = 1 ∧ ∀ i : Fin m, (eG g).val.left i ∈ Subgroup.socle H := Iff.rfl

/-- Reduction of `IsOfONanScottType .holomorphSimple G Ω` to `IsHolomorphSimple G Ω`. -/
@[simp, grind =] lemma isOfONanScottType_holomorphSimple_iff :
    IsOfONanScottType .holomorphSimple G Ω ↔ IsHolomorphSimple G Ω := Iff.rfl

/-- Unfolding of `IsOfONanScottType .holomorphCompound G Ω`. -/
@[grind =] lemma isOfONanScottType_holomorphCompound_iff :
    IsOfONanScottType .holomorphCompound G Ω ↔
      ∃ (m d : ℕ) (T M N : Subgroup G) (H : Subgroup (Equiv.Perm (Fin d)))
        (G' : Subgroup (TauCeti.WreathProduct H (Fin m))),
        2 ≤ m ∧ 2 ≤ d ∧ Group.IsNonabelianSimple T ∧ PaperLib.Subgroup.IsMinimalNormal M ∧
        PaperLib.Subgroup.IsMinimalNormal N ∧ M ≠ N ∧ Nonempty (M ≃* (Fin m → T)) ∧
        Nonempty (N ≃* (Fin m → T)) ∧ Subgroup.socle G = M ⊔ N ∧ IsRegular M Ω ∧ IsRegular N Ω ∧
        Nat.card Ω = Nat.card T ^ m ∧ IsPreprimitive H (Fin d) ∧ IsHolomorphSimple H (Fin d) ∧
        d = Nat.card T ∧ IsPermActionEquiv G Ω G' (Fin m → Fin d) := Iff.rfl

/-- Unfolding of `IsOfONanScottType .productAction G Ω`. -/
@[grind =] lemma isOfONanScottType_productAction_iff :
    IsOfONanScottType .productAction G Ω ↔
      PaperLib.Subgroup.IsMinimalNormal (Subgroup.socle G) ∧ ¬ IsRegular (Subgroup.socle G) Ω ∧
        ∃ (k d : ℕ) (T : Subgroup G) (H : Subgroup (Equiv.Perm (Fin d)))
          (G' : Subgroup (TauCeti.WreathProduct H (Fin k))),
          2 ≤ k ∧ 2 ≤ d ∧ Group.IsNonabelianSimple T ∧
          Nonempty (Subgroup.socle G ≃* (Fin k → T)) ∧ Nat.card Ω = d ^ k ∧
          IsPreprimitive H (Fin d) ∧ IsAlmostSimplePrimitive H (Fin d) ∧
          Nonempty (Subgroup.socle H ≃* T) ∧
          ∃ (eG : G ≃* G') (eΩ : Ω ≃ (Fin k → Fin d)),
            (∀ (g : G) (ω : Ω), eΩ (g • ω) = eG g • eΩ ω) ∧
            ∀ g : G, g ∈ Subgroup.socle G ↔
              (eG g).val.right = 1 ∧ ∀ i : Fin k, (eG g).val.left i ∈ Subgroup.socle H := Iff.rfl

/-- Unfolding of `IsOfONanScottType .twistedWreath G Ω`. -/
@[grind =] lemma isOfONanScottType_twistedWreath_iff :
    IsOfONanScottType .twistedWreath G Ω ↔
      PaperLib.Subgroup.IsMinimalNormal (Subgroup.socle G) ∧ IsRegular (Subgroup.socle G) Ω ∧
        ∃ (k : ℕ) (T : Subgroup G) (P : Subgroup G) (act : P →* Equiv.Perm (Fin k)),
          2 ≤ k ∧ Group.IsNonabelianSimple T ∧ Nonempty (Subgroup.socle G ≃* (Fin k → T)) ∧
          Nat.card Ω = Nat.card T ^ k ∧ IsPretransitive act.range (Fin k) ∧
          ∃ (i₀ : Fin k) (Q : Subgroup P) (φ : Q →* MulAut T),
            (∀ p : P, p ∈ Q ↔ act p i₀ = i₀) ∧
            IsPermActionEquiv G Ω (TwistedWreathProduct φ) (twistedWreathBase φ) := Iff.rfl

end IsOfONanScottTypeAPI

/-- `Prop`-packaged statement of the Liebeck–Praeger–Saxl O'Nan–Scott theorem in universes
`u, v`. -/
def ONanScottTheoremStatement.{u, v} : Prop :=
  ∀ (G : Type u) (Ω : Type v) [Group G] [Finite G] [MulAction G Ω] [FaithfulSMul G Ω]
    [Nontrivial Ω] [Finite Ω] [IsPreprimitive G Ω],
    ∃! t : ONanScottType, IsOfONanScottType t G Ω

/-- Characterization of `ONanScottTheoremStatement.{u, v}` as the existence and uniqueness of a
Liebeck–Praeger–Saxl `ONanScottType` for every finite faithful primitive permutation group. -/
@[grind =] lemma oNanScottTheoremStatement_iff.{u, v} :
    ONanScottTheoremStatement.{u, v} ↔
      ∀ (G : Type u) (Ω : Type v) [Group G] [Finite G] [MulAction G Ω] [FaithfulSMul G Ω]
        [Nontrivial Ω] [Finite Ω] [IsPreprimitive G Ω],
        ∃! t : ONanScottType, IsOfONanScottType t G Ω := Iff.rfl

end MulAction
