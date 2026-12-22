module

public import PaperLib.GroupTheory.Semigroup.Localizer.PowerStructure
public import PaperLib.GroupTheory.Semigroup.Brandt
public import PaperLib.GroupTheory.Semigroup.InversePremorphism

/-!
# Inverse Semigroup Localizers, Regular Homomorphism Extraction, and Sharpness Witnesses

This module proves that every idempotent `e` of an inverse semigroup `S` admits an idempotent
`A : PowerSemigroup S` whose total two-sided localizer `Semigroup.Loc A (fun _ ↦ Set.univ)`
contains `singleton e` and lies inside `singleton e * Set.univ * singleton e`
(`InverseSemigroup.exists_idempotent_mem_Loc_powerSemigroup`), proves that every homomorphism
`Φ : D →ₙ* PowerSemigroup K` on a singleton-containing subsemigroup `D ≤ PowerSemigroup H` of a
regular semigroup `H` that sends idempotent singletons to singletons restricts on singletons to a
semigroup homomorphism `g : H →ₙ* K` (`Semigroup.exists_hom_singleton_of_isRegular`), and
formalizes concrete sharpness witnesses for union-closure, gauge monotonicity, strict two-sided
inclusion, and `BrandtSemigroup (Multiplicative ℤ) (Fin 2)`.

## Main declarations

- `InverseSemigroup.exists_idempotent_mem_Loc_powerSemigroup`.
- `Semigroup.exists_hom_singleton_of_isRegular`.
- `PowerSemigroup.exists_not_isHereditary_lLoc_not_unionClosed`,
  `PowerSemigroup.exists_not_isHereditary_lLoc_nonmonotone`,
  `InverseSemigroup.exists_commInverseSemigroup_Loc_strict_subset`,
  `InverseSemigroup.exists_nontrivial_brandt_localizer`.

## References

* Shuolin Liu, Salvatore Tringali, *Kobayashi's problem for power semigroups of inverse
  semigroups*, arXiv:2610.29525 (2026) (source licensed under CC BY 4.0).
-/

open scoped Pointwise

namespace InverseSemigroup

section UniversalLocalizer

private def idemStab {S : Type*} [InverseSemigroup S] {e : S} (he : e ∈ idempotents S) :
    PowerSemigroup S :=
  ⟨{a : S | a * e = e ∧ e * a = e}, ⟨e, mem_idempotents_iff.mp he, mem_idempotents_iff.mp he⟩⟩

@[simp] private lemma mem_idemStab {S : Type*} [InverseSemigroup S] {e : S}
    (he : e ∈ idempotents S) {a : S} : a ∈ idemStab he ↔ a * e = e ∧ e * a = e := Iff.rfl

private lemma mul_idem_eq_of_idem_mul_eq {S : Type*} [InverseSemigroup S]
    {e x : S} (he : e ∈ idempotents S) (hex : e * x = e) : x * e = e := by
  have hee : e * e = e := mem_idempotents_iff.mp he
  have hxe_idem : (x * e) * (x * e) = x * e := by rw [mul_assoc, ← mul_assoc e x e, hex, hee]
  calc x * e = (x * e) * e := by conv_lhs => rw [← hee]; exact (mul_assoc x e e).symm
    _ = (e * x) * e := by
        rw [InverseSemigroup.comm_of_idempotent hxe_idem hee]; exact (mul_assoc e x e).symm
    _ = e := by rw [hex, hee]

private lemma mul_star_mem_idemStab {S : Type*} [InverseSemigroup S] {e : S}
    (he : e ∈ idempotents S) {x : S} (hex : e * x = e) (hxe : x * e = e) :
    x * star x ∈ idemStab he := by
  have hee : e * e = e := mem_idempotents_iff.mp he
  have h1 : e * (x * star x) = e := by
    calc e * (x * star x) = star e * star x := by
          rw [← mul_assoc, hex, star_eq_self_of_mem_idempotents he]
      _ = e := by rw [← star_mul, hxe, star_eq_self_of_mem_idempotents he]
  exact ⟨(InverseSemigroup.comm_of_idempotent
    (mem_idempotents_iff.mp (mul_star_self_mem_idempotents x)) hee).trans h1, h1⟩

private lemma exists_idempotent_mem_lLoc_powerSemigroup {S : Type*} [InverseSemigroup S]
    {e : S} (he : e ∈ idempotents S) :
    idemStab he * idemStab he = idemStab he ∧
      PowerSemigroup.singleton e ∈ Semigroup.lLoc (idemStab he) (fun _ ↦ Set.univ) := by
  have hee : e * e = e := mem_idempotents_iff.mp he
  have heA : e ∈ idemStab he := ⟨hee, hee⟩
  have hAA : idemStab he * idemStab he = idemStab he := by
    ext z; rw [PowerSemigroup.mem_mul, mem_idemStab]
    refine ⟨?_, fun hz ↦
      ⟨z * star z, mul_star_mem_idemStab he hz.2 hz.1, z, hz, InverseSemigroup.mul_star_mul_self z⟩⟩
    rintro ⟨a, ha, b, hb, rfl⟩; rw [mem_idemStab] at ha hb
    exact ⟨by rw [mul_assoc, hb.1, ha.1], by rw [← mul_assoc, ha.2, hb.2]⟩
  refine ⟨hAA, Semigroup.mem_lLoc_univ_iff.mpr ⟨PowerSemigroup.ext fun z ↦ ?_, fun X hAX ↦ ?_⟩⟩
  · rw [PowerSemigroup.mem_mul, PowerSemigroup.mem_singleton_iff]
    exact ⟨fun ⟨a, ha, u, hu, hau⟩ ↦
        hau ▸ (PowerSemigroup.mem_singleton_iff.mp hu) ▸ ((mem_idemStab he).mp ha).1,
      fun hz ↦ ⟨e, heA, e, PowerSemigroup.mem_singleton_iff.mpr rfl, hee.trans hz.symm⟩⟩
  · have h_sub : ∀ x ∈ X, x = e := fun x hx ↦ by
      have hex : e * x = e := PowerSemigroup.mem_singleton_iff.mp
        (hAX ▸ PowerSemigroup.mem_mul.mpr ⟨e, heA, x, hx, rfl⟩)
      exact PowerSemigroup.mem_singleton_iff.mp (hAX ▸ PowerSemigroup.mem_mul.mpr
        ⟨x * star x, mul_star_mem_idemStab he hex (mul_idem_eq_of_idem_mul_eq he hex),
          x, hx, InverseSemigroup.mul_star_mul_self x⟩)
    obtain ⟨_, _, u, hu, _⟩ := PowerSemigroup.mem_mul.mp
      ((SetLike.ext_iff.mp hAX e).mpr (PowerSemigroup.mem_singleton_iff.mpr rfl))
    have heX : e ∈ X := h_sub u hu ▸ hu
    exact PowerSemigroup.ext fun x ↦ ⟨fun hx ↦ PowerSemigroup.mem_singleton_iff.mpr (h_sub x hx),
      fun hx ↦ (PowerSemigroup.mem_singleton_iff.mp hx) ▸ heX⟩

/-- **Existence of universal power-semigroup localizers at idempotents**: for every idempotent
`e ∈ InverseSemigroup.idempotents S` of an inverse semigroup `S`, there exists an idempotent
`A : PowerSemigroup S` such that `PowerSemigroup.singleton e ∈ Semigroup.Loc A (fun _ ↦ Set.univ)`
and `Semigroup.Loc A (fun _ ↦ Set.univ)` is contained in the range of two-sided multiplication
by `PowerSemigroup.singleton e`. -/
public theorem exists_idempotent_mem_Loc_powerSemigroup {S : Type*} [InverseSemigroup S]
    {e : S} (he : e ∈ idempotents S) :
    ∃ A : PowerSemigroup S, A * A = A ∧
      PowerSemigroup.singleton e ∈ Semigroup.Loc A (fun _ ↦ Set.univ) ∧
      Semigroup.Loc A (fun _ ↦ Set.univ) ⊆
        Set.range fun X : PowerSemigroup S ↦
          PowerSemigroup.singleton e * X * PowerSemigroup.singleton e := by
  have hee : e * e = e := mem_idempotents_iff.mp he
  have heA : e ∈ idemStab he := ⟨hee, hee⟩
  obtain ⟨hAA, hlLoc⟩ := exists_idempotent_mem_lLoc_powerSemigroup he
  obtain ⟨_, hlLoc_op⟩ := exists_idempotent_mem_lLoc_powerSemigroup (mem_idempotents_op_iff.mpr he)
  have hA_op : PowerSemigroup.opMulEquiv (idemStab (mem_idempotents_op_iff.mpr he)) =
      MulOpposite.op (idemStab he) := MulOpposite.unop_injective <| PowerSemigroup.ext fun x ↦ by
    rw [PowerSemigroup.mem_unop_opMulEquiv, MulOpposite.unop_op, mem_idemStab, mem_idemStab,
      ← MulOpposite.op_mul, ← MulOpposite.op_mul, MulOpposite.op_inj, MulOpposite.op_inj, and_comm]
  have hrLoc : PowerSemigroup.singleton e ∈ Semigroup.rLoc (idemStab he) (fun _ ↦ Set.univ) := by
    have h1 := (MulEquiv.mem_lLoc_iff PowerSemigroup.opMulEquiv).mpr hlLoc_op
    rw [PowerSemigroup.opMulEquiv_singleton, MulOpposite.unop_op, hA_op,
      Set.image_univ_of_surjective PowerSemigroup.opMulEquiv.surjective] at h1
    have h2 : (fun y : (PowerSemigroup S)ᵐᵒᵖ ↦
        MulOpposite.op '' (fun _ : PowerSemigroup S ↦ (Set.univ : Set (PowerSemigroup S)))
          y.unop) = fun _ ↦ Set.univ :=
      funext fun _ ↦ Set.image_univ_of_surjective MulOpposite.op_surjective
    exact Semigroup.op_mem_lLoc_iff_mem_rLoc.mp (h2 ▸ h1)
  refine ⟨idemStab he, hAA, ⟨hlLoc, hrLoc⟩, fun X hX ↦ ⟨X, ?_⟩⟩
  dsimp only
  let TTop : Subsemigroup (PowerSemigroup S) := ⊤
  let A_top : TTop := ⟨idemStab he, trivial⟩; let X_top : TTop := ⟨X, trivial⟩
  have hX_lLoc : X_top ∈ Semigroup.lLoc A_top (fun _ ↦ Set.univ) :=
    Semigroup.mem_lLoc_univ_iff.mpr ⟨Subtype.ext (Semigroup.mem_lLoc_univ_iff.mp hX.1).1,
      fun Z hAZ ↦ Subtype.ext ((Semigroup.mem_lLoc_univ_iff.mp hX.1).2 Z.val
        (congrArg Subtype.val hAZ))⟩
  have hX_rLoc : X_top ∈ Semigroup.rLoc A_top (fun _ ↦ Set.univ) :=
    Semigroup.mem_rLoc_univ_iff.mpr ⟨Subtype.ext (Semigroup.mem_rLoc_univ_iff.mp hX.2).1,
      fun Z hZA ↦ Subtype.ext ((Semigroup.mem_rLoc_univ_iff.mp hX.2).2 Z.val
        (congrArg Subtype.val hZA))⟩
  have hher_top : ∀ Z : TTop,
      PowerSemigroup.IsHereditary (Subtype.val '' (fun _ : TTop ↦ (Set.univ : Set TTop)) Z) :=
    fun _ _ _ _ _ ↦ ⟨⟨_, trivial⟩, trivial, rfl⟩
  rw [PowerSemigroup.mul_eq_self_of_mem_lLoc hher_top (Subtype.ext hAA) hX_lLoc
      (PowerSemigroup.singleton_le_of_mem heA) le_rfl,
    PowerSemigroup.mul_eq_self_of_mem_rLoc hher_top (Subtype.ext hAA) hX_rLoc
      (PowerSemigroup.singleton_le_of_mem heA) le_rfl]

end UniversalLocalizer

end InverseSemigroup

namespace Semigroup

section RegularHomExtraction

/-- **Homomorphism extraction on regular semigroups**: if `H` is regular, `D` is a subsemigroup
of `PowerSemigroup H` containing all singletons, and `Φ : D →ₙ* PowerSemigroup K` sends every
idempotent singleton to a singleton, then `Φ` sends every singleton `singleton x` to
`singleton (g x)` for a semigroup homomorphism `g : H →ₙ* K` (which is injective if `Φ` is). -/
public theorem exists_hom_singleton_of_isRegular {H K : Type*} [Semigroup H] [Semigroup K]
    (hH : IsRegular H) {D : Subsemigroup (PowerSemigroup H)}
    (hsingle : ∀ x : H, PowerSemigroup.singleton x ∈ D)
    (Φ : D →ₙ* PowerSemigroup K)
    (hidem : ∀ e ∈ InverseSemigroup.idempotents H,
      ∃ k : K, Φ ⟨PowerSemigroup.singleton e, hsingle e⟩ = PowerSemigroup.singleton k) :
    ∃ g : H →ₙ* K, (∀ x : H,
      Φ ⟨PowerSemigroup.singleton x, hsingle x⟩ = PowerSemigroup.singleton (g x)) ∧
      (Function.Injective Φ → Function.Injective g) := by
  have mk_mul : ∀ a b : H, (⟨PowerSemigroup.singleton a, hsingle a⟩ : D) *
      ⟨PowerSemigroup.singleton b, hsingle b⟩ =
      ⟨PowerSemigroup.singleton (a * b), hsingle (a * b)⟩ :=
    fun a b ↦ Subtype.ext (PowerSemigroup.singleton_mul_singleton a b)
  have hsingleton : ∀ x : H,
      ∃ k : K, Φ ⟨PowerSemigroup.singleton x, hsingle x⟩ = PowerSemigroup.singleton k := by
    intro x
    obtain ⟨y, hy⟩ := isVonNeumannRegularElem_iff_exists_isSemigroupInverse.mp (hH x)
    obtain ⟨k₁, hk₁⟩ := hidem (x * y)
      (InverseSemigroup.mem_idempotents_iff.mpr hy.mul_right_idempotent)
    obtain ⟨k₂, hk₂⟩ := hidem (y * x)
      (InverseSemigroup.mem_idempotents_iff.mpr hy.mul_left_idempotent)
    refine PowerSemigroup.singleton_of_mul_singleton
      (B := Φ ⟨PowerSemigroup.singleton y, hsingle y⟩) ?_
      ⟨k₁, by rw [← map_mul, mk_mul, hk₁]⟩ ⟨k₂, by rw [← map_mul, mk_mul, hk₂]⟩
    rw [← map_mul, ← map_mul, mk_mul, mk_mul, (isSemigroupInverse_iff.mp hy).1]
  let g : H → K := fun x ↦ Classical.choose (hsingleton x)
  have hg : ∀ x : H,
      Φ ⟨PowerSemigroup.singleton x, hsingle x⟩ = PowerSemigroup.singleton (g x) :=
    fun x ↦ Classical.choose_spec (hsingleton x)
  refine ⟨⟨g, fun x y ↦ PowerSemigroup.singleton_inj.mp ?_⟩, hg, fun hΦ x y hxy ↦ ?_⟩
  · rw [← PowerSemigroup.singleton_mul_singleton, ← hg x, ← hg y, ← map_mul, mk_mul, hg]
  · exact PowerSemigroup.singleton_inj.mp (Subtype.ext_iff.mp
      (hΦ ((hg x).trans ((congrArg PowerSemigroup.singleton hxy).trans (hg y).symm))))

end RegularHomExtraction

end Semigroup

section SharpnessExamples

private inductive OrthZero : Type
  | zero | left | right
  deriving DecidableEq

private def orthZeroMul : OrthZero → OrthZero → OrthZero
  | .left, .left => .left
  | .right, .right => .right
  | _, _ => .zero

private instance : InverseSemigroup OrthZero where
  mul := orthZeroMul
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  star x := x
  star_involutive _ := rfl
  star_mul a b := by cases a <;> cases b <;> rfl
  mul_star_mul_self x := by cases x <;> rfl
  comm_of_idempotent {a b} _ _ := by cases a <;> cases b <;> rfl

private inductive MinThree : Type
  | zero | one | two
  deriving DecidableEq

private def minThreeMul : MinThree → MinThree → MinThree
  | .zero, _ | _, .zero => .zero
  | .one, _ | _, .one => .one
  | .two, .two => .two

private instance : Semigroup MinThree where
  mul := minThreeMul
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl

private inductive TransFour : Type
  | alpha | c0 | c1 | c2
  deriving DecidableEq

private def transFourMul : TransFour → TransFour → TransFour
  | .alpha, .alpha => .alpha
  | .alpha, .c0 | .alpha, .c2 => .c0
  | .alpha, .c1 => .c1
  | .c0, _ => .c0
  | .c1, _ => .c1
  | .c2, _ => .c2

private instance : Semigroup TransFour where
  mul := transFourMul
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl

/-- **Sharpness witness (necessity of union-closure of `D`)**: there exist a semigroup `S`, a
hereditary subsemigroup `D : Subsemigroup (PowerSemigroup S)`, and an idempotent `A : D` such
that `Subtype.val '' Semigroup.lLoc A (fun _ ↦ Set.univ)` is not hereditary. -/
public theorem PowerSemigroup.exists_not_isHereditary_lLoc_not_unionClosed :
    ∃ (S : Type) (_ : Semigroup S) (D : Subsemigroup (PowerSemigroup S)) (A : D),
      PowerSemigroup.IsHereditary (D : Set (PowerSemigroup S)) ∧
        A * A = A ∧
        ¬ PowerSemigroup.IsHereditary (Subtype.val '' Semigroup.lLoc A (fun _ ↦ Set.univ)) := by
  let X01 : PowerSemigroup TransFour := ⟨{TransFour.c0, TransFour.c1}, ⟨TransFour.c0, by simp⟩⟩
  let sA : PowerSemigroup TransFour := singleton TransFour.alpha
  let s0 : PowerSemigroup TransFour := singleton TransFour.c0
  let s1 : PowerSemigroup TransFour := singleton TransFour.c1
  let s2 : PowerSemigroup TransFour := singleton TransFour.c2
  have ha0 : TransFour.alpha * TransFour.c0 = TransFour.c0 := rfl
  have ha1 : TransFour.alpha * TransFour.c1 = TransFour.c1 := rfl
  have hc0 : ∀ x : TransFour, TransFour.c0 * x = TransFour.c0 := fun x ↦ by cases x <;> rfl
  have hc1 : ∀ x : TransFour, TransFour.c1 * x = TransFour.c1 := fun x ↦ by cases x <;> rfl
  have hc2 : ∀ x : TransFour, TransFour.c2 * x = TransFour.c2 := fun x ↦ by cases x <;> rfl
  have hAA' : sA * sA = sA := by rw [singleton_mul_singleton]; rfl
  have hA0 : sA * s0 = s0 := by rw [singleton_mul_singleton]; rfl
  have hA1 : sA * s1 = s1 := by rw [singleton_mul_singleton]; rfl
  have hA2 : sA * s2 = s0 := by rw [singleton_mul_singleton]; rfl
  have hAX01 : sA * X01 = X01 := ext fun w ↦ by
    rw [mem_mul]
    exact ⟨fun ⟨a, ha, u, hu, hau⟩ ↦ by
        rw [mem_singleton_iff.mp ha] at hau
        rcases hu with rfl | rfl
        · rw [← hau, ha0]; exact Or.inl rfl
        · rw [← hau, ha1]; exact Or.inr rfl,
      fun hw ↦ by
        rcases hw with rfl | rfl
        · exact ⟨TransFour.alpha, rfl, TransFour.c0, Or.inl rfl, ha0⟩
        · exact ⟨TransFour.alpha, rfl, TransFour.c1, Or.inr rfl, ha1⟩⟩
  have hc0_mul : ∀ V : PowerSemigroup TransFour, s0 * V = s0 := fun V ↦ ext fun w ↦ by
    rw [mem_mul, mem_singleton_iff]
    exact ⟨fun ⟨a, ha, u, _, haw⟩ ↦ haw ▸ (mem_singleton_iff.mp ha) ▸ hc0 u,
      fun hw ↦ by obtain ⟨v, hv⟩ := V.coe_nonempty; exact ⟨TransFour.c0, rfl, v, hv, hw ▸ hc0 v⟩⟩
  have hc1_mul : ∀ V : PowerSemigroup TransFour, s1 * V = s1 := fun V ↦ ext fun w ↦ by
    rw [mem_mul, mem_singleton_iff]
    exact ⟨fun ⟨a, ha, u, _, haw⟩ ↦ haw ▸ (mem_singleton_iff.mp ha) ▸ hc1 u,
      fun hw ↦ by obtain ⟨v, hv⟩ := V.coe_nonempty; exact ⟨TransFour.c1, rfl, v, hv, hw ▸ hc1 v⟩⟩
  have hc2_mul : ∀ V : PowerSemigroup TransFour, s2 * V = s2 := fun V ↦ ext fun w ↦ by
    rw [mem_mul, mem_singleton_iff]
    exact ⟨fun ⟨a, ha, u, _, haw⟩ ↦ haw ▸ (mem_singleton_iff.mp ha) ▸ hc2 u,
      fun hw ↦ by obtain ⟨v, hv⟩ := V.coe_nonempty; exact ⟨TransFour.c2, rfl, v, hv, hw ▸ hc2 v⟩⟩
  have hX01_mul : ∀ V : PowerSemigroup TransFour, X01 * V = X01 := fun V ↦ ext fun w ↦ by
    rw [mem_mul]
    exact ⟨fun ⟨a, ha, u, _, haw⟩ ↦ by
        rcases ha with rfl | rfl
        · rw [← haw, hc0 u]; exact Or.inl rfl
        · rw [← haw, hc1 u]; exact Or.inr rfl,
      fun hw ↦ by
        obtain ⟨v, hv⟩ := V.coe_nonempty
        rcases hw with rfl | rfl
        · exact ⟨TransFour.c0, Or.inl rfl, v, hv, hc0 v⟩
        · exact ⟨TransFour.c1, Or.inr rfl, v, hv, hc1 v⟩⟩
  let D : Subsemigroup (PowerSemigroup TransFour) :=
    { carrier := {sA, s0, s1, s2, X01}
      mul_mem' := by
        intro U V hU hV
        rcases hU with rfl | rfl | rfl | rfl | rfl
        · rcases hV with rfl | rfl | rfl | rfl | rfl
          · rw [hAA']; exact Or.inl rfl
          · rw [hA0]; exact Or.inr (Or.inl rfl)
          · rw [hA1]; exact Or.inr (Or.inr (Or.inl rfl))
          · rw [hA2]; exact Or.inr (Or.inl rfl)
          · rw [hAX01]; exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
        · rw [hc0_mul V]; exact Or.inr (Or.inl rfl)
        · rw [hc1_mul V]; exact Or.inr (Or.inr (Or.inl rfl))
        · rw [hc2_mul V]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · rw [hX01_mul V]; exact Or.inr (Or.inr (Or.inr (Or.inr rfl))) }
  have sub_singleton : ∀ {a : TransFour} {Y : PowerSemigroup TransFour},
      Y ≤ singleton a → Y = singleton a := by
    intro a Y hYa
    exact ext fun w ↦ ⟨fun hw ↦ hYa hw, fun hw ↦ by
      obtain ⟨z, hz⟩ := Y.coe_nonempty
      rw [mem_singleton_iff.mp hw, ← mem_singleton_iff.mp (hYa hz)]; exact hz⟩
  have hD_her : PowerSemigroup.IsHereditary (D : Set (PowerSemigroup TransFour)) := by
    intro U Y hU hYU
    rcases hU with rfl | rfl | rfl | rfl | rfl
    · exact (sub_singleton hYU) ▸ Or.inl rfl
    · exact (sub_singleton hYU) ▸ Or.inr (Or.inl rfl)
    · exact (sub_singleton hYU) ▸ Or.inr (Or.inr (Or.inl rfl))
    · exact (sub_singleton hYU) ▸ Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · by_cases h0 : TransFour.c0 ∈ Y <;> by_cases h1 : TransFour.c1 ∈ Y
      · have heq : Y = X01 := ext fun w ↦ ⟨fun hw ↦ hYU hw, fun hw ↦ by
          rcases hw with rfl | rfl <;> assumption⟩
        exact heq ▸ Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · have heq : Y = s0 := ext fun w ↦
          ⟨fun hw ↦ by
              rcases hYU hw with h | h
              · exact h
              · exact absurd (mem_singleton_iff.mp h ▸ hw) h1,
           fun hw ↦ (mem_singleton_iff.mp hw) ▸ h0⟩
        exact heq ▸ Or.inr (Or.inl rfl)
      · have heq : Y = s1 := ext fun w ↦
          ⟨fun hw ↦ by
              rcases hYU hw with h | h
              · exact absurd (mem_singleton_iff.mp h ▸ hw) h0
              · exact h,
           fun hw ↦ (mem_singleton_iff.mp hw) ▸ h1⟩
        exact heq ▸ Or.inr (Or.inr (Or.inl rfl))
      · exfalso; obtain ⟨z, hz⟩ := Y.coe_nonempty
        rcases hYU hz with h | h
        · exact h0 (mem_singleton_iff.mp h ▸ hz)
        · exact h1 (mem_singleton_iff.mp h ▸ hz)
  let A : D := ⟨sA, Or.inl rfl⟩
  let X : D := ⟨X01, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
  let Y : D := ⟨s0, Or.inr (Or.inl rfl)⟩
  let Z₂ : D := ⟨s2, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
  have h1_X01 : TransFour.c1 ∈ X01 := Or.inr rfl
  have h0_X01 : TransFour.c0 ∈ X01 := Or.inl rfl
  have hX_loc : X ∈ Semigroup.lLoc A (fun _ ↦ Set.univ) := by
    refine Semigroup.mem_lLoc_univ_iff.mpr ⟨Subtype.ext hAX01, ?_⟩
    rintro ⟨Z, hZ⟩ hAZ
    have hZ' : sA * Z = X01 := congrArg Subtype.val hAZ
    rcases hZ with rfl | rfl | rfl | rfl | rfl
    · rw [hAA'] at hZ'; exact absurd (mem_singleton_iff.mp (hZ'.symm ▸ h1_X01)) (by decide)
    · rw [hA0] at hZ'; exact absurd (mem_singleton_iff.mp (hZ'.symm ▸ h1_X01)) (by decide)
    · rw [hA1] at hZ'; exact absurd (mem_singleton_iff.mp (hZ'.symm ▸ h0_X01)) (by decide)
    · rw [hA2] at hZ'; exact absurd (mem_singleton_iff.mp (hZ'.symm ▸ h1_X01)) (by decide)
    · rfl
  refine ⟨TransFour, inferInstance, D, A, hD_her, Subtype.ext hAA', fun hher ↦ ?_⟩
  obtain ⟨Y', hY', hY'_eq⟩ := hher ⟨X, hX_loc, rfl⟩ (fun w hw ↦ (mem_singleton_iff.mp hw) ▸ h0_X01)
  have hYY' : Y' = Y := Subtype.ext hY'_eq
  have hAZ₂ : A * Z₂ = Y' := hYY'.symm ▸ Subtype.ext hA2
  have hne : Z₂ ≠ Y' := fun h ↦ absurd (congrArg Subtype.val (h.trans hYY'))
    (by simp [Z₂, Y, s2, s0, singleton_inj])
  exact hne ((Semigroup.mem_lLoc_univ_iff.mp hY').2 Z₂ hAZ₂)

/-- **Sharpness witness (necessity of gauge monotonicity)**: there exist a semigroup `S`, an
idempotent `A : PowerSemigroup S`, and a gauge `θ : PowerSemigroup S → Set (PowerSemigroup S)`
such that `θ X` is hereditary, union-closed, and contains `X` for every `X`, yet
`Semigroup.lLoc A θ` is not hereditary. -/
public theorem PowerSemigroup.exists_not_isHereditary_lLoc_nonmonotone :
    ∃ (S : Type) (_ : Semigroup S) (A : PowerSemigroup S)
      (θ : PowerSemigroup S → Set (PowerSemigroup S)),
      A * A = A ∧
        (∀ X : PowerSemigroup S,
          PowerSemigroup.IsHereditary (θ X) ∧ PowerSemigroup.IsUnionClosed (θ X) ∧ X ∈ θ X) ∧
        ¬ PowerSemigroup.IsHereditary (Semigroup.lLoc A θ) := by
  let A : PowerSemigroup MinThree := singleton MinThree.one
  let θ : PowerSemigroup MinThree → Set (PowerSemigroup MinThree) := fun Z ↦
    if Z = A then {W | (W : Set MinThree) ⊆ {MinThree.one, MinThree.two}} else {W | W ≤ Z}
  have hθ_props : ∀ X : PowerSemigroup MinThree,
      PowerSemigroup.IsHereditary (θ X) ∧ PowerSemigroup.IsUnionClosed (θ X) ∧ X ∈ θ X := by
    intro X; by_cases hXA : X = A
    · refine ⟨fun W₁ W₂ hW₁ hle ↦ ?_, fun W₁ W₂ hW₁ hW₂ ↦ ?_, ?_⟩
      · simp only [θ, hXA, ↓reduceIte, Set.mem_ofPred_eq] at hW₁ ⊢
        exact Set.Subset.trans hle hW₁
      · simp only [θ, hXA, ↓reduceIte, Set.mem_ofPred_eq] at hW₁ hW₂ ⊢
        exact Set.union_subset hW₁ hW₂
      · simp only [θ, hXA, ↓reduceIte, Set.mem_ofPred_eq]
        exact fun w hw ↦ by rw [mem_singleton_iff.mp hw]; exact Or.inl rfl
    · refine ⟨fun W₁ W₂ hW₁ hle ↦ ?_, fun W₁ W₂ hW₁ hW₂ ↦ ?_, ?_⟩
      · simp only [θ, hXA, ↓reduceIte, Set.mem_ofPred_eq] at hW₁ ⊢; exact le_trans hle hW₁
      · simp only [θ, hXA, ↓reduceIte, Set.mem_ofPred_eq] at hW₁ hW₂ ⊢
        exact PowerSemigroup.union_le hW₁ hW₂
      · simp only [θ, hXA, ↓reduceIte, Set.mem_ofPred_eq]; exact le_rfl
  let X : PowerSemigroup MinThree := ⟨{MinThree.zero, MinThree.one}, ⟨MinThree.zero, by simp⟩⟩
  have hXA : X ≠ A := fun h ↦ by
    have h0 : MinThree.zero ∈ A := h ▸ Or.inl rfl
    exact absurd (mem_singleton_iff.mp h0) (by decide)
  have h10 : MinThree.one * MinThree.zero = MinThree.zero := rfl
  have h11 : MinThree.one * MinThree.one = MinThree.one := rfl
  have h12 : MinThree.one * MinThree.two = MinThree.one := rfl
  have hAX : A * X = X := ext fun w ↦ by
    rw [mem_mul]
    exact ⟨fun ⟨a, ha, u, hu, hau⟩ ↦ by
        rw [mem_singleton_iff.mp ha] at hau
        rcases hu with rfl | rfl
        · rw [← hau, h10]; exact Or.inl rfl
        · rw [← hau, h11]; exact Or.inr rfl,
      fun hw ↦ by
        rcases hw with rfl | rfl
        · exact ⟨MinThree.one, rfl, MinThree.zero, Or.inl rfl, h10⟩
        · exact ⟨MinThree.one, rfl, MinThree.one, Or.inr rfl, h11⟩⟩
  have hX_loc : X ∈ Semigroup.lLoc A θ := by
    refine Semigroup.mem_lLoc_iff.mpr ⟨(hθ_props X).2.2, hAX, fun W hWX hAW ↦ ?_⟩
    simp only [θ, hXA, ↓reduceIte, Set.mem_ofPred_eq] at hWX
    refine le_antisymm hWX fun w hw ↦ ?_
    obtain ⟨a, ha, u, hu, hau⟩ := mem_mul.mp (hAW.symm ▸ hw)
    rw [mem_singleton_iff.mp ha] at hau
    rcases hw with h | h
    · rw [h] at hau
      rcases u with rfl | rfl | rfl
      · exact h ▸ hu
      · rw [h11] at hau; exact absurd hau (by decide)
      · rw [h12] at hau; exact absurd hau (by decide)
    · rw [h] at hau
      have huX := hWX hu
      rcases u with rfl | rfl | rfl
      · rw [h10] at hau; exact absurd hau (by decide)
      · exact h ▸ hu
      · exfalso; rcases huX with h' | h' <;> cases h'
  have hAA : A * A = A := by rw [singleton_mul_singleton, h11]
  refine ⟨MinThree, inferInstance, A, θ, hAA, hθ_props, fun hher ↦ ?_⟩
  have hAX_le : A ≤ X := fun w hw ↦ by rw [mem_singleton_iff.mp hw]; exact Or.inr rfl
  have hA_loc := hher hX_loc hAX_le
  have hA2 : A * singleton MinThree.two = A := by rw [singleton_mul_singleton, h12]
  have h2_mem : singleton MinThree.two ∈ θ A := by
    simp only [θ, ↓reduceIte, Set.mem_ofPred_eq]
    exact fun w hw ↦ by rw [mem_singleton_iff.mp hw]; exact Or.inr rfl
  exact absurd ((Semigroup.mem_lLoc_iff.mp hA_loc).2.2 (singleton MinThree.two) h2_mem hA2)
    (by simp [A, singleton_inj])

/-- **Sharpness witness (strict inclusion in two-sided localizers)**: there exist a commutative
inverse semigroup `S` and an idempotent `e ∈ idempotents S` such that for every
`A : PowerSemigroup S`, `Semigroup.Loc A (fun _ ↦ Set.univ) ≠
  Set.range fun X : PowerSemigroup S ↦
    PowerSemigroup.singleton e * X * PowerSemigroup.singleton e`. -/
public theorem InverseSemigroup.exists_commInverseSemigroup_Loc_strict_subset :
    ∃ (S : Type) (_ : InverseSemigroup S) (e : S),
      (∀ a b : S, a * b = b * a) ∧
        e ∈ idempotents S ∧
        ∀ A : PowerSemigroup S,
          Semigroup.Loc A (fun _ ↦ Set.univ) ≠
            Set.range fun X : PowerSemigroup S ↦
              PowerSemigroup.singleton e * X * PowerSemigroup.singleton e := by
  refine ⟨OrthZero, inferInstance, OrthZero.left,
    fun a b ↦ by cases a <;> cases b <;> rfl,
    mem_idempotents_iff.mpr (rfl : OrthZero.left * OrthZero.left = OrthZero.left), fun A heq ↦ ?_⟩
  have h_zero_range : PowerSemigroup.singleton OrthZero.zero ∈
      Set.range fun X : PowerSemigroup OrthZero ↦
        PowerSemigroup.singleton OrthZero.left * X * PowerSemigroup.singleton OrthZero.left :=
    ⟨PowerSemigroup.singleton OrthZero.zero, by
      simp only [PowerSemigroup.singleton_mul_singleton]; rfl⟩
  have h_left_range : PowerSemigroup.singleton OrthZero.left ∈
      Set.range fun X : PowerSemigroup OrthZero ↦
        PowerSemigroup.singleton OrthZero.left * X * PowerSemigroup.singleton OrthZero.left :=
    ⟨PowerSemigroup.singleton OrthZero.left, by
      simp only [PowerSemigroup.singleton_mul_singleton]; rfl⟩
  have h_zero_loc : PowerSemigroup.singleton OrthZero.zero ∈ Semigroup.Loc A (fun _ ↦ Set.univ) :=
    heq ▸ h_zero_range
  have h_left_loc : PowerSemigroup.singleton OrthZero.left ∈ Semigroup.Loc A (fun _ ↦ Set.univ) :=
    heq ▸ h_left_range
  have h0l : OrthZero.zero * OrthZero.left = OrthZero.zero := rfl
  have hrl : OrthZero.right * OrthZero.left = OrthZero.zero := rfl
  have hA_eq : A = PowerSemigroup.singleton OrthZero.left := by
    have hAL := (Semigroup.mem_lLoc_univ_iff.mp h_left_loc.1).1
    refine PowerSemigroup.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have hxl := PowerSemigroup.mem_singleton_iff.mp
        ((SetLike.ext_iff.mp hAL (x * OrthZero.left)).mp
          (PowerSemigroup.mem_mul.mpr ⟨x, hx, OrthZero.left, rfl, rfl⟩))
      rcases x with _ | _ | _
      · rw [h0l] at hxl; exact absurd hxl (by decide)
      · exact rfl
      · rw [hrl] at hxl; exact absurd hxl (by decide)
    · obtain ⟨a, ha, w, hw, hal⟩ := PowerSemigroup.mem_mul.mp
        ((SetLike.ext_iff.mp hAL OrthZero.left).mpr rfl)
      rw [PowerSemigroup.mem_singleton_iff.mp hw] at hal
      rcases a with _ | _ | _
      · rw [h0l] at hal; exact absurd hal (by decide)
      · exact (PowerSemigroup.mem_singleton_iff.mp hx) ▸ ha
      · rw [hrl] at hal; exact absurd hal (by decide)
  have h_mul_eq : A * PowerSemigroup.singleton OrthZero.right =
      PowerSemigroup.singleton OrthZero.zero := by
    rw [hA_eq, PowerSemigroup.singleton_mul_singleton]; rfl
  have h_uniq := (Semigroup.mem_lLoc_univ_iff.mp h_zero_loc.1).2
    (PowerSemigroup.singleton OrthZero.right) h_mul_eq
  exact absurd (PowerSemigroup.singleton_inj.mp h_uniq) (by decide)

/-- Concrete example on `BrandtSemigroup (Multiplicative ℤ) (Fin 2)` exhibiting a nonzero
idempotent `e` and an idempotent `A : PowerSemigroup _` satisfying
`InverseSemigroup.exists_idempotent_mem_Loc_powerSemigroup`. -/
public theorem InverseSemigroup.exists_nontrivial_brandt_localizer :
    ∃ (e : Semigroup.BrandtSemigroup (Multiplicative ℤ) (Fin 2))
      (A : PowerSemigroup (Semigroup.BrandtSemigroup (Multiplicative ℤ) (Fin 2))),
      e ≠ 0 ∧ e ∈ idempotents (Semigroup.BrandtSemigroup (Multiplicative ℤ) (Fin 2)) ∧
        A * A = A ∧
        PowerSemigroup.singleton e ∈ Semigroup.Loc A (fun _ ↦ Set.univ) ∧
        Semigroup.Loc A (fun _ ↦ Set.univ) ⊆
          Set.range fun X : PowerSemigroup
              (Semigroup.BrandtSemigroup (Multiplicative ℤ) (Fin 2)) ↦
            PowerSemigroup.singleton e * X * PowerSemigroup.singleton e := by
  let e : Semigroup.BrandtSemigroup (Multiplicative ℤ) (Fin 2) :=
    Semigroup.BrandtSemigroup.idem (0 : Fin 2)
  obtain ⟨A, hAA, hLoc, hrange⟩ :=
    exists_idempotent_mem_Loc_powerSemigroup (Semigroup.BrandtSemigroup.idem_mem_idempotents
      (G := Multiplicative ℤ) (0 : Fin 2))
  exact ⟨e, A, Semigroup.BrandtSemigroup.idem_ne_zero (0 : Fin 2),
    Semigroup.BrandtSemigroup.idem_mem_idempotents (0 : Fin 2), hAA, hLoc, hrange⟩

end SharpnessExamples
