module

public import PaperLib.Algebra.Group.InverseSemigroup
public import Mathlib.Algebra.Group.Int.TypeTags
public import Mathlib.CategoryTheory.Endomorphism

/-!
# Algebraic Partial Groupoids (Lawson and Renault Formulations)

Single-sorted algebraic theory of groupoids (Lawson 1998, Ch. 3; Renault 1980, Def. 1.1;
Ávila–Marín–Pinedo, `arXiv:1905.09389`, §§2–3): Lawson `PartialGroupoid`, `Comp`, `mul`,
`IsIdentity`, unique `dom`/`ran`/`inv`, `comp_iff_dom_eq_ran` ($\exists g h \iff d(g) = r(h)$),
cancellation, `inv_mul`, five identity characterizations, `equivRenaultGroupoid` with
`RenaultGroupoid` ((G1)–(G4)), `IsotropyGroup` (`Group`) and `isotropyBundle`, morphisms (`IsHom`,
`IsStrongHom`, `ker`, `Hom`, `StrongHom`, `Iso`), constructors (`empty`, `ofGroup`, `pair` with
$(y, z)(x, y) = (x, z)$ and strong `anchor` of kernel $\mathrm{Iso}(\mathcal{G})$, `prod`, `sigma`,
`ofInverseSemigroup`), bridge with `CategoryTheory.Groupoid`, and `[Nontrivial]` witnesses.

## Main declarations
`IsPartialIdentity`, `PartialGroupoid`, `RenaultGroupoid`, `PartialGroupoid.equivRenaultGroupoid`,
`PartialGroupoid.Comp`, `PartialGroupoid.mul`, `PartialGroupoid.IsIdentity`, `PartialGroupoid.dom`,
`PartialGroupoid.identities`, `PartialGroupoid.ran`, `PartialGroupoid.inv`, `PartialGroupoid.ker`,
`PartialGroupoid.comp_iff_dom_eq_ran`, `PartialGroupoid.inv_unique`, `PartialGroupoid.inv_mul`,
`PartialGroupoid.isotropySet`, `PartialGroupoid.IsotropyGroup`, `PartialGroupoid.isotropyBundle`,
`PartialGroupoid.IsHom`, `PartialGroupoid.IsStrongHom`, `PartialGroupoid.Hom`,
`PartialGroupoid.StrongHom`, `PartialGroupoid.Iso`, `PartialGroupoid.empty`, `PartialGroupoid.prod`,
`PartialGroupoid.ofGroup`, `PartialGroupoid.pair`, `PartialGroupoid.anchor`,
`PartialGroupoid.sigma`, `PartialGroupoid.ofInverseSemigroup`, `PartialGroupoid.toCatGroupoid`,
`PartialGroupoid.ofCatGroupoid`, `PartialGroupoid.isotropyGroupMulEquivEnd`,
`PartialGroupoid.isotropyGroupMulEquivAut`, `PartialGroupoid.ofCatGroupoidIdentitiesEquiv`,
`PartialGroupoid.ofCatGroupoidIsotropyMulEquivEnd`, `PartialGroupoid.isoOfCatGroupoidToCatGroupoid`.

##;
`arXiv:1905.09389` Section 2 (Defs. 2.1–2.2, Props. 2.5–2.12), Section 3, and Example 3.13.
-/

@[expose] public section

namespace CategoryTheory
universe u v w

/-! ### Core Lawson Partial Groupoid Structure -/

/-- Raw identity predicate for `mul? : G → G → Option G`. -/
def IsPartialIdentity {G : Type u} (mul? : G → G → Option G) (e : G) : Prop :=
  (∀ g, (mul? e g).isSome → mul? e g = some g) ∧ (∀ g, (mul? g e).isSome → mul? g e = some g)

/-- Single-sorted algebraic *partial groupoid* on `G` (Lawson 1998, Ch. 3). -/
@[ext] structure PartialGroupoid (G : Type u) where
  /-- Partial binary multiplication, returning `none` when undefined. -/ mul? : G → G → Option G
  /-- Partial associativity: `g(hl) = (gh)l` as `Option G`. -/
  mul?_assoc : ∀ g h l : G, (mul? h l).bind (mul? g ·) = (mul? g h).bind (mul? · l)
  /-- Associative composability: `g(hl)` is defined iff `gh` and `hl` are defined. -/
  comp_assoc_iff :
    ∀ g h l : G, ((mul? h l).bind (mul? g ·)).isSome ↔ (mul? g h).isSome ∧ (mul? h l).isSome
  /-- Every element admits a left identity `r(g)` and a right identity `d(g)`. -/
  exists_left_right_id : ∀ g : G, (∃ e : G, IsPartialIdentity mul? e ∧ mul? e g = some g) ∧
    (∃ e : G, IsPartialIdentity mul? e ∧ mul? g e = some g)
  /-- Every element admits an inverse `g'` such that `g'g` and `gg'` are identities. -/
  exists_inv : ∀ g : G, ∃ g' : G, (∃ e : G, IsPartialIdentity mul? e ∧ mul? g' g = some e) ∧
    (∃ f : G, IsPartialIdentity mul? f ∧ mul? g g' = some f)

namespace PartialGroupoid
section Basic
variable {G : Type u} (𝒢 : PartialGroupoid G)

/-- Composability predicate: `𝒢.Comp g h` asserts that `𝒢.mul? g h` is defined. -/
def Comp (g h : G) : Prop := (𝒢.mul? g h).isSome

lemma comp_def (g h : G) : 𝒢.Comp g h = ((𝒢.mul? g h).isSome = true) := rfl

@[grind =] lemma comp_iff_isSome {g h : G} : 𝒢.Comp g h ↔ (𝒢.mul? g h).isSome := Iff.rfl

lemma comp_iff_exists_mul?_eq_some {g h : G} :
    𝒢.Comp g h ↔ ∃ x, 𝒢.mul? g h = some x := Option.isSome_iff_exists

/-- Totalized product `g * h` on composable pairs `g, h`. -/
def mul (g h : G) (hgh : 𝒢.Comp g h) : G := (𝒢.mul? g h).get hgh

lemma mul?_eq_some {g h : G} (hgh : 𝒢.Comp g h) :
    𝒢.mul? g h = some (𝒢.mul g h hgh) := (Option.some_get hgh).symm

lemma mul?_eq_some_iff {g h x : G} : 𝒢.mul? g h = some x ↔ ∃ hgh, 𝒢.mul g h hgh = x :=
  ⟨fun hx ↦ ⟨by simp [Comp, hx], by simp [mul, hx]⟩,
    fun ⟨hgh, hx⟩ ↦ (𝒢.mul?_eq_some hgh).trans (congrArg some hx)⟩

lemma mul?_eq_none_iff {g h : G} : 𝒢.mul? g h = none ↔ ¬ 𝒢.Comp g h := by simp [Comp]

lemma mem_mul?_iff {g h x : G} : x ∈ 𝒢.mul? g h ↔ ∃ hgh, 𝒢.mul g h hgh = x := 𝒢.mul?_eq_some_iff

lemma mul_eq_of_mul?_eq_some {g h x : G} (hx : 𝒢.mul? g h = some x)
    (hgh : 𝒢.Comp g h := by simp [Comp, hx]) : 𝒢.mul g h hgh = x :=
  Option.some.inj ((𝒢.mul?_eq_some hgh).symm.trans hx)

lemma mul_eq_iff {g h x : G} (hgh : 𝒢.Comp g h) : 𝒢.mul g h hgh = x ↔ 𝒢.mul? g h = some x :=
  ⟨fun hx ↦ (𝒢.mul?_eq_some hgh).trans (congrArg some hx), fun hx ↦ 𝒢.mul_eq_of_mul?_eq_some hx hgh⟩

/-- Option-bind associativity is equivalent to the classical Lawson associativity clause. -/
theorem mul?_assoc_iff (mul? : G → G → Option G) (g h l : G) :
    (mul? h l).bind (mul? g ·) = (mul? g h).bind (mul? · l) ↔
      (((mul? h l).bind (mul? g ·)).isSome ↔ ((mul? g h).bind (mul? · l)).isSome) ∧
        ∀ (h1 : ((mul? h l).bind (mul? g ·)).isSome) (h2 : ((mul? g h).bind (mul? · l)).isSome),
          ((mul? h l).bind (mul? g ·)).get h1 = ((mul? g h).bind (mul? · l)).get h2 := by
  refine ⟨fun heq ↦ ⟨by rw [heq], fun h1 h2 ↦ by grind⟩, fun ⟨hiff, hval⟩ ↦ ?_⟩
  cases ha : (mul? h l).bind (mul? g ·) <;> cases hb : (mul? g h).bind (mul? · l) <;> simp_all

/-- Identity predicate in `𝒢`: `e` satisfies `e * g = g` and `g * e = g` whenever defined. -/
def IsIdentity (e : G) : Prop := IsPartialIdentity 𝒢.mul? e

lemma isIdentity_def (e : G) : 𝒢.IsIdentity e = IsPartialIdentity 𝒢.mul? e := rfl

lemma isIdentity_iff {e : G} : 𝒢.IsIdentity e ↔
    (∀ g, 𝒢.Comp e g → 𝒢.mul? e g = some g) ∧ (∀ g, 𝒢.Comp g e → 𝒢.mul? g e = some g) := Iff.rfl

/-- The set `𝒢₀` of identity elements of `𝒢`. -/
def identities : Set G := {e : G | 𝒢.IsIdentity e}

lemma identities_def : 𝒢.identities = {e : G | 𝒢.IsIdentity e} := rfl

@[simp, grind =] lemma mem_identities_iff {e : G} : e ∈ 𝒢.identities ↔ 𝒢.IsIdentity e := Iff.rfl

lemma mul_left_of_isIdentity {e g : G} (he : 𝒢.IsIdentity e) (heg : 𝒢.Comp e g) :
    𝒢.mul e g heg = g := 𝒢.mul_eq_of_mul?_eq_some (he.1 g heg) heg

lemma mul_right_of_isIdentity {e g : G} (he : 𝒢.IsIdentity e) (hge : 𝒢.Comp g e) :
    𝒢.mul g e hge = g := 𝒢.mul_eq_of_mul?_eq_some (he.2 g hge) hge

lemma comp_assoc_left_iff (g h l : G) :
    ((𝒢.mul? g h).bind (𝒢.mul? · l)).isSome ↔ 𝒢.Comp g h ∧ 𝒢.Comp h l := by
  rw [← 𝒢.mul?_assoc g h l]; exact 𝒢.comp_assoc_iff g h l

lemma comp_mul_right {g h l : G} (hgh : 𝒢.Comp g h) (hhl : 𝒢.Comp h l) :
    𝒢.Comp g (𝒢.mul h l hhl) := by
  simpa [Comp, 𝒢.mul?_eq_some hhl] using (𝒢.comp_assoc_iff g h l).mpr ⟨hgh, hhl⟩

lemma comp_mul_left {g h l : G} (hgh : 𝒢.Comp g h) (hhl : 𝒢.Comp h l) :
    𝒢.Comp (𝒢.mul g h hgh) l := by
  simpa [Comp, 𝒢.mul?_eq_some hgh] using (𝒢.comp_assoc_left_iff g h l).mpr ⟨hgh, hhl⟩

lemma mul?_assoc_some {g h l a b : G} (h1 : 𝒢.mul? g h = some a) (h2 : 𝒢.mul? h l = some b) :
    ∃ z, 𝒢.mul? g b = some z ∧ 𝒢.mul? a l = some z := by
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (by
    simpa [h2] using (𝒢.comp_assoc_iff g h l).mpr ⟨by simp [h1], by simp [h2]⟩)
  exact ⟨z, hz, (by simpa [h1, h2, hz] using (𝒢.mul?_assoc g h l).symm)⟩

/-- Associativity of `PartialGroupoid.mul` on composable triples. -/
theorem mul_assoc {g h l : G} (hgh : 𝒢.Comp g h) (hhl : 𝒢.Comp h l) :
    𝒢.mul g (𝒢.mul h l hhl) (𝒢.comp_mul_right hgh hhl) =
      𝒢.mul (𝒢.mul g h hgh) l (𝒢.comp_mul_left hgh hhl) := Option.some.inj (by
  simpa [𝒢.mul?_eq_some hhl, 𝒢.mul?_eq_some hgh, 𝒢.mul?_eq_some (𝒢.comp_mul_right hgh hhl),
    𝒢.mul?_eq_some (𝒢.comp_mul_left hgh hhl)] using 𝒢.mul?_assoc g h l)

/-! ### Unique Domain, Range, and Inverse -/

/-- Unique right identity (domain) `d(g)` satisfying `g * d(g) = g` and `d(g) = g⁻¹ * g`. -/
noncomputable def dom (g : G) : G := Classical.choose (𝒢.exists_left_right_id g).2

/-- Unique left identity (range) `r(g)` satisfying `r(g) * g = g` and `r(g) = g * g⁻¹`. -/
noncomputable def ran (g : G) : G := Classical.choose (𝒢.exists_left_right_id g).1

/-- Unique partial inverse `g⁻¹` satisfying `g⁻¹ * g = d(g)` and `g * g⁻¹ = r(g)`. -/
noncomputable def inv (g : G) : G := Classical.choose (𝒢.exists_inv g)

@[simp] lemma isIdentity_dom (g : G) : 𝒢.IsIdentity (𝒢.dom g) :=
  (Classical.choose_spec (𝒢.exists_left_right_id g).2).1

@[simp] lemma isIdentity_ran (g : G) : 𝒢.IsIdentity (𝒢.ran g) :=
  (Classical.choose_spec (𝒢.exists_left_right_id g).1).1

lemma dom_mem_identities (g : G) : 𝒢.dom g ∈ 𝒢.identities := 𝒢.isIdentity_dom g

lemma ran_mem_identities (g : G) : 𝒢.ran g ∈ 𝒢.identities := 𝒢.isIdentity_ran g

@[simp, grind =] lemma mul?_dom (g : G) : 𝒢.mul? g (𝒢.dom g) = some g :=
  (Classical.choose_spec (𝒢.exists_left_right_id g).2).2

@[simp, grind =] lemma mul?_ran (g : G) : 𝒢.mul? (𝒢.ran g) g = some g :=
  (Classical.choose_spec (𝒢.exists_left_right_id g).1).2

lemma comp_dom (g : G) : 𝒢.Comp g (𝒢.dom g) := by simp [Comp, 𝒢.mul?_dom g]

lemma comp_ran (g : G) : 𝒢.Comp (𝒢.ran g) g := by simp [Comp, 𝒢.mul?_ran g]

@[simp, grind =] lemma mul_dom (g : G) (h : 𝒢.Comp g (𝒢.dom g) := 𝒢.comp_dom g) :
    𝒢.mul g (𝒢.dom g) h = g := 𝒢.mul_eq_of_mul?_eq_some (𝒢.mul?_dom g) h

@[simp, grind =] lemma mul_ran (g : G) (h : 𝒢.Comp (𝒢.ran g) g := 𝒢.comp_ran g) :
    𝒢.mul (𝒢.ran g) g h = g := 𝒢.mul_eq_of_mul?_eq_some (𝒢.mul?_ran g) h

private lemma eq_of_id_comp_r {g g' e e₁ : G} (he : 𝒢.IsIdentity e) (hm : 𝒢.mul? g' g = some e)
    (he₁ : 𝒢.IsIdentity e₁) (hge₁ : 𝒢.Comp g e₁) : e₁ = e := by
  have ha := 𝒢.mul?_assoc g' g e₁; rw [he₁.2 g hge₁, hm, Option.bind_some, Option.bind_some] at ha
  rw [he.1 e₁ (by simp [← ha, hm])] at ha; exact Option.some.inj (ha.symm.trans hm)

private lemma eq_of_id_comp_l {g g' f f₁ : G} (hf : 𝒢.IsIdentity f) (hm : 𝒢.mul? g g' = some f)
    (hf₁ : 𝒢.IsIdentity f₁) (hf₁g : 𝒢.Comp f₁ g) : f₁ = f := by
  have ha := 𝒢.mul?_assoc f₁ g g'; rw [hm, hf₁.1 g hf₁g, Option.bind_some, Option.bind_some] at ha
  rw [hf.2 f₁ (by simp [ha, hm])] at ha; exact Option.some.inj (ha.trans hm)

/-- Uniqueness of the domain identity: any right identity composable with `g` equals `d(g)`. -/
theorem dom_unique {g e : G} (he : 𝒢.IsIdentity e) (hge : 𝒢.Comp g e) : e = 𝒢.dom g :=
  let ⟨_, he₀, hm⟩ := (Classical.choose_spec (𝒢.exists_inv g)).1
  (𝒢.eq_of_id_comp_r he₀ hm he hge).trans (𝒢.eq_of_id_comp_r he₀ hm (by simp) (𝒢.comp_dom g)).symm

/-- Uniqueness of the range identity: any left identity composable with `g` equals `r(g)`. -/
theorem ran_unique {g e : G} (he : 𝒢.IsIdentity e) (heg : 𝒢.Comp e g) : e = 𝒢.ran g :=
  let ⟨_, hf₀, hm⟩ := (Classical.choose_spec (𝒢.exists_inv g)).2
  (𝒢.eq_of_id_comp_l hf₀ hm he heg).trans (𝒢.eq_of_id_comp_l hf₀ hm (by simp) (𝒢.comp_ran g)).symm

/-- Every element admits a unique right identity `d(g)`. -/
theorem existsUnique_dom (g : G) : ∃! e : G, 𝒢.IsIdentity e ∧ 𝒢.Comp g e :=
  ⟨𝒢.dom g, ⟨by simp, 𝒢.comp_dom g⟩, fun _ ⟨he, hge⟩ ↦ 𝒢.dom_unique he hge⟩

/-- Every element admits a unique left identity `r(g)`. -/
theorem existsUnique_ran (g : G) : ∃! e : G, 𝒢.IsIdentity e ∧ 𝒢.Comp e g :=
  ⟨𝒢.ran g, ⟨by simp, 𝒢.comp_ran g⟩, fun _ ⟨he, heg⟩ ↦ 𝒢.ran_unique he heg⟩

/-- The product `g⁻¹ * g` equals `d(g)`. -/
@[simp, grind =] theorem mul?_inv_self (g : G) : 𝒢.mul? (𝒢.inv g) g = some (𝒢.dom g) := by
  obtain ⟨_, he, hm⟩ := (Classical.choose_spec (𝒢.exists_inv g)).1
  rwa [← 𝒢.eq_of_id_comp_r he hm (by simp) (𝒢.comp_dom g)] at hm

/-- The product `g * g⁻¹` equals `r(g)`. -/
@[simp, grind =] theorem mul?_self_inv (g : G) : 𝒢.mul? g (𝒢.inv g) = some (𝒢.ran g) := by
  obtain ⟨_, hf, hm⟩ := (Classical.choose_spec (𝒢.exists_inv g)).2
  rwa [← 𝒢.eq_of_id_comp_l hf hm (by simp) (𝒢.comp_ran g)] at hm

lemma comp_inv_self (g : G) : 𝒢.Comp (𝒢.inv g) g := by simp [Comp, 𝒢.mul?_inv_self g]

lemma comp_self_inv (g : G) : 𝒢.Comp g (𝒢.inv g) := by simp [Comp, 𝒢.mul?_self_inv g]

@[simp, grind =] lemma mul_inv_self (g : G) (h : 𝒢.Comp (𝒢.inv g) g := 𝒢.comp_inv_self g) :
    𝒢.mul (𝒢.inv g) g h = 𝒢.dom g := 𝒢.mul_eq_of_mul?_eq_some (𝒢.mul?_inv_self g) h

@[simp, grind =] lemma mul_self_inv (g : G) (h : 𝒢.Comp g (𝒢.inv g) := 𝒢.comp_self_inv g) :
    𝒢.mul g (𝒢.inv g) h = 𝒢.ran g := 𝒢.mul_eq_of_mul?_eq_some (𝒢.mul?_self_inv g) h

/-- Composability criterion: `g * h` is defined iff `d(g) = r(h)`. -/
theorem comp_iff_dom_eq_ran {g h : G} : 𝒢.Comp g h ↔ 𝒢.dom g = 𝒢.ran h := by
  refine ⟨fun hgh ↦ ?_, fun heq ↦ ((𝒢.comp_assoc_iff g h (𝒢.inv h)).mp (by
      rw [𝒢.mul?_self_inv h, Option.bind_some]; exact heq ▸ 𝒢.comp_dom g)).1⟩
  have h1 := 𝒢.comp_mul_left (𝒢.comp_inv_self g) hgh; rw [𝒢.mul_inv_self g] at h1
  have h2 := (𝒢.comp_assoc_left_iff (𝒢.dom g) h (𝒢.inv h)).mpr ⟨h1, 𝒢.comp_self_inv h⟩
  rw [← 𝒢.mul?_assoc, 𝒢.mul?_self_inv h, Option.bind_some] at h2
  exact Option.some.inj (((𝒢.isIdentity_ran h).2 _ h2).symm.trans ((𝒢.isIdentity_dom g).1 _ h2))

lemma eq_of_isIdentity_comp {e f : G} (he : 𝒢.IsIdentity e) (hf : 𝒢.IsIdentity f)
    (hef : 𝒢.Comp e f) : e = f := Option.some.inj ((hf.2 e hef).symm.trans (he.1 f hef))

lemma dom_eq_of_isIdentity {e : G} (he : 𝒢.IsIdentity e) : 𝒢.dom e = e :=
  (𝒢.eq_of_isIdentity_comp he (by simp) (𝒢.comp_dom e)).symm

lemma ran_eq_of_isIdentity {e : G} (he : 𝒢.IsIdentity e) : 𝒢.ran e = e :=
  𝒢.eq_of_isIdentity_comp (by simp) he (𝒢.comp_ran e)

lemma comp_of_isIdentity_self {e : G} (he : 𝒢.IsIdentity e) : 𝒢.Comp e e :=
  𝒢.comp_iff_dom_eq_ran.mpr ((𝒢.dom_eq_of_isIdentity he).trans (𝒢.ran_eq_of_isIdentity he).symm)

lemma mul?_self_of_isIdentity {e : G} (he : 𝒢.IsIdentity e) : 𝒢.mul? e e = some e :=
  he.1 e (𝒢.comp_of_isIdentity_self he)

@[simp, grind =] lemma dom_dom (g) : 𝒢.dom (𝒢.dom g) = 𝒢.dom g := 𝒢.dom_eq_of_isIdentity (by simp)

@[simp, grind =] lemma ran_ran (g) : 𝒢.ran (𝒢.ran g) = 𝒢.ran g := 𝒢.ran_eq_of_isIdentity (by simp)

@[simp, grind =] lemma dom_ran (g) : 𝒢.dom (𝒢.ran g) = 𝒢.ran g := 𝒢.dom_eq_of_isIdentity (by simp)

@[simp, grind =] lemma ran_dom (g) : 𝒢.ran (𝒢.dom g) = 𝒢.dom g := 𝒢.ran_eq_of_isIdentity (by simp)

lemma mul?_inv_mul_left_of_eq {g h x : G} (hx : 𝒢.mul? g h = some x) :
    𝒢.mul? (𝒢.inv g) x = some h := by
  have hc : 𝒢.dom g = 𝒢.ran h := 𝒢.comp_iff_dom_eq_ran.mp (by simp [Comp, hx])
  simpa [hx, (𝒢.isIdentity_dom g).1 h (𝒢.comp_iff_dom_eq_ran.mpr (by rw [dom_dom, hc]))] using
    𝒢.mul?_assoc (𝒢.inv g) g h

/-- Left inverse cancellation: if `g * h` is defined, then `g⁻¹ * (g * h) = h`. -/
theorem mul?_inv_mul_left {g h : G} (hgh : 𝒢.Comp g h) :
    𝒢.mul? (𝒢.inv g) (𝒢.mul g h hgh) = some h := 𝒢.mul?_inv_mul_left_of_eq (𝒢.mul?_eq_some hgh)

lemma mul?_mul_inv_right_of_eq {l g x : G} (hx : 𝒢.mul? l g = some x) :
    𝒢.mul? x (𝒢.inv g) = some l := by
  have hc : 𝒢.dom l = 𝒢.ran g := 𝒢.comp_iff_dom_eq_ran.mp (by simp [Comp, hx])
  simpa [hx, (𝒢.isIdentity_ran g).2 l (𝒢.comp_iff_dom_eq_ran.mpr (by rw [ran_ran, hc]))] using
    (𝒢.mul?_assoc l g (𝒢.inv g)).symm

/-- Right inverse cancellation: if `l * g` is defined, then `(l * g) * g⁻¹ = l`. -/
theorem mul?_mul_inv_right {l g : G} (hlg : 𝒢.Comp l g) :
    𝒢.mul? (𝒢.mul l g hlg) (𝒢.inv g) = some l := 𝒢.mul?_mul_inv_right_of_eq (𝒢.mul?_eq_some hlg)

/-- Left cancellation law: if `g * h₁ = g * h₂`, then `h₁ = h₂`. -/
theorem mul_left_cancel {g h₁ h₂ : G} (h1 : 𝒢.Comp g h₁) (h2 : 𝒢.Comp g h₂)
    (heq : 𝒢.mul g h₁ h1 = 𝒢.mul g h₂ h2) : h₁ = h₂ :=
  Option.some.inj ((heq ▸ 𝒢.mul?_inv_mul_left h1).symm.trans (𝒢.mul?_inv_mul_left h2))

/-- Right cancellation law: if `l₁ * g = l₂ * g`, then `l₁ = l₂`. -/
theorem mul_right_cancel {l₁ l₂ g : G} (h1 : 𝒢.Comp l₁ g) (h2 : 𝒢.Comp l₂ g)
    (heq : 𝒢.mul l₁ g h1 = 𝒢.mul l₂ g h2) : l₁ = l₂ :=
  Option.some.inj ((heq ▸ 𝒢.mul?_mul_inv_right h1).symm.trans (𝒢.mul?_mul_inv_right h2))

/-- Left one-sided inverse uniqueness: if `y * g = d(g)`, then `y = g⁻¹`. -/
theorem inv_eq_of_mul?_eq_some_dom {g y : G} (h : 𝒢.mul? y g = some (𝒢.dom g)) : y = 𝒢.inv g :=
  𝒢.mul_right_cancel (by simp [Comp, h]) (𝒢.comp_inv_self g)
    ((𝒢.mul_eq_of_mul?_eq_some h _).trans (𝒢.mul_inv_self g).symm)

/-- Right one-sided inverse uniqueness: if `g * y = r(g)`, then `y = g⁻¹`. -/
theorem inv_eq_of_mul?_eq_some_ran {g y : G} (h : 𝒢.mul? g y = some (𝒢.ran g)) : y = 𝒢.inv g :=
  𝒢.mul_left_cancel (by simp [Comp, h]) (𝒢.comp_self_inv g)
    ((𝒢.mul_eq_of_mul?_eq_some h _).trans (𝒢.mul_self_inv g).symm)

/-- Uniqueness of the partial inverse of `g`. -/
theorem inv_unique {g y : G} (hl : ∃ e : G, 𝒢.IsIdentity e ∧ 𝒢.mul? y g = some e) : y = 𝒢.inv g :=
  let ⟨_, he, hm⟩ := hl
  𝒢.inv_eq_of_mul?_eq_some_dom ((𝒢.eq_of_id_comp_r he hm (by simp) (𝒢.comp_dom g)).symm ▸ hm)

/-- Every element has a unique partial inverse. -/
theorem existsUnique_inv (g : G) :
    ∃! g' : G, 𝒢.mul? g' g = some (𝒢.dom g) ∧ 𝒢.mul? g g' = some (𝒢.ran g) :=
  ⟨𝒢.inv g, ⟨𝒢.mul?_inv_self g, 𝒢.mul?_self_inv g⟩, fun _ hy ↦ 𝒢.inv_eq_of_mul?_eq_some_dom hy.1⟩

/-- Inversion is involutive: `(g⁻¹)⁻¹ = g`. -/
@[simp, grind =] theorem inv_inv (g : G) : 𝒢.inv (𝒢.inv g) = g :=
  (𝒢.inv_unique ⟨𝒢.ran g, by simp, 𝒢.mul?_self_inv g⟩).symm

lemma inv_eq_of_isIdentity {e : G} (he : 𝒢.IsIdentity e) : 𝒢.inv e = e :=
  (𝒢.inv_unique ⟨e, he, 𝒢.mul?_self_of_isIdentity he⟩).symm

/-- Domain of a product: `d(gh) = d(h)`. -/
@[simp, grind =] theorem dom_mul {g h : G} (hgh : 𝒢.Comp g h) : 𝒢.dom (𝒢.mul g h hgh) = 𝒢.dom h :=
  (𝒢.dom_unique (by simp) (𝒢.comp_mul_left hgh (𝒢.comp_dom h))).symm

/-- Range of a product: `r(gh) = r(g)`. -/
@[simp, grind =] theorem ran_mul {g h : G} (hgh : 𝒢.Comp g h) : 𝒢.ran (𝒢.mul g h hgh) = 𝒢.ran g :=
  (𝒢.ran_unique (by simp) (𝒢.comp_mul_right (𝒢.comp_ran g) hgh)).symm

/-- Domain of an inverse: `d(g⁻¹) = r(g)`. -/
@[simp, grind =] theorem dom_inv (g : G) : 𝒢.dom (𝒢.inv g) = 𝒢.ran g := Option.some.inj (by
  have h := 𝒢.mul?_inv_self (𝒢.inv g); rw [𝒢.inv_inv g, 𝒢.mul?_self_inv g] at h; exact h.symm)

/-- Range of an inverse: `r(g⁻¹) = d(g)`. -/
@[simp, grind =] theorem ran_inv (g : G) : 𝒢.ran (𝒢.inv g) = 𝒢.dom g := by
  have h := 𝒢.dom_inv (𝒢.inv g); rw [𝒢.inv_inv g] at h; exact h.symm

/-- Inversion swaps composability: `g * h` is defined iff `h⁻¹ * g⁻¹` is defined. -/
theorem comp_inv_iff {g h : G} : 𝒢.Comp (𝒢.inv h) (𝒢.inv g) ↔ 𝒢.Comp g h := by
  simp only [comp_iff_dom_eq_ran, dom_inv, ran_inv, eq_comm]

/-- Inversion is anti-multiplicative: `(gh)⁻¹ = h⁻¹ g⁻¹`. -/
theorem inv_mul {g h : G} (hgh : 𝒢.Comp g h) :
    𝒢.inv (𝒢.mul g h hgh) = 𝒢.mul (𝒢.inv h) (𝒢.inv g) (𝒢.comp_inv_iff.mpr hgh) := by
  symm; apply 𝒢.inv_eq_of_mul?_eq_some_dom; rw [𝒢.dom_mul hgh]
  simpa [𝒢.mul?_eq_some (𝒢.comp_inv_iff.mpr hgh), 𝒢.mul?_inv_mul_left hgh] using
    (𝒢.mul?_assoc (𝒢.inv h) (𝒢.inv g) (𝒢.mul g h hgh)).symm

/-- An element is an identity iff it is idempotent (`mul? e e = some e`). -/
theorem isIdentity_iff_mul?_self_eq_some {e : G} : 𝒢.IsIdentity e ↔ 𝒢.mul? e e = some e :=
  ⟨𝒢.mul?_self_of_isIdentity, fun hee ↦ by
    have h1 := 𝒢.mul?_mul_inv_right_of_eq hee; rw [𝒢.mul?_self_inv e] at h1
    exact (Option.some.inj h1).symm ▸ 𝒢.isIdentity_ran e⟩

/-- An element is an identity iff `e = d(e)`. -/
theorem isIdentity_iff_eq_dom {e : G} : 𝒢.IsIdentity e ↔ e = 𝒢.dom e :=
  ⟨fun he ↦ (𝒢.dom_eq_of_isIdentity he).symm, fun h ↦ h ▸ 𝒢.isIdentity_dom e⟩

/-- An element is an identity iff `e = r(e)`. -/
theorem isIdentity_iff_eq_ran {e : G} : 𝒢.IsIdentity e ↔ e = 𝒢.ran e :=
  ⟨fun he ↦ (𝒢.ran_eq_of_isIdentity he).symm, fun h ↦ h ▸ 𝒢.isIdentity_ran e⟩

/-- Bagio–Paques characterization: `e` is an identity iff `e = d(g)` for some `g`. -/
theorem isIdentity_iff_exists_dom {e : G} : 𝒢.IsIdentity e ↔ ∃ g : G, e = 𝒢.dom g :=
  ⟨fun he ↦ ⟨e, (𝒢.dom_eq_of_isIdentity he).symm⟩, fun ⟨g, hg⟩ ↦ hg ▸ 𝒢.isIdentity_dom g⟩

/-- Range characterization: `e` is an identity iff `e = r(g)` for some `g`. -/
theorem isIdentity_iff_exists_ran {e : G} : 𝒢.IsIdentity e ↔ ∃ g : G, e = 𝒢.ran g :=
  ⟨fun he ↦ ⟨e, (𝒢.ran_eq_of_isIdentity he).symm⟩, fun ⟨g, hg⟩ ↦ hg ▸ 𝒢.isIdentity_ran g⟩
end Basic
end PartialGroupoid

/-! ### Renault Groupoid Formulation and Equivalence -/

/-- A single-sorted algebraic *Renault groupoid* on `G`, given by partial multiplication and total
inversion satisfying involution, composable associativity, and cancellation laws. -/
@[ext] structure RenaultGroupoid (G : Type u) where
  /-- Partial binary multiplication. -/ mul? : G → G → Option G
  /-- Explicit inversion map. -/ inv : G → G
  /-- (G1) Involution law: `(g⁻¹)⁻¹ = g`. -/ inv_inv : ∀ g : G, inv (inv g) = g
  /-- (G2) Associativity on composable chains. -/
  mul?_assoc_of_comp : ∀ g h l : G, (mul? g h).isSome → (mul? h l).isSome →
    ((mul? h l).bind (mul? g ·)).isSome ∧ (mul? h l).bind (mul? g ·) = (mul? g h).bind (mul? · l)
  /-- (G3a) Every pair `(g⁻¹, g)` is composable. -/ comp_inv_self : ∀ g : G, (mul? (inv g) g).isSome
  /-- (G3b) Left cancellation: `g⁻¹(gh) = h`. -/
  inv_mul_cancel_left : ∀ g h : G, (mul? g h).isSome → (mul? g h).bind (mul? (inv g) ·) = some h
  /-- (G4a) Every pair `(g, g⁻¹)` is composable. -/ comp_self_inv : ∀ g : G, (mul? g (inv g)).isSome
  /-- (G4b) Right cancellation: `(lg)g⁻¹ = l`. -/
  mul_inv_cancel_right : ∀ l g : G, (mul? l g).isSome → (mul? l g).bind (mul? · (inv g)) = some l

namespace RenaultGroupoid
variable {G : Type u} (ℛ : RenaultGroupoid G)
lemma comp_of_bind_right {g h l : G} (hdef : ((ℛ.mul? h l).bind (ℛ.mul? g ·)).isSome) :
    (ℛ.mul? g h).isSome ∧ (ℛ.mul? h l).isSome := by
  rcases hhl : ℛ.mul? h l with _ | hl; · simp [hhl] at hdef
  rw [hhl, Option.bind_some] at hdef
  have hc := ℛ.mul_inv_cancel_right h l (by simp [hhl]); rw [hhl, Option.bind_some] at hc
  have h2 := ℛ.mul?_assoc_of_comp g hl (ℛ.inv l) hdef (by simp [hc])
  rw [hc, Option.bind_some] at h2; exact ⟨h2.1, by simp⟩

lemma comp_of_bind_left {g h l : G} (hdef : ((ℛ.mul? g h).bind (ℛ.mul? · l)).isSome) :
    (ℛ.mul? g h).isSome ∧ (ℛ.mul? h l).isSome := by
  rcases hgh : ℛ.mul? g h with _ | gh; · simp [hgh] at hdef
  rw [hgh, Option.bind_some] at hdef
  have hc := ℛ.inv_mul_cancel_left g h (by simp [hgh]); rw [hgh, Option.bind_some] at hc
  have h2 := ℛ.mul?_assoc_of_comp (ℛ.inv g) gh l (by simp [hc]) hdef
  rw [hc, Option.bind_some] at h2; have hhl := h2.1; rw [h2.2] at hhl; exact ⟨by simp, hhl⟩

lemma isPartialIdentity_inv_mul {g e : G} (he : ℛ.mul? (ℛ.inv g) g = some e) :
    IsPartialIdentity ℛ.mul? e := by
  have hi : (ℛ.mul? (ℛ.inv g) g).isSome := by simp [he]
  have hge : ℛ.mul? g e = some g := by
    simpa [ℛ.inv_inv g, he] using ℛ.inv_mul_cancel_left (ℛ.inv g) g hi
  have heg : ℛ.mul? e (ℛ.inv g) = some (ℛ.inv g) := by
    simpa [he] using ℛ.mul_inv_cancel_right (ℛ.inv g) g hi
  refine ⟨fun h heh ↦ ?_, fun l hle ↦ ?_⟩
  · have h2 := ℛ.mul?_assoc_of_comp g e h (by simp [hge]) heh; rw [hge, Option.bind_some] at h2
    have hgh : (ℛ.mul? g h).isSome := by have := h2.1; rwa [h2.2] at this
    have h3 := (ℛ.mul?_assoc_of_comp (ℛ.inv g) g h hi hgh).2
    simpa [he, ℛ.inv_mul_cancel_left g h hgh] using h3.symm
  · have h2 := ℛ.mul?_assoc_of_comp l e (ℛ.inv g) hle (by simp [heg])
    rw [heg, Option.bind_some] at h2
    have hc := ℛ.mul_inv_cancel_right l (ℛ.inv g) h2.1; rw [ℛ.inv_inv g] at hc
    simpa [he, hc] using (ℛ.mul?_assoc_of_comp l (ℛ.inv g) g h2.1 hi).2
end RenaultGroupoid

namespace PartialGroupoid
section Renault
variable {G : Type u}
/-- Convert a Lawson `PartialGroupoid` to a `RenaultGroupoid` using its unique inverse. -/
noncomputable def toRenaultGroupoid (𝒢 : PartialGroupoid G) : RenaultGroupoid G :=
  ⟨𝒢.mul?, 𝒢.inv, 𝒢.inv_inv, fun g h l h1 h2 ↦ ⟨(𝒢.comp_assoc_iff g h l).mpr ⟨h1, h2⟩,
    𝒢.mul?_assoc g h l⟩, 𝒢.comp_inv_self,
    fun _ _ h ↦ by rw [𝒢.mul?_eq_some h]; exact 𝒢.mul?_inv_mul_left h,
    𝒢.comp_self_inv, fun _ _ h ↦ by rw [𝒢.mul?_eq_some h]; exact 𝒢.mul?_mul_inv_right h⟩

/-- Convert a `RenaultGroupoid` to a Lawson `PartialGroupoid` with the same `mul?`. -/
def ofRenaultGroupoid (ℛ : RenaultGroupoid G) : PartialGroupoid G where
  mul? := ℛ.mul?
  mul?_assoc g h l := by
    by_cases hc : (ℛ.mul? g h).isSome ∧ (ℛ.mul? h l).isSome
    · exact (ℛ.mul?_assoc_of_comp g h l hc.1 hc.2).2
    · have hn {o : Option G} (h : ¬ o.isSome) : o = none := by cases o <;> simp_all
      exact (hn fun h ↦ hc (ℛ.comp_of_bind_right h)).trans
        (hn fun h ↦ hc (ℛ.comp_of_bind_left h)).symm
  comp_assoc_iff g h l :=
    ⟨ℛ.comp_of_bind_right, fun ⟨h1, h2⟩ ↦ (ℛ.mul?_assoc_of_comp g h l h1 h2).1⟩
  exists_left_right_id g :=
    let ⟨f, hf⟩ := Option.isSome_iff_exists.mp (ℛ.comp_self_inv g)
    let ⟨e, he⟩ := Option.isSome_iff_exists.mp (ℛ.comp_inv_self g)
    ⟨⟨f, ℛ.isPartialIdentity_inv_mul (g := ℛ.inv g) (by rwa [ℛ.inv_inv g]), by
      have hc := ℛ.inv_mul_cancel_left (ℛ.inv g) g (ℛ.comp_inv_self g); rw [ℛ.inv_inv g] at hc
      have h2 := (ℛ.mul?_assoc_of_comp g (ℛ.inv g) g (ℛ.comp_self_inv g) (ℛ.comp_inv_self g)).2
      rw [hf, Option.bind_some] at h2; exact h2.symm.trans hc⟩,
     ⟨e, ℛ.isPartialIdentity_inv_mul he, by
      simpa [ℛ.inv_inv g, he] using ℛ.inv_mul_cancel_left (ℛ.inv g) g (ℛ.comp_inv_self g)⟩⟩
  exists_inv g :=
    let ⟨e, he⟩ := Option.isSome_iff_exists.mp (ℛ.comp_inv_self g)
    let ⟨f, hf⟩ := Option.isSome_iff_exists.mp (ℛ.comp_self_inv g)
    ⟨ℛ.inv g, ⟨e, ℛ.isPartialIdentity_inv_mul he, he⟩,
      ⟨f, ℛ.isPartialIdentity_inv_mul (g := ℛ.inv g) (by rwa [ℛ.inv_inv g]), hf⟩⟩

@[simp, grind =] lemma ofRenaultGroupoid_mul? (ℛ : RenaultGroupoid G) (g h) :
    (ofRenaultGroupoid ℛ).mul? g h = ℛ.mul? g h := rfl

@[simp, grind =] lemma ofRenaultGroupoid_inv (ℛ : RenaultGroupoid G) (g) :
    (ofRenaultGroupoid ℛ).inv g = ℛ.inv g :=
  let ⟨e, he⟩ := Option.isSome_iff_exists.mp (ℛ.comp_inv_self g)
  ((ofRenaultGroupoid ℛ).inv_unique ⟨e, ℛ.isPartialIdentity_inv_mul he, he⟩).symm

private lemma ofR_dom (ℛ : RenaultGroupoid G) {g d} (h : ℛ.mul? (ℛ.inv g) g = some d) :
    (ofRenaultGroupoid ℛ).dom g = d := by
  simpa [h] using ((ofRenaultGroupoid ℛ).mul?_inv_self g).symm

private lemma ofR_ran (ℛ : RenaultGroupoid G) {g r} (h : ℛ.mul? g (ℛ.inv g) = some r) :
    (ofRenaultGroupoid ℛ).ran g = r := by
  simpa [h] using ((ofRenaultGroupoid ℛ).mul?_self_inv g).symm

/-- Canonical equivalence between Lawson `PartialGroupoid` and `RenaultGroupoid` on `G`. -/
noncomputable def equivRenaultGroupoid (G : Type u) : PartialGroupoid G ≃ RenaultGroupoid G :=
  ⟨toRenaultGroupoid, ofRenaultGroupoid, fun _ ↦ PartialGroupoid.ext rfl,
    fun ℛ ↦ RenaultGroupoid.ext rfl (funext (ofRenaultGroupoid_inv ℛ))⟩

@[simp, grind =] lemma equivRenaultGroupoid_apply_mul? (𝒢 : PartialGroupoid G) (g h) :
    (equivRenaultGroupoid G 𝒢).mul? g h = 𝒢.mul? g h := rfl

@[simp, grind =] lemma equivRenaultGroupoid_apply_inv (𝒢 : PartialGroupoid G) (g) :
    (equivRenaultGroupoid G 𝒢).inv g = 𝒢.inv g := rfl

@[simp, grind =] lemma equivRenaultGroupoid_symm_apply_mul? (ℛ : RenaultGroupoid G) (g h) :
    ((equivRenaultGroupoid G).symm ℛ).mul? g h = ℛ.mul? g h := rfl
end Renault

/-! ### Isotropy Groups and Isotropy Bundle -/

section Isotropy
variable {G : Type u} (𝒢 : PartialGroupoid G)
/-- The isotropy set `𝒢_e = {g ∈ G | d(g) = e ∧ r(g) = e}` at `e`. -/
def isotropySet (e : G) : Set G := {g : G | 𝒢.dom g = e ∧ 𝒢.ran g = e}

lemma isotropySet_def (e : G) : 𝒢.isotropySet e = {g | 𝒢.dom g = e ∧ 𝒢.ran g = e} := rfl

@[simp, grind =] lemma mem_isotropySet_iff {e g : G} :
    g ∈ 𝒢.isotropySet e ↔ 𝒢.dom g = e ∧ 𝒢.ran g = e := Iff.rfl

lemma disjoint_isotropySet {e₁ e₂ : G} (hne : e₁ ≠ e₂) :
    Disjoint (𝒢.isotropySet e₁) (𝒢.isotropySet e₂) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.1.symm.trans h2.1)

/-- The isotropy group `𝒢_e` attached to an identity `e ∈ 𝒢₀`. -/
abbrev IsotropyGroup (e : G) (_he : 𝒢.IsIdentity e) : Type u := {g : G // 𝒢.dom g = e ∧ 𝒢.ran g = e}

/-- Group instance on the isotropy group `𝒢_e` at an identity `e ∈ 𝒢₀`. -/
noncomputable instance instGroupIsotropyGroup (e : G) (he : 𝒢.IsIdentity e) :
    Group (𝒢.IsotropyGroup e he) where
  one := ⟨e, 𝒢.dom_eq_of_isIdentity he, 𝒢.ran_eq_of_isIdentity he⟩
  mul a b := ⟨𝒢.mul a.val b.val (𝒢.comp_iff_dom_eq_ran.mpr (a.property.1.trans b.property.2.symm)),
    (𝒢.dom_mul _).trans b.property.1, (𝒢.ran_mul _).trans a.property.2⟩
  inv a := ⟨𝒢.inv a.val, (𝒢.dom_inv a.val).trans a.property.2, (𝒢.ran_inv a.val).trans a.property.1⟩
  mul_assoc _ _ _ := Subtype.ext (𝒢.mul_assoc _ _).symm
  one_mul _ := Subtype.ext (𝒢.mul_left_of_isIdentity he _)
  mul_one _ := Subtype.ext (𝒢.mul_right_of_isIdentity he _)
  inv_mul_cancel a := Subtype.ext ((𝒢.mul_inv_self a.val).trans a.property.1)

@[simp] lemma isotropyGroup_coe_one {e} (he : 𝒢.IsIdentity e) : (1 : 𝒢.IsotropyGroup e he).val =
  e :=
  rfl

@[simp] lemma isotropyGroup_coe_mul {e} (he : 𝒢.IsIdentity e) (a b : 𝒢.IsotropyGroup e he) :
    (a * b : 𝒢.IsotropyGroup e he).val =
      𝒢.mul a.val b.val (𝒢.comp_iff_dom_eq_ran.mpr (a.property.1.trans b.property.2.symm)) := rfl

@[simp] lemma isotropyGroup_coe_inv {e} (he : 𝒢.IsIdentity e) (a : 𝒢.IsotropyGroup e he) :
    (a⁻¹ : 𝒢.IsotropyGroup e he).val = 𝒢.inv a.val := rfl

/-- The isotropy bundle `Iso(𝒢) = {g ∈ G | d(g) = r(g)}`. -/
def isotropyBundle : Set G := {g : G | 𝒢.dom g = 𝒢.ran g}

lemma isotropyBundle_def : 𝒢.isotropyBundle = {g : G | 𝒢.dom g = 𝒢.ran g} := rfl

@[simp, grind =] lemma mem_isotropyBundle_iff {g} : g ∈ 𝒢.isotropyBundle ↔ 𝒢.dom g = 𝒢.ran g :=
  Iff.rfl

lemma identities_subset_isotropyBundle : 𝒢.identities ⊆ 𝒢.isotropyBundle := fun _ he ↦
  (𝒢.dom_eq_of_isIdentity he).trans (𝒢.ran_eq_of_isIdentity he).symm

/-- The isotropy bundle is the union of all isotropy sets over `e ∈ 𝒢₀`. -/
theorem isotropyBundle_eq_biUnion : 𝒢.isotropyBundle = ⋃ e ∈ 𝒢.identities, 𝒢.isotropySet e := by
  ext g; simp only [mem_isotropyBundle_iff, Set.mem_iUnion, mem_identities_iff, mem_isotropySet_iff]
  exact ⟨fun h ↦ ⟨𝒢.dom g, by simp, rfl, h.symm⟩, fun ⟨_, _, hd, hr⟩ ↦ hd.trans hr.symm⟩
end Isotropy

/-! ### Homomorphisms, Strong Homomorphisms, Kernels, and Isomorphisms -/

section Morphisms
variable {G₁ : Type u} {G₂ : Type v} {G₃ : Type w}
variable {𝒢₁ : PartialGroupoid G₁} {𝒢₂ : PartialGroupoid G₂} {𝒢₃ : PartialGroupoid G₃}
/-- A map `φ : G₁ → G₂` is a *partial groupoid homomorphism* if it preserves `mul?` on `Comp`. -/
def IsHom (𝒢₁ : PartialGroupoid G₁) (𝒢₂ : PartialGroupoid G₂) (φ : G₁ → G₂) : Prop :=
  ∀ ⦃g h : G₁⦄, 𝒢₁.Comp g h → 𝒢₂.mul? (φ g) (φ h) = (𝒢₁.mul? g h).map φ

lemma isHom_def (𝒢₁ : PartialGroupoid G₁) (𝒢₂ : PartialGroupoid G₂) (φ : G₁ → G₂) :
    𝒢₁.IsHom 𝒢₂ φ = (∀ ⦃g h⦄, 𝒢₁.Comp g h → 𝒢₂.mul? (φ g) (φ h) = (𝒢₁.mul? g h).map φ) := rfl

/-- Characterization of `IsHom` in terms of `Comp` and `mul`. -/
theorem isHom_iff {φ : G₁ → G₂} : 𝒢₁.IsHom 𝒢₂ φ ↔ ∀ ⦃g h : G₁⦄ (hgh : 𝒢₁.Comp g h),
    ∃ hφ : 𝒢₂.Comp (φ g) (φ h), 𝒢₂.mul (φ g) (φ h) hφ = φ (𝒢₁.mul g h hgh) :=
  ⟨fun h _ _ hgh ↦ let hm := (h hgh).trans (by rw [𝒢₁.mul?_eq_some hgh, Option.map_some])
    ⟨by simp [Comp, hm], 𝒢₂.mul_eq_of_mul?_eq_some hm _⟩,
   fun h _ _ hgh ↦ let ⟨hφ, heq⟩ := h hgh
    by rw [𝒢₂.mul?_eq_some hφ, 𝒢₁.mul?_eq_some hgh, Option.map_some, heq]⟩

lemma isHom_id (𝒢 : PartialGroupoid G₁) : 𝒢.IsHom 𝒢 id := fun _ _ _ ↦ by simp

lemma IsHom.map_mul? {φ : G₁ → G₂} (hφ : 𝒢₁.IsHom 𝒢₂ φ) {g h} (hgh : 𝒢₁.Comp g h) :
    𝒢₂.mul? (φ g) (φ h) = (𝒢₁.mul? g h).map φ := hφ hgh

lemma IsHom.comp_map {φ : G₁ → G₂} (hφ : 𝒢₁.IsHom 𝒢₂ φ) {g h} (hgh : 𝒢₁.Comp g h) :
    𝒢₂.Comp (φ g) (φ h) := by rw [comp_iff_isSome, hφ hgh, Option.isSome_map]; exact hgh

lemma IsHom.comp {φ : G₁ → G₂} {ψ : G₂ → G₃} (hψ : 𝒢₂.IsHom 𝒢₃ ψ) (hφ : 𝒢₁.IsHom 𝒢₂ φ) :
    𝒢₁.IsHom 𝒢₃ (ψ ∘ φ) := fun _ _ hgh ↦ by
  rw [Function.comp_apply, Function.comp_apply, hψ (hφ.comp_map hgh), hφ hgh, Option.map_map]

lemma IsHom.map_mul {φ : G₁ → G₂} (hφ : 𝒢₁.IsHom 𝒢₂ φ) {g h} (hgh : 𝒢₁.Comp g h) :
    𝒢₂.mul (φ g) (φ h) (hφ.comp_map hgh) = φ (𝒢₁.mul g h hgh) :=
  𝒢₂.mul_eq_of_mul?_eq_some (by have hm := hφ hgh; rwa [𝒢₁.mul?_eq_some hgh] at hm) _

/-- Every homomorphism maps identities to identities. -/
theorem IsHom.map_isIdentity {φ : G₁ → G₂} (hφ : 𝒢₁.IsHom 𝒢₂ φ) {e} (he : 𝒢₁.IsIdentity e) :
    𝒢₂.IsIdentity (φ e) := 𝒢₂.isIdentity_iff_mul?_self_eq_some.mpr (by
  simpa [𝒢₁.mul?_self_of_isIdentity he] using hφ (𝒢₁.comp_of_isIdentity_self he))

/-- Every homomorphism preserves domains: `φ(d(g)) = d(φ(g))`. -/
theorem IsHom.map_dom {φ : G₁ → G₂} (hφ : 𝒢₁.IsHom 𝒢₂ φ) (g : G₁) : φ (𝒢₁.dom g) = 𝒢₂.dom (φ g) :=
  𝒢₂.dom_unique (hφ.map_isIdentity (by simp)) (hφ.comp_map (𝒢₁.comp_dom g))

/-- Every homomorphism preserves ranges: `φ(r(g)) = r(φ(g))`. -/
theorem IsHom.map_ran {φ : G₁ → G₂} (hφ : 𝒢₁.IsHom 𝒢₂ φ) (g : G₁) : φ (𝒢₁.ran g) = 𝒢₂.ran (φ g) :=
  𝒢₂.ran_unique (hφ.map_isIdentity (by simp)) (hφ.comp_map (𝒢₁.comp_ran g))

/-- Every homomorphism preserves inverses: `φ(g⁻¹) = φ(g)⁻¹`. -/
theorem IsHom.map_inv {φ : G₁ → G₂} (hφ : 𝒢₁.IsHom 𝒢₂ φ) (g : G₁) : φ (𝒢₁.inv g) = 𝒢₂.inv (φ g) :=
  𝒢₂.inv_eq_of_mul?_eq_some_dom (by simpa [hφ.map_dom] using hφ (𝒢₁.comp_inv_self g))

/-- A *strong groupoid homomorphism* is a homomorphism that also reflects composability. -/
def IsStrongHom (𝒢₁ : PartialGroupoid G₁) (𝒢₂ : PartialGroupoid G₂) (φ : G₁ → G₂) : Prop :=
  𝒢₁.IsHom 𝒢₂ φ ∧ ∀ ⦃g h : G₁⦄, 𝒢₂.Comp (φ g) (φ h) → 𝒢₁.Comp g h

lemma isStrongHom_def (𝒢₁ : PartialGroupoid G₁) (𝒢₂ : PartialGroupoid G₂) (φ : G₁ → G₂) :
    𝒢₁.IsStrongHom 𝒢₂ φ = (𝒢₁.IsHom 𝒢₂ φ ∧ ∀ ⦃g h⦄, 𝒢₂.Comp (φ g) (φ h) → 𝒢₁.Comp g h) := rfl

/-- Strong homomorphisms are maps satisfying `mul? (φ g) (φ h) = (mul? g h).map φ` for all pairs. -/
theorem isStrongHom_iff_mul?_eq {φ : G₁ → G₂} :
    𝒢₁.IsStrongHom 𝒢₂ φ ↔ ∀ g h : G₁, 𝒢₂.mul? (φ g) (φ h) = (𝒢₁.mul? g h).map φ :=
  ⟨fun ⟨hφ, hr⟩ g h ↦ by
    by_cases hc : 𝒢₁.Comp g h; · exact hφ hc
    rw [𝒢₁.mul?_eq_none_iff.mpr hc, 𝒢₂.mul?_eq_none_iff.mpr fun h ↦ hc (hr h), Option.map_none],
   fun hm ↦ ⟨fun _ _ _ ↦ hm _ _, fun g h hc ↦ by simpa [comp_iff_isSome, hm g h] using hc⟩⟩

/-- A homomorphism is strong iff it is injective on `𝒢₁.identities`. -/
theorem isStrongHom_iff_injOn_identities {φ : G₁ → G₂} (hφ : 𝒢₁.IsHom 𝒢₂ φ) :
    𝒢₁.IsStrongHom 𝒢₂ φ ↔ Set.InjOn φ 𝒢₁.identities :=
  ⟨fun ⟨_, hrefl⟩ _ he₁ _ he₂ heq ↦ 𝒢₁.eq_of_isIdentity_comp he₁ he₂
      (hrefl (heq ▸ 𝒢₂.comp_of_isIdentity_self (hφ.map_isIdentity he₁))),
    fun hinj ↦ ⟨hφ, fun g h hc ↦ 𝒢₁.comp_iff_dom_eq_ran.mpr (hinj (by simp) (by simp)
      (by rw [hφ.map_dom, hφ.map_ran]; exact 𝒢₂.comp_iff_dom_eq_ran.mp hc))⟩⟩

/-- Every injective homomorphism is automatically strong. -/
theorem IsHom.isStrongHom_of_injective {φ : G₁ → G₂} (hφ : 𝒢₁.IsHom 𝒢₂ φ)
    (hinj : Function.Injective φ) : 𝒢₁.IsStrongHom 𝒢₂ φ :=
  (isStrongHom_iff_injOn_identities hφ).mpr hinj.injOn

lemma isStrongHom_id (𝒢 : PartialGroupoid G₁) : 𝒢.IsStrongHom 𝒢 id := ⟨isHom_id 𝒢, fun _ _ h ↦ h⟩

lemma IsStrongHom.comp {φ : G₁ → G₂} {ψ : G₂ → G₃} (hψ : 𝒢₂.IsStrongHom 𝒢₃ ψ)
    (hφ : 𝒢₁.IsStrongHom 𝒢₂ φ) : 𝒢₁.IsStrongHom 𝒢₃ (ψ ∘ φ) :=
  ⟨hψ.1.comp hφ.1, fun _ _ h ↦ hφ.2 (hψ.2 h)⟩

/-- The kernel `ker φ = φ⁻¹(𝒢₂₀)` of `φ : G₁ → G₂`. -/
def ker (_𝒢₁ : PartialGroupoid G₁) (𝒢₂ : PartialGroupoid G₂) (φ : G₁ → G₂) : Set G₁ :=
  {g : G₁ | 𝒢₂.IsIdentity (φ g)}

lemma ker_def (𝒢₁ : PartialGroupoid G₁) (𝒢₂ : PartialGroupoid G₂) (φ : G₁ → G₂) :
    𝒢₁.ker 𝒢₂ φ = {g : G₁ | 𝒢₂.IsIdentity (φ g)} := rfl

@[simp, grind =] lemma mem_ker_iff {φ : G₁ → G₂} {g} : g ∈ 𝒢₁.ker 𝒢₂ φ ↔ 𝒢₂.IsIdentity (φ g) :=
  Iff.rfl

lemma ker_eq_preimage_identities (𝒢₁ : PartialGroupoid G₁) (𝒢₂ : PartialGroupoid G₂) (φ) :
    𝒢₁.ker 𝒢₂ φ = φ ⁻¹' 𝒢₂.identities := rfl

lemma identities_subset_ker {φ : G₁ → G₂} (hφ : 𝒢₁.IsHom 𝒢₂ φ) : 𝒢₁.identities ⊆ 𝒢₁.ker 𝒢₂ φ :=
  fun _ he ↦ hφ.map_isIdentity he

/-- Bundled homomorphism between partial groupoids. -/
@[ext] structure Hom (𝒢₁ : PartialGroupoid G₁) (𝒢₂ : PartialGroupoid G₂) where
  /-- Underlying function. -/ toFun : G₁ → G₂
  /-- Homomorphism property. -/ isHom' : 𝒢₁.IsHom 𝒢₂ toFun

/-- `FunLike` instance for bundled partial groupoid homomorphisms. -/
instance instFunLikeHom (𝒢₁ : PartialGroupoid G₁) (𝒢₂ : PartialGroupoid G₂) :
    FunLike (𝒢₁.Hom 𝒢₂) G₁ G₂ := ⟨Hom.toFun, fun f g h ↦ by cases f; cases g; congr⟩

lemma Hom.isHom (φ : 𝒢₁.Hom 𝒢₂) : 𝒢₁.IsHom 𝒢₂ φ := φ.isHom'

/-- Identity bundled homomorphism. -/
def Hom.id (𝒢 : PartialGroupoid G₁) : 𝒢.Hom 𝒢 := ⟨_root_.id, isHom_id 𝒢⟩

/-- Composition of bundled homomorphisms. -/
def Hom.comp (ψ : 𝒢₂.Hom 𝒢₃) (φ : 𝒢₁.Hom 𝒢₂) : 𝒢₁.Hom 𝒢₃ := ⟨ψ ∘ φ, ψ.isHom'.comp φ.isHom'⟩

@[simp, grind =] lemma Hom.id_apply (𝒢 : PartialGroupoid G₁) (g : G₁) : Hom.id 𝒢 g = g := rfl

@[simp, grind =] lemma Hom.comp_apply (ψ : 𝒢₂.Hom 𝒢₃) (φ : 𝒢₁.Hom 𝒢₂) (g) :
    (ψ.comp φ) g = ψ (φ g) := rfl

/-- Bundled strong homomorphism between partial groupoids. -/
@[ext] structure StrongHom (𝒢₁ : PartialGroupoid G₁) (𝒢₂ : PartialGroupoid G₂) where
  /-- Underlying function. -/ toFun : G₁ → G₂
  /-- Strong homomorphism property. -/ isStrongHom' : 𝒢₁.IsStrongHom 𝒢₂ toFun

/-- `FunLike` instance for bundled strong partial groupoid homomorphisms. -/
instance instFunLikeStrongHom (𝒢₁ : PartialGroupoid G₁) (𝒢₂ : PartialGroupoid G₂) :
    FunLike (𝒢₁.StrongHom 𝒢₂) G₁ G₂ := ⟨StrongHom.toFun, fun f g h ↦ by cases f; cases g; congr⟩

lemma StrongHom.isStrongHom (φ : 𝒢₁.StrongHom 𝒢₂) : 𝒢₁.IsStrongHom 𝒢₂ φ := φ.isStrongHom'

/-- Coerce a bundled strong homomorphism to a bundled homomorphism. -/
def StrongHom.toHom (φ : 𝒢₁.StrongHom 𝒢₂) : 𝒢₁.Hom 𝒢₂ := ⟨φ.toFun, φ.isStrongHom'.1⟩

/-- Identity bundled strong homomorphism. -/
def StrongHom.id (𝒢 : PartialGroupoid G₁) : 𝒢.StrongHom 𝒢 := ⟨_root_.id, isStrongHom_id 𝒢⟩

/-- Composition of bundled strong homomorphisms. -/
def StrongHom.comp (ψ : 𝒢₂.StrongHom 𝒢₃) (φ : 𝒢₁.StrongHom 𝒢₂) : 𝒢₁.StrongHom 𝒢₃ :=
  ⟨ψ ∘ φ, ψ.isStrongHom'.comp φ.isStrongHom'⟩

@[simp, grind =] lemma StrongHom.id_apply (𝒢 : PartialGroupoid G₁) (g) : StrongHom.id 𝒢 g = g := rfl

@[simp, grind =] lemma StrongHom.comp_apply (ψ : 𝒢₂.StrongHom 𝒢₃) (φ : 𝒢₁.StrongHom 𝒢₂) (g) :
    (ψ.comp φ) g = ψ (φ g) := rfl

/-- Bundled isomorphism between partial groupoids. -/
@[ext] structure Iso (𝒢₁ : PartialGroupoid G₁) (𝒢₂ : PartialGroupoid G₂) where
  /-- Underlying bijection. -/ toEquiv : G₁ ≃ G₂
  /-- Forward homomorphism proof. -/ isHom_toFun : 𝒢₁.IsHom 𝒢₂ toEquiv
  /-- Inverse homomorphism proof. -/ isHom_invFun : 𝒢₂.IsHom 𝒢₁ toEquiv.symm

/-- `EquivLike` instance for bundled partial groupoid isomorphisms. -/
instance instEquivLikeIso (𝒢₁ : PartialGroupoid G₁) (𝒢₂ : PartialGroupoid G₂) :
    EquivLike (𝒢₁.Iso 𝒢₂) G₁ G₂ :=
  ⟨fun e ↦ e.toEquiv, fun e ↦ e.toEquiv.symm, fun e ↦ e.toEquiv.left_inv,
    fun e ↦ e.toEquiv.right_inv, fun e₁ e₂ h _ ↦ by
      cases e₁; cases e₂; congr 1; exact Equiv.coe_fn_injective h⟩

/-- Reflexivity isomorphism. -/
def Iso.refl (𝒢 : PartialGroupoid G₁) : 𝒢.Iso 𝒢 := ⟨Equiv.refl G₁, isHom_id 𝒢, isHom_id 𝒢⟩

/-- Inverse isomorphism. -/
def Iso.symm (e : 𝒢₁.Iso 𝒢₂) : 𝒢₂.Iso 𝒢₁ := ⟨e.toEquiv.symm, e.isHom_invFun, e.isHom_toFun⟩

/-- Composition of partial groupoid isomorphisms. -/
def Iso.trans (e₁ : 𝒢₁.Iso 𝒢₂) (e₂ : 𝒢₂.Iso 𝒢₃) : 𝒢₁.Iso 𝒢₃ :=
  ⟨e₁.toEquiv.trans e₂.toEquiv, e₂.isHom_toFun.comp e₁.isHom_toFun,
    e₁.isHom_invFun.comp e₂.isHom_invFun⟩

/-- View an isomorphism as a bundled strong homomorphism. -/
def Iso.toStrongHom (e : 𝒢₁.Iso 𝒢₂) : 𝒢₁.StrongHom 𝒢₂ :=
  ⟨e.toEquiv, e.isHom_toFun.isStrongHom_of_injective e.toEquiv.injective⟩

/-- The inverse of a bijective homomorphism is automatically a homomorphism. -/
theorem isHom_equiv_symm (e : G₁ ≃ G₂) (h : 𝒢₁.IsHom 𝒢₂ e) : 𝒢₂.IsHom 𝒢₁ e.symm := fun x y hxy ↦ by
  have hc := (h.isStrongHom_of_injective e.injective).2
    (show 𝒢₂.Comp (e (e.symm x)) (e (e.symm y)) by simpa using hxy)
  have hm := h hc; rw [e.apply_symm_apply, e.apply_symm_apply, 𝒢₁.mul?_eq_some hc] at hm
  rw [𝒢₁.mul?_eq_some hc, hm, Option.map_some, Option.map_some, e.symm_apply_apply]

/-- A map extends to a `PartialGroupoid.Iso` iff it is a bijective homomorphism. -/
theorem exists_iso_iff_bijective_and_isHom {φ : G₁ → G₂} :
    (∃ e : 𝒢₁.Iso 𝒢₂, (e : G₁ → G₂) = φ) ↔ Function.Bijective φ ∧ 𝒢₁.IsHom 𝒢₂ φ :=
  ⟨fun ⟨e, he⟩ ↦ ⟨he ▸ e.toEquiv.bijective, he ▸ e.isHom_toFun⟩, fun ⟨hbij, hh⟩ ↦
    let e := Equiv.ofBijective φ hbij; ⟨⟨e, hh, isHom_equiv_symm e hh⟩, rfl⟩⟩

/-- A map extends to a `PartialGroupoid.Iso` iff it is a bijective strong homomorphism. -/
theorem exists_iso_iff_bijective_and_isStrongHom {φ : G₁ → G₂} :
    (∃ e : 𝒢₁.Iso 𝒢₂, (e : G₁ → G₂) = φ) ↔ Function.Bijective φ ∧ 𝒢₁.IsStrongHom 𝒢₂ φ :=
  exists_iso_iff_bijective_and_isHom.trans
    ⟨fun ⟨hb, hh⟩ ↦ ⟨hb, hh.isStrongHom_of_injective hb.1⟩, fun ⟨hb, hs⟩ ↦ ⟨hb, hs.1⟩⟩
end Morphisms

/-! ### Canonical Constructors -/

/-- The empty partial groupoid on `Empty`. -/
def empty : PartialGroupoid Empty := ⟨fun _ _ ↦ none, (·.elim), (·.elim), (·.elim), (·.elim)⟩

@[simp, grind =] lemma empty_mul? (g h : Empty) : empty.mul? g h = none := rfl

section OfGroup
variable (G : Type u) [Group G]
/-- Any group `G` defines a total `PartialGroupoid` with `mul? g h = some (g * h)`. -/
def ofGroup : PartialGroupoid G := ofRenaultGroupoid
  ⟨fun g h ↦ some (g * h), (·⁻¹), _root_.inv_inv, fun _ _ _ _ _ ↦ ⟨rfl, by simp [_root_.mul_assoc]⟩,
    fun _ ↦ rfl, fun _ _ _ ↦ by simp, fun _ ↦ rfl, fun _ _ _ ↦ by simp⟩
variable {G}
@[simp, grind =] lemma ofGroup_mul? (g h : G) : (ofGroup G).mul? g h = some (g * h) := rfl

lemma ofGroup_comp (g h : G) : (ofGroup G).Comp g h := rfl

@[simp, grind =] lemma ofGroup_mul (g h : G) : (ofGroup G).mul g h (ofGroup_comp g h) = g * h := rfl

@[simp, grind =] lemma ofGroup_inv (g : G) : (ofGroup G).inv g = g⁻¹ := ofRenaultGroupoid_inv _ g

@[simp, grind =] lemma ofGroup_dom (g : G) : (ofGroup G).dom g = 1 := ofR_dom _ (by simp)

@[simp, grind =] lemma ofGroup_ran (g : G) : (ofGroup G).ran g = 1 := ofR_ran _ (by simp)

@[simp, grind =] lemma ofGroup_isIdentity_iff {e : G} :
    (ofGroup G).IsIdentity e ↔ e = 1 := by simp [isIdentity_iff_eq_dom]
end OfGroup
section Pair
/-- Pair groupoid on `X × X` with composition `(y, z) * (x, y) = (x, z)` and inversion
`(x, y)⁻¹ = (y, x)`. -/
noncomputable def pair (X : Type u) : PartialGroupoid (X × X) := ofRenaultGroupoid
  { mul? := fun p q ↦ by classical exact if p.1 = q.2 then some (q.1, p.2) else none
    inv := fun p ↦ (p.2, p.1), inv_inv := fun ⟨_, _⟩ ↦ rfl
    mul?_assoc_of_comp := fun _ _ _ h1 h2 ↦ by
      classical simp only [Option.isSome_ite] at h1 h2; simp [h1, h2]
    comp_inv_self := fun _ ↦ by classical simp
    inv_mul_cancel_left := fun _ _ h ↦ by classical simp only [Option.isSome_ite] at h; simp [h]
    comp_self_inv := fun _ ↦ by classical simp
    mul_inv_cancel_right := fun _ _ h ↦ by
      classical simp only [Option.isSome_ite] at h; simp [h, Prod.ext_iff] }
variable {X : Type u}
lemma pair_mul?_of_eq {p q : X × X} (h : p.1 = q.2) : (pair X).mul? p q = some (q.1, p.2) := by
  classical simp [pair, ofRenaultGroupoid, h]

lemma pair_mul?_of_ne {p q : X × X} (h : p.1 ≠ q.2) : (pair X).mul? p q = none := by
  classical simp [pair, ofRenaultGroupoid, h]

lemma pair_mul? [DecidableEq X] (p q : X × X) :
    (pair X).mul? p q = if p.1 = q.2 then some (q.1, p.2) else none := by
  by_cases h : p.1 = q.2 <;> simp [h, pair_mul?_of_eq, pair_mul?_of_ne]

@[simp, grind =] lemma pair_mul?_eq (x y z : X) : (pair X).mul? (y, z) (x, y) = some (x, z) :=
  pair_mul?_of_eq rfl

@[simp, grind =] lemma pair_comp_iff {p q : X × X} : (pair X).Comp p q ↔ p.1 = q.2 := by
  classical simp [Comp, pair, ofRenaultGroupoid]

@[simp, grind =] lemma pair_inv (p) : (pair X).inv p = (p.2, p.1) := ofRenaultGroupoid_inv _ p

@[simp, grind =] lemma pair_dom (p) : (pair X).dom p = (p.1, p.1) := ofR_dom _ (by classical simp)

@[simp, grind =] lemma pair_ran (p) : (pair X).ran p = (p.2, p.2) := ofR_ran _ (by classical simp)

@[simp, grind =] lemma pair_isIdentity_iff {p : X × X} : (pair X).IsIdentity p ↔ p.1 = p.2 := by
  rcases p with ⟨a, b⟩; simp [isIdentity_iff_eq_dom, eq_comm]

/-- Canonical strong anchor homomorphism `g ↦ (d(g), r(g))` from `𝒢` into `pair 𝒢.identities`. -/
noncomputable def anchor {G : Type u} (𝒢 : PartialGroupoid G) :
    𝒢.StrongHom (pair 𝒢.identities) :=
  ⟨fun g ↦ (⟨𝒢.dom g, by simp⟩, ⟨𝒢.ran g, by simp⟩), ⟨fun g h hgh ↦ by
    rw [𝒢.mul?_eq_some hgh, Option.map_some,
      pair_mul?_of_eq (Subtype.ext (𝒢.comp_iff_dom_eq_ran.mp hgh))]
    exact congrArg some (Prod.ext (Subtype.ext (𝒢.dom_mul hgh).symm)
      (Subtype.ext (𝒢.ran_mul hgh).symm)),
    fun _ _ hc ↦ 𝒢.comp_iff_dom_eq_ran.mpr (congrArg Subtype.val (pair_comp_iff.mp hc))⟩⟩

@[simp, grind =] lemma anchor_apply {G : Type u} (𝒢 : PartialGroupoid G) (g : G) :
    𝒢.anchor g = (⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩, ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩) := rfl

/-- The kernel of `𝒢.anchor` is the isotropy bundle `Iso(𝒢)`. -/
theorem ker_anchor {G : Type u} (𝒢 : PartialGroupoid G) :
    𝒢.ker (pair 𝒢.identities) 𝒢.anchor = 𝒢.isotropyBundle := by ext g; simp [Subtype.ext_iff]
end Pair
section Prod
variable {G₁ : Type u} {G₂ : Type v} (𝒢₁ : PartialGroupoid G₁) (𝒢₂ : PartialGroupoid G₂)
/-- Direct product of two partial groupoids. -/
noncomputable def prod : PartialGroupoid (G₁ × G₂) := ofRenaultGroupoid
  { mul? := fun p q ↦ match 𝒢₁.mul? p.1 q.1, 𝒢₂.mul? p.2 q.2 with
      | some a, some b => some (a, b) | _, _ => none
    inv := fun p ↦ (𝒢₁.inv p.1, 𝒢₂.inv p.2)
    inv_inv := fun ⟨a, b⟩ ↦ Prod.ext (𝒢₁.inv_inv a) (𝒢₂.inv_inv b)
    mul?_assoc_of_comp := fun g h l hgh hhl ↦ by
      cases h1 : 𝒢₁.mul? g.1 h.1 <;> cases h2 : 𝒢₂.mul? g.2 h.2 <;> simp [h1, h2] at hgh
      cases h3 : 𝒢₁.mul? h.1 l.1 <;> cases h4 : 𝒢₂.mul? h.2 l.2 <;> simp [h3, h4] at hhl
      obtain ⟨_, hx1, hx2⟩ := 𝒢₁.mul?_assoc_some h1 h3
      obtain ⟨_, hy1, hy2⟩ := 𝒢₂.mul?_assoc_some h2 h4; simp [hx1, hx2, hy1, hy2]
    comp_inv_self := fun p ↦ by simp [𝒢₁.mul?_inv_self p.1, 𝒢₂.mul?_inv_self p.2]
    inv_mul_cancel_left := fun g h hgh ↦ by
      cases h1 : 𝒢₁.mul? g.1 h.1 <;> cases h2 : 𝒢₂.mul? g.2 h.2 <;> simp [h1, h2] at hgh
      simp [𝒢₁.mul?_inv_mul_left_of_eq h1, 𝒢₂.mul?_inv_mul_left_of_eq h2]
    comp_self_inv := fun p ↦ by simp [𝒢₁.mul?_self_inv p.1, 𝒢₂.mul?_self_inv p.2]
    mul_inv_cancel_right := fun l g hlg ↦ by
      cases h1 : 𝒢₁.mul? l.1 g.1 <;> cases h2 : 𝒢₂.mul? l.2 g.2 <;> simp [h1, h2] at hlg
      simp [𝒢₁.mul?_mul_inv_right_of_eq h1, 𝒢₂.mul?_mul_inv_right_of_eq h2] }

lemma prod_mul? (p q : G₁ × G₂) : (prod 𝒢₁ 𝒢₂).mul? p q =
    match 𝒢₁.mul? p.1 q.1, 𝒢₂.mul? p.2 q.2 with | some a, some b => some (a, b) | _, _ => none :=
  rfl

@[simp, grind =] lemma prod_comp_iff {p q : G₁ × G₂} :
    (prod 𝒢₁ 𝒢₂).Comp p q ↔ 𝒢₁.Comp p.1 q.1 ∧ 𝒢₂.Comp p.2 q.2 := by
  simp only [Comp, prod_mul?]; cases 𝒢₁.mul? p.1 q.1 <;> cases 𝒢₂.mul? p.2 q.2 <;> simp

@[simp, grind =] lemma prod_inv (p) : (prod 𝒢₁ 𝒢₂).inv p = (𝒢₁.inv p.1, 𝒢₂.inv p.2) :=
  ofRenaultGroupoid_inv _ p

@[simp, grind =] lemma prod_dom (p) : (prod 𝒢₁ 𝒢₂).dom p = (𝒢₁.dom p.1, 𝒢₂.dom p.2) :=
  ofR_dom _ (by simp [𝒢₁.mul?_inv_self, 𝒢₂.mul?_inv_self])

@[simp, grind =] lemma prod_ran (p) : (prod 𝒢₁ 𝒢₂).ran p = (𝒢₁.ran p.1, 𝒢₂.ran p.2) :=
  ofR_ran _ (by simp [𝒢₁.mul?_self_inv, 𝒢₂.mul?_self_inv])

@[simp, grind =] lemma prod_isIdentity_iff {p : G₁ × G₂} :
    (prod 𝒢₁ 𝒢₂).IsIdentity p ↔ 𝒢₁.IsIdentity p.1 ∧ 𝒢₂.IsIdentity p.2 := by
  simp [isIdentity_iff_eq_dom, Prod.ext_iff]
end Prod

section Sigma
variable {ι : Type v} {G : ι → Type u} (𝒢 : ∀ i, PartialGroupoid (G i))
/-- Disjoint union (coproduct) of an indexed family of partial groupoids. -/
noncomputable def sigma : PartialGroupoid (Σ i, G i) := ofRenaultGroupoid
  { mul? := fun p q ↦ by
      classical exact if h : q.1 = p.1 then ((𝒢 p.1).mul? p.2 (h ▸ q.2)).map (.mk p.1) else none
    inv := fun p ↦ ⟨p.1, (𝒢 p.1).inv p.2⟩, inv_inv := fun ⟨_, _⟩ ↦ by simp
    mul?_assoc_of_comp := fun p q r hgh hhl ↦ by
      classical rcases p with ⟨i, g⟩; rcases q with ⟨j, h⟩; rcases r with ⟨k, l⟩
      have hij : j = i := by by_contra hne; simp [hne] at hgh
      have hjk : k = j := by by_contra hne; simp [hne] at hhl
      subst hij; subst hjk
      obtain ⟨_, h1⟩ := Option.isSome_iff_exists.mp (by simpa using hgh)
      obtain ⟨_, h2⟩ := Option.isSome_iff_exists.mp (by simpa using hhl)
      obtain ⟨_, hz1, hz2⟩ := (𝒢 k).mul?_assoc_some h1 h2; simp [h1, h2, hz1, hz2]
    comp_inv_self := fun _ ↦ by classical simp
    inv_mul_cancel_left := fun p q hgh ↦ by
      classical rcases p with ⟨i, g⟩; rcases q with ⟨j, h⟩
      have hij : j = i := by by_contra hne; simp [hne] at hgh
      subst hij; obtain ⟨_, h1⟩ := Option.isSome_iff_exists.mp (by simpa using hgh)
      simp [h1, (𝒢 j).mul?_inv_mul_left_of_eq h1]
    comp_self_inv := fun _ ↦ by classical simp
    mul_inv_cancel_right := fun p q hlg ↦ by
      classical rcases p with ⟨i, l⟩; rcases q with ⟨j, g⟩
      have hij : j = i := by by_contra hne; simp [hne] at hlg
      subst hij; obtain ⟨_, h1⟩ := Option.isSome_iff_exists.mp (by simpa using hlg)
      simp [h1, (𝒢 j).mul?_mul_inv_right_of_eq h1] }

@[simp, grind =] lemma sigma_mul?_same (i : ι) (g h : G i) :
    (sigma 𝒢).mul? ⟨i, g⟩ ⟨i, h⟩ = ((𝒢 i).mul? g h).map (Sigma.mk i) := by
  classical simp [sigma, ofRenaultGroupoid]

lemma sigma_mul?_ne {i j : ι} (hne : j ≠ i) (g : G i) (h : G j) :
    (sigma 𝒢).mul? ⟨i, g⟩ ⟨j, h⟩ = none := by classical simp [sigma, ofRenaultGroupoid, hne]

lemma sigma_comp_iff {p q : Σ i, G i} :
    (sigma 𝒢).Comp p q ↔ ∃ h : q.1 = p.1, (𝒢 p.1).Comp p.2 (h ▸ q.2) := by
  rcases p with ⟨i, g⟩; rcases q with ⟨j, h⟩
  by_cases hij : j = i; · subst hij; simp [Comp]
  · simp [Comp, sigma_mul?_ne 𝒢 hij, hij]

@[simp, grind =] lemma sigma_inv (p) : (sigma 𝒢).inv p = ⟨p.1, (𝒢 p.1).inv p.2⟩ :=
  ofRenaultGroupoid_inv _ p

@[simp, grind =] lemma sigma_dom (p) : (sigma 𝒢).dom p = ⟨p.1, (𝒢 p.1).dom p.2⟩ :=
  ofR_dom _ (by classical simp)

@[simp, grind =] lemma sigma_ran (p) : (sigma 𝒢).ran p = ⟨p.1, (𝒢 p.1).ran p.2⟩ :=
  ofR_ran _ (by classical simp)

@[simp, grind =] lemma sigma_isIdentity_iff {p : Σ i, G i} :
    (sigma 𝒢).IsIdentity p ↔ (𝒢 p.1).IsIdentity p.2 := by
  rcases p with ⟨i, g⟩; rw [(sigma 𝒢).isIdentity_iff_eq_dom, sigma_dom, (𝒢 i).isIdentity_iff_eq_dom]
  exact ⟨fun h ↦ eq_of_heq (Sigma.mk.inj h).2, fun h ↦ congrArg (Sigma.mk i) h⟩
end Sigma
lemma star_mul_mul_of_dom_eq_ran {S : Type u} [InverseSemigroup S] {a b : S}
    (h : star a * a = b * star b) : star (a * b) * (a * b) = star b * b := by
  rw [star_mul, _root_.mul_assoc, ← _root_.mul_assoc (star a), h, ← _root_.mul_assoc,
    ← _root_.mul_assoc (star b), InverseSemigroup.star_mul_self_mul_star]

lemma mul_mul_star_of_dom_eq_ran {S : Type u} [InverseSemigroup S] {a b : S}
    (h : star a * a = b * star b) : (a * b) * star (a * b) = a * star a := by
  rw [star_mul, _root_.mul_assoc, ← _root_.mul_assoc b, ← h, ← _root_.mul_assoc,
    ← _root_.mul_assoc a, InverseSemigroup.mul_star_mul_self]
section InverseSemigroup
variable (S : Type u) [InverseSemigroup S]
/-- Underlying partial groupoid of an `InverseSemigroup` (`s * t` defined iff `s* s = t t*`). -/
noncomputable def ofInverseSemigroup : PartialGroupoid S := ofRenaultGroupoid
  { mul? := fun s t ↦ by classical exact if star s * s = t * star t then some (s * t) else none
    inv := star, inv_inv := star_star
    mul?_assoc_of_comp := fun g h l hgh hhl ↦ by
      classical simp only [Option.isSome_ite] at hgh hhl
      simp only [hgh, hhl, ↓reduceIte, Option.bind_some, mul_mul_star_of_dom_eq_ran hhl,
        star_mul_mul_of_dom_eq_ran hgh]
      exact ⟨rfl, congrArg some (_root_.mul_assoc g h l).symm⟩
    comp_inv_self := fun _ ↦ by classical simp [star_star]
    inv_mul_cancel_left := fun g h hgh ↦ by
      classical simp only [Option.isSome_ite] at hgh
      simp only [hgh, ↓reduceIte, Option.bind_some, show star (star g) * star g =
        (g * h) * star (g * h) by rw [star_star, mul_mul_star_of_dom_eq_ran hgh]]
      exact congrArg some (by rw [← _root_.mul_assoc, hgh, InverseSemigroup.mul_star_mul_self])
    comp_self_inv := fun _ ↦ by classical simp [star_star]
    mul_inv_cancel_right := fun l g hlg ↦ by
      classical simp only [Option.isSome_ite] at hlg
      simp only [hlg, ↓reduceIte, Option.bind_some, show star (l * g) * (l * g) =
        star g * star (star g) by rw [star_star, star_mul_mul_of_dom_eq_ran hlg]]
      exact congrArg some (by
        rw [_root_.mul_assoc, ← hlg, ← _root_.mul_assoc, InverseSemigroup.mul_star_mul_self]) }
variable {S}
lemma ofInverseSemigroup_comp_iff {s t : S} :
    (ofInverseSemigroup S).Comp s t ↔ star s * s = t * star t := by
  classical simp [Comp, ofInverseSemigroup, ofRenaultGroupoid]

lemma ofInverseSemigroup_mul?_of_eq {s t : S} (h : star s * s = t * star t) :
    (ofInverseSemigroup S).mul? s t = some (s * t) := by
  classical simp [ofInverseSemigroup, ofRenaultGroupoid, h]

@[simp, grind =] lemma ofInverseSemigroup_inv (s : S) : (ofInverseSemigroup S).inv s = star s :=
  ofRenaultGroupoid_inv _ s

@[simp, grind =] lemma ofInverseSemigroup_dom (s : S) : (ofInverseSemigroup S).dom s = star s * s :=
  ofR_dom _ (by classical simp [star_star])

@[simp, grind =] lemma ofInverseSemigroup_ran (s : S) : (ofInverseSemigroup S).ran s = s * star s :=
  ofR_ran _ (by classical simp [star_star])

@[simp, grind =] lemma ofInverseSemigroup_isIdentity_iff {e : S} :
    (ofInverseSemigroup S).IsIdentity e ↔ e ∈ InverseSemigroup.idempotents S := by
  rw [(ofInverseSemigroup S).isIdentity_iff_eq_dom, ofInverseSemigroup_dom]
  exact ⟨fun h ↦ h ▸ InverseSemigroup.star_mul_self_mem_idempotents e, fun he ↦ by
    rw [InverseSemigroup.star_eq_self_of_mem_idempotents he,
      InverseSemigroup.mem_idempotents_iff.mp he]⟩
end InverseSemigroup

/-! ### Bidirectional Bridge to Mathlib `CategoryTheory.Groupoid` -/

section ToCat
variable {G : Type u} (𝒢 : PartialGroupoid G)
/-- View `𝒢 : PartialGroupoid G` as a `CategoryTheory.Groupoid` on `𝒢.identities` (`f ≫ g = gf`). -/
@[instance_reducible] noncomputable def toCatGroupoid : Groupoid.{u} 𝒢.identities where
  Hom e₁ e₂ := {g : G // 𝒢.dom g = e₁.val ∧ 𝒢.ran g = e₂.val}
  id e := ⟨e.val, 𝒢.dom_eq_of_isIdentity e.property, 𝒢.ran_eq_of_isIdentity e.property⟩
  comp f g := ⟨𝒢.mul g.val f.val (𝒢.comp_iff_dom_eq_ran.mpr (g.property.1.trans f.property.2.symm)),
    (𝒢.dom_mul _).trans f.property.1, (𝒢.ran_mul _).trans g.property.2⟩
  id_comp {X _} _ := Subtype.ext (𝒢.mul_right_of_isIdentity X.property _)
  comp_id {_ Y} _ := Subtype.ext (𝒢.mul_left_of_isIdentity Y.property _)
  assoc _ _ _ := Subtype.ext (𝒢.mul_assoc _ _)
  inv f := ⟨𝒢.inv f.val, (𝒢.dom_inv f.val).trans f.property.2, (𝒢.ran_inv f.val).trans f.property.1⟩
  inv_comp f := Subtype.ext ((𝒢.mul_self_inv f.val).trans f.property.2)
  comp_inv f := Subtype.ext ((𝒢.mul_inv_self f.val).trans f.property.1)

/-- Multiplicative equivalence `IsotropyGroup 𝒢 e he ≃* End ⟨e, he⟩` in `𝒢.toCatGroupoid`. -/
noncomputable def isotropyGroupMulEquivEnd (e : G) (he : 𝒢.IsIdentity e) :
    𝒢.IsotropyGroup e he ≃* @End 𝒢.identities 𝒢.toCatGroupoid.toCategoryStruct ⟨e, he⟩ :=
  let _ : Groupoid.{u} 𝒢.identities := 𝒢.toCatGroupoid
  { toFun := fun a ↦ .of a, invFun := fun f ↦ f.asHom, left_inv := fun _ ↦ rfl,
    right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }

/-- Multiplicative equivalence `IsotropyGroup 𝒢 e he ≃* Aut ⟨e, he⟩` in `𝒢.toCatGroupoid`. -/
noncomputable def isotropyGroupMulEquivAut (e : G) (he : 𝒢.IsIdentity e) :
    𝒢.IsotropyGroup e he ≃* @Aut 𝒢.identities 𝒢.toCatGroupoid.toCategory ⟨e, he⟩ :=
  let _ : Groupoid.{u} 𝒢.identities := 𝒢.toCatGroupoid
  ⟨⟨fun a ↦ .of ⟨a, (a⁻¹ : 𝒢.IsotropyGroup e he),
    Subtype.ext ((𝒢.mul_inv_self a.val).trans a.property.1),
      Subtype.ext ((𝒢.mul_self_inv a.val).trans a.property.2)⟩,
    fun f ↦ f.asIso.hom, fun _ ↦ rfl, fun _ ↦ by ext1; exact CategoryTheory.Iso.ext rfl⟩,
    fun _ _ ↦ by ext1; exact CategoryTheory.Iso.ext rfl⟩
end ToCat
section OfCat
variable (C : Type u) [Groupoid.{v} C]
/-- `PartialGroupoid` on `Σ x y : C, x ⟶ y` with `(y, z, g)(x, y, f) = (x, z, f ≫ g)`. -/
noncomputable def ofCatGroupoid : PartialGroupoid (Σ x y : C, x ⟶ y) := ofRenaultGroupoid
  { mul? := fun p q ↦ by
      classical exact if h : q.2.1 = p.1 then some ⟨q.1, p.2.1, q.2.2 ≫ eqToHom h ≫ p.2.2⟩ else none
    inv := fun p ↦ ⟨p.2.1, p.1, Groupoid.inv p.2.2⟩, inv_inv := fun ⟨_, _, _⟩ ↦ by simp
    mul?_assoc_of_comp := fun p q r hgf hfe ↦ by
      classical rcases p with ⟨x₁, _, _⟩; rcases q with ⟨x₂, y₂, _⟩; rcases r with ⟨_, y₃, _⟩
      have h1 : y₂ = x₁ := by by_contra hne; simp [hne] at hgf
      have h2 : y₃ = x₂ := by by_contra hne; simp [hne] at hfe
      subst h1; subst h2; simp
    comp_inv_self := fun _ ↦ by classical simp
    inv_mul_cancel_left := fun p q hgf ↦ by
      classical rcases p with ⟨x₁, _, _⟩; rcases q with ⟨_, y₂, _⟩
      have h1 : y₂ = x₁ := (by by_contra hne; simp [hne] at hgf); subst h1; simp
    comp_self_inv := fun _ ↦ by classical simp
    mul_inv_cancel_right := fun p q hgf ↦ by
      classical rcases p with ⟨x₁, _, _⟩; rcases q with ⟨_, y₂, _⟩
      have h1 : y₂ = x₁ := (by by_contra hne; simp [hne] at hgf); subst h1; simp }
variable {C}
@[simp, grind =] lemma ofCatGroupoid_mul?_eq {x y z : C} (g : y ⟶ z) (f : x ⟶ y) :
    (ofCatGroupoid C).mul? ⟨y, z, g⟩ ⟨x, y, f⟩ = some ⟨x, z, f ≫ g⟩ := by
  classical simp [ofCatGroupoid, ofRenaultGroupoid]

lemma ofCatGroupoid_comp_iff {p q : Σ x y : C, x ⟶ y} : (ofCatGroupoid C).Comp p q ↔ q.2.1 = p.1 :=
  by classical simp [Comp, ofCatGroupoid, ofRenaultGroupoid]

@[simp, grind =] lemma ofCatGroupoid_inv (p : Σ x y : C, x ⟶ y) :
    (ofCatGroupoid C).inv p = ⟨p.2.1, p.1, Groupoid.inv p.2.2⟩ := ofRenaultGroupoid_inv _ p

@[simp, grind =] lemma ofCatGroupoid_dom (p : Σ x y : C, x ⟶ y) :
    (ofCatGroupoid C).dom p = ⟨p.1, p.1, 𝟙 p.1⟩ := ofR_dom _ (by classical simp)

@[simp, grind =] lemma ofCatGroupoid_ran (p : Σ x y : C, x ⟶ y) :
    (ofCatGroupoid C).ran p = ⟨p.2.1, p.2.1, 𝟙 p.2.1⟩ := ofR_ran _ (by classical simp)

lemma ofCatGroupoid_isIdentity_id (x : C) : (ofCatGroupoid C).IsIdentity ⟨x, x, 𝟙 x⟩ := by
  rw [(ofCatGroupoid C).isIdentity_iff_eq_dom, ofCatGroupoid_dom]

lemma ofCatGroupoid_isIdentity_iff {p : Σ x y : C, x ⟶ y} :
    (ofCatGroupoid C).IsIdentity p ↔ ∃ x : C, p = ⟨x, x, 𝟙 x⟩ := by
  rw [(ofCatGroupoid C).isIdentity_iff_eq_dom, ofCatGroupoid_dom]
  exact ⟨fun h ↦ ⟨p.1, h⟩, fun ⟨_, hx⟩ ↦ by subst hx; rfl⟩
end OfCat
/-- Bijection between the identities of `ofCatGroupoid C` and the objects of `C`. -/
def ofCatGroupoidIdentitiesEquiv (C : Type u) [Groupoid.{v} C] :
    (ofCatGroupoid C).identities ≃ C :=
  ⟨fun e ↦ e.val.1, fun x ↦ ⟨⟨x, x, 𝟙 x⟩, ofCatGroupoid_isIdentity_id x⟩,
    fun ⟨_, hp⟩ ↦ by obtain ⟨_, rfl⟩ := ofCatGroupoid_isIdentity_iff.mp hp; rfl, fun _ ↦ rfl⟩

/-- Multiplicative equivalence between the isotropy group at `⟨x, x, 𝟙 x⟩` and `End x`. -/
noncomputable def ofCatGroupoidIsotropyMulEquivEnd (C : Type u) [Groupoid.{v} C] (x : C) :
    (ofCatGroupoid C).IsotropyGroup ⟨x, x, 𝟙 x⟩ (ofCatGroupoid_isIdentity_id x) ≃* End x :=
  MulEquiv.symm ⟨⟨fun f ↦ ⟨⟨x, x, f.asHom⟩, ofCatGroupoid_dom _, ofCatGroupoid_ran _⟩,
    fun a ↦
      .of (eqToHom (congrArg Sigma.fst ((ofCatGroupoid_dom a.val).symm.trans a.property.1)).symm ≫
      a.val.2.2 ≫ eqToHom (congrArg Sigma.fst ((ofCatGroupoid_ran a.val).symm.trans a.property.2))),
    fun _ ↦ by ext; simp, fun ⟨⟨_, _, _⟩, hd, hr⟩ ↦ by
      rw [ofCatGroupoid_dom] at hd; rw [ofCatGroupoid_ran] at hr
      cases (Sigma.mk.inj hd).1; cases (Sigma.mk.inj hr).1; exact Subtype.ext (by simp)⟩,
    fun f g ↦ Subtype.ext ((ofCatGroupoid C).mul_eq_of_mul?_eq_some
      (ofCatGroupoid_mul?_eq f.asHom g.asHom) _).symm⟩

/-- Round-trip isomorphism `𝒢 ≅ ofCatGroupoid (toCatGroupoid 𝒢)`. -/
noncomputable def isoOfCatGroupoidToCatGroupoid {G : Type u} (𝒢 : PartialGroupoid G) :
    𝒢.Iso (@ofCatGroupoid 𝒢.identities 𝒢.toCatGroupoid) := by
  let _ : Groupoid.{u} 𝒢.identities := 𝒢.toCatGroupoid
  let e : G ≃ Σ x y : 𝒢.identities, x ⟶ y :=
    ⟨fun g ↦ ⟨⟨𝒢.dom g, by simp⟩, ⟨𝒢.ran g, by simp⟩, ⟨g, rfl, rfl⟩⟩, (·.2.2.val), fun _ ↦ rfl,
      fun ⟨x, y, ⟨g, hd, hr⟩⟩ ↦ by
        have hx : (⟨𝒢.dom g, by simp⟩ : 𝒢.identities) = x := Subtype.ext hd
        have hy : (⟨𝒢.ran g, by simp⟩ : 𝒢.identities) = y := Subtype.ext hr
        subst hx; subst hy; rfl⟩
  have hrev : (@ofCatGroupoid 𝒢.identities 𝒢.toCatGroupoid).IsHom 𝒢 e.symm := fun p q hc ↦ by
    rcases p with ⟨x₁, y₁, g⟩; rcases q with ⟨x₂, y₂, h⟩
    have heq : y₂ = x₁ := (@ofCatGroupoid_comp_iff _ 𝒢.toCatGroupoid _ _).mp hc
    subst heq; rw [@ofCatGroupoid_mul?_eq _ 𝒢.toCatGroupoid _ _ _ g h, Option.map_some]
    exact 𝒢.mul?_eq_some (𝒢.comp_iff_dom_eq_ran.mpr (g.property.1.trans h.property.2.symm))
  exact ⟨e, isHom_equiv_symm e.symm hrev, hrev⟩

/-! ### Concrete `[Nontrivial]` Witnesses -/

/-- `Bool × Bool` is nontrivial (4 elements), witnessing `pair Bool`. -/
theorem nontrivial_bool_pair : Nontrivial (Bool × Bool) := inferInstance

/-- Positive identity witness on `pair Bool`: `(false, false)` is an identity. -/
theorem isIdentity_pair_bool_false : (pair Bool).IsIdentity (false, false) := by simp

/-- Negative identity witness on `pair Bool`: `(false, true)` is not an identity. -/
theorem not_isIdentity_pair_bool_false_true : ¬ (pair Bool).IsIdentity (false, true) := by simp

/-- `pair Bool` is strictly partial: `(true, false)` and `(false, false)` are not composable. -/
theorem not_comp_pair_bool : ¬ (pair Bool).Comp (true, false) (false, false) := by
  rw [pair_comp_iff]; decide

/-- Positive identity witness on `ofGroup (Multiplicative ℤ)`. -/
theorem isIdentity_ofGroup_int_one : (ofGroup (Multiplicative ℤ)).IsIdentity 1 := by simp

/-- Negative identity witness on `ofGroup (Multiplicative ℤ)`. -/
theorem not_isIdentity_ofGroup_int_ofAdd_one :
    ¬ (ofGroup (Multiplicative ℤ)).IsIdentity (Multiplicative.ofAdd (1 : ℤ)) := by simp

/-- Positive `IsStrongHom` witness on `[Nontrivial]` `pair Bool`: the anchor map. -/
theorem isStrongHom_anchor_pair_bool :
    (pair Bool).IsStrongHom (pair (pair Bool).identities) (pair Bool).anchor :=
  (pair Bool).anchor.isStrongHom

/-- Negative `IsStrongHom` witness on `[Nontrivial]` carriers: `Sigma.snd` from two copies of
`Multiplicative ℤ` onto `Multiplicative ℤ` is a surjective non-strong homomorphism. -/
theorem exists_surjective_hom_not_isStrongHom :
    let 𝒢₁ := sigma (fun _ : Bool ↦ ofGroup (Multiplicative ℤ))
    Function.Surjective (Sigma.snd : (Σ _ : Bool, Multiplicative ℤ) → Multiplicative ℤ) ∧
      𝒢₁.IsHom (ofGroup (Multiplicative ℤ)) Sigma.snd ∧
      ¬ 𝒢₁.IsStrongHom (ofGroup (Multiplicative ℤ)) Sigma.snd := by
  refine ⟨fun z ↦ ⟨⟨false, z⟩, rfl⟩, fun ⟨_, _⟩ ⟨_, _⟩ hc ↦ ?_, fun hs ↦ ?_⟩
  · obtain ⟨hij, _⟩ := (sigma_comp_iff _).mp hc; cases hij; simp
  · exact Bool.noConfusion
      ((sigma_comp_iff _).mp (hs.2 (g := ⟨false, 1⟩) (h := ⟨true, 1⟩) (ofGroup_comp 1 1))).1

end PartialGroupoid
end CategoryTheory
