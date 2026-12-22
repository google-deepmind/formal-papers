module

public import PaperLib.CategoryTheory.Groupoid.PartialGroupoid
public import PaperLib.GroupTheory.Semigroup.InversePremorphism
public import PaperLib.GroupTheory.Semigroup.InverseQuotient
public import PaperLib.GroupTheory.Semigroup.LeftAmple

/-!
# Ordered and Inductive Groupoids and the Ehresmann–Schein–Nambooripad Correspondence

Single-sorted algebraic theory of ordered and inductive groupoids (Lawson 1998, Ch. 4), built
directly on `CategoryTheory.PartialGroupoid`, `InverseSemigroup`, `InverseMonoid`, and
`Pseudogroup`:

1. **Ordered and inductive groupoids**: `PartialGroupoid.IsOrderedGroupoid` (`(OG1)–(OG3)`), unique
   restrictions `restrict` and corestrictions `corestrict`, monotonicity of `dom`/`ran`, downward
   closure of identities, product restriction laws, `PartialGroupoid.IsInductiveGroupoid`, and
   binary identity meets `idemInf` with preservation under `ran (restrict x ·)`.
2. **Inverse semigroups to inductive groupoids**: `ofInverseSemigroup S` equipped with the natural
   partial order (`naturalPartialOrder S` or any compatible `[PartialOrder S]`, including any
   `[Pseudogroup P]`) is an inductive groupoid with `restrict x e = x * e`,
   `corestrict x f = f * x`, and `idemInf e f = e * f`.
3. **Pseudoproduct and round-trips**: `pseudoproduct` (`x ⊗ y = (x | e) * (e | y)` for
   `e = d(x) ∧ r(y)`) extends `𝒢.mul`, is associative, satisfies `(x ⊗ y)⁻¹ = y⁻¹ ⊗ x⁻¹`, has
   idempotents `𝒢.identities`, and yields `toInverseSemigroup`. Both round-trips are exact:
   `ofInverseSemigroup_pseudoproduct_eq`, `naturalLE_toInverseSemigroup_iff`, and
   `ofInverseSemigroup_toInverseSemigroup_eq`.
4. **Ordered and inductive homomorphisms**: `IsOrderedHom` preserves `restrict`/`corestrict`;
   `IsInductiveHom` is equivalent to preserving `pseudoproduct`
   (`isInductiveHom_iff_map_pseudoproduct`), yielding `isMulHom_iff_isInductiveHom`,
   `mulHomEquivInductiveHom`, and `monoidHomEquivUnitalInductiveHom`.

For the symmetric inverse groupoid `(PartialPerm X)ᵐᵒᵖ`, Nystedt global groupoid actions, the
four-way correspondence on inverse monoids, and concrete witnesses, see
`PaperLib.CategoryTheory.Groupoid.InductiveAction`.

## Main declarations
`PartialGroupoid.IsOrderedGroupoid`, `PartialGroupoid.IsOrderedGroupoid.restrict`,
`PartialGroupoid.IsOrderedGroupoid.corestrict`, `PartialGroupoid.IsInductiveGroupoid`,
`PartialGroupoid.IsInductiveGroupoid.idemInf`, `PartialGroupoid.ofInverseSemigroup_mul`,
`PartialGroupoid.ofInverseSemigroup_isOrderedGroupoid`,
`PartialGroupoid.ofInverseSemigroup_isInductiveGroupoid`,
`PartialGroupoid.ofInverseSemigroup_isInductiveGroupoid_of_pseudogroup`,
`PartialGroupoid.ofInverseSemigroup_restrict_eq`,
`PartialGroupoid.ofInverseSemigroup_corestrict_eq`,
`PartialGroupoid.ofInverseSemigroup_idemInf_eq`,
`PartialGroupoid.IsInductiveGroupoid.pseudoproduct`,
`PartialGroupoid.IsInductiveGroupoid.toInverseSemigroup`,
`PartialGroupoid.IsInductiveGroupoid.naturalLE_toInverseSemigroup_iff`,
`PartialGroupoid.IsInductiveGroupoid.ofInverseSemigroup_toInverseSemigroup_eq`,
`PartialGroupoid.ofInverseSemigroup_pseudoproduct_eq`, `PartialGroupoid.IsOrderedHom`,
`PartialGroupoid.IsInductiveHom`, `PartialGroupoid.isInductiveHom_iff_map_pseudoproduct`,
`PartialGroupoid.isMulHom_iff_isInductiveHom`, `PartialGroupoid.mulHomEquivInductiveHom`,
`PartialGroupoid.monoidHomEquivUnitalInductiveHom`.

##;
Lawson (1998), *Inverse Semigroups*, Chapter 4; `arXiv:1905.09389`.
-/

@[expose] public section


namespace CategoryTheory
universe u v w
open InverseSemigroup

private lemma mul_eq_of_eq {G : Type u} {𝒢 : PartialGroupoid G} {a₁ a₂ b₁ b₂ : G}
    (h1 : 𝒢.Comp a₁ b₁) (h2 : 𝒢.Comp a₂ b₂) (ha : a₁ = a₂) (hb : b₁ = b₂) :
    𝒢.mul a₁ b₁ h1 = 𝒢.mul a₂ b₂ h2 := by
  subst ha; subst hb; rfl

/-! ### 1. Ordered and Inductive Groupoids -/

namespace PartialGroupoid
section OrderedGroupoid
variable {G : Type u}

/-- A `PartialGroupoid G` with `[PartialOrder G]` is an *ordered groupoid* if inversion is
monotone, partial multiplication is monotone on composable pairs, and every `x` admits a unique
restriction below `x` with prescribed identity domain `e ≤ d(x)` (Lawson `(OG1)–(OG3)`). -/
def IsOrderedGroupoid (𝒢 : PartialGroupoid G) [PartialOrder G] : Prop :=
  (∀ ⦃x y : G⦄, x ≤ y → 𝒢.inv x ≤ 𝒢.inv y) ∧
  (∀ ⦃x y u v : G⦄ (hxy : 𝒢.Comp x y) (huv : 𝒢.Comp u v),
    x ≤ u → y ≤ v → 𝒢.mul x y hxy ≤ 𝒢.mul u v huv) ∧
  (∀ (x e : G), 𝒢.IsIdentity e → e ≤ 𝒢.dom x → ∃! y : G, y ≤ x ∧ 𝒢.dom y = e)

/-- Definitional unfolding of `IsOrderedGroupoid`. -/
lemma isOrderedGroupoid_def (𝒢 : PartialGroupoid G) [PartialOrder G] :
    𝒢.IsOrderedGroupoid =
      ((∀ ⦃x y : G⦄, x ≤ y → 𝒢.inv x ≤ 𝒢.inv y) ∧
        (∀ ⦃x y u v : G⦄ (hxy : 𝒢.Comp x y) (huv : 𝒢.Comp u v),
          x ≤ u → y ≤ v → 𝒢.mul x y hxy ≤ 𝒢.mul u v huv) ∧
        (∀ (x e : G), 𝒢.IsIdentity e → e ≤ 𝒢.dom x →
          ∃! y : G, y ≤ x ∧ 𝒢.dom y = e)) := rfl

/-- Simp characterization of `IsOrderedGroupoid`. -/
@[simp, grind =] theorem isOrderedGroupoid_iff {𝒢 : PartialGroupoid G} [PartialOrder G] :
    𝒢.IsOrderedGroupoid ↔
      (∀ ⦃x y : G⦄, x ≤ y → 𝒢.inv x ≤ 𝒢.inv y) ∧
      (∀ ⦃x y u v : G⦄ (hxy : 𝒢.Comp x y) (huv : 𝒢.Comp u v),
        x ≤ u → y ≤ v → 𝒢.mul x y hxy ≤ 𝒢.mul u v huv) ∧
      (∀ (x e : G), 𝒢.IsIdentity e → e ≤ 𝒢.dom x → ∃! y : G, y ≤ x ∧ 𝒢.dom y = e) := Iff.rfl

namespace IsOrderedGroupoid
variable {𝒢 : PartialGroupoid G} [PartialOrder G] (hOG : 𝒢.IsOrderedGroupoid)
include hOG
/-- Inversion is order-preserving in an ordered groupoid. -/
lemma inv_mono {x y : G} (h : x ≤ y) : 𝒢.inv x ≤ 𝒢.inv y := hOG.1 h

/-- Inversion preserves and reflects the order in an ordered groupoid. -/
theorem inv_le_inv_iff {x y : G} : 𝒢.inv x ≤ 𝒢.inv y ↔ x ≤ y :=
  ⟨fun h ↦ by simpa only [𝒢.inv_inv] using hOG.inv_mono h, hOG.inv_mono⟩

/-- Partial multiplication is monotone on composable pairs. -/
lemma mul_mono {x y u v : G} (hxy : 𝒢.Comp x y) (huv : 𝒢.Comp u v) (hxu : x ≤ u) (hyv : y ≤ v) :
    𝒢.mul x y hxy ≤ 𝒢.mul u v huv := hOG.2.1 hxy huv hxu hyv

/-- The domain map `d` is monotone in an ordered groupoid. -/
theorem dom_mono {x y : G} (h : x ≤ y) : 𝒢.dom x ≤ 𝒢.dom y := by
  simpa only [𝒢.mul_inv_self] using
    hOG.mul_mono (𝒢.comp_inv_self x) (𝒢.comp_inv_self y) (hOG.inv_mono h) h

/-- The range map `r` is monotone in an ordered groupoid. -/
theorem ran_mono {x y : G} (h : x ≤ y) : 𝒢.ran x ≤ 𝒢.ran y := by
  simpa only [𝒢.mul_self_inv] using
    hOG.mul_mono (𝒢.comp_self_inv x) (𝒢.comp_self_inv y) h (hOG.inv_mono h)

/-- Existence and uniqueness of restrictions for `e ≤ d(x)`. -/
lemma existsUnique_restrict (x e : G) (he : 𝒢.IsIdentity e) (hle : e ≤ 𝒢.dom x) :
    ∃! y : G, y ≤ x ∧ 𝒢.dom y = e := hOG.2.2 x e he hle

/-- Any element below an identity in an ordered groupoid is itself an identity. -/
theorem isIdentity_of_le {x e : G} (hxe : x ≤ e) (he : 𝒢.IsIdentity e) : 𝒢.IsIdentity x := by
  have hd : 𝒢.dom x ≤ 𝒢.dom e := hOG.dom_mono hxe
  obtain ⟨u, _, hu⟩ := hOG.existsUnique_restrict e (𝒢.dom x) (𝒢.isIdentity_dom x) hd
  have h1 := hu x ⟨hxe, rfl⟩
  have h2 := hu (𝒢.dom x) ⟨𝒢.dom_eq_of_isIdentity he ▸ hd, 𝒢.dom_dom x⟩
  exact (h1.trans h2.symm) ▸ 𝒢.isIdentity_dom x

/-- Unique *restriction* `(x | e)` of `x` to an identity `e ≤ d(x)`. -/
noncomputable def restrict (x e : G) (he : 𝒢.IsIdentity e) (hle : e ≤ 𝒢.dom x) : G :=
  Classical.choose (hOG.existsUnique_restrict x e he hle)

/-- `restrict x e ≤ x`. -/
theorem restrict_le (x e : G) (he : 𝒢.IsIdentity e) (hle : e ≤ 𝒢.dom x) :
    hOG.restrict x e he hle ≤ x :=
  (Classical.choose_spec (hOG.existsUnique_restrict x e he hle)).1.1

/-- `d(restrict x e) = e`. -/
@[simp, grind =] theorem dom_restrict (x e : G) (he : 𝒢.IsIdentity e) (hle : e ≤ 𝒢.dom x) :
    𝒢.dom (hOG.restrict x e he hle) = e :=
  (Classical.choose_spec (hOG.existsUnique_restrict x e he hle)).1.2

/-- Uniqueness of restriction: any `y ≤ x` with `d(y) = e` equals `restrict x e`. -/
theorem restrict_unique {x y e : G} (he : 𝒢.IsIdentity e) (hle : e ≤ 𝒢.dom x)
    (hyx : y ≤ x) (hyd : 𝒢.dom y = e) : y = hOG.restrict x e he hle :=
  (Classical.choose_spec (hOG.existsUnique_restrict x e he hle)).2 y ⟨hyx, hyd⟩

/-- Congruence for `restrict` along an equality `e₁ = e₂`. -/
lemma restrict_congr {x e₁ e₂ : G} (h : e₁ = e₂) (he₁ : 𝒢.IsIdentity e₁) (hle₁ : e₁ ≤ 𝒢.dom x)
    (he₂ : 𝒢.IsIdentity e₂) (hle₂ : e₂ ≤ 𝒢.dom x) :
    hOG.restrict x e₁ he₁ hle₁ = hOG.restrict x e₂ he₂ hle₂ := by subst h; rfl

/-- Any `y ≤ x` equals `restrict x (d(y))`. -/
theorem eq_restrict_of_le {x y : G} (hyx : y ≤ x) :
    y = hOG.restrict x (𝒢.dom y) (𝒢.isIdentity_dom y) (hOG.dom_mono hyx) :=
  hOG.restrict_unique (𝒢.isIdentity_dom y) (hOG.dom_mono hyx) hyx rfl

/-- Restricting `x` to its own domain yields `x`. -/
@[simp, grind =] theorem restrict_dom (x : G) :
    hOG.restrict x (𝒢.dom x) (𝒢.isIdentity_dom x) le_rfl = x :=
  (hOG.restrict_unique (𝒢.isIdentity_dom x) le_rfl le_rfl rfl).symm

/-- Restricting an identity `g` to an identity `e ≤ d(g)` yields `e`. -/
theorem restrict_of_isIdentity {g e : G} (hg : 𝒢.IsIdentity g) (he : 𝒢.IsIdentity e)
    (hle : e ≤ 𝒢.dom g) : hOG.restrict g e he hle = e :=
  (hOG.restrict_unique he hle (𝒢.dom_eq_of_isIdentity hg ▸ hle) (𝒢.dom_eq_of_isIdentity he)).symm

/-- Iterated restriction collapses: `(x | e) | f = x | f`. -/
theorem restrict_restrict {x e f : G} (he : 𝒢.IsIdentity e) (hf : 𝒢.IsIdentity f)
    (hle : e ≤ 𝒢.dom x) (hfe : f ≤ e) :
    hOG.restrict (hOG.restrict x e he hle) f hf (by rw [hOG.dom_restrict]; exact hfe) =
      hOG.restrict x f hf (hfe.trans hle) :=
  hOG.restrict_unique hf (hfe.trans hle)
    ((hOG.restrict_le _ f hf _).trans (hOG.restrict_le x e he hle)) (hOG.dom_restrict _ f hf _)

/-- Restriction is monotone in both arguments. -/
theorem restrict_mono {x₁ x₂ e₁ e₂ : G} (he₁ : 𝒢.IsIdentity e₁) (he₂ : 𝒢.IsIdentity e₂)
    (hle₁ : e₁ ≤ 𝒢.dom x₁) (hle₂ : e₂ ≤ 𝒢.dom x₂) (hx : x₁ ≤ x₂) (he : e₁ ≤ e₂) :
    hOG.restrict x₁ e₁ he₁ hle₁ ≤ hOG.restrict x₂ e₂ he₂ hle₂ := by
  have h1 : hOG.restrict x₁ e₁ he₁ hle₁ = hOG.restrict x₂ e₁ he₁ (he.trans hle₂) :=
    hOG.restrict_unique he₁ (he.trans hle₂) ((hOG.restrict_le x₁ e₁ he₁ hle₁).trans hx)
      (hOG.dom_restrict x₁ e₁ he₁ hle₁)
  rw [h1, ← hOG.restrict_restrict he₂ he₁ hle₂ he]; exact hOG.restrict_le _ _ he₁ _

/-- Unique *corestriction* `(e | x) := (x⁻¹ | e)⁻¹` of `x` to an identity `e ≤ r(x)`. -/
noncomputable def corestrict (x e : G) (he : 𝒢.IsIdentity e) (hle : e ≤ 𝒢.ran x) : G :=
  𝒢.inv (hOG.restrict (𝒢.inv x) e he (by rw [𝒢.dom_inv]; exact hle))

/-- `corestrict x e ≤ x`. -/
theorem corestrict_le (x e : G) (he : 𝒢.IsIdentity e) (hle : e ≤ 𝒢.ran x) :
    hOG.corestrict x e he hle ≤ x := by
  simpa only [corestrict, 𝒢.inv_inv] using
    hOG.inv_mono (hOG.restrict_le (𝒢.inv x) e he (by rw [𝒢.dom_inv]; exact hle))

/-- `r(corestrict x e) = e`. -/
@[simp, grind =] theorem ran_corestrict (x e : G) (he : 𝒢.IsIdentity e) (hle : e ≤ 𝒢.ran x) :
    𝒢.ran (hOG.corestrict x e he hle) = e := by
  simp only [corestrict, 𝒢.ran_inv, dom_restrict]

/-- Uniqueness of corestriction: any `y ≤ x` with `r(y) = e` equals `corestrict x e`. -/
theorem corestrict_unique {x y e : G} (he : 𝒢.IsIdentity e) (hle : e ≤ 𝒢.ran x)
    (hyx : y ≤ x) (hyr : 𝒢.ran y = e) : y = hOG.corestrict x e he hle := by
  have hinv := hOG.restrict_unique he (by rw [𝒢.dom_inv]; exact hle) (hOG.inv_mono hyx)
    (by rw [𝒢.dom_inv, hyr])
  simpa only [corestrict, 𝒢.inv_inv] using congrArg 𝒢.inv hinv

/-- Existence and uniqueness of corestrictions for `e ≤ r(x)` (Lawson `(OG3')`). -/
theorem existsUnique_corestrict (x e : G) (he : 𝒢.IsIdentity e) (hle : e ≤ 𝒢.ran x) :
    ∃! y : G, y ≤ x ∧ 𝒢.ran y = e :=
  ⟨hOG.corestrict x e he hle, ⟨hOG.corestrict_le x e he hle, hOG.ran_corestrict x e he hle⟩,
    fun _ ⟨hyx, hyr⟩ ↦ hOG.corestrict_unique he hle hyx hyr⟩

/-- Inversion swaps `restrict` and `corestrict`: `(x | e)⁻¹ = (e | x⁻¹)`. -/
theorem inv_restrict (x e : G) (he : 𝒢.IsIdentity e) (hle : e ≤ 𝒢.dom x) :
    𝒢.inv (hOG.restrict x e he hle) =
      hOG.corestrict (𝒢.inv x) e he (by rw [𝒢.ran_inv]; exact hle) :=
  hOG.corestrict_unique he (by rw [𝒢.ran_inv]; exact hle)
    (hOG.inv_mono (hOG.restrict_le x e he hle)) (by rw [𝒢.ran_inv, hOG.dom_restrict])

/-- Inversion swaps `corestrict` and `restrict`: `(e | x)⁻¹ = (x⁻¹ | e)`. -/
theorem inv_corestrict (x e : G) (he : 𝒢.IsIdentity e) (hle : e ≤ 𝒢.ran x) :
    𝒢.inv (hOG.corestrict x e he hle) =
      hOG.restrict (𝒢.inv x) e he (by rw [𝒢.dom_inv]; exact hle) := by
  simp only [corestrict, 𝒢.inv_inv]

/-- Corestricting `x` to its own range yields `x`. -/
@[simp, grind =] theorem corestrict_ran (x : G) :
    hOG.corestrict x (𝒢.ran x) (𝒢.isIdentity_ran x) le_rfl = x :=
  (hOG.corestrict_unique (𝒢.isIdentity_ran x) le_rfl le_rfl rfl).symm

/-- Corestricting an identity `g` to an identity `e ≤ r(g)` yields `e`. -/
theorem corestrict_of_isIdentity {g e : G} (hg : 𝒢.IsIdentity g) (he : 𝒢.IsIdentity e)
    (hle : e ≤ 𝒢.ran g) : hOG.corestrict g e he hle = e :=
  (hOG.corestrict_unique he hle (𝒢.ran_eq_of_isIdentity hg ▸ hle) (𝒢.ran_eq_of_isIdentity he)).symm

/-- Iterated corestriction collapses: `f | (e | x) = f | x`. -/
theorem corestrict_corestrict {x e f : G} (he : 𝒢.IsIdentity e) (hf : 𝒢.IsIdentity f)
    (hle : e ≤ 𝒢.ran x) (hfe : f ≤ e) :
    hOG.corestrict (hOG.corestrict x e he hle) f hf (by rw [hOG.ran_corestrict]; exact hfe) =
      hOG.corestrict x f hf (hfe.trans hle) :=
  hOG.corestrict_unique hf (hfe.trans hle)
    ((hOG.corestrict_le _ f hf _).trans (hOG.corestrict_le x e he hle))
    (hOG.ran_corestrict _ f hf _)

/-- Corestriction is monotone in both arguments. -/
theorem corestrict_mono {x₁ x₂ e₁ e₂ : G} (he₁ : 𝒢.IsIdentity e₁) (he₂ : 𝒢.IsIdentity e₂)
    (hle₁ : e₁ ≤ 𝒢.ran x₁) (hle₂ : e₂ ≤ 𝒢.ran x₂) (hx : x₁ ≤ x₂) (he : e₁ ≤ e₂) :
    hOG.corestrict x₁ e₁ he₁ hle₁ ≤ hOG.corestrict x₂ e₂ he₂ hle₂ := by
  have h1 : hOG.corestrict x₁ e₁ he₁ hle₁ = hOG.corestrict x₂ e₁ he₁ (he.trans hle₂) :=
    hOG.corestrict_unique he₁ (he.trans hle₂) ((hOG.corestrict_le x₁ e₁ he₁ hle₁).trans hx)
      (hOG.ran_corestrict x₁ e₁ he₁ hle₁)
  rw [h1, ← hOG.corestrict_corestrict he₂ he₁ hle₂ he]; exact hOG.corestrict_le _ _ he₁ _

/-- Restriction equals corestriction to its own range. -/
theorem corestrict_ran_restrict (x e : G) (he : 𝒢.IsIdentity e) (hle : e ≤ 𝒢.dom x) :
    hOG.corestrict x (𝒢.ran (hOG.restrict x e he hle)) (𝒢.isIdentity_ran _)
      (hOG.ran_mono (hOG.restrict_le x e he hle)) = hOG.restrict x e he hle :=
  (hOG.corestrict_unique (𝒢.isIdentity_ran _)
    (hOG.ran_mono (hOG.restrict_le x e he hle)) (hOG.restrict_le x e he hle) rfl).symm

/-- Corestriction equals restriction to its own domain. -/
theorem restrict_dom_corestrict (x f : G) (hf : 𝒢.IsIdentity f) (hle : f ≤ 𝒢.ran x) :
    hOG.restrict x (𝒢.dom (hOG.corestrict x f hf hle)) (𝒢.isIdentity_dom _)
      (hOG.dom_mono (hOG.corestrict_le x f hf hle)) = hOG.corestrict x f hf hle :=
  (hOG.restrict_unique (𝒢.isIdentity_dom _)
    (hOG.dom_mono (hOG.corestrict_le x f hf hle)) (hOG.corestrict_le x f hf hle) rfl).symm

/-- Restriction of a composable product: `(x * y) | e = (x | r(y | e)) * (y | e)`. -/
theorem restrict_mul {x y e : G} (hxy : 𝒢.Comp x y) (he : 𝒢.IsIdentity e)
    (hle : e ≤ 𝒢.dom (𝒢.mul x y hxy)) :
    let y' := hOG.restrict y e he (by simpa only [𝒢.dom_mul hxy] using hle)
    let x' := hOG.restrict x (𝒢.ran y') (𝒢.isIdentity_ran y')
      ((hOG.ran_mono (hOG.restrict_le y e he _)).trans_eq (𝒢.comp_iff_dom_eq_ran.mp hxy).symm)
    hOG.restrict (𝒢.mul x y hxy) e he hle =
      𝒢.mul x' y' (𝒢.comp_iff_dom_eq_ran.mpr (hOG.dom_restrict x (𝒢.ran y') _ _)) := by
  intro y' x'; symm
  exact hOG.restrict_unique he hle
    (hOG.mul_mono _ hxy (hOG.restrict_le x _ _ _) (hOG.restrict_le y _ _ _))
    (by rw [𝒢.dom_mul]; exact hOG.dom_restrict y e he _)

/-- Corestriction of a composable product: `e | (x * y) = (e | x) * (d(e | x) | y)`. -/
theorem corestrict_mul {x y e : G} (hxy : 𝒢.Comp x y) (he : 𝒢.IsIdentity e)
    (hle : e ≤ 𝒢.ran (𝒢.mul x y hxy)) :
    let x' := hOG.corestrict x e he (by simpa only [𝒢.ran_mul hxy] using hle)
    let y' := hOG.corestrict y (𝒢.dom x') (𝒢.isIdentity_dom x')
      ((hOG.dom_mono (hOG.corestrict_le x e he _)).trans_eq (𝒢.comp_iff_dom_eq_ran.mp hxy))
    hOG.corestrict (𝒢.mul x y hxy) e he hle =
      𝒢.mul x' y' (𝒢.comp_iff_dom_eq_ran.mpr (hOG.ran_corestrict y (𝒢.dom x') _ _).symm) := by
  intro x' y'; symm
  exact hOG.corestrict_unique he hle
    (hOG.mul_mono _ hxy (hOG.corestrict_le x _ _ _) (hOG.corestrict_le y _ _ _))
    (by rw [𝒢.ran_mul]; exact hOG.ran_corestrict x e he _)
end IsOrderedGroupoid

/-- A `PartialGroupoid G` with `[PartialOrder G]` is an *inductive groupoid* if it is an ordered
groupoid whose identities form a meet-semilattice under `≤`. -/
def IsInductiveGroupoid (𝒢 : PartialGroupoid G) [PartialOrder G] : Prop :=
  𝒢.IsOrderedGroupoid ∧
    ∀ e f : G, 𝒢.IsIdentity e → 𝒢.IsIdentity f →
      ∃ m : G, 𝒢.IsIdentity m ∧ m ≤ e ∧ m ≤ f ∧
        ∀ u : G, 𝒢.IsIdentity u → u ≤ e → u ≤ f → u ≤ m

/-- Definitional unfolding of `IsInductiveGroupoid`. -/
lemma isInductiveGroupoid_def (𝒢 : PartialGroupoid G) [PartialOrder G] :
    𝒢.IsInductiveGroupoid =
      (𝒢.IsOrderedGroupoid ∧ ∀ e f : G, 𝒢.IsIdentity e → 𝒢.IsIdentity f →
        ∃ m : G, 𝒢.IsIdentity m ∧ m ≤ e ∧ m ≤ f ∧
          ∀ u : G, 𝒢.IsIdentity u → u ≤ e → u ≤ f → u ≤ m) := rfl

/-- Simp characterization of `IsInductiveGroupoid`. -/
@[simp, grind =] theorem isInductiveGroupoid_iff {𝒢 : PartialGroupoid G} [PartialOrder G] :
    𝒢.IsInductiveGroupoid ↔
      𝒢.IsOrderedGroupoid ∧ ∀ e f : G, 𝒢.IsIdentity e → 𝒢.IsIdentity f →
        ∃ m : G, 𝒢.IsIdentity m ∧ m ≤ e ∧ m ≤ f ∧
          ∀ u : G, 𝒢.IsIdentity u → u ≤ e → u ≤ f → u ≤ m := Iff.rfl

namespace IsInductiveGroupoid
variable {𝒢 : PartialGroupoid G} [PartialOrder G] (hI : 𝒢.IsInductiveGroupoid)
include hI
/-- Underlying `IsOrderedGroupoid` proof of an inductive groupoid. -/
lemma toIsOrderedGroupoid : 𝒢.IsOrderedGroupoid := hI.1

/-- Binary meet `e ∧ f` of two identities in an inductive groupoid. -/
noncomputable def idemInf (e f : G) (he : 𝒢.IsIdentity e) (hf : 𝒢.IsIdentity f) : G :=
  Classical.choose (hI.2 e f he hf)

/-- `idemInf e f` is an identity of `𝒢`. -/
@[simp] theorem idemInf_isIdentity (e f : G) (he : 𝒢.IsIdentity e) (hf : 𝒢.IsIdentity f) :
    𝒢.IsIdentity (hI.idemInf e f he hf) := (Classical.choose_spec (hI.2 e f he hf)).1

/-- `idemInf e f ≤ e`. -/
theorem idemInf_le_left (e f : G) (he : 𝒢.IsIdentity e) (hf : 𝒢.IsIdentity f) :
    hI.idemInf e f he hf ≤ e := (Classical.choose_spec (hI.2 e f he hf)).2.1

/-- `idemInf e f ≤ f`. -/
theorem idemInf_le_right (e f : G) (he : 𝒢.IsIdentity e) (hf : 𝒢.IsIdentity f) :
    hI.idemInf e f he hf ≤ f := (Classical.choose_spec (hI.2 e f he hf)).2.2.1

/-- Universal lower-bound property of `idemInf` in all of `G`. -/
theorem le_idemInf {e f u : G} (he : 𝒢.IsIdentity e) (hf : 𝒢.IsIdentity f)
    (hue : u ≤ e) (huf : u ≤ f) : u ≤ hI.idemInf e f he hf :=
  (Classical.choose_spec (hI.2 e f he hf)).2.2.2 u (hI.toIsOrderedGroupoid.isIdentity_of_le hue he)
    hue huf

/-- Uniqueness of the binary meet of two identities. -/
theorem idemInf_unique {e f m : G} (he : 𝒢.IsIdentity e) (hf : 𝒢.IsIdentity f)
    (hme : m ≤ e) (hmf : m ≤ f) (hglb : ∀ u : G, 𝒢.IsIdentity u → u ≤ e → u ≤ f → u ≤ m) :
    m = hI.idemInf e f he hf :=
  le_antisymm (hI.le_idemInf he hf hme hmf)
    (hglb _ (hI.idemInf_isIdentity e f he hf)
      (hI.idemInf_le_left e f he hf) (hI.idemInf_le_right e f he hf))

/-- Commutativity of `idemInf`. -/
theorem idemInf_comm {e f : G} (he : 𝒢.IsIdentity e) (hf : 𝒢.IsIdentity f) :
    hI.idemInf e f he hf = hI.idemInf f e hf he :=
  le_antisymm (hI.le_idemInf hf he (hI.idemInf_le_right e f he hf) (hI.idemInf_le_left e f he hf))
    (hI.le_idemInf he hf (hI.idemInf_le_right f e hf he) (hI.idemInf_le_left f e hf he))

/-- Associativity of `idemInf`. -/
theorem idemInf_assoc {e f g : G} (he : 𝒢.IsIdentity e) (hf : 𝒢.IsIdentity f)
    (hg : 𝒢.IsIdentity g) :
    hI.idemInf (hI.idemInf e f he hf) g (hI.idemInf_isIdentity e f he hf) hg =
      hI.idemInf e (hI.idemInf f g hf hg) he (hI.idemInf_isIdentity f g hf hg) :=
  le_antisymm
    (hI.le_idemInf he (hI.idemInf_isIdentity f g hf hg)
      ((hI.idemInf_le_left _ g _ hg).trans (hI.idemInf_le_left e f he hf))
      (hI.le_idemInf hf hg ((hI.idemInf_le_left _ g _ hg).trans (hI.idemInf_le_right e f he hf))
        (hI.idemInf_le_right _ g _ hg)))
    (hI.le_idemInf (hI.idemInf_isIdentity e f he hf) hg
      (hI.le_idemInf he hf (hI.idemInf_le_left e _ he _)
        ((hI.idemInf_le_right e _ he _).trans (hI.idemInf_le_left f g hf hg)))
      ((hI.idemInf_le_right e _ he _).trans (hI.idemInf_le_right f g hf hg)))

/-- Idempotence of `idemInf`. -/
@[simp, grind =] theorem idemInf_idem {e : G} (he : 𝒢.IsIdentity e) : hI.idemInf e e he he = e :=
  le_antisymm (hI.idemInf_le_left e e he he) (hI.le_idemInf he he le_rfl le_rfl)

/-- If `e ≤ f`, then `idemInf e f = e`. -/
theorem idemInf_eq_left_of_le {e f : G} (he : 𝒢.IsIdentity e) (hf : 𝒢.IsIdentity f) (hle : e ≤ f) :
    hI.idemInf e f he hf = e :=
  le_antisymm (hI.idemInf_le_left e f he hf) (hI.le_idemInf he hf le_rfl hle)

/-- If `f ≤ e`, then `idemInf e f = f`. -/
theorem idemInf_eq_right_of_le {e f : G} (he : 𝒢.IsIdentity e) (hf : 𝒢.IsIdentity f) (hle : f ≤ e) :
    hI.idemInf e f he hf = f :=
  (hI.idemInf_comm he hf).trans (hI.idemInf_eq_left_of_le hf he hle)

/-- `idemInf` is monotone in both arguments. -/
theorem idemInf_mono {e₁ e₂ f₁ f₂ : G} (he₁ : 𝒢.IsIdentity e₁) (he₂ : 𝒢.IsIdentity e₂)
    (hf₁ : 𝒢.IsIdentity f₁) (hf₂ : 𝒢.IsIdentity f₂) (he : e₁ ≤ e₂) (hf : f₁ ≤ f₂) :
    hI.idemInf e₁ f₁ he₁ hf₁ ≤ hI.idemInf e₂ f₂ he₂ hf₂ :=
  hI.le_idemInf he₂ hf₂ ((hI.idemInf_le_left e₁ f₁ he₁ hf₁).trans he)
    ((hI.idemInf_le_right e₁ f₁ he₁ hf₁).trans hf)

/-- The map `e ↦ r(x | e)` preserves binary meets of identities below `d(x)`. -/
theorem ran_restrict_idemInf (x : G) {e₁ e₂ : G} (he₁ : 𝒢.IsIdentity e₁) (he₂ : 𝒢.IsIdentity e₂)
    (hle₁ : e₁ ≤ 𝒢.dom x) (hle₂ : e₂ ≤ 𝒢.dom x) :
    𝒢.ran (hI.toIsOrderedGroupoid.restrict x (hI.idemInf e₁ e₂ he₁ he₂)
        (hI.idemInf_isIdentity e₁ e₂ he₁ he₂)
        ((hI.idemInf_le_left e₁ e₂ he₁ he₂).trans hle₁)) =
      hI.idemInf (𝒢.ran (hI.toIsOrderedGroupoid.restrict x e₁ he₁ hle₁))
        (𝒢.ran (hI.toIsOrderedGroupoid.restrict x e₂ he₂ hle₂))
        (𝒢.isIdentity_ran _) (𝒢.isIdentity_ran _) := by
  let hOG := hI.toIsOrderedGroupoid
  let r₁ := 𝒢.ran (hOG.restrict x e₁ he₁ hle₁); let r₂ := 𝒢.ran (hOG.restrict x e₂ he₂ hle₂)
  let m := hI.idemInf r₁ r₂ (𝒢.isIdentity_ran _) (𝒢.isIdentity_ran _)
  refine le_antisymm
    (hI.le_idemInf (𝒢.isIdentity_ran _) (𝒢.isIdentity_ran _)
      (hOG.ran_mono (hOG.restrict_mono _ he₁ _ hle₁ le_rfl (hI.idemInf_le_left e₁ e₂ he₁ he₂)))
      (hOG.ran_mono (hOG.restrict_mono _ he₂ _ hle₂ le_rfl (hI.idemInf_le_right e₁ e₂ he₁ he₂)))) ?_
  have hm_rx : m ≤ 𝒢.ran x :=
    (hI.idemInf_le_left r₁ r₂ _ _).trans (hOG.ran_mono (hOG.restrict_le x e₁ he₁ hle₁))
  have hm_id : 𝒢.IsIdentity m := hI.idemInf_isIdentity r₁ r₂ _ _
  let d := 𝒢.dom (hOG.corestrict x m hm_id hm_rx)
  have hd₁ : d ≤ e₁ := by
    have h1 := hOG.corestrict_mono hm_id (𝒢.isIdentity_ran _) hm_rx
      (hOG.ran_mono (hOG.restrict_le x e₁ he₁ hle₁)) le_rfl (hI.idemInf_le_left r₁ r₂ _ _)
    rw [hOG.corestrict_ran_restrict] at h1
    simpa only [d, hOG.dom_restrict] using hOG.dom_mono h1
  have hd₂ : d ≤ e₂ := by
    have h2 := hOG.corestrict_mono hm_id (𝒢.isIdentity_ran _) hm_rx
      (hOG.ran_mono (hOG.restrict_le x e₂ he₂ hle₂)) le_rfl (hI.idemInf_le_right r₁ r₂ _ _)
    rw [hOG.corestrict_ran_restrict] at h2
    simpa only [d, hOG.dom_restrict] using hOG.dom_mono h2
  have hle_m := hOG.restrict_mono (𝒢.isIdentity_dom _) (hI.idemInf_isIdentity e₁ e₂ he₁ he₂)
    (hOG.dom_mono (hOG.corestrict_le x m hm_id hm_rx))
    ((hI.idemInf_le_left e₁ e₂ he₁ he₂).trans hle₁) le_rfl (hI.le_idemInf he₁ he₂ hd₁ hd₂)
  rw [hOG.restrict_dom_corestrict] at hle_m
  simpa only [hOG.ran_corestrict] using hOG.ran_mono hle_m
end IsInductiveGroupoid
end OrderedGroupoid

/-! ### 2. From Inverse Semigroups to Inductive Groupoids (Lawson Prop. 4.1.1) -/

section OfInverseSemigroup
variable {S : Type u} [InverseSemigroup S]
/-- On composable pairs in `ofInverseSemigroup S`, partial multiplication is `s * t`. -/
@[simp, grind =] lemma ofInverseSemigroup_mul {s t : S} (h : (ofInverseSemigroup S).Comp s t) :
    (ofInverseSemigroup S).mul s t h = s * t :=
  (ofInverseSemigroup S).mul_eq_of_mul?_eq_some
    (ofInverseSemigroup_mul?_of_eq (ofInverseSemigroup_comp_iff.mp h)) h

/-- `ofInverseSemigroup S` is an ordered groupoid for any `PartialOrder S` matching `NaturalLE`. -/
theorem ofInverseSemigroup_isOrderedGroupoid_of_le_iff [PartialOrder S]
    (hle : ∀ a b : S, a ≤ b ↔ NaturalLE a b) : (ofInverseSemigroup S).IsOrderedGroupoid := by
  refine ⟨fun x y hxy ↦ ?_, fun x y u v _ _ hxu hyv ↦ ?_, fun x e he hle_d ↦ ?_⟩
  · rw [ofInverseSemigroup_inv, ofInverseSemigroup_inv, hle]; exact ((hle x y).mp hxy).star_mono
  · rw [ofInverseSemigroup_mul, ofInverseSemigroup_mul, hle]
    exact ((hle x u).mp hxu).mul_mono ((hle y v).mp hyv)
  · have he_idem : e ∈ idempotents S := ofInverseSemigroup_isIdentity_iff.mp he
    have he_star : star e = e := star_eq_self_of_mem_idempotents he_idem
    have hnat : NaturalLE e (star x * x) := by
      simpa only [ofInverseSemigroup_dom] using (hle e ((ofInverseSemigroup S).dom x)).mp hle_d
    have hxe_dom : star (x * e) * (x * e) = e := by
      have he_eq : e = (star x * x) * star e * e := naturalLE_iff.mp hnat
      rw [he_star, _root_.mul_assoc (star x * x), mem_idempotents_iff.mp he_idem] at he_eq
      calc star (x * e) * (x * e) = e * ((star x * x) * e) := by
            rw [star_mul, he_star]; simp only [_root_.mul_assoc]
        _ = e * e := by rw [← he_eq]
        _ = e := mem_idempotents_iff.mp he_idem
    refine ⟨x * e, ⟨(hle _ _).mpr ((exists_mul_idempotent_iff (x * e) x).mp ⟨e, he_idem, rfl⟩),
      by rw [ofInverseSemigroup_dom, hxe_dom]⟩, fun y ⟨hyx, hyd⟩ ↦ ?_⟩
    have hy_dom : star y * y = e := by simpa only [ofInverseSemigroup_dom] using hyd
    calc y = x * star y * y := naturalLE_iff.mp ((hle y x).mp hyx)
      _ = x * (star y * y) := _root_.mul_assoc x (star y) y
      _ = x * e := by rw [hy_dom]

/-- `ofInverseSemigroup S` is an inductive groupoid for any order matching `NaturalLE`. -/
theorem ofInverseSemigroup_isInductiveGroupoid_of_le_iff [PartialOrder S]
    (hle : ∀ a b : S, a ≤ b ↔ NaturalLE a b) : (ofInverseSemigroup S).IsInductiveGroupoid := by
  refine ⟨ofInverseSemigroup_isOrderedGroupoid_of_le_iff hle, fun e f he hf ↦ ?_⟩
  have he' : e ∈ idempotents S := ofInverseSemigroup_isIdentity_iff.mp he
  have hf' : f ∈ idempotents S := ofInverseSemigroup_isIdentity_iff.mp hf
  obtain ⟨h1, h2, h3⟩ := isGLB_pair_of_mem_idempotents he' hf'
  exact ⟨e * f, ofInverseSemigroup_isIdentity_iff.mpr (mul_mem_idempotents he' hf'),
    (hle _ _).mpr h1, (hle _ _).mpr h2,
    fun u _ hue huf ↦ (hle _ _).mpr (h3 u ((hle _ _).mp hue) ((hle _ _).mp huf))⟩

/-- Explicit formula for `restrict` in `ofInverseSemigroup S`: `(x | e) = x * e`. -/
theorem ofInverseSemigroup_restrict_eq [PartialOrder S]
    (hle : ∀ a b : S, a ≤ b ↔ NaturalLE a b) (x e : S)
    (he : (ofInverseSemigroup S).IsIdentity e) (hed : e ≤ (ofInverseSemigroup S).dom x) :
    (ofInverseSemigroup_isOrderedGroupoid_of_le_iff hle).restrict x e he hed = x * e := by
  have he' : e ∈ idempotents S := ofInverseSemigroup_isIdentity_iff.mp he
  have he_star : star e = e := star_eq_self_of_mem_idempotents he'
  have he_eq : e = (star x * x) * e := by
    have h1 := naturalLE_iff.mp (by simpa only [ofInverseSemigroup_dom] using (hle _ _).mp hed)
    rwa [he_star, _root_.mul_assoc (star x * x), mem_idempotents_iff.mp he'] at h1
  symm
  refine (ofInverseSemigroup_isOrderedGroupoid_of_le_iff hle).restrict_unique he hed
    ((hle _ _).mpr ((exists_mul_idempotent_iff (x * e) x).mp ⟨e, he', rfl⟩)) ?_
  rw [ofInverseSemigroup_dom, star_mul, he_star]
  calc e * star x * (x * e) = e * ((star x * x) * e) := by simp only [_root_.mul_assoc]
    _ = e * e := by rw [← he_eq]
    _ = e := mem_idempotents_iff.mp he'

/-- Explicit formula for `corestrict` in `ofInverseSemigroup S`: `(f | x) = f * x`. -/
theorem ofInverseSemigroup_corestrict_eq [PartialOrder S]
    (hle : ∀ a b : S, a ≤ b ↔ NaturalLE a b) (x f : S)
    (hf : (ofInverseSemigroup S).IsIdentity f) (hfr : f ≤ (ofInverseSemigroup S).ran x) :
    (ofInverseSemigroup_isOrderedGroupoid_of_le_iff hle).corestrict x f hf hfr = f * x := by
  have hf_star : star f = f :=
    star_eq_self_of_mem_idempotents (ofInverseSemigroup_isIdentity_iff.mp hf)
  have h1 := ofInverseSemigroup_restrict_eq hle (star x) f hf
    (by simpa only [ofInverseSemigroup_dom, star_star, ← ofInverseSemigroup_ran] using hfr)
  have hc : (ofInverseSemigroup_isOrderedGroupoid_of_le_iff hle).corestrict x f hf hfr =
      star (star x * f) := by
    simpa only [IsOrderedGroupoid.corestrict, ofInverseSemigroup_inv] using
      congrArg (ofInverseSemigroup S).inv h1
  rw [hc, star_mul, hf_star, star_star]

/-- Explicit formula for `idemInf` in `ofInverseSemigroup S`: `e ∧ f = e * f`. -/
theorem ofInverseSemigroup_idemInf_eq [PartialOrder S]
    (hle : ∀ a b : S, a ≤ b ↔ NaturalLE a b) (e f : S)
    (he : (ofInverseSemigroup S).IsIdentity e) (hf : (ofInverseSemigroup S).IsIdentity f) :
    (ofInverseSemigroup_isInductiveGroupoid_of_le_iff hle).idemInf e f he hf = e * f := by
  obtain ⟨h1, h2, h3⟩ := isGLB_pair_of_mem_idempotents
    (ofInverseSemigroup_isIdentity_iff.mp he) (ofInverseSemigroup_isIdentity_iff.mp hf)
  exact ((ofInverseSemigroup_isInductiveGroupoid_of_le_iff hle).idemInf_unique he hf
    ((hle _ _).mpr h1) ((hle _ _).mpr h2)
    (fun u _ hue huf ↦ (hle _ _).mpr (h3 u ((hle _ _).mp hue) ((hle _ _).mp huf)))).symm
end OfInverseSemigroup

/-- `ofInverseSemigroup S` equipped with `naturalPartialOrder S` is an ordered groupoid. -/
theorem ofInverseSemigroup_isOrderedGroupoid (S : Type u) [InverseSemigroup S] :
    @IsOrderedGroupoid S (ofInverseSemigroup S) (naturalPartialOrder S) :=
  @ofInverseSemigroup_isOrderedGroupoid_of_le_iff S _ (naturalPartialOrder S) fun _ _ ↦ Iff.rfl

/-- `ofInverseSemigroup S` equipped with `naturalPartialOrder S` is an inductive groupoid. -/
theorem ofInverseSemigroup_isInductiveGroupoid (S : Type u) [InverseSemigroup S] :
    @IsInductiveGroupoid S (ofInverseSemigroup S) (naturalPartialOrder S) :=
  @ofInverseSemigroup_isInductiveGroupoid_of_le_iff S _ (naturalPartialOrder S) fun _ _ ↦ Iff.rfl

/-- Every `Pseudogroup P` induces an inductive groupoid under its global `PartialOrder`. -/
theorem ofInverseSemigroup_isInductiveGroupoid_of_pseudogroup (P : Type u) [Pseudogroup P] :
    (ofInverseSemigroup P).IsInductiveGroupoid :=
  ofInverseSemigroup_isInductiveGroupoid_of_le_iff fun a b ↦
    (Pseudogroup.le_iff_eq_mul_star_self a b).trans naturalLE_iff.symm

/-! ### 3. Pseudoproduct and Ehresmann–Schein–Nambooripad Round-Trip (Lawson Prop. 4.1.7) -/

section Pseudoproduct
variable {G : Type u} {𝒢 : PartialGroupoid G} [PartialOrder G]

namespace IsInductiveGroupoid
variable (hI : 𝒢.IsInductiveGroupoid)
include hI
/-- The *pseudoproduct* `x ⊗ y := (x | e) * (e | y)` where `e = d(x) ∧ r(y)`. -/
noncomputable def pseudoproduct (x y : G) : G :=
  let e := hI.idemInf (𝒢.dom x) (𝒢.ran y) (𝒢.isIdentity_dom x) (𝒢.isIdentity_ran y)
  have he : 𝒢.IsIdentity e := hI.idemInf_isIdentity _ _ _ _
  𝒢.mul (hI.toIsOrderedGroupoid.restrict x e he (hI.idemInf_le_left _ _ _ _))
    (hI.toIsOrderedGroupoid.corestrict y e he (hI.idemInf_le_right _ _ _ _))
    (𝒢.comp_iff_dom_eq_ran.mpr ((hI.toIsOrderedGroupoid.dom_restrict x e he _).trans
      (hI.toIsOrderedGroupoid.ran_corestrict y e he _).symm))

/-- Definitional unfolding of `pseudoproduct`. -/
lemma pseudoproduct_def (x y : G) :
    hI.pseudoproduct x y =
      let e := hI.idemInf (𝒢.dom x) (𝒢.ran y) (𝒢.isIdentity_dom x) (𝒢.isIdentity_ran y)
      let he := hI.idemInf_isIdentity _ _ (𝒢.isIdentity_dom x) (𝒢.isIdentity_ran y)
      𝒢.mul (hI.toIsOrderedGroupoid.restrict x e he (hI.idemInf_le_left _ _ _ _))
        (hI.toIsOrderedGroupoid.corestrict y e he (hI.idemInf_le_right _ _ _ _))
        (𝒢.comp_iff_dom_eq_ran.mpr ((hI.toIsOrderedGroupoid.dom_restrict x e he _).trans
          (hI.toIsOrderedGroupoid.ran_corestrict y e he _).symm)) := rfl

/-- Domain of a pseudoproduct: `d(x ⊗ y) = d((d(x) ∧ r(y)) | y)`. -/
lemma dom_pseudoproduct (x y : G) :
    𝒢.dom (hI.pseudoproduct x y) =
      𝒢.dom (hI.toIsOrderedGroupoid.corestrict y
        (hI.idemInf (𝒢.dom x) (𝒢.ran y) (𝒢.isIdentity_dom x) (𝒢.isIdentity_ran y))
        (hI.idemInf_isIdentity _ _ _ _) (hI.idemInf_le_right _ _ _ _)) := by
  simp only [pseudoproduct_def, 𝒢.dom_mul]

/-- Range of a pseudoproduct: `r(x ⊗ y) = r(x | (d(x) ∧ r(y)))`. -/
lemma ran_pseudoproduct (x y : G) :
    𝒢.ran (hI.pseudoproduct x y) =
      𝒢.ran (hI.toIsOrderedGroupoid.restrict x
        (hI.idemInf (𝒢.dom x) (𝒢.ran y) (𝒢.isIdentity_dom x) (𝒢.isIdentity_ran y))
        (hI.idemInf_isIdentity _ _ _ _) (hI.idemInf_le_left _ _ _ _)) := by
  simp only [pseudoproduct_def, 𝒢.ran_mul]

/-- On composable pairs, `pseudoproduct` coincides with `𝒢.mul`. -/
theorem pseudoproduct_eq_mul {x y : G} (hxy : 𝒢.Comp x y) :
    hI.pseudoproduct x y = 𝒢.mul x y hxy := by
  have hd : 𝒢.dom x = 𝒢.ran y := 𝒢.comp_iff_dom_eq_ran.mp hxy
  have he_eq := hI.idemInf_eq_left_of_le (𝒢.isIdentity_dom x) (𝒢.isIdentity_ran y) hd.le
  exact mul_eq_of_eq _ hxy
    (hI.toIsOrderedGroupoid.restrict_unique _ _ le_rfl he_eq.symm).symm
    (hI.toIsOrderedGroupoid.corestrict_unique _ _ le_rfl (hd.symm.trans he_eq.symm)).symm

/-- Inversion is anti-multiplicative for `pseudoproduct`: `(x ⊗ y)⁻¹ = y⁻¹ ⊗ x⁻¹`. -/
theorem inv_pseudoproduct (x y : G) :
    𝒢.inv (hI.pseudoproduct x y) = hI.pseudoproduct (𝒢.inv y) (𝒢.inv x) := by
  let hOG := hI.toIsOrderedGroupoid
  let e := hI.idemInf (𝒢.dom x) (𝒢.ran y) (𝒢.isIdentity_dom x) (𝒢.isIdentity_ran y)
  let f := hI.idemInf (𝒢.dom (𝒢.inv y)) (𝒢.ran (𝒢.inv x))
    (𝒢.isIdentity_dom (𝒢.inv y)) (𝒢.isIdentity_ran (𝒢.inv x))
  have hef : e = f := le_antisymm
    (hI.le_idemInf (𝒢.isIdentity_dom (𝒢.inv y)) (𝒢.isIdentity_ran (𝒢.inv x))
      (by rw [𝒢.dom_inv]; exact hI.idemInf_le_right (𝒢.dom x) (𝒢.ran y) _ _)
      (by rw [𝒢.ran_inv]; exact hI.idemInf_le_left (𝒢.dom x) (𝒢.ran y) _ _))
    (hI.le_idemInf (𝒢.isIdentity_dom x) (𝒢.isIdentity_ran y)
      (by rw [← 𝒢.ran_inv]; exact hI.idemInf_le_right (𝒢.dom (𝒢.inv y)) (𝒢.ran (𝒢.inv x)) _ _)
      (by rw [← 𝒢.dom_inv]; exact hI.idemInf_le_left (𝒢.dom (𝒢.inv y)) (𝒢.ran (𝒢.inv x)) _ _))
  rw [pseudoproduct_def, 𝒢.inv_mul, pseudoproduct_def]
  exact mul_eq_of_eq _ _
    (hOG.restrict_unique _ _ (by rw [hOG.inv_corestrict]; exact hOG.restrict_le _ _ _ _)
      (by rw [𝒢.dom_inv, hOG.ran_corestrict]; exact hef))
    (hOG.corestrict_unique _ _ (by rw [hOG.inv_restrict]; exact hOG.corestrict_le _ _ _ _)
      (by rw [𝒢.ran_inv, hOG.dom_restrict]; exact hef))

/-- Associativity of `pseudoproduct`: `(x ⊗ y) ⊗ z = x ⊗ (y ⊗ z)`. -/
theorem pseudoproduct_assoc (x y z : G) :
    hI.pseudoproduct (hI.pseudoproduct x y) z = hI.pseudoproduct x (hI.pseudoproduct y z) := by
  let hOG := hI.toIsOrderedGroupoid
  let e₁ := hI.idemInf (𝒢.dom x) (𝒢.ran y) (𝒢.isIdentity_dom x) (𝒢.isIdentity_ran y)
  have he₁ : 𝒢.IsIdentity e₁ := hI.idemInf_isIdentity _ _ _ _
  let e₂ := hI.idemInf (𝒢.dom y) (𝒢.ran z) (𝒢.isIdentity_dom y) (𝒢.isIdentity_ran z)
  have he₂ : 𝒢.IsIdentity e₂ := hI.idemInf_isIdentity _ _ _ _
  let x₁ := hOG.restrict x e₁ he₁ (hI.idemInf_le_left _ _ _ _)
  let y₁ := hOG.corestrict y e₁ he₁ (hI.idemInf_le_right _ _ _ _)
  let y₂ := hOG.restrict y e₂ he₂ (hI.idemInf_le_left _ _ _ _)
  let z₂ := hOG.corestrict z e₂ he₂ (hI.idemInf_le_right _ _ _ _)
  let u := hI.idemInf (𝒢.dom (hI.pseudoproduct x y)) (𝒢.ran z)
    (𝒢.isIdentity_dom _) (𝒢.isIdentity_ran z)
  have hu : 𝒢.IsIdentity u := hI.idemInf_isIdentity _ _ _ _
  have hdom_xy : 𝒢.dom (hI.pseudoproduct x y) = 𝒢.dom y₁ := hI.dom_pseudoproduct x y
  have hran_yz : 𝒢.ran (hI.pseudoproduct y z) = 𝒢.ran y₂ := hI.ran_pseudoproduct y z
  have hu_le_dxy : u ≤ 𝒢.dom (hI.pseudoproduct x y) := hI.idemInf_le_left _ _ _ _
  have hu_le_rz : u ≤ 𝒢.ran z := hI.idemInf_le_right _ _ _ _
  have hu_le_dy₁ : u ≤ 𝒢.dom y₁ := hdom_xy ▸ hu_le_dxy
  have hu_le_dy : u ≤ 𝒢.dom y := hu_le_dy₁.trans (hOG.dom_mono (hOG.corestrict_le y e₁ he₁ _))
  have hu_eq : u = hI.idemInf (𝒢.dom y₁) e₂ (𝒢.isIdentity_dom y₁) he₂ :=
    le_antisymm (hI.le_idemInf (𝒢.isIdentity_dom y₁) he₂ hu_le_dy₁
        (hI.le_idemInf (𝒢.isIdentity_dom y) (𝒢.isIdentity_ran z) hu_le_dy hu_le_rz))
      (hI.le_idemInf (𝒢.isIdentity_dom _) (𝒢.isIdentity_ran z)
        (hdom_xy.symm ▸ hI.idemInf_le_left (𝒢.dom y₁) e₂ _ _)
        ((hI.idemInf_le_right (𝒢.dom y₁) e₂ _ _).trans
          (hI.idemInf_le_right (𝒢.dom y) (𝒢.ran z) _ _)))
  let v := 𝒢.ran (hOG.restrict y u hu hu_le_dy)
  have hv_id : 𝒢.IsIdentity v := 𝒢.isIdentity_ran _
  have hv_eq_inf : v = hI.idemInf e₁ (𝒢.ran y₂) he₁ (𝒢.isIdentity_ran y₂) := by
    have h := hI.ran_restrict_idemInf y (𝒢.isIdentity_dom y₁) he₂
      (hOG.dom_mono (hOG.corestrict_le y e₁ he₁ _)) (hI.idemInf_le_left (𝒢.dom y) (𝒢.ran z) _ _)
    have hleft : 𝒢.ran (hOG.restrict y (𝒢.dom y₁) (𝒢.isIdentity_dom y₁)
        (hOG.dom_mono (hOG.corestrict_le y e₁ he₁ _))) = e₁ := by
      rw [hOG.restrict_dom_corestrict, hOG.ran_corestrict]
    have hcongr : hOG.restrict y u hu hu_le_dy = hOG.restrict y
        (hI.idemInf (𝒢.dom y₁) e₂ (𝒢.isIdentity_dom y₁) he₂) (hI.idemInf_isIdentity _ _ _ _)
        ((hI.idemInf_le_left _ _ _ _).trans (hOG.dom_mono (hOG.corestrict_le y e₁ he₁ _))) :=
      hOG.restrict_congr hu_eq _ _ _ _
    change 𝒢.ran (hOG.restrict y u hu hu_le_dy) = _
    rw [hcongr, h]
    exact hI.idemInf_unique he₁ (𝒢.isIdentity_ran y₂)
      ((hI.idemInf_le_left _ _ _ _).trans_eq hleft)
      (hI.idemInf_le_right _ _ _ _)
      (fun t _ ht1 ht2 ↦ hI.le_idemInf _ _ (ht1.trans_eq hleft.symm) ht2)
  let w := hI.idemInf (𝒢.dom x) (𝒢.ran (hI.pseudoproduct y z))
    (𝒢.isIdentity_dom x) (𝒢.isIdentity_ran _)
  have hw_le_dx : w ≤ 𝒢.dom x := hI.idemInf_le_left _ _ _ _
  have hw_le_ryz : w ≤ 𝒢.ran (hI.pseudoproduct y z) := hI.idemInf_le_right _ _ _ _
  have hw_le_ry₂ : w ≤ 𝒢.ran y₂ := hran_yz ▸ hw_le_ryz
  have hw_eq_v : w = v := by
    rw [hv_eq_inf]
    refine le_antisymm (hI.le_idemInf he₁ (𝒢.isIdentity_ran y₂)
        (hI.le_idemInf (𝒢.isIdentity_dom x) (𝒢.isIdentity_ran y) hw_le_dx
          (hw_le_ry₂.trans (hOG.ran_mono (hOG.restrict_le y e₂ he₂ _)))) hw_le_ry₂)
      (hI.le_idemInf (𝒢.isIdentity_dom x) (𝒢.isIdentity_ran _)
        ((hI.idemInf_le_left e₁ (𝒢.ran y₂) _ _).trans (hI.idemInf_le_left (𝒢.dom x) (𝒢.ran y) _ _))
        (hran_yz.symm ▸ hI.idemInf_le_right e₁ (𝒢.ran y₂) _ _))
  have hv_le_dx : v ≤ 𝒢.dom x := hw_eq_v ▸ hw_le_dx
  have hv_le_ry : v ≤ 𝒢.ran y := hOG.ran_mono (hOG.restrict_le y u hu hu_le_dy)
  let a := hOG.restrict x v hv_id hv_le_dx
  let b := hOG.restrict y u hu hu_le_dy
  let c := hOG.corestrict z u hu hu_le_rz
  have hab : 𝒢.Comp a b := 𝒢.comp_iff_dom_eq_ran.mpr (hOG.dom_restrict x v hv_id hv_le_dx)
  have hbc : 𝒢.Comp b c := 𝒢.comp_iff_dom_eq_ran.mpr
    ((hOG.dom_restrict y u hu hu_le_dy).trans (hOG.ran_corestrict z u hu _).symm)
  have hxy_comp : 𝒢.Comp x₁ y₁ := 𝒢.comp_iff_dom_eq_ran.mpr
    ((hOG.dom_restrict x e₁ he₁ _).trans (hOG.ran_corestrict y e₁ he₁ _).symm)
  have hyz_comp : 𝒢.Comp y₂ z₂ := 𝒢.comp_iff_dom_eq_ran.mpr
    ((hOG.dom_restrict y e₂ he₂ _).trans (hOG.ran_corestrict z e₂ he₂ _).symm)
  have hLHS : hOG.restrict (hI.pseudoproduct x y) u hu hu_le_dxy = 𝒢.mul a b hab := by
    have hr := hOG.restrict_mul hxy_comp hu hu_le_dxy
    have hb_eq : hOG.restrict y₁ u hu hu_le_dy₁ = b := hOG.restrict_unique hu hu_le_dy
      ((hOG.restrict_le y₁ u hu _).trans (hOG.corestrict_le y e₁ he₁ _))
      (hOG.dom_restrict y₁ u hu _)
    have ha_eq : hOG.restrict x₁ (𝒢.ran (hOG.restrict y₁ u hu hu_le_dy₁)) (𝒢.isIdentity_ran _)
        ((hOG.ran_mono (hOG.restrict_le y₁ u hu _)).trans_eq
          (𝒢.comp_iff_dom_eq_ran.mp hxy_comp).symm) = a :=
      hOG.restrict_unique hv_id hv_le_dx
        ((hOG.restrict_le _ _ _ _).trans (hOG.restrict_le x e₁ he₁ _))
        (by rw [hOG.dom_restrict, hb_eq])
    exact hr.trans (mul_eq_of_eq _ hab ha_eq hb_eq)
  have hRHS : hOG.corestrict (hI.pseudoproduct y z) w (hI.idemInf_isIdentity _ _ _ _) hw_le_ryz =
      𝒢.mul b c hbc := by
    have hc_mul := hOG.corestrict_mul hyz_comp (hI.idemInf_isIdentity _ _ _ _) hw_le_ryz
    have hb_eq : hOG.corestrict y₂ w (hI.idemInf_isIdentity _ _ _ _) hw_le_ry₂ = b :=
      (hOG.corestrict_unique hv_id hv_le_ry
        ((hOG.corestrict_le y₂ w _ _).trans (hOG.restrict_le y e₂ he₂ _))
        (by rw [hOG.ran_corestrict, hw_eq_v])).trans (hOG.corestrict_ran_restrict y u hu hu_le_dy)
    have hc_eq : hOG.corestrict z₂
        (𝒢.dom (hOG.corestrict y₂ w (hI.idemInf_isIdentity _ _ _ _) hw_le_ry₂))
        (𝒢.isIdentity_dom _)
        ((hOG.dom_mono (hOG.corestrict_le y₂ w _ _)).trans_eq
          (𝒢.comp_iff_dom_eq_ran.mp hyz_comp)) = c :=
      hOG.corestrict_unique hu hu_le_rz
        ((hOG.corestrict_le _ _ _ _).trans (hOG.corestrict_le z e₂ he₂ _))
        (by rw [hOG.ran_corestrict, hb_eq, hOG.dom_restrict])
    exact hc_mul.trans (mul_eq_of_eq _ hbc hb_eq hc_eq)
  have ha_rhs : hOG.restrict x w (hI.idemInf_isIdentity _ _ _ _) hw_le_dx = a :=
    hOG.restrict_congr hw_eq_v _ _ _ _
  calc hI.pseudoproduct (hI.pseudoproduct x y) z
      = 𝒢.mul (𝒢.mul a b hab) c (𝒢.comp_mul_left hab hbc) := mul_eq_of_eq _ _ hLHS rfl
    _ = 𝒢.mul a (𝒢.mul b c hbc) (𝒢.comp_mul_right hab hbc) := (𝒢.mul_assoc hab hbc).symm
    _ = hI.pseudoproduct x (hI.pseudoproduct y z) := (mul_eq_of_eq _ _ ha_rhs hRHS).symm

/-- On two identities `e, f`, the pseudoproduct equals their binary meet `e ∧ f`. -/
theorem pseudoproduct_of_isIdentity {e f : G} (he : 𝒢.IsIdentity e) (hf : 𝒢.IsIdentity f) :
    hI.pseudoproduct e f = hI.idemInf e f he hf := by
  let hOG := hI.toIsOrderedGroupoid
  have hm_eq : hI.idemInf (𝒢.dom e) (𝒢.ran f) (𝒢.isIdentity_dom e) (𝒢.isIdentity_ran f) =
      hI.idemInf e f he hf := le_antisymm
    (hI.le_idemInf he hf
      ((hI.idemInf_le_left (𝒢.dom e) (𝒢.ran f) _ _).trans_eq (𝒢.dom_eq_of_isIdentity he))
      ((hI.idemInf_le_right (𝒢.dom e) (𝒢.ran f) _ _).trans_eq (𝒢.ran_eq_of_isIdentity hf)))
    (hI.le_idemInf (𝒢.isIdentity_dom e) (𝒢.isIdentity_ran f)
      (by rw [𝒢.dom_eq_of_isIdentity he]; exact hI.idemInf_le_left e f he hf)
      (by rw [𝒢.ran_eq_of_isIdentity hf]; exact hI.idemInf_le_right e f he hf))
  let m := hI.idemInf e f he hf
  have h1 : hOG.restrict e _ (hI.idemInf_isIdentity _ _ _ _) (hI.idemInf_le_left _ _ _ _) = m :=
    (hOG.restrict_of_isIdentity he _ _).trans hm_eq
  have h2 : hOG.corestrict f _ (hI.idemInf_isIdentity _ _ _ _) (hI.idemInf_le_right _ _ _ _) = m :=
    (hOG.corestrict_of_isIdentity hf _ _).trans hm_eq
  have hm_id := hI.idemInf_isIdentity e f he hf
  exact (mul_eq_of_eq _ (𝒢.comp_of_isIdentity_self hm_id) h1 h2).trans
    (𝒢.mul_left_of_isIdentity hm_id _)

/-- An element is idempotent under `pseudoproduct` iff it is an identity of `𝒢`. -/
theorem pseudoproduct_self_eq_iff {x : G} : hI.pseudoproduct x x = x ↔ 𝒢.IsIdentity x := by
  let hOG := hI.toIsOrderedGroupoid
  refine ⟨fun hx ↦ ?_, fun hx ↦ (hI.pseudoproduct_of_isIdentity hx hx).trans (hI.idemInf_idem hx)⟩
  let e := hI.idemInf (𝒢.dom x) (𝒢.ran x) (𝒢.isIdentity_dom x) (𝒢.isIdentity_ran x)
  have he : 𝒢.IsIdentity e := hI.idemInf_isIdentity _ _ _ _
  have hx_eq : hOG.restrict x e he (hI.idemInf_le_left _ _ _ _) = x :=
    (hOG.corestrict_unique (𝒢.isIdentity_ran x) le_rfl (hOG.restrict_le x e he _)
      (by rw [← hI.ran_pseudoproduct x x, hx])).trans (hOG.corestrict_ran x)
  have hx_eq' : hOG.corestrict x e he (hI.idemInf_le_right _ _ _ _) = x :=
    (hOG.restrict_unique (𝒢.isIdentity_dom x) le_rfl (hOG.corestrict_le x e he _)
      (by rw [← hI.dom_pseudoproduct x x, hx])).trans (hOG.restrict_dom x)
  have hdx : 𝒢.dom x = e := (congrArg 𝒢.dom hx_eq.symm).trans (hOG.dom_restrict x e he _)
  have hrx : 𝒢.ran x = e := (congrArg 𝒢.ran hx_eq'.symm).trans (hOG.ran_corestrict x e he _)
  have hcomp : 𝒢.Comp x x := 𝒢.comp_iff_dom_eq_ran.mpr (hdx.trans hrx.symm)
  rw [hI.pseudoproduct_eq_mul hcomp] at hx
  exact 𝒢.isIdentity_iff_mul?_self_eq_some.mpr ((𝒢.mul?_eq_some hcomp).trans (congrArg some hx))

/-- `(x ⊗ x⁻¹) ⊗ x = x` in every inductive groupoid. -/
theorem pseudoproduct_inv_pseudoproduct (x : G) :
    hI.pseudoproduct (hI.pseudoproduct x (𝒢.inv x)) x = x := by
  rw [hI.pseudoproduct_eq_mul (𝒢.comp_self_inv x), 𝒢.mul_self_inv,
    hI.pseudoproduct_eq_mul (𝒢.comp_ran x), 𝒢.mul_ran]

/-- Right pseudoproduct with an identity `e` is restriction to `d(x) ∧ e`. -/
theorem pseudoproduct_of_right_isIdentity (x : G) {e : G} (he : 𝒢.IsIdentity e) :
    hI.pseudoproduct x e =
      hI.toIsOrderedGroupoid.restrict x (hI.idemInf (𝒢.dom x) e (𝒢.isIdentity_dom x) he)
        (hI.idemInf_isIdentity _ _ _ _) (hI.idemInf_le_left _ _ _ _) := by
  let hOG := hI.toIsOrderedGroupoid
  let m := hI.idemInf (𝒢.dom x) (𝒢.ran e) (𝒢.isIdentity_dom x) (𝒢.isIdentity_ran e)
  have hm : m = hI.idemInf (𝒢.dom x) e (𝒢.isIdentity_dom x) he := le_antisymm
    (hI.le_idemInf (𝒢.isIdentity_dom x) he (hI.idemInf_le_left (𝒢.dom x) (𝒢.ran e) _ _)
      (by rw [← 𝒢.ran_eq_of_isIdentity he]; exact hI.idemInf_le_right (𝒢.dom x) (𝒢.ran e) _ _))
    (hI.le_idemInf (𝒢.isIdentity_dom x) (𝒢.isIdentity_ran e) (hI.idemInf_le_left (𝒢.dom x) e _ _)
      (by rw [𝒢.ran_eq_of_isIdentity he]; exact hI.idemInf_le_right (𝒢.dom x) e _ _))
  have hce : hOG.corestrict e m (hI.idemInf_isIdentity _ _ _ _) (hI.idemInf_le_right _ _ _ _) = m :=
    hOG.corestrict_of_isIdentity he _ _
  let x' := hOG.restrict x m (hI.idemInf_isIdentity _ _ _ _) (hI.idemInf_le_left _ _ _ _)
  have hmul : hI.pseudoproduct x e = x' :=
    (mul_eq_of_eq _ (𝒢.comp_dom x') rfl (hce.trans (hOG.dom_restrict x m _ _).symm)).trans
      (𝒢.mul_dom x')
  exact hmul.trans (hOG.restrict_congr hm _ _ _ _)

/-- Canonical `InverseSemigroup` structure on an inductive groupoid `(G, 𝒢, ≤)` with multiplication
`pseudoproduct` and involution `𝒢.inv`. -/
@[instance_reducible] noncomputable def toInverseSemigroup : InverseSemigroup G where
  mul := hI.pseudoproduct
  mul_assoc := hI.pseudoproduct_assoc
  star := 𝒢.inv
  star_involutive := 𝒢.inv_inv
  star_mul := hI.inv_pseudoproduct
  mul_star_mul_self := hI.pseudoproduct_inv_pseudoproduct
  comm_of_idempotent {e f} he hf := by
    have he' := hI.pseudoproduct_self_eq_iff.mp he
    have hf' := hI.pseudoproduct_self_eq_iff.mp hf
    change hI.pseudoproduct e f = hI.pseudoproduct f e
    rw [hI.pseudoproduct_of_isIdentity he' hf', hI.pseudoproduct_of_isIdentity hf' he',
      hI.idemInf_comm he' hf']

/-- Idempotents of `hI.toInverseSemigroup` are precisely the identities of `𝒢`. -/
theorem mem_idempotents_toInverseSemigroup_iff {x : G} :
    x ∈ @idempotents G hI.toInverseSemigroup.toSemigroup ↔ 𝒢.IsIdentity x :=
  hI.pseudoproduct_self_eq_iff

/-- **Order round-trip**: the natural partial order of `toInverseSemigroup` agrees with `≤`. -/
theorem naturalLE_toInverseSemigroup_iff {x y : G} :
    @NaturalLE G hI.toInverseSemigroup x y ↔ x ≤ y := by
  let _ : InverseSemigroup G := hI.toInverseSemigroup
  rw [naturalLE_iff]
  have hprod : y * star x * x = hI.pseudoproduct y (𝒢.dom x) := by
    change hI.pseudoproduct (hI.pseudoproduct y (𝒢.inv x)) x = _
    rw [hI.pseudoproduct_assoc, hI.pseudoproduct_eq_mul (𝒢.comp_inv_self x), 𝒢.mul_inv_self]
  rw [hprod, hI.pseudoproduct_of_right_isIdentity y (𝒢.isIdentity_dom x)]
  refine ⟨fun hx ↦ hx ▸ hI.toIsOrderedGroupoid.restrict_le y _ _ _, fun hxy ↦ ?_⟩
  have hinf := hI.idemInf_eq_right_of_le (𝒢.isIdentity_dom y) (𝒢.isIdentity_dom x)
    (hI.toIsOrderedGroupoid.dom_mono hxy)
  exact hI.toIsOrderedGroupoid.restrict_unique _ _ hxy hinf.symm

/-- **Groupoid round-trip**: `ofInverseSemigroup` of `toInverseSemigroup` strictly recovers `𝒢`. -/
theorem ofInverseSemigroup_toInverseSemigroup_eq :
    @ofInverseSemigroup G hI.toInverseSemigroup = 𝒢 := by
  let _ : InverseSemigroup G := hI.toInverseSemigroup
  have hdom : ∀ x : G, star x * x = 𝒢.dom x := fun x ↦
    (hI.pseudoproduct_eq_mul (𝒢.comp_inv_self x)).trans (𝒢.mul_inv_self x)
  have hran : ∀ y : G, y * star y = 𝒢.ran y := fun y ↦
    (hI.pseudoproduct_eq_mul (𝒢.comp_self_inv y)).trans (𝒢.mul_self_inv y)
  refine PartialGroupoid.ext (funext fun x ↦ funext fun y ↦ ?_)
  by_cases hxy : 𝒢.Comp x y
  · have heq : star x * x = y * star y := by
      rw [hdom x, hran y]; exact 𝒢.comp_iff_dom_eq_ran.mp hxy
    rw [ofInverseSemigroup_mul?_of_eq heq, 𝒢.mul?_eq_some hxy]
    exact congrArg some (hI.pseudoproduct_eq_mul hxy)
  · have hnc : ¬ (ofInverseSemigroup G).Comp x y := by
      rw [ofInverseSemigroup_comp_iff, hdom x, hran y, ← 𝒢.comp_iff_dom_eq_ran]; exact hxy
    rw [(ofInverseSemigroup G).mul?_eq_none_iff.mpr hnc, 𝒢.mul?_eq_none_iff.mpr hxy]
end IsInductiveGroupoid

/-- **Semigroup round-trip**: on `ofInverseSemigroup S`, `pseudoproduct` recovers `x * y`. -/
theorem ofInverseSemigroup_pseudoproduct_eq {S : Type u} [InverseSemigroup S] [PartialOrder S]
    (hle : ∀ a b : S, a ≤ b ↔ NaturalLE a b) (x y : S) :
    (ofInverseSemigroup_isInductiveGroupoid_of_le_iff hle).pseudoproduct x y = x * y := by
  rw [IsInductiveGroupoid.pseudoproduct_def, ofInverseSemigroup_mul,
    ofInverseSemigroup_restrict_eq hle, ofInverseSemigroup_corestrict_eq hle,
    ofInverseSemigroup_idemInf_eq hle, ofInverseSemigroup_dom, ofInverseSemigroup_ran]
  have hidem : (star x * x) * (y * star y) ∈ idempotents S :=
    mul_mem_idempotents (star_mul_self_mem_idempotents x) (mul_star_self_mem_idempotents y)
  calc (x * ((star x * x) * (y * star y))) * (((star x * x) * (y * star y)) * y)
      = x * (((star x * x) * (y * star y)) * ((star x * x) * (y * star y))) * y := by
          simp only [_root_.mul_assoc]
    _ = (x * star x * x) * (y * star y * y) := by
          rw [mem_idempotents_iff.mp hidem]; simp only [_root_.mul_assoc]
    _ = x * y := by rw [InverseSemigroup.mul_star_mul_self, InverseSemigroup.mul_star_mul_self]
end Pseudoproduct

/-! ### 4. Ordered & Inductive Homomorphisms (Lawson Theorem 4.1.8) -/

section Homomorphisms
variable {G₁ : Type u} {G₂ : Type v} {G₃ : Type w}
/-- An *ordered groupoid homomorphism* is a monotone partial groupoid homomorphism. -/
def IsOrderedHom (𝒢₁ : PartialGroupoid G₁) [PartialOrder G₁]
    (𝒢₂ : PartialGroupoid G₂) [PartialOrder G₂] (φ : G₁ → G₂) : Prop :=
  𝒢₁.IsHom 𝒢₂ φ ∧ Monotone φ

/-- Definitional unfolding of `IsOrderedHom`. -/
lemma isOrderedHom_def (𝒢₁ : PartialGroupoid G₁) [PartialOrder G₁]
    (𝒢₂ : PartialGroupoid G₂) [PartialOrder G₂] (φ : G₁ → G₂) :
    𝒢₁.IsOrderedHom 𝒢₂ φ = (𝒢₁.IsHom 𝒢₂ φ ∧ Monotone φ) := rfl

/-- Simp characterization of `IsOrderedHom`. -/
@[simp, grind =] theorem isOrderedHom_iff {𝒢₁ : PartialGroupoid G₁} [PartialOrder G₁]
    {𝒢₂ : PartialGroupoid G₂} [PartialOrder G₂] {φ : G₁ → G₂} :
    𝒢₁.IsOrderedHom 𝒢₂ φ ↔ 𝒢₁.IsHom 𝒢₂ φ ∧ Monotone φ := Iff.rfl

/-- The identity map is an ordered groupoid homomorphism. -/
lemma isOrderedHom_id (𝒢 : PartialGroupoid G₁) [PartialOrder G₁] : 𝒢.IsOrderedHom 𝒢 id :=
  ⟨isHom_id 𝒢, monotone_id⟩

/-- Composition of ordered groupoid homomorphisms. -/
lemma IsOrderedHom.comp {𝒢₁ : PartialGroupoid G₁} [PartialOrder G₁]
    {𝒢₂ : PartialGroupoid G₂} [PartialOrder G₂] {𝒢₃ : PartialGroupoid G₃} [PartialOrder G₃]
    {φ : G₁ → G₂} {ψ : G₂ → G₃} (hψ : 𝒢₂.IsOrderedHom 𝒢₃ ψ) (hφ : 𝒢₁.IsOrderedHom 𝒢₂ φ) :
    𝒢₁.IsOrderedHom 𝒢₃ (ψ ∘ φ) := ⟨hψ.1.comp hφ.1, hψ.2.comp hφ.2⟩

/-- Ordered groupoid homomorphisms preserve restrictions. -/
theorem IsOrderedHom.map_restrict {𝒢₁ : PartialGroupoid G₁} [PartialOrder G₁]
    {𝒢₂ : PartialGroupoid G₂} [PartialOrder G₂]
    (h₁ : 𝒢₁.IsOrderedGroupoid) (h₂ : 𝒢₂.IsOrderedGroupoid) {φ : G₁ → G₂}
    (hφ : 𝒢₁.IsOrderedHom 𝒢₂ φ) (x e : G₁) (he : 𝒢₁.IsIdentity e) (hle : e ≤ 𝒢₁.dom x) :
    φ (h₁.restrict x e he hle) =
      h₂.restrict (φ x) (φ e) (hφ.1.map_isIdentity he) (hφ.1.map_dom x ▸ hφ.2 hle) :=
  h₂.restrict_unique (hφ.1.map_isIdentity he) (hφ.1.map_dom x ▸ hφ.2 hle)
    (hφ.2 (h₁.restrict_le x e he hle)) (by rw [← hφ.1.map_dom, h₁.dom_restrict])

/-- Ordered groupoid homomorphisms preserve corestrictions. -/
theorem IsOrderedHom.map_corestrict {𝒢₁ : PartialGroupoid G₁} [PartialOrder G₁]
    {𝒢₂ : PartialGroupoid G₂} [PartialOrder G₂]
    (h₁ : 𝒢₁.IsOrderedGroupoid) (h₂ : 𝒢₂.IsOrderedGroupoid) {φ : G₁ → G₂}
    (hφ : 𝒢₁.IsOrderedHom 𝒢₂ φ) (x e : G₁) (he : 𝒢₁.IsIdentity e) (hle : e ≤ 𝒢₁.ran x) :
    φ (h₁.corestrict x e he hle) =
      h₂.corestrict (φ x) (φ e) (hφ.1.map_isIdentity he) (hφ.1.map_ran x ▸ hφ.2 hle) :=
  h₂.corestrict_unique (hφ.1.map_isIdentity he) (hφ.1.map_ran x ▸ hφ.2 hle)
    (hφ.2 (h₁.corestrict_le x e he hle)) (by rw [← hφ.1.map_ran, h₁.ran_corestrict])

/-- An *inductive groupoid homomorphism* is an ordered homomorphism preserving binary identity
meets `idemInf`. -/
def IsInductiveHom (𝒢₁ : PartialGroupoid G₁) [PartialOrder G₁]
    (𝒢₂ : PartialGroupoid G₂) [PartialOrder G₂]
    (h₁ : 𝒢₁.IsInductiveGroupoid) (h₂ : 𝒢₂.IsInductiveGroupoid) (φ : G₁ → G₂) : Prop :=
  𝒢₁.IsOrderedHom 𝒢₂ φ ∧
    ∀ (hφ : 𝒢₁.IsHom 𝒢₂ φ) (e f : G₁) (he : 𝒢₁.IsIdentity e) (hf : 𝒢₁.IsIdentity f),
      φ (h₁.idemInf e f he hf) =
        h₂.idemInf (φ e) (φ f) (hφ.map_isIdentity he) (hφ.map_isIdentity hf)

/-- Definitional unfolding of `IsInductiveHom`. -/
lemma isInductiveHom_def (𝒢₁ : PartialGroupoid G₁) [PartialOrder G₁]
    (𝒢₂ : PartialGroupoid G₂) [PartialOrder G₂]
    (h₁ : 𝒢₁.IsInductiveGroupoid) (h₂ : 𝒢₂.IsInductiveGroupoid) (φ : G₁ → G₂) :
    𝒢₁.IsInductiveHom 𝒢₂ h₁ h₂ φ = (𝒢₁.IsOrderedHom 𝒢₂ φ ∧
      ∀ (hφ : 𝒢₁.IsHom 𝒢₂ φ) (e f : G₁) (he : 𝒢₁.IsIdentity e) (hf : 𝒢₁.IsIdentity f),
        φ (h₁.idemInf e f he hf) =
          h₂.idemInf (φ e) (φ f) (hφ.map_isIdentity he) (hφ.map_isIdentity hf)) := rfl

/-- Simp characterization of `IsInductiveHom`. -/
@[simp, grind =] theorem isInductiveHom_iff {𝒢₁ : PartialGroupoid G₁} [PartialOrder G₁]
    {𝒢₂ : PartialGroupoid G₂} [PartialOrder G₂]
    {h₁ : 𝒢₁.IsInductiveGroupoid} {h₂ : 𝒢₂.IsInductiveGroupoid} {φ : G₁ → G₂} :
    𝒢₁.IsInductiveHom 𝒢₂ h₁ h₂ φ ↔ 𝒢₁.IsOrderedHom 𝒢₂ φ ∧
      ∀ (hφ : 𝒢₁.IsHom 𝒢₂ φ) (e f : G₁) (he : 𝒢₁.IsIdentity e) (hf : 𝒢₁.IsIdentity f),
        φ (h₁.idemInf e f he hf) =
          h₂.idemInf (φ e) (φ f) (hφ.map_isIdentity he) (hφ.map_isIdentity hf) := Iff.rfl

/-- Extract `IsHom` from `IsInductiveHom`. -/
lemma IsInductiveHom.toIsHom {𝒢₁ : PartialGroupoid G₁} [PartialOrder G₁]
    {𝒢₂ : PartialGroupoid G₂} [PartialOrder G₂] {h₁ : 𝒢₁.IsInductiveGroupoid}
    {h₂ : 𝒢₂.IsInductiveGroupoid} {φ : G₁ → G₂} (h : 𝒢₁.IsInductiveHom 𝒢₂ h₁ h₂ φ) :
    𝒢₁.IsHom 𝒢₂ φ := h.1.1

/-- Extract `Monotone` from `IsInductiveHom`. -/
lemma IsInductiveHom.monotone {𝒢₁ : PartialGroupoid G₁} [PartialOrder G₁]
    {𝒢₂ : PartialGroupoid G₂} [PartialOrder G₂] {h₁ : 𝒢₁.IsInductiveGroupoid}
    {h₂ : 𝒢₂.IsInductiveGroupoid} {φ : G₁ → G₂} (h : 𝒢₁.IsInductiveHom 𝒢₂ h₁ h₂ φ) :
    Monotone φ := h.1.2

/-- Meet-preservation projection of `IsInductiveHom`. -/
lemma IsInductiveHom.map_idemInf {𝒢₁ : PartialGroupoid G₁} [PartialOrder G₁]
    {𝒢₂ : PartialGroupoid G₂} [PartialOrder G₂] {h₁ : 𝒢₁.IsInductiveGroupoid}
    {h₂ : 𝒢₂.IsInductiveGroupoid} {φ : G₁ → G₂} (h : 𝒢₁.IsInductiveHom 𝒢₂ h₁ h₂ φ)
    {e f : G₁} (he : 𝒢₁.IsIdentity e) (hf : 𝒢₁.IsIdentity f) :
    φ (h₁.idemInf e f he hf) =
      h₂.idemInf (φ e) (φ f) (h.toIsHom.map_isIdentity he) (h.toIsHom.map_isIdentity hf) :=
  h.2 h.1.1 e f he hf

/-- The identity map is an inductive groupoid homomorphism. -/
lemma isInductiveHom_id (𝒢 : PartialGroupoid G₁) [PartialOrder G₁] (hI : 𝒢.IsInductiveGroupoid) :
    𝒢.IsInductiveHom 𝒢 hI hI id := ⟨isOrderedHom_id 𝒢, fun _ _ _ _ _ ↦ rfl⟩

/-- Composition of inductive groupoid homomorphisms. -/
lemma IsInductiveHom.comp {𝒢₁ : PartialGroupoid G₁} [PartialOrder G₁]
    {𝒢₂ : PartialGroupoid G₂} [PartialOrder G₂] {𝒢₃ : PartialGroupoid G₃} [PartialOrder G₃]
    {h₁ : 𝒢₁.IsInductiveGroupoid} {h₂ : 𝒢₂.IsInductiveGroupoid} {h₃ : 𝒢₃.IsInductiveGroupoid}
    {φ : G₁ → G₂} {ψ : G₂ → G₃}
    (hψ : 𝒢₂.IsInductiveHom 𝒢₃ h₂ h₃ ψ) (hφ : 𝒢₁.IsInductiveHom 𝒢₂ h₁ h₂ φ) :
    𝒢₁.IsInductiveHom 𝒢₃ h₁ h₃ (ψ ∘ φ) :=
  ⟨hψ.1.comp hφ.1, fun _ e f he hf ↦ by
    simp only [Function.comp_apply, hφ.map_idemInf he hf, hψ.map_idemInf]⟩

/-- **Ehresmann–Schein–Nambooripad morphism theorem**: a map between inductive groupoids is an
inductive homomorphism iff it preserves the pseudoproduct. -/
theorem isInductiveHom_iff_map_pseudoproduct {𝒢₁ : PartialGroupoid G₁} [PartialOrder G₁]
    {𝒢₂ : PartialGroupoid G₂} [PartialOrder G₂]
    (h₁ : 𝒢₁.IsInductiveGroupoid) (h₂ : 𝒢₂.IsInductiveGroupoid) {φ : G₁ → G₂} :
    𝒢₁.IsInductiveHom 𝒢₂ h₁ h₂ φ ↔
      ∀ x y : G₁, φ (h₁.pseudoproduct x y) = h₂.pseudoproduct (φ x) (φ y) := by
  constructor
  · intro h x y
    let e := h₁.idemInf (𝒢₁.dom x) (𝒢₁.ran y) (𝒢₁.isIdentity_dom x) (𝒢₁.isIdentity_ran y)
    let f := h₂.idemInf (𝒢₂.dom (φ x)) (𝒢₂.ran (φ y))
      (𝒢₂.isIdentity_dom (φ x)) (𝒢₂.isIdentity_ran (φ y))
    have hφe : φ e = f := (h.map_idemInf (𝒢₁.isIdentity_dom x) (𝒢₁.isIdentity_ran y)).trans <|
      le_antisymm
        (h₂.le_idemInf (𝒢₂.isIdentity_dom (φ x)) (𝒢₂.isIdentity_ran (φ y))
          (by rw [← h.toIsHom.map_dom]; exact h₂.idemInf_le_left _ _ _ _)
          (by rw [← h.toIsHom.map_ran]; exact h₂.idemInf_le_right _ _ _ _))
        (h₂.le_idemInf (h.toIsHom.map_isIdentity (𝒢₁.isIdentity_dom x))
          (h.toIsHom.map_isIdentity (𝒢₁.isIdentity_ran y))
          (by rw [h.toIsHom.map_dom]; exact h₂.idemInf_le_left _ _ _ _)
          (by rw [h.toIsHom.map_ran]; exact h₂.idemInf_le_right _ _ _ _))
    rw [IsInductiveGroupoid.pseudoproduct_def, ← h.toIsHom.map_mul,
      IsInductiveGroupoid.pseudoproduct_def]
    exact mul_eq_of_eq _ _
      ((h.1.map_restrict h₁.toIsOrderedGroupoid h₂.toIsOrderedGroupoid x e _ _).trans
        (h₂.toIsOrderedGroupoid.restrict_congr hφe _ _ _ _))
      ((h.1.map_corestrict h₁.toIsOrderedGroupoid h₂.toIsOrderedGroupoid y e _ _).trans
        (h₂.toIsOrderedGroupoid.corestrict_unique _ _
          (h₂.toIsOrderedGroupoid.corestrict_le _ _ _ _)
          (by rw [h₂.toIsOrderedGroupoid.ran_corestrict]; exact hφe)))
  · intro hmul
    let _ : InverseSemigroup G₁ := h₁.toInverseSemigroup
    let _ : InverseSemigroup G₂ := h₂.toInverseSemigroup
    let F : G₁ →ₙ* G₂ := ⟨φ, hmul⟩
    have hstar : ∀ x : G₁, φ (𝒢₁.inv x) = 𝒢₂.inv (φ x) := InverseSemigroup.map_star F
    have hdom : ∀ x : G₁, φ (𝒢₁.dom x) = 𝒢₂.dom (φ x) := fun x ↦ by
      rw [← (h₁.pseudoproduct_eq_mul (𝒢₁.comp_inv_self x)).trans (𝒢₁.mul_inv_self x), hmul, hstar,
        h₂.pseudoproduct_eq_mul (𝒢₂.comp_inv_self (φ x)), 𝒢₂.mul_inv_self]
    have hran : ∀ x : G₁, φ (𝒢₁.ran x) = 𝒢₂.ran (φ x) := fun x ↦ by
      rw [← (h₁.pseudoproduct_eq_mul (𝒢₁.comp_self_inv x)).trans (𝒢₁.mul_self_inv x), hmul, hstar,
        h₂.pseudoproduct_eq_mul (𝒢₂.comp_self_inv (φ x)), 𝒢₂.mul_self_inv]
    refine ⟨⟨isHom_iff.mpr fun g h hgh ↦ ?_, fun a b hab ↦ ?_⟩, fun hφ e f he hf ↦ ?_⟩
    · have hcomp : 𝒢₂.Comp (φ g) (φ h) := 𝒢₂.comp_iff_dom_eq_ran.mpr <| by
        rw [← hdom g, ← hran h, 𝒢₁.comp_iff_dom_eq_ran.mp hgh]
      exact ⟨hcomp, by
        rw [← h₂.pseudoproduct_eq_mul hcomp, ← hmul g h, h₁.pseudoproduct_eq_mul hgh]⟩
    · refine h₂.naturalLE_toInverseSemigroup_iff.mp ?_
      rw [@naturalLE_iff G₂ h₂.toInverseSemigroup]
      change φ a = h₂.pseudoproduct (h₂.pseudoproduct (φ b) (𝒢₂.inv (φ a))) (φ a)
      rw [← hstar a, ← hmul b (𝒢₁.inv a), ← hmul (h₁.pseudoproduct b (𝒢₁.inv a)) a]
      exact congrArg φ
        ((@naturalLE_iff G₁ h₁.toInverseSemigroup _ _).mp
          (h₁.naturalLE_toInverseSemigroup_iff.mpr hab))
    · rw [← h₁.pseudoproduct_of_isIdentity he hf, hmul e f,
        h₂.pseudoproduct_of_isIdentity (hφ.map_isIdentity he) (hφ.map_isIdentity hf)]

/-- A map between inverse semigroups (equipped with partial orders compatible with the natural
order) is multiplicative iff it is an inductive groupoid homomorphism. -/
theorem isMulHom_iff_isInductiveHom {S : Type u} {T : Type v}
    [InverseSemigroup S] [PartialOrder S] (hS : ∀ a b : S, a ≤ b ↔ NaturalLE a b)
    [InverseSemigroup T] [PartialOrder T] (hT : ∀ a b : T, a ≤ b ↔ NaturalLE a b) {φ : S → T} :
    (∀ x y : S, φ (x * y) = φ x * φ y) ↔
      (ofInverseSemigroup S).IsInductiveHom (ofInverseSemigroup T)
        (ofInverseSemigroup_isInductiveGroupoid_of_le_iff hS)
        (ofInverseSemigroup_isInductiveGroupoid_of_le_iff hT) φ := by
  rw [isInductiveHom_iff_map_pseudoproduct]
  refine forall₂_congr fun x y ↦ ?_
  rw [ofInverseSemigroup_pseudoproduct_eq hS, ofInverseSemigroup_pseudoproduct_eq hT]

/-- Equivalence `(S →ₙ* T) ≃ {φ // IsInductiveHom ... φ}` for compatible partial orders. -/
def mulHomEquivInductiveHomOfLe {S : Type u} {T : Type v}
    [InverseSemigroup S] [PartialOrder S] (hS : ∀ a b : S, a ≤ b ↔ NaturalLE a b)
    [InverseSemigroup T] [PartialOrder T] (hT : ∀ a b : T, a ≤ b ↔ NaturalLE a b) :
    (S →ₙ* T) ≃ {φ : S → T // (ofInverseSemigroup S).IsInductiveHom (ofInverseSemigroup T)
      (ofInverseSemigroup_isInductiveGroupoid_of_le_iff hS)
      (ofInverseSemigroup_isInductiveGroupoid_of_le_iff hT) φ} where
  toFun f := ⟨f, (isMulHom_iff_isInductiveHom hS hT).mp (map_mul f)⟩
  invFun φ := ⟨φ.val, (isMulHom_iff_isInductiveHom hS hT).mpr φ.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence `(S →ₙ* T) ≃ {φ // IsInductiveHom ... φ}` using natural partial orders. -/
def mulHomEquivInductiveHom (S : Type u) (T : Type v) [InverseSemigroup S] [InverseSemigroup T] :
    (S →ₙ* T) ≃ {φ : S → T //
      @IsInductiveHom S T (ofInverseSemigroup S) (naturalPartialOrder S)
        (ofInverseSemigroup T) (naturalPartialOrder T)
        (ofInverseSemigroup_isInductiveGroupoid S) (ofInverseSemigroup_isInductiveGroupoid T) φ} :=
  @mulHomEquivInductiveHomOfLe S T _ (naturalPartialOrder S) (fun _ _ ↦ Iff.rfl)
    _ (naturalPartialOrder T) (fun _ _ ↦ Iff.rfl)

/-- Forward evaluation of `mulHomEquivInductiveHomOfLe`. -/
@[simp, grind =] lemma mulHomEquivInductiveHomOfLe_apply {S : Type u} {T : Type v}
    [InverseSemigroup S] [PartialOrder S] (hS : ∀ a b : S, a ≤ b ↔ NaturalLE a b)
    [InverseSemigroup T] [PartialOrder T] (hT : ∀ a b : T, a ≤ b ↔ NaturalLE a b)
    (f : S →ₙ* T) (s : S) : (mulHomEquivInductiveHomOfLe hS hT f).val s = f s := rfl

/-- Inverse evaluation of `mulHomEquivInductiveHomOfLe`. -/
@[simp, grind =] lemma mulHomEquivInductiveHomOfLe_symm_apply {S : Type u} {T : Type v}
    [InverseSemigroup S] [PartialOrder S] (hS : ∀ a b : S, a ≤ b ↔ NaturalLE a b)
    [InverseSemigroup T] [PartialOrder T] (hT : ∀ a b : T, a ≤ b ↔ NaturalLE a b)
    (φ : {φ : S → T // (ofInverseSemigroup S).IsInductiveHom (ofInverseSemigroup T)
      (ofInverseSemigroup_isInductiveGroupoid_of_le_iff hS)
      (ofInverseSemigroup_isInductiveGroupoid_of_le_iff hT) φ}) (s : S) :
    (mulHomEquivInductiveHomOfLe hS hT).symm φ s = φ.val s := rfl

/-- Equivalence `(S →* T) ≃ {φ // IsInductiveHom ... φ ∧ φ 1 = 1}` for inverse monoids. -/
def monoidHomEquivUnitalInductiveHomOfLe {S : Type u} {T : Type v}
    [InverseMonoid S] [PartialOrder S] (hS : ∀ a b : S, a ≤ b ↔ NaturalLE a b)
    [InverseMonoid T] [PartialOrder T] (hT : ∀ a b : T, a ≤ b ↔ NaturalLE a b) :
    (S →* T) ≃ {φ : S → T // (ofInverseSemigroup S).IsInductiveHom (ofInverseSemigroup T)
      (ofInverseSemigroup_isInductiveGroupoid_of_le_iff hS)
      (ofInverseSemigroup_isInductiveGroupoid_of_le_iff hT) φ ∧ φ 1 = 1} where
  toFun f := ⟨f, (isMulHom_iff_isInductiveHom hS hT).mp (map_mul f), map_one f⟩
  invFun φ := ⟨⟨φ.val, φ.property.2⟩, (isMulHom_iff_isInductiveHom hS hT).mpr φ.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence `(S →* T) ≃ {φ // IsInductiveHom ... φ ∧ φ 1 = 1}` using natural partial orders. -/
def monoidHomEquivUnitalInductiveHom (S : Type u) (T : Type v)
    [InverseMonoid S] [InverseMonoid T] :
    (S →* T) ≃ {φ : S → T //
      @IsInductiveHom S T (ofInverseSemigroup S) (naturalPartialOrder S)
        (ofInverseSemigroup T) (naturalPartialOrder T)
        (ofInverseSemigroup_isInductiveGroupoid S)
        (ofInverseSemigroup_isInductiveGroupoid T) φ ∧ φ 1 = 1} :=
  @monoidHomEquivUnitalInductiveHomOfLe S T _ (naturalPartialOrder S) (fun _ _ ↦ Iff.rfl)
    _ (naturalPartialOrder T) (fun _ _ ↦ Iff.rfl)

/-- Forward evaluation of `monoidHomEquivUnitalInductiveHomOfLe`. -/
@[simp, grind =] lemma monoidHomEquivUnitalInductiveHomOfLe_apply {S : Type u} {T : Type v}
    [InverseMonoid S] [PartialOrder S] (hS : ∀ a b : S, a ≤ b ↔ NaturalLE a b)
    [InverseMonoid T] [PartialOrder T] (hT : ∀ a b : T, a ≤ b ↔ NaturalLE a b)
    (f : S →* T) (s : S) : (monoidHomEquivUnitalInductiveHomOfLe hS hT f).val s = f s := rfl

/-- Inverse evaluation of `monoidHomEquivUnitalInductiveHomOfLe`. -/
@[simp, grind =] lemma monoidHomEquivUnitalInductiveHomOfLe_symm_apply {S : Type u} {T : Type v}
    [InverseMonoid S] [PartialOrder S] (hS : ∀ a b : S, a ≤ b ↔ NaturalLE a b)
    [InverseMonoid T] [PartialOrder T] (hT : ∀ a b : T, a ≤ b ↔ NaturalLE a b)
    (φ : {φ : S → T // (ofInverseSemigroup S).IsInductiveHom (ofInverseSemigroup T)
      (ofInverseSemigroup_isInductiveGroupoid_of_le_iff hS)
      (ofInverseSemigroup_isInductiveGroupoid_of_le_iff hT) φ ∧ φ 1 = 1}) (s : S) :
    (monoidHomEquivUnitalInductiveHomOfLe hS hT).symm φ s = φ.val s := rfl
end Homomorphisms
end PartialGroupoid
end CategoryTheory
