module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.SetTheory.Cardinal.Ordinal

import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Zorn

/-!
# Shelah's Combinatorial `< μ`-Consistent Function Family

This module formalizes the set-theoretic core of Shelah's GCH-free ultrapower isomorphism method
(Shelah, *Every two elementarily equivalent models have isomorphic ultrapowers*, Israel J. Math. 10
(1971), 224–233, §2, Lemmas 1–3) under standard Lean axioms:

1. **Shelah's cardinal parameters and index carrier**:
   - Given an infinite cardinal `θ : Cardinal.{u}`, `CStarAlgebra.shelahLam θ := 2 ^ θ` and
     `CStarAlgebra.shelahMu θ := sInf { ρ | shelahLam θ < 2 ^ ρ }` satisfy
     `ℵ₀ ≤ θ < shelahMu θ ≤ shelahLam θ < 2 ^ shelahMu θ`, `(shelahLam θ) ^ ρ ≤ shelahLam θ` for
     every `ρ < shelahMu θ`, and closure of `< shelahMu θ` under `< shelahMu θ`-indexed cardinal
     sums.
   - `CStarAlgebra.ShelahIndex θ : Type u` has cardinality at most `shelahLam θ`, while
     `CStarAlgebra.ShelahTag θ` has cardinality `2 ^ shelahLam θ`, `CStarAlgebra.ShelahTarget θ`
     has cardinality `shelahMu θ`, and `CStarAlgebra.ShelahSmall θ` has cardinality `θ`.
2. **Shelah's `< μ`-consistency predicate and preservation theorems**:
   - `CStarAlgebra.IsShelahConsistent`: `< shelahMu θ`-consistency of a tag family
     `F : Set (ShelahTag θ)`, a bounded-range witness family
     `G : Set (ShelahIndex θ → ShelahSmall θ)`, and a filter `D : Filter (ShelahIndex θ)`.
   - `CStarAlgebra.isShelahConsistent_univ` (**Shelah's Lemma 1**): `(Set.univ, ∅, ⊤)` is
     `< shelahMu θ`-consistent.
   - `CStarAlgebra.isShelahConsistent_directed`: preservation of `< shelahMu θ`-consistency along
     directed intersections of `F`, unions of `G`, and infima of `D`.
   - `CStarAlgebra.isShelahConsistent_sdiff_singleton` (**Shelah's Lemma 2**): specializing one tag
     `B_star ∈ F₁` to realize a new filter subbase `E_new` via witness functions in `G`.
   - `CStarAlgebra.exists_isShelahConsistent_insert` and
     `CStarAlgebra.exists_isShelahConsistent_union` (**Shelah's Lemma 3**): adjoining up to `κ`
     bounded-range witness functions removes at most `κ` tags from `F` via maximal pairwise
     disjoint failure supports.

## Main declarations

- `CStarAlgebra.shelahLam`
- `CStarAlgebra.shelahMu`
- `CStarAlgebra.ShelahIndex`
- `CStarAlgebra.ShelahTag`
- `CStarAlgebra.ShelahTarget`
- `CStarAlgebra.ShelahSmall`
- `CStarAlgebra.shelahEmbed`
- `CStarAlgebra.shelahEval`
- `CStarAlgebra.IsShelahConsistent`
- `CStarAlgebra.isShelahConsistent_univ`
- `CStarAlgebra.isShelahConsistent_directed`
- `CStarAlgebra.isShelahConsistent_sdiff_singleton`
- `CStarAlgebra.exists_isShelahConsistent_insert`
- `CStarAlgebra.exists_isShelahConsistent_union`
-/

@[expose] public section

namespace CStarAlgebra

open Cardinal Filter Set

universe u

/-! ### 1. Shelah's Cardinal Parameters and Index Carrier -/

/-- The exponential cardinal `2 ^ θ` governing the index-set size in Shelah's ultrapower
construction. -/
noncomputable def shelahLam (θ : Cardinal.{u}) : Cardinal.{u} :=
  (2 : Cardinal.{u}) ^ θ

@[simp]
theorem shelahLam_eq (θ : Cardinal.{u}) : shelahLam θ = (2 : Cardinal.{u}) ^ θ := by
  rfl

/-- The least cardinal `μ` such that `2 ^ θ < 2 ^ μ`, replacing GCH in Shelah's `< μ`-consistent
function family construction. -/
noncomputable def shelahMu (θ : Cardinal.{u}) : Cardinal.{u} :=
  sInf { ρ : Cardinal.{u} | shelahLam θ < (2 : Cardinal.{u}) ^ ρ }

theorem theta_lt_shelahLam {θ : Cardinal.{u}} : θ < shelahLam θ := by
  exact Cardinal.cantor θ

theorem aleph0_lt_shelahLam {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) : ℵ₀ < shelahLam θ := by
  exact hθ.trans_lt theta_lt_shelahLam

private lemma shelahLam_pow_theta {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) :
    shelahLam θ ^ θ = shelahLam θ := by
  dsimp only [shelahLam]
  rw [← power_mul, mul_eq_self hθ]

theorem shelahLam_lt_two_pow_mu {θ : Cardinal.{u}} :
    shelahLam θ < (2 : Cardinal.{u}) ^ shelahMu θ := by
  let S : Set Cardinal.{u} := { ρ : Cardinal.{u} | shelahLam θ < (2 : Cardinal.{u}) ^ ρ }
  exact csInf_mem (s := S) ⟨shelahLam θ, Cardinal.cantor (shelahLam θ)⟩

private lemma two_pow_le_shelahLam_of_lt_mu {θ ρ : Cardinal.{u}} (hρ : ρ < shelahMu θ) :
    (2 : Cardinal.{u}) ^ ρ ≤ shelahLam θ := by
  by_contra! hgt
  have hle : shelahMu θ ≤ ρ :=
    csInf_le' (s := { ρ' : Cardinal.{u} | shelahLam θ < (2 : Cardinal.{u}) ^ ρ' }) hgt
  exact not_le_of_gt hρ hle

theorem theta_lt_shelahMu {θ : Cardinal.{u}} : θ < shelahMu θ := by
  by_contra! hle
  have h2 : (2 : Cardinal.{u}) ≠ 0 := two_ne_zero
  have hpow : (2 : Cardinal.{u}) ^ shelahMu θ ≤ shelahLam θ :=
    power_le_power_left h2 hle
  exact not_le_of_gt shelahLam_lt_two_pow_mu hpow

theorem aleph0_lt_shelahMu {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) : ℵ₀ < shelahMu θ := by
  exact hθ.trans_lt theta_lt_shelahMu

theorem shelahMu_le_shelahLam {θ : Cardinal.{u}} : shelahMu θ ≤ shelahLam θ := by
  exact csInf_le' (s := { ρ' : Cardinal.{u} | shelahLam θ < (2 : Cardinal.{u}) ^ ρ' })
    (Cardinal.cantor (shelahLam θ))

private lemma shelahLam_pow_le_of_lt_mu {θ ρ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ)
    (hρ : ρ < shelahMu θ) : shelahLam θ ^ ρ ≤ shelahLam θ := by
  rcases eq_or_ne ρ 0 with rfl | _
  · simp only [power_zero]
    exact one_le_aleph0.trans (aleph0_lt_shelahLam hθ).le
  · rcases le_or_gt ρ θ with hle | hgt
    · have hne : shelahLam θ ≠ 0 := (aleph0_pos.trans (aleph0_lt_shelahLam hθ)).ne'
      exact (power_le_power_left hne hle).trans_eq (shelahLam_pow_theta hθ)
    · have hρ_inf : ℵ₀ ≤ ρ := hθ.trans hgt.le
      have hmul : θ * ρ = ρ :=
        le_antisymm ((mul_le_mul' hgt.le le_rfl).trans_eq (mul_eq_self hρ_inf))
          ((one_mul ρ).symm.trans_le (mul_le_mul' (one_le_aleph0.trans hθ) le_rfl))
      calc
        shelahLam θ ^ ρ = ((2 : Cardinal.{u}) ^ θ) ^ ρ := rfl
        _ = (2 : Cardinal.{u}) ^ (θ * ρ) := by rw [← power_mul]
        _ = (2 : Cardinal.{u}) ^ ρ := by rw [hmul]
        _ ≤ shelahLam θ := two_pow_le_shelahLam_of_lt_mu hρ

private lemma sum_lt_shelahMu {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) {ι : Type u}
    (hι : #ι < shelahMu θ) {f : ι → Cardinal.{u}} (hf : ∀ i, f i < shelahMu θ) :
    Cardinal.sum f < shelahMu θ := by
  by_contra! hge
  have h2 : (2 : Cardinal.{u}) ≠ 0 := two_ne_zero
  have hlt : shelahLam θ < (2 : Cardinal.{u}) ^ Cardinal.sum f :=
    shelahLam_lt_two_pow_mu.trans_le (power_le_power_left h2 hge)
  rw [Cardinal.power_sum] at hlt
  have hprod : (Cardinal.prod fun i ↦ (2 : Cardinal.{u}) ^ f i) ≤ shelahLam θ :=
    calc
      (Cardinal.prod fun i ↦ (2 : Cardinal.{u}) ^ f i)
          ≤ Cardinal.prod fun _ : ι ↦ shelahLam θ :=
            Cardinal.prod_le_prod _ _ fun i ↦ two_pow_le_shelahLam_of_lt_mu (hf i)
      _ = shelahLam θ ^ #ι := Cardinal.prod_const' ι (shelahLam θ)
      _ ≤ shelahLam θ := shelahLam_pow_le_of_lt_mu hθ hι
  exact not_le_of_gt hlt hprod

private abbrev LType (θ : Cardinal.{u}) : Type u := (shelahLam θ).ord.ToType

/-- Tag carrier of cardinality `2 ^ shelahLam θ` indexing Shelah's independent functions. -/
abbrev ShelahTag (θ : Cardinal.{u}) : Type u := Set ((shelahLam θ).ord.ToType)

/-- Target carrier of cardinality `shelahMu θ` for Shelah's evaluation functions. -/
abbrev ShelahTarget (θ : Cardinal.{u}) : Type u := (shelahMu θ).ord.ToType

/-- Small witness-value carrier of cardinality `θ`. -/
abbrev ShelahSmall (θ : Cardinal.{u}) : Type u := θ.ord.ToType

private lemma mk_LType (θ : Cardinal.{u}) : #(LType θ) = shelahLam θ :=
  Cardinal.mk_ord_toType (shelahLam θ)

theorem mk_shelahTag (θ : Cardinal.{u}) : #(ShelahTag θ) = (2 : Cardinal.{u}) ^ shelahLam θ := by
  change #(Set (LType θ)) = _
  rw [mk_set, mk_LType]

theorem mk_shelahTarget (θ : Cardinal.{u}) : #(ShelahTarget θ) = shelahMu θ := by
  exact Cardinal.mk_ord_toType (shelahMu θ)

theorem mk_shelahSmall (θ : Cardinal.{u}) : #(ShelahSmall θ) = θ := by
  exact Cardinal.mk_ord_toType θ

private lemma mk_Iio_shelahTarget_lt {θ : Cardinal.{u}} (x : ShelahTarget θ) :
    #(Set.Iio x) < shelahMu θ := by
  let iso : Set.Iio (shelahMu θ).ord ≃o ShelahTarget θ := Ordinal.ToType.mk
  let o : Set.Iio (shelahMu θ).ord := iso.symm x
  let e : Set.Iio x ≃ o.val.ToType :=
    { toFun := fun y ↦ Ordinal.ToType.mk ⟨(iso.symm y.val).val, iso.symm.lt_iff_lt.mpr y.property⟩
      invFun := fun z ↦
        let oz := (Ordinal.ToType.mk (o := o.val)).symm z
        ⟨iso ⟨oz.val,
          Set.mem_Iio.mpr ((Set.mem_Iio.mp oz.property).trans (Set.mem_Iio.mp o.property))⟩, by
          change iso ⟨oz.val, _⟩ < x
          rw [← iso.apply_symm_apply x]
          exact iso.lt_iff_lt.mpr oz.property⟩
      left_inv := fun y ↦ by
        dsimp only
        apply Subtype.ext
        apply iso.symm.injective
        rw [iso.symm_apply_apply]
        apply Subtype.ext
        have h1 := (Ordinal.ToType.mk (o := o.val)).symm_apply_apply
          ⟨(iso.symm y.val).val, iso.symm.lt_iff_lt.mpr y.property⟩
        exact congrArg (fun s : Set.Iio o.val ↦ s.val) h1
      right_inv := fun z ↦ by
        dsimp only
        apply (Ordinal.ToType.mk (o := o.val)).symm.injective
        rw [OrderIso.symm_apply_apply]
        apply Subtype.ext
        let oz := (Ordinal.ToType.mk (o := o.val)).symm z
        have h1 := iso.symm_apply_apply
          ⟨oz.val, Set.mem_Iio.mpr ((Set.mem_Iio.mp oz.property).trans (Set.mem_Iio.mp o.property))⟩
        exact congrArg (fun s : Set.Iio (shelahMu θ).ord ↦ s.val) h1 }
  calc
    #(Set.Iio x) = #(o.val.ToType) := Cardinal.mk_congr e
    _ = o.val.card := Cardinal.mk_toType o.val
    _ < shelahMu θ := Cardinal.lt_ord.mp o.property

private lemma exists_equiv_Iio_shelahTarget {θ : Cardinal.{u}} {J : Type u}
    (hJ : #J < shelahMu θ) : ∃ x : ShelahTarget θ, Nonempty (Set.Iio x ≃ J) := by
  have ho : (#J).ord < (shelahMu θ).ord := Cardinal.ord_lt_ord.mpr hJ
  let iso : Set.Iio (shelahMu θ).ord ≃o ShelahTarget θ := Ordinal.ToType.mk
  let x : ShelahTarget θ := iso ⟨(#J).ord, ho⟩
  have h1 : Set.Iio x ≃ Set.Iio (#J).ord :=
    { toFun := fun y ↦ ⟨(iso.symm y.val).val, by
        have hy : iso.symm y.val < iso.symm x := iso.symm.lt_iff_lt.mpr y.property
        rw [iso.symm_apply_apply] at hy
        exact hy⟩
      invFun := fun z ↦
        ⟨iso ⟨z.val, Set.mem_Iio.mpr (lt_trans (Set.mem_Iio.mp z.property) ho)⟩,
          iso.lt_iff_lt.mpr z.property⟩
      left_inv := fun y ↦ Subtype.ext (iso.apply_symm_apply y.val)
      right_inv := fun z ↦ by
        apply Subtype.ext
        dsimp only
        exact congrArg Subtype.val (iso.symm_apply_apply _) }
  have h2 : Set.Iio (#J).ord ≃ (#J).ord.ToType := (Ordinal.ToType.mk (o := (#J).ord)).toEquiv
  obtain ⟨h3⟩ : Nonempty ((#J).ord.ToType ≃ J) :=
    Cardinal.eq.mp (Cardinal.mk_ord_toType (#J))
  exact ⟨x, ⟨(h1.trans h2).trans h3⟩⟩

/-- Canonical injection of the small witness-value carrier `ShelahSmall θ` into
`ShelahTarget θ`. -/
noncomputable def shelahEmbed {θ : Cardinal.{u}} : ShelahSmall θ ↪ ShelahTarget θ :=
  Classical.choice <| (Cardinal.le_def (ShelahSmall θ) (ShelahTarget θ)).mp <| by
    rw [mk_shelahSmall, mk_shelahTarget]
    exact theta_lt_shelahMu.le

/-- Shelah's combinatorial index carrier of size at most `2 ^ θ = shelahLam θ`, consisting of
`< shelahMu θ`-sized separation tables `(x₁, x₂, f₁, f₂, h)`. -/
structure ShelahIndex (θ : Cardinal.{u}) : Type u where
  /-- Domain bound for the `< shelahMu θ`-sized separating coordinate map `f₁`. -/
  x₁ : ShelahTarget θ
  /-- Domain bound for the `< shelahMu θ`-sized trace table `f₂` and target assignment `h`. -/
  x₂ : ShelahTarget θ
  /-- Separating coordinate map into `(shelahLam θ).ord.ToType`. -/
  f₁ : Set.Iio x₁ → (shelahLam θ).ord.ToType
  /-- Trace table recording preimages of `< shelahMu θ` tags along `f₁`. -/
  f₂ : Set.Iio x₂ → Set (Set.Iio x₁)
  /-- Prescribed target values in `ShelahTarget θ`. -/
  h : Set.Iio x₂ → ShelahTarget θ

private noncomputable def shelahIndexEquivSigma (θ : Cardinal.{u}) :
    ShelahIndex θ ≃
      Σ p : ShelahTarget θ × ShelahTarget θ,
        (Set.Iio p.1 → LType θ) × (Set.Iio p.2 → Set (Set.Iio p.1)) ×
          (Set.Iio p.2 → ShelahTarget θ) where
  toFun s := ⟨(s.x₁, s.x₂), s.f₁, s.f₂, s.h⟩
  invFun s := ⟨s.1.1, s.1.2, s.2.1, s.2.2.1, s.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem mk_shelahIndex_le {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) :
    #(ShelahIndex θ) ≤ shelahLam θ := by
  have hLam_inf : ℵ₀ ≤ shelahLam θ := (aleph0_lt_shelahLam hθ).le
  rw [Cardinal.mk_congr (shelahIndexEquivSigma θ), Cardinal.mk_sigma]
  have hfiber : ∀ p : ShelahTarget θ × ShelahTarget θ,
      #((Set.Iio p.1 → LType θ) × (Set.Iio p.2 → Set (Set.Iio p.1)) ×
        (Set.Iio p.2 → ShelahTarget θ)) ≤ shelahLam θ := fun p ↦ by
    have h1 : #(Set.Iio p.1) < shelahMu θ := mk_Iio_shelahTarget_lt p.1
    have h2 : #(Set.Iio p.2) < shelahMu θ := mk_Iio_shelahTarget_lt p.2
    have hc1 : #(Set.Iio p.1 → LType θ) ≤ shelahLam θ := by
      rw [mk_arrow, Cardinal.lift_id, Cardinal.lift_id, mk_LType]
      exact shelahLam_pow_le_of_lt_mu hθ h1
    have hc2 : #(Set.Iio p.2 → Set (Set.Iio p.1)) ≤ shelahLam θ := by
      rw [mk_arrow, Cardinal.lift_id, Cardinal.lift_id, mk_set]
      calc
        ((2 : Cardinal.{u}) ^ #(Set.Iio p.1)) ^ #(Set.Iio p.2)
            ≤ shelahLam θ ^ #(Set.Iio p.2) :=
              power_le_power_right (two_pow_le_shelahLam_of_lt_mu h1)
        _ ≤ shelahLam θ := shelahLam_pow_le_of_lt_mu hθ h2
    have hc3 : #(Set.Iio p.2 → ShelahTarget θ) ≤ shelahLam θ := by
      rw [mk_arrow, Cardinal.lift_id, Cardinal.lift_id, mk_shelahTarget]
      exact (power_le_power_right shelahMu_le_shelahLam).trans
        (shelahLam_pow_le_of_lt_mu hθ h2)
    simp only [mk_prod, Cardinal.lift_id]
    calc
      #(Set.Iio p.1 → LType θ) *
          (#(Set.Iio p.2 → Set (Set.Iio p.1)) * #(Set.Iio p.2 → ShelahTarget θ))
          ≤ shelahLam θ * (shelahLam θ * shelahLam θ) :=
            mul_le_mul' hc1 (mul_le_mul' hc2 hc3)
      _ = shelahLam θ := by rw [mul_eq_self hLam_inf, mul_eq_self hLam_inf]
  calc
    (Cardinal.sum fun p : ShelahTarget θ × ShelahTarget θ ↦
        #((Set.Iio p.1 → LType θ) × (Set.Iio p.2 → Set (Set.Iio p.1)) ×
          (Set.Iio p.2 → ShelahTarget θ)))
        ≤ Cardinal.sum fun _ : ShelahTarget θ × ShelahTarget θ ↦ shelahLam θ :=
          Cardinal.sum_le_sum _ _ hfiber
    _ = #(ShelahTarget θ × ShelahTarget θ) * shelahLam θ := sum_const' _ _
    _ = (shelahMu θ * shelahMu θ) * shelahLam θ := by
          simp only [mk_prod, Cardinal.lift_id, mk_shelahTarget]
    _ ≤ (shelahLam θ * shelahLam θ) * shelahLam θ :=
          mul_le_mul' (mul_le_mul' shelahMu_le_shelahLam shelahMu_le_shelahLam) le_rfl
    _ = shelahLam θ := by rw [mul_eq_self hLam_inf, mul_eq_self hLam_inf]

/-- Shelah's independent evaluation map sending a tag `B : ShelahTag θ` and an index
`p : ShelahIndex θ` to `p.h j` whenever `p.f₂ j = p.f₁ ⁻¹' B`. -/
noncomputable def shelahEval {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) (B : ShelahTag θ)
    (p : ShelahIndex θ) : ShelahTarget θ :=
  @dite _ (∃ j : Set.Iio p.x₂, p.f₂ j = p.f₁ ⁻¹' B) (Classical.propDecidable _)
    (fun hex ↦ p.h (Classical.choose hex))
    (fun _ ↦ Classical.choice <| Cardinal.mk_ne_zero_iff.mp <| by
      rw [mk_shelahTarget]
      exact (aleph0_pos.trans (aleph0_lt_shelahMu hθ)).ne')

/-! ### 2. `< μ`-Consistency, Directed Limits, and Tag Specialization -/

/-- Shelah's `< μ`-consistency predicate on a tag family `F`, a bounded-range witness family `G`,
and a filter `D` on `ShelahIndex θ`: every filter member `X ∈ D` simultaneously realizes `< μ`
unconstrained values on distinct tags in `F` together with finitely many witness equations against
functions in `G` on disjoint tags in `F`. -/
def IsShelahConsistent {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ)
    (F : Set (ShelahTag θ)) (G : Set (ShelahIndex θ → ShelahSmall θ))
    (D : Filter (ShelahIndex θ)) : Prop :=
  ∀ X ∈ D, ∀ (J : Type u), #J < shelahMu θ →
    ∀ (bF : J ↪ F) (val : J → ShelahTarget θ) (n : ℕ) (mF : Fin n ↪ F) (mG : Fin n → G),
      Disjoint (Set.range bF) (Set.range mF) →
      ∃ p ∈ X, (∀ j : J, shelahEval hθ (bF j).val p = val j) ∧
        (∀ m : Fin n, shelahEval hθ (mF m).val p = shelahEmbed ((mG m).val p))

theorem IsShelahConsistent.neBot {θ : Cardinal.{u}} {hθ : ℵ₀ ≤ θ}
    {F : Set (ShelahTag θ)} {G : Set (ShelahIndex θ → ShelahSmall θ)}
    {D : Filter (ShelahIndex θ)} (h : IsShelahConsistent hθ F G D) : D.NeBot := by
  rw [Filter.neBot_iff]
  intro hbot
  have hemp : (∅ : Set (ShelahIndex θ)) ∈ D := by rw [hbot]; trivial
  have hP : #PEmpty.{u + 1} < shelahMu θ := by
    rw [Cardinal.mk_eq_zero]
    exact aleph0_pos.trans (aleph0_lt_shelahMu hθ)
  obtain ⟨_, hp, _⟩ := h ∅ hemp PEmpty.{u + 1} hP ⟨PEmpty.elim, fun x ↦ PEmpty.elim x⟩
    PEmpty.elim 0 ⟨Fin.elim0, fun x ↦ Fin.elim0 x⟩ Fin.elim0
    (Set.disjoint_iff.mpr fun _ ⟨_, ⟨x, _⟩⟩ ↦ Fin.elim0 x)
  exact hp

theorem IsShelahConsistent.mono {θ : Cardinal.{u}} {hθ : ℵ₀ ≤ θ}
    {F₁ F₂ : Set (ShelahTag θ)} {G₁ G₂ : Set (ShelahIndex θ → ShelahSmall θ)}
    {D₁ D₂ : Filter (ShelahIndex θ)}
    (hF : F₂ ⊆ F₁) (hG : G₂ ⊆ G₁) (hD : D₁ ≤ D₂)
    (h : IsShelahConsistent hθ F₁ G₁ D₁) : IsShelahConsistent hθ F₂ G₂ D₂ := by
  intro X hX J hJ bF val n mF mG hdisj
  let incF : F₂ ↪ F₁ :=
    ⟨fun z ↦ ⟨z.val, hF z.property⟩, fun _ _ hEq ↦ Subtype.ext (Subtype.mk.inj hEq)⟩
  have hdisj' : Disjoint (Set.range (bF.trans incF)) (Set.range (mF.trans incF)) := by
    rw [Set.disjoint_iff] at hdisj ⊢
    rintro _ ⟨⟨j, rfl⟩, ⟨m, hm⟩⟩
    exact hdisj ⟨⟨j, rfl⟩, ⟨m, incF.injective hm⟩⟩
  exact h X (hD hX) J hJ (bF.trans incF) val n (mF.trans incF)
    (fun m ↦ ⟨(mG m).val, hG (mG m).property⟩) hdisj'

/-- **Shelah's Lemma 1**: `(Set.univ, ∅, ⊤)` is `< shelahMu θ`-consistent on `ShelahIndex θ`. -/
theorem isShelahConsistent_univ {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) :
    IsShelahConsistent hθ Set.univ ∅ ⊤ := by
  classical
  intro X hX J hJ bF val n _ mG _
  rw [Filter.mem_top.mp hX]
  cases n with
  | succ _ => exact False.elim (mG 0).property
  | zero =>
    let Pairs := { q : J × J // q.1 ≠ q.2 }
    have hPairs_lt : #Pairs < shelahMu θ := by
      rcases lt_or_ge #J ℵ₀ with hfin | hinf
      · have hJJ : #(J × J) < ℵ₀ := by
          simp only [mk_prod, Cardinal.lift_id]
          exact Cardinal.mul_lt_aleph0 hfin hfin
        exact (mk_subtype_le _).trans_lt (hJJ.trans (aleph0_lt_shelahMu hθ))
      · calc
          #Pairs ≤ #(J × J) := mk_subtype_le _
          _ = #J * #J := by simp only [mk_prod, Cardinal.lift_id]
          _ = #J := mul_eq_self hinf
          _ < shelahMu θ := hJ
    have hdiff : ∀ q : Pairs, ∃ a : LType θ, (a ∈ (bF q.val.1).val ↔ a ∉ (bF q.val.2).val) :=
      fun q ↦ by
      by_contra! hall
      apply q.property
      apply bF.injective
      apply Subtype.ext
      ext a
      have ha := hall a
      tauto
    choose sep hsep using hdiff
    obtain ⟨x₁, ⟨e₁⟩⟩ := exists_equiv_Iio_shelahTarget hPairs_lt
    obtain ⟨x₂, ⟨e₂⟩⟩ := exists_equiv_Iio_shelahTarget hJ
    let f₁ : Set.Iio x₁ → LType θ := sep ∘ e₁
    have hinj_pre : Function.Injective (fun j : J ↦ f₁ ⁻¹' (bF j).val) := by
      intro j₁ j₂ hEq
      change f₁ ⁻¹' (bF j₁).val = f₁ ⁻¹' (bF j₂).val at hEq
      by_contra hne
      let q : Pairs := ⟨(j₁, j₂), hne⟩
      have hmem1 : e₁.symm q ∈ f₁ ⁻¹' (bF j₁).val ↔ sep q ∈ (bF j₁).val := by simp [f₁]
      have hmem2 : e₁.symm q ∈ f₁ ⁻¹' (bF j₂).val ↔ sep q ∈ (bF j₂).val := by simp [f₁]
      rw [hEq] at hmem1
      have hiff : sep q ∈ (bF j₁).val ↔ sep q ∈ (bF j₂).val := hmem1.symm.trans hmem2
      have hsq : sep q ∈ (bF j₁).val ↔ sep q ∉ (bF j₂).val := hsep q
      tauto
    let f₂ : Set.Iio x₂ → Set (Set.Iio x₁) := fun y ↦ f₁ ⁻¹' (bF (e₂ y)).val
    let h : Set.Iio x₂ → ShelahTarget θ := val ∘ e₂
    let p : ShelahIndex θ := ⟨x₁, x₂, f₁, f₂, h⟩
    refine ⟨p, Set.mem_univ p, fun j ↦ ?_, fun m ↦ Fin.elim0 m⟩
    dsimp only [shelahEval]
    have hex : ∃ y : Set.Iio p.x₂, p.f₂ y = p.f₁ ⁻¹' (bF j).val := ⟨e₂.symm j, by simp [p, f₂]⟩
    rw [dite_eq_left hex]
    have hy : Classical.choose hex = e₂.symm j := by
      have hspec : f₁ ⁻¹' (bF (e₂ (Classical.choose hex))).val = f₁ ⁻¹' (bF j).val :=
        Classical.choose_spec hex
      exact e₂.injective (by rw [hinj_pre hspec, e₂.apply_symm_apply])
    simp [p, h, hy]

/-- Directed-limit preservation of `IsShelahConsistent` under intersections of `F`, unions of `G`,
and infima of `D`. -/
theorem isShelahConsistent_directed {θ : Cardinal.{u}} {hθ : ℵ₀ ≤ θ}
    {ι : Type u} [Nonempty ι] {F : ι → Set (ShelahTag θ)}
    {G : ι → Set (ShelahIndex θ → ShelahSmall θ)} {D : ι → Filter (ShelahIndex θ)}
    (hdir : ∀ i₁ i₂ : ι, ∃ k : ι, F k ⊆ F i₁ ∧ F k ⊆ F i₂ ∧ G i₁ ⊆ G k ∧ G i₂ ⊆ G k ∧
      D k ≤ D i₁ ∧ D k ≤ D i₂)
    (hcons : ∀ i : ι, IsShelahConsistent hθ (F i) (G i) (D i)) :
    IsShelahConsistent hθ (⋂ i, F i) (⋃ i, G i) (⨅ i, D i) := by
  classical
  have hD_dir : Directed (· ≥ ·) D := fun i₁ i₂ ↦ by
    obtain ⟨k, _, _, _, _, hDk₁, hDk₂⟩ := hdir i₁ i₂
    exact ⟨k, hDk₁, hDk₂⟩
  have h_fin_G : ∀ (n : ℕ) (g : Fin n → (ShelahIndex θ → ShelahSmall θ)),
      (∀ m, g m ∈ ⋃ i, G i) → ∃ k : ι, ∀ m, g m ∈ G k := by
    intro n
    induction n with
    | zero =>
      intro _ _
      exact ⟨Classical.arbitrary ι, fun m ↦ Fin.elim0 m⟩
    | succ n ih =>
      intro g hg
      obtain ⟨i₁, hi₁⟩ := Set.mem_iUnion.mp (hg 0)
      obtain ⟨i₂, hi₂⟩ := ih (fun m ↦ g m.succ) (fun m ↦ hg m.succ)
      obtain ⟨k, _, _, hG₁, hG₂, _, _⟩ := hdir i₁ i₂
      refine ⟨k, fun m ↦ Fin.cases (hG₁ hi₁) (fun m' ↦ hG₂ (hi₂ m')) m⟩
  intro X hX J hJ bF val n mF mG hdisj
  obtain ⟨i₁, hXi₁⟩ := (Filter.mem_iInf_of_directed hD_dir X).mp hX
  obtain ⟨i₂, hi₂⟩ := h_fin_G n (fun m ↦ (mG m).val) (fun m ↦ (mG m).property)
  obtain ⟨k, _, _, _, hG₂k, hDk₁, _⟩ := hdir i₁ i₂
  have hFk : ⋂ i, F i ⊆ F k := Set.iInter_subset F k
  have hmGk : ∀ m : Fin n, (mG m).val ∈ G k := fun m ↦ hG₂k (hi₂ m)
  let incF : (⋂ i, F i : Set _) ↪ F k :=
    ⟨fun z ↦ ⟨z.val, hFk z.property⟩, fun _ _ hEq ↦ Subtype.ext (Subtype.mk.inj hEq)⟩
  have hdisj' : Disjoint (Set.range (bF.trans incF)) (Set.range (mF.trans incF)) := by
    rw [Set.disjoint_iff] at hdisj ⊢
    rintro _ ⟨⟨j, rfl⟩, ⟨m, hm⟩⟩
    exact hdisj ⟨⟨j, rfl⟩, ⟨m, incF.injective hm⟩⟩
  exact hcons k X (hDk₁ hXi₁) J hJ (bF.trans incF) val n (mF.trans incF)
    (fun m ↦ ⟨(mG m).val, hmGk m⟩) hdisj'

/-- **Shelah's Lemma 2 (Tag Specialization)**: given `< shelahMu θ`-consistency of `(F₁, G, D)` and
a distinguished tag `B_star ∈ F₁`, if every finite subset of `E_new` is realized on a set in `D`
whenever `shelahEval hθ B_star` agrees with some witness `g ∈ G`, then
`(F₁ \ {B_star}, G, D ⊓ Filter.generate E_new)` remains `< shelahMu θ`-consistent. -/
theorem isShelahConsistent_sdiff_singleton {θ : Cardinal.{u}} {hθ : ℵ₀ ≤ θ}
    {F₁ : Set (ShelahTag θ)} {G : Set (ShelahIndex θ → ShelahSmall θ)}
    {D : Filter (ShelahIndex θ)} {B_star : ShelahTag θ} (hB_star : B_star ∈ F₁)
    {E_new : Set (Set (ShelahIndex θ))}
    (hwit : ∀ u : Finset (Set (ShelahIndex θ)), (↑u : Set (Set (ShelahIndex θ))) ⊆ E_new →
      ∃ g ∈ G, ∃ P ∈ D, ∀ p ∈ P,
        shelahEval hθ B_star p = shelahEmbed (g p) → ∀ Z ∈ u, p ∈ Z)
    (hcons : IsShelahConsistent hθ F₁ G D) :
    IsShelahConsistent hθ (F₁ \ {B_star}) G (D ⊓ Filter.generate E_new) := by
  classical
  intro X' hX' J hJ bF val n mF mG hdisj
  rw [Filter.mem_inf_iff] at hX'
  rcases hX' with ⟨X₀, hX₀, T₀, hT₀, rfl⟩
  obtain ⟨u, hu_sub, hufin, huT⟩ := Filter.mem_generate_iff.mp hT₀
  let uF : Finset (Set (ShelahIndex θ)) := hufin.toFinset
  have huF_sub : (↑uF : Set (Set (ShelahIndex θ))) ⊆ E_new := fun Z hZ ↦
    hu_sub (hufin.mem_toFinset.mp (Finset.mem_coe.mp hZ))
  obtain ⟨g₀, hg₀G, P, hPD, hP_imp⟩ := hwit uF huF_sub
  have hXP_mem : X₀ ∩ P ∈ D := Filter.inter_mem hX₀ hPD
  let incF₁ : (F₁ \ {B_star} : Set (ShelahTag θ)) ↪ F₁ :=
    ⟨fun z ↦ ⟨z.val, z.property.1⟩, fun _ _ hEq ↦ Subtype.ext (Subtype.mk.inj hEq)⟩
  let bF₁ : J ↪ F₁ := bF.trans incF₁
  let mF₁_fun : Fin (n + 1) → F₁ :=
    Fin.cons ⟨B_star, hB_star⟩ (fun m ↦ incF₁ (mF m))
  have hmF₁_inj : Function.Injective mF₁_fun := by
    intro i₁ i₂
    refine Fin.cases ?_ (fun m₁ ↦ ?_) i₁ <;> refine Fin.cases ?_ (fun m₂ ↦ ?_) i₂ <;>
      intro hEq
    · rfl
    · exfalso
      have hval : B_star = (mF m₂).val := Subtype.mk.inj hEq
      exact (mF m₂).property.2 (Set.mem_singleton_iff.mpr hval.symm)
    · exfalso
      have hval : (mF m₁).val = B_star := Subtype.mk.inj hEq
      exact (mF m₁).property.2 (Set.mem_singleton_iff.mpr hval)
    · exact congrArg Fin.succ (mF.injective (incF₁.injective hEq))
  let mG₁ : Fin (n + 1) → G := Fin.cons ⟨g₀, hg₀G⟩ mG
  have hdisj₁ : Disjoint (Set.range bF₁) (Set.range mF₁_fun) := by
    rw [Set.disjoint_iff]
    rintro _ ⟨⟨j, rfl⟩, ⟨i, hi⟩⟩
    revert hi
    refine Fin.cases ?_ (fun m ↦ ?_) i <;> intro hi
    · have hval : B_star = (bF j).val := Subtype.mk.inj hi
      exact (bF j).property.2 (Set.mem_singleton_iff.mpr hval.symm)
    · exact Set.disjoint_left.mp hdisj ⟨j, rfl⟩ ⟨m, incF₁.injective hi⟩
  obtain ⟨p, ⟨hpX₀, hpP⟩, hp_b, hp_m⟩ :=
    hcons (X₀ ∩ P) hXP_mem J hJ bF₁ val (n + 1) ⟨mF₁_fun, hmF₁_inj⟩ mG₁ hdisj₁
  have hpT₀ : p ∈ T₀ := huT fun Z hZu ↦
    hP_imp p hpP (hp_m 0) Z (hufin.mem_toFinset.mpr hZu)
  exact ⟨p, ⟨hpX₀, hpT₀⟩, hp_b, fun m ↦ hp_m m.succ⟩

/-! ### 3. Shelah's Lemma 3: Disjoint Failure-Support Witness Insertion -/

private structure InsertConfig {θ : Cardinal.{u}} (E : Set (Set (ShelahIndex θ)))
    (G : Set (ShelahIndex θ → ShelahSmall θ)) : Type u where
  sE : Finset E
  n : ULift.{u} ℕ
  mG : Fin n.down → G
  q : ULift.{u} ℕ

private def IsFailureSupport {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ)
    {E : Set (Set (ShelahIndex θ))} {G : Set (ShelahIndex θ → ShelahSmall θ)}
    (F : Set (ShelahTag θ)) (g_new : ShelahIndex θ → ShelahSmall θ)
    (c : InsertConfig E G) (S : Set (ShelahTag θ)) : Prop :=
  S ⊆ F ∧ #S < shelahMu θ ∧
    ∃ (x : ShelahTarget θ) (bF : Set.Iio x ↪ S) (val : Set.Iio x → ShelahTarget θ)
      (mF : Fin c.n.down ↪ S) (qF : Fin c.q.down ↪ S),
      Disjoint (Set.range bF) (Set.range mF) ∧
      Disjoint (Set.range bF) (Set.range qF) ∧
      Disjoint (Set.range mF) (Set.range qF) ∧
      ¬ ∃ p ∈ (⋂ e ∈ c.sE, e.val),
          (∀ j : Set.Iio x, shelahEval hθ (bF j).val p = val j) ∧
          (∀ m : Fin c.n.down, shelahEval hθ (mF m).val p = shelahEmbed ((c.mG m).val p)) ∧
          (∀ r : Fin c.q.down, shelahEval hθ (qF r).val p = shelahEmbed (g_new p))

private lemma mk_finset_le_of_infinite {α : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hα : #α ≤ κ) : #(Finset α) ≤ κ := by
  rcases finite_or_infinite α with _ | _
  · cases nonempty_fintype α
    exact (mk_lt_aleph0 (Finset α)).le.trans hκ
  · exact (Cardinal.mk_finset_of_infinite α).le.trans hα

/-- **Shelah's Lemma 3 (Single Function Insertion)**: adjoining one bounded-range witness function
`g_new : ShelahIndex θ → ShelahSmall θ` to `G` removes at most `κ` tags from `F`. -/
theorem exists_isShelahConsistent_insert {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ)
    {F : Set (ShelahTag θ)} {G : Set (ShelahIndex θ → ShelahSmall θ)}
    {E : Set (Set (ShelahIndex θ))} {κ : Cardinal.{u}}
    (hmu_le : shelahMu θ ≤ κ) (hE : #E ≤ κ) (hG : #G ≤ κ)
    (hcons : IsShelahConsistent hθ F G (Filter.generate E))
    (g_new : ShelahIndex θ → ShelahSmall θ) :
    ∃ F' ⊆ F, #(↑(F \ F') : Type u) ≤ κ ∧
      IsShelahConsistent hθ F' (insert g_new G) (Filter.generate E) := by
  classical
  have hκ_inf : ℵ₀ ≤ κ := (aleph0_lt_shelahMu hθ).le.trans hmu_le
  let admSet : InsertConfig E G → Set (Set (Set (ShelahTag θ))) := fun c ↦
    { W₀ | (∀ S ∈ W₀, IsFailureSupport hθ F g_new c S) ∧ W₀.PairwiseDisjoint id }
  have hmax_fam : ∀ c : InsertConfig E G,
      ∃ W : Set (Set (ShelahTag θ)), Maximal (· ∈ admSet c) W := fun c ↦ by
    refine zorn_subset (admSet c) fun chain hchain htot ↦
      ⟨⋃₀ chain, ⟨?_, ?_⟩, fun w hw ↦ Set.subset_sUnion_of_mem hw⟩
    · rintro S ⟨w, hw, hSw⟩
      exact (hchain hw).1 S hSw
    · intro S₁ hS₁ S₂ hS₂ hne
      rcases hS₁ with ⟨w₁, hw₁, hS₁w₁⟩
      rcases hS₂ with ⟨w₂, hw₂, hS₂w₂⟩
      rcases htot.total hw₁ hw₂ with h12 | h21
      · exact (hchain hw₂).2 (h12 hS₁w₁) hS₂w₂ hne
      · exact (hchain hw₁).2 hS₁w₁ (h21 hS₂w₂) hne
  choose W_of hW_of using hmax_fam
  have hW_card : ∀ c : InsertConfig E G, #(W_of c) ≤ θ := fun c ↦ by
    by_contra! hgt
    let ValT := (ULift.{u} (Fin c.n.down) → ShelahSmall θ) × ShelahSmall θ
    have hVal_card : #ValT = θ := by
      simp only [ValT, mk_prod, mk_arrow, Cardinal.lift_id, mk_shelahSmall, Cardinal.mk_uLift,
        mk_fintype (Fin c.n.down), Fintype.card_fin, Cardinal.lift_natCast]
      rcases Nat.eq_zero_or_pos c.n.down with hn0 | hnpos
      · rw [hn0]; simp
      · have hpow : θ ^ (c.n.down : Cardinal.{u}) = θ := power_nat_eq hθ hnpos
        rw [hpow, mul_eq_self hθ]
    have hVal_le_W : #ValT ≤ #(W_of c) := hVal_card.symm ▸ hgt.le
    obtain ⟨φ⟩ : Nonempty (ValT ↪ W_of c) := (Cardinal.le_def ValT (W_of c)).mp hVal_le_W
    have hmem_fail : ∀ t : ValT, IsFailureSupport hθ F g_new c (φ t).val :=
      fun t ↦ (hW_of c).prop.1 (φ t).val (φ t).property
    choose x_t bF_t val_t mF_t qF_t hdisj_bm hdisj_bq hdisj_mq hno_t using
      fun t ↦ (hmem_fail t).2.2
    let J_big :=
      Σ t : ValT, Set.Iio (x_t t) ⊕ ULift.{u} (Fin c.n.down) ⊕ ULift.{u} (Fin c.q.down)
    have hJ_big_lt : #J_big < shelahMu θ := by
      rw [Cardinal.mk_sigma]
      have hVal_lt_mu : #ValT < shelahMu θ := hVal_card.symm ▸ theta_lt_shelahMu
      refine sum_lt_shelahMu hθ hVal_lt_mu fun t ↦ ?_
      simp only [mk_sum, Cardinal.lift_id]
      have hx_lt : #(Set.Iio (x_t t)) < shelahMu θ := mk_Iio_shelahTarget_lt (x_t t)
      have hnq_lt : #(ULift.{u} (Fin c.n.down)) + #(ULift.{u} (Fin c.q.down)) < shelahMu θ := by
        have hfin : #(ULift.{u} (Fin c.n.down) ⊕ ULift.{u} (Fin c.q.down)) < ℵ₀ :=
          mk_lt_aleph0 _
        simp only [mk_sum, Cardinal.lift_id] at hfin
        exact hfin.trans (aleph0_lt_shelahMu hθ)
      exact Cardinal.add_lt_of_lt (aleph0_lt_shelahMu hθ).le hx_lt hnq_lt
    let toF : J_big → F := fun z ↦
      match z.2 with
      | Sum.inl j => ⟨(bF_t z.1 j).val, (hmem_fail z.1).1 (bF_t z.1 j).property⟩
      | Sum.inr (Sum.inl m) => ⟨(mF_t z.1 m.down).val, (hmem_fail z.1).1 (mF_t z.1 m.down).property⟩
      | Sum.inr (Sum.inr r) => ⟨(qF_t z.1 r.down).val, (hmem_fail z.1).1 (qF_t z.1 r.down).property⟩
    have htoF_mem : ∀ z : J_big, (toF z).val ∈ (φ z.1).val := fun z ↦ by
      rcases z with ⟨t, j | (m | r)⟩
      · exact (bF_t t j).property
      · exact (mF_t t m.down).property
      · exact (qF_t t r.down).property
    have htoF_inj : Function.Injective toF := by
      intro z₁ z₂ hEq
      have hval_eq : (toF z₁).val = (toF z₂).val := congrArg Subtype.val hEq
      have hmem₁ : (toF z₁).val ∈ (φ z₁.1).val := htoF_mem z₁
      have hmem₂ : (toF z₁).val ∈ (φ z₂.1).val := hval_eq ▸ htoF_mem z₂
      have ht_eq : z₁.1 = z₂.1 := by
        by_contra hne_t
        have hne_set : (φ z₁.1).val ≠ (φ z₂.1).val := fun hS ↦
          hne_t (φ.injective (Subtype.ext hS))
        have hdisj_S := (hW_of c).prop.2 (φ z₁.1).property (φ z₂.1).property hne_set
        exact Set.disjoint_left.mp hdisj_S hmem₁ hmem₂
      rcases z₁ with ⟨t, s₁⟩
      rcases z₂ with ⟨t₂, s₂⟩
      dsimp only at ht_eq
      subst ht_eq
      rcases s₁ with j₁ | (m₁ | r₁) <;> rcases s₂ with j₂ | (m₂ | r₂)
      · exact congrArg (fun u ↦ (⟨t, Sum.inl u⟩ : J_big))
          ((bF_t t).injective (Subtype.ext hval_eq))
      · exfalso
        exact Set.disjoint_left.mp (hdisj_bm t) ⟨j₁, rfl⟩ ⟨m₂.down, Subtype.ext hval_eq.symm⟩
      · exfalso
        exact Set.disjoint_left.mp (hdisj_bq t) ⟨j₁, rfl⟩ ⟨r₂.down, Subtype.ext hval_eq.symm⟩
      · exfalso
        exact Set.disjoint_left.mp (hdisj_bm t) ⟨j₂, rfl⟩ ⟨m₁.down, Subtype.ext hval_eq⟩
      · exact congrArg (fun u ↦ (⟨t, Sum.inr (Sum.inl (ULift.up u))⟩ : J_big))
          ((mF_t t).injective (Subtype.ext hval_eq))
      · exfalso
        exact Set.disjoint_left.mp (hdisj_mq t) ⟨m₁.down, rfl⟩ ⟨r₂.down, Subtype.ext hval_eq.symm⟩
      · exfalso
        exact Set.disjoint_left.mp (hdisj_bq t) ⟨j₂, rfl⟩ ⟨r₁.down, Subtype.ext hval_eq⟩
      · exfalso
        exact Set.disjoint_left.mp (hdisj_mq t) ⟨m₂.down, rfl⟩ ⟨r₁.down, Subtype.ext hval_eq⟩
      · exact congrArg (fun u ↦ (⟨t, Sum.inr (Sum.inr (ULift.up u))⟩ : J_big))
          ((qF_t t).injective (Subtype.ext hval_eq))
    let val_big : J_big → ShelahTarget θ := fun z ↦
      match z.2 with
      | Sum.inl j => val_t z.1 j
      | Sum.inr (Sum.inl m) => shelahEmbed (z.1.1 m)
      | Sum.inr (Sum.inr _) => shelahEmbed z.1.2
    have hX₀_mem : (⋂ e ∈ c.sE, e.val) ∈ Filter.generate E :=
      (Filter.biInter_finset_mem c.sE).mpr fun e _ ↦ Filter.mem_generate_of_mem e.property
    obtain ⟨p, hpX₀, hp_eq, -⟩ := hcons _ hX₀_mem J_big hJ_big_lt ⟨toF, htoF_inj⟩ val_big
      0 ⟨Fin.elim0, fun x ↦ Fin.elim0 x⟩ Fin.elim0
      (Set.disjoint_iff.mpr fun _ ⟨_, ⟨x, _⟩⟩ ↦ Fin.elim0 x)
    let t₀ : ValT := (fun m ↦ (c.mG m.down).val p, g_new p)
    refine hno_t t₀ ⟨p, hpX₀, ?_, ?_, ?_⟩
    · intro j
      exact hp_eq ⟨t₀, Sum.inl j⟩
    · intro m
      exact hp_eq ⟨t₀, Sum.inr (Sum.inl ⟨m⟩)⟩
    · intro r
      exact hp_eq ⟨t₀, Sum.inr (Sum.inr ⟨r⟩)⟩
  let Bad_of : InsertConfig E G → Set (ShelahTag θ) := fun c ↦ ⋃ S : W_of c, S.val
  let Bad : Set (ShelahTag θ) := ⋃ c : InsertConfig E G, Bad_of c
  let F' : Set (ShelahTag θ) := F \ Bad
  have hConfig_le : #(InsertConfig E G) ≤ κ := by
    let eCfg : InsertConfig E G ≃
        Finset E × (Σ n : ULift.{u} ℕ, (ULift.{u} (Fin n.down) → G)) × ULift.{u} ℕ :=
      { toFun := fun c ↦ (c.sE, ⟨c.n, fun m ↦ c.mG m.down⟩, c.q)
        invFun := fun p ↦ ⟨p.1, p.2.1.1, fun m ↦ p.2.1.2 ⟨m⟩, p.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Cardinal.mk_congr eCfg]
    simp only [mk_prod, Cardinal.lift_id]
    have hFE : #(Finset E) ≤ κ := mk_finset_le_of_infinite hκ_inf hE
    have hUN : #(ULift.{u} ℕ) ≤ κ := by simp [hκ_inf]
    have hSigG : #(Σ n : ULift.{u} ℕ, ULift.{u} (Fin n.down) → G) ≤ κ := by
      rw [Cardinal.mk_sigma]
      have hfib : ∀ n : ULift.{u} ℕ, #(ULift.{u} (Fin n.down) → G) ≤ κ := fun n ↦ by
        simp only [mk_arrow, Cardinal.lift_id, Cardinal.mk_uLift,
          mk_fintype (Fin n.down), Fintype.card_fin, Cardinal.lift_natCast]
        rcases Nat.eq_zero_or_pos n.down with hn0 | hnpos
        · rw [hn0]; simp [one_le_aleph0.trans hκ_inf]
        · exact (power_le_power_right hG).trans_eq (power_nat_eq hκ_inf hnpos)
      calc
        (Cardinal.sum fun n : ULift.{u} ℕ ↦ #(ULift.{u} (Fin n.down) → G))
            ≤ Cardinal.sum fun _ : ULift.{u} ℕ ↦ κ := Cardinal.sum_le_sum _ _ hfib
        _ = #(ULift.{u} ℕ) * κ := sum_const' _ _
        _ ≤ κ * κ := mul_le_mul' hUN le_rfl
        _ = κ := mul_eq_self hκ_inf
    calc
      #(Finset E) * (#(Σ n : ULift.{u} ℕ, ULift.{u} (Fin n.down) → G) * #(ULift.{u} ℕ))
          ≤ κ * (κ * κ) := mul_le_mul' hFE (mul_le_mul' hSigG hUN)
      _ = κ := by rw [mul_eq_self hκ_inf, mul_eq_self hκ_inf]
  have hBad_le : #Bad ≤ κ := by
    have hBad_c : ∀ c : InsertConfig E G, #(Bad_of c) ≤ κ := fun c ↦ by
      calc
        #(Bad_of c) ≤ Cardinal.sum fun S : W_of c ↦ #S.val := mk_iUnion_le_sum_mk
        _ ≤ Cardinal.sum fun _ : W_of c ↦ shelahMu θ :=
              Cardinal.sum_le_sum _ _ fun S ↦ ((hW_of c).prop.1 S.val S.property).2.1.le
        _ = #(W_of c) * shelahMu θ := sum_const' _ _
        _ ≤ κ * κ := mul_le_mul' ((hW_card c).trans (theta_lt_shelahMu.le.trans hmu_le)) hmu_le
        _ = κ := mul_eq_self hκ_inf
    calc
      #Bad ≤ Cardinal.sum fun c : InsertConfig E G ↦ #(Bad_of c) := mk_iUnion_le_sum_mk
      _ ≤ Cardinal.sum fun _ : InsertConfig E G ↦ κ := Cardinal.sum_le_sum _ _ hBad_c
      _ = #(InsertConfig E G) * κ := sum_const' _ _
      _ ≤ κ * κ := mul_le_mul' hConfig_le le_rfl
      _ = κ := mul_eq_self hκ_inf
  have hdiff_sub : F \ F' ⊆ Bad := fun A ⟨hAF, hAnF'⟩ ↦ by
    by_contra hAnBad
    exact hAnF' ⟨hAF, hAnBad⟩
  refine ⟨F', Set.sdiff_subset, (mk_le_mk_of_subset hdiff_sub).trans hBad_le, ?_⟩
  intro X hX J hJ bF val n' mF' mG' hdisj'
  obtain ⟨u, huE, hufin, huX⟩ := Filter.mem_generate_iff.mp hX
  let uF : Finset (Set (ShelahIndex θ)) := hufin.toFinset
  let sE : Finset E := uF.attach.image fun Z ↦ ⟨Z.val, huE (hufin.mem_toFinset.mp Z.property)⟩
  have hsE_sub : (⋂ e ∈ sE, e.val) ⊆ X := by
    intro p hp
    apply huX
    intro Z hZu
    have hmem : (⟨Z, huE hZu⟩ : E) ∈ sE :=
      Finset.mem_image.mpr ⟨⟨Z, hufin.mem_toFinset.mpr hZu⟩, Finset.mem_attach _ _, rfl⟩
    exact Set.mem_iInter₂.mp hp ⟨Z, huE hZu⟩ hmem
  let isOld : Fin n' → Bool := fun i ↦ decide ((mG' i).val ∈ G)
  let sOld : Finset (Fin n') := Finset.univ.filter fun i ↦ isOld i = true
  let sNew : Finset (Fin n') := Finset.univ.filter fun i ↦ isOld i = false
  let eOld : Fin sOld.card ≃ sOld := sOld.equivFin.symm
  let eNew : Fin sNew.card ≃ sNew := sNew.equivFin.symm
  let mG_old : Fin sOld.card → G := fun m ↦
    ⟨(mG' (eOld m).val).val, of_decide_eq_true (Finset.mem_filter.mp (eOld m).property).2⟩
  let cfg : InsertConfig E G := ⟨sE, ⟨sOld.card⟩, mG_old, ⟨sNew.card⟩⟩
  obtain ⟨x, ⟨ex⟩⟩ := exists_equiv_Iio_shelahTarget hJ
  let S : Set (ShelahTag θ) :=
    Set.range (fun j : J ↦ (bF j).val) ∪
      Set.range (fun i : ULift.{u} (Fin n') ↦ (mF' i.down).val)
  have hS_sub_F' : S ⊆ F' := by
    rintro _ (⟨j, rfl⟩ | ⟨i, rfl⟩)
    · exact (bF j).property
    · exact (mF' i.down).property
  have hS_card : #S < shelahMu θ := by
    calc
      #S ≤ #(Set.range (fun j : J ↦ (bF j).val)) +
            #(Set.range (fun i : ULift.{u} (Fin n') ↦ (mF' i.down).val)) := mk_union_le _ _
      _ ≤ #J + #(ULift.{u} (Fin n')) := add_le_add mk_range_le mk_range_le
      _ < shelahMu θ := Cardinal.add_lt_of_lt (aleph0_lt_shelahMu hθ).le hJ
          ((mk_lt_aleph0 _).trans (aleph0_lt_shelahMu hθ))
  by_contra hno_sol
  have hfail : IsFailureSupport hθ F g_new cfg S := by
    refine ⟨hS_sub_F'.trans Set.sdiff_subset, hS_card, x,
      ⟨fun y ↦ ⟨(bF (ex y)).val, Or.inl ⟨ex y, rfl⟩⟩, fun _ _ hEq ↦
        ex.injective (bF.injective (Subtype.ext (Subtype.mk.inj hEq)))⟩,
      val ∘ ex,
      ⟨fun m ↦ ⟨(mF' (eOld m).val).val, Or.inr ⟨⟨(eOld m).val⟩, rfl⟩⟩, fun _ _ hEq ↦
        eOld.injective (Subtype.ext (mF'.injective (Subtype.ext (Subtype.mk.inj hEq))))⟩,
      ⟨fun r ↦ ⟨(mF' (eNew r).val).val, Or.inr ⟨⟨(eNew r).val⟩, rfl⟩⟩, fun _ _ hEq ↦
        eNew.injective (Subtype.ext (mF'.injective (Subtype.ext (Subtype.mk.inj hEq))))⟩,
      ?_, ?_, ?_, ?_⟩
    · rw [Set.disjoint_iff]
      rintro _ ⟨⟨y, rfl⟩, ⟨m, hm⟩⟩
      exact Set.disjoint_left.mp hdisj' ⟨ex y, rfl⟩ ⟨(eOld m).val, Subtype.ext (Subtype.mk.inj hm)⟩
    · rw [Set.disjoint_iff]
      rintro _ ⟨⟨y, rfl⟩, ⟨r, hr⟩⟩
      exact Set.disjoint_left.mp hdisj' ⟨ex y, rfl⟩ ⟨(eNew r).val, Subtype.ext (Subtype.mk.inj hr)⟩
    · rw [Set.disjoint_iff]
      rintro _ ⟨⟨m, rfl⟩, ⟨r, hr⟩⟩
      have hval : (mF' (eNew r).val).val = (mF' (eOld m).val).val := Subtype.mk.inj hr
      have hidx : (eOld m).val = (eNew r).val := mF'.injective (Subtype.ext hval.symm)
      have h1 : isOld (eOld m).val = true := (Finset.mem_filter.mp (eOld m).property).2
      have h2 : isOld (eNew r).val = false := (Finset.mem_filter.mp (eNew r).property).2
      rw [hidx, h2] at h1
      exact Bool.false_ne_true h1
    · rintro ⟨p, hp_inter, hp_b, hp_m, hp_q⟩
      refine hno_sol ⟨p, hsE_sub hp_inter, fun j ↦ ?_, fun i ↦ ?_⟩
      · have hb := hp_b (ex.symm j)
        change shelahEval hθ (bF (ex (ex.symm j))).val p = val (ex (ex.symm j)) at hb
        simpa only [ex.apply_symm_apply] using hb
      · by_cases hi : isOld i = true
        · let iSub : sOld := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
          have hm := hp_m (eOld.symm iSub)
          change shelahEval hθ (mF' (eOld (eOld.symm iSub)).val).val p =
            shelahEmbed ((mG' (eOld (eOld.symm iSub)).val).val p) at hm
          simpa only [eOld.apply_symm_apply] using hm
        · have hi' : isOld i = false := Bool.eq_false_iff.mpr hi
          let iSub : sNew := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi'⟩⟩
          have hr := hp_q (eNew.symm iSub)
          change shelahEval hθ (mF' (eNew (eNew.symm iSub)).val).val p = shelahEmbed (g_new p) at hr
          have hg_eq : (mG' i).val = g_new := by
            have hmem : (mG' i).val ∈ insert g_new G := (mG' i).property
            have hnG : (mG' i).val ∉ G := of_decide_eq_false hi'
            exact (Set.mem_insert_iff.mp hmem).resolve_right hnG
          simpa only [eNew.apply_symm_apply, ← hg_eq] using hr
  have hS_disj_Bad : Disjoint S (Bad_of cfg) := by
    rw [Set.disjoint_left]
    intro A hAS hABad
    exact (hS_sub_F' hAS).2 (Set.mem_iUnion.mpr ⟨cfg, hABad⟩)
  have hSnW : S ∉ W_of cfg := fun hSW ↦ by
    have hSne : S.Nonempty := by
      rcases isEmpty_or_nonempty J with _ | hneJ
      · rcases Nat.eq_zero_or_pos n' with hn0 | hnpos
        · subst hn0
          obtain ⟨p₀, hp₀⟩ := hcons.neBot.nonempty_of_mem hX
          exact (hno_sol ⟨p₀, hp₀, fun j ↦ isEmptyElim j, fun m ↦ Fin.elim0 m⟩).elim
        · exact ⟨(mF' ⟨0, hnpos⟩).val, Or.inr ⟨⟨⟨0, hnpos⟩⟩, rfl⟩⟩
      · obtain ⟨j₀⟩ := hneJ
        exact ⟨(bF j₀).val, Or.inl ⟨j₀, rfl⟩⟩
    obtain ⟨A, hAS⟩ := hSne
    exact Set.disjoint_left.mp hS_disj_Bad hAS (Set.mem_iUnion.mpr ⟨⟨S, hSW⟩, hAS⟩)
  have hins_prop : insert S (W_of cfg) ∈ admSet cfg := by
    refine ⟨?_, ?_⟩
    · rintro T (rfl | hTW)
      · exact hfail
      · exact (hW_of cfg).prop.1 T hTW
    · refine (hW_of cfg).prop.2.insert fun T hTW _ ↦ ?_
      exact hS_disj_Bad.mono_right (fun A hAT ↦ Set.mem_iUnion.mpr ⟨⟨T, hTW⟩, hAT⟩)
  have hmax_le := (hW_of cfg).le_of_ge hins_prop (Set.subset_insert S (W_of cfg))
  exact hSnW (hmax_le (Set.mem_insert S (W_of cfg)))

/-- **Shelah's Lemma 3 (Family Union)**: adjoining an entire family `G_new` of cardinality at most
`κ` of bounded-range witness functions `ShelahIndex θ → ShelahSmall θ` to `G` removes at most `κ`
tags from `F`. -/
theorem exists_isShelahConsistent_union {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ)
    {F : Set (ShelahTag θ)} {G G_new : Set (ShelahIndex θ → ShelahSmall θ)}
    {E : Set (Set (ShelahIndex θ))} {κ : Cardinal.{u}}
    (hmu_le : shelahMu θ ≤ κ) (hE : #E ≤ κ) (hG : #G ≤ κ) (hG_new : #G_new ≤ κ)
    (hcons : IsShelahConsistent hθ F G (Filter.generate E)) :
    ∃ F' ⊆ F, #(↑(F \ F') : Type u) ≤ κ ∧
      IsShelahConsistent hθ F' (G ∪ G_new) (Filter.generate E) := by
  classical
  have hκ_inf : ℵ₀ ≤ κ := (aleph0_lt_shelahMu hθ).le.trans hmu_le
  let τ : Ordinal.{u} := (#G_new).ord
  obtain ⟨enumG⟩ : Nonempty (τ.ToType ≃ G_new) := Cardinal.eq.mp (Cardinal.mk_ord_toType #G_new)
  have hT_ne : Nonempty (ShelahSmall θ) := by
    rw [← Cardinal.mk_ne_zero_iff, mk_shelahSmall]
    exact (aleph0_pos.trans_le hθ).ne'
  let gSeq : Ordinal.{u} → (ShelahIndex θ → ShelahSmall θ) := fun α ↦
    @dite _ (α < τ) (Classical.propDecidable _)
      (fun hα ↦ (enumG (Ordinal.ToType.mk ⟨α, hα⟩)).val)
      (fun _ ↦ fun _ ↦ Classical.choice hT_ne)
  let gSet : Ordinal.{u} → Set (ShelahIndex θ → ShelahSmall θ) := fun α ↦
    G ∪ { g | ∃ β < α, gSeq β = g }
  have hgSet_card : ∀ α ≤ τ, #(gSet α) ≤ κ := fun α hα ↦ by
    have hsub_le : #{ g | ∃ β < α, gSeq β = g } ≤ κ := by
      let mapFrom : α.ToType → { g | ∃ β < α, gSeq β = g } := fun a ↦
        ⟨gSeq (Ordinal.ToType.toOrd a).val, ⟨(Ordinal.ToType.toOrd a).val,
          (Ordinal.ToType.toOrd a).property, rfl⟩⟩
      have hsurj : Function.Surjective mapFrom := by
        rintro ⟨_, β, hβ, rfl⟩
        refine ⟨Ordinal.ToType.mk ⟨β, hβ⟩, ?_⟩
        apply Subtype.ext
        dsimp only [mapFrom]
        have hmk : (Ordinal.ToType.toOrd (Ordinal.ToType.mk ⟨β, hβ⟩)).val = β :=
          congrArg Subtype.val ((Ordinal.ToType.mk (o := α)).symm_apply_apply ⟨β, hβ⟩)
        rw [hmk]
      calc
        #{ g | ∃ β < α, gSeq β = g } ≤ #(α.ToType) := Cardinal.mk_le_of_surjective hsurj
        _ = α.card := Cardinal.mk_toType α
        _ ≤ τ.card := Ordinal.card_le_card hα
        _ = #G_new := Cardinal.card_ord #G_new
        _ ≤ κ := hG_new
    calc
      #(gSet α) ≤ #G + #{ g | ∃ β < α, gSeq β = g } := mk_union_le _ _
      _ ≤ κ + κ := add_le_add hG hsub_le
      _ = κ := add_eq_self hκ_inf
  let stepF : Ordinal.{u} → Set (ShelahTag θ) → Set (ShelahTag θ) := fun α F_cur ↦
    @dite _ (α < τ ∧ F_cur ⊆ F ∧ IsShelahConsistent hθ F_cur (gSet α) (Filter.generate E))
      (Classical.propDecidable _)
      (fun hok ↦ Classical.choose (exists_isShelahConsistent_insert hθ hmu_le hE
        (hgSet_card α hok.1.le) hok.2.2 (gSeq α)))
      (fun _ ↦ F_cur)
  let stageF : Ordinal.{u} → Set (ShelahTag θ) := fun α ↦
    Ordinal.limitRecOn α F (fun β F_cur ↦ stepF β F_cur)
      (fun lam _ f ↦ F ∩ ⋂ b : lam.ToType,
        f (Ordinal.ToType.toOrd b).val (Ordinal.ToType.toOrd b).property)
  have hstage_zero : stageF 0 = F := Ordinal.limitRecOn_zero _ _ _
  have hstage_succ : ∀ α, stageF (α + 1) = stepF α (stageF α) :=
    fun α ↦ Ordinal.limitRecOn_add_one α _ _ _
  have hstage_lim : ∀ {lam}, Order.IsSuccLimit lam →
      stageF lam = F ∩ ⋂ b : lam.ToType, stageF (Ordinal.ToType.toOrd b).val :=
    fun hlam ↦ Ordinal.limitRecOn_limit _ _ _ _ hlam
  have hstage_mono : ∀ {α β : Ordinal.{u}}, β ≤ α → stageF α ⊆ stageF β := by
    intro α
    induction α using Ordinal.limitRecOn with
    | zero =>
      intro β hβ
      obtain rfl : β = 0 := le_antisymm hβ zero_le
      exact subset_rfl
    | add_one α ih =>
      intro β hβ
      rcases lt_or_eq_of_le hβ with hlt | rfl
      · have hle : β ≤ α := Order.le_of_lt_succ hlt
        rw [hstage_succ]
        have hstep_sub : stepF α (stageF α) ⊆ stageF α := by
          by_cases hok : α < τ ∧ stageF α ⊆ F ∧
              IsShelahConsistent hθ (stageF α) (gSet α) (Filter.generate E)
          · have hEq : stepF α (stageF α) = _ := dite_eq_left hok
            rw [hEq]
            exact (Classical.choose_spec (exists_isShelahConsistent_insert hθ hmu_le hE
              (hgSet_card α hok.1.le) hok.2.2 (gSeq α))).1
          · have hEq : stepF α (stageF α) = stageF α := dite_eq_right hok
            rw [hEq]
        exact hstep_sub.trans (ih hle)
      · exact subset_rfl
    | limit lam hlam _ =>
      intro β hβ
      rcases lt_or_eq_of_le hβ with hlt | rfl
      · rw [hstage_lim hlam]
        have hmk : (Ordinal.ToType.toOrd (Ordinal.ToType.mk ⟨β, hlt⟩)).val = β :=
          congrArg Subtype.val ((Ordinal.ToType.mk (o := lam)).symm_apply_apply ⟨β, hlt⟩)
        exact Set.inter_subset_right.trans
          ((Set.iInter_subset (fun b : lam.ToType ↦ stageF (Ordinal.ToType.toOrd b).val)
            (Ordinal.ToType.mk ⟨β, hlt⟩)).trans_eq (by rw [hmk]))
      · exact subset_rfl
  have hstage_inv : ∀ α ≤ τ, stageF α ⊆ F ∧ #(↑(F \ stageF α) : Type u) ≤ κ ∧
      IsShelahConsistent hθ (stageF α) (gSet α) (Filter.generate E) := by
    intro α
    induction α using Ordinal.limitRecOn with
    | zero =>
      intro _
      rw [hstage_zero]
      have hg0 : gSet 0 = G := by
        ext g
        simp [gSet, not_lt_of_ge zero_le]
      rw [hg0]
      exact ⟨subset_rfl, by simp, hcons⟩
    | add_one α ih =>
      intro hα1
      have hα_lt : α < τ := lt_of_lt_of_le (Order.lt_succ α) hα1
      obtain ⟨hsub, hdiff, hcons_α⟩ := ih hα_lt.le
      have hok : α < τ ∧ stageF α ⊆ F ∧
          IsShelahConsistent hθ (stageF α) (gSet α) (Filter.generate E) :=
        ⟨hα_lt, hsub, hcons_α⟩
      rw [hstage_succ]
      have hstep_eq : stepF α (stageF α) =
          Classical.choose (exists_isShelahConsistent_insert hθ hmu_le hE
            (hgSet_card α hα_lt.le) hcons_α (gSeq α)) := dite_eq_left hok
      rw [hstep_eq]
      have hspec := Classical.choose_spec (exists_isShelahConsistent_insert hθ hmu_le hE
        (hgSet_card α hα_lt.le) hcons_α (gSeq α))
      have hg_succ : gSet (α + 1) = insert (gSeq α) (gSet α) := by
        ext g
        simp only [gSet, Order.lt_add_one_iff, Set.mem_union, mem_ofPred_eq, Set.mem_insert_iff]
        constructor
        · rintro (hG_mem | ⟨β, hβ, rfl⟩)
          · exact Or.inr (Or.inl hG_mem)
          · rcases lt_or_eq_of_le hβ with hlt | rfl
            · exact Or.inr (Or.inr ⟨β, hlt, rfl⟩)
            · exact Or.inl rfl
        · rintro (rfl | hG_mem | ⟨β, hβ, rfl⟩)
          · exact Or.inr ⟨α, le_rfl, rfl⟩
          · exact Or.inl hG_mem
          · exact Or.inr ⟨β, hβ.le, rfl⟩
      rw [hg_succ]
      refine ⟨hspec.1.trans hsub, ?_, hspec.2.2⟩
      let F_next := Classical.choose (exists_isShelahConsistent_insert hθ hmu_le hE
        (hgSet_card α hα_lt.le) hcons_α (gSeq α))
      have hcov : F \ F_next ⊆ (F \ stageF α) ∪ (stageF α \ F_next) := fun A ⟨hAF, hAn⟩ ↦
        if hAs : A ∈ stageF α then Or.inr ⟨hAs, hAn⟩ else Or.inl ⟨hAF, hAs⟩
      calc
        #(↑(F \ F_next) : Type u)
            ≤ #(↑((F \ stageF α) ∪ (stageF α \ F_next)) : Type u) := mk_le_mk_of_subset hcov
        _ ≤ #(↑(F \ stageF α) : Type u) + #(↑(stageF α \ F_next) : Type u) := mk_union_le _ _
        _ ≤ κ + κ := add_le_add hdiff hspec.2.1
        _ = κ := add_eq_self hκ_inf
    | limit lam hlam ih =>
      intro hlam_le
      rw [hstage_lim hlam]
      let b0 : lam.ToType := Ordinal.ToType.mk ⟨0, hlam.pos⟩
      have hb0 : (Ordinal.ToType.toOrd b0).val = 0 :=
        congrArg Subtype.val ((Ordinal.ToType.mk (o := lam)).symm_apply_apply ⟨0, hlam.pos⟩)
      have hne_lam : Nonempty lam.ToType := ⟨b0⟩
      have h0_le : (0 : Ordinal.{u}) ≤ τ := zero_le
      have hF0_sub : (⋂ b : lam.ToType, stageF (Ordinal.ToType.toOrd b).val) ⊆ F :=
        (Set.iInter_subset _ b0).trans (hb0.symm ▸ (ih 0 hlam.pos h0_le).1)
      have hF_eq : (F ∩ ⋂ b : lam.ToType, stageF (Ordinal.ToType.toOrd b).val) =
          ⋂ b : lam.ToType, stageF (Ordinal.ToType.toOrd b).val :=
        Set.inter_eq_right.mpr hF0_sub
      rw [hF_eq]
      have hg_lim : gSet lam = ⋃ b : lam.ToType, gSet (Ordinal.ToType.toOrd b).val := by
        ext g
        simp only [gSet, Set.mem_union, mem_ofPred_eq, Set.mem_iUnion]
        constructor
        · rintro (hGm | ⟨γ, hγ, rfl⟩)
          · exact ⟨b0, Or.inl hGm⟩
          · let b1 : lam.ToType := Ordinal.ToType.mk ⟨γ + 1, hlam.succ_lt hγ⟩
            have hb1 : (Ordinal.ToType.toOrd b1).val = γ + 1 :=
              congrArg Subtype.val ((Ordinal.ToType.mk (o := lam)).symm_apply_apply _)
            exact ⟨b1, Or.inr ⟨γ, hb1.symm ▸ Order.lt_succ γ, rfl⟩⟩
        · rintro ⟨b, hGm | ⟨γ, hγ, rfl⟩⟩
          · exact Or.inl hGm
          · exact Or.inr ⟨γ, hγ.trans (Ordinal.ToType.toOrd b).property, rfl⟩
      have hD_lim : Filter.generate E = ⨅ _ : lam.ToType, Filter.generate E := (iInf_const).symm
      refine ⟨hF0_sub, ?_, ?_⟩
      · have hsdiff_eq : (F \ ⋂ b : lam.ToType, stageF (Ordinal.ToType.toOrd b).val) =
            ⋃ b : lam.ToType, (F \ stageF (Ordinal.ToType.toOrd b).val) := by
          ext A
          simp only [Set.mem_sdiff, Set.mem_iInter, Set.mem_iUnion, not_forall]
          exact ⟨fun ⟨hAF, b, hb⟩ ↦ ⟨b, hAF, hb⟩, fun ⟨b, hAF, hb⟩ ↦ ⟨hAF, b, hb⟩⟩
        rw [hsdiff_eq]
        have hlam_card : #(lam.ToType) ≤ κ := by
          calc
            #(lam.ToType) = lam.card := Cardinal.mk_toType lam
            _ ≤ τ.card := Ordinal.card_le_card hlam_le
            _ = #G_new := Cardinal.card_ord #G_new
            _ ≤ κ := hG_new
        calc
          #(⋃ b : lam.ToType, (F \ stageF (Ordinal.ToType.toOrd b).val))
              ≤ Cardinal.sum fun b : lam.ToType ↦
                  #(↑(F \ stageF (Ordinal.ToType.toOrd b).val) : Type u) := mk_iUnion_le_sum_mk
          _ ≤ Cardinal.sum fun _ : lam.ToType ↦ κ := Cardinal.sum_le_sum _ _ fun b ↦ by
                have hb_lt := (Ordinal.ToType.toOrd b).property
                exact (ih _ hb_lt (hb_lt.le.trans hlam_le)).2.1
          _ = #(lam.ToType) * κ := sum_const' _ _
          _ ≤ κ * κ := mul_le_mul' hlam_card le_rfl
          _ = κ := mul_eq_self hκ_inf
      · rw [hg_lim, hD_lim]
        refine isShelahConsistent_directed
          (F := fun b : lam.ToType ↦ stageF (Ordinal.ToType.toOrd b).val)
          (G := fun b : lam.ToType ↦ gSet (Ordinal.ToType.toOrd b).val)
          (D := fun _ : lam.ToType ↦ Filter.generate E) ?_ fun b ↦
            (ih (Ordinal.ToType.toOrd b).val (Ordinal.ToType.toOrd b).property
              ((Ordinal.ToType.toOrd b).property.le.trans hlam_le)).2.2
        intro b₁ b₂
        let o₁ := (Ordinal.ToType.toOrd b₁).val
        let o₂ := (Ordinal.ToType.toOrd b₂).val
        have ho₁ : o₁ < lam := (Ordinal.ToType.toOrd b₁).property
        have ho₂ : o₂ < lam := (Ordinal.ToType.toOrd b₂).property
        let bm : lam.ToType := Ordinal.ToType.mk ⟨max o₁ o₂, Set.mem_Iio.mpr (max_lt ho₁ ho₂)⟩
        have hbm : (Ordinal.ToType.toOrd bm).val = max o₁ o₂ :=
          congrArg Subtype.val ((Ordinal.ToType.mk (o := lam)).symm_apply_apply _)
        refine ⟨bm, hbm.symm ▸ hstage_mono (le_max_left o₁ o₂),
          hbm.symm ▸ hstage_mono (le_max_right o₁ o₂), ?_, ?_, le_rfl, le_rfl⟩
        · rintro g (hGm | ⟨γ, hγ, rfl⟩)
          · exact Or.inl hGm
          · exact Or.inr ⟨γ, hbm.symm ▸ hγ.trans_le (le_max_left o₁ o₂), rfl⟩
        · rintro g (hGm | ⟨γ, hγ, rfl⟩)
          · exact Or.inl hGm
          · exact Or.inr ⟨γ, hbm.symm ▸ hγ.trans_le (le_max_right o₁ o₂), rfl⟩
  obtain ⟨hsub_τ, hdiff_τ, hcons_τ⟩ := hstage_inv τ le_rfl
  have hgSet_τ : G ∪ G_new ⊆ gSet τ := by
    rintro g (hGm | hGn)
    · exact Or.inl hGm
    · let idx := enumG.symm ⟨g, hGn⟩
      let o := Ordinal.ToType.toOrd idx
      refine Or.inr ⟨o.val, o.property, ?_⟩
      have hseq : gSeq o.val = (enumG (Ordinal.ToType.mk ⟨o.val, o.property⟩)).val :=
        dite_eq_left o.property
      have hmk : Ordinal.ToType.mk ⟨o.val, o.property⟩ = idx :=
        (Ordinal.ToType.mk (o := τ)).apply_symm_apply idx
      rw [hseq, hmk]
      exact congrArg Subtype.val (enumG.apply_symm_apply ⟨g, hGn⟩)
  exact ⟨stageF τ, hsub_τ, hdiff_τ, hcons_τ.mono subset_rfl hgSet_τ le_rfl⟩

end CStarAlgebra
