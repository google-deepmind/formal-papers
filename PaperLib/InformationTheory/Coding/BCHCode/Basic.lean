module

public import PaperLib.InformationTheory.Coding.CyclicCode
public import PaperLib.NumberTheory.Cyclotomic.Coset
public import Mathlib.RingTheory.Polynomial.Content
public import TauCeti.FieldTheory.Finite.Card

import Mathlib.Algebra.Field.ZMod

/-!
# BCH Codes, Coset Leaders, and the Aly–Klappenecker–Sarvepalli Theorem

Basic algebraic definitions and cyclotomic-coset infrastructure for classical BCH codes over
finite fields on canonical `ZMod n` and `TauCeti.LinearCode` carriers:

1. **Coset leaders and cyclotomic-coset refinements (`ZMod`)**: `ZMod.IsCosetLeader`, computable
   `ZMod.cosetLeader` with full `@[simp]`/`_iff` API, scaling closure
   `ZMod.cyclotomicCoset_natCast_mul_self`, and minimal-polynomial bridges
   (`ZMod.map_minpoly_pow_val_eq_prod_of_isPrimitiveRoot`,
   `ZMod.natDegree_minpoly_pow_val_eq_card_of_isPrimitiveRoot`,
   `ZMod.minpoly_pow_val_eq_iff_of_isPrimitiveRoot`) without requiring `[Algebra.IsAlgebraic F E]`.
2. **Aly–Klappenecker–Sarvepalli (AKS) coset-size and coset-leader theorem (`ZMod`)**:
   `ZMod.card_cyclotomicCoset_eq_orderOf_of_aks` and `ZMod.isCosetLeader_of_aks` (with `Nat.div`
   convenience corollaries).
3. **BCH defining sets, generator polynomials, and codes (`Coding`)**: `Coding.bchDefiningSet`,
   `Coding.bchCosetLeaders`, `Coding.definingSet`, `Coding.bchGenPoly`,
   `Coding.bchCode`, exact dimension `Coding.finrank_bchCode`,
   binary defining-set bounds (`Coding.card_bchDefiningSet_two_zero_le`,
   `Coding.bchDefiningSet_two_three_one`, `Coding.bchDefiningSet_two_five_one`), and the
   extension-agnostic general-offset carrier (`Coding.bchGenPolyOfOffset`, `Coding.bchCodeOfOffset`)
   together with canonical primitive-root bridges (`Coding.bchGenPolyOfOffset_eq_bchGenPoly`,
   `Coding.bchCodeOfOffset_eq_bchCode`, `Coding.lcm_image_minpoly_eq_bchGenPoly`).

## Main declarations

* `ZMod.IsCosetLeader`, `ZMod.cosetLeader`, `ZMod.isCosetLeader_iff_eq_cosetLeader`,
  `ZMod.cyclotomicCoset_natCast_mul_self`, `ZMod.cyclotomicCoset_eq_image_range_card`,
  `ZMod.mul_pow_card_cyclotomicCoset`, `ZMod.card_cyclotomicCoset_le_orderOf`.
* `ZMod.map_minpoly_pow_val_eq_prod_of_isPrimitiveRoot`,
  `ZMod.natDegree_minpoly_pow_val_eq_card_of_isPrimitiveRoot`,
  `ZMod.minpoly_pow_val_eq_iff_of_isPrimitiveRoot`.
* `ZMod.card_cyclotomicCoset_eq_orderOf_of_aks`, `ZMod.isCosetLeader_of_aks`.
* `Coding.bchDefiningSet`, `Coding.bchCosetLeaders`, `Coding.definingSet`, `Coding.bchGenPoly`,
  `Coding.bchGenPoly_eq_lcm`, `Coding.bchCode`, `Coding.finrank_bchCode`,
  `Coding.card_bchDefiningSet_two_zero_le`, `Coding.bchDefiningSet_two_three_one`,
  `Coding.bchDefiningSet_two_five_one`.
* `Coding.bchGenPolyOfOffset`, `Coding.bchGenPolyOfOffset_eq_lcm`,
  `Coding.bchGenPolyOfOffset_dvd_X_pow_sub_one`, `Coding.bchCodeOfOffset`,
  `Coding.mem_bchCodeOfOffset_iff_aeval`, `Coding.isCyclicCode_bchCodeOfOffset`,
  `Coding.finrank_bchCodeOfOffset`, `Coding.bchGenPolyOfOffset_eq_bchGenPoly`,
  `Coding.bchCodeOfOffset_eq_bchCode`, `Coding.lcm_image_minpoly_eq_bchGenPoly`.

## References

* Xiaoqiang Wang, Jiawei He, Boru Yi, Dabin Zheng, *Solutions to Three Conjectures and an Open
  Problem on Binary BCH Codes*, arXiv:2609.00532 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset Polynomial TauCeti

namespace ZMod

section CosetLeader

/-- A residue `γ : ZMod n` is a **coset leader** of its `l`-cyclotomic coset modulo `n` if its
canonical representative `γ.val` is minimal among all elements of `cyclotomicCoset n l γ`. -/
@[expose] def IsCosetLeader (n l : ℕ) (γ : ZMod n) : Prop :=
  ∀ x ∈ cyclotomicCoset n l γ, γ.val ≤ x.val

/-- Definitional unfolding of `ZMod.IsCosetLeader`. -/
lemma isCosetLeader_def (n l : ℕ) (γ : ZMod n) :
    IsCosetLeader n l γ ↔ ∀ x ∈ cyclotomicCoset n l γ, γ.val ≤ x.val := Iff.rfl

/-- Unfolding `ZMod.IsCosetLeader` for simplification. -/
@[simp, grind =]
theorem isCosetLeader_iff {n l : ℕ} {γ : ZMod n} :
    IsCosetLeader n l γ ↔ ∀ x ∈ cyclotomicCoset n l γ, γ.val ≤ x.val := Iff.rfl

/-- Decidability of `ZMod.IsCosetLeader`. -/
instance instDecidableIsCosetLeader (n l : ℕ) (γ : ZMod n) :
    Decidable (IsCosetLeader n l γ) :=
  decidable_of_iff' _ isCosetLeader_iff

/-- The **coset leader** of the `l`-cyclotomic coset of `γ` modulo `n` (`n ≠ 0`), defined
computably as the residue in `cyclotomicCoset n l γ` with minimal `.val`. -/
@[expose] def cosetLeader (n l : ℕ) [NeZero n] (γ : ZMod n) : ZMod n :=
  (((cyclotomicCoset n l γ).image ZMod.val).min'
    ((cyclotomicCoset_nonempty n l γ).image ZMod.val) : ZMod n)

/-- Definitional unfolding of `ZMod.cosetLeader`. -/
lemma cosetLeader_def (n l : ℕ) [NeZero n] (γ : ZMod n) :
    cosetLeader n l γ =
      (((cyclotomicCoset n l γ).image ZMod.val).min'
        ((cyclotomicCoset_nonempty n l γ).image ZMod.val) : ZMod n) := rfl

/-- The canonical integer representative of `cosetLeader n l γ` is the minimum of `.val` on
`cyclotomicCoset n l γ`. -/
theorem val_cosetLeader (n l : ℕ) [NeZero n] (γ : ZMod n) :
    (cosetLeader n l γ).val =
      ((cyclotomicCoset n l γ).image ZMod.val).min'
        ((cyclotomicCoset_nonempty n l γ).image ZMod.val) := by
  rw [cosetLeader_def]
  have hmem := Finset.min'_mem ((cyclotomicCoset n l γ).image ZMod.val)
    ((cyclotomicCoset_nonempty n l γ).image ZMod.val)
  rcases Finset.mem_image.mp hmem with ⟨x, _, hx⟩
  exact val_natCast_of_lt (hx ▸ x.val_lt)

/-- `cosetLeader n l γ` belongs to `cyclotomicCoset n l γ`. -/
theorem cosetLeader_mem_cyclotomicCoset (n l : ℕ) [NeZero n] (γ : ZMod n) :
    cosetLeader n l γ ∈ cyclotomicCoset n l γ := by
  have hmem := Finset.min'_mem ((cyclotomicCoset n l γ).image ZMod.val)
    ((cyclotomicCoset_nonempty n l γ).image ZMod.val)
  rcases Finset.mem_image.mp hmem with ⟨x, hx, hval⟩
  have hcast : cosetLeader n l γ = x := by
    apply val_injective
    rw [val_cosetLeader, ← hval]
  exact hcast ▸ hx

/-- Every element of `cyclotomicCoset n l γ` has `.val` at least `(cosetLeader n l γ).val`. -/
theorem val_cosetLeader_le {n l : ℕ} [NeZero n] {γ x : ZMod n}
    (hx : x ∈ cyclotomicCoset n l γ) : (cosetLeader n l γ).val ≤ x.val := by
  rw [val_cosetLeader]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem ZMod.val hx)

/-- When `l.Coprime n`, `cosetLeader n l γ` satisfies `IsCosetLeader n l`. -/
theorem isCosetLeader_cosetLeader {n l : ℕ} [NeZero n] (hcop : l.Coprime n) (γ : ZMod n) :
    IsCosetLeader n l (cosetLeader n l γ) := by
  intro x hx
  rw [cyclotomicCoset_eq_of_mem hcop (cosetLeader_mem_cyclotomicCoset n l γ)] at hx
  exact val_cosetLeader_le hx

/-- If `γ` is a coset leader of `cyclotomicCoset n l γ`, then `γ = cosetLeader n l γ`. -/
theorem IsCosetLeader.eq_cosetLeader {n l : ℕ} [NeZero n] {γ : ZMod n}
    (hγ : IsCosetLeader n l γ) : γ = cosetLeader n l γ := by
  apply val_injective
  exact le_antisymm (hγ _ (cosetLeader_mem_cyclotomicCoset n l γ))
    (val_cosetLeader_le (self_mem_cyclotomicCoset n l γ))

/-- When `l.Coprime n`, `γ` is a coset leader iff `γ = cosetLeader n l γ`. -/
theorem isCosetLeader_iff_eq_cosetLeader {n l : ℕ} [NeZero n] (hcop : l.Coprime n)
    {γ : ZMod n} : IsCosetLeader n l γ ↔ γ = cosetLeader n l γ :=
  ⟨IsCosetLeader.eq_cosetLeader, fun h ↦ h ▸ isCosetLeader_cosetLeader hcop γ⟩

/-- When `l.Coprime n`, all elements of `cyclotomicCoset n l γ` share the same coset leader. -/
theorem cosetLeader_eq_of_mem {n l : ℕ} [NeZero n] (hcop : l.Coprime n) {γ x : ZMod n}
    (hx : x ∈ cyclotomicCoset n l γ) : cosetLeader n l x = cosetLeader n l γ := by
  have heq : cyclotomicCoset n l x = cyclotomicCoset n l γ := cyclotomicCoset_eq_of_mem hcop hx
  apply val_injective
  simp only [val_cosetLeader, heq]

/-- `cosetLeader n l` is idempotent when `l.Coprime n`. -/
theorem cosetLeader_cosetLeader {n l : ℕ} [NeZero n] (hcop : l.Coprime n) (γ : ZMod n) :
    cosetLeader n l (cosetLeader n l γ) = cosetLeader n l γ :=
  cosetLeader_eq_of_mem hcop (cosetLeader_mem_cyclotomicCoset n l γ)

/-- The coset leader of `0` is `0`. -/
@[simp, grind =]
theorem cosetLeader_zero (n l : ℕ) [NeZero n] : cosetLeader n l 0 = 0 := by
  apply val_injective
  simp [val_cosetLeader]

/-- When `l.Coprime n`, `cyclotomicCoset n l ((l : ZMod n) * γ) = cyclotomicCoset n l γ`. -/
theorem cyclotomicCoset_natCast_mul_self {n l : ℕ} [NeZero n] (hcop : l.Coprime n) (γ : ZMod n) :
    cyclotomicCoset n l ((l : ZMod n) * γ) = cyclotomicCoset n l γ :=
  cyclotomicCoset_eq_of_mem hcop (natCast_mul_mem_cyclotomicCoset (self_mem_cyclotomicCoset n l γ))

private lemma card_cyclotomicCoset_le_of_mul_pow_eq {n l d : ℕ} [NeZero n] (hd : 0 < d)
    (γ : ZMod n) (hper : γ * (l : ZMod n) ^ d = γ) :
    #(cyclotomicCoset n l γ) ≤ d := by
  have hpow_per : ∀ t : ℕ, γ * (l : ZMod n) ^ t = γ * (l : ZMod n) ^ (t % d) := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      by_cases ht : t < d
      · rw [Nat.mod_eq_of_lt ht]
      · have hle : d ≤ t := not_lt.mp ht
        have hstep : γ * (l : ZMod n) ^ t = γ * (l : ZMod n) ^ (t - d) := by
          calc γ * (l : ZMod n) ^ t
              = γ * (l : ZMod n) ^ (d + (t - d)) := by rw [Nat.add_sub_cancel' hle]
            _ = (γ * (l : ZMod n) ^ d) * (l : ZMod n) ^ (t - d) := by rw [pow_add, mul_assoc]
            _ = γ * (l : ZMod n) ^ (t - d) := by rw [hper]
        have hlt_t : t - d < t := Nat.sub_lt (lt_of_lt_of_le hd hle) hd
        have hmod_eq : (t - d) % d = t % d := by
          conv_rhs => rw [← Nat.sub_add_cancel hle, Nat.add_mod_right]
        rw [hstep, ih (t - d) hlt_t, hmod_eq]
  have hsub : cyclotomicCoset n l γ ⊆
      (Finset.range d).image (fun k ↦ γ * (l : ZMod n) ^ k) := by
    intro x hx
    rcases mem_cyclotomicCoset.mp hx with ⟨t, rfl⟩
    exact Finset.mem_image.mpr
      ⟨t % d, Finset.mem_range.mpr (Nat.mod_lt t hd), (hpow_per t).symm⟩
  calc #(cyclotomicCoset n l γ)
      ≤ #((Finset.range d).image (fun k ↦ γ * (l : ZMod n) ^ k)) := Finset.card_le_card hsub
    _ ≤ #(Finset.range d) := Finset.card_image_le
    _ = d := Finset.card_range d

private lemma mul_pow_sub_eq_of_eq {n l a b : ℕ} (hcop : l.Coprime n) (γ : ZMod n) (hle : a ≤ b)
    (hab : γ * (l : ZMod n) ^ a = γ * (l : ZMod n) ^ b) :
    γ * (l : ZMod n) ^ (b - a) = γ := by
  have hu : IsUnit ((l : ZMod n) ^ a) := ((isUnit_iff_coprime l n).mpr hcop).pow a
  apply hu.mul_left_injective
  dsimp only
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
  exact hab.symm

/-- When `l.Coprime n`, `cyclotomicCoset n l γ` is the image of
`{0, ..., #(cyclotomicCoset n l γ) - 1}` under `k ↦ γ * (l : ZMod n) ^ k`. -/
theorem cyclotomicCoset_eq_image_range_card {n l : ℕ} [NeZero n] (hcop : l.Coprime n)
    (γ : ZMod n) :
    cyclotomicCoset n l γ =
      (Finset.range #(cyclotomicCoset n l γ)).image (fun k ↦ γ * (l : ZMod n) ^ k) := by
  set m := #(cyclotomicCoset n l γ)
  have hinj : Set.InjOn (fun k : ℕ ↦ γ * (l : ZMod n) ^ k) ↑(Finset.range m) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_range] at ha hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hper := mul_pow_sub_eq_of_eq hcop γ hlt.le hab
      have hle := card_cyclotomicCoset_le_of_mul_pow_eq (Nat.sub_pos_of_lt hlt) γ hper
      omega
    · have hper := mul_pow_sub_eq_of_eq hcop γ hlt.le hab.symm
      have hle := card_cyclotomicCoset_le_of_mul_pow_eq (Nat.sub_pos_of_lt hlt) γ hper
      omega
  refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
  · rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    exact mem_cyclotomicCoset.mpr ⟨k, rfl⟩
  · rw [Finset.card_image_of_injOn hinj, Finset.card_range]

/-- When `l.Coprime n`, `γ * (l : ZMod n) ^ #(cyclotomicCoset n l γ) = γ`. -/
theorem mul_pow_card_cyclotomicCoset {n l : ℕ} [NeZero n] (hcop : l.Coprime n) (γ : ZMod n) :
    γ * (l : ZMod n) ^ #(cyclotomicCoset n l γ) = γ := by
  set m := #(cyclotomicCoset n l γ)
  have hmem : γ * (l : ZMod n) ^ m ∈ cyclotomicCoset n l γ := mem_cyclotomicCoset.mpr ⟨m, rfl⟩
  rw [cyclotomicCoset_eq_image_range_card hcop γ, Finset.mem_image] at hmem
  rcases hmem with ⟨k, hk, hkm⟩
  rw [Finset.mem_range] at hk
  by_cases hk0 : k = 0
  · subst hk0; simpa using hkm.symm
  · exfalso
    have hper := mul_pow_sub_eq_of_eq hcop γ hk.le hkm
    have hle := card_cyclotomicCoset_le_of_mul_pow_eq (Nat.sub_pos_of_lt hk) γ hper
    omega

/-- When `l.Coprime n`, `#(cyclotomicCoset n l γ) ≤ orderOf (l : ZMod n)`. -/
theorem card_cyclotomicCoset_le_orderOf {n l : ℕ} [NeZero n] (hcop : l.Coprime n) (γ : ZMod n) :
    #(cyclotomicCoset n l γ) ≤ orderOf (l : ZMod n) := by
  have hord : 0 < orderOf (l : ZMod n) := by
    rw [← ZMod.coe_unitOfCoprime l hcop, orderOf_units]
    exact (isOfFinOrder_of_finite (ZMod.unitOfCoprime l hcop)).orderOf_pos
  exact Nat.le_of_dvd hord (card_cyclotomicCoset_dvd_orderOf hcop γ)

end CosetLeader

section GeneralExtensionMinpoly

private lemma isIntegral_pow_val_of_isPrimitiveRoot {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n) (γ : ZMod n) :
    IsIntegral F (β ^ γ.val) :=
  ⟨X ^ n - 1, monic_X_pow_sub_C 1 (NeZero.ne n), by
    rw [eval₂_sub, eval₂_X_pow, eval₂_one, ← pow_mul, mul_comm γ.val n, pow_mul,
      hβ.pow_eq_one, one_pow, sub_self]⟩

private lemma isPrimitiveRoot_of_algHom_injective {F K E : Type*} [Field F] [Field K] [Field E]
    [Algebra F K] [Algebra F E] (f : K →ₐ[F] E) {x : K} {n : ℕ}
    (hx : IsPrimitiveRoot (f x) n) : IsPrimitiveRoot x n :=
  ⟨f.injective (by simp [hx.pow_eq_one]),
    fun l hl ↦ hx.dvd_of_pow_eq_one l (by simpa using congrArg f hl)⟩

/-- **Minimal polynomial factorization over a cyclotomic coset (general extension)**:
for a finite field `F`, an arbitrary field extension `E/F`, and a primitive `n`-th root of unity
`β : E`, `(minpoly F (β ^ γ.val)).map (algebraMap F E)` equals
`∏ i ∈ cyclotomicCoset n (Fintype.card F) γ, (X - C (β ^ i.val))`. -/
theorem map_minpoly_pow_val_eq_prod_of_isPrimitiveRoot (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] {n : ℕ} [NeZero n] {β : E}
    (hβ : IsPrimitiveRoot β n) (γ : ZMod n) :
    (minpoly F (β ^ γ.val)).map (algebraMap F E) =
      ∏ i ∈ cyclotomicCoset n (Fintype.card F) γ, (X - C (β ^ i.val)) := by
  let K := IntermediateField.adjoin F ({β} : Set E)
  have hint : IsIntegral F β :=
    ⟨X ^ n - 1, monic_X_pow_sub_C 1 (NeZero.ne n), by simp [hβ.pow_eq_one]⟩
  have hfin : FiniteDimensional F K := IntermediateField.adjoin.finiteDimensional hint
  have halg : Algebra.IsAlgebraic F K := Algebra.IsAlgebraic.of_finite F K
  let βK : K := ⟨β, IntermediateField.subset_adjoin F ({β} : Set E) rfl⟩
  have hβK : IsPrimitiveRoot βK n :=
    isPrimitiveRoot_of_algHom_injective (IntermediateField.val K) (by simpa [βK] using hβ)
  have hmin : minpoly F (βK ^ γ.val) = minpoly F (β ^ γ.val) := by
    have h1 := minpoly.algHom_eq (IntermediateField.val K) (IntermediateField.val K).injective
      (βK ^ γ.val)
    simpa [βK] using h1.symm
  have hmap := map_minpoly_pow_val_eq_prod_cyclotomicCoset F hβK γ
  have hKmap := congrArg (Polynomial.map (K.val : K →+* E)) hmap
  have hcomp : (K.val : K →+* E).comp (algebraMap F K) = algebraMap F E :=
    RingHom.ext fun x ↦ K.val.commutes x
  rw [Polynomial.map_map, hcomp, hmin] at hKmap
  rw [hKmap, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [βK]

/-- **Minimal polynomial degree equals cyclotomic coset cardinality (general extension)**:
`(minpoly F (β ^ γ.val)).natDegree = #(cyclotomicCoset n (Fintype.card F) γ)`. -/
theorem natDegree_minpoly_pow_val_eq_card_of_isPrimitiveRoot (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] {n : ℕ} [NeZero n] {β : E}
    (hβ : IsPrimitiveRoot β n) (γ : ZMod n) :
    (minpoly F (β ^ γ.val)).natDegree = #(cyclotomicCoset n (Fintype.card F) γ) := by
  rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap F E).injective,
    map_minpoly_pow_val_eq_prod_of_isPrimitiveRoot F hβ γ,
    Polynomial.natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]

/-- Two powers `β ^ γ₁.val` and `β ^ γ₂.val` of a primitive `n`-th root of unity over a finite
field `F` have the same minimal polynomial over `F` iff
`γ₁ ∈ cyclotomicCoset n (Fintype.card F) γ₂`. -/
theorem minpoly_pow_val_eq_iff_of_isPrimitiveRoot (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] {n : ℕ} [NeZero n] {β : E}
    (hβ : IsPrimitiveRoot β n) {γ₁ γ₂ : ZMod n} :
    minpoly F (β ^ γ₁.val) = minpoly F (β ^ γ₂.val) ↔
      γ₁ ∈ cyclotomicCoset n (Fintype.card F) γ₂ := by
  have hmem : β ^ γ₁.val ∈
      ((minpoly F (β ^ γ₂.val)).map (algebraMap F E)).roots ↔
      γ₁ ∈ cyclotomicCoset n (Fintype.card F) γ₂ := by
    rw [map_minpoly_pow_val_eq_prod_of_isPrimitiveRoot F hβ γ₂]
    have hne : (∏ i ∈ cyclotomicCoset n (Fintype.card F) γ₂, (X - C (β ^ i.val))) ≠ 0 :=
      (monic_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)).ne_zero
    rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff]
    refine ⟨fun ⟨i, hi, hev⟩ ↦ ?_, fun h ↦ ⟨γ₁, h, by simp⟩⟩
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hev
    exact pow_val_injective hβ hev ▸ hi
  constructor
  · intro heq
    have hroot : β ^ γ₁.val ∈ ((minpoly F (β ^ γ₂.val)).map (algebraMap F E)).roots := by
      have hint₂ := isIntegral_pow_val_of_isPrimitiveRoot (F := F) hβ γ₂
      have hne : ((minpoly F (β ^ γ₂.val)).map (algebraMap F E)) ≠ 0 :=
        Polynomial.map_ne_zero (minpoly.ne_zero hint₂)
      rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_map, ← aeval_def,
        ← heq, minpoly.aeval]
    exact hmem.mp hroot
  · intro h
    have hint₂ := isIntegral_pow_val_of_isPrimitiveRoot (F := F) hβ γ₂
    have haev : aeval (β ^ γ₁.val) (minpoly F (β ^ γ₂.val)) = 0 := by
      rw [aeval_def, ← Polynomial.eval_map]
      have hr := hmem.mpr h
      rw [Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hint₂)),
        Polynomial.IsRoot.def] at hr
      exact hr
    exact (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint₂) haev
      (minpoly.monic hint₂)).symm

/-- `minpoly F (β ^ γ.val)` is irreducible over `F`. -/
theorem irreducible_minpoly_pow_val_of_isPrimitiveRoot (F : Type*) [Field F]
    {E : Type*} [Field E] [Algebra F E] {n : ℕ} [NeZero n] {β : E}
    (hβ : IsPrimitiveRoot β n) (γ : ZMod n) :
    Irreducible (minpoly F (β ^ γ.val)) :=
  minpoly.irreducible (isIntegral_pow_val_of_isPrimitiveRoot hβ γ)

/-- `minpoly F (β ^ γ.val)` divides `X ^ n - 1` over `F`. -/
theorem minpoly_pow_val_dvd_X_pow_sub_one (F : Type*) [Field F]
    {E : Type*} [Field E] [Algebra F E] {n : ℕ} {β : E}
    (hβ : IsPrimitiveRoot β n) (γ : ZMod n) :
    minpoly F (β ^ γ.val) ∣ (X ^ n - 1 : F[X]) :=
  minpoly.dvd F (β ^ γ.val) (by
    rw [map_sub, map_pow, aeval_X, map_one, ← pow_mul, mul_comm γ.val n, pow_mul,
      hβ.pow_eq_one, one_pow, sub_self])

end GeneralExtensionMinpoly

section AKS

private lemma aks_orderOf_pos {q n : ℕ} (hcop : q.Coprime n) : 0 < orderOf (q : ZMod n) := by
  rw [← ZMod.coe_unitOfCoprime q hcop, orderOf_units]
  exact (isOfFinOrder_of_finite (ZMod.unitOfCoprime q hcop)).orderOf_pos

private lemma aks_s_lt_n {q n s : ℕ} [NeZero n] (hq : 2 ≤ q) (hcop : q.Coprime n)
    (hm_low : q ^ (orderOf (q : ZMod n) / 2) < n)
    (hm_high : n ≤ q ^ orderOf (q : ZMod n) - 1)
    (hs_upper : s * (q ^ orderOf (q : ZMod n) - 1) ≤ n * q ^ (orderOf (q : ZMod n) / 2)) :
    s < n := by
  set m := orderOf (q : ZMod n)
  have hm_ge1 : 1 ≤ m := aks_orderOf_pos hcop
  have hn_pos : 0 < n := NeZero.pos n
  by_cases hm1 : m = 1
  · have hm0 : m / 2 = 0 := by omega
    rw [hm1, pow_one] at hm_high
    rw [hm0, pow_zero, mul_one] at hs_upper
    rw [hm1, pow_one] at hs_upper
    have hn2 : 2 ≤ n := by rw [hm0, pow_zero] at hm_low; omega
    have hs1 : s ≤ 1 := by
      by_contra hs2
      have hmul : 2 * (q - 1) ≤ s * (q - 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    omega
  · have hdiv_lt : m / 2 < m := Nat.div_lt_self hm_ge1 (by decide)
    have hq_half_le : q ^ (m / 2) ≤ q ^ (m - 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_sub_one_of_lt hdiv_lt)
    have hqm1_pos : 1 ≤ q ^ (m - 1) := Nat.one_le_pow _ q (by omega)
    have hpow_succ : q ^ m = q ^ (m - 1) * q := by
      conv_lhs => rw [← Nat.sub_add_cancel hm_ge1, pow_succ]
    have h2q : 2 * q ^ (m - 1) ≤ q ^ m := by
      rw [hpow_succ, mul_comm 2]; exact Nat.mul_le_mul_left _ hq
    have hlt_qm : q ^ (m / 2) < q ^ m - 1 := by omega
    have h1 : s * (q ^ m - 1) < n * (q ^ m - 1) :=
      lt_of_le_of_lt hs_upper (Nat.mul_lt_mul_of_pos_left hlt_qm hn_pos)
    exact Nat.lt_of_mul_lt_mul_right h1

private lemma aks_no_small_congr {q n s r j : ℕ} [NeZero n]
    (hq : 2 ≤ q) (hcop : q.Coprime n)
    (hm_low : q ^ (orderOf (q : ZMod n) / 2) < n)
    (hm_high : n ≤ q ^ orderOf (q : ZMod n) - 1)
    (hs_pos : 1 ≤ s)
    (hs_upper : s * (q ^ orderOf (q : ZMod n) - 1) ≤ n * q ^ (orderOf (q : ZMod n) / 2))
    (hr_pos : 1 ≤ r) (hr_le : r ≤ s) (hcond : r = s ∨ ¬ q ∣ s)
    (hj_pos : 1 ≤ j) (hj_lt : j < orderOf (q : ZMod n))
    (hcongr : (s : ZMod n) * (q : ZMod n) ^ j = (r : ZMod n)) : False := by
  set m := orderOf (q : ZMod n)
  have hqm_pos : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
  have hm_ge1 : 1 ≤ m := aks_orderOf_pos hcop
  have hn_pos : 0 < n := NeZero.pos n
  have hs_half_lt_n : s * (q ^ (m / 2) - 1) < n := by
    by_cases hm1 : m = 1
    · omega
    · have hhalf1 : 1 ≤ m / 2 := by omega
      have hq1 : q ^ 1 ≤ q ^ (m / 2) := Nat.pow_le_pow_right (by omega) hhalf1
      rw [pow_one] at hq1
      have hqhalf_pos : 2 ≤ q ^ (m / 2) := le_trans hq hq1
      have h1 : s * (q ^ (m / 2) - 1) * (q ^ m - 1) ≤
          n * (q ^ (m / 2) * (q ^ (m / 2) - 1)) := by
        calc s * (q ^ (m / 2) - 1) * (q ^ m - 1)
            = s * (q ^ m - 1) * (q ^ (m / 2) - 1) := by ring
          _ ≤ (n * q ^ (m / 2)) * (q ^ (m / 2) - 1) := Nat.mul_le_mul_right _ hs_upper
          _ = n * (q ^ (m / 2) * (q ^ (m / 2) - 1)) := by ring
      have h2 : q ^ (m / 2) * (q ^ (m / 2) - 1) = q ^ (2 * (m / 2)) - q ^ (m / 2) := by
        rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, two_mul]
      have h3 : q ^ (2 * (m / 2)) ≤ q ^ m := Nat.pow_le_pow_right (by omega) (by omega)
      have h4 : q ^ (m / 2) * (q ^ (m / 2) - 1) < q ^ m - 1 := by omega
      have h5 : s * (q ^ (m / 2) - 1) * (q ^ m - 1) < n * (q ^ m - 1) :=
        lt_of_le_of_lt h1 (Nat.mul_lt_mul_of_pos_left h4 hn_pos)
      exact Nat.lt_of_mul_lt_mul_right h5
  have hs_half_le_n_of_ndiv : ¬ q ∣ s → s * q ^ (m / 2) ≤ n := by
    intro hndiv
    by_contra hgt
    have hge : n + 1 ≤ s * q ^ (m / 2) := by omega
    have hmul1 : (n + 1) * (q ^ m - 1) ≤ s * q ^ (m / 2) * (q ^ m - 1) :=
      Nat.mul_le_mul_right _ hge
    have hmul2 : s * q ^ (m / 2) * (q ^ m - 1) ≤ n * q ^ (2 * (m / 2)) := by
      calc s * q ^ (m / 2) * (q ^ m - 1)
          = (s * (q ^ m - 1)) * q ^ (m / 2) := by ring
        _ ≤ (n * q ^ (m / 2)) * q ^ (m / 2) := Nat.mul_le_mul_right _ hs_upper
        _ = n * q ^ (2 * (m / 2)) := by rw [mul_assoc, ← pow_add, two_mul]
    have hmul3 : n * q ^ (2 * (m / 2)) ≤ n * q ^ m :=
      Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by omega) (by omega))
    have hchain : (n + 1) * (q ^ m - 1) ≤ n * q ^ m :=
      le_trans hmul1 (le_trans hmul2 hmul3)
    have h_eq_n : n = q ^ m - 1 := by
      have hexp : n * (q ^ m - 1) + (q ^ m - 1) ≤ n * (q ^ m - 1) + n := by
        calc n * (q ^ m - 1) + (q ^ m - 1)
            = (n + 1) * (q ^ m - 1) := by ring
          _ ≤ n * q ^ m := hchain
          _ = n * (q ^ m - 1 + 1) := by rw [Nat.sub_add_cancel hqm_pos]
          _ = n * (q ^ m - 1) + n := by ring
      omega
    have hqm_eq : q ^ m = n + 1 := by omega
    have hmul1' : (n + 1) * n ≤ s * q ^ (m / 2) * n := by
      simpa only [← h_eq_n] using hmul1
    have hmul2' : s * q ^ (m / 2) * n ≤ n * q ^ (2 * (m / 2)) := by
      simpa only [← h_eq_n] using hmul2
    have hleft : n * q ^ m = (n + 1) * n := by rw [hqm_eq, mul_comm]
    have heq_pow : n * q ^ (2 * (m / 2)) = n * q ^ m :=
      le_antisymm hmul3 (by rw [hleft]; exact le_trans hmul1' hmul2')
    have hm_even : 2 * (m / 2) = m :=
      Nat.pow_right_injective hq (Nat.eq_of_mul_eq_mul_left hn_pos heq_pow)
    have hsq_n : s * q ^ (m / 2) * n = n * q ^ m :=
      le_antisymm (le_trans hmul2' hmul3) (by rw [hleft]; exact hmul1')
    have hsq_eq : s * q ^ (m / 2) = q ^ m := by
      have : s * q ^ (m / 2) * n = q ^ m * n := by rw [hsq_n, mul_comm]
      exact Nat.eq_of_mul_eq_mul_right hn_pos this
    have hhalf_ge1 : 1 ≤ m / 2 := by
      by_contra h0
      omega
    have hqm_split : q ^ m = q ^ (m / 2) * q ^ (m / 2) := by
      conv_lhs => rw [← hm_even, two_mul, pow_add]
    rw [hqm_split] at hsq_eq
    have hs_val : s = q ^ (m / 2) :=
      Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))) hsq_eq
    exact hndiv ⟨q ^ (m / 2 - 1), by
      rw [hs_val]
      conv_lhs => rw [← Nat.sub_add_cancel hhalf_ge1, pow_succ']⟩
  by_cases hj_half : j ≤ m / 2
  · have hq_le : q ^ j ≤ q ^ (m / 2) := Nat.pow_le_pow_right (by omega) hj_half
    have h1_le_qj : 1 ≤ q ^ j := Nat.one_le_pow j q (by omega)
    have h2_le_qj : 2 ≤ q ^ j := by
      have : q ^ 1 ≤ q ^ j := Nat.pow_le_pow_right (by omega) hj_pos
      rw [pow_one] at this; exact le_trans hq this
    rcases eq_or_lt_of_le hr_le with hrs | hr_lt
    · have hdvd : n ∣ s * (q ^ j - 1) := by
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast [h1_le_qj]
        rw [mul_sub, mul_one, hcongr, hrs, sub_self]
      have hpos : 0 < s * (q ^ j - 1) := Nat.mul_pos hs_pos (by omega)
      have hlt : s * (q ^ j - 1) < n :=
        lt_of_le_of_lt (Nat.mul_le_mul_left s (Nat.sub_le_sub_right hq_le 1)) hs_half_lt_n
      exact absurd (Nat.le_of_dvd hpos hdvd) (not_le.mpr hlt)
    · have hndiv : ¬ q ∣ s := hcond.resolve_left (ne_of_lt hr_lt)
      have hsq_le : s * q ^ j ≤ n :=
        le_trans (Nat.mul_le_mul_left s hq_le) (hs_half_le_n_of_ndiv hndiv)
      have hr_lt_sq : r < s * q ^ j := by nlinarith
      have hdvd : n ∣ s * q ^ j - r := by
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast [hr_lt_sq.le]
        rw [hcongr, sub_self]
      have hpos : 0 < s * q ^ j - r := by omega
      have hlt : s * q ^ j - r < n := by omega
      exact absurd (Nat.le_of_dvd hpos hdvd) (not_le.mpr hlt)
  · set k := m - j
    have hk_pos : 1 ≤ k := by omega
    have hk_le : k ≤ m / 2 := by omega
    have hqm_one : (q : ZMod n) ^ m = 1 := pow_orderOf_eq_one (q : ZMod n)
    have hcongr' : (r : ZMod n) * (q : ZMod n) ^ k = (s : ZMod n) := by
      calc (r : ZMod n) * (q : ZMod n) ^ k
          = (s : ZMod n) * (q : ZMod n) ^ j * (q : ZMod n) ^ k := by rw [hcongr]
        _ = (s : ZMod n) * (q : ZMod n) ^ m := by
          rw [mul_assoc, ← pow_add, show j + k = m by omega]
        _ = (s : ZMod n) := by rw [hqm_one, mul_one]
    have hq_le : q ^ k ≤ q ^ (m / 2) := Nat.pow_le_pow_right (by omega) hk_le
    have h2_le_qk : 2 ≤ q ^ k := by
      have : q ^ 1 ≤ q ^ k := Nat.pow_le_pow_right (by omega) hk_pos
      rw [pow_one] at this; exact le_trans hq this
    rcases eq_or_lt_of_le hr_le with hrs | hr_lt
    · have hdvd : n ∣ r * (q ^ k - 1) := by
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast [Nat.one_le_pow k q (by omega)]
        rw [mul_sub, mul_one, hcongr', hrs, sub_self]
      have hpos : 0 < r * (q ^ k - 1) := Nat.mul_pos hr_pos (by omega)
      have hlt : r * (q ^ k - 1) < n := by
        rw [hrs]
        exact lt_of_le_of_lt (Nat.mul_le_mul_left s (Nat.sub_le_sub_right hq_le 1)) hs_half_lt_n
      exact absurd (Nat.le_of_dvd hpos hdvd) (not_le.mpr hlt)
    · have hndiv : ¬ q ∣ s := hcond.resolve_left (ne_of_lt hr_lt)
      have hpow_k : q ^ k = q * q ^ (k - 1) := by
        nth_rw 1 [← Nat.sub_add_cancel hk_pos, pow_succ']
      have hne_rq : r * q ^ k ≠ s := fun heq ↦ hndiv ⟨r * q ^ (k - 1), by
        rw [← heq, hpow_k]; ring⟩
      have hrq_le : r * q ^ k ≤ n :=
        le_trans (Nat.mul_le_mul hr_le hq_le) (hs_half_le_n_of_ndiv hndiv)
      rcases lt_or_gt_of_ne hne_rq with hlt | hgt
      · have hdvd : n ∣ s - r * q ^ k := by
          rw [← ZMod.natCast_eq_zero_iff]
          push_cast [hlt.le]
          rw [hcongr', sub_self]
        have hpos : 0 < s - r * q ^ k := by omega
        have hlt_n : s - r * q ^ k < n := by
          have hs_lt := aks_s_lt_n hq hcop hm_low hm_high hs_upper
          omega
        exact absurd (Nat.le_of_dvd hpos hdvd) (not_le.mpr hlt_n)
      · have hdvd : n ∣ r * q ^ k - s := by
          rw [← ZMod.natCast_eq_zero_iff]
          push_cast [hgt.le]
          rw [hcongr', sub_self]
        have hpos : 0 < r * q ^ k - s := by omega
        have hlt_n : r * q ^ k - s < n := by omega
        exact absurd (Nat.le_of_dvd hpos hdvd) (not_le.mpr hlt_n)

/-- **Aly–Klappenecker–Sarvepalli coset-size theorem**: when `q ≥ 2`, `q.Coprime n`,
`q ^ (m / 2) < n ≤ q ^ m - 1` (`m = orderOf (q : ZMod n)`), and `1 ≤ s`,
`s * (q ^ m - 1) ≤ n * q ^ (m / 2)`, the `q`-cyclotomic coset of `(s : ZMod n)` has exact
cardinality `m`. -/
theorem card_cyclotomicCoset_eq_orderOf_of_aks {q n s : ℕ} [NeZero n]
    (hq : 2 ≤ q) (hcop : q.Coprime n)
    (hm_low : q ^ (orderOf (q : ZMod n) / 2) < n)
    (hm_high : n ≤ q ^ orderOf (q : ZMod n) - 1)
    (hs_pos : 1 ≤ s)
    (hs_upper : s * (q ^ orderOf (q : ZMod n) - 1) ≤ n * q ^ (orderOf (q : ZMod n) / 2)) :
    #(cyclotomicCoset n q (s : ZMod n)) = orderOf (q : ZMod n) := by
  rw [cyclotomicCoset_eq_image_range_orderOf hcop (s : ZMod n)]
  have hinj : Set.InjOn (fun k : ℕ ↦ (s : ZMod n) * (q : ZMod n) ^ k)
      ↑(Finset.range (orderOf (q : ZMod n))) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_range] at ha hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hcongr := mul_pow_sub_eq_of_eq hcop (s : ZMod n) hlt.le hab
      exact aks_no_small_congr hq hcop hm_low hm_high hs_pos hs_upper hs_pos le_rfl
        (Or.inl rfl) (by omega) (by omega) hcongr
    · have hcongr := mul_pow_sub_eq_of_eq hcop (s : ZMod n) hlt.le hab.symm
      exact aks_no_small_congr hq hcop hm_low hm_high hs_pos hs_upper hs_pos le_rfl
        (Or.inl rfl) (by omega) (by omega) hcongr
  rw [Finset.card_image_of_injOn hinj, Finset.card_range]

/-- **Aly–Klappenecker–Sarvepalli coset-leader theorem**: under the hypotheses of
`card_cyclotomicCoset_eq_orderOf_of_aks`, every `s` in the range with `¬ q ∣ s` is a coset
leader modulo `n`. -/
theorem isCosetLeader_of_aks {q n s : ℕ} [NeZero n]
    (hq : 2 ≤ q) (hcop : q.Coprime n)
    (hm_low : q ^ (orderOf (q : ZMod n) / 2) < n)
    (hm_high : n ≤ q ^ orderOf (q : ZMod n) - 1)
    (hs_pos : 1 ≤ s)
    (hs_upper : s * (q ^ orderOf (q : ZMod n) - 1) ≤ n * q ^ (orderOf (q : ZMod n) / 2))
    (hndiv : ¬ q ∣ s) :
    IsCosetLeader n q (s : ZMod n) := by
  have hs_lt_n : s < n := aks_s_lt_n hq hcop hm_low hm_high hs_upper
  rw [isCosetLeader_iff]
  intro x hx
  rw [cyclotomicCoset_eq_image_range_orderOf hcop (s : ZMod n), Finset.mem_image] at hx
  rcases hx with ⟨j, hj, rfl⟩
  rw [Finset.mem_range] at hj
  rw [ZMod.val_natCast_of_lt hs_lt_n]
  by_cases hj0 : j = 0
  · subst hj0; simp [ZMod.val_natCast_of_lt hs_lt_n]
  · by_contra hlt
    push Not at hlt
    set r := ((s : ZMod n) * (q : ZMod n) ^ j).val
    have hr_ne0 : r ≠ 0 := by
      intro hr0
      have hz : (s : ZMod n) * (q : ZMod n) ^ j = 0 := by
        apply val_injective; simpa [r] using hr0
      have hu : IsUnit ((q : ZMod n) ^ j) := ((isUnit_iff_coprime q n).mpr hcop).pow j
      have hs0 : (s : ZMod n) = 0 := hu.mul_left_injective (by simpa using hz)
      have hs_val0 : (s : ZMod n).val = 0 := by rw [hs0, val_zero]
      rw [ZMod.val_natCast_of_lt hs_lt_n] at hs_val0
      omega
    have hcongr : (s : ZMod n) * (q : ZMod n) ^ j = (r : ZMod n) := (ZMod.natCast_zmod_val _).symm
    exact aks_no_small_congr hq hcop hm_low hm_high hs_pos hs_upper
      (Nat.pos_of_ne_zero hr_ne0) hlt.le (Or.inr hndiv) (Nat.pos_of_ne_zero hj0) hj hcongr

/-- `Nat.div` convenience form of `ZMod.card_cyclotomicCoset_eq_orderOf_of_aks`. -/
theorem card_cyclotomicCoset_eq_orderOf_of_aks_div {q n s : ℕ} [NeZero n]
    (hq : 2 ≤ q) (hcop : q.Coprime n)
    (hm_low : q ^ (orderOf (q : ZMod n) / 2) < n)
    (hm_high : n ≤ q ^ orderOf (q : ZMod n) - 1)
    (hs_pos : 1 ≤ s)
    (hs_upper : s ≤ n * q ^ (orderOf (q : ZMod n) / 2) / (q ^ orderOf (q : ZMod n) - 1)) :
    #(cyclotomicCoset n q (s : ZMod n)) = orderOf (q : ZMod n) := by
  have h1 : 1 ≤ q ^ (orderOf (q : ZMod n) / 2) := Nat.one_le_pow _ _ (by omega)
  have hqm_gt1 : 0 < q ^ orderOf (q : ZMod n) - 1 := by omega
  exact card_cyclotomicCoset_eq_orderOf_of_aks hq hcop hm_low hm_high hs_pos
    ((Nat.le_div_iff_mul_le hqm_gt1).mp hs_upper)

/-- `Nat.div` convenience form of `ZMod.isCosetLeader_of_aks`. -/
theorem isCosetLeader_of_aks_div {q n s : ℕ} [NeZero n]
    (hq : 2 ≤ q) (hcop : q.Coprime n)
    (hm_low : q ^ (orderOf (q : ZMod n) / 2) < n)
    (hm_high : n ≤ q ^ orderOf (q : ZMod n) - 1)
    (hs_pos : 1 ≤ s)
    (hs_upper : s ≤ n * q ^ (orderOf (q : ZMod n) / 2) / (q ^ orderOf (q : ZMod n) - 1))
    (hndiv : ¬ q ∣ s) :
    IsCosetLeader n q (s : ZMod n) := by
  have h1 : 1 ≤ q ^ (orderOf (q : ZMod n) / 2) := Nat.one_le_pow _ _ (by omega)
  have hqm_gt1 : 0 < q ^ orderOf (q : ZMod n) - 1 := by omega
  exact isCosetLeader_of_aks hq hcop hm_low hm_high hs_pos
    ((Nat.le_div_iff_mul_le hqm_gt1).mp hs_upper) hndiv

end AKS

end ZMod

namespace Coding

section BCHDefinitions

/-- When a finite field `F` admits an extension `E` with a primitive `n`-th root of unity
(`n ≠ 0`), `Nat.card F` and `n` are coprime. -/
theorem coprime_natCard_of_isPrimitiveRoot {F E : Type*} [Field F] [Finite F] [Field E]
    [Algebra F E] {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n) :
    (Nat.card F).Coprime n := by
  have : NeZero ((n : ℕ) : E) := hβ.neZero'
  have hneF : (n : F) ≠ 0 := fun h ↦ by
    have hE : ((n : ℕ) : E) = 0 := by
      rw [← map_natCast (algebraMap F E) n, h, map_zero]
    exact NeZero.ne ((n : ℕ) : E) hE
  exact TauCeti.FiniteField.natCard_coprime_of_natCast_ne_zero hneF

private lemma coprime_card_of_isPrimitiveRoot {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n) :
    (Fintype.card F).Coprime n := by
  simpa [Nat.card_eq_fintype_card] using coprime_natCard_of_isPrimitiveRoot (F := F) hβ

/-- The **BCH defining set** `T_{(q, n, δ, b)} = ⋃_{k=0}^{δ-2} C_{q, n}(b + k) ⊆ ZMod n`. -/
@[expose] def bchDefiningSet (q n δ : ℕ) (b : ℤ) : Finset (ZMod n) :=
  ((Finset.range (δ - 1)).image (fun k : ℕ ↦ ((b + k : ℤ) : ZMod n))).biUnion
    (ZMod.cyclotomicCoset n q)

/-- Definitional unfolding of `Coding.bchDefiningSet`. -/
lemma bchDefiningSet_def (q n δ : ℕ) (b : ℤ) :
    bchDefiningSet q n δ b =
      ((Finset.range (δ - 1)).image (fun k : ℕ ↦ ((b + k : ℤ) : ZMod n))).biUnion
        (ZMod.cyclotomicCoset n q) := rfl

/-- Membership characterization for `Coding.bchDefiningSet`. -/
@[simp, grind =]
theorem mem_bchDefiningSet {q n δ : ℕ} {b : ℤ} {x : ZMod n} :
    x ∈ bchDefiningSet q n δ b ↔
      ∃ k < δ - 1, x ∈ ZMod.cyclotomicCoset n q ((b + k : ℤ) : ZMod n) := by
  simp [bchDefiningSet_def]

/-- Every residue `(b + k : ℤ)` for `k < δ - 1` lies in `bchDefiningSet q n δ b` (`n ≠ 0`). -/
theorem mem_bchDefiningSet_of_lt {q n δ : ℕ} [NeZero n] (b : ℤ) {k : ℕ} (hk : k < δ - 1) :
    ((b + k : ℤ) : ZMod n) ∈ bchDefiningSet q n δ b :=
  mem_bchDefiningSet.mpr ⟨k, hk, ZMod.self_mem_cyclotomicCoset n q _⟩

/-- `bchDefiningSet q n δ b` is closed under multiplication by `(q : ZMod n)`. -/
theorem natCast_mul_mem_bchDefiningSet {q n δ : ℕ} [NeZero n] {b : ℤ} {x : ZMod n}
    (hx : x ∈ bchDefiningSet q n δ b) :
    (q : ZMod n) * x ∈ bchDefiningSet q n δ b := by
  rcases mem_bchDefiningSet.mp hx with ⟨k, hk, hxk⟩
  exact mem_bchDefiningSet.mpr ⟨k, hk, ZMod.natCast_mul_mem_cyclotomicCoset hxk⟩

/-- `bchDefiningSet q n δ b` is closed under its own `q`-cyclotomic cosets when `q.Coprime n`. -/
theorem cyclotomicCoset_subset_bchDefiningSet {q n δ : ℕ} [NeZero n] (hcop : q.Coprime n)
    {b : ℤ} {x : ZMod n} (hx : x ∈ bchDefiningSet q n δ b) :
    ZMod.cyclotomicCoset n q x ⊆ bchDefiningSet q n δ b := by
  rcases mem_bchDefiningSet.mp hx with ⟨k, hk, hxk⟩
  intro y hy
  rw [ZMod.cyclotomicCoset_eq_of_mem hcop hxk] at hy
  exact mem_bchDefiningSet.mpr ⟨k, hk, hy⟩

/-- The finite set of coset leaders representing the `q`-cyclotomic cosets in
`bchDefiningSet q n δ b`. -/
@[expose] def bchCosetLeaders (q n δ : ℕ) [NeZero n] (b : ℤ) : Finset (ZMod n) :=
  (bchDefiningSet q n δ b).image (ZMod.cosetLeader n q)

/-- Definitional unfolding of `Coding.bchCosetLeaders`. -/
lemma bchCosetLeaders_def (q n δ : ℕ) [NeZero n] (b : ℤ) :
    bchCosetLeaders q n δ b = (bchDefiningSet q n δ b).image (ZMod.cosetLeader n q) := rfl

/-- When `q.Coprime n`, `bchDefiningSet q n δ b` is the disjoint union of the `q`-cyclotomic cosets
of elements in `bchCosetLeaders q n δ b`. -/
theorem bchDefiningSet_eq_biUnion_bchCosetLeaders {q n δ : ℕ} [NeZero n] (hcop : q.Coprime n)
    (b : ℤ) :
    bchDefiningSet q n δ b = (bchCosetLeaders q n δ b).biUnion (ZMod.cyclotomicCoset n q) := by
  ext x
  rw [Finset.mem_biUnion]
  refine ⟨fun hx ↦ ⟨ZMod.cosetLeader n q x, Finset.mem_image_of_mem _ hx,
    ZMod.cyclotomicCoset_eq_of_mem hcop (ZMod.cosetLeader_mem_cyclotomicCoset n q x) ▸
      ZMod.self_mem_cyclotomicCoset n q x⟩, ?_⟩
  rintro ⟨_, hl, hxl⟩
  rcases Finset.mem_image.mp hl with ⟨y, hy, rfl⟩
  exact cyclotomicCoset_subset_bchDefiningSet hcop hy
    (ZMod.cyclotomicCoset_eq_of_mem hcop (ZMod.cosetLeader_mem_cyclotomicCoset n q y) ▸ hxl)

/-- When `q.Coprime n`, the cosets indexed by `bchCosetLeaders q n δ b` are pairwise disjoint. -/
theorem pairwiseDisjoint_bchCosetLeaders {q n δ : ℕ} [NeZero n] (hcop : q.Coprime n) (b : ℤ) :
    ((bchCosetLeaders q n δ b : Set (ZMod n))).PairwiseDisjoint (ZMod.cyclotomicCoset n q) := by
  intro i hi j hj hij
  rcases (ZMod.cyclotomicCoset_eq_or_disjoint hcop i j) with heq | hdisj
  · exfalso
    rcases Finset.mem_image.mp hi with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hj with ⟨y, _, rfl⟩
    have hxmem : ZMod.cosetLeader n q x ∈ ZMod.cyclotomicCoset n q (ZMod.cosetLeader n q y) :=
      heq ▸ ZMod.self_mem_cyclotomicCoset n q _
    have hy_eq := ZMod.cosetLeader_eq_of_mem hcop hxmem
    rw [ZMod.cosetLeader_cosetLeader hcop, ZMod.cosetLeader_cosetLeader hcop] at hy_eq
    exact hij hy_eq
  · exact hdisj

private lemma cyclotomicCoset_two_pow_mul {n : ℕ} [NeZero n] (hcop : (2 : ℕ).Coprime n)
    (a u : ℕ) :
    ZMod.cyclotomicCoset n 2 ((2 ^ a * u : ℕ) : ZMod n) =
      ZMod.cyclotomicCoset n 2 (u : ZMod n) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', mul_assoc, Nat.cast_mul, ZMod.cyclotomicCoset_natCast_mul_self hcop]
    exact ih

private lemma exists_two_pow_mul_odd_le {k : ℕ} (hk : 1 ≤ k) :
    ∃ a u : ℕ, u % 2 = 1 ∧ 1 ≤ u ∧ u ≤ k ∧ k = 2 ^ a * u := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases heven : k % 2 = 0
    · obtain ⟨a, u, hu_odd, hu_pos, hu_le, hk2⟩ := ih (k / 2) (Nat.div_lt_self hk (by decide))
        (by omega)
      refine ⟨a + 1, u, hu_odd, hu_pos, le_trans hu_le (Nat.div_le_self k 2), ?_⟩
      calc k = 2 * (k / 2) := by omega
        _ = 2 * (2 ^ a * u) := by rw [hk2]
        _ = 2 ^ (a + 1) * u := by rw [pow_succ', mul_assoc]
    · exact ⟨0, k, by omega, hk, le_rfl, by simp⟩

/-- **Binary defining-set size bound at `b = 0`**: when `Nat.Coprime 2 n` (`n ≠ 0`),
`#(bchDefiningSet 2 n δ 0) ≤ 1 + orderOf (2 : ZMod n) * ((δ - 1) / 2)`. -/
theorem card_bchDefiningSet_two_zero_le {n : ℕ} [NeZero n] (hcop : (2 : ℕ).Coprime n) (δ : ℕ) :
    #(bchDefiningSet 2 n δ 0) ≤ 1 + orderOf (2 : ZMod n) * ((δ - 1) / 2) := by
  by_cases hδ : δ ≤ 1
  · have hsub : δ - 1 = 0 := by omega
    simp [bchDefiningSet_def, hsub]
  · let odds : Finset ℕ := (Finset.range ((δ - 1) / 2)).image (fun t ↦ 2 * t + 1)
    have hcov : bchDefiningSet 2 n δ 0 ⊆
        {0} ∪ odds.biUnion (fun u ↦ ZMod.cyclotomicCoset n 2 (u : ZMod n)) := by
      intro x hx
      rcases mem_bchDefiningSet.mp hx with ⟨k, hk, hxk⟩
      simp only [zero_add, Int.cast_natCast] at hxk
      by_cases hk0 : k = 0
      · subst hk0
        rw [Nat.cast_zero, ZMod.cyclotomicCoset_zero] at hxk
        exact Finset.mem_union_left _ hxk
      · obtain ⟨a, u, hu_odd, hu_pos, hu_le, rfl⟩ :=
          exists_two_pow_mul_odd_le (Nat.pos_of_ne_zero hk0)
        rw [cyclotomicCoset_two_pow_mul hcop a u] at hxk
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, ?_, hxk⟩)
        exact Finset.mem_image.mpr ⟨u / 2, Finset.mem_range.mpr (by omega), by omega⟩
    calc #(bchDefiningSet 2 n δ 0)
        ≤ #({(0 : ZMod n)} ∪
            odds.biUnion (fun u ↦ ZMod.cyclotomicCoset n 2 (u : ZMod n))) :=
          Finset.card_le_card hcov
      _ ≤ #({(0 : ZMod n)}) +
            #(odds.biUnion (fun u ↦ ZMod.cyclotomicCoset n 2 (u : ZMod n))) :=
          Finset.card_union_le _ _
      _ ≤ 1 + ∑ _u ∈ odds, orderOf (2 : ZMod n) := by
          refine Nat.add_le_add (by simp) ?_
          exact le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun u _ ↦
            ZMod.card_cyclotomicCoset_le_orderOf hcop (u : ZMod n))
      _ = 1 + #odds * orderOf (2 : ZMod n) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 1 + ((δ - 1) / 2) * orderOf (2 : ZMod n) := by
          gcongr
          calc #odds ≤ #(Finset.range ((δ - 1) / 2)) := Finset.card_image_le
            _ = (δ - 1) / 2 := Finset.card_range _
      _ = 1 + orderOf (2 : ZMod n) * ((δ - 1) / 2) := by rw [mul_comm]

/-- For odd `n` (`n ≠ 0`), `bchDefiningSet 2 n 3 1 = ZMod.cyclotomicCoset n 2 1`. -/
theorem bchDefiningSet_two_three_one {n : ℕ} [NeZero n] (hcop : (2 : ℕ).Coprime n) :
    bchDefiningSet 2 n 3 1 = ZMod.cyclotomicCoset n 2 1 := by
  ext x
  rw [mem_bchDefiningSet]
  constructor
  · rintro ⟨k, hk, hxk⟩
    interval_cases k
    · simpa using hxk
    · have h2 : ((1 + (1 : ℕ) : ℤ) : ZMod n) = ((2 : ℕ) : ZMod n) * 1 := by norm_num
      rwa [h2, ZMod.cyclotomicCoset_natCast_mul_self hcop] at hxk
  · exact fun h ↦ ⟨0, by decide, by simpa using h⟩

/-- For odd `n` (`n ≠ 0`),
`bchDefiningSet 2 n 5 1 = ZMod.cyclotomicCoset n 2 1 ∪ ZMod.cyclotomicCoset n 2 3`. -/
theorem bchDefiningSet_two_five_one {n : ℕ} [NeZero n] (hcop : (2 : ℕ).Coprime n) :
    bchDefiningSet 2 n 5 1 = ZMod.cyclotomicCoset n 2 1 ∪ ZMod.cyclotomicCoset n 2 3 := by
  ext x
  rw [mem_bchDefiningSet, Finset.mem_union]
  constructor
  · rintro ⟨k, hk, hxk⟩
    interval_cases k
    · exact Or.inl (by simpa using hxk)
    · have h2 : ((1 + (1 : ℕ) : ℤ) : ZMod n) = ((2 : ℕ) : ZMod n) * 1 := by norm_num
      rw [h2, ZMod.cyclotomicCoset_natCast_mul_self hcop] at hxk
      exact Or.inl hxk
    · exact Or.inr (by simpa [show ((1 + (2 : ℕ) : ℤ) : ZMod n) = 3 by norm_num] using hxk)
    · have h4 : ((1 + (3 : ℕ) : ℤ) : ZMod n) =
          ((2 : ℕ) : ZMod n) * (((2 : ℕ) : ZMod n) * 1) := by norm_num
      rw [h4, ZMod.cyclotomicCoset_natCast_mul_self hcop,
        ZMod.cyclotomicCoset_natCast_mul_self hcop] at hxk
      exact Or.inl hxk
  · rintro (h | h)
    · exact ⟨0, by decide, by simpa using h⟩
    · exact ⟨2, by decide, by simpa [show ((1 + (2 : ℕ) : ℤ) : ZMod n) = 3 by norm_num] using h⟩

/-- The **defining set** of a linear code `C : LinearCode F (Fin n)` with respect to `β : E`,
consisting of all `i : ZMod n` such that `β ^ i.val` is a root of every codeword polynomial in `C`.
For a cyclic code generated by `g ∣ X ^ n - 1`, this coincides with
`{i : ZMod n | aeval (β ^ i.val) g = 0}`. -/
@[expose] noncomputable def definingSet {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n : ℕ} [NeZero n] (β : E) (C : LinearCode F (Fin n)) : Finset (ZMod n) := by
  classical
  exact Finset.univ.filter fun i : ZMod n ↦ ∀ v ∈ C, aeval (β ^ i.val) (codewordToPoly v) = 0

/-- Membership in `Coding.definingSet β C`. -/
@[simp, grind =]
theorem mem_definingSet {F E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ} [NeZero n]
    {β : E} {C : LinearCode F (Fin n)} {i : ZMod n} :
    i ∈ definingSet β C ↔ ∀ v ∈ C, aeval (β ^ i.val) (codewordToPoly v) = 0 := by
  classical
  simp [definingSet]

/-- For `g ∣ X ^ n - 1` (`n ≠ 0`) and `hβ : IsPrimitiveRoot β n`,
`i ∈ definingSet β (cyclicCodeOfGenPoly n g)` iff `aeval (β ^ i.val) g = 0`. -/
theorem mem_definingSet_cyclicCodeOfGenPoly {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n) {g : F[X]} (hg : g ∣ X ^ n - 1)
    {i : ZMod n} :
    i ∈ definingSet β (cyclicCodeOfGenPoly n g) ↔ aeval (β ^ i.val) g = 0 := by
  rw [mem_definingSet]
  refine ⟨fun h ↦ ?_, fun hg0 v hv ↦ ?_⟩
  · have hmon : (X ^ n - 1 : F[X]).Monic := by
      simpa only [C_1] using monic_X_pow_sub_C (1 : F) (NeZero.ne n)
    have hXn_deg : (X ^ n - 1 : F[X]).degree = (n : WithBot ℕ) := by
      simpa only [C_1] using degree_X_pow_sub_C (NeZero.pos n) (1 : F)
    have hrem_deg : (g %ₘ (X ^ n - 1)).degree < (n : WithBot ℕ) := by
      simpa only [hXn_deg] using degree_modByMonic_lt g hmon
    have hrem_dvd : g ∣ g %ₘ (X ^ n - 1) := by
      rw [modByMonic_eq_sub_mul_div]; exact dvd_sub dvd_rfl (dvd_mul_of_dvd_left hg _)
    have hv_mem : polyToCodeword n (g %ₘ (X ^ n - 1)) ∈ cyclicCodeOfGenPoly n g :=
      polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt hrem_deg hrem_dvd
    have hev := h _ hv_mem
    rw [codewordToPoly_polyToCodeword_of_degree_lt hrem_deg, modByMonic_eq_sub_mul_div,
      map_sub, map_mul] at hev
    have hXn0 : aeval (β ^ i.val) (X ^ n - 1 : F[X]) = 0 := by
      rw [map_sub, map_pow, aeval_X, map_one, ← pow_mul, mul_comm i.val n, pow_mul,
        hβ.pow_eq_one, one_pow, sub_self]
    simpa [hXn0] using hev
  · obtain ⟨q, hq⟩ := mem_cyclicCodeOfGenPoly.mp hv
    rw [hq, map_mul, hg0, zero_mul]

/-- The **BCH generator polynomial** `g_{(δ, b)}(X) ∈ F[X]` of length `n`, designed distance `δ`,
and offset `b` with respect to a primitive `n`-th root of unity `β : E`, defined as the product of
the distinct minimal polynomials over the coset leaders of `bchDefiningSet (Fintype.card F) n δ b`.
-/
@[expose] noncomputable def bchGenPoly (F : Type*) {E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] (n : ℕ) [NeZero n] (β : E) (δ : ℕ) (b : ℤ) : F[X] :=
  ∏ i ∈ bchCosetLeaders (Fintype.card F) n δ b, minpoly F (β ^ i.val)

/-- Definitional unfolding of `Coding.bchGenPoly`. -/
lemma bchGenPoly_def (F : Type*) {E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (n : ℕ) [NeZero n] (β : E) (δ : ℕ) (b : ℤ) :
    bchGenPoly F n β δ b =
      ∏ i ∈ bchCosetLeaders (Fintype.card F) n δ b, minpoly F (β ^ i.val) := rfl

private lemma pairwiseDisjoint_minpoly_bchCosetLeaders (F : Type*) {E : Type*} [Field F]
    [Fintype F] [Field E] [Algebra F E] {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n)
    (δ : ℕ) (b : ℤ) :
    ((bchCosetLeaders (Fintype.card F) n δ b : Set (ZMod n))).Pairwise
      fun i j ↦ IsRelPrime (minpoly F (β ^ i.val)) (minpoly F (β ^ j.val)) := by
  have hcop := coprime_card_of_isPrimitiveRoot (F := F) hβ
  intro i hi j hj hij
  have hirr_i := ZMod.irreducible_minpoly_pow_val_of_isPrimitiveRoot F hβ i
  have hirr_j := ZMod.irreducible_minpoly_pow_val_of_isPrimitiveRoot F hβ j
  refine hirr_i.isRelPrime_iff_not_dvd.mpr fun hdvd ↦ hij ?_
  have heq := eq_of_monic_of_associated
    (minpoly.monic (ZMod.isIntegral_pow_val_of_isPrimitiveRoot hβ i))
    (minpoly.monic (ZMod.isIntegral_pow_val_of_isPrimitiveRoot hβ j))
    (hirr_i.associated_of_dvd hirr_j hdvd)
  have hmem := (ZMod.minpoly_pow_val_eq_iff_of_isPrimitiveRoot F hβ).mp heq
  rcases Finset.mem_image.mp hi with ⟨x, _, rfl⟩
  rcases Finset.mem_image.mp hj with ⟨y, _, rfl⟩
  have heq' := ZMod.cosetLeader_eq_of_mem hcop hmem
  rwa [ZMod.cosetLeader_cosetLeader hcop, ZMod.cosetLeader_cosetLeader hcop] at heq'

/-- `bchGenPoly F n β δ b` is monic whenever `hβ : IsPrimitiveRoot β n`. -/
theorem bchGenPoly_monic (F : Type*) {E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n) (δ : ℕ) (b : ℤ) :
    (bchGenPoly F n β δ b).Monic :=
  monic_prod_of_monic _ _ fun i _ ↦
    minpoly.monic (ZMod.isIntegral_pow_val_of_isPrimitiveRoot hβ i)

/-- Mapped to `E[X]`, `bchGenPoly F n β δ b` splits into linear factors over
`bchDefiningSet (Fintype.card F) n δ b`. -/
theorem map_bchGenPoly_eq_prod (F : Type*) {E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n) (δ : ℕ) (b : ℤ) :
    (bchGenPoly F n β δ b).map (algebraMap F E) =
      ∏ i ∈ bchDefiningSet (Fintype.card F) n δ b, (X - C (β ^ i.val)) := by
  have hcop := coprime_card_of_isPrimitiveRoot (F := F) hβ
  rw [bchGenPoly_def, Polynomial.map_prod]
  simp_rw [ZMod.map_minpoly_pow_val_eq_prod_of_isPrimitiveRoot F hβ]
  rw [bchDefiningSet_eq_biUnion_bchCosetLeaders hcop b,
    Finset.prod_biUnion (pairwiseDisjoint_bchCosetLeaders hcop b)]

/-- `bchGenPoly F n β δ b` divides `X ^ n - 1` in `F[X]`. -/
theorem bchGenPoly_dvd_X_pow_sub_one (F : Type*) {E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n) (δ : ℕ) (b : ℤ) :
    bchGenPoly F n β δ b ∣ (X ^ n - 1 : F[X]) :=
  Finset.prod_dvd_of_isRelPrime (pairwiseDisjoint_minpoly_bchCosetLeaders F hβ δ b)
    fun i _ ↦ ZMod.minpoly_pow_val_dvd_X_pow_sub_one F hβ i

/-- For `i : ZMod n`, `β ^ i.val` is a root of `bchGenPoly F n β δ b` if and only if
`i ∈ bchDefiningSet (Fintype.card F) n δ b`. -/
@[simp, grind =]
theorem aeval_bchGenPoly_eq_zero_iff (F : Type*) {E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n) (δ : ℕ) (b : ℤ)
    (i : ZMod n) :
    aeval (β ^ i.val) (bchGenPoly F n β δ b) = 0 ↔
      i ∈ bchDefiningSet (Fintype.card F) n δ b := by
  rw [aeval_def, ← Polynomial.eval_map, map_bchGenPoly_eq_prod F hβ δ b,
    Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp_rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero,
    (ZMod.pow_val_injective hβ).eq_iff]
  exact ⟨fun ⟨j, hj, hij⟩ ↦ hij ▸ hj, fun hi ↦ ⟨i, hi, rfl⟩⟩

/-- The degree of `bchGenPoly F n β δ b` equals `#(bchDefiningSet (Fintype.card F) n δ b)`. -/
theorem natDegree_bchGenPoly (F : Type*) {E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n) (δ : ℕ) (b : ℤ) :
    (bchGenPoly F n β δ b).natDegree = #(bchDefiningSet (Fintype.card F) n δ b) := by
  rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap F E).injective,
    map_bchGenPoly_eq_prod F hβ δ b,
    Polynomial.natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]

/-- `bchGenPoly F n β δ b` coincides with the least common multiple of the minimal polynomials of
`β ^ ((b + k : ℤ) : ZMod n).val` for `0 ≤ k < δ - 1`. -/
theorem bchGenPoly_eq_lcm (F : Type*) {E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Algebra F E] {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n)
    (δ : ℕ) (b : ℤ) :
    bchGenPoly F n β δ b =
      (Finset.range (δ - 1)).lcm (fun k ↦ minpoly F (β ^ ((b + k : ℤ) : ZMod n).val)) := by
  have hcop := coprime_card_of_isPrimitiveRoot (F := F) hβ
  set L : F[X] :=
    (Finset.range (δ - 1)).lcm (fun k ↦ minpoly F (β ^ ((b + k : ℤ) : ZMod n).val))
  have hL_ne : L ≠ 0 := by
    rw [Finset.lcm_ne_zero_iff]
    intro k _
    exact minpoly.ne_zero (ZMod.isIntegral_pow_val_of_isPrimitiveRoot hβ _)
  have hL_monic : L.Monic := by
    simpa only [L, Finset.normalize_lcm] using Polynomial.monic_normalize hL_ne
  have hdvd1 : bchGenPoly F n β δ b ∣ L := by
    refine Finset.prod_dvd_of_isRelPrime
      (pairwiseDisjoint_minpoly_bchCosetLeaders F hβ δ b) fun i hi ↦ ?_
    rcases Finset.mem_image.mp hi with ⟨x, hx, rfl⟩
    rcases mem_bchDefiningSet.mp hx with ⟨k, hk, hxk⟩
    have hmin : minpoly F (β ^ (ZMod.cosetLeader n (Fintype.card F) x).val) =
        minpoly F (β ^ ((b + k : ℤ) : ZMod n).val) := by
      rw [ZMod.minpoly_pow_val_eq_iff_of_isPrimitiveRoot F hβ,
        ← ZMod.cyclotomicCoset_eq_of_mem hcop hxk]
      exact ZMod.cosetLeader_mem_cyclotomicCoset _ _ _
    rw [hmin]
    exact Finset.dvd_lcm (Finset.mem_range.mpr hk)
  have hdvd2 : L ∣ bchGenPoly F n β δ b := by
    refine Finset.lcm_dvd fun k hk ↦ ?_
    have hk' : k < δ - 1 := Finset.mem_range.mp hk
    set c := ZMod.cosetLeader n (Fintype.card F) ((b + k : ℤ) : ZMod n)
    have hmem_def : ((b + k : ℤ) : ZMod n) ∈ bchDefiningSet (Fintype.card F) n δ b :=
      mem_bchDefiningSet_of_lt b hk'
    have hc_mem : c ∈ bchCosetLeaders (Fintype.card F) n δ b :=
      Finset.mem_image_of_mem _ hmem_def
    have hmin : minpoly F (β ^ ((b + k : ℤ) : ZMod n).val) = minpoly F (β ^ c.val) := by
      rw [ZMod.minpoly_pow_val_eq_iff_of_isPrimitiveRoot F hβ,
        ZMod.mem_cyclotomicCoset_comm hcop]
      exact ZMod.cosetLeader_mem_cyclotomicCoset _ _ _
    rw [hmin]
    exact Finset.dvd_prod_of_mem _ hc_mem
  exact eq_of_monic_of_associated (bchGenPoly_monic F hβ δ b) hL_monic
    (associated_of_dvd_dvd hdvd1 hdvd2)

/-- The **BCH code** `bchCode F n β δ b : LinearCode F (Fin n)` of length `n`, designed distance
`δ`, and offset `b : ℤ` with respect to a primitive `n`-th root of unity `β : E`. -/
@[expose] noncomputable def bchCode (F : Type*) {E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] (n : ℕ) [NeZero n] (β : E) (δ : ℕ) (b : ℤ) : LinearCode F (Fin n) :=
  cyclicCodeOfGenPoly n (bchGenPoly F n β δ b)

/-- Definitional unfolding of `Coding.bchCode`. -/
lemma bchCode_def (F : Type*) {E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (n : ℕ) [NeZero n] (β : E) (δ : ℕ) (b : ℤ) :
    bchCode F n β δ b = cyclicCodeOfGenPoly n (bchGenPoly F n β δ b) := rfl

/-- Membership in `Coding.bchCode` via generator-polynomial divisibility. -/
@[simp, grind =]
theorem mem_bchCode_iff (F : Type*) {E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {n : ℕ} [NeZero n] {β : E} {δ : ℕ} {b : ℤ} {v : Fin n → F} :
    v ∈ bchCode F n β δ b ↔ bchGenPoly F n β δ b ∣ codewordToPoly v := Iff.rfl

/-- Zero-root characterization of `Coding.bchCode` on `bchDefiningSet`. -/
theorem mem_bchCode_iff_forall_aeval_eq_zero (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n)
    {δ : ℕ} {b : ℤ} {v : Fin n → F} :
    v ∈ bchCode F n β δ b ↔
      ∀ i ∈ bchDefiningSet (Fintype.card F) n δ b, aeval (β ^ i.val) (codewordToPoly v) = 0 := by
  have hcop := coprime_card_of_isPrimitiveRoot (F := F) hβ
  rw [mem_bchCode_iff]
  refine ⟨fun ⟨q, hq⟩ i hi ↦ ?_, fun hzero ↦ ?_⟩
  · rw [hq, map_mul, (aeval_bchGenPoly_eq_zero_iff F hβ δ b i).mpr hi, zero_mul]
  · refine Finset.prod_dvd_of_isRelPrime (pairwiseDisjoint_minpoly_bchCosetLeaders F hβ δ b)
      fun i hi ↦ ?_
    apply minpoly.dvd F (β ^ i.val)
    apply hzero
    rcases Finset.mem_image.mp hi with ⟨x, hx, rfl⟩
    exact cyclotomicCoset_subset_bchDefiningSet hcop hx
      (ZMod.cosetLeader_mem_cyclotomicCoset _ _ _)

/-- Consecutive-zero characterization of `Coding.bchCode`: a word lies in `bchCode F n β δ b`
iff `codewordToPoly v` vanishes at `β ^ ((b + k : ℤ) : ZMod n).val` for all `0 ≤ k < δ - 1`. -/
theorem mem_bchCode_iff_forall_range_aeval_eq_zero (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n)
    {δ : ℕ} {b : ℤ} {v : Fin n → F} :
    v ∈ bchCode F n β δ b ↔
      ∀ k < δ - 1, aeval (β ^ ((b + k : ℤ) : ZMod n).val) (codewordToPoly v) = 0 := by
  rw [mem_bchCode_iff_forall_aeval_eq_zero F hβ]
  refine ⟨fun h k hk ↦ h _ (mem_bchDefiningSet_of_lt b hk), fun h i hi ↦ ?_⟩
  rcases mem_bchDefiningSet.mp hi with ⟨k, hk, hik⟩
  have hmin : minpoly F (β ^ i.val) = minpoly F (β ^ ((b + k : ℤ) : ZMod n).val) :=
    (ZMod.minpoly_pow_val_eq_iff_of_isPrimitiveRoot F hβ).mpr hik
  have hdvd : minpoly F (β ^ ((b + k : ℤ) : ZMod n).val) ∣ codewordToPoly v :=
    minpoly.dvd F _ (h k hk)
  rw [← hmin] at hdvd
  obtain ⟨q, hq⟩ := hdvd
  rw [hq, map_mul, minpoly.aeval, zero_mul]

/-- Every `bchCode F n β δ b` is a cyclic linear code. -/
theorem isCyclicCode_bchCode (F : Type*) {E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n) (δ : ℕ) (b : ℤ) :
    IsCyclicCode (bchCode F n β δ b) :=
  isCyclicCode_cyclicCodeOfGenPoly (bchGenPoly_dvd_X_pow_sub_one F hβ δ b)

/-- The defining set of `bchCode F n β δ b` with respect to `β` equals
`bchDefiningSet (Fintype.card F) n δ b`. -/
@[simp]
theorem definingSet_bchCode (F : Type*) {E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n) (δ : ℕ) (b : ℤ) :
    definingSet β (bchCode F n β δ b) = bchDefiningSet (Fintype.card F) n δ b := by
  ext i
  rw [bchCode_def, mem_definingSet_cyclicCodeOfGenPoly hβ (bchGenPoly_dvd_X_pow_sub_one F hβ δ b),
    aeval_bchGenPoly_eq_zero_iff F hβ δ b i]

/-- Exact dimension of `bchCode F n β δ b`: `n - #(bchDefiningSet (Fintype.card F) n δ b)`. -/
@[simp]
theorem finrank_bchCode (F : Type*) {E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n) (δ : ℕ) (b : ℤ) :
    Module.finrank F (bchCode F n β δ b) = n - #(bchDefiningSet (Fintype.card F) n δ b) := by
  rw [bchCode_def, finrank_cyclicCodeOfGenPoly (bchGenPoly_dvd_X_pow_sub_one F hβ δ b),
    natDegree_bchGenPoly F hβ δ b]

/-- Whenever `bchDefiningSet (Fintype.card F) n δ b ≠ Finset.univ`, `bchCode F n β δ b ≠ ⊥`. -/
theorem bchCode_ne_bot_of_definingSet_ne_univ (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n)
    {δ : ℕ} {b : ℤ} (hT : bchDefiningSet (Fintype.card F) n δ b ≠ Finset.univ) :
    bchCode F n β δ b ≠ ⊥ := by
  intro hbot
  have hdim := finrank_bchCode F hβ δ b
  rw [hbot, finrank_bot] at hdim
  have hcard_lt : #(bchDefiningSet (Fintype.card F) n δ b) < n := by
    have hss := Finset.ssubset_univ_iff.mpr hT
    simpa [ZMod.card] using Finset.card_lt_card hss
  omega

end BCHDefinitions

section BCHGeneralOffset

/-- The **BCH generator polynomial** over an arbitrary field `F` associated to `β : E`,
designed distance `δ`, and offset `h : ℕ`: the normalized monic least common multiple of
`minpoly F (β ^ s)` for `s ∈ Finset.Ico h (h + δ - 1)` (equal to `1` when `δ ≤ 1`). -/
@[expose] noncomputable def bchGenPolyOfOffset (F : Type*) [Field F] {E : Type*} [CommRing E]
    [Algebra F E] (β : E) (δ h : ℕ) : F[X] := by
  classical
  exact normalize ((Finset.Ico h (h + δ - 1)).lcm fun s ↦ minpoly F (β ^ s))

/-- Definitional unfolding of `Coding.bchGenPolyOfOffset`. -/
theorem bchGenPolyOfOffset_def (F : Type*) [Field F] {E : Type*} [CommRing E] [Algebra F E]
    (β : E) (δ h : ℕ) :
    bchGenPolyOfOffset F β δ h = by
      classical
      exact normalize ((Finset.Ico h (h + δ - 1)).lcm fun s ↦ minpoly F (β ^ s)) := rfl

/-- When `δ ≤ 1`, `Finset.Ico h (h + δ - 1)` is empty and `bchGenPolyOfOffset F β δ h = 1`. -/
@[simp]
theorem bchGenPolyOfOffset_of_le_one (F : Type*) [Field F] {E : Type*} [CommRing E] [Algebra F E]
    (β : E) {δ : ℕ} (hδ : δ ≤ 1) (h : ℕ) :
    bchGenPolyOfOffset F β δ h = 1 := by
  classical
  have hIco : Finset.Ico h (h + δ - 1) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
  rw [bchGenPolyOfOffset_def, hIco, Finset.lcm_empty, normalize_one]

/-- Divisibility characterization of `bchGenPolyOfOffset F β δ h`. -/
theorem dvd_bchGenPolyOfOffset_iff {F E : Type*} [Field F] [CommRing E] [Algebra F E]
    {β : E} {δ h : ℕ} {f : F[X]} :
    bchGenPolyOfOffset F β δ h ∣ f ↔
      ∀ s ∈ Finset.Ico h (h + δ - 1), minpoly F (β ^ s) ∣ f := by
  classical
  rw [bchGenPolyOfOffset_def, normalize_dvd_iff, Finset.lcm_dvd_iff]

private lemma dvd_bchGenPolyOfOffset_of_mem {F E : Type*} [Field F] [CommRing E] [Algebra F E]
    {β : E} {δ h s : ℕ} (hs : s ∈ Finset.Ico h (h + δ - 1)) :
    minpoly F (β ^ s) ∣ bchGenPolyOfOffset F β δ h := by
  classical
  rw [bchGenPolyOfOffset_def, dvd_normalize_iff]
  exact Finset.dvd_lcm hs

private lemma bchGenPolyOfOffset_eq_zero_of_mem {F E : Type*} [Field F] [CommRing E] [Algebra F E]
    {β : E} {δ h s : ℕ} (hs : s ∈ Finset.Ico h (h + δ - 1)) (hs0 : minpoly F (β ^ s) = 0) :
    bchGenPolyOfOffset F β δ h = 0 := by
  classical
  rw [bchGenPolyOfOffset_def]
  exact normalize_eq_zero.mpr (zero_dvd_iff.mp (hs0 ▸ Finset.dvd_lcm hs))

private lemma monic_bchGenPolyOfOffset_of_ne_zero {F E : Type*} [Field F] [CommRing E] [Algebra F E]
    {β : E} {δ h : ℕ} (hne : ∀ s ∈ Finset.Ico h (h + δ - 1), minpoly F (β ^ s) ≠ 0) :
    (bchGenPolyOfOffset F β δ h).Monic := by
  classical
  rw [bchGenPolyOfOffset_def]
  exact Polynomial.monic_normalize (Finset.lcm_ne_zero_iff.mpr hne)

/-- Over a field `F` with `[DecidableEq F]`, `bchGenPolyOfOffset F β δ h` equals the unnormalized
`Finset.lcm` over `Finset.Ico h (h + δ - 1)`. -/
theorem bchGenPolyOfOffset_eq_lcm (F : Type*) [Field F] [DecidableEq F] {E : Type*} [CommRing E]
    [Algebra F E] (β : E) (δ h : ℕ) :
    bchGenPolyOfOffset F β δ h = (Finset.Ico h (h + δ - 1)).lcm fun s ↦ minpoly F (β ^ s) := by
  let L : F[X] := (Finset.Ico h (h + δ - 1)).lcm fun s ↦ minpoly F (β ^ s)
  change bchGenPolyOfOffset F β δ h = L
  by_cases h0 : ∃ s ∈ Finset.Ico h (h + δ - 1), minpoly F (β ^ s) = 0
  · rcases h0 with ⟨s, hs, hs0⟩
    have hL0 : L = 0 := zero_dvd_iff.mp (hs0 ▸ Finset.dvd_lcm hs)
    have hG0 : bchGenPolyOfOffset F β δ h = 0 := bchGenPolyOfOffset_eq_zero_of_mem hs hs0
    rw [hG0, hL0]
  · push Not at h0
    have hL_ne : L ≠ 0 := Finset.lcm_ne_zero_iff.mpr h0
    have hL_monic : L.Monic := by
      simpa only [L, Finset.normalize_lcm] using Polynomial.monic_normalize hL_ne
    have hG_monic : (bchGenPolyOfOffset F β δ h).Monic := monic_bchGenPolyOfOffset_of_ne_zero h0
    have hdvd1 : bchGenPolyOfOffset F β δ h ∣ L :=
      dvd_bchGenPolyOfOffset_iff.mpr fun s hs ↦ Finset.dvd_lcm hs
    have hdvd2 : L ∣ bchGenPolyOfOffset F β δ h :=
      Finset.lcm_dvd fun s hs ↦ dvd_bchGenPolyOfOffset_of_mem hs
    exact Polynomial.eq_of_monic_of_associated hG_monic hL_monic
      (dvd_dvd_iff_associated.mp ⟨hdvd1, hdvd2⟩)

private lemma aeval_pow_X_pow_sub_one_of_pow_eq_one {F E : Type*} [Field F] [CommRing E]
    [Algebra F E] {n : ℕ} {β : E} (hβ : β ^ n = 1) (s : ℕ) :
    aeval (β ^ s) (X ^ n - 1 : F[X]) = 0 := by
  rw [map_sub, map_pow, aeval_X, map_one, ← pow_mul, mul_comm s n, pow_mul, hβ, one_pow, sub_self]

private lemma minpoly_pow_dvd_X_pow_sub_one_of_pow_eq_one {F E : Type*} [Field F] [CommRing E]
    [Algebra F E] {n : ℕ} {β : E} (hβ : β ^ n = 1) (s : ℕ) :
    minpoly F (β ^ s) ∣ (X ^ n - 1 : F[X]) :=
  minpoly.dvd F (β ^ s) (aeval_pow_X_pow_sub_one_of_pow_eq_one hβ s)

/-- When `1 ≤ n` and `β ^ n = 1`, `bchGenPolyOfOffset F β δ h` is monic. -/
theorem monic_bchGenPolyOfOffset {F E : Type*} [Field F] [CommRing E] [Algebra F E] {n : ℕ}
    (hn : 1 ≤ n) {β : E} (hβ : β ^ n = 1) (δ h : ℕ) :
    (bchGenPolyOfOffset F β δ h).Monic := by
  classical
  have hXn_ne : (X ^ n - 1 : F[X]) ≠ 0 := by
    have hmon : (X ^ n - 1 : F[X]).Monic := by
      simpa only [C_1] using monic_X_pow_sub_C (1 : F) (by omega : n ≠ 0)
    exact hmon.ne_zero
  have hne_s : ∀ s : ℕ, minpoly F (β ^ s) ≠ 0 := fun s h0 ↦
    hXn_ne (zero_dvd_iff.mp (h0 ▸ minpoly_pow_dvd_X_pow_sub_one_of_pow_eq_one hβ s))
  have hlcm : ((Finset.Ico h (h + δ - 1)).lcm fun s ↦ minpoly F (β ^ s)) ≠ 0 :=
    Finset.lcm_ne_zero_iff.mpr fun s _ ↦ hne_s s
  simpa [bchGenPolyOfOffset_def] using Polynomial.monic_normalize hlcm

/-- When `β ^ n = 1`, `bchGenPolyOfOffset F β δ h` divides `X ^ n - 1`. -/
theorem bchGenPolyOfOffset_dvd_X_pow_sub_one {F E : Type*} [Field F] [CommRing E] [Algebra F E]
    {n : ℕ} {β : E} (hβ : β ^ n = 1) (δ h : ℕ) :
    bchGenPolyOfOffset F β δ h ∣ (X ^ n - 1 : F[X]) :=
  dvd_bchGenPolyOfOffset_iff.mpr fun s _ ↦ minpoly_pow_dvd_X_pow_sub_one_of_pow_eq_one hβ s

/-- The **BCH cyclic code** of length `n` over an arbitrary field `F` generated by
`bchGenPolyOfOffset F β δ h`. -/
@[expose] noncomputable def bchCodeOfOffset (F : Type*) [Field F] {E : Type*} [CommRing E]
    [Algebra F E] (n : ℕ) (β : E) (δ h : ℕ) : LinearCode F (Fin n) :=
  cyclicCodeOfGenPoly n (bchGenPolyOfOffset F β δ h)

/-- Definitional unfolding of `Coding.bchCodeOfOffset`. -/
theorem bchCodeOfOffset_def (F : Type*) [Field F] {E : Type*} [CommRing E] [Algebra F E]
    (n : ℕ) (β : E) (δ h : ℕ) :
    bchCodeOfOffset F n β δ h = cyclicCodeOfGenPoly n (bchGenPolyOfOffset F β δ h) := rfl

/-- Membership characterization of `Coding.bchCodeOfOffset` via polynomial divisibility. -/
@[simp, grind =]
theorem mem_bchCodeOfOffset_iff {F E : Type*} [Field F] [CommRing E] [Algebra F E]
    {n δ h : ℕ} {β : E} {c : Fin n → F} :
    c ∈ bchCodeOfOffset F n β δ h ↔ bchGenPolyOfOffset F β δ h ∣ codewordToPoly c := Iff.rfl

/-- Evaluation characterization of `Coding.bchCodeOfOffset`: a word `c` lies in
`bchCodeOfOffset F n β δ h` iff `codewordToPoly c` vanishes at `β ^ s` for `h ≤ s < h + δ - 1`. -/
theorem mem_bchCodeOfOffset_iff_aeval {F E : Type*} [Field F] [CommRing E] [Algebra F E]
    {n δ h : ℕ} {β : E} {c : Fin n → F} :
    c ∈ bchCodeOfOffset F n β δ h ↔
      ∀ s : ℕ, h ≤ s → s < h + δ - 1 → aeval (β ^ s) (codewordToPoly c) = 0 := by
  rw [mem_bchCodeOfOffset_iff, dvd_bchGenPolyOfOffset_iff]
  simp only [Finset.mem_Ico, and_imp, minpoly.dvd_iff]

/-- When `1 ≤ n` and `β ^ n = 1`, `bchCodeOfOffset F n β δ h` is a cyclic code. -/
theorem isCyclicCode_bchCodeOfOffset {F E : Type*} [Field F] [CommRing E] [Algebra F E]
    {n : ℕ} (hn : 1 ≤ n) {β : E} (hβ : β ^ n = 1) (δ h : ℕ) :
    IsCyclicCode (bchCodeOfOffset F n β δ h) := by
  have : NeZero n := ⟨by omega⟩
  exact isCyclicCode_cyclicCodeOfGenPoly (bchGenPolyOfOffset_dvd_X_pow_sub_one hβ δ h)

/-- Dimension formula for `bchCodeOfOffset`: when `1 ≤ n` and `β ^ n = 1`,
`Module.finrank F (bchCodeOfOffset F n β δ h) = n - (bchGenPolyOfOffset F β δ h).natDegree`. -/
theorem finrank_bchCodeOfOffset {F E : Type*} [Field F] [CommRing E] [Algebra F E]
    {n : ℕ} (hn : 1 ≤ n) {β : E} (hβ : β ^ n = 1) (δ h : ℕ) :
    Module.finrank F (bchCodeOfOffset F n β δ h) = n - (bchGenPolyOfOffset F β δ h).natDegree := by
  have : NeZero n := ⟨by omega⟩
  exact finrank_cyclicCodeOfGenPoly (bchGenPolyOfOffset_dvd_X_pow_sub_one hβ δ h)

private lemma pow_val_int_add_eq_pow_add {E : Type*} [Field E] {n : ℕ} {β : E}
    (hβ : IsPrimitiveRoot β n) (h k : ℕ) :
    β ^ (((h : ℤ) + k : ℤ) : ZMod n).val = β ^ (h + k) := by
  have hz : (((h : ℤ) + k : ℤ) : ZMod n) = ((h + k : ℕ) : ZMod n) := by push_cast; rfl
  rw [hz, ZMod.val_natCast]
  conv_rhs => rw [← Nat.div_add_mod (h + k) n]
  rw [pow_add, pow_mul, hβ.pow_eq_one, one_pow, one_mul]

/-- **Canonical BCH generator-polynomial bridge**: over a finite field `F`, when
`hβ : IsPrimitiveRoot β n` (`n ≠ 0`), `bchGenPolyOfOffset F β δ h` equals the canonical coset-leader
generator polynomial `bchGenPoly F n β δ h`. -/
theorem bchGenPolyOfOffset_eq_bchGenPoly (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n) (δ h : ℕ) :
    bchGenPolyOfOffset F β δ h = bchGenPoly F n β δ h := by
  classical
  rw [bchGenPolyOfOffset_eq_lcm, bchGenPoly_eq_lcm F hβ δ (h : ℤ)]
  have himg : Finset.Ico h (h + δ - 1) = (Finset.range (δ - 1)).image (fun k ↦ h + k) := by
    ext s
    simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    refine ⟨fun ⟨hs1, hs2⟩ ↦ ⟨s - h, by omega, by omega⟩, ?_⟩
    rintro ⟨k, hk, rfl⟩
    omega
  rw [himg, Finset.lcm_image]
  refine Finset.lcm_congr rfl fun k _ ↦ ?_
  dsimp only [Function.comp_def]
  rw [pow_val_int_add_eq_pow_add hβ h k]

/-- **Canonical BCH code bridge**: over a finite field `F`, when `hβ : IsPrimitiveRoot β n`
(`n ≠ 0`), `bchCodeOfOffset F n β δ h` equals `bchCode F n β δ h`. -/
theorem bchCodeOfOffset_eq_bchCode (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n) (δ h : ℕ) :
    bchCodeOfOffset F n β δ h = bchCode F n β δ h := by
  rw [bchCodeOfOffset_def, bchCode_def, bchGenPolyOfOffset_eq_bchGenPoly F hβ δ h]

/-- **Coset-index LCM bridge**: over a finite field `F`, when `hβ : IsPrimitiveRoot β n` (`n ≠ 0`),
the LCM of `minpoly F (β ^ i.val)` over `i ∈ {b + j | 0 ≤ j < δ - 1} ⊆ ZMod n` equals
`bchGenPoly F n β δ (b.val : ℤ)`. -/
theorem lcm_image_minpoly_eq_bchGenPoly (F : Type*) {E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field E] [Algebra F E] {n : ℕ} [NeZero n] {β : E}
    (hβ : IsPrimitiveRoot β n) (b : ZMod n) (δ : ℕ) :
    ((Finset.range (δ - 1)).image (fun j : ℕ ↦ b + (j : ZMod n))).lcm
        (fun i ↦ minpoly F (β ^ i.val)) =
      bchGenPoly F n β δ (b.val : ℤ) := by
  rw [bchGenPoly_eq_lcm F hβ δ (b.val : ℤ), Finset.lcm_image]
  refine Finset.lcm_congr rfl fun j _ ↦ ?_
  have hz : b + (j : ZMod n) = (((b.val : ℤ) + j : ℤ) : ZMod n) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  dsimp only [Function.comp_def]
  rw [hz]

end BCHGeneralOffset

end Coding
