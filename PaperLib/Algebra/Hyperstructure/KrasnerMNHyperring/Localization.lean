module

public import PaperLib.Algebra.Hyperstructure.KrasnerMNHyperring.Basic
public import PaperLib.Algebra.Hyperstructure.KrasnerMNHyperring.Functorial
public import PaperLib.Algebra.Hyperstructure.KrasnerMNHyperring.Hyperideal
public import PaperLib.Algebra.Hyperstructure.KrasnerMNHyperring.Morphisms
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.OfFn
import Mathlib.Data.Set.Finite.List

/-!
# Krasner $(m, n)$-Hyperrings of Fractions (`LocalizationMN`)

This module develops localization and multiplicative saturation for commutative Krasner
$(m, n)$-hyperrings (`CommKrasnerMNHyperring`):

1. **Multiplicative calculus and scalar-zero uniqueness (`FiniteHyperAdd`,
   `IsLocalizableZeroUnique`)**: binary product and power closure of `n`-ary multiplicative sets
   containing `1`, finite hyperaddition (`FiniteHyperAdd`), and the uniform `S`-annihilation
   condition `IsLocalizableZeroUnique` ensuring uniqueness of `0 / 1` in `LocalizationMN`
   (satisfied automatically for $m = 2$ and under `FiniteHyperAdd`, including `DiscreteMN R m n`).
2. **Hyperrings of fractions (`LocalizationMN`)**: the fraction equivalence relation
   `LocalizationMN.rel`, setoid `LocalizationMN.setoid`, quotient carrier `LocalizationMN hS h1`,
   fraction constructor `LocalizationMN.mk`, unconditional `0`, `1`, `-`, `m`-ary hyperaddition,
   and `n`-ary multiplication `LocalizationMN.hmul`, together with the `CommKrasnerMNHyperring`
   structure under `[IsLocalizableZeroUnique S]`.
3. **Canonical morphism and hyperideal extension-contraction (`LocalizationMN.mkHom`)**: the
   strong homomorphism `mkHom : MNHyperringHom A (LocalizationMN hS h1)`, membership in extended
   hyperideals `mem_map_mkHom_iff`, contracted extension `mem_comap_map_mkHom_iff`, and radical
   commutation `rad_map_mkHom`.
4. **Invertibility and multiplicative saturation (`LocalizationMN.IsInvertible`,
   `LocalizationMN.saturation`)**: invertibility in `LocalizationMN`, the saturation `S'` of `S`,
   `n`-ary multiplicativity `saturation_isNAryMultiplicative`, `n`-ary cofactor lifting
   `exists_nary_mul_mem_of_mem_saturation`, and hyperideal disjointness
   `disjoint_saturation_of_disjoint`.

## Main declarations

- `mulTwo_mem_of_one_mem`, `mpow_mem_of_one_mem`, `FiniteHyperAdd`, `IsLocalizableZeroUnique`,
  `IsLocalizableZeroUnique.ofTwo`, `isLocalizableZeroUnique_of_finiteHyperAdd`: multiplicative
  closure and zero-uniqueness foundations.
- `LocalizationMN`, `LocalizationMN.rel`, `LocalizationMN.setoid`, `LocalizationMN.mk`,
  `LocalizationMN.hmul`, `LocalizationMN.mulTwo`, `LocalizationMN.instCommKrasnerMNHyperring`:
  Krasner $(m, n)$-hyperring of fractions.
- `LocalizationMN.mkHom`, `LocalizationMN.mem_map_mkHom_iff`,
  `LocalizationMN.mem_comap_map_mkHom_iff`, `LocalizationMN.rad_map_mkHom`: canonical localization
  homomorphism and extension-contraction / radical theorems.
- `LocalizationMN.IsInvertible`, `LocalizationMN.saturation`, `LocalizationMN.mem_saturation_iff`,
  `LocalizationMN.saturation_isNAryMultiplicative`, `LocalizationMN.subset_saturation`,
  `LocalizationMN.exists_nary_mul_mem_of_mem_saturation`,
  `LocalizationMN.disjoint_saturation_of_disjoint`: invertibility and saturation in `A`.

## References

* Mahdi Anbarloei, *On weakly S-primary hyyperideals*, arXiv:2408.01758 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open CanonicalNAryHypergroup CommKrasnerMNHyperring NAryHyperAdd

/-! ### Section 1: Multiplicative Closure and Scalar-Zero Uniqueness -/

section MultiplicativeHelpers
variable {A : Type*} {m n : ℕ} [CommKrasnerMNHyperring A m n]

/-- An `n`-ary multiplicative set `S` containing `1` is closed under binary multiplication
`mulTwo`. -/
theorem mulTwo_mem_of_one_mem {S : Set A} (hS : IsNAryMultiplicative S) (h1 : (1 : A) ∈ S)
    {s₁ s₂ : A} (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∈ S) : mulTwo s₁ s₂ ∈ S := by
  rw [mulTwo_def]
  refine hS.2 (NAry.twoSlot n s₁ s₂ 1) fun i ↦ ?_
  rw [NAry.twoSlot_apply]
  split_ifs
  · exact hs₁
  · exact hs₂
  · exact h1

/-- An `n`-ary multiplicative set `S` containing `1` is closed under all natural powers `mpow`. -/
theorem mpow_mem_of_one_mem {S : Set A} (hS : IsNAryMultiplicative S) (h1 : (1 : A) ∈ S)
    {s : A} (hs : s ∈ S) (k : ℕ) : mpow s k ∈ S := by
  induction k with
  | zero => simpa using h1
  | succ k ih => rw [mpow_succ]; exact mulTwo_mem_of_one_mem hS h1 ih hs

private lemma foldr_mulTwo_mem_of_one_mem {S : Set A} (hS : IsNAryMultiplicative S)
    (h1 : (1 : A) ∈ S) (L : List A) (hL : ∀ x ∈ L, x ∈ S) :
    L.foldr mulTwo 1 ∈ S := by
  induction L with
  | nil => exact h1
  | cons a as ih =>
      rw [List.foldr_cons]
      exact mulTwo_mem_of_one_mem hS h1 (hL a List.mem_cons_self)
        (ih fun x hx ↦ hL x (List.mem_cons_of_mem a hx))

private lemma mulTwo_left_comm (x y z : A) :
    mulTwo x (mulTwo y z) = mulTwo y (mulTwo x z) := by
  rw [← mulTwo_assoc, mulTwo_comm x y, mulTwo_assoc]

private lemma mulTwo_hadd (c : A) (v : Fin m → A) :
    (mulTwo c ·) '' NAryHyperAdd.hadd v = NAryHyperAdd.hadd (fun j ↦ mulTwo c (v j)) := by
  have hn : 2 ≤ n := two_le_mul A
  let i₁ : Fin n := ⟨1, by omega⟩
  have hupd : ∀ u : A, Function.update (NAry.oneSlot n c 1) i₁ u = NAry.twoSlot n c u 1 := by
    intro u
    ext j
    rw [NAry.twoSlot_apply]
    rcases eq_or_ne j i₁ with rfl | hj1
    · have hi10 : i₁.val ≠ 0 := by dsimp [i₁]; omega
      simp [i₁, hi10]
    · rw [Function.update_of_ne hj1, NAry.oneSlot_apply]
      have hj1' : j.val ≠ 1 := fun h ↦ hj1 (Fin.ext h)
      split_ifs <;> simp_all
  have hdist := hmul_hadd i₁ (NAry.oneSlot n c 1) v
  have hlhs : (fun u : A ↦ hmul (Function.update (NAry.oneSlot n c 1) i₁ u)) = (mulTwo c ·) := by
    ext u
    rw [hupd u, mulTwo_def]
  have hrhs : (fun k : Fin m ↦ hmul (Function.update (NAry.oneSlot n c 1) i₁ (v k))) =
      fun k : Fin m ↦ mulTwo c (v k) := by
    ext k
    rw [hupd (v k), mulTwo_def]
  rwa [hlhs, hrhs] at hdist

private lemma zero_unique_of_hadd_zero_self {e : A}
    (h0e : NAryHyperAdd.hadd (NAry.oneSlot m (0 : A) e) = {0}) : e = 0 := by
  have hm : 2 ≤ m := two_le_add A
  refine CanonicalNAryHypergroup.zero_unique e fun x ↦ ?_
  let v : Fin (2 * m - 1) → A := fun t ↦ if t.val = 0 then x else if t.val < m then 0 else e
  let i₀ : Fin m := ⟨0, by omega⟩
  let im1 : Fin m := ⟨m - 1, by omega⟩
  have hassoc := CanonicalNAryHypergroup.hadd_assoc i₀ im1 (Fin.mk_lt_mk.mpr (by omega)) v
  have hslice0 : NAry.hyperopAssocSlice i₀ NAryHyperAdd.hadd v =
      NAryHyperAdd.hadd (NAry.oneSlot m x e) := by
    rw [NAry.hyperopAssocSlice_def]
    have hinner : (fun k : Fin m ↦ v ⟨i₀.val + k.val, by omega⟩) = NAry.oneSlot m x 0 := by
      ext k
      rw [NAry.oneSlot_apply]
      have hk : k.val < m := k.isLt
      dsimp only [i₀, v]
      simp only [Nat.zero_add, hk, ↓reduceIte]
    have houter : ∀ y : A, (fun k : Fin m ↦
        if k.val < i₀.val then v ⟨k.val, by omega⟩
        else if k.val = i₀.val then y
        else v ⟨k.val + m - 1, by omega⟩) = NAry.oneSlot m y e := by
      intro y
      ext k
      rw [NAry.oneSlot_apply]
      dsimp only [i₀]
      have hnotlt : ¬ k.val < 0 := Nat.not_lt_zero _
      rcases eq_or_ne k.val 0 with hk0 | hk0
      · simp [hk0]
      · have hne0 : k.val + m - 1 ≠ 0 := by omega
        have hnlt : ¬ k.val + m - 1 < m := by omega
        simp [hnotlt, hk0, v, hne0, hnlt]
    rw [hinner, CanonicalNAryHypergroup.hadd_zero]
    simp_rw [houter]
    ext w
    simp
  have hslice1 : NAry.hyperopAssocSlice im1 NAryHyperAdd.hadd v = {x} := by
    rw [NAry.hyperopAssocSlice_def]
    have hinner : (fun k : Fin m ↦ v ⟨im1.val + k.val, by omega⟩) = NAry.oneSlot m 0 e := by
      ext k
      rw [NAry.oneSlot_apply]
      dsimp only [im1, v]
      have hne0 : (m - 1) + k.val ≠ 0 := by omega
      have hne0' : m - 1 ≠ 0 := by omega
      rcases eq_or_ne k.val 0 with hk0 | hk0
      · have hlt' : m - 1 < m := by omega
        simp [hk0, hne0', hlt']
      · have hnlt : ¬ (m - 1) + k.val < m := by omega
        simp [hk0, hnlt]
    rw [hinner, h0e]
    have houter : (fun k : Fin m ↦
        if k.val < im1.val then v ⟨k.val, by omega⟩
        else if k.val = im1.val then (0 : A)
        else v ⟨k.val + m - 1, by omega⟩) = NAry.oneSlot m x 0 := by
      ext k
      rw [NAry.oneSlot_apply]
      dsimp only [im1]
      have hm1 : m - 1 ≠ 0 := by omega
      rcases eq_or_ne k.val 0 with hk0 | hk0
      · simp [hk0, hm1, v]
      · rcases eq_or_ne k.val (m - 1) with hkm | hkm
        · simp [hkm, hm1]
        · have hlt : k.val < m - 1 := by have := k.isLt; omega
          have hkm' : k.val < m := k.isLt
          simp [hk0, hlt, v, hkm']
    ext w
    simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, exists_eq_left]
    rw [houter, CanonicalNAryHypergroup.hadd_zero, Set.mem_singleton_iff]
  rw [← hslice0, ← hslice1, hassoc]

private lemma exists_mulTwo_eq_of_mem_foldr {L : List A} {w : A} (hw : w ∈ L) :
    ∃ r : A, L.foldr mulTwo 1 = mulTwo r w := by
  induction L with
  | nil => cases hw
  | cons a as ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.mp hw with rfl | hwas
      · exact ⟨as.foldr mulTwo 1, mulTwo_comm w (as.foldr mulTwo 1)⟩
      · obtain ⟨r, hr⟩ := ih hwas
        exact ⟨mulTwo a r, by rw [hr, mulTwo_assoc]⟩

@[instance_reducible]
private def mulTwoCommMonoid (B : Type*) {p q : ℕ} [CommKrasnerMNHyperring B p q] :
    CommMonoid B where
  mul := CommKrasnerMNHyperring.mulTwo
  mul_assoc := CommKrasnerMNHyperring.mulTwo_assoc
  one := 1
  one_mul := CommKrasnerMNHyperring.one_mulTwo
  mul_one := CommKrasnerMNHyperring.mulTwo_one
  mul_comm := CommKrasnerMNHyperring.mulTwo_comm

end MultiplicativeHelpers

/-- Typeclass asserting that every `m`-ary hypersum `NAryHyperAdd.hadd v` in `A` is finite. -/
class FiniteHyperAdd (A : Type*) (m : outParam ℕ) [NAryHyperAdd A m] : Prop where
  /-- Every `m`-ary hypersum in `A` is a finite set. -/
  hadd_finite : ∀ v : Fin m → A, (NAryHyperAdd.hadd v).Finite

/-- Every finite type with an `m`-ary hyperaddition satisfies `FiniteHyperAdd`. -/
instance FiniteHyperAdd.ofFinite (A : Type*) (m : ℕ) [NAryHyperAdd A m] [Finite A] :
    FiniteHyperAdd A m where
  hadd_finite v := Set.toFinite (NAryHyperAdd.hadd v)

/-- Every discrete `(m, n)`-hyperring `DiscreteMN R m n` satisfies `FiniteHyperAdd`. -/
instance DiscreteMN.instFiniteHyperAdd (R : Type*) (m n : ℕ) [AddCommMonoid R] :
    FiniteHyperAdd (DiscreteMN R m n) m where
  hadd_finite v := by
    rw [DiscreteMN.hadd_apply]
    exact Set.finite_singleton _

/-- Typeclass asserting that `S`-torsion on `0`-identities in `A` stabilizes uniformly,
ensuring uniqueness of the scalar additive identity `0 / 1` in `LocalizationMN`. -/
class IsLocalizableZeroUnique {A : Type*} {m n : ℕ} [CommKrasnerMNHyperring A m n]
    (S : Set A) : Prop where
  /-- Uniform `S`-annihilation on `0`-identities. -/
  exists_mulTwo_eq_zero : ∀ a : A,
    (∀ z ∈ NAryHyperAdd.hadd (NAry.oneSlot m 0 a), ∃ u ∈ S, mulTwo u z = 0) →
    ∃ u ∈ S, mulTwo u a = 0

/-- Binary hyperaddition (`m = 2`) unconditionally satisfies `IsLocalizableZeroUnique`. -/
instance IsLocalizableZeroUnique.ofTwo {A : Type*} {n : ℕ}
    [CommKrasnerMNHyperring A 2 n] (S : Set A) :
    IsLocalizableZeroUnique (m := 2) S where
  exists_mulTwo_eq_zero a ha := by
    have hcomp : NAry.oneSlot 2 (0 : A) a ∘ Equiv.swap 0 1 = NAry.oneSlot 2 a 0 := by
      ext j
      rw [Function.comp_apply, NAry.oneSlot_apply, NAry.oneSlot_apply]
      rcases (by omega : j.val = 0 ∨ j.val = 1) with h0 | h1
      · have hj : j = 0 := Fin.ext h0; subst hj; simp
      · have hj : j = 1 := Fin.ext h1; subst hj; simp
    have hsingle : NAryHyperAdd.hadd (NAry.oneSlot 2 (0 : A) a) = {a} := by
      rw [← CanonicalNAryHypergroup.hadd_comm (Equiv.swap 0 1) (NAry.oneSlot 2 (0 : A) a),
        hcomp, CanonicalNAryHypergroup.hadd_zero]
    exact ha a (hsingle ▸ Set.mem_singleton a)

/-- Any `CommKrasnerMNHyperring` with finite hypersums (`FiniteHyperAdd A m`) satisfies
`IsLocalizableZeroUnique` for every `n`-ary multiplicative set `S` containing `1`. -/
theorem isLocalizableZeroUnique_of_finiteHyperAdd {A : Type*} {m n : ℕ}
    [CommKrasnerMNHyperring A m n] [FiniteHyperAdd A m] {S : Set A}
    (hS : IsNAryMultiplicative S) (h1 : (1 : A) ∈ S) :
    IsLocalizableZeroUnique S where
  exists_mulTwo_eq_zero a ha := by
    classical
    let T : Set A := NAryHyperAdd.hadd (NAry.oneSlot m (0 : A) a)
    let F : Finset A := (FiniteHyperAdd.hadd_finite (NAry.oneSlot m (0 : A) a)).toFinset
    have hF : ∀ z ∈ F, ∃ u ∈ S, mulTwo u z = 0 := fun z hz ↦
      ha z ((FiniteHyperAdd.hadd_finite (NAry.oneSlot m (0 : A) a)).mem_toFinset.mp hz)
    choose u huS huz using hF
    let L : List A := F.toList.map fun z ↦ if hz : z ∈ F then u z hz else 0
    let U : A := L.foldr mulTwo 1
    have hUS : ∀ x ∈ L, x ∈ S := by
      intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨z, hzL, rfl⟩
      have hzF : z ∈ F := Finset.mem_toList.mp hzL
      simpa [hzF] using huS z hzF
    have hUz : ∀ z ∈ T, mulTwo U z = 0 := by
      intro z hzT
      have hzF : z ∈ F :=
        (FiniteHyperAdd.hadd_finite (NAry.oneSlot m (0 : A) a)).mem_toFinset.mpr hzT
      have hmem : u z hzF ∈ L := by
        dsimp only [L]
        rw [List.mem_map]
        exact ⟨z, Finset.mem_toList.mpr hzF, by simp [hzF]⟩
      obtain ⟨r, hr⟩ := exists_mulTwo_eq_of_mem_foldr hmem
      dsimp only [U]
      rw [hr, mulTwo_assoc, huz z hzF, mulTwo_zero]
    have h0Ua : NAryHyperAdd.hadd (NAry.oneSlot m (0 : A) (mulTwo U a)) = {0} := by
      have hmap : NAry.oneSlot m (0 : A) (mulTwo U a) =
          fun j ↦ mulTwo U (NAry.oneSlot m (0 : A) a j) := by
        ext j
        rw [NAry.oneSlot_apply, NAry.oneSlot_apply]
        split_ifs
        · exact (mulTwo_zero U).symm
        · rfl
      rw [hmap, ← mulTwo_hadd]
      ext w
      simp only [Set.mem_image, Set.mem_singleton_iff]
      refine ⟨fun ⟨z, hzT, hzw⟩ ↦ hzw ▸ hUz z hzT, ?_⟩
      rintro rfl
      obtain ⟨z, hzT⟩ := CanonicalNAryHypergroup.hadd_nonempty (NAry.oneSlot m (0 : A) a)
      exact ⟨z, hzT, hUz z hzT⟩
    exact ⟨U, foldr_mulTwo_mem_of_one_mem hS h1 L hUS, zero_unique_of_hadd_zero_self h0Ua⟩

/-! ### Section 2: Krasner $(m, n)$-Hyperrings of Fractions (`LocalizationMN`) -/

namespace LocalizationMN

/-- Fraction equivalence relation on `A × S` for an `n`-ary multiplicative set `S`:
`(a₁, s₁) ~ (a₂, s₂)` iff `∃ u ∈ S, mulTwo u (mulTwo a₁ s₂) = mulTwo u (mulTwo a₂ s₁)`. -/
def rel {A : Type*} {m n : ℕ} [CommKrasnerMNHyperring A m n] (S : Set A)
    (p q : A × S) : Prop :=
  ∃ u ∈ S, mulTwo u (mulTwo p.1 q.2.val) = mulTwo u (mulTwo q.1 p.2.val)

/-- Definitional unfolding of `LocalizationMN.rel`. -/
lemma rel_def {A : Type*} {m n : ℕ} [CommKrasnerMNHyperring A m n] (S : Set A)
    (p q : A × S) :
    rel S p q = (∃ u ∈ S, mulTwo u (mulTwo p.1 q.2.val) = mulTwo u (mulTwo q.1 p.2.val)) := rfl

/-- Equivalence characterization of `LocalizationMN.rel`. -/
@[simp, grind =] theorem rel_iff {A : Type*} {m n : ℕ} [CommKrasnerMNHyperring A m n]
    (S : Set A) (p q : A × S) :
    rel S p q ↔ ∃ u ∈ S, mulTwo u (mulTwo p.1 q.2.val) = mulTwo u (mulTwo q.1 p.2.val) := Iff.rfl

/-- Fraction `Setoid` on `A × S` for an `n`-ary multiplicative set `S` containing `1`. -/
def setoid {A : Type*} {m n : ℕ} [CommKrasnerMNHyperring A m n] {S : Set A}
    (hS : IsNAryMultiplicative S) (h1 : (1 : A) ∈ S) : Setoid (A × S) where
  r := rel S
  iseqv :=
    { refl := fun _ ↦ ⟨1, h1, rfl⟩
      symm := fun ⟨u, hu, huv⟩ ↦ ⟨u, hu, huv.symm⟩
      trans := by
        rintro p q r ⟨u, hu, huv⟩ ⟨v, hv, hvw⟩
        refine ⟨mulTwo (mulTwo u v) q.2.val,
          mulTwo_mem_of_one_mem hS h1 (mulTwo_mem_of_one_mem hS h1 hu hv) q.2.property, ?_⟩
        let _ : CommMonoid A :=
          { mul := mulTwo
            mul_assoc := mulTwo_assoc
            one := 1
            one_mul := one_mulTwo
            mul_one := mulTwo_one
            mul_comm := mulTwo_comm }
        change ((u * v) * q.2.val) * (p.1 * r.2.val) = ((u * v) * q.2.val) * (r.1 * p.2.val)
        change u * (p.1 * q.2.val) = u * (q.1 * p.2.val) at huv
        change v * (q.1 * r.2.val) = v * (r.1 * q.2.val) at hvw
        calc ((u * v) * q.2.val) * (p.1 * r.2.val)
            = (v * r.2.val) * (u * (p.1 * q.2.val)) := by ac_rfl
          _ = (v * r.2.val) * (u * (q.1 * p.2.val)) := by rw [huv]
          _ = (u * p.2.val) * (v * (q.1 * r.2.val)) := by ac_rfl
          _ = (u * p.2.val) * (v * (r.1 * q.2.val)) := by rw [hvw]
          _ = ((u * v) * q.2.val) * (r.1 * p.2.val) := by ac_rfl }

end LocalizationMN

/-- Krasner `(m, n)`-hyperring of fractions `S⁻¹ A` at an `n`-ary multiplicative set `S`
containing `1`. -/
def LocalizationMN {A : Type*} {m n : ℕ} [CommKrasnerMNHyperring A m n] {S : Set A}
    (hS : IsNAryMultiplicative S) (h1 : (1 : A) ∈ S) : Type _ :=
  Quotient (LocalizationMN.setoid hS h1)

namespace LocalizationMN

section Operations
variable {A : Type*} {m n : ℕ} [CommKrasnerMNHyperring A m n]
variable {S : Set A} (hS : IsNAryMultiplicative S) (h1 : (1 : A) ∈ S)

/-- Canonical fraction constructor `a / s` in `LocalizationMN hS h1`. -/
def mk (a : A) (s : S) : LocalizationMN hS h1 :=
  Quotient.mk (setoid hS h1) (a, s)

/-- Equivalence of two fractions in `LocalizationMN hS h1`. -/
@[simp, grind =] theorem mk_eq_mk_iff {a₁ a₂ : A} {s₁ s₂ : S} :
    mk hS h1 a₁ s₁ = mk hS h1 a₂ s₂ ↔
      ∃ u ∈ S, mulTwo u (mulTwo a₁ s₂.val) = mulTwo u (mulTwo a₂ s₁.val) :=
  Quotient.eq (r := setoid hS h1)

/-- Induction principle on `LocalizationMN hS h1`. -/
@[elab_as_elim]
theorem ind {P : LocalizationMN hS h1 → Prop}
    (h : ∀ (a : A) (s : S), P (mk hS h1 a s)) (x : LocalizationMN hS h1) : P x :=
  Quotient.ind (fun p ↦ h p.1 p.2) x

/-- Additive scalar identity `0 / 1` on `LocalizationMN hS h1`. -/
instance instZero : Zero (LocalizationMN hS h1) where
  zero := mk hS h1 0 ⟨1, h1⟩

/-- Definitional equation for `0` in `LocalizationMN hS h1`. -/
theorem zero_eq_mk : (0 : LocalizationMN hS h1) = mk hS h1 0 ⟨1, h1⟩ := rfl

/-- Zero numerator gives `0` regardless of denominator. -/
@[simp] theorem mk_zero_eq (s : S) : mk hS h1 0 s = 0 := by
  rw [zero_eq_mk, mk_eq_mk_iff]
  exact ⟨1, h1, by simp⟩

/-- Criterion for a fraction `mk hS h1 a s` to vanish. -/
theorem mk_eq_zero_iff (a : A) (s : S) :
    mk hS h1 a s = 0 ↔ ∃ u ∈ S, mulTwo u a = 0 := by
  rw [zero_eq_mk, mk_eq_mk_iff]
  simp

/-- Multiplicative identity `1 / 1` on `LocalizationMN hS h1`. -/
instance instOne : One (LocalizationMN hS h1) where
  one := mk hS h1 1 ⟨1, h1⟩

/-- Definitional equation for `1` in `LocalizationMN hS h1`. -/
theorem one_eq_mk : (1 : LocalizationMN hS h1) = mk hS h1 1 ⟨1, h1⟩ := rfl

/-- Equal numerator and denominator in `S` equal `1`. -/
@[simp] theorem mk_self_eq_one (s : S) : mk hS h1 s.val s = 1 := by
  rw [one_eq_mk, mk_eq_mk_iff]
  exact ⟨1, h1, by simp⟩

/-- Negation `-(a / s) = (-a) / s` on `LocalizationMN hS h1`. -/
instance instNeg : Neg (LocalizationMN hS h1) where
  neg := Quotient.lift (fun p ↦ mk hS h1 (-p.1) p.2) fun p q hpq ↦ by
    rcases hpq with ⟨u, hu, huv⟩
    rw [mk_eq_mk_iff]
    refine ⟨u, hu, ?_⟩
    rw [neg_mulTwo, mulTwo_neg, neg_mulTwo, mulTwo_neg, huv]

/-- Negation of a fraction `mk hS h1 a s`. -/
@[simp, grind =] theorem neg_mk (a : A) (s : S) :
    -mk hS h1 a s = mk hS h1 (-a) s := rfl

end Operations

private lemma finset_prod_mulTwo_mem {A : Type*} {m n : ℕ} [CommKrasnerMNHyperring A m n]
    {S : Set A} (hS : IsNAryMultiplicative S) (h1 : (1 : A) ∈ S) {ι : Type*}
    (t : Finset ι) {f : ι → A} (hf : ∀ i ∈ t, f i ∈ S) :
    @Finset.prod ι A (mulTwoCommMonoid A) t f ∈ S := by
  classical
  let _ : CommMonoid A := mulTwoCommMonoid A
  induction t using Finset.induction_on with
  | empty => simpa using h1
  | @insert a s has ih =>
      rw [Finset.prod_insert has]
      exact mulTwo_mem_of_one_mem hS h1 (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

section Operations
variable {A : Type*} {m n : ℕ} [CommKrasnerMNHyperring A m n]
variable {S : Set A} (hS : IsNAryMultiplicative S) (h1 : (1 : A) ∈ S)

/-- Any finite tuple of fractions in `LocalizationMN hS h1` admits a common denominator `d : S`. -/
theorem exists_common_denom (k : ℕ) (v : Fin k → LocalizationMN hS h1) :
    ∃ (a : Fin k → A) (d : S), ∀ i, v i = mk hS h1 (a i) d := by
  classical
  have hrep : ∀ i : Fin k, ∃ p : A × S, v i = mk hS h1 p.1 p.2 := fun i ↦
    ind hS h1 (fun a s ↦ ⟨(a, s), rfl⟩) (v i)
  choose p hp using hrep
  let _ : CommMonoid A := mulTwoCommMonoid A
  let dVal : A := Finset.univ.prod fun j ↦ (p j).2.val
  have hd : dVal ∈ S := finset_prod_mulTwo_mem hS h1 Finset.univ (fun j _ ↦ (p j).2.property)
  let d : S := ⟨dVal, hd⟩
  let a : Fin k → A := fun i ↦
    mulTwo (p i).1 (∏ j ∈ Finset.univ.erase i, (p j).2.val)
  refine ⟨a, d, fun i ↦ ?_⟩
  rw [hp i, mk_eq_mk_iff]
  refine ⟨1, h1, ?_⟩
  have hfac : (p i).2.val * ∏ j ∈ Finset.univ.erase i, (p j).2.val = dVal :=
    Finset.mul_prod_erase Finset.univ (fun j ↦ (p j).2.val) (Finset.mem_univ i)
  change 1 * ((p i).1 * dVal) =
    1 * (((p i).1 * ∏ j ∈ Finset.univ.erase i, (p j).2.val) * (p i).2.val)
  rw [← hfac]
  ac_rfl

/-- `m`-ary hyperaddition on `LocalizationMN hS h1`. -/
instance instNAryHyperAdd : NAryHyperAdd (LocalizationMN hS h1) m where
  hadd v :=
    {w | ∃ (a : Fin m → A) (d : S) (z : A),
      (∀ i, v i = mk hS h1 (a i) d) ∧ z ∈ NAryHyperAdd.hadd a ∧ w = mk hS h1 z d}

private lemma hadd_eq_common_denom_aux (a a' : Fin m → A) (d d' : S)
    (heq : ∀ i, mk hS h1 (a i) d = mk hS h1 (a' i) d') {z : A} (hz : z ∈ NAryHyperAdd.hadd a) :
    ∃ z' ∈ NAryHyperAdd.hadd a', mk hS h1 z d = mk hS h1 z' d' := by
  classical
  have hrep : ∀ i : Fin m, ∃ u ∈ S,
      mulTwo u (mulTwo (a i) d'.val) = mulTwo u (mulTwo (a' i) d.val) :=
    fun i ↦ (mk_eq_mk_iff hS h1).mp (heq i)
  choose u huS huv using hrep
  let _ : CommMonoid A := mulTwoCommMonoid A
  let U : A := ∏ i : Fin m, u i
  have hUS : U ∈ S := finset_prod_mulTwo_mem hS h1 Finset.univ fun i _ ↦ huS i
  have hUa : ∀ i : Fin m, mulTwo (mulTwo U d'.val) (a i) = mulTwo (mulTwo U d.val) (a' i) := by
    intro i
    let R : A := ∏ j ∈ Finset.univ.erase i, u j
    have hUfac : u i * R = U := Finset.mul_prod_erase Finset.univ u (Finset.mem_univ i)
    change (U * d'.val) * a i = (U * d.val) * a' i
    have hi := huv i
    change u i * (a i * d'.val) = u i * (a' i * d.val) at hi
    calc (U * d'.val) * a i = R * (u i * (a i * d'.val)) := by rw [← hUfac]; ac_rfl
      _ = R * (u i * (a' i * d.val)) := by rw [hi]
      _ = (U * d.val) * a' i := by rw [← hUfac]; ac_rfl
  have hz' : mulTwo (mulTwo U d'.val) z ∈
      (mulTwo (mulTwo U d.val) ·) '' NAryHyperAdd.hadd a' := by
    rw [mulTwo_hadd, show (fun j ↦ mulTwo (mulTwo U d.val) (a' j)) =
      fun j ↦ mulTwo (mulTwo U d'.val) (a j) from (funext hUa).symm, ← mulTwo_hadd]
    exact ⟨z, hz, rfl⟩
  rcases hz' with ⟨z', hz'mem, hzz'⟩
  refine ⟨z', hz'mem, (mk_eq_mk_iff hS h1).mpr ⟨U, hUS, ?_⟩⟩
  change U * (z * d'.val) = U * (z' * d.val)
  change (U * d.val) * z' = (U * d'.val) * z at hzz'
  calc U * (z * d'.val) = (U * d'.val) * z := by ac_rfl
    _ = (U * d.val) * z' := hzz'.symm
    _ = U * (z' * d.val) := by ac_rfl

/-- Membership in `NAryHyperAdd.hadd v` when `v` is placed over a common denominator `d`. -/
theorem mem_hadd_mk_common_denom (a : Fin m → A) (d : S) (w : LocalizationMN hS h1) :
    w ∈ NAryHyperAdd.hadd (fun i ↦ mk hS h1 (a i) d) ↔
      ∃ z ∈ NAryHyperAdd.hadd a, w = mk hS h1 z d := by
  refine ⟨?_, fun ⟨z, hz, hw⟩ ↦ ⟨a, d, z, fun _ ↦ rfl, hz, hw⟩⟩
  rintro ⟨a₀, d₀, z₀, hv, hz₀, rfl⟩
  obtain ⟨z, hz, hzeq⟩ := hadd_eq_common_denom_aux hS h1 a₀ a d₀ d (fun i ↦ (hv i).symm) hz₀
  exact ⟨z, hz, hzeq⟩

/-- Set-image evaluation of `NAryHyperAdd.hadd` over a common denominator `d`. -/
theorem hadd_mk_common_denom (a : Fin m → A) (d : S) :
    NAryHyperAdd.hadd (fun i ↦ mk hS h1 (a i) d) =
      (fun z ↦ mk hS h1 z d) '' NAryHyperAdd.hadd a := by
  ext w
  rw [mem_hadd_mk_common_denom]
  exact ⟨fun ⟨z, hz, hw⟩ ↦ ⟨z, hz, hw.symm⟩, fun ⟨z, hz, hw⟩ ↦ ⟨z, hz, hw.symm⟩⟩

/-- `n`-ary multiplication on `LocalizationMN hS h1`. -/
noncomputable def hmul (v : Fin n → LocalizationMN hS h1) : LocalizationMN hS h1 :=
  mk hS h1 (CommKrasnerMNHyperring.hmul fun i ↦ (Quotient.out (v i)).1)
    ⟨CommKrasnerMNHyperring.hmul fun i ↦ (Quotient.out (v i)).2.val,
      hS.2 _ fun i ↦ (Quotient.out (v i)).2.property⟩

/-- Evaluation of `LocalizationMN.hmul` on fractions `mk hS h1 (a i) (s i)`. -/
@[simp] theorem hmul_mk (a : Fin n → A) (s : Fin n → S) :
    hmul hS h1 (fun i ↦ mk hS h1 (a i) (s i)) =
      mk hS h1 (CommKrasnerMNHyperring.hmul a)
        ⟨CommKrasnerMNHyperring.hmul fun i ↦ (s i).val, hS.2 _ fun i ↦ (s i).property⟩ := by
  classical
  let p : Fin n → A × S := fun i ↦ Quotient.out (mk hS h1 (a i) (s i))
  have hp : ∀ i : Fin n, ∃ u ∈ S,
      mulTwo u (mulTwo (p i).1 (s i).val) = mulTwo u (mulTwo (a i) (p i).2.val) := fun i ↦ by
    refine (mk_eq_mk_iff hS h1).mp ?_
    exact Quotient.out_eq (mk hS h1 (a i) (s i))
  choose u huS huv using hp
  have hUn : CommKrasnerMNHyperring.hmul u ∈ S := hS.2 u huS
  rw [hmul, mk_eq_mk_iff]
  refine ⟨CommKrasnerMNHyperring.hmul u, hUn, ?_⟩
  change mulTwo (CommKrasnerMNHyperring.hmul u)
      (mulTwo (CommKrasnerMNHyperring.hmul fun i ↦ (p i).1)
        (CommKrasnerMNHyperring.hmul fun i ↦ (s i).val)) =
    mulTwo (CommKrasnerMNHyperring.hmul u)
      (mulTwo (CommKrasnerMNHyperring.hmul a)
        (CommKrasnerMNHyperring.hmul fun i ↦ (p i).2.val))
  rw [← hmul_mulTwo, ← hmul_mulTwo, ← hmul_mulTwo, ← hmul_mulTwo]
  exact congrArg CommKrasnerMNHyperring.hmul (funext fun i ↦ huv i)

/-- Binary multiplication `mulTwo` on `LocalizationMN hS h1` induced by `LocalizationMN.hmul`. -/
noncomputable def mulTwo (x y : LocalizationMN hS h1) : LocalizationMN hS h1 :=
  hmul hS h1 (NAry.twoSlot n x y 1)

/-- Definitional unfolding of `LocalizationMN.mulTwo`. -/
lemma mulTwo_def (x y : LocalizationMN hS h1) :
    mulTwo hS h1 x y = hmul hS h1 (NAry.twoSlot n x y 1) := rfl

/-- Evaluation of `LocalizationMN.mulTwo` on fractions `mk hS h1 a s` and `mk hS h1 b t`. -/
@[simp] theorem mulTwo_mk (a b : A) (s t : S) :
    mulTwo hS h1 (mk hS h1 a s) (mk hS h1 b t) =
      mk hS h1 (CommKrasnerMNHyperring.mulTwo a b)
        ⟨CommKrasnerMNHyperring.mulTwo s.val t.val, mulTwo_mem_of_one_mem hS h1 s.property
            t.property⟩ := by
  have hfun : NAry.twoSlot n (mk hS h1 a s) (mk hS h1 b t) 1 =
      fun i ↦ mk hS h1 (NAry.twoSlot n a b 1 i) (NAry.twoSlot n s t ⟨1, h1⟩ i) := by
    ext i
    rw [NAry.twoSlot_apply, NAry.twoSlot_apply, NAry.twoSlot_apply]
    split_ifs <;> rfl
  rw [mulTwo_def, hfun, hmul_mk, ← CommKrasnerMNHyperring.mulTwo_def]
  congr 1
  apply Subtype.ext
  change CommKrasnerMNHyperring.hmul (fun i ↦ (NAry.twoSlot n s t ⟨1, h1⟩ i).val) =
    CommKrasnerMNHyperring.mulTwo s.val t.val
  rw [CommKrasnerMNHyperring.mulTwo_def]
  refine congrArg CommKrasnerMNHyperring.hmul (funext fun i ↦ ?_)
  rw [NAry.twoSlot_apply, NAry.twoSlot_apply]
  split_ifs <;> rfl

private lemma hadd_assoc_loc (i j : Fin m) (hij : i < j)
    (v : Fin (2 * m - 1) → LocalizationMN hS h1) :
    NAry.hyperopAssocSlice i NAryHyperAdd.hadd v =
      NAry.hyperopAssocSlice j NAryHyperAdd.hadd v := by
  obtain ⟨a, d, hv⟩ := exists_common_denom hS h1 (2 * m - 1) v
  have hvfun : v = fun t ↦ mk hS h1 (a t) d := funext hv
  have hslice : ∀ idx : Fin m,
      NAry.hyperopAssocSlice idx NAryHyperAdd.hadd v =
        (fun z ↦ mk hS h1 z d) '' NAry.hyperopAssocSlice idx NAryHyperAdd.hadd a := by
    intro idx
    rw [NAry.hyperopAssocSlice_def, hvfun]
    have hinner : NAryHyperAdd.hadd (fun k : Fin m ↦ mk hS h1 (a ⟨idx.val + k.val, by omega⟩) d) =
        (fun y₀ ↦ mk hS h1 y₀ d) ''
          NAryHyperAdd.hadd (fun k : Fin m ↦ a ⟨idx.val + k.val, by omega⟩) :=
      hadd_mk_common_denom hS h1 _ d
    rw [hinner]
    ext w
    simp only [Set.mem_iUnion, Set.mem_image, exists_prop, NAry.hyperopAssocSlice_def]
    constructor
    · rintro ⟨y, ⟨y₀, hy₀, rfl⟩, hw⟩
      have houter : (fun k : Fin m ↦
          if k.val < idx.val then mk hS h1 (a ⟨k.val, by omega⟩) d
          else if k.val = idx.val then mk hS h1 y₀ d
          else mk hS h1 (a ⟨k.val + m - 1, by omega⟩) d) =
          fun k : Fin m ↦ mk hS h1 (if k.val < idx.val then a ⟨k.val, by omega⟩
            else if k.val = idx.val then y₀
            else a ⟨k.val + m - 1, by omega⟩) d := by
        ext k; split_ifs <;> rfl
      rw [houter, mem_hadd_mk_common_denom] at hw
      rcases hw with ⟨z₀, hz₀, rfl⟩
      exact ⟨z₀, ⟨y₀, hy₀, hz₀⟩, rfl⟩
    · rintro ⟨z₀, ⟨y₀, hy₀, hz₀⟩, rfl⟩
      refine ⟨mk hS h1 y₀ d, ⟨y₀, hy₀, rfl⟩, ?_⟩
      have houter : (fun k : Fin m ↦
          if k.val < idx.val then mk hS h1 (a ⟨k.val, by omega⟩) d
          else if k.val = idx.val then mk hS h1 y₀ d
          else mk hS h1 (a ⟨k.val + m - 1, by omega⟩) d) =
          fun k : Fin m ↦ mk hS h1 (if k.val < idx.val then a ⟨k.val, by omega⟩
            else if k.val = idx.val then y₀
            else a ⟨k.val + m - 1, by omega⟩) d := by
        ext k; split_ifs <;> rfl
      rw [houter, mem_hadd_mk_common_denom]
      exact ⟨z₀, hz₀, rfl⟩
  rw [hslice i, hslice j, CanonicalNAryHypergroup.hadd_assoc i j hij a]

private lemma hadd_rev_loc {x : LocalizationMN hS h1} {v : Fin m → LocalizationMN hS h1}
    (hx : x ∈ NAryHyperAdd.hadd v) (i : Fin m) :
    v i ∈ NAryHyperAdd.hadd (Function.update (fun j ↦ -v j) i x) := by
  let w : Fin (m + 1) → LocalizationMN hS h1 := fun k ↦
    if h : k.val < m then v ⟨k.val, h⟩ else x
  obtain ⟨c, d, hw⟩ := exists_common_denom hS h1 (m + 1) w
  let a : Fin m → A := fun j ↦ c ⟨j.val, by omega⟩
  let x₀ : A := c ⟨m, by omega⟩
  have hv : v = fun j ↦ mk hS h1 (a j) d := funext fun j ↦ by
    have := hw ⟨j.val, by omega⟩
    simpa [w, j.isLt, a] using this
  have hx0 : x = mk hS h1 x₀ d := by
    have := hw ⟨m, by omega⟩
    simpa [w, x₀] using this
  rw [hv, mem_hadd_mk_common_denom] at hx
  rcases hx with ⟨z, hz, hxz⟩
  rw [hx0, mk_eq_mk_iff] at hxz
  rcases hxz with ⟨u, huS, huz⟩
  change CommKrasnerMNHyperring.mulTwo u (CommKrasnerMNHyperring.mulTwo x₀ d.val) =
    CommKrasnerMNHyperring.mulTwo u (CommKrasnerMNHyperring.mulTwo z d.val) at huz
  let c₀ : A := CommKrasnerMNHyperring.mulTwo u d.val
  have hc₀ : c₀ ∈ S := mulTwo_mem_of_one_mem hS h1 huS d.property
  let cd : S := ⟨CommKrasnerMNHyperring.mulTwo c₀ d.val, mulTwo_mem_of_one_mem hS h1 hc₀ d.property⟩
  have huvz : CommKrasnerMNHyperring.mulTwo c₀ x₀ ∈
      NAryHyperAdd.hadd (fun j ↦ CommKrasnerMNHyperring.mulTwo c₀ (a j)) := by
    rw [← mulTwo_hadd]
    refine ⟨z, hz, ?_⟩
    let _ : CommMonoid A :=
      { mul := CommKrasnerMNHyperring.mulTwo
        mul_assoc := CommKrasnerMNHyperring.mulTwo_assoc
        one := 1
        one_mul := CommKrasnerMNHyperring.one_mulTwo
        mul_one := CommKrasnerMNHyperring.mulTwo_one
        mul_comm := CommKrasnerMNHyperring.mulTwo_comm }
    change (u * d.val) * z = (u * d.val) * x₀
    change u * (x₀ * d.val) = u * (z * d.val) at huz
    calc (u * d.val) * z = u * (z * d.val) := by ac_rfl
      _ = u * (x₀ * d.val) := huz.symm
      _ = (u * d.val) * x₀ := by ac_rfl
  have hrev := CanonicalNAryHypergroup.hadd_rev huvz i
  have mk_scale : ∀ y : A, mk hS h1 y d = mk hS h1 (CommKrasnerMNHyperring.mulTwo c₀ y) cd := by
    intro y
    rw [mk_eq_mk_iff]
    refine ⟨1, h1, ?_⟩
    let _ : CommMonoid A :=
      { mul := CommKrasnerMNHyperring.mulTwo
        mul_assoc := CommKrasnerMNHyperring.mulTwo_assoc
        one := 1
        one_mul := CommKrasnerMNHyperring.one_mulTwo
        mul_one := CommKrasnerMNHyperring.mulTwo_one
        mul_comm := CommKrasnerMNHyperring.mulTwo_comm }
    change 1 * (y * (c₀ * d.val)) = 1 * ((c₀ * y) * d.val)
    ac_rfl
  have huv_eq : v i = mk hS h1 (CommKrasnerMNHyperring.mulTwo c₀ (a i)) cd := by
    rw [hv]
    exact mk_scale (a i)
  have hupd_eq : Function.update (fun j ↦ -v j) i x = fun j ↦
      mk hS h1 (Function.update (fun j ↦ -CommKrasnerMNHyperring.mulTwo c₀ (a j)) i
        (CommKrasnerMNHyperring.mulTwo c₀ x₀) j) cd := by
    ext j
    rcases eq_or_ne j i with rfl | hj
    · simp only [Function.update_self, hx0]
      exact mk_scale x₀
    · simp only [Function.update_of_ne hj, hv, neg_mk]
      rw [mk_scale (-a j), CommKrasnerMNHyperring.mulTwo_neg]
  rw [huv_eq, hupd_eq, mem_hadd_mk_common_denom]
  exact ⟨_, hrev, rfl⟩

private lemma hmul_assoc_loc (i j : Fin n) (hij : i < j)
    (v : Fin (2 * n - 1) → LocalizationMN hS h1) :
    NAry.opAssocSlice i (hmul hS h1) v = NAry.opAssocSlice j (hmul hS h1) v := by
  let a : Fin (2 * n - 1) → A := fun t ↦ (Quotient.out (v t)).1
  let s : Fin (2 * n - 1) → S := fun t ↦ (Quotient.out (v t)).2
  have hv : v = fun t ↦ mk hS h1 (a t) (s t) := funext fun t ↦
    (Quotient.out_eq (v t)).symm
  have hslice : ∀ idx : Fin n,
      NAry.opAssocSlice idx (hmul hS h1) v =
        mk hS h1 (NAry.opAssocSlice idx CommKrasnerMNHyperring.hmul a)
          ⟨NAry.opAssocSlice idx CommKrasnerMNHyperring.hmul (fun t ↦ (s t).val), by
            rw [NAry.opAssocSlice_def]
            exact hS.2 _ fun k ↦ by
              split_ifs
              · exact (s _).property
              · exact hS.2 _ fun r ↦ (s _).property
              · exact (s _).property⟩ := by
    intro idx
    rw [NAry.opAssocSlice_def, hv]
    have hinner : hmul hS h1 (fun r : Fin n ↦ mk hS h1 (a ⟨idx.val + r.val, by omega⟩)
          (s ⟨idx.val + r.val, by omega⟩)) =
        mk hS h1 (CommKrasnerMNHyperring.hmul fun r : Fin n ↦ a ⟨idx.val + r.val, by omega⟩)
          ⟨CommKrasnerMNHyperring.hmul fun r : Fin n ↦ (s ⟨idx.val + r.val, by omega⟩).val,
            hS.2 _ fun r ↦ (s _).property⟩ :=
      hmul_mk hS h1 _ _
    rw [hinner]
    let a' : Fin n → A := fun k ↦
      if k.val < idx.val then a ⟨k.val, by omega⟩
      else if k.val = idx.val then
        CommKrasnerMNHyperring.hmul fun r : Fin n ↦ a ⟨idx.val + r.val, by omega⟩
      else a ⟨k.val + n - 1, by omega⟩
    let s' : Fin n → S := fun k ↦
      if k.val < idx.val then s ⟨k.val, by omega⟩
      else if k.val = idx.val then
        ⟨CommKrasnerMNHyperring.hmul fun r : Fin n ↦ (s ⟨idx.val + r.val, by omega⟩).val,
          hS.2 _ fun r ↦ (s _).property⟩
      else s ⟨k.val + n - 1, by omega⟩
    have houter : (fun k : Fin n ↦
        if k.val < idx.val then mk hS h1 (a ⟨k.val, by omega⟩) (s ⟨k.val, by omega⟩)
        else if k.val = idx.val then
          mk hS h1 (CommKrasnerMNHyperring.hmul fun r : Fin n ↦ a ⟨idx.val + r.val, by omega⟩)
            ⟨CommKrasnerMNHyperring.hmul fun r : Fin n ↦ (s ⟨idx.val + r.val, by omega⟩).val,
              hS.2 _ fun r ↦ (s _).property⟩
        else mk hS h1 (a ⟨k.val + n - 1, by omega⟩) (s ⟨k.val + n - 1, by omega⟩)) =
        fun k : Fin n ↦ mk hS h1 (a' k) (s' k) := by
      ext k; dsimp only [a', s']; split_ifs <;> rfl
    rw [houter, hmul_mk]
    congr 1
    apply Subtype.ext
    dsimp only [s']
    rw [NAry.opAssocSlice_def]
    refine congrArg CommKrasnerMNHyperring.hmul (funext fun k ↦ ?_)
    split_ifs <;> rfl
  rw [hslice i, hslice j]
  congr 1
  · exact CommKrasnerMNHyperring.hmul_assoc i j hij a
  · apply Subtype.ext
    exact CommKrasnerMNHyperring.hmul_assoc i j hij (fun t ↦ (s t).val)

private lemma hmul_hadd_loc (i : Fin n) (a : Fin n → LocalizationMN hS h1)
    (x : Fin m → LocalizationMN hS h1) :
    (fun u ↦ hmul hS h1 (Function.update a i u)) '' NAryHyperAdd.hadd x =
      NAryHyperAdd.hadd (fun k : Fin m ↦ hmul hS h1 (Function.update a i (x k))) := by
  let a₀ : Fin n → A := fun r ↦ (Quotient.out (a r)).1
  let s : Fin n → S := fun r ↦ (Quotient.out (a r)).2
  have ha : a = fun r ↦ mk hS h1 (a₀ r) (s r) := funext fun r ↦ (Quotient.out_eq (a r)).symm
  obtain ⟨x₀, d, hx⟩ := exists_common_denom hS h1 m x
  have hxfun : x = fun k ↦ mk hS h1 (x₀ k) d := funext hx
  let sProd : S :=
    ⟨CommKrasnerMNHyperring.hmul (Function.update (fun r ↦ (s r).val) i d.val),
      hS.2 _ fun r ↦ by
        rcases eq_or_ne r i with rfl | hr
        · simp [d.property]
        · simp [hr, (s r).property]⟩
  have hupd_eq : ∀ u₀ : A,
      hmul hS h1 (Function.update a i (mk hS h1 u₀ d)) =
        mk hS h1 (CommKrasnerMNHyperring.hmul (Function.update a₀ i u₀)) sProd := by
    intro u₀
    have hfun : Function.update a i (mk hS h1 u₀ d) =
        fun r ↦ mk hS h1 (Function.update a₀ i u₀ r) (Function.update s i d r) := by
      ext r
      rcases eq_or_ne r i with rfl | hr
      · simp
      · simp [hr, ha]
    rw [hfun, hmul_mk]
    congr 1
    apply Subtype.ext
    refine congrArg CommKrasnerMNHyperring.hmul (funext fun r ↦ ?_)
    rcases eq_or_ne r i with rfl | hr
    · simp
    · simp [hr]
  rw [hxfun, hadd_mk_common_denom]
  have hrhs_fun : (fun k : Fin m ↦ hmul hS h1 (Function.update a i (mk hS h1 (x₀ k) d))) =
      fun k : Fin m ↦ mk hS h1 (CommKrasnerMNHyperring.hmul (Function.update a₀ i (x₀ k))) sProd :=
    funext fun k ↦ hupd_eq (x₀ k)
  rw [hrhs_fun, hadd_mk_common_denom]
  ext w
  simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨u₀, hu₀, rfl⟩, hw⟩
    rw [hupd_eq u₀] at hw
    have him : CommKrasnerMNHyperring.hmul (Function.update a₀ i u₀) ∈
        NAryHyperAdd.hadd (fun k ↦ CommKrasnerMNHyperring.hmul (Function.update a₀ i (x₀ k))) := by
      rw [← CommKrasnerMNHyperring.hmul_hadd i a₀ x₀]
      exact ⟨u₀, hu₀, rfl⟩
    exact ⟨_, him, hw⟩
  · rintro ⟨z, hz, rfl⟩
    rw [← CommKrasnerMNHyperring.hmul_hadd i a₀ x₀] at hz
    rcases hz with ⟨u₀, hu₀, rfl⟩
    exact ⟨mk hS h1 u₀ d, ⟨u₀, hu₀, rfl⟩, hupd_eq u₀⟩

/-- Canonical `CommKrasnerMNHyperring` instance on `LocalizationMN hS h1` whenever
`[IsLocalizableZeroUnique S]` holds. -/
noncomputable instance instCommKrasnerMNHyperring [IsLocalizableZeroUnique S] :
    CommKrasnerMNHyperring (LocalizationMN hS h1) m n where
  two_le_add := CanonicalNAryHypergroup.two_le_add A
  hadd_nonempty v := by
    obtain ⟨a, d, hv⟩ := exists_common_denom hS h1 m v
    obtain ⟨z, hz⟩ := CanonicalNAryHypergroup.hadd_nonempty a
    exact ⟨mk hS h1 z d, funext hv ▸ (mem_hadd_mk_common_denom hS h1 a d _).mpr ⟨z, hz, rfl⟩⟩
  hadd_assoc i j hij v := by exact hadd_assoc_loc hS h1 i j hij v
  hadd_comm σ v := by
    obtain ⟨a, d, hv⟩ := exists_common_denom hS h1 m v
    have hvfun : v = fun i ↦ mk hS h1 (a i) d := funext hv
    have hvcomp : v ∘ σ = fun i ↦ mk hS h1 (a (σ i)) d := funext fun i ↦ hv (σ i)
    rw [hvcomp, hvfun, hadd_mk_common_denom, hadd_mk_common_denom]
    exact congrArg ((fun z ↦ mk hS h1 z d) '' ·) (CanonicalNAryHypergroup.hadd_comm σ a)
  hadd_zero x := by
    refine ind hS h1 (fun a d ↦ ?_) x
    have hone : NAry.oneSlot m (mk hS h1 a d) (0 : LocalizationMN hS h1) =
        fun i ↦ mk hS h1 (NAry.oneSlot m a 0 i) d := by
      ext i
      rw [NAry.oneSlot_apply, NAry.oneSlot_apply]
      split_ifs
      · rfl
      · exact (mk_zero_eq hS h1 d).symm
    rw [hone, hadd_mk_common_denom, CanonicalNAryHypergroup.hadd_zero, Set.image_singleton]
  zero_unique e he := by
    refine ind hS h1 (fun a d h ↦ ?_) e he
    have h0 := h 0
    have hone : NAry.oneSlot m (0 : LocalizationMN hS h1) (mk hS h1 a d) =
        fun i ↦ mk hS h1 (NAry.oneSlot m 0 a i) d := by
      ext i
      rw [NAry.oneSlot_apply, NAry.oneSlot_apply]
      split_ifs
      · exact (mk_zero_eq hS h1 d).symm
      · rfl
    rw [hone, hadd_mk_common_denom] at h0
    have ha : ∀ z ∈ NAryHyperAdd.hadd (NAry.oneSlot m (0 : A) a),
        ∃ u ∈ S, CommKrasnerMNHyperring.mulTwo u z = 0 := by
      intro z hz
      have hmem : mk hS h1 z d ∈ ({0} : Set (LocalizationMN hS h1)) :=
        h0 ▸ ⟨z, hz, rfl⟩
      rw [Set.mem_singleton_iff, mk_eq_zero_iff] at hmem
      exact hmem
    exact (mk_eq_zero_iff hS h1 a d).mpr (IsLocalizableZeroUnique.exists_mulTwo_eq_zero a ha)
  zero_mem_hadd_neg x := by
    refine ind hS h1 (fun a d ↦ ?_) x
    have htwo : NAry.twoSlot m (mk hS h1 a d) (-mk hS h1 a d) 0 =
        fun i ↦ mk hS h1 (NAry.twoSlot m a (-a) 0 i) d := by
      ext i
      rw [NAry.twoSlot_apply, NAry.twoSlot_apply]
      split_ifs
      · rfl
      · exact neg_mk hS h1 a d
      · exact (mk_zero_eq hS h1 d).symm
    rw [htwo, mem_hadd_mk_common_denom]
    exact ⟨0, CanonicalNAryHypergroup.zero_mem_hadd_neg a, (mk_zero_eq hS h1 d).symm⟩
  neg_unique x y h := by
    obtain ⟨c, d, hxy⟩ := exists_common_denom hS h1 2 ![x, y]
    have hx : x = mk hS h1 (c 0) d := hxy 0
    have hy : y = mk hS h1 (c 1) d := hxy 1
    have htwo : NAry.twoSlot m x y 0 =
        fun i ↦ mk hS h1 (NAry.twoSlot m (c 0) (c 1) 0 i) d := by
      ext i
      rw [NAry.twoSlot_apply, NAry.twoSlot_apply]
      split_ifs
      · exact hx
      · exact hy
      · exact (mk_zero_eq hS h1 d).symm
    rw [htwo, mem_hadd_mk_common_denom] at h
    rcases h with ⟨z, hz, hz0⟩
    obtain ⟨u, huS, huz⟩ := (mk_eq_zero_iff hS h1 z d).mp hz0.symm
    have h0mem : (0 : A) ∈ NAryHyperAdd.hadd
        (NAry.twoSlot m (CommKrasnerMNHyperring.mulTwo u (c 0))
          (CommKrasnerMNHyperring.mulTwo u (c 1)) 0) := by
      have hmap : NAry.twoSlot m (CommKrasnerMNHyperring.mulTwo u (c 0))
            (CommKrasnerMNHyperring.mulTwo u (c 1)) 0 =
          fun j ↦ CommKrasnerMNHyperring.mulTwo u (NAry.twoSlot m (c 0) (c 1) 0 j) := by
        ext j
        rw [NAry.twoSlot_apply, NAry.twoSlot_apply]
        split_ifs
        · rfl
        · rfl
        · exact (CommKrasnerMNHyperring.mulTwo_zero u).symm
      rw [hmap, ← mulTwo_hadd]
      exact ⟨z, hz, huz⟩
    have hneg := CanonicalNAryHypergroup.neg_unique _ _ h0mem
    rw [hy, hx, neg_mk, mk_eq_mk_iff]
    refine ⟨u, huS, ?_⟩
    rw [← CommKrasnerMNHyperring.mulTwo_assoc, ← CommKrasnerMNHyperring.mulTwo_assoc,
      CommKrasnerMNHyperring.mulTwo_neg, hneg]
  hadd_rev hx i := by exact hadd_rev_loc hS h1 hx i
  two_le_mul := CommKrasnerMNHyperring.two_le_mul A
  hmul := hmul hS h1
  hmul_assoc i j hij v := by exact hmul_assoc_loc hS h1 i j hij v
  hmul_comm σ v := by
    let a : Fin n → A := fun i ↦ (Quotient.out (v i)).1
    let s : Fin n → S := fun i ↦ (Quotient.out (v i)).2
    have hv : v = fun i ↦ mk hS h1 (a i) (s i) := funext fun i ↦ (Quotient.out_eq (v i)).symm
    have hvσ : v ∘ σ = fun i ↦ mk hS h1 (a (σ i)) (s (σ i)) :=
      funext fun i ↦ (Quotient.out_eq (v (σ i))).symm
    rw [hvσ, hv, hmul_mk, hmul_mk]
    congr 1
    · exact CommKrasnerMNHyperring.hmul_comm σ a
    · apply Subtype.ext
      exact CommKrasnerMNHyperring.hmul_comm σ (fun i ↦ (s i).val)
  hmul_one x := by
    refine ind hS h1 (fun a s ↦ ?_) x
    have hone : NAry.oneSlot n (mk hS h1 a s) (1 : LocalizationMN hS h1) =
        fun i ↦ mk hS h1 (NAry.oneSlot n a 1 i) (NAry.oneSlot n s ⟨1, h1⟩ i) := by
      ext i
      rw [NAry.oneSlot_apply, NAry.oneSlot_apply, NAry.oneSlot_apply]
      split_ifs <;> rfl
    rw [hone, hmul_mk, CommKrasnerMNHyperring.hmul_one]
    congr 1
    apply Subtype.ext
    change CommKrasnerMNHyperring.hmul (fun i ↦ (NAry.oneSlot n s ⟨1, h1⟩ i).val) = s.val
    rw [← CommKrasnerMNHyperring.hmul_one s.val]
    refine congrArg CommKrasnerMNHyperring.hmul (funext fun i ↦ ?_)
    rw [NAry.oneSlot_apply, NAry.oneSlot_apply]
    split_ifs <;> rfl
  hmul_zero v := fun ⟨i, hi⟩ ↦ by
    let a : Fin n → A := fun j ↦ (Quotient.out (v j)).1
    let s : Fin n → S := fun j ↦ (Quotient.out (v j)).2
    have hv : v = fun j ↦ mk hS h1 (a j) (s j) := funext fun j ↦ (Quotient.out_eq (v j)).symm
    have hvi : mk hS h1 (a i) (s i) = 0 := by
      change (fun j ↦ mk hS h1 (a j) (s j)) i = 0
      rw [← hv]; exact hi
    obtain ⟨u, huS, hua⟩ := (mk_eq_zero_iff hS h1 (a i) (s i)).mp hvi
    rw [hv, hmul_mk, mk_eq_zero_iff]
    refine ⟨u, huS, ?_⟩
    have hmul_a : CommKrasnerMNHyperring.mulTwo u (CommKrasnerMNHyperring.hmul a) =
        CommKrasnerMNHyperring.hmul
          (Function.update a i (CommKrasnerMNHyperring.mulTwo u (a i))) := by
      conv_lhs => rw [← Function.update_eq_self i a]
      rw [CommKrasnerMNHyperring.hmul_update a i (a i),
        CommKrasnerMNHyperring.hmul_update a i (CommKrasnerMNHyperring.mulTwo u (a i)),
        CommKrasnerMNHyperring.mulTwo_assoc]
    rw [hmul_a, hua]
    exact CommKrasnerMNHyperring.hmul_zero _ ⟨i, Function.update_self i 0 a⟩
  hmul_hadd i a x := by exact hmul_hadd_loc hS h1 i a x

/-- Under `[IsLocalizableZeroUnique S]`, `CommKrasnerMNHyperring.mulTwo` on `LocalizationMN hS h1`
coincides with `LocalizationMN.mulTwo`. -/
@[simp] theorem mulTwo_eq_locMulTwo [IsLocalizableZeroUnique S] (x y : LocalizationMN hS h1) :
    CommKrasnerMNHyperring.mulTwo x y = mulTwo hS h1 x y := rfl

end Operations

/-! ### Section 3: Canonical Homomorphism, Extension/Contraction, and Radicals -/

section HomAndIdeals
variable {A : Type*} {m n : ℕ} [CommKrasnerMNHyperring A m n]
variable {S : Set A} (hS : IsNAryMultiplicative S) (h1 : (1 : A) ∈ S)

/-- Canonical strong localization homomorphism `A → LocalizationMN hS h1` sending `x ↦ x / 1`. -/
noncomputable def mkHom [IsLocalizableZeroUnique S] :
    MNHyperringHom A (LocalizationMN hS h1) where
  toFun x := mk hS h1 x ⟨1, h1⟩
  map_zero' := rfl
  map_one' := rfl
  map_hadd' v := (hadd_mk_common_denom hS h1 v ⟨1, h1⟩).symm
  map_hmul' v := by
    change mk hS h1 (CommKrasnerMNHyperring.hmul v) ⟨1, h1⟩ =
      LocalizationMN.hmul hS h1 (fun i ↦ mk hS h1 (v i) ⟨1, h1⟩)
    rw [hmul_mk]
    congr 1
    apply Subtype.ext
    change (1 : A) = CommKrasnerMNHyperring.hmul (fun _ : Fin n ↦ (1 : A))
    have hfun : (fun _ : Fin n ↦ (1 : A)) = NAry.oneSlot n (1 : A) 1 := by
      ext i; rw [NAry.oneSlot_apply]; split_ifs <;> rfl
    rw [hfun, CommKrasnerMNHyperring.hmul_one]

/-- Evaluation of `LocalizationMN.mkHom`. -/
@[simp, grind =] theorem mkHom_apply [IsLocalizableZeroUnique S] (x : A) :
    mkHom hS h1 x = mk hS h1 x ⟨1, h1⟩ := rfl

/-- Membership in the extended hyperideal `MNHyperideal.map (mkHom hS h1) I`:
`z ∈ map mkHom I` iff `∃ a ∈ I, ∃ s : S, z = mk a s`. -/
theorem mem_map_mkHom_iff [IsLocalizableZeroUnique S] (I : MNHyperideal A)
    (z : LocalizationMN hS h1) :
    z ∈ MNHyperideal.map (mkHom hS h1) I ↔ ∃ a ∈ I, ∃ s : S, z = mk hS h1 a s := by
  constructor
  · intro hz
    let J : MNHyperideal (LocalizationMN hS h1) :=
      { carrier := {w | ∃ a ∈ I, ∃ s : S, w = mk hS h1 a s}
        zero_mem' := ⟨0, I.zero_mem, ⟨1, h1⟩, rfl⟩
        hadd_mem' := by
          intro v hv w hw
          choose a ha s hvs using hv
          let _ : CommMonoid A := mulTwoCommMonoid A
          let dVal : A := ∏ j : Fin m, (s j).val
          have hd : dVal ∈ S := finset_prod_mulTwo_mem hS h1 Finset.univ fun j _ ↦ (s j).property
          let d : S := ⟨dVal, hd⟩
          let a' : Fin m → A := fun i ↦
            CommKrasnerMNHyperring.mulTwo (a i) (∏ j ∈ Finset.univ.erase i, (s j).val)
          have ha' : ∀ i, a' i ∈ I := fun i ↦
            I.mulTwo_mem_right _ (ha i)
          have hv_common : v = fun i ↦ mk hS h1 (a' i) d := funext fun i ↦ by
            rw [hvs i, mk_eq_mk_iff]
            refine ⟨1, h1, ?_⟩
            have hfac : (s i).val * ∏ j ∈ Finset.univ.erase i, (s j).val = dVal :=
              Finset.mul_prod_erase Finset.univ (fun j ↦ (s j).val) (Finset.mem_univ i)
            change 1 * (a i * dVal) =
              1 * ((a i * ∏ j ∈ Finset.univ.erase i, (s j).val) * (s i).val)
            rw [← hfac]; ac_rfl
          rw [hv_common, mem_hadd_mk_common_denom] at hw
          rcases hw with ⟨u, hu, rfl⟩
          exact ⟨u, I.hadd_mem a' ha' hu, d, rfl⟩
        neg_mem' := by
          rintro w ⟨a, ha, s, rfl⟩
          exact ⟨-a, I.neg_mem ha, s, (neg_mk hS h1 a s).symm⟩
        hmul_mem' := by
          intro i v hv
          rcases hv with ⟨a, ha, s, hvi⟩
          let b : Fin n → A := fun j ↦ (Quotient.out (v j)).1
          let t : Fin n → S := fun j ↦ (Quotient.out (v j)).2
          have hv' : v = fun j ↦ mk hS h1 (b j) (t j) :=
            funext fun j ↦ (Quotient.out_eq (v j)).symm
          have hvi_eq : mk hS h1 (b i) (t i) = mk hS h1 a s := by
            rw [← hvi, hv']
          obtain ⟨u, huS, hui⟩ := (mk_eq_mk_iff hS h1).mp hvi_eq
          have hub_mem : CommKrasnerMNHyperring.mulTwo (CommKrasnerMNHyperring.mulTwo u s.val)
              (b i) ∈ I := by
            have hbi : CommKrasnerMNHyperring.mulTwo (CommKrasnerMNHyperring.mulTwo u s.val) (b i) =
                CommKrasnerMNHyperring.mulTwo (CommKrasnerMNHyperring.mulTwo u (t i).val) a := by
              change CommKrasnerMNHyperring.mulTwo u (CommKrasnerMNHyperring.mulTwo (b i) s.val) =
                CommKrasnerMNHyperring.mulTwo u (CommKrasnerMNHyperring.mulTwo a (t i).val) at hui
              calc CommKrasnerMNHyperring.mulTwo (CommKrasnerMNHyperring.mulTwo u s.val) (b i)
                  = CommKrasnerMNHyperring.mulTwo u (CommKrasnerMNHyperring.mulTwo
                      (b i) s.val) := by
                    rw [CommKrasnerMNHyperring.mulTwo_assoc,
                      CommKrasnerMNHyperring.mulTwo_comm s.val (b i)]
                _ = CommKrasnerMNHyperring.mulTwo u (CommKrasnerMNHyperring.mulTwo a
                    (t i).val) := hui
                _ = CommKrasnerMNHyperring.mulTwo (CommKrasnerMNHyperring.mulTwo u
                    (t i).val) a := by
                    rw [CommKrasnerMNHyperring.mulTwo_comm a (t i).val,
                      ← CommKrasnerMNHyperring.mulTwo_assoc]
            rw [hbi]
            exact I.mulTwo_mem _ ha
          have hus : CommKrasnerMNHyperring.mulTwo u s.val ∈ S :=
            mulTwo_mem_of_one_mem hS h1 huS s.property
          have hprod_eq : CommKrasnerMNHyperring.mulTwo (CommKrasnerMNHyperring.mulTwo u s.val)
              (CommKrasnerMNHyperring.hmul b) =
              CommKrasnerMNHyperring.hmul (Function.update b i
                (CommKrasnerMNHyperring.mulTwo (CommKrasnerMNHyperring.mulTwo u s.val) (b i))) := by
            conv_lhs => rw [← Function.update_eq_self i b]
            rw [CommKrasnerMNHyperring.hmul_update b i (b i),
              CommKrasnerMNHyperring.hmul_update b i
                (CommKrasnerMNHyperring.mulTwo (CommKrasnerMNHyperring.mulTwo u s.val) (b i))]
            simp only [CommKrasnerMNHyperring.mulTwo_assoc]
          have hprod : CommKrasnerMNHyperring.mulTwo (CommKrasnerMNHyperring.mulTwo u s.val)
              (CommKrasnerMNHyperring.hmul b) ∈ I := by
            rw [hprod_eq]
            exact I.hmul_mem i _ (by simp [hub_mem])
          refine ⟨_, hprod, ⟨CommKrasnerMNHyperring.mulTwo (CommKrasnerMNHyperring.mulTwo u s.val)
              (CommKrasnerMNHyperring.hmul fun j ↦ (t j).val),
            mulTwo_mem_of_one_mem hS h1 hus (hS.2 _ fun j ↦ (t j).property)⟩, ?_⟩
          change LocalizationMN.hmul hS h1 v = _
          rw [hv', hmul_mk, mk_eq_mk_iff]
          refine ⟨1, h1, ?_⟩
          let _ : CommMonoid A := mulTwoCommMonoid A
          change 1 * (CommKrasnerMNHyperring.hmul b *
              ((u * s.val) * CommKrasnerMNHyperring.hmul fun j ↦ (t j).val)) =
            1 * (((u * s.val) * CommKrasnerMNHyperring.hmul b) *
              CommKrasnerMNHyperring.hmul fun j ↦ (t j).val)
          ac_rfl }
    have hle : MNHyperideal.map (mkHom hS h1) I ≤ J := by
      rw [MNHyperideal.map_def, MNHyperideal.span_le]
      rintro w ⟨a, ha, rfl⟩
      exact ⟨a, ha, ⟨1, h1⟩, rfl⟩
    exact hle hz
  · rintro ⟨a, ha, s, rfl⟩
    have hmul : mk hS h1 a s =
        CommKrasnerMNHyperring.mulTwo (mk hS h1 1 s) (mkHom hS h1 a) := by
      rw [mkHom_apply, mulTwo_eq_locMulTwo, mulTwo_mk, CommKrasnerMNHyperring.one_mulTwo]
      congr 1
      apply Subtype.ext
      exact (CommKrasnerMNHyperring.mulTwo_one s.val).symm
    rw [hmul]
    exact (MNHyperideal.map (mkHom hS h1) I).mulTwo_mem _
      (MNHyperideal.mem_map_of_mem (mkHom hS h1) ha)

/-- Contraction of an extended hyperideal `MNHyperideal.map (mkHom hS h1) I` back to `A`. -/
theorem mem_comap_map_mkHom_iff [IsLocalizableZeroUnique S] (I : MNHyperideal A) (x : A) :
    x ∈ (MNHyperideal.map (mkHom hS h1) I).comap (mkHom hS h1) ↔
      ∃ t ∈ S, CommKrasnerMNHyperring.mulTwo t x ∈ I := by
  rw [MNHyperideal.mem_comap, mkHom_apply, mem_map_mkHom_iff]
  constructor
  · rintro ⟨a, ha, s, hxs⟩
    obtain ⟨u, huS, hux⟩ := (mk_eq_mk_iff hS h1).mp hxs
    refine ⟨CommKrasnerMNHyperring.mulTwo u s.val, mulTwo_mem_of_one_mem hS h1 huS s.property, ?_⟩
    change CommKrasnerMNHyperring.mulTwo u (CommKrasnerMNHyperring.mulTwo x s.val) =
      CommKrasnerMNHyperring.mulTwo u (CommKrasnerMNHyperring.mulTwo a 1) at hux
    rw [CommKrasnerMNHyperring.mulTwo_one] at hux
    rw [CommKrasnerMNHyperring.mulTwo_assoc, CommKrasnerMNHyperring.mulTwo_comm s.val x, hux]
    exact I.mulTwo_mem u ha
  · rintro ⟨t, htS, htx⟩
    refine ⟨CommKrasnerMNHyperring.mulTwo t x, htx, ⟨t, htS⟩, ?_⟩
    rw [mk_eq_mk_iff]
    refine ⟨1, h1, ?_⟩
    change CommKrasnerMNHyperring.mulTwo 1 (CommKrasnerMNHyperring.mulTwo x t) =
      CommKrasnerMNHyperring.mulTwo 1
        (CommKrasnerMNHyperring.mulTwo (CommKrasnerMNHyperring.mulTwo t x) 1)
    rw [CommKrasnerMNHyperring.mulTwo_one, CommKrasnerMNHyperring.mulTwo_comm x t]

private lemma mpow_mk [IsLocalizableZeroUnique S] (a : A) (s : S) (k : ℕ) :
    mpow (mk hS h1 a s) k =
      mk hS h1 (mpow a k) ⟨mpow s.val k, mpow_mem_of_one_mem hS h1 s.property k⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [mpow_succ, ih, mulTwo_eq_locMulTwo, mulTwo_mk, ← mpow_succ]
      exact congrArg (mk hS h1 (mpow a (k + 1))) (Subtype.ext (mpow_succ s.val k).symm)

/-- Radical commutes with extension along `mkHom`:
`(map mkHom I).rad = map mkHom I.rad`. -/
theorem rad_map_mkHom [IsLocalizableZeroUnique S] (I : MNHyperideal A) :
    (MNHyperideal.map (mkHom hS h1) I).rad = MNHyperideal.map (mkHom hS h1) I.rad := by
  refine SetLike.ext fun w ↦ ?_
  refine ind hS h1 (fun a s ↦ ?_) w
  rw [MNHyperideal.mem_rad_iff, mem_map_mkHom_iff]
  constructor
  · rintro ⟨k, hk, hpow⟩
    rw [mpow_mk, mem_map_mkHom_iff] at hpow
    rcases hpow with ⟨b, hbI, t, hbt⟩
    obtain ⟨u, huS, hub⟩ := (mk_eq_mk_iff hS h1).mp hbt
    let v : A := CommKrasnerMNHyperring.mulTwo u t.val
    have hvS : v ∈ S := mulTwo_mem_of_one_mem hS h1 huS t.property
    have hpow_v : mpow (CommKrasnerMNHyperring.mulTwo v a) k ∈ I := by
      rw [← mulTwo_mpow]
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [mpow_succ v k', CommKrasnerMNHyperring.mulTwo_assoc]
      refine I.mulTwo_mem (mpow v k') ?_
      change CommKrasnerMNHyperring.mulTwo u
          (CommKrasnerMNHyperring.mulTwo (mpow a (k' + 1)) t.val) =
        CommKrasnerMNHyperring.mulTwo u
          (CommKrasnerMNHyperring.mulTwo b (mpow s.val (k' + 1))) at hub
      have hcomm : CommKrasnerMNHyperring.mulTwo v (mpow a (k' + 1)) =
          CommKrasnerMNHyperring.mulTwo u
            (CommKrasnerMNHyperring.mulTwo (mpow a (k' + 1)) t.val) := by
        dsimp only [v]
        rw [CommKrasnerMNHyperring.mulTwo_assoc,
          CommKrasnerMNHyperring.mulTwo_comm t.val (mpow a (k' + 1))]
      rw [hcomm, hub]
      exact I.mulTwo_mem u (I.mulTwo_mem_right _ hbI)
    refine ⟨CommKrasnerMNHyperring.mulTwo v a,
      MNHyperideal.mem_rad_iff.mpr ⟨k, hk, hpow_v⟩,
      ⟨CommKrasnerMNHyperring.mulTwo v s.val, mulTwo_mem_of_one_mem hS h1 hvS s.property⟩, ?_⟩
    rw [mk_eq_mk_iff]
    refine ⟨1, h1, ?_⟩
    let _ : CommMonoid A := mulTwoCommMonoid A
    dsimp only [v]
    change 1 * (a * ((u * t.val) * s.val)) = 1 * (((u * t.val) * a) * s.val)
    ac_rfl
  · rintro ⟨b, hb, t, hbt⟩
    obtain ⟨k, hk, hbk⟩ := MNHyperideal.mem_rad_iff.mp hb
    refine ⟨k, hk, ?_⟩
    have hpow_mk : mpow (mk hS h1 a s) k = mpow (mk hS h1 b t) k := by rw [hbt]
    rw [hpow_mk, mpow_mk, mem_map_mkHom_iff]
    exact ⟨mpow b k, hbk, ⟨mpow t.val k, mpow_mem_of_one_mem hS h1 t.property k⟩, rfl⟩

end HomAndIdeals

/-! ### Section 4: Invertibility and Multiplicative Saturation -/

section Saturation
variable {A : Type*} {m n : ℕ} [CommKrasnerMNHyperring A m n]
variable {S : Set A} (hS : IsNAryMultiplicative S) (h1 : (1 : A) ∈ S)

/-- An element `z` of `LocalizationMN hS h1` is invertible if `∃ w, mulTwo z w = 1`. -/
def IsInvertible (z : LocalizationMN hS h1) : Prop :=
  ∃ w : LocalizationMN hS h1, mulTwo hS h1 z w = 1

/-- Definitional unfolding of `LocalizationMN.IsInvertible`. -/
lemma isInvertible_def (z : LocalizationMN hS h1) :
    IsInvertible hS h1 z = (∃ w : LocalizationMN hS h1, mulTwo hS h1 z w = 1) := rfl

/-- Characterization of `LocalizationMN.IsInvertible`. -/
@[simp, grind =] theorem isInvertible_iff (z : LocalizationMN hS h1) :
    IsInvertible hS h1 z ↔ ∃ w : LocalizationMN hS h1, mulTwo hS h1 z w = 1 := Iff.rfl

/-- Saturation of `S` in `A`: the set of elements `x : A` whose fraction `x / 1` is invertible
in `LocalizationMN hS h1`. -/
def saturation : Set A :=
  {x : A | IsInvertible hS h1 (mk hS h1 x ⟨1, h1⟩)}

/-- Definitional unfolding of `LocalizationMN.saturation`. -/
lemma saturation_def :
    saturation hS h1 = {x : A | IsInvertible hS h1 (mk hS h1 x ⟨1, h1⟩)} := rfl

/-- Characterization of membership in `LocalizationMN.saturation`. -/
theorem mem_saturation_iff (x : A) :
    x ∈ saturation hS h1 ↔
      ∃ y : A, ∃ t ∈ S,
        CommKrasnerMNHyperring.mulTwo t (CommKrasnerMNHyperring.mulTwo x y) ∈ S := by
  constructor
  · rintro ⟨w, hw⟩
    rcases Quotient.exists_rep w with ⟨⟨y, s⟩, rfl⟩
    change mulTwo hS h1 (mk hS h1 x ⟨1, h1⟩) (mk hS h1 y s) = 1 at hw
    rw [mulTwo_mk, one_eq_mk, mk_eq_mk_iff] at hw
    rcases hw with ⟨u, huS, huy⟩
    change CommKrasnerMNHyperring.mulTwo u
        (CommKrasnerMNHyperring.mulTwo (CommKrasnerMNHyperring.mulTwo x y) 1) =
      CommKrasnerMNHyperring.mulTwo u
        (CommKrasnerMNHyperring.mulTwo 1 (CommKrasnerMNHyperring.mulTwo 1 s.val)) at huy
    rw [CommKrasnerMNHyperring.mulTwo_one, CommKrasnerMNHyperring.one_mulTwo,
      CommKrasnerMNHyperring.one_mulTwo] at huy
    refine ⟨y, u, huS, ?_⟩
    rw [huy]
    exact mulTwo_mem_of_one_mem hS h1 huS s.property
  · rintro ⟨y, t, htS, htxy⟩
    refine ⟨mk hS h1 (CommKrasnerMNHyperring.mulTwo t y)
        ⟨CommKrasnerMNHyperring.mulTwo t (CommKrasnerMNHyperring.mulTwo x y), htxy⟩, ?_⟩
    rw [mulTwo_mk, one_eq_mk, mk_eq_mk_iff]
    refine ⟨1, h1, ?_⟩
    change CommKrasnerMNHyperring.mulTwo 1
        (CommKrasnerMNHyperring.mulTwo
          (CommKrasnerMNHyperring.mulTwo x (CommKrasnerMNHyperring.mulTwo t y)) 1) =
      CommKrasnerMNHyperring.mulTwo 1
        (CommKrasnerMNHyperring.mulTwo 1
          (CommKrasnerMNHyperring.mulTwo 1
            (CommKrasnerMNHyperring.mulTwo t (CommKrasnerMNHyperring.mulTwo x y))))
    rw [CommKrasnerMNHyperring.mulTwo_one, CommKrasnerMNHyperring.one_mulTwo,
      CommKrasnerMNHyperring.one_mulTwo, CommKrasnerMNHyperring.one_mulTwo,
      CommKrasnerMNHyperring.one_mulTwo, mulTwo_left_comm x t y]

/-- `1` belongs to `LocalizationMN.saturation hS h1`. -/
@[simp] theorem one_mem_saturation : (1 : A) ∈ saturation hS h1 :=
  ⟨1, by
    rw [one_eq_mk, mulTwo_mk, mk_eq_mk_iff]
    exact ⟨1, h1, by simp⟩⟩

/-- Every element of `S` belongs to `LocalizationMN.saturation hS h1`. -/
theorem subset_saturation : S ⊆ saturation hS h1 := fun s hs ↦
  ⟨mk hS h1 1 ⟨s, hs⟩, by
    rw [mulTwo_mk, one_eq_mk, mk_eq_mk_iff]
    exact ⟨1, h1, by simp⟩⟩

/-- `LocalizationMN.saturation hS h1` is closed under binary multiplication `mulTwo`. -/
theorem mulTwo_mem_saturation {x₁ x₂ : A} (hx₁ : x₁ ∈ saturation hS h1)
    (hx₂ : x₂ ∈ saturation hS h1) :
    CommKrasnerMNHyperring.mulTwo x₁ x₂ ∈ saturation hS h1 := by
  rw [mem_saturation_iff] at hx₁ hx₂ ⊢
  rcases hx₁ with ⟨y₁, t₁, ht₁, hxy₁⟩
  rcases hx₂ with ⟨y₂, t₂, ht₂, hxy₂⟩
  refine ⟨CommKrasnerMNHyperring.mulTwo y₁ y₂, CommKrasnerMNHyperring.mulTwo t₁ t₂,
    mulTwo_mem_of_one_mem hS h1 ht₁ ht₂, ?_⟩
  let _ : CommMonoid A := mulTwoCommMonoid A
  have heq : (t₁ * t₂) * ((x₁ * x₂) * (y₁ * y₂)) = (t₁ * (x₁ * y₁)) * (t₂ * (x₂ * y₂)) := by
    ac_rfl
  change (t₁ * t₂) * ((x₁ * x₂) * (y₁ * y₂)) ∈ S
  rw [heq]
  exact mulTwo_mem_of_one_mem hS h1 hxy₁ hxy₂

/-- `LocalizationMN.saturation hS h1` is an `n`-ary multiplicative subset of `A`. -/
theorem saturation_isNAryMultiplicative : IsNAryMultiplicative (saturation hS h1) := by
  refine ⟨⟨1, one_mem_saturation hS h1⟩, fun v hv ↦ ?_⟩
  rw [CommKrasnerMNHyperring.hmul_eq_foldr]
  have hlist : ∀ L : List A, (∀ x ∈ L, x ∈ saturation hS h1) →
      L.foldr CommKrasnerMNHyperring.mulTwo 1 ∈ saturation hS h1 := by
    intro L hL
    induction L with
    | nil => exact one_mem_saturation hS h1
    | cons a as ih =>
        rw [List.foldr_cons]
        exact mulTwo_mem_saturation hS h1 (hL a List.mem_cons_self)
          (ih fun x hx ↦ hL x (List.mem_cons_of_mem a hx))
  refine hlist (List.ofFn v) fun x hx ↦ ?_
  rw [List.mem_ofFn] at hx
  rcases hx with ⟨i, rfl⟩
  exact hv i

/-- For every `s ∈ saturation hS h1`, there exists `s' ∈ saturation hS h1` such that
`hmul (NAry.oneSlot n s' s) ∈ S`. -/
theorem exists_nary_mul_mem_of_mem_saturation {s : A} (hs : s ∈ saturation hS h1) :
    ∃ s' ∈ saturation hS h1, CommKrasnerMNHyperring.hmul (NAry.oneSlot n s' s) ∈ S := by
  obtain ⟨y, t, htS, hty⟩ := (mem_saturation_iff hS h1 s).mp hs
  let w : A := CommKrasnerMNHyperring.mulTwo t y
  let sw : A := CommKrasnerMNHyperring.mulTwo s w
  have hswS : sw ∈ S := by
    dsimp only [sw, w]
    rw [← CommKrasnerMNHyperring.mulTwo_assoc, CommKrasnerMNHyperring.mulTwo_comm s t,
      CommKrasnerMNHyperring.mulTwo_assoc]
    exact hty
  have hwSat : w ∈ saturation hS h1 := (mem_saturation_iff hS h1 w).mpr
    ⟨s, 1, h1, by rw [CommKrasnerMNHyperring.one_mulTwo, CommKrasnerMNHyperring.mulTwo_comm w s]
                  exact hswS⟩
  have hswSat : sw ∈ saturation hS h1 := subset_saturation hS h1 hswS
  let s' : A := CommKrasnerMNHyperring.mulTwo (mpow w (n - 1)) sw
  have hs'Sat : s' ∈ saturation hS h1 := by
    refine mulTwo_mem_saturation hS h1 ?_ hswSat
    exact mpow_mem_of_one_mem (saturation_isNAryMultiplicative hS h1)
      (one_mem_saturation hS h1) hwSat (n - 1)
  refine ⟨s', hs'Sat, ?_⟩
  have hn : 2 ≤ n := CommKrasnerMNHyperring.two_le_mul A
  have h_oneSlot : CommKrasnerMNHyperring.hmul (NAry.oneSlot n s' s) =
      CommKrasnerMNHyperring.mulTwo s' (mpow s (n - 1)) := by
    have hupd : Function.update (fun _ : Fin n ↦ s) ⟨0, by omega⟩ s' = NAry.oneSlot n s' s := by
      ext j
      rw [NAry.oneSlot_apply]
      rcases eq_or_ne j ⟨0, by omega⟩ with rfl | hj
      · simp
      · have hj' : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
        simp [hj, hj']
    have hupd1 : Function.update (fun _ : Fin n ↦ s) ⟨0, by omega⟩ 1 =
        NAry.powPrefix n s 1 (n - 1) ∘ Equiv.swap ⟨0, by omega⟩ ⟨n - 1, by omega⟩ := by
      ext j
      rw [Function.comp_apply, NAry.powPrefix_apply]
      rcases eq_or_ne j ⟨0, by omega⟩ with rfl | hj0
      · simp
      · rcases eq_or_ne j ⟨n - 1, by omega⟩ with rfl | hjn
        · have hj0' : (n - 1 : ℕ) ≠ 0 := by omega
          have h0lt : (0 : ℕ) < n - 1 := by omega
          simp [hj0', h0lt]
        · have hswap : Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨n - 1, by omega⟩ j = j :=
            Equiv.swap_apply_of_ne_of_ne hj0 hjn
          have hjval : j.val ≠ n - 1 := fun h ↦ hjn (Fin.ext h)
          have hjlt : j.val < n - 1 := by have := j.isLt; omega
          simp [hj0, hswap, hjlt]
    rw [← hupd, CommKrasnerMNHyperring.hmul_update, hupd1,
      CommKrasnerMNHyperring.hmul_comm, CommKrasnerMNHyperring.hmul_powPrefix_eq_mpow s (by omega)]
  have hmul_eq : CommKrasnerMNHyperring.mulTwo s' (mpow s (n - 1)) = mpow sw n := by
    let _ : CommMonoid A := mulTwoCommMonoid A
    have hpow_split : mpow sw (n - 1) =
        CommKrasnerMNHyperring.mulTwo (mpow s (n - 1)) (mpow w (n - 1)) :=
      (CommKrasnerMNHyperring.mulTwo_mpow s w (n - 1)).symm
    have hn_eq : (n - 1) + 1 = n := by omega
    calc CommKrasnerMNHyperring.mulTwo s' (mpow s (n - 1))
        = CommKrasnerMNHyperring.mulTwo
            (CommKrasnerMNHyperring.mulTwo (mpow w (n - 1)) sw) (mpow s (n - 1)) := rfl
      _ = CommKrasnerMNHyperring.mulTwo
            (CommKrasnerMNHyperring.mulTwo (mpow s (n - 1)) (mpow w (n - 1))) sw := by
          change (mpow w (n - 1) * sw) * mpow s (n - 1) =
            (mpow s (n - 1) * mpow w (n - 1)) * sw
          ac_rfl
      _ = CommKrasnerMNHyperring.mulTwo (mpow sw (n - 1)) sw := by rw [← hpow_split]
      _ = mpow sw n := by rw [← CommKrasnerMNHyperring.mpow_succ, hn_eq]
  rw [h_oneSlot, hmul_eq]
  have hn1 : 1 * (n - 1) + 1 = n := by omega
  have hmem := mpow_mem_of_isNAryMultiplicative hS hswS 1
  rwa [hn1] at hmem

/-- If a hyperideal `Q` is disjoint from `S`, then `Q` is also disjoint from
`LocalizationMN.saturation hS h1`. -/
theorem disjoint_saturation_of_disjoint {Q : MNHyperideal A} (hdisj : Disjoint (Q : Set A) S) :
    Disjoint (Q : Set A) (saturation hS h1) := by
  rw [Set.disjoint_left]
  intro x hxQ hxSat
  obtain ⟨y, t, _, htxyS⟩ := (mem_saturation_iff hS h1 x).mp hxSat
  have htxyQ : CommKrasnerMNHyperring.mulTwo t (CommKrasnerMNHyperring.mulTwo x y) ∈ Q :=
    Q.mulTwo_mem t (Q.mulTwo_mem_right y hxQ)
  exact Set.disjoint_left.mp hdisj htxyQ htxyS

end Saturation

end LocalizationMN

/-- Non-vacuity witness: for every `m ≥ 2` and `n ≥ 2`, localizing `DiscreteMN ℤ m n` at `{1}`
yields a nontrivial commutative Krasner `(m, n)`-hyperring. -/
theorem exists_localizationMN_nontrivial {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    let _ : CommKrasnerMNHyperring (DiscreteMN ℤ m n) m n :=
      DiscreteMN.commKrasnerMNHyperring (R := ℤ) hm hn
    ∃ (S : Set (DiscreteMN ℤ m n)) (hS : IsNAryMultiplicative S) (h1 : (1 : DiscreteMN ℤ m n) ∈ S),
      Nontrivial (LocalizationMN hS h1) := by
  let _ : CommKrasnerMNHyperring (DiscreteMN ℤ m n) m n :=
    DiscreteMN.commKrasnerMNHyperring (R := ℤ) hm hn
  let S : Set (DiscreteMN ℤ m n) := {1}
  have hS : IsNAryMultiplicative S := ⟨⟨1, rfl⟩, fun v hv ↦ by
    have hv1 : v = NAry.oneSlot n (1 : DiscreteMN ℤ m n) 1 := by
      ext i
      have hvi : v i = 1 := Set.mem_singleton_iff.mp (hv i)
      rw [NAry.oneSlot_apply]
      split_ifs <;> rw [hvi]
    rw [Set.mem_singleton_iff, hv1, CommKrasnerMNHyperring.hmul_one]⟩
  refine ⟨S, hS, Set.mem_singleton 1, ⟨⟨0, 1, fun h01 ↦ ?_⟩⟩⟩
  rw [LocalizationMN.zero_eq_mk, LocalizationMN.one_eq_mk, LocalizationMN.mk_eq_mk_iff] at h01
  rcases h01 with ⟨u, hu, heq⟩
  rw [Set.mem_singleton_iff] at hu
  subst hu
  simp only [CommKrasnerMNHyperring.one_mulTwo, CommKrasnerMNHyperring.mulTwo_one] at heq
  exact absurd (congrArg DiscreteMN.val heq) (by simp)
