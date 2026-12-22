module

public import Mathlib.GroupTheory.SpecificGroups.ZGroup
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

import PaperLib.GroupTheory.PGroup.MaximalClass
import TauCeti.Data.ZMod.MulCastHom
import TauCeti.GroupTheory.SpecificGroups.KleinFour

/-!
# Dihedral Groups: Semidirect Structure, Derived Dichotomy, Nilpotency, Conjugacy, and Automorphisms

For $n \in \mathbb{N}$, `DihedralGroup n` consists of rotations `r i` and reflections `sr i`
indexed by $i \in \mathbb{Z}/n\mathbb{Z}$ (recovering $D_0$ at $n = 0$ and $|D_n| = 2n$ for
$n \ge 1$). Building on `Mathlib`, `TauCeti`'s reflection parity/rotation subgroup and affine
group APIs, and `PaperLib.GroupTheory.PGroup.MaximalClass`, we establish:

1. **Semidirect product presentation**: `DihedralGroup.semidirectAction` and the explicit group
   isomorphism `DihedralGroup.semidirectMulEquiv` (`r i ↦ ⟨ofAdd i, 1⟩`,
   `sr i ↦ ⟨ofAdd (-i), ofAdd 1⟩`).
2. **Derived dichotomy and abelianization**:
   - *Odd $n$*: `[D_n, D_n] = R_n` has cardinality $n$ and index $2$, and the reflection parity
     induces `DihedralGroup.abelianizationOddMulEquiv` onto `Multiplicative (ZMod 2)`.
   - *Even $n$* (including $n = 0$): $|[D_{2m}, D_{2m}]| = m$, $[D_n : [D_n, D_n]] = 4$, and the
     surjective homomorphism `DihedralGroup.evenParityHom` has kernel $[D_n, D_n]$, inducing
     `DihedralGroup.abelianizationEvenMulEquiv` onto
     `Multiplicative (ZMod 2) × Multiplicative (ZMod 2)` so $D_n^{\mathrm{ab}}$ is Klein four.
3. **Nilpotency, $Z$-group parity, involutions, and even conjugacy classes**:
   - `DihedralGroup.isNilpotent_iff`: $D_n$ is nilpotent iff $n = 2^k$.
   - `DihedralGroup.isZGroup_iff`: for $n \neq 0$, $D_n$ is a $Z$-group iff $n$ is odd.
   - For $m \neq 0$, $D_{2m}$ has $2m + 2$ solutions to $g^2 = 1$
     (`DihedralGroup.natCard_sq_eq_one_even`), $4m(m + 3)$ commuting pairs
     (`DihedralGroup.card_commute_even`), and $m + 3$ conjugacy classes
     (`DihedralGroup.card_conjClasses_even`).
4. **Characteristicity of rotations and the affine automorphism theorem**:
   - `DihedralGroup.autOfAffine` and `DihedralGroup.affineToMulAut` embed
     `TauCeti.AffineGroup (ZMod n)` into `MulAut (DihedralGroup n)` for all $n \in \mathbb{N}$.
   - For $n \neq 1, 2$ ($n = 0$ or $n \ge 3$), `TauCeti.dihedralRotations n` is characteristic and
     `DihedralGroup.affineMulEquivMulAut` is an isomorphism (so $|\mathrm{Aut}(D_n)| = n\varphi(n)$
     for $n \ge 3$), whereas `TauCeti.dihedralRotations 2` is not characteristic in $D_2$.

## Main declarations

* `DihedralGroup.semidirectAction`, `DihedralGroup.semidirectMulEquiv`: semidirect product
  presentation $D_n \xrightarrow{\sim} (\mathbb{Z}/n\mathbb{Z}) \rtimes (\mathbb{Z}/2\mathbb{Z})$.
* `DihedralGroup.commutator_eq_dihedralRotations_of_odd`, `DihedralGroup.natCard_commutator_of_odd`,
  `DihedralGroup.index_commutator_of_odd`, `DihedralGroup.abelianizationOddMulEquiv`: derived
  subgroup and cyclic order-$2$ abelianization for odd $n$.
* `DihedralGroup.evenParityHom`, `DihedralGroup.evenParityHom_surjective`,
  `DihedralGroup.ker_evenParityHom`, `DihedralGroup.abelianizationEvenMulEquiv`,
  `DihedralGroup.isKleinFour_abelianization_of_even`, `DihedralGroup.index_commutator_of_even`,
  `DihedralGroup.natCard_commutator_mul_two`: derived subgroup and Klein-four abelianization for
  even $n$.
* `DihedralGroup.isNilpotent_iff`, `DihedralGroup.isZGroup_iff`,
  `DihedralGroup.evenSqEqOneEquiv`, `DihedralGroup.natCard_sq_eq_one_even`,
  `DihedralGroup.evenCommuteEquiv`, `DihedralGroup.card_commute_even`,
  `DihedralGroup.card_conjClasses_even`: nilpotency, $Z$-group parity, solutions to $g^2 = 1$,
  commuting pairs, and conjugacy classes.
* `DihedralGroup.autOfAffine`, `DihedralGroup.affineToMulAut`,
  `DihedralGroup.affineToMulAut_injective`, `DihedralGroup.characteristic_dihedralRotations`,
  `DihedralGroup.affineToMulAut_bijective`, `DihedralGroup.affineMulEquivMulAut`,
  `DihedralGroup.natCard_mulAut`, `DihedralGroup.not_characteristic_dihedralRotations_two`:
  characteristicity of rotations and isomorphism with the one-dimensional affine group.

## References

* Sunday Adesina Adebisi, Mike. Ogiugo, Michael Enioluwafe, *The fuzzy subgroups results
  involving multiple sums*, arXiv:2212.09484 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace DihedralGroup

/-! ### 1. Semidirect Product Decomposition -/

section Semidirect

/-- Action of `Multiplicative (ZMod 2)` by group automorphisms on `Multiplicative (ZMod n)`,
sending `ofAdd 0` (`1`) to the identity automorphism and `ofAdd 1` to group inversion (`x ↦ x⁻¹`,
corresponding additively to `i ↦ -i` on `ZMod n`). -/
def semidirectAction (n : ℕ) : Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod n)) where
  toFun g := if Multiplicative.toAdd g = 0 then 1 else MulEquiv.inv (Multiplicative (ZMod n))
  map_one' := rfl
  map_mul' a b := by
    fin_cases a <;> fin_cases b <;> try rfl
    ext x
    change (if ((1 : ZMod 2) + 1) = 0 then (1 : MulAut (Multiplicative (ZMod n)))
      else MulEquiv.inv (Multiplicative (ZMod n))) x =
      ((MulEquiv.inv (Multiplicative (ZMod n))) * (MulEquiv.inv (Multiplicative (ZMod n)))) x
    rw [ite_eq_left (by decide : ((1 : ZMod 2) + 1) = 0)]
    simp

/-- Unfolding equation for `DihedralGroup.semidirectAction`. -/
theorem semidirectAction_def (n : ℕ) (g : Multiplicative (ZMod 2)) :
    semidirectAction n g =
      if Multiplicative.toAdd g = 0 then 1 else MulEquiv.inv (Multiplicative (ZMod n)) := (rfl)

/-- Evaluating `DihedralGroup.semidirectAction n` at `ofAdd 1` gives inversion. -/
@[simp, grind =] theorem semidirectAction_ofAdd_one (n : ℕ) :
    semidirectAction n (Multiplicative.ofAdd 1) = MulEquiv.inv (Multiplicative (ZMod n)) := (rfl)

/-- Evaluating `semidirectAction n (ofAdd 1)` at `x` yields `x⁻¹`. -/
theorem semidirectAction_ofAdd_one_apply (n : ℕ) (x : Multiplicative (ZMod n)) :
    semidirectAction n (Multiplicative.ofAdd 1) x = x⁻¹ := (rfl)

/-- Explicit semidirect product isomorphism
`DihedralGroup n ≃* Multiplicative (ZMod n) ⋊[semidirectAction n] Multiplicative (ZMod 2)` sending
`r i ↦ ⟨ofAdd i, 1⟩` and `sr i ↦ ⟨ofAdd (-i), ofAdd 1⟩`, with explicit inverse sending
`(ofAdd i, 1)` to `r i` and `(ofAdd i, ofAdd 1)` to `sr (-i)`. -/
def semidirectMulEquiv (n : ℕ) :
    DihedralGroup n ≃* Multiplicative (ZMod n) ⋊[semidirectAction n] Multiplicative (ZMod 2) where
  toFun
    | .r i => ⟨Multiplicative.ofAdd i, 1⟩
    | .sr i => ⟨Multiplicative.ofAdd (-i), Multiplicative.ofAdd 1⟩
  invFun x :=
    if Multiplicative.toAdd x.right = 0 then .r (Multiplicative.toAdd x.left)
    else .sr (-Multiplicative.toAdd x.left)
  left_inv := by
    rintro (i | i)
    · rfl
    · exact congrArg sr (neg_neg i)
  right_inv := by
    rintro ⟨a, b⟩
    fin_cases b <;> refine SemidirectProduct.ext ?_ rfl
    · exact ofAdd_toAdd a
    · change Multiplicative.ofAdd (-(-Multiplicative.toAdd a)) = a
      rw [neg_neg, ofAdd_toAdd]
  map_mul' := by
    rintro (i | i) (j | j)
    · exact SemidirectProduct.ext (ofAdd_add i j) (mul_one _).symm
    · refine SemidirectProduct.ext ?_ (one_mul _).symm
      change Multiplicative.ofAdd (-(j - i)) = Multiplicative.ofAdd i * Multiplicative.ofAdd (-j)
      rw [← ofAdd_add]; exact congrArg Multiplicative.ofAdd (by ring)
    · refine SemidirectProduct.ext ?_ (mul_one _).symm
      change Multiplicative.ofAdd (-(i + j)) =
        Multiplicative.ofAdd (-i) * (Multiplicative.ofAdd j)⁻¹
      rw [← ofAdd_neg, ← ofAdd_add]; exact congrArg Multiplicative.ofAdd (by ring)
    · refine SemidirectProduct.ext ?_ ?_
      · change Multiplicative.ofAdd (j - i) =
          Multiplicative.ofAdd (-i) * (Multiplicative.ofAdd (-j))⁻¹
        rw [← ofAdd_neg, ← ofAdd_add]; exact congrArg Multiplicative.ofAdd (by ring)
      · change (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1
        rw [← ofAdd_add, show ((1 : ZMod 2) + 1) = 0 by decide, ofAdd_zero]

/-- Unfolding equation for `DihedralGroup.semidirectMulEquiv` on elements of `DihedralGroup n`. -/
theorem semidirectMulEquiv_def (n : ℕ) (g : DihedralGroup n) :
    semidirectMulEquiv n g =
      match g with
      | .r i => ⟨Multiplicative.ofAdd i, 1⟩
      | .sr i => ⟨Multiplicative.ofAdd (-i), Multiplicative.ofAdd 1⟩ := (rfl)

/-- Forward evaluation of `DihedralGroup.semidirectMulEquiv` on a rotation `r i`. -/
@[simp, grind =] theorem semidirectMulEquiv_r (n : ℕ) (i : ZMod n) :
    semidirectMulEquiv n (r i) = SemidirectProduct.inl (Multiplicative.ofAdd i) := (rfl)

/-- Forward evaluation of `DihedralGroup.semidirectMulEquiv` on a reflection `sr i`. -/
@[simp, grind =] theorem semidirectMulEquiv_sr (n : ℕ) (i : ZMod n) :
    semidirectMulEquiv n (sr i) =
      SemidirectProduct.inl (Multiplicative.ofAdd (-i)) *
        SemidirectProduct.inr (Multiplicative.ofAdd 1) :=
  SemidirectProduct.ext (mul_one _).symm (one_mul _).symm

/-- Left coordinate of `semidirectMulEquiv n (r i)`. -/
@[grind =] theorem left_semidirectMulEquiv_r (n : ℕ) (i : ZMod n) :
    (semidirectMulEquiv n (r i)).left = Multiplicative.ofAdd i := (rfl)

/-- Right coordinate of `semidirectMulEquiv n (r i)`. -/
@[grind =] theorem right_semidirectMulEquiv_r (n : ℕ) (i : ZMod n) :
    (semidirectMulEquiv n (r i)).right = 1 := (rfl)

/-- Left coordinate of `semidirectMulEquiv n (sr i)`. -/
@[grind =] theorem left_semidirectMulEquiv_sr (n : ℕ) (i : ZMod n) :
    (semidirectMulEquiv n (sr i)).left = Multiplicative.ofAdd (-i) := (rfl)

/-- Right coordinate of `semidirectMulEquiv n (sr i)`. -/
@[grind =] theorem right_semidirectMulEquiv_sr (n : ℕ) (i : ZMod n) :
    (semidirectMulEquiv n (sr i)).right = Multiplicative.ofAdd 1 := (rfl)

/-- Inverse evaluation of `DihedralGroup.semidirectMulEquiv` on `SemidirectProduct.inl x`. -/
@[simp, grind =] theorem semidirectMulEquiv_symm_inl (n : ℕ) (x : Multiplicative (ZMod n)) :
    (semidirectMulEquiv n).symm (SemidirectProduct.inl x) = r (Multiplicative.toAdd x) := (rfl)

/-- Inverse evaluation of `DihedralGroup.semidirectMulEquiv` on `SemidirectProduct.inr y`. -/
@[simp, grind =] theorem semidirectMulEquiv_symm_inr (n : ℕ) (y : Multiplicative (ZMod 2)) :
    (semidirectMulEquiv n).symm (SemidirectProduct.inr y) =
      if Multiplicative.toAdd y = 0 then 1 else sr 0 := by
  fin_cases y
  · rfl
  · change sr (-(0 : ZMod n)) = if (1 : ZMod 2) = 0 then 1 else sr 0
    rw [neg_zero, ite_eq_right (by decide : (1 : ZMod 2) ≠ 0)]

/-- Explicit evaluation of `(semidirectMulEquiv n).symm` on an arbitrary pair `⟨x, y⟩`. -/
theorem semidirectMulEquiv_symm_mk (n : ℕ) (x : Multiplicative (ZMod n))
    (y : Multiplicative (ZMod 2)) :
    (semidirectMulEquiv n).symm ⟨x, y⟩ =
      if Multiplicative.toAdd y = 0 then r (Multiplicative.toAdd x)
      else sr (-Multiplicative.toAdd x) := (rfl)

/-- Evaluating `(semidirectMulEquiv n).symm` at `⟨x, ofAdd 1⟩` recovers `sr (-toAdd x)`. -/
@[grind =] theorem semidirectMulEquiv_symm_mk_ofAdd_one (n : ℕ)
    (x : Multiplicative (ZMod n)) :
    (semidirectMulEquiv n).symm ⟨x, Multiplicative.ofAdd 1⟩ = sr (-Multiplicative.toAdd x) := (rfl)

end Semidirect

/-! ### 2. Derived Dichotomy and Abelianization -/

section Abelianization

/-- When $n$ is odd, the commutator subgroup of `DihedralGroup n` equals the full rotation subgroup
`TauCeti.dihedralRotations n`. -/
theorem commutator_eq_dihedralRotations_of_odd {n : ℕ} (hn : Odd n) :
    commutator (DihedralGroup n) = TauCeti.dihedralRotations n := by
  rw [commutator_eq_zpowers_r_two]
  refine le_antisymm (Subgroup.zpowers_le.mpr (TauCeti.r_mem_dihedralRotations 2)) ?_
  intro g hg
  obtain ⟨i, rfl⟩ := TauCeti.mem_dihedralRotations_iff.mp hg
  obtain ⟨m, rfl⟩ := hn
  have h1 : (r 1 : DihedralGroup (2 * m + 1)) ∈ Subgroup.zpowers (r 2) := by
    refine Subgroup.mem_zpowers_iff.mpr ⟨(m + 1 : ℤ), ?_⟩
    rw [r_zpow, r.injEq]
    have hmod : (2 : ZMod (2 * m + 1)) * (m + 1 : ℤ) = (2 * m + 1 : ℕ) + 1 := by push_cast; ring
    rw [hmod, ZMod.natCast_self, zero_add]
  have hi : r i = (r 1 : DihedralGroup (2 * m + 1)) ^ (ZMod.cast i : ℤ) := by
    rw [r_one_zpow, ZMod.intCast_zmod_cast]
  rw [hi]; exact zpow_mem h1 _

/-- When $n$ is odd, the commutator subgroup of `DihedralGroup n` has cardinality $n$. -/
theorem natCard_commutator_of_odd {n : ℕ} (hn : Odd n) :
    Nat.card (commutator (DihedralGroup n)) = n := by
  rw [commutator_eq_dihedralRotations_of_odd hn, TauCeti.card_dihedralRotations]

/-- When $n$ is odd, the commutator subgroup of `DihedralGroup n` has index $2$. -/
theorem index_commutator_of_odd {n : ℕ} (hn : Odd n) :
    (commutator (DihedralGroup n)).index = 2 := by
  rw [commutator_eq_dihedralRotations_of_odd hn, TauCeti.index_dihedralRotations]

/-- When $n$ is odd, the reflection parity `TauCeti.dihedralReflectionParity n` descends to an
explicit group isomorphism `Abelianization (DihedralGroup n) ≃* Multiplicative (ZMod 2)`. -/
def abelianizationOddMulEquiv {n : ℕ} (hn : Odd n) :
    Group.Abelianization (DihedralGroup n) ≃* Multiplicative (ZMod 2) :=
  (QuotientGroup.quotientMulEquivOfEq (by
    rw [commutator_eq_dihedralRotations_of_odd hn]
    ext g
    rcases g with i | i <;> simp)).trans
    (QuotientGroup.quotientKerEquivOfRightInverse (TauCeti.dihedralReflectionParity n)
      (fun x ↦ if Multiplicative.toAdd x = 0 then 1 else sr 0)
      (fun x ↦ by
        rcases (by decide : ∀ y : Multiplicative (ZMod 2),
          y = 1 ∨ y = Multiplicative.ofAdd 1) x with rfl | rfl <;> simp))

/-- Unfolding equation for `DihedralGroup.abelianizationOddMulEquiv`. -/
theorem abelianizationOddMulEquiv_def {n : ℕ} (hn : Odd n)
    (x : Group.Abelianization (DihedralGroup n)) :
    abelianizationOddMulEquiv hn x =
      Group.Abelianization.lift (TauCeti.dihedralReflectionParity n) x := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  rfl

/-- Evaluation of `DihedralGroup.abelianizationOddMulEquiv` on the class of a rotation `r i`. -/
@[simp, grind =] theorem abelianizationOddMulEquiv_of_r {n : ℕ} (hn : Odd n) (i : ZMod n) :
    abelianizationOddMulEquiv hn (Group.Abelianization.of (r i)) = 1 :=
  TauCeti.dihedralReflectionParity_r i

/-- Evaluation of `DihedralGroup.abelianizationOddMulEquiv` on the class of a reflection `sr i`. -/
@[simp, grind =] theorem abelianizationOddMulEquiv_of_sr {n : ℕ} (hn : Odd n) (i : ZMod n) :
    abelianizationOddMulEquiv hn (Group.Abelianization.of (sr i)) = Multiplicative.ofAdd 1 :=
  TauCeti.dihedralReflectionParity_sr i

/-- Inverse evaluation formula for `DihedralGroup.abelianizationOddMulEquiv`. -/
@[simp, grind =] theorem abelianizationOddMulEquiv_symm_apply {n : ℕ} (hn : Odd n)
    (x : Multiplicative (ZMod 2)) :
    (abelianizationOddMulEquiv hn).symm x =
      if Multiplicative.toAdd x = 0 then 1 else Group.Abelianization.of (sr 0) := by
  change Group.Abelianization.of (if Multiplicative.toAdd x = 0 then 1 else sr 0) = _
  split_ifs <;> simp

/-- For even $n \in \mathbb{N}$ (including $n = 0$), the parity homomorphism
`DihedralGroup n →* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)` sending
`r i ↦ (ofAdd (i mod 2), 1)` and `sr i ↦ (ofAdd (i mod 2), ofAdd 1)`. -/
def evenParityHom {n : ℕ} (hn : Even n) :
    DihedralGroup n →* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) where
  toFun
    | .r i => (Multiplicative.ofAdd (ZMod.castHom (even_iff_two_dvd.mp hn) (ZMod 2) i), 1)
    | .sr i =>
      (Multiplicative.ofAdd (ZMod.castHom (even_iff_two_dvd.mp hn) (ZMod 2) i),
        Multiplicative.ofAdd 1)
  map_one' := Prod.ext (congrArg Multiplicative.ofAdd (map_zero _)) rfl
  map_mul' := by
    let π := ZMod.castHom (even_iff_two_dvd.mp hn) (ZMod 2)
    have hadd (i j : ZMod n) :
        Multiplicative.ofAdd (π (i + j)) =
          Multiplicative.ofAdd (π i) * Multiplicative.ofAdd (π j) := by rw [← ofAdd_add, map_add]
    have hsub (i j : ZMod n) :
        Multiplicative.ofAdd (π (j - i)) =
          Multiplicative.ofAdd (π i) * Multiplicative.ofAdd (π j) := by
      rw [← ofAdd_add]
      exact congrArg Multiplicative.ofAdd (by
        rw [map_sub, sub_eq_add_neg, ZMod.neg_eq_self_mod_two, add_comm])
    rintro (i | i) (j | j)
    · exact Prod.ext (hadd i j) (mul_one _).symm
    · exact Prod.ext (hsub i j) (one_mul _).symm
    · exact Prod.ext (hadd i j) (mul_one _).symm
    · refine Prod.ext (hsub i j) ?_
      change (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1
      rw [← ofAdd_add, show ((1 : ZMod 2) + 1) = 0 by decide, ofAdd_zero]

/-- Unfolding equation for `DihedralGroup.evenParityHom`. -/
theorem evenParityHom_def {n : ℕ} (hn : Even n) (g : DihedralGroup n) :
    evenParityHom hn g =
      match g with
      | .r i => (Multiplicative.ofAdd (ZMod.castHom (even_iff_two_dvd.mp hn) (ZMod 2) i), 1)
      | .sr i =>
        (Multiplicative.ofAdd (ZMod.castHom (even_iff_two_dvd.mp hn) (ZMod 2) i),
          Multiplicative.ofAdd 1) := (rfl)

/-- Evaluation of `DihedralGroup.evenParityHom` on a rotation `r i`. -/
@[simp, grind =] theorem evenParityHom_r {n : ℕ} (hn : Even n) (i : ZMod n) :
    evenParityHom hn (r i) =
      (Multiplicative.ofAdd (ZMod.castHom (even_iff_two_dvd.mp hn) (ZMod 2) i), 1) := (rfl)

/-- Evaluation of `DihedralGroup.evenParityHom` on a reflection `sr i`. -/
@[simp, grind =] theorem evenParityHom_sr {n : ℕ} (hn : Even n) (i : ZMod n) :
    evenParityHom hn (sr i) =
      (Multiplicative.ofAdd (ZMod.castHom (even_iff_two_dvd.mp hn) (ZMod 2) i),
        Multiplicative.ofAdd 1) := (rfl)

/-- For every even $n \in \mathbb{N}$ (including $n = 0$), `evenParityHom hn` is surjective. -/
theorem evenParityHom_surjective {n : ℕ} (hn : Even n) :
    Function.Surjective (evenParityHom hn) := by
  rintro ⟨a, b⟩
  fin_cases a <;> fin_cases b
  · exact ⟨r 0, map_one _⟩
  · exact ⟨sr 0, Prod.ext (congrArg Multiplicative.ofAdd (map_zero _)) rfl⟩
  · exact ⟨r 1, Prod.ext (congrArg Multiplicative.ofAdd (map_one _)) rfl⟩
  · exact ⟨sr 1, Prod.ext (congrArg Multiplicative.ofAdd (map_one _)) rfl⟩

/-- For every even $n \in \mathbb{N}$ (including $n = 0$), the kernel of `evenParityHom hn` is the
commutator subgroup `commutator (DihedralGroup n)`. -/
theorem ker_evenParityHom {n : ℕ} (hn : Even n) :
    (evenParityHom hn).ker = commutator (DihedralGroup n) := by
  obtain ⟨m, hm⟩ := even_iff_two_dvd.mp hn
  have hmul : m * 2 = n := (mul_comm m 2).trans hm.symm
  rw [commutator_eq_zpowers_r_two]
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_zpowers_iff]
  rcases g with i | i
  · simp only [evenParityHom_r, Prod.mk_eq_one, and_true, ofAdd_eq_one,
      ZMod.exact_mulCastHom_castHom 2 hmul i, Set.mem_range,
      ZMod.intCast_surjective.exists, ZMod.mulCastHom_intCast, r_zpow, r.injEq]
    exact exists_congr fun k ↦ by rw [mul_comm, Nat.cast_ofNat]
  · simp [evenParityHom_sr, r_zpow]

/-- When $n$ is even (including $n = 0$), `evenParityHom hn` descends to an explicit group
isomorphism
`Abelianization (DihedralGroup n) ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)`. -/
def abelianizationEvenMulEquiv {n : ℕ} (hn : Even n) :
    Group.Abelianization (DihedralGroup n) ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_evenParityHom hn).symm).trans
    (QuotientGroup.quotientKerEquivOfRightInverse (evenParityHom hn)
      (fun p ↦ (if Multiplicative.toAdd p.2 = 0 then 1 else sr 0) *
        (if Multiplicative.toAdd p.1 = 0 then 1 else r 1))
      (by
        have h2 : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = Multiplicative.ofAdd 1 := by decide
        rintro ⟨a, b⟩
        rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl <;> simp [-ZMod.castHom_apply]
        rfl))

/-- Unfolding equation for `DihedralGroup.abelianizationEvenMulEquiv`. -/
theorem abelianizationEvenMulEquiv_def {n : ℕ} (hn : Even n)
    (x : Group.Abelianization (DihedralGroup n)) :
    abelianizationEvenMulEquiv hn x = Group.Abelianization.lift (evenParityHom hn) x := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  rfl

/-- Evaluation of `DihedralGroup.abelianizationEvenMulEquiv` on the class of a rotation `r i`. -/
@[simp, grind =] theorem abelianizationEvenMulEquiv_of_r {n : ℕ} (hn : Even n) (i : ZMod n) :
    abelianizationEvenMulEquiv hn (Group.Abelianization.of (r i)) =
      (Multiplicative.ofAdd (ZMod.castHom (even_iff_two_dvd.mp hn) (ZMod 2) i), 1) := (rfl)

/-- Evaluation of `DihedralGroup.abelianizationEvenMulEquiv` on the class of a reflection
`sr i`. -/
@[simp, grind =] theorem abelianizationEvenMulEquiv_of_sr {n : ℕ} (hn : Even n) (i : ZMod n) :
    abelianizationEvenMulEquiv hn (Group.Abelianization.of (sr i)) =
      (Multiplicative.ofAdd (ZMod.castHom (even_iff_two_dvd.mp hn) (ZMod 2) i),
        Multiplicative.ofAdd 1) := (rfl)

/-- Inverse evaluation formula for `DihedralGroup.abelianizationEvenMulEquiv` on a pair `(a, b)`. -/
@[simp, grind =] theorem abelianizationEvenMulEquiv_symm_mk {n : ℕ} (hn : Even n)
    (a b : Multiplicative (ZMod 2)) :
    (abelianizationEvenMulEquiv hn).symm (a, b) =
      (if Multiplicative.toAdd b = 0 then 1 else Group.Abelianization.of (sr 0)) *
        (if Multiplicative.toAdd a = 0 then 1 else Group.Abelianization.of (r 1)) := by
  change Group.Abelianization.of ((if Multiplicative.toAdd b = 0 then 1 else sr 0) *
    (if Multiplicative.toAdd a = 0 then 1 else r 1)) = _
  rw [map_mul]
  split_ifs <;> simp

/-- Whenever $n \in \mathbb{N}$ is even (including $n = 0$), the abelianization of
`DihedralGroup n` is a Klein four-group (`IsKleinFour`). -/
theorem isKleinFour_abelianization_of_even {n : ℕ} (hn : Even n) :
    IsKleinFour (Group.Abelianization (DihedralGroup n)) :=
  ((MulEquiv.prodMultiplicative (ZMod 2) (ZMod 2)).trans
    (abelianizationEvenMulEquiv hn).symm).isKleinFour_congr.mp inferInstance

/-- Whenever $n \in \mathbb{N}$ is even (including $n = 0$), the commutator subgroup of
`DihedralGroup n` has index $4$. -/
theorem index_commutator_of_even {n : ℕ} (hn : Even n) :
    (commutator (DihedralGroup n)).index = 4 := by
  have := isKleinFour_abelianization_of_even hn
  exact IsKleinFour.card_four (G := Group.Abelianization (DihedralGroup n))

/-- For every $m \in \mathbb{N}$ (including $m = 0$), the commutator subgroup of
`DihedralGroup (2 * m)` has natural cardinality $m$. -/
theorem natCard_commutator_mul_two (m : ℕ) :
    Nat.card (commutator (DihedralGroup (2 * m))) = m := by
  have h := (commutator (DihedralGroup (2 * m))).card_mul_index
  rw [index_commutator_of_even (even_two_mul m), nat_card] at h
  omega

end Abelianization

/-! ### 3. Nilpotency, $Z$-Group Parity, Solutions to $g^2 = 1$, and Even Conjugacy Classes -/

section NilpotencyAndConjugacy

/-- For every $n \in \mathbb{N}$ (including $n = 0$), `DihedralGroup n` is nilpotent if and only if
$n = 2^k$ for some $k \in \mathbb{N}$. -/
theorem isNilpotent_iff (n : ℕ) : Group.IsNilpotent (DihedralGroup n) ↔ ∃ k : ℕ, n = 2 ^ k := by
  rw [Subgroup.nilpotent_iff_lowerCentralSeries]
  constructor
  · rintro ⟨c, hc⟩
    have hc' : Subgroup.lowerCentralSeries (⊤ : Subgroup (DihedralGroup n)) (max c 1) = ⊥ := by
      rcases le_total 1 c with h1 | h1
      · rwa [max_eq_left h1]
      · interval_cases c
        · rw [Subgroup.lowerCentralSeries_zero] at hc
          have hsr : (sr 0 : DihedralGroup n) ∈ (⊥ : Subgroup (DihedralGroup n)) :=
            hc ▸ Subgroup.mem_top (sr 0)
          exact absurd (Subgroup.mem_bot.mp hsr) (TauCeti.dihedralSr_ne_one 0)
        · simpa using hc
    rw [lowerCentralSeries_top_eq_zpowers_r_two_pow (le_max_right c 1),
      Subgroup.zpowers_eq_bot, one_def, r.injEq] at hc'
    have hdvd : n ∣ 2 ^ max c 1 := by rw [← ZMod.natCast_eq_zero_iff]; exact_mod_cast hc'
    obtain ⟨k, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    refine ⟨max k 1, ?_⟩
    rw [lowerCentralSeries_top_eq_zpowers_r_two_pow (le_max_right k 1),
      Subgroup.zpowers_eq_bot, one_def, r.injEq]
    have hdvd : 2 ^ k ∣ 2 ^ max k 1 := Nat.pow_dvd_pow 2 (le_max_left k 1)
    exact_mod_cast (ZMod.natCast_eq_zero_iff (2 ^ max k 1) (2 ^ k)).mpr hdvd

/-- Assuming $n \neq 0$, `DihedralGroup n` is a $Z$-group (every Sylow subgroup is cyclic) if and
only if $n$ is odd. -/
theorem isZGroup_iff {n : ℕ} (hn : n ≠ 0) : IsZGroup (DihedralGroup n) ↔ Odd n := by
  have : NeZero n := ⟨hn⟩
  constructor
  · intro hZ
    by_contra hnot
    have heven : Even n := Nat.not_odd_iff_even.mp hnot
    exact (isKleinFour_abelianization_of_even heven).not_isCyclic IsZGroup.isCyclic_abelianization
  · intro hodd
    have hcop : (Nat.card (TauCeti.dihedralRotations n)).Coprime
        (Nat.card (Subgroup.zpowers (sr (0 : ZMod n)))) := by
      rw [TauCeti.card_dihedralRotations, Nat.card_zpowers, orderOf_sr]
      exact hodd.coprime_two_right
    have hcomp := TauCeti.isComplement'_dihedralRotations_zpowers_sr (n := n) 0
    exact isZGroup_iff_exists_mulEquiv.mpr
      ⟨TauCeti.dihedralRotations n, Subgroup.zpowers (sr 0), _,
        (SemidirectProduct.mulEquivSubgroup hcomp).symm, inferInstance, inferInstance, hcop⟩

private lemma add_self_eq_zero_iff_even {n m : ℕ} (hnm : n = 2 * m) (hm : m ≠ 0) (i : ZMod n) :
    i + i = 0 ↔ i = 0 ∨ i = (m : ZMod n) := by
  have : NeZero n := ⟨by omega⟩
  constructor
  · intro h
    rcases (ZMod.neg_eq_self_iff i).mp (neg_eq_iff_add_eq_zero.mpr h) with rfl | hval
    · exact Or.inl rfl
    · right; rw [← ZMod.natCast_zmod_val i]; congr 1; omega
  · rintro (rfl | rfl)
    · rw [add_zero]
    · rw [← Nat.cast_add, ← two_mul, ← hnm, ZMod.natCast_self]

private lemma m_ne_zero_in_zmod_even {n m : ℕ} (hnm : n = 2 * m) (hm : m ≠ 0) :
    (m : ZMod n) ≠ 0 := by
  rw [ne_eq, ZMod.natCast_eq_zero_iff]
  intro hdvd
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdvd
  omega

private lemma r_sq_eq_one_iff_even {m : ℕ} (hm : m ≠ 0) (i : ZMod (2 * m)) :
    (r i : DihedralGroup (2 * m)) ^ 2 = 1 ↔ i = 0 ∨ i = (m : ZMod (2 * m)) := by
  rw [sq, r_mul_r, one_def, r.injEq, add_self_eq_zero_iff_even rfl hm]

/-- Explicit equivalence identifying the elements satisfying $g^2 = 1$ in `DihedralGroup (2 * m)`
($m \neq 0$) with `{r 0, r m} ⊔ {sr i}`, parameterized by `Bool ⊕ ZMod (2 * m)`. -/
def evenSqEqOneEquiv {m : ℕ} (hm : m ≠ 0) :
    {g : DihedralGroup (2 * m) // g ^ 2 = 1} ≃ Bool ⊕ ZMod (2 * m) where
  toFun
    | ⟨r i, _⟩ => .inl (decide (i = 0))
    | ⟨sr i, _⟩ => .inr i
  invFun
    | .inl true => ⟨r 0, by simp⟩
    | .inl false => ⟨r (m : ZMod (2 * m)), (r_sq_eq_one_iff_even hm _).mpr (Or.inr rfl)⟩
    | .inr i => ⟨sr i, by rw [sq, sr_mul_self]⟩
  left_inv := by
    rintro ⟨i | i, hi⟩
    · rcases (r_sq_eq_one_iff_even hm i).mp hi with rfl | rfl <;>
        simp [m_ne_zero_in_zmod_even rfl hm]
    · rfl
  right_inv := by
    rintro ((_ | _) | i) <;> simp [m_ne_zero_in_zmod_even rfl hm]

/-- For every $m \neq 0$, the number of solutions to $g^2 = 1$ in `DihedralGroup (2 * m)` is
$2m + 2$ ($2$ central rotations `r 0`, `r m` together with all $2m$ reflections `sr i`). -/
theorem natCard_sq_eq_one_even {m : ℕ} (hm : m ≠ 0) :
    Nat.card {g : DihedralGroup (2 * m) // g ^ 2 = 1} = 2 * m + 2 := by
  have : NeZero (2 * m) := ⟨mul_ne_zero two_ne_zero hm⟩
  rw [Nat.card_congr (evenSqEqOneEquiv hm), Nat.card_sum, Nat.card_zmod]
  simp [Nat.card_eq_fintype_card, add_comm]

private lemma commute_r_sr_even {m : ℕ} (hm : m ≠ 0) (i j : ZMod (2 * m)) :
    Commute (r i) (sr j) ↔ i = 0 ∨ i = (m : ZMod (2 * m)) := by
  rw [commute_iff_eq, r_mul_sr, sr_mul_r, sr.injEq, sub_eq_iff_eq_add, add_assoc, left_eq_add,
    add_self_eq_zero_iff_even rfl hm]

private lemma commute_sr_r_even {m : ℕ} (hm : m ≠ 0) (i j : ZMod (2 * m)) :
    Commute (sr i) (r j) ↔ j = 0 ∨ j = (m : ZMod (2 * m)) := by
  rw [Commute.symm_iff]; exact commute_r_sr_even hm j i

private lemma commute_sr_sr_even {m : ℕ} (hm : m ≠ 0) (i j : ZMod (2 * m)) :
    Commute (sr i) (sr j) ↔ j - i = 0 ∨ j - i = (m : ZMod (2 * m)) := by
  rw [commute_iff_eq, sr_mul_sr, sr_mul_sr, r.injEq]
  have hiff : j - i = i - j ↔ (j - i) + (j - i) = 0 := by
    constructor
    · intro h; nth_rw 2 [h]; ring
    · intro h; calc j - i = -(j - i) := (neg_eq_iff_add_eq_zero.mpr h).symm
        _ = i - j := by ring
  rw [hiff, add_self_eq_zero_iff_even rfl hm]

/-- Explicit equivalence decomposing commuting pairs in `DihedralGroup (2 * m)` ($m \neq 0$) across
rotation-rotation, rotation-reflection, reflection-rotation, and reflection-reflection sectors. -/
def evenCommuteEquiv {m : ℕ} (hm : m ≠ 0) :
    { p : DihedralGroup (2 * m) × DihedralGroup (2 * m) // Commute p.1 p.2 } ≃
      (ZMod (2 * m) × ZMod (2 * m)) ⊕
        (Bool × ZMod (2 * m)) ⊕
        (ZMod (2 * m) × Bool) ⊕
        (ZMod (2 * m) × Bool) where
  toFun
    | ⟨⟨r i, r j⟩, _⟩ => .inl (i, j)
    | ⟨⟨r i, sr j⟩, _⟩ => .inr (.inl (decide (i = 0), j))
    | ⟨⟨sr i, r j⟩, _⟩ => .inr (.inr (.inl (i, decide (j = 0))))
    | ⟨⟨sr i, sr j⟩, _⟩ => .inr (.inr (.inr (i, decide (j - i = 0))))
  invFun
    | .inl (i, j) => ⟨⟨r i, r j⟩, by rw [commute_iff_eq, r_mul_r, r_mul_r, add_comm]⟩
    | .inr (.inl (b, j)) =>
      ⟨⟨r (if b then 0 else m), sr j⟩, by rw [commute_r_sr_even hm]; cases b <;> simp⟩
    | .inr (.inr (.inl (i, b))) =>
      ⟨⟨sr i, r (if b then 0 else m)⟩, by rw [commute_sr_r_even hm]; cases b <;> simp⟩
    | .inr (.inr (.inr (i, b))) =>
      ⟨⟨sr i, sr (i + if b then 0 else m)⟩, by
        rw [commute_sr_sr_even hm, add_sub_cancel_left]; cases b <;> simp⟩
  left_inv := by
    have hm0 := m_ne_zero_in_zmod_even (n := 2 * m) rfl hm
    rintro ⟨⟨i | i, j | j⟩, h⟩
    · rfl
    · rcases (commute_r_sr_even hm i j).mp h with rfl | rfl <;> simp [hm0]
    · rcases (commute_sr_r_even hm i j).mp h with rfl | rfl <;> simp [hm0]
    · rcases (commute_sr_sr_even hm i j).mp h with hji | hji
      · have hj : j = i := sub_eq_zero.mp hji
        subst hj; simp
      · have hj : j = i + (m : ZMod (2 * m)) := eq_add_of_sub_eq' hji
        subst hj; simp [hm0]
  right_inv := by
    have hm0 := m_ne_zero_in_zmod_even (n := 2 * m) rfl hm
    rintro ((⟨i, j⟩) | (⟨b, j⟩) | (⟨i, b⟩) | (⟨i, b⟩))
    · rfl
    · cases b <;> simp [hm0]
    · cases b <;> simp [hm0]
    · cases b <;> simp [hm0]

/-- For every $m \neq 0$, the number of commuting pairs in
`DihedralGroup (2 * m) × DihedralGroup (2 * m)` equals $4m(m + 3)$ (complementing Mathlib's
`DihedralGroup.card_commute_odd`). -/
theorem card_commute_even {m : ℕ} (hm : m ≠ 0) :
    Nat.card { p : DihedralGroup (2 * m) × DihedralGroup (2 * m) // Commute p.1 p.2 } =
      4 * m * (m + 3) := by
  have : NeZero (2 * m) := ⟨mul_ne_zero two_ne_zero hm⟩
  rw [Nat.card_congr (evenCommuteEquiv hm)]
  simp [Nat.card_eq_fintype_card]
  ring

/-- For every $m \neq 0$, the number of conjugacy classes of `DihedralGroup (2 * m)` equals $m + 3$
(complementing Mathlib's `DihedralGroup.card_conjClasses_odd`). -/
theorem card_conjClasses_even {m : ℕ} (hm : m ≠ 0) :
    Nat.card (ConjClasses (DihedralGroup (2 * m))) = m + 3 := by
  have h := card_comm_eq_card_conjClasses_mul_card (DihedralGroup (2 * m))
  rw [card_commute_even hm, nat_card] at h
  have hpos : 0 < 2 * (2 * m) := by positivity
  nlinarith

end NilpotencyAndConjugacy

/-! ### 4. Characteristicity of Rotations and the Affine Automorphism Theorem -/

section Automorphisms

private def affineEnd (n : ℕ) (g : TauCeti.AffineGroup (ZMod n)) :
    DihedralGroup n →* DihedralGroup n where
  toFun
    | .r i => .r ((g.right : ZMod n) * i)
    | .sr i => .sr ((g.right : ZMod n) * i + g.left.toAdd)
  map_one' := by change r ((g.right : ZMod n) * 0) = r 0; rw [mul_zero]
  map_mul' := by
    rintro (i | i) (j | j)
    · exact congrArg r (mul_add _ i j)
    · exact congrArg sr (by ring)
    · exact congrArg sr (by ring)
    · exact congrArg r (by ring)

private lemma affineEnd_comp (n : ℕ) (g h : TauCeti.AffineGroup (ZMod n)) (x : DihedralGroup n) :
    affineEnd n g (affineEnd n h x) = affineEnd n (g * h) x := by
  rcases x with i | i
  · change r ((g.right : ZMod n) * ((h.right : ZMod n) * i)) = r (((g * h).right : ZMod n) * i)
    exact congrArg r (by simp [mul_assoc])
  · change sr ((g.right : ZMod n) * ((h.right : ZMod n) * i + h.left.toAdd) + g.left.toAdd) =
      sr (((g * h).right : ZMod n) * i + (g * h).left.toAdd)
    refine congrArg sr ?_
    simp only [SemidirectProduct.mul_right, Units.val_mul, SemidirectProduct.mul_left,
      toAdd_mul, TauCeti.affineAction_apply_toAdd]
    ring

private lemma affineEnd_one (n : ℕ) (x : DihedralGroup n) :
    affineEnd n 1 x = x := by
  rcases x with i | i
  · exact congrArg r (one_mul i)
  · exact congrArg sr (by change (1 : ZMod n) * i + 0 = i; ring)

/-- For any $n \in \mathbb{N}$ and any affine transformation $g = (b, u)$ in
`TauCeti.AffineGroup (ZMod n)`, the automorphism of `DihedralGroup n` sending `r i ↦ r (u * i)` and
`sr i ↦ sr (u * i + b)`. -/
def autOfAffine (n : ℕ) (g : TauCeti.AffineGroup (ZMod n)) : MulAut (DihedralGroup n) where
  toFun := affineEnd n g
  invFun := affineEnd n g⁻¹
  left_inv x := (affineEnd_comp n g⁻¹ g x).trans (by rw [inv_mul_cancel]; exact affineEnd_one n x)
  right_inv x := (affineEnd_comp n g g⁻¹ x).trans (by rw [mul_inv_cancel]; exact affineEnd_one n x)
  map_mul' := map_mul _

/-- Unfolding equation for `DihedralGroup.autOfAffine` on elements of `DihedralGroup n`. -/
theorem autOfAffine_def (n : ℕ) (g : TauCeti.AffineGroup (ZMod n)) (x : DihedralGroup n) :
    autOfAffine n g x =
      match x with
      | .r i => .r ((g.right : ZMod n) * i)
      | .sr i => .sr ((g.right : ZMod n) * i + g.left.toAdd) := (rfl)

/-- Evaluation of `DihedralGroup.autOfAffine` on a rotation `r i`. -/
@[simp, grind =] theorem autOfAffine_r (n : ℕ) (g : TauCeti.AffineGroup (ZMod n)) (i : ZMod n) :
    autOfAffine n g (r i) = r ((g.right : ZMod n) * i) := (rfl)

/-- Evaluation of `DihedralGroup.autOfAffine` on a reflection `sr i`. -/
@[simp, grind =] theorem autOfAffine_sr (n : ℕ) (g : TauCeti.AffineGroup (ZMod n)) (i : ZMod n) :
    autOfAffine n g (sr i) = sr ((g.right : ZMod n) * i + g.left.toAdd) := (rfl)

/-- The inverse automorphism of `DihedralGroup.autOfAffine n g` is `autOfAffine n g⁻¹`. -/
@[simp, grind =] theorem autOfAffine_symm (n : ℕ) (g : TauCeti.AffineGroup (ZMod n)) :
    (autOfAffine n g).symm = autOfAffine n g⁻¹ := by ext x; rfl

/-- Group homomorphism `TauCeti.AffineGroup (ZMod n) →* MulAut (DihedralGroup n)` bundling
`DihedralGroup.autOfAffine n`. -/
def affineToMulAut (n : ℕ) : TauCeti.AffineGroup (ZMod n) →* MulAut (DihedralGroup n) where
  toFun := autOfAffine n
  map_one' := MulEquiv.ext (affineEnd_one n)
  map_mul' g h := MulEquiv.ext fun x ↦ (affineEnd_comp n g h x).symm

/-- Unfolding equation for `DihedralGroup.affineToMulAut`. -/
@[simp, grind =] theorem affineToMulAut_apply (n : ℕ) (g : TauCeti.AffineGroup (ZMod n)) :
    affineToMulAut n g = autOfAffine n g := (rfl)

/-- For every $n \in \mathbb{N}$ (including $n = 0, 1, 2$), the affine automorphism homomorphism
`affineToMulAut n` is injective. -/
theorem affineToMulAut_injective (n : ℕ) : Function.Injective (affineToMulAut n) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro g hg
  rw [MonoidHom.mem_ker] at hg
  have hsr0 : affineToMulAut n g (sr 0) = sr 0 := DFunLike.congr_fun hg (sr 0)
  have hr1 : affineToMulAut n g (r 1) = r 1 := DFunLike.congr_fun hg (r 1)
  rw [affineToMulAut_apply, autOfAffine_sr, mul_zero, zero_add, sr.injEq] at hsr0
  rw [affineToMulAut_apply, autOfAffine_r, mul_one, r.injEq] at hr1
  exact Subgroup.mem_bot.mpr (SemidirectProduct.ext (Multiplicative.ext hsr0) (Units.ext hr1))

/-- Whenever $n \neq 1$ and $n \neq 2$ (covering both $n = 0$ and all $n \ge 3$), the rotation
subgroup `TauCeti.dihedralRotations n` is characteristic in `DihedralGroup n`. -/
theorem characteristic_dihedralRotations {n : ℕ} (hn1 : n ≠ 1) (hn2 : n ≠ 2) :
    (TauCeti.dihedralRotations n).Characteristic := by
  have hr2_ne : (r 2 : DihedralGroup n) ≠ 1 := by
    rw [one_def, ne_eq, r.injEq]
    intro h2
    have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp (by exact_mod_cast h2)
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with rfl | rfl <;> contradiction
  have hmem_aut (φ : MulAut (DihedralGroup n)) (g : DihedralGroup n)
      (hg : g ∈ TauCeti.dihedralRotations n) : φ g ∈ TauCeti.dihedralRotations n := by
    obtain ⟨i, rfl⟩ := TauCeti.mem_dihedralRotations_iff.mp hg
    have hr1 : φ (r 1) ∈ TauCeti.dihedralRotations n := by
      rcases hφ : φ (r 1) with v | c
      · exact TauCeti.r_mem_dihedralRotations v
      · exfalso
        have hsq : φ (r 2) = 1 := by
          rw [show (r 2 : DihedralGroup n) = r 1 * r 1 by rw [r_mul_r]; norm_num,
            map_mul, hφ, sr_mul_self]
        exact hr2_ne (φ.injective (hsq.trans (map_one φ).symm))
    have hi : r i = (r 1 : DihedralGroup n) ^ (ZMod.cast i : ℤ) := by
      rw [r_one_zpow, ZMod.intCast_zmod_cast]
    rw [hi, map_zpow]; exact zpow_mem hr1 _
  refine ⟨fun φ ↦ ?_⟩
  ext x; rw [Subgroup.mem_comap]
  exact ⟨fun hx ↦ by simpa using hmem_aut φ⁻¹ (φ x) hx, hmem_aut φ x⟩

/-- Whenever $n \neq 1$ and $n \neq 2$ (covering both $n = 0$ and all $n \ge 3$),
`affineToMulAut n` is bijective. -/
theorem affineToMulAut_bijective {n : ℕ} (hn1 : n ≠ 1) (hn2 : n ≠ 2) :
    Function.Bijective (affineToMulAut n) := by
  refine ⟨affineToMulAut_injective n, fun φ ↦ ?_⟩
  have hchar := characteristic_dihedralRotations hn1 hn2
  have hr1_mem : φ (r 1) ∈ TauCeti.dihedralRotations n :=
    Subgroup.mem_comap.mp ((SetLike.ext_iff.mp (hchar.fixed φ) (r 1)).mpr
      (TauCeti.r_mem_dihedralRotations 1))
  have hr1_inv_mem : φ⁻¹ (r 1) ∈ TauCeti.dihedralRotations n :=
    Subgroup.mem_comap.mp ((SetLike.ext_iff.mp (hchar.fixed φ⁻¹) (r 1)).mpr
      (TauCeti.r_mem_dihedralRotations 1))
  obtain ⟨v, hv⟩ := TauCeti.mem_dihedralRotations_iff.mp hr1_mem
  obtain ⟨w, hw⟩ := TauCeti.mem_dihedralRotations_iff.mp hr1_inv_mem
  have hφ_r (t : ZMod n) : φ (r t) = r (v * t) := by
    have ht : r t = (r 1 : DihedralGroup n) ^ (ZMod.cast t : ℤ) := by
      rw [r_one_zpow, ZMod.intCast_zmod_cast]
    rw [ht, map_zpow, hv, r_zpow, ZMod.intCast_zmod_cast]
  have hvw : v * w = 1 := by
    have h1 : φ (φ⁻¹ (r 1)) = r 1 := φ.apply_symm_apply (r 1)
    rw [hw, hφ_r] at h1; exact r.inj h1
  let u : (ZMod n)ˣ := ⟨v, w, hvw, mul_comm v w ▸ hvw⟩
  have hsr0_not : φ (sr 0) ∉ TauCeti.dihedralRotations n := fun hmem ↦
    TauCeti.sr_notMem_dihedralRotations 0
      ((SetLike.ext_iff.mp (hchar.fixed φ) (sr 0)).mp hmem)
  have hsr0 : ∃ b : ZMod n, φ (sr 0) = sr b := by
    rcases h : φ (sr 0) with b | b
    · exact absurd (h ▸ TauCeti.r_mem_dihedralRotations b) hsr0_not
    · exact ⟨b, rfl⟩
  obtain ⟨b, hb⟩ := hsr0
  refine ⟨⟨Multiplicative.ofAdd b, u⟩, MulEquiv.ext fun x ↦ ?_⟩
  rcases x with i | i
  · exact (hφ_r i).symm
  · rw [affineToMulAut_apply, autOfAffine_sr,
      show sr i = sr 0 * r i by rw [sr_mul_r, zero_add], map_mul, hb, hφ_r, sr_mul_r]
    exact congrArg sr (add_comm (v * i) b)

/-- Whenever $n \neq 1$ and $n \neq 2$ (covering both $n = 0$ and all $n \ge 3$),
`TauCeti.AffineGroup (ZMod n)` is isomorphic to `MulAut (DihedralGroup n)` via
`DihedralGroup.affineToMulAut n`. -/
noncomputable def affineMulEquivMulAut {n : ℕ} (hn1 : n ≠ 1) (hn2 : n ≠ 2) :
    TauCeti.AffineGroup (ZMod n) ≃* MulAut (DihedralGroup n) :=
  MulEquiv.ofBijective (affineToMulAut n) (affineToMulAut_bijective hn1 hn2)

/-- Unfolding equation for `DihedralGroup.affineMulEquivMulAut`. -/
theorem affineMulEquivMulAut_def {n : ℕ} (hn1 : n ≠ 1) (hn2 : n ≠ 2) :
    affineMulEquivMulAut hn1 hn2 =
      MulEquiv.ofBijective (affineToMulAut n) (affineToMulAut_bijective hn1 hn2) := (rfl)

/-- Evaluation of `DihedralGroup.affineMulEquivMulAut` agrees with `autOfAffine`. -/
@[simp, grind =] theorem affineMulEquivMulAut_apply {n : ℕ} (hn1 : n ≠ 1) (hn2 : n ≠ 2)
    (g : TauCeti.AffineGroup (ZMod n)) :
    affineMulEquivMulAut hn1 hn2 g = autOfAffine n g :=
  MulEquiv.ofBijective_apply _ _ g

/-- For every $n \ge 3$, the automorphism group `MulAut (DihedralGroup n)` has cardinality
$n \varphi(n)$. -/
theorem natCard_mulAut {n : ℕ} (hn : 3 ≤ n) :
    Nat.card (MulAut (DihedralGroup n)) = n * Nat.totient n := by
  have hn1 : n ≠ 1 := by omega
  have hn2 : n ≠ 2 := by omega
  have : NeZero n := ⟨by omega⟩
  rw [← Nat.card_congr (affineMulEquivMulAut hn1 hn2).toEquiv, SemidirectProduct.card,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient]

/-- Sharpness at $n = 2$: the rotation subgroup `TauCeti.dihedralRotations 2` is not characteristic
in the Klein four-group `DihedralGroup 2`. -/
theorem not_characteristic_dihedralRotations_two :
    ¬ (TauCeti.dihedralRotations 2).Characteristic := by
  intro hchar
  let f : DihedralGroup 2 → DihedralGroup 2
    | r i => if i = 0 then r 0 else sr 0
    | sr i => if i = 0 then r 1 else sr 1
  have hf_inv : Function.Involutive f := by rintro (i | i) <;> fin_cases i <;> rfl
  let φ : MulAut (DihedralGroup 2) := IsKleinFour.mulEquiv hf_inv.toPerm rfl
  have hfix := SetLike.ext_iff.mp (hchar.fixed φ) (sr 0)
  have hmem : φ (sr 0) ∈ TauCeti.dihedralRotations 2 := TauCeti.r_mem_dihedralRotations 1
  exact TauCeti.sr_notMem_dihedralRotations 0 (hfix.mp hmem)

end Automorphisms

/-! ### 5. Domain-Authentic Positive and Negative `[Nontrivial]` Witnesses -/

section Witnesses

/-- Nontrivial positive witness: `DihedralGroup 4` ($|D_4| = 8$) is nilpotent. -/
theorem isNilpotent_four : Group.IsNilpotent (DihedralGroup 4) :=
  (isNilpotent_iff 4).mpr ⟨2, rfl⟩

/-- Nontrivial negative witness: `DihedralGroup 3` ($|D_3| = 6$) is not nilpotent. -/
theorem not_isNilpotent_three : ¬ Group.IsNilpotent (DihedralGroup 3) := by
  rw [isNilpotent_iff]
  rintro ⟨k, hk⟩
  have hle : k ≤ 2 := by
    by_contra! hlt
    have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hlt
    omega
  interval_cases k <;> omega

/-- Nontrivial positive witness: `DihedralGroup 3` ($|D_3| = 6$) is a $Z$-group. -/
theorem isZGroup_three : IsZGroup (DihedralGroup 3) :=
  (isZGroup_iff (by decide)).mpr ⟨1, rfl⟩

/-- Nontrivial negative witness: `DihedralGroup 4` ($|D_4| = 8$) is not a $Z$-group. -/
theorem not_isZGroup_four : ¬ IsZGroup (DihedralGroup 4) := by
  rw [isZGroup_iff (by decide)]; decide

/-- Nontrivial positive witness: `Abelianization (DihedralGroup 4)` is a Klein four-group. -/
theorem isKleinFour_abelianization_four : IsKleinFour (Group.Abelianization (DihedralGroup 4)) :=
  isKleinFour_abelianization_of_even ⟨2, rfl⟩

/-- Nontrivial negative witness: `Abelianization (DihedralGroup 3)` is not a Klein four-group. -/
theorem not_isKleinFour_abelianization_three :
    ¬ IsKleinFour (Group.Abelianization (DihedralGroup 3)) := by
  intro hk4
  have hcard := hk4.card_four
  have hodd : Odd 3 := ⟨1, rfl⟩
  have h2 : Nat.card (Group.Abelianization (DihedralGroup 3)) = 2 := by
    rw [Nat.card_congr (abelianizationOddMulEquiv hodd).toEquiv,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  omega

/-- Nontrivial positive witness: `TauCeti.dihedralRotations 3` is characteristic in
`DihedralGroup 3` (contrasting with `DihedralGroup.not_characteristic_dihedralRotations_two` at
$n = 2$). -/
theorem characteristic_dihedralRotations_three :
    (TauCeti.dihedralRotations 3).Characteristic :=
  characteristic_dihedralRotations (by decide) (by decide)

end Witnesses

end DihedralGroup

end
