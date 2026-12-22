module

public import PaperLib.NumberTheory.MulChar.Basic

import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality

/-!
# Column Orthogonality, Multiplicative Fourier Analysis, and Subgroup Annihilators

Dual-group column orthogonality, multiplicative Fourier–Plancherel analysis on unit groups,
subgroup annihilator coset indicators, and finite-field power-residue root-multiplicity formulas
for `MulChar M R` over commutative monoids `M` with finite unit group `Mˣ` (without requiring `M`
itself to be finite):

1. **Dual-group order equality, unit separation, and column orthogonality under `[Finite Mˣ]`**:
   noncanonical isomorphism `MulChar M R ≃* Mˣ`, unit separation, and untwisted/tagged column
   orthogonality in `finsum` and `Finset.univ` forms, witnessed on the infinite ring `ℤ`.
2. **Multiplicative Fourier transform, unit convolution, inversion, and Parseval–Plancherel**:
   module-valued `MulChar.fourierTransform`, `MulChar.unitConv`, convolution multiplicativity over
   any commutative ring, module-valued Fourier inversion, and complex Parseval–Plancherel formulas.
3. **Subgroup annihilators, power-torsion duality, and finite-field root-multiplicity formulas**:
   `MulChar.annihilatorMulEquiv`, `MulChar.annihilatorFinset` coset indicators, $n$-torsion power
   indicators, and uniform finite-field root-multiplicity formulas across $u = 0$ and $u \neq 0$.

## Main declarations

- `MulChar.nonempty_mulEquiv_units`, `MulChar.natCard_eq_natCard_units`,
  `MulChar.exists_apply_unit_ne_one`, `MulChar.exists_apply_ne_of_units_ne`,
  `MulChar.exists_apply_ne_one`: dual-group isomorphism, cardinality equality, and unit separation.
- `MulChar.finsum_apply_eq_ite`, `MulChar.sum_apply_eq_ite`, `MulChar.finsum_mul_inv_apply`,
  `MulChar.sum_mul_inv_apply_unit`, `MulChar.finsum_apply_int_eq_ite`: untwisted and tagged column
  orthogonality (`finsum` and `Finset.univ`) and infinite-ring `ℤ` witness.
- `MulChar.fourierTransform`, `MulChar.unitConv`, `MulChar.fourierTransform_unitConv`,
  `MulChar.finsum_smul_fourierTransform`, `MulChar.eq_inv_card_units_smul_fourierTransform`,
  `MulChar.finsum_fourierTransform_mul_conj`, `MulChar.finsum_norm_fourierTransform_sq`:
  multiplicative Fourier transform, unit convolution, inversion, and Parseval–Plancherel formulas.
- `MulChar.annihilatorSubgroup`, `MulChar.annihilatorMulEquiv`, `MulChar.annihilatorFinset`,
  `MulChar.sum_annihilatorFinset`, `MulChar.torsionSubgroup`, `MulChar.torsionFinset`,
  `MulChar.nontrivialTorsionFinset`, `MulChar.sum_torsionFinset`,
  `MulChar.card_torsionFinset_complex`,
  `MulChar.card_filter_pow_eq_one_add_sum_torsionFinset_erase`,
  `MulChar.card_toFinset_pow_eq_one_add_sum_torsionFinset_erase`: subgroup annihilators, $n$-th
  power indicators, and uniform finite-field root-multiplicity identities.

## References

* Marius Krumm, Philipp A. Hoehn, Markus P. Mueller, *Quantum reference frame transformations as
  symmetries and the paradox of the third particle*, arXiv:2011.01951 (2021) (source licensed
  under CC BY 4.0).
-/

public section

namespace MulChar

/-! ### 1. Unit inversion, complex conjugation, and dual-group column orthogonality -/

section UnitInv
variable {M R : Type*} [CommMonoid M] [CommMonoidWithZero R]

/-- On any unit $u \in M^\times$, the inverse character $\chi^{-1}$ evaluates as
$\chi^{-1}(u) = \chi(u^{-1})$. -/
theorem inv_apply_unit (χ : MulChar M R) (u : Mˣ) :
    χ⁻¹ (u : M) = χ ((u⁻¹ : Mˣ) : M) := by
  have h1 : χ (u : M) * χ⁻¹ (u : M) = 1 := by rw [← mul_apply, mul_inv_cancel, one_apply_coe]
  have h2 : χ (u : M) * χ ((u⁻¹ : Mˣ) : M) = 1 := by
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, MulChar.map_one]
  exact (u.isUnit.map χ).mul_left_cancel (h1.trans h2.symm)

end UnitInv

section ComplexHelpers

/-- For every nonzero natural number $n$ (`[NeZero n]`), the complex field $\mathbb{C}$ possesses
enough $n$-th roots of unity. -/
theorem hasEnoughRootsOfUnity_complex (n : ℕ) [NeZero n] : HasEnoughRootsOfUnity ℂ n :=
  ⟨⟨_, Complex.isPrimitiveRoot_exp n NeZero.out⟩, rootsOfUnity.isCyclic ℂ n⟩

/-- For a complex multiplicative character $\chi : M \to \mathbb{C}$ on a commutative monoid with
finite unit group $M^\times$, $\overline{\chi(a)} = \chi^{-1}(a)$ for all $a \in M$. -/
theorem star_apply_complex {M : Type*} [CommMonoid M] [Finite Mˣ] (χ : MulChar M ℂ) (a : M) :
    star (χ a) = χ⁻¹ a := by
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    rw [inv_apply_eq_inv', Complex.inv_eq_conj (norm_apply_unit χ u), RCLike.star_def]
  · rw [map_nonunit _ ha, map_nonunit _ ha, star_zero]

/-- Pointwise complex conjugation of $\chi^{-1}(a)$ recovers $\chi(a)$ when $M^\times$ is finite. -/
theorem star_inv_apply_complex {M : Type*} [CommMonoid M] [Finite Mˣ] (χ : MulChar M ℂ) (a : M) :
    star (χ⁻¹ a) = χ a := by rw [star_apply_complex, inv_inv]

end ComplexHelpers

section Duality
variable {M R : Type*} [CommMonoid M] [Finite Mˣ] [CommRing R]
  [HasEnoughRootsOfUnity R (Monoid.exponent Mˣ)]

/-- When `Mˣ` is finite and `R` has enough roots of unity of order `Monoid.exponent Mˣ` (without
requiring `M` itself to be finite), `MulChar M R` is noncanonically isomorphic to `Mˣ`. -/
theorem nonempty_mulEquiv_units : Nonempty (MulChar M R ≃* Mˣ) :=
  ⟨mulEquivToUnitHom.trans (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity Mˣ R).some⟩

/-- When `Mˣ` is finite and `R` has enough roots of unity of order `Monoid.exponent Mˣ`,
`Nat.card (MulChar M R) = Nat.card Mˣ`. -/
theorem natCard_eq_natCard_units : Nat.card (MulChar M R) = Nat.card Mˣ :=
  Nat.card_congr nonempty_mulEquiv_units.some.toEquiv

/-- Point separation for nontrivial units: for every $u \in M^\times$ with $u \neq 1$, there exists
$\chi \in \mathrm{MulChar}(M, R)$ such that $\chi(u) \neq 1$. -/
theorem exists_apply_unit_ne_one {u : Mˣ} (hu : u ≠ 1) :
    ∃ χ : MulChar M R, χ (u : M) ≠ 1 :=
  (exists_apply_ne_one_iff_exists_monoidHom u).mpr
    (CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Mˣ R hu)

/-- Distinct units $u \neq v$ in $M^\times$ are separated by some multiplicative character
$\chi \in \mathrm{MulChar}(M, R)$. -/
theorem exists_apply_ne_of_units_ne {u v : Mˣ} (huv : u ≠ v) :
    ∃ χ : MulChar M R, χ (u : M) ≠ χ (v : M) := by
  obtain ⟨χ, hχ⟩ := exists_apply_unit_ne_one (R := R) (mt mul_inv_eq_one.mp huv)
  refine ⟨χ, fun h ↦ hχ ?_⟩
  rw [Units.val_mul, map_mul, h, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    MulChar.map_one]

/-- When `R` is nontrivial and has enough roots of unity for `Mˣ`, every $a \neq 1$ in $M$ (unit or
non-unit) satisfies $\chi(a) \neq 1$ for some $\chi \in \mathrm{MulChar}(M, R)$. -/
theorem exists_apply_ne_one [Nontrivial R] {a : M} (ha : a ≠ 1) :
    ∃ χ : MulChar M R, χ a ≠ 1 := by
  by_cases hu : IsUnit a
  · exact exists_apply_unit_ne_one (u := hu.unit) fun h ↦
      ha (by rw [← hu.unit_spec, h, Units.val_one])
  · exact ⟨1, by simpa only [map_nonunit _ hu] using zero_ne_one⟩

end Duality

section ColumnNonUnit
variable {M R : Type*} [CommMonoid M] [CommRing R]

/-- At a non-unit tag $b \notin M^\times$, the tagged character sum
$\sum_\chi \chi(a)\,\chi^{-1}(b)$ vanishes unconditionally because every $\chi^{-1}(b) = 0$. -/
theorem finsum_mul_inv_apply_of_not_isUnit {b : M} (hb : ¬ IsUnit b) (a : M) :
    ∑ᶠ χ : MulChar M R, χ a * χ⁻¹ b = 0 := by simp_rw [map_nonunit _ hb, mul_zero, finsum_zero]

/-- `Finset.univ` form of `MulChar.finsum_mul_inv_apply_of_not_isUnit` under
`[Fintype (MulChar M R)]`. -/
theorem sum_mul_inv_apply_of_not_isUnit [Fintype (MulChar M R)] {b : M} (hb : ¬ IsUnit b) (a : M) :
    ∑ χ : MulChar M R, χ a * χ⁻¹ b = 0 :=
  (finsum_eq_sum_of_fintype _).symm.trans (finsum_mul_inv_apply_of_not_isUnit hb a)

end ColumnNonUnit

section ColumnOrthogonality
variable {M R : Type*} [CommMonoid M] [Finite Mˣ] [CommRing R] [IsDomain R]
  [HasEnoughRootsOfUnity R (Monoid.exponent Mˣ)]

/-- Evaluating all characters $\chi \in \mathrm{MulChar}(M, R)$ at $1 \in M$ sums to
$|M^\times| \cdot 1_R$. -/
theorem finsum_apply_one : ∑ᶠ χ : MulChar M R, χ (1 : M) = Nat.card Mˣ := by
  let _ : Fintype (MulChar M R) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  simp_rw [MulChar.map_one]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, natCard_eq_natCard_units,
    nsmul_one]

/-- **Untwisted column orthogonality** (`finsum` form): for every $a \neq 1$ in $M$,
$\sum_{\chi \in \mathcal{X}(M, R)} \chi(a) = 0$. -/
theorem finsum_apply_eq_zero_of_ne_one {a : M} (ha : a ≠ 1) :
    ∑ᶠ χ : MulChar M R, χ a = 0 := by
  let _ : Fintype (MulChar M R) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  by_cases hu : IsUnit a
  · obtain ⟨u, rfl⟩ := hu
    have hu1 : u ≠ 1 := fun h ↦ ha (by rw [h, Units.val_one])
    rw [← CommGroup.sum_monoidHom_apply_eq_zero_of_ne_one (M := R) hu1]
    exact Fintype.sum_equiv mulEquivToUnitHom.toEquiv _ _ fun _ ↦ rfl
  · simp_rw [map_nonunit _ hu, Finset.sum_const_zero]

/-- **Untwisted column orthogonality** in `ite` normal form (`finsum` version, requiring only
`[Finite Mˣ]`). -/
theorem finsum_apply_eq_ite [DecidableEq M] (a : M) :
    ∑ᶠ χ : MulChar M R, χ a = if a = 1 then (Nat.card Mˣ : R) else 0 := by
  split_ifs with ha; exacts [ha ▸ finsum_apply_one, finsum_apply_eq_zero_of_ne_one ha]

/-- `Finset.univ` evaluation at $1 \in M$ under `[Fintype (MulChar M R)]`. -/
theorem sum_apply_one [Fintype (MulChar M R)] :
    ∑ χ : MulChar M R, χ (1 : M) = Nat.card Mˣ :=
  (finsum_eq_sum_of_fintype _).symm.trans finsum_apply_one

/-- **Untwisted column orthogonality** (`Finset.univ` form under `[Fintype (MulChar M R)]`). -/
theorem sum_apply_eq_zero_of_ne_one [Fintype (MulChar M R)] {a : M} (ha : a ≠ 1) :
    ∑ χ : MulChar M R, χ a = 0 :=
  (finsum_eq_sum_of_fintype _).symm.trans (finsum_apply_eq_zero_of_ne_one ha)

/-- **Untwisted column orthogonality** (`Finset.univ` normal form). -/
@[simp]
theorem sum_apply_eq_ite [Fintype (MulChar M R)] [DecidableEq M] (a : M) :
    ∑ χ : MulChar M R, χ a = if a = 1 then (Nat.card Mˣ : R) else 0 :=
  (finsum_eq_sum_of_fintype _).symm.trans (finsum_apply_eq_ite a)

/-- **Tagged column orthogonality at a unit** (`finsum` form): for $a \in M$ and $u \in M^\times$,
$\sum_\chi \chi(a)\,\chi^{-1}(u)$ equals $|M^\times| \cdot 1_R$ if $a = u$ and $0$ otherwise. -/
theorem finsum_mul_inv_apply_unit [DecidableEq M] (a : M) (u : Mˣ) :
    ∑ᶠ χ : MulChar M R, χ a * χ⁻¹ (u : M) = if a = u then (Nat.card Mˣ : R) else 0 := by
  have hterm (χ : MulChar M R) : χ a * χ⁻¹ (u : M) = χ (a * ((u⁻¹ : Mˣ) : M)) := by
    rw [inv_apply_unit, ← map_mul]
  simp_rw [hterm]
  have heq : a * ((u⁻¹ : Mˣ) : M) = 1 ↔ a = (u : M) := by
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, ← Units.val_mul, mul_inv_cancel, Units.val_one]⟩
    calc a = (a * ((u⁻¹ : Mˣ) : M)) * (u : M) := by
            rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
      _ = (u : M) := by rw [h, one_mul]
  by_cases hau : a = (u : M)
  · rw [ite_eq_left hau, heq.mpr hau, finsum_apply_one]
  · rw [ite_eq_right hau, finsum_apply_eq_zero_of_ne_one (mt heq.mp hau)]

/-- **Tagged column orthogonality** when $b \in M$ is a unit (`finsum` form). -/
theorem finsum_mul_inv_apply_of_isUnit [DecidableEq M] (a : M) {b : M} (hb : IsUnit b) :
    ∑ᶠ χ : MulChar M R, χ a * χ⁻¹ b = if a = b then (Nat.card Mˣ : R) else 0 := by
  obtain ⟨u, rfl⟩ := hb; exact finsum_mul_inv_apply_unit a u

/-- **Two-variable tagged column orthogonality** (`finsum` form) valid across all $a, b \in M$
(both unit and non-unit): $\sum_\chi \chi(a)\,\chi^{-1}(b)$ equals $|M^\times| \cdot 1_R$ when
$b \in M^\times$ and $a = b$, and $0$ otherwise. -/
theorem finsum_mul_inv_apply [DecidableEq M] (a b : M) [Decidable (IsUnit b)] :
    ∑ᶠ χ : MulChar M R, χ a * χ⁻¹ b = if IsUnit b ∧ a = b then (Nat.card Mˣ : R) else 0 := by
  by_cases hb : IsUnit b
  · have h := finsum_mul_inv_apply_of_isUnit (R := R) a hb
    by_cases hab : a = b
    · rw [ite_eq_left ⟨hb, hab⟩, h, ite_eq_left hab]
    · rw [ite_eq_right fun h' ↦ hab h'.2, h, ite_eq_right hab]
  · rw [ite_eq_right fun h' ↦ hb h'.1, finsum_mul_inv_apply_of_not_isUnit hb a]

/-- `Finset.univ` form of `MulChar.finsum_mul_inv_apply_of_isUnit`. -/
theorem sum_mul_inv_apply_of_isUnit [Fintype (MulChar M R)] [DecidableEq M] (a : M) {b : M}
    (hb : IsUnit b) :
    ∑ χ : MulChar M R, χ a * χ⁻¹ b = if a = b then (Nat.card Mˣ : R) else 0 :=
  (finsum_eq_sum_of_fintype _).symm.trans (finsum_mul_inv_apply_of_isUnit a hb)

/-- `Finset.univ` form of `MulChar.finsum_mul_inv_apply_unit` under `[Fintype (MulChar M R)]`. -/
@[simp]
theorem sum_mul_inv_apply_unit [Fintype (MulChar M R)] [DecidableEq M] (a : M) (u : Mˣ) :
    ∑ χ : MulChar M R, χ a * χ⁻¹ (u : M) = if a = u then (Nat.card Mˣ : R) else 0 :=
  (finsum_eq_sum_of_fintype _).symm.trans (finsum_mul_inv_apply_unit a u)

end ColumnOrthogonality

/-! ### 2. Multiplicative Fourier transform, unit convolution, inversion, and Plancherel -/

section FourierDefs
variable {M R : Type*} [CommMonoid M] [Fintype Mˣ] [CommRing R]

section ModuleTransform
variable {V : Type*} [AddCommMonoid V] [Module R V]

/-- Multiplicative Fourier transform $\widehat{f} : \mathrm{MulChar}(M, R) \to V$ of an
$R$-module-valued function $f : M \to V$, defined on the finite unit group $M^\times$ by
$\widehat{f}(\chi) = \sum_{u \in M^\times} \chi^{-1}(u) \cdot f(u)$. -/
noncomputable def fourierTransform (f : M → V) (χ : MulChar M R) : V :=
  ∑ u : Mˣ, χ⁻¹ (u : M) • f (u : M)

/-- Function-level unfolding of `MulChar.fourierTransform`. -/
theorem fourierTransform_def (f : M → V) :
    fourierTransform (R := R) f = fun χ : MulChar M R ↦ ∑ u : Mˣ, χ⁻¹ (u : M) • f (u : M) := by rfl

/-- Pointwise evaluation of `MulChar.fourierTransform`:
`fourierTransform f χ = ∑ u : Mˣ, χ⁻¹ u • f u`. -/
@[simp, grind =]
theorem fourierTransform_apply (f : M → V) (χ : MulChar M R) :
    fourierTransform f χ = ∑ u : Mˣ, χ⁻¹ (u : M) • f (u : M) := by rfl

/-- The multiplicative Fourier transform of the zero function vanishes identically. -/
@[simp]
theorem fourierTransform_zero :
    fourierTransform (0 : M → V) = (0 : MulChar M R → V) := by ext; simp [fourierTransform_apply]

/-- Additivity $\widehat{f + g}(\chi) = \widehat{f}(\chi) + \widehat{g}(\chi)$ of
`MulChar.fourierTransform`. -/
theorem fourierTransform_add (f g : M → V) (χ : MulChar M R) :
    fourierTransform (f + g) χ = fourierTransform f χ + fourierTransform g χ := by
  simp [fourierTransform_apply, smul_add, Finset.sum_add_distrib]

/-- $R$-linearity $\widehat{c \cdot f}(\chi) = c \cdot \widehat{f}(\chi)$ of
`MulChar.fourierTransform`. -/
theorem fourierTransform_smul (c : R) (f : M → V) (χ : MulChar M R) :
    fourierTransform (c • f) χ = c • fourierTransform f χ := by
  simp only [fourierTransform_apply, Pi.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [smul_smul, smul_smul, mul_comm]

end ModuleTransform

/-- Multiplicative unit convolution $(f \ast_\times g)(a)$ of $f, g : M \to R$, equal to
$\sum_{u \in M^\times} f(u)\,g(u^{-1} a)$ when $a \in M^\times$ and $0$ when $a \notin M^\times$. -/
noncomputable def unitConv (f g : M → R) (a : M) : R := by
  classical
  exact if ha : IsUnit a then ∑ u : Mˣ, f (u : M) * g (↑(u⁻¹ * ha.unit) : M) else 0

/-- Defining `dite` formula for `MulChar.unitConv` given decidability of `IsUnit`. -/
theorem unitConv_def [DecidablePred (IsUnit : M → Prop)] (f g : M → R) (a : M) :
    unitConv f g a =
      if ha : IsUnit a then ∑ u : Mˣ, f (u : M) * g (↑(u⁻¹ * ha.unit) : M) else 0 := by
  dsimp only [unitConv]; congr

/-- `MulChar.unitConv` vanishes at every non-unit $a \notin M^\times$. -/
theorem unitConv_of_not_isUnit (f g : M → R) {a : M} (ha : ¬ IsUnit a) :
    unitConv f g a = 0 := by
  classical rw [unitConv_def, dite_eq_right ha]

/-- Evaluation of `MulChar.unitConv` at a unit `w : Mˣ`:
`unitConv f g w = ∑ u : Mˣ, f u * g (u⁻¹ * w)`. -/
@[simp, grind =]
theorem unitConv_unit (f g : M → R) (w : Mˣ) :
    unitConv f g (w : M) = ∑ u : Mˣ, f (u : M) * g (↑(u⁻¹ * w) : M) := by
  classical rw [unitConv_def, dite_eq_left w.isUnit, show w.isUnit.unit = w from Units.ext rfl]

/-- Commutativity $f \ast_\times g = g \ast_\times f$ of multiplicative unit convolution. -/
theorem unitConv_comm (f g : M → R) (a : M) :
    unitConv f g a = unitConv g f a := by
  by_cases ha : IsUnit a
  · obtain ⟨w, rfl⟩ := ha
    rw [unitConv_unit, unitConv_unit]
    refine Fintype.sum_equiv ((Equiv.inv Mˣ).trans (Equiv.mulRight w)) _ _ fun u ↦ ?_
    change f (u : M) * g (↑(u⁻¹ * w) : M) = g (↑(u⁻¹ * w) : M) * f (↑((u⁻¹ * w)⁻¹ * w) : M)
    rw [show (u⁻¹ * w)⁻¹ * w = u by simp [mul_inv_rev, mul_assoc], mul_comm]
  · rw [unitConv_of_not_isUnit f g ha, unitConv_of_not_isUnit g f ha]

/-- Associativity $(f \ast_\times g) \ast_\times h = f \ast_\times (g \ast_\times h)$ of
multiplicative unit convolution. -/
theorem unitConv_assoc (f g h : M → R) (a : M) :
    unitConv (unitConv f g) h a = unitConv f (unitConv g h) a := by
  by_cases ha : IsUnit a
  · obtain ⟨w, rfl⟩ := ha
    simp_rw [unitConv_unit, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    refine Fintype.sum_equiv (Equiv.mulLeft v⁻¹) _ _ fun s ↦ ?_
    change f (v : M) * (g (↑(v⁻¹ * s) : M) * h (↑(s⁻¹ * w) : M)) =
      f (v : M) * (g (↑(v⁻¹ * s) : M) * h (↑((v⁻¹ * s)⁻¹ * (v⁻¹ * w)) : M))
    rw [show s⁻¹ * w = (v⁻¹ * s)⁻¹ * (v⁻¹ * w) by simp [mul_inv_rev, mul_assoc]]
  · rw [unitConv_of_not_isUnit _ _ ha, unitConv_of_not_isUnit _ _ ha]

/-- **Multiplicative unit convolution theorem**: over *any* commutative ring `R` (without domain or
root-of-unity hypotheses), $\widehat{f \ast_\times g}(\chi) = \widehat{f}(\chi)\,\widehat{g}(\chi)$
for all $f, g : M \to R$ and $\chi \in \mathrm{MulChar}(M, R)$. -/
theorem fourierTransform_unitConv (f g : M → R) (χ : MulChar M R) :
    fourierTransform (unitConv f g) χ = fourierTransform f χ * fourierTransform g χ := by
  calc fourierTransform (unitConv f g) χ
      = ∑ w : Mˣ, χ⁻¹ (w : M) * ∑ u : Mˣ, f (u : M) * g (↑(u⁻¹ * w) : M) := by
        simp [fourierTransform_apply, unitConv_unit, smul_eq_mul]
    _ = ∑ u : Mˣ, ∑ w : Mˣ, χ⁻¹ (w : M) * (f (u : M) * g (↑(u⁻¹ * w) : M)) := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
    _ = ∑ u : Mˣ, ∑ v : Mˣ, (χ⁻¹ (u : M) * f (u : M)) * (χ⁻¹ (v : M) * g (v : M)) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        refine Fintype.sum_equiv (Equiv.mulLeft u⁻¹) _ _ fun w ↦ ?_
        have hw2 : w = u * (u⁻¹ * w) := by simp
        change χ⁻¹ (w : M) * (f (u : M) * g (↑(u⁻¹ * w) : M)) =
          χ⁻¹ (u : M) * f (u : M) * (χ⁻¹ (↑(u⁻¹ * w) : M) * g (↑(u⁻¹ * w) : M))
        conv_lhs => rw [hw2, Units.val_mul, map_mul]
        rw [show u⁻¹ * (u * (u⁻¹ * w)) = u⁻¹ * w by simp]
        ring
    _ = fourierTransform f χ * fourierTransform g χ := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, fourierTransform_apply, smul_eq_mul]

/-- At any non-unit $a \notin M^\times$, $\sum_\chi \chi(a) \cdot \widehat{f}(\chi) = 0$. -/
theorem finsum_smul_fourierTransform_of_not_isUnit {V : Type*} [AddCommMonoid V] [Module R V]
    (f : M → V) {a : M} (ha : ¬ IsUnit a) :
    ∑ᶠ χ : MulChar M R, χ a • fourierTransform f χ = 0 := by
  simp_rw [map_nonunit _ ha, zero_smul, finsum_zero]

/-- `Finset.univ` form of `MulChar.finsum_smul_fourierTransform_of_not_isUnit`. -/
theorem sum_smul_fourierTransform_of_not_isUnit [Fintype (MulChar M R)] {V : Type*}
    [AddCommMonoid V] [Module R V] (f : M → V) {a : M} (ha : ¬ IsUnit a) :
    ∑ χ : MulChar M R, χ a • fourierTransform f χ = 0 :=
  (finsum_eq_sum_of_fintype _).symm.trans (finsum_smul_fourierTransform_of_not_isUnit f ha)

end FourierDefs

section FourierInversion
variable {M R V : Type*} [CommMonoid M] [Fintype Mˣ] [CommRing R] [IsDomain R]
  [HasEnoughRootsOfUnity R (Monoid.exponent Mˣ)] [AddCommMonoid V] [Module R V]

/-- **Module-valued multiplicative Fourier inversion at a unit** (`finsum` form): for every
$w \in M^\times$, $\sum_\chi \chi(w) \cdot \widehat{f}(\chi) = |M^\times| \cdot f(w)$. -/
theorem finsum_smul_fourierTransform_unit (f : M → V) (w : Mˣ) :
    ∑ᶠ χ : MulChar M R, χ (w : M) • fourierTransform f χ = (Nat.card Mˣ : R) • f (w : M) := by
  classical
  let _ : Fintype (MulChar M R) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  simp_rw [fourierTransform_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, sum_mul_inv_apply_unit]
  have heq (u : Mˣ) : ((w : M) = (u : M)) ↔ u = w := ⟨fun h ↦ Units.ext h.symm, fun h ↦ by rw [h]⟩
  simp_rw [heq, ite_smul, zero_smul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Module-valued multiplicative Fourier inversion** when $a \in M$ is a unit (`finsum` form). -/
theorem finsum_smul_fourierTransform_of_isUnit (f : M → V) {a : M} (ha : IsUnit a) :
    ∑ᶠ χ : MulChar M R, χ a • fourierTransform f χ = (Nat.card Mˣ : R) • f a := by
  obtain ⟨w, rfl⟩ := ha; exact finsum_smul_fourierTransform_unit f w

/-- **Module-valued multiplicative Fourier inversion** across all $a \in M$ (`finsum` form):
recovers $|M^\times| \cdot f(a)$ on $M^\times$ and $0$ off $M^\times$. -/
theorem finsum_smul_fourierTransform (f : M → V) (a : M) [Decidable (IsUnit a)] :
    ∑ᶠ χ : MulChar M R, χ a • fourierTransform f χ =
      if IsUnit a then (Nat.card Mˣ : R) • f a else 0 := by
  split_ifs with ha
  exacts [finsum_smul_fourierTransform_of_isUnit f ha,
    finsum_smul_fourierTransform_of_not_isUnit f ha]

/-- `Finset.univ` form of `MulChar.finsum_smul_fourierTransform_unit`. -/
theorem sum_smul_fourierTransform_unit [Fintype (MulChar M R)] (f : M → V) (w : Mˣ) :
    ∑ χ : MulChar M R, χ (w : M) • fourierTransform f χ = (Nat.card Mˣ : R) • f (w : M) :=
  (finsum_eq_sum_of_fintype _).symm.trans (finsum_smul_fourierTransform_unit f w)

/-- `Finset.univ` form of `MulChar.finsum_smul_fourierTransform_of_isUnit`. -/
theorem sum_smul_fourierTransform_of_isUnit [Fintype (MulChar M R)] (f : M → V) {a : M}
    (ha : IsUnit a) :
    ∑ χ : MulChar M R, χ a • fourierTransform f χ = (Nat.card Mˣ : R) • f a :=
  (finsum_eq_sum_of_fintype _).symm.trans (finsum_smul_fourierTransform_of_isUnit f ha)

/-- Exact normalized Fourier reconstruction on `Mˣ` when `(|Mˣ| : R)` is invertible in `R`. -/
theorem eq_inv_card_units_smul_fourierTransform (f : M → V) (hcard : IsUnit (Nat.card Mˣ : R))
    (w : Mˣ) :
    f (w : M) = (↑hcard.unit⁻¹ : R) • ∑ᶠ χ : MulChar M R, χ (w : M) • fourierTransform f χ := by
  rw [finsum_smul_fourierTransform_unit, smul_smul]
  have hmul : (↑hcard.unit⁻¹ : R) * (Nat.card Mˣ : R) = 1 := by
    conv_lhs => rhs; rw [← hcard.unit_spec]
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [hmul, one_smul]

end FourierInversion

section ParsevalPlancherel
variable {M : Type*} [CommMonoid M] [Fintype Mˣ]

/-- **Sesquilinear Parseval identity** for the complex multiplicative Fourier transform (`finsum`
form, requiring zero `Fintype (MulChar M ℂ)` binder):
$\sum_{\chi \in \mathcal{X}(M, \mathbb{C})} \widehat{f}(\chi)\,\overline{\widehat{g}(\chi)} =
|M^\times| \sum_{u \in M^\times} f(u)\,\overline{g(u)}$. -/
theorem finsum_fourierTransform_mul_conj (f g : M → ℂ) :
    ∑ᶠ χ : MulChar M ℂ, fourierTransform f χ * starRingEnd ℂ (fourierTransform g χ) =
      (Fintype.card Mˣ : ℂ) * ∑ u : Mˣ, f (u : M) * starRingEnd ℂ (g (u : M)) := by
  classical
  let _ : NeZero (Monoid.exponent Mˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent Mˣ) := hasEnoughRootsOfUnity_complex _
  let _ : Fintype (MulChar M ℂ) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  have hterm (χ : MulChar M ℂ) :
      fourierTransform f χ * starRingEnd ℂ (fourierTransform g χ) =
        ∑ u : Mˣ, ∑ v : Mˣ, (f (u : M) * starRingEnd ℂ (g (v : M))) *
          (χ (v : M) * χ⁻¹ (u : M)) := by
    rw [fourierTransform_apply, fourierTransform_apply, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [smul_eq_mul, map_mul]
    have hv : (starRingEnd ℂ) (χ⁻¹ (v : M)) = χ (v : M) := star_inv_apply_complex χ (v : M)
    rw [hv]
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext u; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_mul_inv_apply_unit]
  have heq (u v : Mˣ) : ((v : M) = (u : M)) ↔ v = u := ⟨fun h ↦ Units.ext h, fun h ↦ by rw [h]⟩
  simp_rw [heq, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Nat.card_eq_fintype_card]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- `Finset.univ` form of `MulChar.finsum_fourierTransform_mul_conj`. -/
theorem sum_fourierTransform_mul_conj [Fintype (MulChar M ℂ)] (f g : M → ℂ) :
    ∑ χ : MulChar M ℂ, fourierTransform f χ * starRingEnd ℂ (fourierTransform g χ) =
      (Fintype.card Mˣ : ℂ) * ∑ u : Mˣ, f (u : M) * starRingEnd ℂ (g (u : M)) :=
  (finsum_eq_sum_of_fintype _).symm.trans (finsum_fourierTransform_mul_conj f g)

/-- **Plancherel $L^2$ norm identity** for the complex multiplicative Fourier transform (`finsum`
form): $\sum_\chi \|\widehat{f}(\chi)\|^2 = |M^\times| \sum_{u \in M^\times} \|f(u)\|^2$. -/
theorem finsum_norm_fourierTransform_sq (f : M → ℂ) :
    ∑ᶠ χ : MulChar M ℂ, ‖fourierTransform f χ‖ ^ 2 =
      (Fintype.card Mˣ : ℝ) * ∑ u : Mˣ, ‖f (u : M)‖ ^ 2 := by
  let _ : Fintype (MulChar M ℂ) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  have hcast := sum_fourierTransform_mul_conj f f
  simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at hcast
  norm_cast at hcast

/-- `Finset.univ` form of `MulChar.finsum_norm_fourierTransform_sq`. -/
theorem sum_norm_fourierTransform_sq [Fintype (MulChar M ℂ)] (f : M → ℂ) :
    ∑ χ : MulChar M ℂ, ‖fourierTransform f χ‖ ^ 2 =
      (Fintype.card Mˣ : ℝ) * ∑ u : Mˣ, ‖f (u : M)‖ ^ 2 :=
  (finsum_eq_sum_of_fintype _).symm.trans (finsum_norm_fourierTransform_sq f)

end ParsevalPlancherel

/-! ### 3. Subgroup annihilators, power-torsion duality, and finite-field root counts -/

section AnnihilatorBasic
variable {M : Type*} [CommMonoid M]

/-- The character annihilator subgroup $H^\perp \le \mathrm{MulChar}(M, R)$ of a unit subgroup
$H \le M^\times$, consisting of all characters $\chi : M \to R$ satisfying $\chi(u) = 1$ for every
$u \in H$. -/
noncomputable def annihilatorSubgroup (R : Type*) [CommRing R] (H : Subgroup Mˣ) :
    Subgroup (MulChar M R) where
  carrier := {χ | ∀ u ∈ H, χ (u : M) = 1}
  one_mem' u _ := one_apply_coe u
  mul_mem' hχ hψ u hu := by rw [mul_apply, hχ u hu, hψ u hu, mul_one]
  inv_mem' hχ u hu := by rw [inv_apply_unit, hχ u⁻¹ (H.inv_mem hu)]

/-- Membership characterization for `MulChar.annihilatorSubgroup R H`:
`χ ∈ annihilatorSubgroup R H ↔ ∀ u ∈ H, χ u = 1`. -/
@[simp, grind =]
theorem mem_annihilatorSubgroup_iff {R : Type*} [CommRing R] {H : Subgroup Mˣ}
    {χ : MulChar M R} :
    χ ∈ annihilatorSubgroup R H ↔ ∀ u ∈ H, χ (u : M) = 1 := Iff.rfl

private theorem map_annihilatorSubgroup_eq_ker (R : Type*) [CommRing R] (H : Subgroup Mˣ) :
    (annihilatorSubgroup R H).map (mulEquivToUnitHom (R := M) (R' := R)).toMonoidHom =
      (MonoidHom.domRestrictHom H Rˣ).ker := by
  ext φ
  simp only [Subgroup.mem_map, mem_annihilatorSubgroup_iff, MonoidHom.mem_ker,
    MonoidHom.domRestrictHom_apply, MonoidHom.domRestrict_eq_one_iff]
  refine ⟨?_, fun h ↦ ⟨mulEquivToUnitHom.symm φ, ?_, by simp⟩⟩
  · rintro ⟨χ, hχ, rfl⟩ u hu
    exact Units.ext (hχ u hu)
  · intro u hu
    simpa [← Units.val_eq_one] using h u hu

/-- Canonical group isomorphism $H^\perp \simeq^* \mathrm{MulChar}(M^\times / H, R)$ identifying
multiplicative characters of $M$ trivial on $H \le M^\times$ with multiplicative characters of the
quotient group $M^\times / H$. -/
noncomputable def annihilatorMulEquiv (R : Type*) [CommRing R] (H : Subgroup Mˣ) :
    annihilatorSubgroup R H ≃* MulChar (Mˣ ⧸ H) R :=
  ((mulEquivToUnitHom (R := M) (R' := R)).subgroupMap (annihilatorSubgroup R H)).trans <|
    (MulEquiv.subgroupCongr (map_annihilatorSubgroup_eq_ker R H)).trans <|
      (MonoidHom.domRestrictHomKerEquiv Rˣ H).trans <|
        (toUnits (G := Mˣ ⧸ H)).monoidHomCongrLeft.trans
          (mulEquivToUnitHom (R := Mˣ ⧸ H) (R' := R)).symm

/-- Pointwise evaluation of `MulChar.annihilatorMulEquiv R H χ` on a coset `QuotientGroup.mk u`
recovers `χ.1 u`. -/
@[simp, grind =]
theorem annihilatorMulEquiv_apply_mk {R : Type*} [CommRing R] (H : Subgroup Mˣ)
    (χ : annihilatorSubgroup R H) (u : Mˣ) :
    annihilatorMulEquiv R H χ (QuotientGroup.mk u) = χ.val (u : M) := by
  let qu : (Mˣ ⧸ H)ˣ := toUnits (QuotientGroup.mk (s := H) u)
  have hmk : QuotientGroup.mk (s := H) u = (qu : Mˣ ⧸ H) := rfl
  rw [hmk]
  change ((mulEquivToUnitHom (R := Mˣ ⧸ H) (R' := R)).symm _) (qu : Mˣ ⧸ H) = _
  rw [mulEquivToUnitHom_symm_apply, equivToUnitHom_symm_coe]
  rfl

/-- Pointwise evaluation of `(MulChar.annihilatorMulEquiv R H).symm ψ` on a unit `u : Mˣ` recovers
`ψ (QuotientGroup.mk u)`. -/
@[simp, grind =]
theorem coe_annihilatorMulEquiv_symm_apply_unit {R : Type*} [CommRing R] (H : Subgroup Mˣ)
    (ψ : MulChar (Mˣ ⧸ H) R) (u : Mˣ) :
    ((annihilatorMulEquiv R H).symm ψ : MulChar M R) (u : M) = ψ (QuotientGroup.mk u) := by
  change ((mulEquivToUnitHom (R := M) (R' := R)).symm _) ↑u = _
  rw [mulEquivToUnitHom_symm_apply, equivToUnitHom_symm_coe]
  rfl

/-- Explicit `Finset` carrier for $H^\perp \le \mathrm{MulChar}(M, R)$ over an integral domain `R`
when `Mˣ` is finite, avoiding any global `Fintype (MulChar M R)`. -/
noncomputable def annihilatorFinset (R : Type*) [CommRing R] [IsDomain R] [Finite Mˣ]
    (H : Subgroup Mˣ) : Finset (MulChar M R) :=
  (Set.toFinite (annihilatorSubgroup R H : Set (MulChar M R))).toFinset

/-- Defining `Set.Finite.toFinset` presentation of `MulChar.annihilatorFinset`. -/
theorem annihilatorFinset_def (R : Type*) [CommRing R] [IsDomain R] [Finite Mˣ]
    (H : Subgroup Mˣ) :
    annihilatorFinset R H =
      (Set.toFinite (annihilatorSubgroup R H : Set (MulChar M R))).toFinset := by rfl

/-- Membership characterization for `MulChar.annihilatorFinset R H`:
`χ ∈ annihilatorFinset R H ↔ ∀ u ∈ H, χ u = 1`. -/
@[simp, grind =]
theorem mem_annihilatorFinset {R : Type*} [CommRing R] [IsDomain R] [Finite Mˣ]
    {H : Subgroup Mˣ} {χ : MulChar M R} :
    χ ∈ annihilatorFinset R H ↔ ∀ u ∈ H, χ (u : M) = 1 := by simp [annihilatorFinset]

/-- At any non-unit $a \notin M^\times$, $\sum_{\chi \in H^\perp} \chi(a) = 0$. -/
theorem sum_annihilatorFinset_of_not_isUnit {R : Type*} [CommRing R] [IsDomain R] [Finite Mˣ]
    (H : Subgroup Mˣ) {a : M} (ha : ¬ IsUnit a) :
    ∑ χ ∈ annihilatorFinset R H, χ a = 0 :=
  Finset.sum_eq_zero fun χ _ ↦ χ.map_nonunit ha

end AnnihilatorBasic

section AnnihilatorCard
variable {M R : Type*} [CommMonoid M] [Finite Mˣ] [CommRing R]
  [HasEnoughRootsOfUnity R (Monoid.exponent Mˣ)]

/-- When `R` has enough roots of unity of order `Monoid.exponent Mˣ`, the annihilator subgroup
`annihilatorSubgroup R H` has cardinality `H.index` ($[M^\times : H]$). -/
theorem natCard_annihilatorSubgroup (H : Subgroup Mˣ) :
    Nat.card (annihilatorSubgroup R H) = H.index := by
  have hdvd : Monoid.exponent ((Mˣ ⧸ H)ˣ) ∣ Monoid.exponent Mˣ := by
    rw [Monoid.exponent_eq_of_mulEquiv (toUnits (G := Mˣ ⧸ H)).symm]
    exact Group.exponent_quotient_dvd H
  let _ : HasEnoughRootsOfUnity R (Monoid.exponent ((Mˣ ⧸ H)ˣ)) :=
    HasEnoughRootsOfUnity.of_dvd R hdvd
  rw [Nat.card_congr (annihilatorMulEquiv R H).toEquiv, natCard_eq_natCard_units,
    Nat.card_congr (toUnits (G := Mˣ ⧸ H)).symm.toEquiv, ← Subgroup.index_eq_card]

end AnnihilatorCard

section AnnihilatorOrthogonality
variable {M R : Type*} [CommMonoid M] [Finite Mˣ] [CommRing R] [IsDomain R]
  [HasEnoughRootsOfUnity R (Monoid.exponent Mˣ)]

/-- Cardinality of `MulChar.annihilatorFinset`: $|H^\perp| = [M^\times : H]$. -/
theorem card_annihilatorFinset (H : Subgroup Mˣ) :
    (annihilatorFinset R H).card = H.index := by
  let _ : Fintype (annihilatorSubgroup R H) := Fintype.ofFinite _
  rw [← natCard_annihilatorSubgroup (R := R) H, Nat.card_eq_fintype_card, ← Finset.card_univ]
  refine Finset.card_bij (fun χ hχ ↦ ⟨χ, mem_annihilatorFinset.mp hχ⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun χ _ ↦ ⟨χ.val, mem_annihilatorFinset.mpr χ.property, rfl⟩)

/-- **Subgroup annihilator coset indicator on units**: for $u \in M^\times$,
$\sum_{\chi \in H^\perp} \chi(u)$ equals $[M^\times : H] \cdot 1_R$ if $u \in H$ and $0$ if
$u \notin H$. -/
theorem sum_annihilatorFinset_unit (H : Subgroup Mˣ) (u : Mˣ) [Decidable (u ∈ H)] :
    ∑ χ ∈ annihilatorFinset R H, χ (u : M) = if u ∈ H then (H.index : R) else 0 := by
  classical
  have hdvd : Monoid.exponent ((Mˣ ⧸ H)ˣ) ∣ Monoid.exponent Mˣ := by
    rw [Monoid.exponent_eq_of_mulEquiv (toUnits (G := Mˣ ⧸ H)).symm]
    exact Group.exponent_quotient_dvd H
  let _ : HasEnoughRootsOfUnity R (Monoid.exponent ((Mˣ ⧸ H)ˣ)) :=
    HasEnoughRootsOfUnity.of_dvd R hdvd
  let _ : Fintype (MulChar (Mˣ ⧸ H) R) := Fintype.ofFinite _
  let _ : Fintype (annihilatorSubgroup R H) := Fintype.ofFinite _
  have hrew : ∑ χ ∈ annihilatorFinset R H, χ (u : M) =
      ∑ χ : annihilatorSubgroup R H, χ.val (u : M) := by
    refine Finset.sum_bij (fun χ hχ ↦ ⟨χ, mem_annihilatorFinset.mp hχ⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun χ _ ↦ ⟨χ.val, mem_annihilatorFinset.mpr χ.property, rfl⟩) (fun _ _ ↦ rfl)
  have hquot : ∑ χ : annihilatorSubgroup R H, χ.val (u : M) =
      ∑ ψ : MulChar (Mˣ ⧸ H) R, ψ (QuotientGroup.mk u) :=
    Fintype.sum_equiv (annihilatorMulEquiv R H).toEquiv _ _ fun χ ↦
      (annihilatorMulEquiv_apply_mk H χ u).symm
  rw [hrew, hquot, sum_apply_eq_ite]
  have hcard : Nat.card (Mˣ ⧸ H)ˣ = H.index := by
    rw [Nat.card_congr (toUnits (G := Mˣ ⧸ H)).symm.toEquiv, ← Subgroup.index_eq_card]
  rw [hcard]
  by_cases hu : u ∈ H
  · rw [ite_eq_left ((QuotientGroup.eq_one_iff u).mpr hu), ite_eq_left hu]
  · rw [ite_eq_right (mt (QuotientGroup.eq_one_iff u).mp hu), ite_eq_right hu]

/-- **Subgroup annihilator indicator across `M`**: for every $a \in M$,
$\sum_{\chi \in H^\perp} \chi(a)$ equals $[M^\times : H] \cdot 1_R$ if $a$ is the underlying element
of some unit in $H$, and $0$ otherwise. -/
theorem sum_annihilatorFinset (H : Subgroup Mˣ) (a : M) [Decidable (∃ u ∈ H, (u : M) = a)] :
    ∑ χ ∈ annihilatorFinset R H, χ a =
      if (∃ u ∈ H, (u : M) = a) then (H.index : R) else 0 := by
  classical
  by_cases ha : IsUnit a
  · obtain ⟨v, rfl⟩ := ha
    have heqv : (∃ u ∈ H, (u : M) = (v : M)) ↔ v ∈ H :=
      ⟨fun ⟨u, hu, huv⟩ ↦ Units.ext huv ▸ hu, fun hv ↦ ⟨v, hv, rfl⟩⟩
    rw [sum_annihilatorFinset_unit H v]
    by_cases hv : v ∈ H
    · rw [ite_eq_left hv, ite_eq_left (heqv.mpr hv)]
    · rw [ite_eq_right hv, ite_eq_right (mt heqv.mp hv)]
  · have hno : ¬ ∃ u ∈ H, (u : M) = a := fun ⟨u, _, hu⟩ ↦ ha (hu ▸ u.isUnit)
    rw [ite_eq_right hno, sum_annihilatorFinset_of_not_isUnit H ha]

end AnnihilatorOrthogonality

section TorsionDuality
variable {M R : Type*} [CommMonoid M] [CommRing R]

variable (M R) in
/-- The $n$-torsion character subgroup $\mathcal{X}(M, R)[n] = \{\chi \mid \chi^n = 1\}$ inside
`MulChar M R`, defined as `(powMonoidHom n).ker`. -/
noncomputable def torsionSubgroup (n : ℕ) : Subgroup (MulChar M R) :=
  (powMonoidHom n).ker

/-- Defining equality for `MulChar.torsionSubgroup`. -/
theorem torsionSubgroup_def (n : ℕ) : torsionSubgroup M R n = (powMonoidHom n).ker := by rfl

/-- Membership characterization for `MulChar.torsionSubgroup M R n`:
`χ ∈ torsionSubgroup M R n ↔ χ ^ n = 1`. -/
@[simp, grind =]
theorem mem_torsionSubgroup_iff {n : ℕ} {χ : MulChar M R} :
    χ ∈ torsionSubgroup M R n ↔ χ ^ n = 1 := by simp [torsionSubgroup]

/-- **Power-subgroup annihilator duality**: the character annihilator of the $n$-th power unit
subgroup $P_n = \{u^n \mid u \in M^\times\} \le M^\times$ equals the $n$-torsion character subgroup
$\mathcal{X}(M, R)[n]$. -/
theorem annihilatorSubgroup_pow_range (n : ℕ) :
    annihilatorSubgroup R (powMonoidHom n : Mˣ →* Mˣ).range = torsionSubgroup M R n := by
  ext χ
  simp only [mem_annihilatorSubgroup_iff, MonoidHom.mem_range, powMonoidHom_apply,
    forall_exists_index, forall_apply_eq_imp_iff, mem_torsionSubgroup_iff, MulChar.ext_iff,
    one_apply_coe]
  refine ⟨fun h u ↦ ?_, fun h u ↦ ?_⟩
  · rw [pow_apply_coe, ← map_pow, ← Units.val_pow_eq_pow_val, h u]
  · rw [Units.val_pow_eq_pow_val, map_pow, ← pow_apply_coe, h u]

variable (M R) in
/-- Explicit `Finset` carrier for the $n$-torsion characters $\mathcal{X}(M, R)[n]$ when `Mˣ` is
finite and `R` is an integral domain. -/
noncomputable def torsionFinset [Finite Mˣ] [IsDomain R] (n : ℕ) : Finset (MulChar M R) :=
  (Set.toFinite (torsionSubgroup M R n : Set (MulChar M R))).toFinset

/-- Defining `Set.Finite.toFinset` presentation of `MulChar.torsionFinset`. -/
theorem torsionFinset_def [Finite Mˣ] [IsDomain R] (n : ℕ) :
    torsionFinset M R n =
      (Set.toFinite (torsionSubgroup M R n : Set (MulChar M R))).toFinset := by rfl

/-- Membership characterization for `MulChar.torsionFinset M R n`:
`χ ∈ torsionFinset M R n ↔ χ ^ n = 1`. -/
@[simp, grind =]
theorem mem_torsionFinset [Finite Mˣ] [IsDomain R] {n : ℕ} {χ : MulChar M R} :
    χ ∈ torsionFinset M R n ↔ χ ^ n = 1 := by simp [torsionFinset]

variable (M R) in
/-- Explicit `Finset` of nontrivial $n$-torsion characters $\mathcal{X}(M, R)[n] \setminus \{1\}$,
usable without a `DecidableEq (MulChar M R)` binder. -/
noncomputable def nontrivialTorsionFinset [Finite Mˣ] [IsDomain R] (n : ℕ) : Finset (MulChar M R) :=
  (Set.toFinite {χ : MulChar M R | χ ^ n = 1 ∧ χ ≠ 1}).toFinset

/-- Defining `Set.Finite.toFinset` presentation of `MulChar.nontrivialTorsionFinset`. -/
theorem nontrivialTorsionFinset_def [Finite Mˣ] [IsDomain R] (n : ℕ) :
    nontrivialTorsionFinset M R n =
      (Set.toFinite {χ : MulChar M R | χ ^ n = 1 ∧ χ ≠ 1}).toFinset := by rfl

/-- Membership characterization for `MulChar.nontrivialTorsionFinset M R n`:
`χ ∈ nontrivialTorsionFinset M R n ↔ χ ^ n = 1 ∧ χ ≠ 1`. -/
@[simp, grind =]
theorem mem_nontrivialTorsionFinset [Finite Mˣ] [IsDomain R] {n : ℕ} {χ : MulChar M R} :
    χ ∈ nontrivialTorsionFinset M R n ↔ χ ^ n = 1 ∧ χ ≠ 1 := by simp [nontrivialTorsionFinset]

/-- When `DecidableEq (MulChar M R)` is available, `nontrivialTorsionFinset M R n` coincides with
`(torsionFinset M R n).erase 1`. -/
theorem nontrivialTorsionFinset_eq_erase [Finite Mˣ] [IsDomain R] [DecidableEq (MulChar M R)]
    (n : ℕ) :
    nontrivialTorsionFinset M R n = (torsionFinset M R n).erase 1 := by ext; simp [and_comm]

/-- `Finset`-level equality between the annihilator of `(powMonoidHom n).range` and
`MulChar.torsionFinset`. -/
theorem annihilatorFinset_pow_range [Finite Mˣ] [IsDomain R] (n : ℕ) :
    annihilatorFinset R (powMonoidHom n : Mˣ →* Mˣ).range = torsionFinset M R n := by
  ext χ
  rw [mem_annihilatorFinset, ← mem_annihilatorSubgroup_iff, annihilatorSubgroup_pow_range,
    mem_torsionSubgroup_iff, mem_torsionFinset]

/-- At any non-unit $a \notin M^\times$, $\sum_{\chi \in \mathcal{X}(M, R)[n]} \chi(a) = 0$. -/
theorem sum_torsionFinset_of_not_isUnit [Finite Mˣ] [IsDomain R] (n : ℕ) {a : M}
    (ha : ¬ IsUnit a) :
    ∑ χ ∈ torsionFinset M R n, χ a = 0 :=
  Finset.sum_eq_zero fun χ _ ↦ χ.map_nonunit ha

end TorsionDuality

section TorsionCard
variable {M R : Type*} [CommMonoid M] [Finite Mˣ] [CommRing R]
  [HasEnoughRootsOfUnity R (Monoid.exponent Mˣ)]

/-- When `R` has enough roots of unity of order `Monoid.exponent Mˣ`, the $n$-torsion character
subgroup has cardinality `[Mˣ : P_n]`. -/
theorem natCard_torsionSubgroup (n : ℕ) :
    Nat.card (torsionSubgroup M R n) = (powMonoidHom n : Mˣ →* Mˣ).range.index := by
  rw [← annihilatorSubgroup_pow_range (M := M) (R := R) n, natCard_annihilatorSubgroup]

end TorsionCard

section TorsionIndicator
variable {M R : Type*} [CommMonoid M] [Finite Mˣ] [CommRing R] [IsDomain R]
  [HasEnoughRootsOfUnity R (Monoid.exponent Mˣ)]

/-- Cardinality of `MulChar.torsionFinset`: $|\mathcal{X}(M, R)[n]| = [M^\times : P_n]$. -/
theorem card_torsionFinset (n : ℕ) :
    (torsionFinset M R n).card = (powMonoidHom n : Mˣ →* Mˣ).range.index := by
  rw [← annihilatorFinset_pow_range, card_annihilatorFinset]

/-- **$n$-th power unit indicator on `Mˣ`**: for $v \in M^\times$,
$\sum_{\chi \in \mathcal{X}(M, R)[n]} \chi(v)$ equals $|\mathcal{X}(M, R)[n]| \cdot 1_R$ if $v$ is
an $n$-th power in $M^\times$, and $0$ otherwise. -/
theorem sum_torsionFinset_unit (n : ℕ) (v : Mˣ) [Decidable (∃ u : Mˣ, u ^ n = v)] :
    ∑ χ ∈ torsionFinset M R n, χ (v : M) =
      if (∃ u : Mˣ, u ^ n = v) then ((torsionFinset M R n).card : R) else 0 := by
  classical
  rw [card_torsionFinset, ← annihilatorFinset_pow_range, sum_annihilatorFinset_unit]
  have hmem : v ∈ (powMonoidHom n : Mˣ →* Mˣ).range ↔ ∃ u : Mˣ, u ^ n = v := Iff.rfl
  by_cases h : ∃ u : Mˣ, u ^ n = v
  · rw [ite_eq_left (hmem.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hmem.mp h), ite_eq_right h]

/-- **$n$-th power unit indicator across `M`**: for every $a \in M$ and $n \in \mathbb{N}$,
$\sum_{\chi \in \mathcal{X}(M, R)[n]} \chi(a)$ equals $|\mathcal{X}(M, R)[n]| \cdot 1_R$ if
$a = u^n$ for some unit $u \in M^\times$, and $0$ otherwise. -/
theorem sum_torsionFinset (n : ℕ) (a : M) [Decidable (∃ u : Mˣ, ((u ^ n : Mˣ) : M) = a)] :
    ∑ χ ∈ torsionFinset M R n, χ a =
      if (∃ u : Mˣ, ((u ^ n : Mˣ) : M) = a) then ((torsionFinset M R n).card : R) else 0 := by
  classical
  rw [card_torsionFinset, ← annihilatorFinset_pow_range, sum_annihilatorFinset]
  have heqv : (∃ v ∈ (powMonoidHom n : Mˣ →* Mˣ).range, (v : M) = a) ↔
      ∃ u : Mˣ, ((u ^ n : Mˣ) : M) = a := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with ⟨_, ⟨u, rfl⟩, ha'⟩; exact ⟨u, ha'⟩
    · rcases h with ⟨u, ha'⟩; exact ⟨u ^ n, ⟨u, rfl⟩, ha'⟩
  by_cases h : ∃ u : Mˣ, ((u ^ n : Mˣ) : M) = a
  · rw [ite_eq_left (heqv.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt heqv.mp h), ite_eq_right h]

end TorsionIndicator

section FiniteFieldRootCount
variable {F : Type*} [Field F] [Fintype F]

private theorem card_pow_fiber_eq_card_ker [DecidableEq F] {d : ℕ} (hd : 0 < d) {w v : Fˣ}
    (hw : w ^ d = v) :
    (Finset.univ.filter (fun x : F ↦ x ^ d = (v : F))).card =
      Nat.card (powMonoidHom d : Fˣ →* Fˣ).ker := by
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  have hxne (x : Finset.univ.filter (fun x : F ↦ x ^ d = (v : F))) : x.val ≠ 0 := by
    intro hx0
    exact v.ne_zero (by simpa [hx0, zero_pow hd.ne'] using (Finset.mem_filter.mp x.property).2.symm)
  refine Nat.card_congr ⟨fun x ↦ ⟨w⁻¹ * Units.mk0 x.val (hxne x), ?_⟩,
    fun z ↦ ⟨((w * z.val : Fˣ) : F), ?_⟩, fun x ↦ ?_, fun z ↦ ?_⟩
  · rw [MonoidHom.mem_ker, powMonoidHom_apply, mul_pow, inv_pow, hw]
    ext; push_cast; rw [Units.val_mk0,
        (Finset.mem_filter.mp x.property).2, inv_mul_cancel₀ v.ne_zero]
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hwz : (w * z.val : Fˣ) ^ d = v := by
      rw [mul_pow, show (z.val : Fˣ) ^ d = 1 from z.property, mul_one, hw]
    exact (Units.val_pow_eq_pow_val (w * z.val) d).symm.trans (congrArg Units.val hwz)
  · ext; simp
  · ext; simp

/-- Over any finite field $F$ of cardinality $q = |F|$ and any $d \in \mathbb{N}$, the group of
complex $d$-torsion multiplicative characters has cardinality $\gcd(d, q - 1)$. -/
theorem card_torsionFinset_complex (d : ℕ) :
    (torsionFinset F ℂ d).card = Nat.gcd d (Fintype.card F - 1) := by
  classical
  let _ : NeZero (Monoid.exponent Fˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent Fˣ) := hasEnoughRootsOfUnity_complex _
  rw [card_torsionFinset, IsCyclic.index_powMonoidHom_range, Nat.card_eq_fintype_card,
    Fintype.card_units, Nat.gcd_comm]

/-- **Uniform finite-field root-multiplicity identity** (`nontrivialTorsionFinset` form, requiring
no `DecidableEq (MulChar F ℂ)` binder): for every $d \ge 1$ and *every* $u \in F$ (both $u = 0$ and
$u \neq 0$), the solution count $|\{x \in F \mid x^d = u\}|$ equals
$1 + \sum_{\chi \in \mathcal{X}(F, \mathbb{C})[d] \setminus \{1\}} \chi(u)$. -/
theorem card_filter_pow_eq_one_add_sum_nontrivialTorsionFinset [DecidableEq F] {d : ℕ}
    (hd : 0 < d) (u : F) :
    ((Finset.univ.filter (fun x : F ↦ x ^ d = u)).card : ℂ) =
      1 + ∑ χ ∈ nontrivialTorsionFinset F ℂ d, χ u := by
  classical
  let _ : NeZero (Monoid.exponent Fˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent Fˣ) := hasEnoughRootsOfUnity_complex _
  rw [nontrivialTorsionFinset_eq_erase]
  have h1mem : (1 : MulChar F ℂ) ∈ torsionFinset F ℂ d := by rw [mem_torsionFinset, one_pow]
  rcases eq_or_ne u 0 with rfl | hu
  · rw [show Finset.univ.filter (fun x : F ↦ x ^ d = 0) = {0} by ext; simp [pow_eq_zero_iff hd.ne'],
      Finset.card_singleton, Nat.cast_one,
      Finset.sum_eq_zero (fun χ _ ↦ χ.map_zero), add_zero]
  · let v : Fˣ := Units.mk0 u hu
    have hv : (v : F) = u := Units.val_mk0 hu
    have h1u : (1 : MulChar F ℂ) u = 1 := one_apply (isUnit_iff_ne_zero.mpr hu)
    have hsplit : 1 + ∑ χ ∈ (torsionFinset F ℂ d).erase 1, χ u = ∑ χ ∈ torsionFinset F ℂ d, χ u :=
      by rw [← h1u, add_comm, Finset.sum_erase_add _ _ h1mem]
    rw [hsplit, ← hv, sum_torsionFinset_unit d v]
    split_ifs with hmem
    · obtain ⟨w, hw⟩ := hmem
      rw [card_pow_fiber_eq_card_ker hd hw, card_torsionFinset, Subgroup.index_range]
    · have hempty : Finset.univ.filter (fun x : F ↦ x ^ d = (v : F)) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hx
        have hx0 : x ≠ 0 := fun h0 ↦ v.ne_zero (by simpa [h0, zero_pow hd.ne'] using hx.symm)
        exact hmem ⟨Units.mk0 x hx0, Units.ext (by simpa using hx)⟩
      rw [hempty, Finset.card_empty, Nat.cast_zero]

/-- **Uniform finite-field root-multiplicity identity** (`Finset.erase` form on
`Finset.univ.filter`): for every $d \ge 1$ and every $u \in F$ (both $u = 0$ and $u \neq 0$),
$|\{x \in F \mid x^d = u\}| = 1 + \sum_{\chi \in \mathcal{X}(F, \mathbb{C})[d] \setminus \{1\}}
\chi(u)$. -/
theorem card_filter_pow_eq_one_add_sum_torsionFinset_erase [DecidableEq F]
    [DecidableEq (MulChar F ℂ)] {d : ℕ} (hd : 0 < d) (u : F) :
    ((Finset.univ.filter (fun x : F ↦ x ^ d = u)).card : ℂ) =
      1 + ∑ χ ∈ (torsionFinset F ℂ d).erase 1, χ u := by
  rw [← nontrivialTorsionFinset_eq_erase,
    card_filter_pow_eq_one_add_sum_nontrivialTorsionFinset hd u]

/-- **Uniform finite-field root-multiplicity identity** (`Set.toFinset` form): for every $d \ge 1$
and every $u \in F$,
$(\{x \in F \mid x^d = u\}.\mathrm{toFinset}.\mathrm{card} : \mathbb{C}) =
1 + \sum_{\chi \in \mathcal{X}(F, \mathbb{C})[d] \setminus \{1\}} \chi(u)$. -/
theorem card_toFinset_pow_eq_one_add_sum_torsionFinset_erase [DecidableEq F]
    [DecidableEq (MulChar F ℂ)] {d : ℕ} (hd : 0 < d) (u : F) :
    (({x : F | x ^ d = u}.toFinset.card : ℕ) : ℂ) =
      1 + ∑ χ ∈ (torsionFinset F ℂ d).erase 1, χ u := by
  have hset : {x : F | x ^ d = u}.toFinset = Finset.univ.filter (fun x : F ↦ x ^ d = u) := by
    ext x; simp
  rw [hset, card_filter_pow_eq_one_add_sum_torsionFinset_erase hd u]

end FiniteFieldRootCount

/-! ### 4. Concrete `[Nontrivial]` witnesses on `ℤ` and `ZMod 5` -/

section Witnesses

/-- The ring of integers `ℤ` possesses enough roots of unity of order `Monoid.exponent ℤˣ = 2`. -/
theorem hasEnoughRootsOfUnity_int_units :
    HasEnoughRootsOfUnity ℤ (Monoid.exponent ℤˣ) := by
  have hexp : Monoid.exponent ℤˣ = 2 := by
    refine dvd_antisymm ?_ ?_
    · refine Monoid.exponent_dvd_of_forall_pow_eq_one fun u ↦ ?_
      rcases Int.units_eq_one_or u with rfl | rfl <;> decide
    · have hord : orderOf (-1 : ℤˣ) = 2 := orderOf_eq_prime (by decide) (by decide)
      exact hord ▸ Monoid.order_dvd_exponent (-1 : ℤˣ)
  rw [hexp]
  refine ⟨⟨(-1 : ℤ), IsPrimitiveRoot.neg_one 0 two_ne_zero.symm⟩, rootsOfUnity.isCyclic ℤ 2⟩

/-- **Infinite-domain column orthogonality witness**: on the infinite ring `ℤ` (where `ℤˣ = {±1}`
has size `2`), summing $\chi(n)$ over all $\chi \in \mathrm{MulChar}(\mathbb{Z}, \mathbb{Z})$ yields
`2` at `n = 1` and `0` for every `n ≠ 1` (including `n = -1` and non-units such as `n = 2`). -/
theorem finsum_apply_int_eq_ite (n : ℤ) :
    ∑ᶠ χ : MulChar ℤ ℤ, χ n = if n = 1 then 2 else 0 := by
  let _ : HasEnoughRootsOfUnity ℤ (Monoid.exponent ℤˣ) := hasEnoughRootsOfUnity_int_units
  have hcard : (Nat.card ℤˣ : ℤ) = 2 := by simp
  rw [finsum_apply_eq_ite, hcard]

/-- `[Nontrivial]` zero-fiber witness on `ZMod 5` at $d = 2$:
$1 + \sum_{\chi \in \mathcal{X}(\mathbb{Z}/5\mathbb{Z}, \mathbb{C})[2] \setminus \{1\}} \chi(0)
= 1$, matching $|\{x \in \mathbb{Z}/5\mathbb{Z} \mid x^2 = 0\}| = 1$. -/
theorem card_roots_sq_zmod_five_zero :
    1 + ∑ χ ∈ nontrivialTorsionFinset (ZMod 5) ℂ 2, χ (0 : ZMod 5) = 1 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [← card_filter_pow_eq_one_add_sum_nontrivialTorsionFinset (by decide : 0 < 2) (0 : ZMod 5),
    show (Finset.univ.filter (fun x : ZMod 5 ↦ x ^ 2 = 0)).card = 1 by decide, Nat.cast_one]

/-- `[Nontrivial]` quadratic-residue witness on `ZMod 5` at $d = 2$, $u = 1$:
$1 + \sum_{\chi \in \mathcal{X}(\mathbb{Z}/5\mathbb{Z}, \mathbb{C})[2] \setminus \{1\}} \chi(1)
= 2$, matching $|\{x \in \mathbb{Z}/5\mathbb{Z} \mid x^2 = 1\}| = |\{1, 4\}| = 2$. -/
theorem card_roots_sq_zmod_five_one :
    1 + ∑ χ ∈ nontrivialTorsionFinset (ZMod 5) ℂ 2, χ (1 : ZMod 5) = 2 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [← card_filter_pow_eq_one_add_sum_nontrivialTorsionFinset (by decide : 0 < 2) (1 : ZMod 5),
    show (Finset.univ.filter (fun x : ZMod 5 ↦ x ^ 2 = 1)).card = 2 by decide, Nat.cast_ofNat]

/-- `[Nontrivial]` quadratic-nonresidue witness on `ZMod 5` at $d = 2$, $u = 2$:
$1 + \sum_{\chi \in \mathcal{X}(\mathbb{Z}/5\mathbb{Z}, \mathbb{C})[2] \setminus \{1\}} \chi(2)
= 0$, matching $|\{x \in \mathbb{Z}/5\mathbb{Z} \mid x^2 = 2\}| = 0$. -/
theorem card_roots_sq_zmod_five_two :
    1 + ∑ χ ∈ nontrivialTorsionFinset (ZMod 5) ℂ 2, χ (2 : ZMod 5) = 0 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [← card_filter_pow_eq_one_add_sum_nontrivialTorsionFinset (by decide : 0 < 2) (2 : ZMod 5),
    show (Finset.univ.filter (fun x : ZMod 5 ↦ x ^ 2 = 2)).card = 0 by decide, Nat.cast_zero]

end Witnesses

end MulChar
