module

public import PaperLib.FieldTheory.RealClosure.OrderConvexValuation.Basic
public import Mathlib.Algebra.Order.CompleteField
public import Mathlib.Analysis.Real.Hyperreal

import PaperLib.FieldTheory.IsRealClosed.Ultraproduct
import Mathlib.Algebra.Order.Archimedean.Real.Hom

/-!
# Standard Part Homomorphism on the Archimedean Valuation Subring

For any strictly ordered field `F`, its Archimedean (finite-element) valuation subring
`ValuationSubring.archimedean F` is order-convex (`isOrderConvex_archimedean F`) and its induced
ordered residue field `IsLocalRing.ResidueField (archimedean F)` is an Archimedean strictly ordered
field (`archimedean_residueField F`). Composing the canonical residue homomorphism with the unique
order-preserving Dedekind-cut embedding into `ℝ` produces the canonical *standard part homomorphism*
`ValuationSubring.standardPartHom F : archimedean F →+*o ℝ`, completely free of junk values on
infinite elements or transparency overrides.

This module establishes:

1. **Construction, uniqueness, casts, and functoriality**: `ValuationSubring.standardPartHom`,
   uniqueness of ordered ring homomorphisms `archimedean F →+*o ℝ`
   (`instSubsingletonOrderRingHomArchimedeanReal`, `instUniqueOrderRingHomArchimedeanReal`), casts
   from `ℕ`, `ℤ`, and `ℚ`, absolute-value preservation (`standardPartHom_abs`), identity on `ℝ`
   (`standardPartHom_real`), and invariance along ordered field homomorphisms
   (`standardPartHom_map`).
2. **Kernel, strict-order reflection, unit inversion, Dedekind cuts, and extension invariance**:
   `standardPartHom_eq_zero_iff_mem_maximalIdeal`, `standardPartHom_eq_zero_iff`,
   `lt_of_standardPartHom_lt`, `isUnit_of_standardPartHom_ne_zero`, `standardPartHom_inv`, guarded
   Dedekind-cut formulas `standardPartHom_eq_sSup_rat` and `standardPartHom_eq_sInf_rat`, and unique
   real approximation up to infinitesimals in any common ordered field extension
   (`infinitesimal_sub_standardPartHom_of_orderRingHom`,
   `existsUnique_infinitesimal_sub_of_orderRingHom`).
3. **Order-topology continuity, non-Archimedean eventual constancy, and sharpness witnesses**:
   `tendsto_standardPartHom`, `eventually_standardPartHom_eq_of_not_archimedean`, non-Archimedean
   nontrivial witnesses on `Hyperreal` (`standardPartHom_hyperreal_epsilon`,
   `exists_tendsto_hyperreal_eventually_standardPartHom_eq`), and failure of eventual constancy on
   `ℝ` (`exists_tendsto_real_not_eventually_standardPartHom_eq`).

## Main declarations

- `ValuationSubring.standardPartHom`, `ValuationSubring.standardPartHom_def`
- `ValuationSubring.instSubsingletonOrderRingHomArchimedeanReal`,
  `ValuationSubring.instUniqueOrderRingHomArchimedeanReal`
- `ValuationSubring.ratCast_mem_archimedean`, `ValuationSubring.instRatCastArchimedean`,
  `ValuationSubring.standardPartHom_natCast`, `ValuationSubring.standardPartHom_intCast`,
  `ValuationSubring.standardPartHom_ratCast`, `ValuationSubring.standardPartHom_abs`,
  `ValuationSubring.standardPartHom_real`
- `ValuationSubring.standardPartHom_eq_zero_iff_mem_maximalIdeal`,
  `ValuationSubring.standardPartHom_eq_zero_iff`, `ValuationSubring.lt_of_standardPartHom_lt`,
  `ValuationSubring.coe_lt_of_standardPartHom_lt`,
  `ValuationSubring.isUnit_of_standardPartHom_ne_zero`,
  `ValuationSubring.inv_mem_archimedean_of_standardPartHom_ne_zero`,
  `ValuationSubring.standardPartHom_inv`
- `ValuationSubring.mem_archimedean_map`, `ValuationSubring.mem_archimedean_map_iff`,
  `ValuationSubring.standardPartHom_map`
- `ValuationSubring.nonempty_ratCast_le`, `ValuationSubring.bddAbove_ratCast_le`,
  `ValuationSubring.standardPartHom_eq_sSup_rat`, `ValuationSubring.nonempty_le_ratCast`,
  `ValuationSubring.bddBelow_le_ratCast`, `ValuationSubring.standardPartHom_eq_sInf_rat`
- `ValuationSubring.infinitesimal_sub_standardPartHom_of_orderRingHom`,
  `ValuationSubring.existsUnique_infinitesimal_sub_of_orderRingHom`
- `ValuationSubring.tendsto_standardPartHom`,
  `ValuationSubring.eventually_standardPartHom_eq_of_not_archimedean`,
  `ValuationSubring.hyperreal_epsilon_mem_archimedean`,
  `ValuationSubring.standardPartHom_hyperreal_epsilon`,
  `ValuationSubring.exists_tendsto_hyperreal_eventually_standardPartHom_eq`,
  `ValuationSubring.exists_tendsto_real_not_eventually_standardPartHom_eq`

## References

* Matthias Keller, Anna Muranova, *Recurrence and transience for non-Archimedean and directed
  graphs*, arXiv:2406.17344 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace ValuationSubring

section StandardPartDef
variable (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- The *standard part homomorphism* `𝒪_arch(F) →+*o ℝ` on the Archimedean valuation subring of a
strictly ordered field `F`, obtained by composing the monotone residue map to
`IsLocalRing.ResidueField (archimedean F)` with the unique Dedekind-cut ordered field embedding into
`ℝ`. -/
noncomputable def standardPartHom : archimedean F →+*o ℝ :=
  let _ : LinearOrder (IsLocalRing.ResidueField (archimedean F)) :=
    (isOrderConvex_archimedean F).residueLinearOrder
  let _ : IsStrictOrderedRing (IsLocalRing.ResidueField (archimedean F)) :=
    (isOrderConvex_archimedean F).isStrictOrderedRing_residueField
  let _ : Archimedean (IsLocalRing.ResidueField (archimedean F)) :=
    archimedean_residueField F
  (ConditionallyCompleteLinearOrderedField.inducedOrderRingHom
    (IsLocalRing.ResidueField (archimedean F)) ℝ).comp
    ⟨IsLocalRing.residue (archimedean F), (isOrderConvex_archimedean F).monotone_residue⟩

/-- Definitional factorization of `ValuationSubring.standardPartHom` through
`IsLocalRing.ResidueField (archimedean F)`. -/
theorem standardPartHom_def :
    standardPartHom F =
      (let _ : LinearOrder (IsLocalRing.ResidueField (archimedean F)) :=
        (isOrderConvex_archimedean F).residueLinearOrder
      let _ : IsStrictOrderedRing (IsLocalRing.ResidueField (archimedean F)) :=
        (isOrderConvex_archimedean F).isStrictOrderedRing_residueField
      let _ : Archimedean (IsLocalRing.ResidueField (archimedean F)) :=
        archimedean_residueField F
      (ConditionallyCompleteLinearOrderedField.inducedOrderRingHom
        (IsLocalRing.ResidueField (archimedean F)) ℝ).comp
        ⟨IsLocalRing.residue (archimedean F), (isOrderConvex_archimedean F).monotone_residue⟩) := by
  rfl

variable {F}

private theorem orderRingHom_apply_eq_zero_of_mem_maximalIdeal (φ : archimedean F →+*o ℝ)
    {m : archimedean F} (hm : m ∈ IsLocalRing.maximalIdeal (archimedean F)) : φ m = 0 := by
  have hbound : ∀ n : ℕ, (n : ℝ) * |φ m| ≤ 1 := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hn_pos : (0 : F) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hlt : |(m : F)| < (n : F)⁻¹ := mem_maximalIdeal_archimedean_iff.mp hm n hn0
      have hprod : |(n : F) * (m : F)| ≤ 1 := by
        rw [abs_mul, abs_of_pos hn_pos]
        exact (mul_lt_mul_of_pos_left hlt hn_pos).le.trans_eq (mul_inv_cancel₀ hn_pos.ne')
      have hle_sub : -(1 : archimedean F) ≤ (n : archimedean F) * m ∧
          (n : archimedean F) * m ≤ 1 := by
        constructor
        · change (-1 : F) ≤ (n : F) * (m : F)
          exact (abs_le.mp hprod).1
        · change (n : F) * (m : F) ≤ 1
          exact (abs_le.mp hprod).2
      have hle_real : (-1 : ℝ) ≤ (n : ℝ) * φ m ∧ (n : ℝ) * φ m ≤ 1 :=
        ⟨by simpa using OrderHomClass.mono φ hle_sub.1,
         by simpa using OrderHomClass.mono φ hle_sub.2⟩
      have habs := abs_le.mpr hle_real
      rwa [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)] at habs
  by_contra hne
  have hpos : 0 < |φ m| := abs_pos.mpr hne
  obtain ⟨n, hn⟩ := exists_nat_gt (|φ m|⁻¹)
  have hgt : 1 < (n : ℝ) * |φ m| := by
    simpa [inv_mul_cancel₀ hpos.ne'] using mul_lt_mul_of_pos_right hn hpos
  exact hgt.not_ge (hbound n)

private noncomputable def descendOrderRingHom (φ : archimedean F →+*o ℝ) :
    let _ : LinearOrder (IsLocalRing.ResidueField (archimedean F)) :=
      (isOrderConvex_archimedean F).residueLinearOrder
    IsLocalRing.ResidueField (archimedean F) →+*o ℝ :=
  let _ : LinearOrder (IsLocalRing.ResidueField (archimedean F)) :=
    (isOrderConvex_archimedean F).residueLinearOrder
  let _ : IsStrictOrderedRing (IsLocalRing.ResidueField (archimedean F)) :=
    (isOrderConvex_archimedean F).isStrictOrderedRing_residueField
  let ψ : IsLocalRing.ResidueField (archimedean F) →+* ℝ :=
    Ideal.Quotient.lift (IsLocalRing.maximalIdeal (archimedean F)) φ.toRingHom fun _ hm ↦
      orderRingHom_apply_eq_zero_of_mem_maximalIdeal φ hm
  ⟨ψ, (monotone_iff_map_nonneg ψ).mpr fun z hz ↦ by
    obtain ⟨u, hu_nn, rfl⟩ :=
      (isOrderConvex_archimedean F).residueRealSpectrum.linearOrder_nonneg_iff.mp hz
    change 0 ≤ φ u
    simpa using OrderHomClass.mono φ (show (0 : archimedean F) ≤ u from hu_nn)⟩

/-- At most one order-preserving ring homomorphism exists from `ValuationSubring.archimedean F` to
`ℝ`. -/
instance instSubsingletonOrderRingHomArchimedeanReal : Subsingleton (archimedean F →+*o ℝ) where
  allEq φ₁ φ₂ := by
    let _ : LinearOrder (IsLocalRing.ResidueField (archimedean F)) :=
      (isOrderConvex_archimedean F).residueLinearOrder
    have heq := Subsingleton.elim (descendOrderRingHom φ₁) (descendOrderRingHom φ₂)
    ext x
    exact DFunLike.congr_fun heq (IsLocalRing.residue (archimedean F) x)

/-- `ValuationSubring.standardPartHom F` is the unique order-preserving ring homomorphism from
`ValuationSubring.archimedean F` to `ℝ`. -/
noncomputable instance instUniqueOrderRingHomArchimedeanReal : Unique (archimedean F →+*o ℝ) where
  default := standardPartHom F
  uniq φ := Subsingleton.elim φ (standardPartHom F)

/-- Every rational number `(q : F)` belongs to `ValuationSubring.archimedean F`. -/
theorem ratCast_mem_archimedean (q : ℚ) : (q : F) ∈ archimedean F :=
  ⟨⌈|q|⌉₊, by
    rw [← Rat.cast_abs]
    exact_mod_cast Nat.le_ceil |q|⟩

/-- Canonical `RatCast` instance on `ValuationSubring.archimedean F`. -/
instance instRatCastArchimedean : RatCast (archimedean F) where
  ratCast q := ⟨(q : F), ratCast_mem_archimedean q⟩

@[simp, norm_cast] theorem coe_ratCast_archimedean (q : ℚ) :
    ((q : archimedean F) : F) = (q : F) := by rfl

/-- `ValuationSubring.standardPartHom F` preserves natural-number casts. -/
theorem standardPartHom_natCast (n : ℕ) : standardPartHom F n = n :=
  map_natCast (standardPartHom F) n

@[simp, grind =] theorem standardPartHom_mk_natCast (n : ℕ) (hn : (n : F) ∈ archimedean F) :
    standardPartHom F ⟨(n : F), hn⟩ = n := by
  rw [show (⟨(n : F), hn⟩ : archimedean F) = (n : archimedean F) from rfl, standardPartHom_natCast]

/-- `ValuationSubring.standardPartHom F` preserves integer casts. -/
theorem standardPartHom_intCast (z : ℤ) : standardPartHom F z = z :=
  map_intCast (standardPartHom F) z

@[simp, grind =] theorem standardPartHom_mk_intCast (z : ℤ) (hz : (z : F) ∈ archimedean F) :
    standardPartHom F ⟨(z : F), hz⟩ = z := by
  rw [show (⟨(z : F), hz⟩ : archimedean F) = (z : archimedean F) from rfl, standardPartHom_intCast]

/-- `ValuationSubring.standardPartHom F` sends every rational `q` to `(q : ℝ)`. -/
@[simp, grind =] theorem standardPartHom_ratCast (q : ℚ) :
    standardPartHom F (q : archimedean F) = q := by
  have hden_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hmul : (q : archimedean F) * (q.den : archimedean F) = (q.num : archimedean F) := by
    apply Subtype.ext
    change (q : F) * (q.den : F) = (q.num : F)
    exact_mod_cast Rat.mul_den_eq_num q
  apply mul_right_cancel₀ hden_ne
  calc
    standardPartHom F (q : archimedean F) * (q.den : ℝ)
        = standardPartHom F ((q : archimedean F) * (q.den : archimedean F)) := by
          rw [map_mul, map_natCast]
    _ = (q.num : ℝ) := by rw [hmul, map_intCast]
    _ = (q : ℝ) * (q.den : ℝ) := by exact_mod_cast (Rat.mul_den_eq_num q).symm

@[simp, grind =] theorem standardPartHom_mk_ratCast (q : ℚ) (hq : (q : F) ∈ archimedean F) :
    standardPartHom F ⟨(q : F), hq⟩ = q :=
  standardPartHom_ratCast q

/-- `ValuationSubring.standardPartHom F` commutes with absolute value. -/
@[grind =] theorem standardPartHom_abs (x : archimedean F) :
    standardPartHom F |x| = |standardPartHom F x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (by simpa using OrderHomClass.mono (standardPartHom F) hx)]
  · rw [abs_of_nonpos hx, map_neg,
      abs_of_nonpos (by simpa using OrderHomClass.mono (standardPartHom F) hx)]

/-- On `ℝ`, `ValuationSubring.standardPartHom ℝ` coincides with subtype coercion to `ℝ`. -/
@[simp] theorem standardPartHom_real (x : archimedean ℝ) :
    standardPartHom ℝ x = (x : ℝ) :=
  DFunLike.congr_fun
    (Subsingleton.elim (standardPartHom ℝ) ⟨(archimedean ℝ).subtype, fun _ _ h ↦ h⟩) x

/-- The kernel of `ValuationSubring.standardPartHom F` is the maximal ideal of
`ValuationSubring.archimedean F`. -/
theorem standardPartHom_eq_zero_iff_mem_maximalIdeal {x : archimedean F} :
    standardPartHom F x = 0 ↔ x ∈ IsLocalRing.maximalIdeal (archimedean F) := by
  rw [standardPartHom_def]
  let _ : LinearOrder (IsLocalRing.ResidueField (archimedean F)) :=
    (isOrderConvex_archimedean F).residueLinearOrder
  let _ : IsStrictOrderedRing (IsLocalRing.ResidueField (archimedean F)) :=
    (isOrderConvex_archimedean F).isStrictOrderedRing_residueField
  let _ : Archimedean (IsLocalRing.ResidueField (archimedean F)) :=
    archimedean_residueField F
  change ConditionallyCompleteLinearOrderedField.inducedOrderRingHom
      (IsLocalRing.ResidueField (archimedean F)) ℝ
        (IsLocalRing.residue (archimedean F) x) = 0 ↔
      x ∈ IsLocalRing.maximalIdeal (archimedean F)
  rw [map_eq_zero, IsLocalRing.residue_eq_zero_iff]

/-- An element `x : archimedean F` has zero standard part if and only if `x` is infinitesimal in
`F`. -/
theorem standardPartHom_eq_zero_iff {x : archimedean F} :
    standardPartHom F x = 0 ↔ ∀ n : ℕ, n ≠ 0 → |(x : F)| < (n : F)⁻¹ :=
  standardPartHom_eq_zero_iff_mem_maximalIdeal.trans mem_maximalIdeal_archimedean_iff

/-- Strict inequalities between standard parts reflect to strict inequalities in `archimedean F`. -/
theorem lt_of_standardPartHom_lt {x y : archimedean F}
    (h : standardPartHom F x < standardPartHom F y) : x < y :=
  (OrderHomClass.mono (standardPartHom F)).reflect_lt h

/-- Strict inequalities between standard parts reflect to strict inequalities in `F`. -/
theorem coe_lt_of_standardPartHom_lt {x y : archimedean F}
    (h : standardPartHom F x < standardPartHom F y) : (x : F) < (y : F) :=
  lt_of_standardPartHom_lt h

/-- Any `x : archimedean F` with `standardPartHom F x ≠ 0` is a unit of `archimedean F`. -/
theorem isUnit_of_standardPartHom_ne_zero {x : archimedean F}
    (hx : standardPartHom F x ≠ 0) : IsUnit x := by
  rwa [Ne, standardPartHom_eq_zero_iff_mem_maximalIdeal, IsLocalRing.notMem_maximalIdeal] at hx

/-- If `standardPartHom F x ≠ 0`, then `(x : F)⁻¹` belongs to `ValuationSubring.archimedean F`. -/
theorem inv_mem_archimedean_of_standardPartHom_ne_zero {x : archimedean F}
    (hx : standardPartHom F x ≠ 0) : (x : F)⁻¹ ∈ archimedean F := by
  obtain ⟨u, hu⟩ := isUnit_of_standardPartHom_ne_zero hx
  have hinv : (((u⁻¹ : (archimedean F)ˣ) : archimedean F) : F) = (x : F)⁻¹ :=
    (map_units_inv (archimedean F).subtype u).trans (congrArg Inv.inv (congrArg Subtype.val hu))
  exact hinv ▸ ((u⁻¹ : (archimedean F)ˣ) : archimedean F).property

/-- `ValuationSubring.standardPartHom F` commutes with field inversion on elements of nonzero
standard part. -/
@[simp, grind =] theorem standardPartHom_inv {x : archimedean F}
    (hx : standardPartHom F x ≠ 0) :
    standardPartHom F ⟨(x : F)⁻¹, inv_mem_archimedean_of_standardPartHom_ne_zero hx⟩ =
      (standardPartHom F x)⁻¹ := by
  have hx0 : (x : F) ≠ 0 := fun h0 ↦ hx (by rw [show x = 0 from Subtype.ext h0, map_zero])
  have hmul : x * ⟨(x : F)⁻¹, inv_mem_archimedean_of_standardPartHom_ne_zero hx⟩ = 1 :=
    Subtype.ext (mul_inv_cancel₀ hx0)
  exact eq_inv_of_mul_eq_one_right (by rw [← map_mul, hmul, map_one])

/-- Any ordered field homomorphism `f : F →+*o E` maps `archimedean F` into `archimedean E`. -/
theorem mem_archimedean_map {E : Type*} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
    (f : F →+*o E) {x : F} (hx : x ∈ archimedean F) : f x ∈ archimedean E := by
  obtain ⟨n, hn⟩ := hx
  obtain ⟨hlow, hhigh⟩ := abs_le.mp hn
  exact ⟨n, abs_le.mpr ⟨by simpa using OrderHomClass.mono f hlow,
    by simpa using OrderHomClass.mono f hhigh⟩⟩

/-- Membership in `ValuationSubring.archimedean` is invariant under any ordered field homomorphism
`f : F →+*o E`. -/
@[grind =] theorem mem_archimedean_map_iff {E : Type*} [Field E] [LinearOrder E]
    [IsStrictOrderedRing E] (f : F →+*o E) {x : F} :
    f x ∈ archimedean E ↔ x ∈ archimedean F := by
  have hstrict : StrictMono f :=
    (OrderHomClass.mono f).strictMono_of_injective f.toRingHom.injective
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n, abs_le.mpr ?_⟩, mem_archimedean_map f⟩
  obtain ⟨hlow, hhigh⟩ := abs_le.mp hn
  exact ⟨hstrict.le_iff_le.mp (by simpa using hlow), hstrict.le_iff_le.mp (by simpa using hhigh)⟩

/-- Functoriality of `ValuationSubring.standardPartHom` along any ordered field homomorphism
`f : F →+*o E`. -/
@[simp, grind =] theorem standardPartHom_map {E : Type*} [Field E] [LinearOrder E]
    [IsStrictOrderedRing E] (f : F →+*o E) (x : archimedean F) :
    standardPartHom E ⟨f (x : F), mem_archimedean_map f x.property⟩ = standardPartHom F x := by
  let g : archimedean F →+*o archimedean E :=
    { toFun := fun y ↦ ⟨f (y : F), mem_archimedean_map f y.property⟩
      map_zero' := Subtype.ext (map_zero f)
      map_one' := Subtype.ext (map_one f)
      map_add' := fun a b ↦ Subtype.ext (map_add f (a : F) (b : F))
      map_mul' := fun a b ↦ Subtype.ext (map_mul f (a : F) (b : F))
      monotone' := fun a b hab ↦ OrderHomClass.mono f hab }
  exact DFunLike.congr_fun (Subsingleton.elim ((standardPartHom E).comp g) (standardPartHom F)) x

end StandardPartDef

section DedekindCutsAndExtensions
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- The lower rational Dedekind cut of `x : archimedean F` in `ℝ` is nonempty. -/
theorem nonempty_ratCast_le (x : archimedean F) :
    {q : ℝ | ∃ q₀ : ℚ, (q₀ : F) ≤ (x : F) ∧ q = q₀}.Nonempty := by
  obtain ⟨n, hn⟩ := x.property
  exact ⟨-(n : ℝ), -(n : ℚ), by simpa using (abs_le.mp hn).1, by simp⟩

/-- The lower rational Dedekind cut of `x : archimedean F` in `ℝ` is bounded above. -/
theorem bddAbove_ratCast_le (x : archimedean F) :
    BddAbove {q : ℝ | ∃ q₀ : ℚ, (q₀ : F) ≤ (x : F) ∧ q = q₀} := by
  obtain ⟨n, hn⟩ := x.property
  refine ⟨(n : ℝ), ?_⟩
  rintro _ ⟨q₀, hq₀, rfl⟩
  have hleF : (q₀ : F) ≤ ((n : ℚ) : F) := by simpa using hq₀.trans (abs_le.mp hn).2
  have hleQ : q₀ ≤ (n : ℚ) := Rat.cast_le.mp hleF
  exact_mod_cast hleQ

/-- Lower Dedekind-cut formula: `standardPartHom F x` is the supremum in `ℝ` of all rationals
`q₀ ≤ x`. -/
theorem standardPartHom_eq_sSup_rat (x : archimedean F) :
    standardPartHom F x = sSup {q : ℝ | ∃ q₀ : ℚ, (q₀ : F) ≤ (x : F) ∧ q = q₀} := by
  symm
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt (nonempty_ratCast_le x) ?_ (fun w hw ↦ ?_)
  · rintro _ ⟨q₀, hq₀, rfl⟩
    simpa [standardPartHom_ratCast] using
      OrderHomClass.mono (standardPartHom F) (show (q₀ : archimedean F) ≤ x from hq₀)
  · obtain ⟨q₀, hwq, hqx⟩ := exists_rat_btwn hw
    have hqx' : standardPartHom F (q₀ : archimedean F) < standardPartHom F x := by
      rwa [standardPartHom_ratCast]
    have hltF : (q₀ : F) < (x : F) := coe_lt_of_standardPartHom_lt hqx'
    exact ⟨(q₀ : ℝ), ⟨q₀, hltF.le, rfl⟩, hwq⟩

/-- The upper rational Dedekind cut of `x : archimedean F` in `ℝ` is nonempty. -/
theorem nonempty_le_ratCast (x : archimedean F) :
    {q : ℝ | ∃ q₀ : ℚ, (x : F) ≤ (q₀ : F) ∧ q = q₀}.Nonempty := by
  obtain ⟨n, hn⟩ := x.property
  exact ⟨(n : ℝ), (n : ℚ), by simpa using (abs_le.mp hn).2, by simp⟩

/-- The upper rational Dedekind cut of `x : archimedean F` in `ℝ` is bounded below. -/
theorem bddBelow_le_ratCast (x : archimedean F) :
    BddBelow {q : ℝ | ∃ q₀ : ℚ, (x : F) ≤ (q₀ : F) ∧ q = q₀} := by
  obtain ⟨n, hn⟩ := x.property
  refine ⟨-(n : ℝ), ?_⟩
  rintro _ ⟨q₀, hq₀, rfl⟩
  have hleF : ((-(n : ℚ) : ℚ) : F) ≤ (q₀ : F) := by simpa using (abs_le.mp hn).1.trans hq₀
  have hleQ : -(n : ℚ) ≤ q₀ := Rat.cast_le.mp hleF
  exact_mod_cast hleQ

/-- Upper Dedekind-cut formula: `standardPartHom F x` is the infimum in `ℝ` of all rationals
`x ≤ q₀`. -/
theorem standardPartHom_eq_sInf_rat (x : archimedean F) :
    standardPartHom F x = sInf {q : ℝ | ∃ q₀ : ℚ, (x : F) ≤ (q₀ : F) ∧ q = q₀} := by
  symm
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt (nonempty_le_ratCast x) ?_ (fun w hw ↦ ?_)
  · rintro _ ⟨q₀, hq₀, rfl⟩
    simpa [standardPartHom_ratCast] using
      OrderHomClass.mono (standardPartHom F) (show x ≤ (q₀ : archimedean F) from hq₀)
  · obtain ⟨q₀, hxq, hqw⟩ := exists_rat_btwn hw
    have hxq' : standardPartHom F x < standardPartHom F (q₀ : archimedean F) := by
      rwa [standardPartHom_ratCast]
    have hltF : (x : F) < (q₀ : F) := coe_lt_of_standardPartHom_lt hxq'
    exact ⟨(q₀ : ℝ), ⟨q₀, hltF.le, rfl⟩, hqw⟩

/-- In any common strictly ordered field extension `E` with ordered field embeddings
`ι_F : F →+*o E` and `ι_R : ℝ →+*o E`, `ι_F x` and `ι_R (standardPartHom F x)` differ by an
infinitesimal of `E`. -/
theorem infinitesimal_sub_standardPartHom_of_orderRingHom
    {E : Type*} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
    (ι_F : F →+*o E) (ι_R : ℝ →+*o E) (x : archimedean F) :
    ∀ n : ℕ, n ≠ 0 → |ι_F (x : F) - ι_R (standardPartHom F x)| < (n : E)⁻¹ := by
  have hr_mem : standardPartHom F x ∈ archimedean ℝ :=
    by rw [(archimedean_eq_top_iff ℝ).mpr inferInstance]; trivial
  let yF : archimedean E := ⟨ι_F (x : F), mem_archimedean_map ι_F x.property⟩
  let yR : archimedean E := ⟨ι_R (standardPartHom F x), mem_archimedean_map ι_R hr_mem⟩
  have hst : standardPartHom E (yF - yR) = 0 := by
    rw [map_sub, standardPartHom_map ι_F x, standardPartHom_map ι_R ⟨standardPartHom F x, hr_mem⟩,
      standardPartHom_real, sub_self]
  exact standardPartHom_eq_zero_iff.mp hst

/-- Extension invariance and uniqueness: for any strictly ordered field `E` with ordered field
embeddings `ι_F : F →+*o E` and `ι_R : ℝ →+*o E`, `standardPartHom F x` is the unique real number
`r` such that `ι_F x - ι_R r` is infinitesimal in `E`. -/
theorem existsUnique_infinitesimal_sub_of_orderRingHom
    {E : Type*} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
    (ι_F : F →+*o E) (ι_R : ℝ →+*o E) (x : archimedean F) :
    ∃! r : ℝ, ∀ n : ℕ, n ≠ 0 → |ι_F (x : F) - ι_R r| < (n : E)⁻¹ := by
  refine ⟨standardPartHom F x, infinitesimal_sub_standardPartHom_of_orderRingHom ι_F ι_R x,
    fun r hr ↦ ?_⟩
  have hr_mem : r ∈ archimedean ℝ :=
    by rw [(archimedean_eq_top_iff ℝ).mpr inferInstance]; trivial
  let yF : archimedean E := ⟨ι_F (x : F), mem_archimedean_map ι_F x.property⟩
  let yR : archimedean E := ⟨ι_R r, mem_archimedean_map ι_R hr_mem⟩
  have hzero : standardPartHom E (yF - yR) = 0 := standardPartHom_eq_zero_iff.mpr hr
  rw [map_sub, standardPartHom_map ι_F x, standardPartHom_map ι_R ⟨r, hr_mem⟩,
    standardPartHom_real, sub_eq_zero] at hzero
  exact hzero.symm

end DedekindCutsAndExtensions

section OrderTopologyContinuity
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [TopologicalSpace F] [OrderTopology F]

/-- Order-topology continuity of `ValuationSubring.standardPartHom`: if `u i → x` in `F` for
`u : ι → archimedean F` and `x : archimedean F`, then `standardPartHom F (u i)` converges to
`standardPartHom F x` in `ℝ`. -/
theorem tendsto_standardPartHom {ι : Type*} {l : Filter ι} {u : ι → archimedean F}
    {x : archimedean F} (hu : Filter.Tendsto (fun i ↦ (u i : F)) l (nhds (x : F))) :
    Filter.Tendsto (fun i ↦ standardPartHom F (u i)) l (nhds (standardPartHom F x)) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨q, haq, hqx⟩ := exists_rat_btwn ha
    have hqx' : standardPartHom F (q : archimedean F) < standardPartHom F x := by
      rwa [standardPartHom_ratCast]
    have hltF : (q : F) < (x : F) := coe_lt_of_standardPartHom_lt hqx'
    refine (hu.eventually_mem (Ioi_mem_nhds hltF)).mono fun i hi ↦ ?_
    have hle : (q : ℝ) ≤ standardPartHom F (u i) := by
      simpa [standardPartHom_ratCast] using
        OrderHomClass.mono (standardPartHom F) (show (q : archimedean F) ≤ u i from hi.le)
    exact haq.trans_le hle
  · obtain ⟨q, hxq, hqb⟩ := exists_rat_btwn hb
    have hxq' : standardPartHom F x < standardPartHom F (q : archimedean F) := by
      rwa [standardPartHom_ratCast]
    have hltF : (x : F) < (q : F) := coe_lt_of_standardPartHom_lt hxq'
    refine (hu.eventually_mem (Iio_mem_nhds hltF)).mono fun i hi ↦ ?_
    have hle : standardPartHom F (u i) ≤ (q : ℝ) := by
      simpa [standardPartHom_ratCast] using
        OrderHomClass.mono (standardPartHom F) (show u i ≤ (q : archimedean F) from hi.le)
    exact hle.trans_lt hqb

/-- Over any non-Archimedean strictly ordered field `F`, any family in `archimedean F` converging in
the order topology of `F` has eventually constant standard part. -/
theorem eventually_standardPartHom_eq_of_not_archimedean (hF : ¬ Archimedean F)
    {ι : Type*} {l : Filter ι} {u : ι → archimedean F} {x : archimedean F}
    (hu : Filter.Tendsto (fun i ↦ (u i : F)) l (nhds (x : F))) :
    ∀ᶠ i in l, standardPartHom F (u i) = standardPartHom F x := by
  have hne_top : archimedean F ≠ ⊤ := mt (archimedean_eq_top_iff F).mp hF
  have hex : ∃ y : F, y ∉ archimedean F := by
    by_contra h; push Not at h
    exact hne_top (top_unique fun y _ ↦ h y)
  obtain ⟨y, hy⟩ := hex
  simp only [mem_archimedean_iff, not_exists, not_le] at hy
  have hy_pos : (0 : F) < |y| := zero_lt_one.trans (by simpa using hy 1)
  let δ : F := |y|⁻¹
  have hδ_pos : 0 < δ := inv_pos.mpr hy_pos
  have hnhds : Set.Ioo ((x : F) - δ) ((x : F) + δ) ∈ nhds (x : F) :=
    Ioo_mem_nhds (sub_lt_self _ hδ_pos) (lt_add_of_pos_right _ hδ_pos)
  refine (hu.eventually_mem hnhds).mono fun i ⟨hi1, hi2⟩ ↦ ?_
  rw [← sub_eq_zero, ← map_sub, standardPartHom_eq_zero_iff]
  intro n hn0
  have hn_pos : (0 : F) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  have hδ_lt : δ < (n : F)⁻¹ := inv_strictAnti₀ hn_pos (hy n)
  have habs : |(u i : F) - (x : F)| < δ :=
    abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  exact habs.trans hδ_lt

end OrderTopologyContinuity

section SharpnessAndWitnesses

/-- `Hyperreal.epsilon` belongs to `ValuationSubring.archimedean Hyperreal`. -/
theorem hyperreal_epsilon_mem_archimedean : Hyperreal.epsilon ∈ archimedean Hyperreal :=
  ⟨1, by
    rw [abs_of_pos Hyperreal.epsilon_pos, Nat.cast_one]
    exact (Hyperreal.epsilon_lt_of_pos zero_lt_one).le⟩

/-- Non-degenerate infinitesimal witness on `Hyperreal`: `Hyperreal.epsilon ≠ 0`, while its
standard part in `archimedean Hyperreal` is `0`. -/
@[simp] theorem standardPartHom_hyperreal_epsilon :
    standardPartHom Hyperreal ⟨Hyperreal.epsilon, hyperreal_epsilon_mem_archimedean⟩ = 0 := by
  rw [standardPartHom_eq_zero_iff]
  intro n hn0
  rw [abs_of_pos Hyperreal.epsilon_pos]
  have hn_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0))
  have hcast : (((n : ℝ)⁻¹ : ℝ) : Hyperreal) = (n : Hyperreal)⁻¹ := by
    rw [Hyperreal.coe_inv]
    exact congrArg Inv.inv (map_natCast Hyperreal.coeRingHom n)
  exact hcast ▸ Hyperreal.epsilon_lt_of_pos hn_pos

/-- Non-vacuous non-Archimedean witness on `Hyperreal`: equipping `Hyperreal` with its order
topology `Preorder.topology Hyperreal`, the non-trivial downward filter on positive elements of
`archimedean Hyperreal` converges to `0` while remaining everywhere nonzero, and its standard part
is eventually `0`. -/
theorem exists_tendsto_hyperreal_eventually_standardPartHom_eq :
    let _ : TopologicalSpace Hyperreal := Preorder.topology Hyperreal
    ¬ Archimedean Hyperreal ∧
      (Filter.atBot : Filter {δ : archimedean Hyperreal // 0 < (δ : Hyperreal)}).NeBot ∧
      Filter.Tendsto
        (fun δ : {δ : archimedean Hyperreal // 0 < (δ : Hyperreal)} ↦ (δ.val : Hyperreal))
        Filter.atBot (nhds ((0 : archimedean Hyperreal) : Hyperreal)) ∧
      (∀ δ : {δ : archimedean Hyperreal // 0 < (δ : Hyperreal)}, (δ.val : Hyperreal) ≠ 0) ∧
      ∀ᶠ δ : {δ : archimedean Hyperreal // 0 < (δ : Hyperreal)} in Filter.atBot,
        standardPartHom Hyperreal δ.val = standardPartHom Hyperreal 0 := by
  let _ : TopologicalSpace Hyperreal := Preorder.topology Hyperreal
  have _ : OrderTopology Hyperreal := ⟨rfl⟩
  let PosArch := {δ : archimedean Hyperreal // 0 < (δ : Hyperreal)}
  have _ : Nonempty PosArch := ⟨⟨1, zero_lt_one⟩⟩
  have htend : Filter.Tendsto (fun δ : PosArch ↦ (δ.val : Hyperreal)) Filter.atBot (nhds 0) := by
    refine tendsto_order.mpr ⟨fun a ha ↦ Filter.Eventually.of_forall fun δ ↦ ha.trans δ.property,
      fun b hb ↦ ?_⟩
    let c : Hyperreal := min (b / 2) 1
    have hc_pos : 0 < c := lt_min (half_pos hb) zero_lt_one
    have hc_mem : c ∈ archimedean Hyperreal :=
      ⟨1, by rw [abs_of_pos hc_pos, Nat.cast_one]; exact min_le_right _ _⟩
    refine Filter.eventually_atBot.mpr ⟨⟨⟨c, hc_mem⟩, hc_pos⟩, fun δ hδ ↦ ?_⟩
    have hlt_b : c < b := (min_le_left _ _).trans_lt (half_lt_self hb)
    exact (show (δ.val : Hyperreal) ≤ c from hδ).trans_lt hlt_b
  exact ⟨Hyperreal.not_archimedean, inferInstance, htend, fun δ ↦ δ.property.ne',
    eventually_standardPartHom_eq_of_not_archimedean Hyperreal.not_archimedean htend⟩

/-- Hypothesis-sharpness witness on `F = ℝ`: the sequence `u n = ((n : ℝ) + 1)⁻¹` in
`archimedean ℝ` converges to `0` in the order topology of `ℝ`, yet `standardPartHom ℝ (u n)` is
never equal to `standardPartHom ℝ 0`. -/
theorem exists_tendsto_real_not_eventually_standardPartHom_eq :
    ∃ u : ℕ → archimedean ℝ,
      Filter.Tendsto (fun n ↦ (u n : ℝ)) Filter.atTop (nhds ((0 : archimedean ℝ) : ℝ)) ∧
        (∀ n : ℕ, standardPartHom ℝ (u n) ≠ standardPartHom ℝ 0) ∧
        ¬ ∀ᶠ n in Filter.atTop, standardPartHom ℝ (u n) = standardPartHom ℝ 0 := by
  have hu_mem (n : ℕ) : ((n : ℝ) + 1)⁻¹ ∈ archimedean ℝ :=
    ⟨1, by
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
      rw [abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le h1)), Nat.cast_one]
      exact inv_le_one_of_one_le₀ h1⟩
  let u : ℕ → archimedean ℝ := fun n ↦ ⟨((n : ℝ) + 1)⁻¹, hu_mem n⟩
  have htend : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hne : ∀ n : ℕ, standardPartHom ℝ (u n) ≠ standardPartHom ℝ 0 := fun n ↦ by
    rw [standardPartHom_real, map_zero]
    exact inv_ne_zero (by positivity)
  refine ⟨u, htend, hne, fun hev ↦ ?_⟩
  obtain ⟨n, hn⟩ := hev.exists
  exact hne n hn

end SharpnessAndWitnesses

end ValuationSubring

end

