module

public import PaperLib.RingTheory.PrimeSpectrum.RealSpectrum.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Order-Convex Subrings, Valuation Subrings, Residue Orderings, and Archimedean Hulls

This module develops the foundational theory of order-convex subrings and order-convex valuation
subrings of ordered fields:

1. **Field orders from points of the real spectrum** (`PaperLib.RealSpectrum`): canonical strict
   linear order `PaperLib.RealSpectrum.linearOrder` (`isStrictOrderedRing`,
   `ofLinearOrder_linearOrder`) and multiplicative sign homomorphism
   `PaperLib.RealSpectrum.signHom : Fˣ →* ℤˣ`.
2. **Order-convex subrings and valuation subrings** (`Subring.IsOrderConvex`,
   `ValuationSubring.IsOrderConvex`): absolute-value characterization
   (`Subring.isOrderConvex_iff_mem_of_abs_le`), valuation dichotomy (`mem_or_inv_mem`,
   `toValuationSubring`), and the Archimedean valuation subring `ValuationSubring.archimedean`
   together with its infinitesimal maximal-ideal criterion (`mem_maximalIdeal_archimedean_iff`).
3. **Six-way `TFAE` characterization, residue ordering, and total order**:
   `ValuationSubring.isOrderConvex_tfae` and its five `iff` projections, unit-interval criterion
   `isOrderConvex_iff_Icc_zero_one_subset`, induced residue point `hV.residueRealSpectrum` and
   unique compatible residue linear order `hV.residueLinearOrder` (`residueLinearOrder_unique`),
   total inclusion ordering `isOrderConvex_total`, and minimality / Archimedean properties of
   `ValuationSubring.archimedean F` (`archimedean_le`, `isOrderConvex_archimedean`,
   `archimedean_residueField`, `archimedean_eq_top_iff`).

## Main declarations

- `PaperLib.RealSpectrum.linearOrder`, `PaperLib.RealSpectrum.linearOrder_def`,
  `PaperLib.RealSpectrum.linearOrder_le_iff`, `PaperLib.RealSpectrum.linearOrder_nonneg_iff`,
  `PaperLib.RealSpectrum.linearOrder_pos_iff`, `PaperLib.RealSpectrum.isStrictOrderedRing`,
  `PaperLib.RealSpectrum.ofLinearOrder_linearOrder`, `PaperLib.RealSpectrum.signHom`,
  `PaperLib.RealSpectrum.signHom_def`, `PaperLib.RealSpectrum.signHom_eq_one_iff`
- `Subring.IsOrderConvex`, `Subring.isOrderConvex_iff_mem_of_abs_le`,
  `Subring.IsOrderConvex.mem_or_inv_mem`, `Subring.IsOrderConvex.toValuationSubring`,
  `Subring.IsOrderConvex.isOrderConvex_toValuationSubring`
- `ValuationSubring.IsOrderConvex`, `ValuationSubring.archimedean`,
  `ValuationSubring.mem_maximalIdeal_archimedean_iff`, `ValuationSubring.isOrderConvex_tfae`,
  `ValuationSubring.isOrderConvex_iff_Icc_zero_one_subset`,
  `ValuationSubring.IsOrderConvex.residueRealSpectrum`,
  `ValuationSubring.IsOrderConvex.residueLinearOrder`,
  `ValuationSubring.IsOrderConvex.residueLinearOrder_unique`, `ValuationSubring.archimedean_le`,
  `ValuationSubring.isOrderConvex_total`, `ValuationSubring.isOrderConvex_archimedean`,
  `ValuationSubring.archimedean_residueField`, `ValuationSubring.archimedean_eq_top_iff`
-/

@[expose] public section

open PaperLib

namespace PaperLib.RealSpectrum
section FieldOrder
variable {F : Type*} [Field F]

/-- The linear order on a field `F` induced by `O : RealSpectrum F`, with `x ≤ y ↔ y - x ∈ O`. -/
@[instance_reducible] noncomputable def linearOrder (O : RealSpectrum F) : LinearOrder F :=
  LinearOrder.ofAddSubmonoid O.isPreordering.isPointed O.isSpanning (dec := Classical.decPred _)

/-- Definitional unfolding of `RealSpectrum.linearOrder` via `LinearOrder.ofAddSubmonoid`. -/
theorem linearOrder_def (O : RealSpectrum F) : O.linearOrder =
    LinearOrder.ofAddSubmonoid O.isPreordering.isPointed O.isSpanning
      (dec := Classical.decPred _) := rfl

/-- Order characterization for `O.linearOrder`: `x ≤ y` if and only if `y - x ∈ O`. -/
theorem linearOrder_le_iff (O : RealSpectrum F) {x y : F} : O.linearOrder.le x y ↔ y - x ∈ O := .rfl

/-- Nonnegativity characterization for `O.linearOrder`: `0 ≤ x` if and only if `x ∈ O`. -/
theorem linearOrder_nonneg_iff (O : RealSpectrum F) {x : F} : O.linearOrder.le 0 x ↔ x ∈ O := by
  change x - 0 ∈ O ↔ x ∈ O; rw [sub_zero]

/-- Strict positivity characterization for `O.linearOrder`: `0 < x` iff `x ∈ O` and `x ≠ 0`. -/
theorem linearOrder_pos_iff (O : RealSpectrum F) {x : F} :
    O.linearOrder.lt 0 x ↔ x ∈ O ∧ x ≠ 0 := by
  let _ := O.linearOrder; change 0 < x ↔ x ∈ O ∧ x ≠ 0; rw [lt_iff_le_and_ne, ne_comm]
  exact and_congr_left' O.linearOrder_nonneg_iff

/-- Equipped with `O.linearOrder`, a field `F` is a strictly ordered ring. -/
theorem isStrictOrderedRing (O : RealSpectrum F) :
    @IsStrictOrderedRing F _ O.linearOrder.toPartialOrder := by
  let _ := O.linearOrder; have := IsOrderedRing.ofSubsemiring O.isPreordering.isPointed
  infer_instance

/-- Rebuilding a point of `RealSpectrum F` from `O.linearOrder` recovers `O`. -/
@[simp] theorem ofLinearOrder_linearOrder (O : RealSpectrum F) :
    @ofLinearOrder F _ O.linearOrder (isStrictOrderedRing O) = O :=
  let _ := O.linearOrder; have := isStrictOrderedRing O
  ext fun _ ↦ mem_ofLinearOrder_iff.trans O.linearOrder_nonneg_iff

/-- Multiplicative sign homomorphism `Fˣ →* ℤˣ` of a field ordering `O : RealSpectrum F`. -/
noncomputable def signHom (O : RealSpectrum F) : Fˣ →* ℤˣ where
  toFun u := let _ := Classical.propDecidable ((u : F) ∈ O); if (u : F) ∈ O then 1 else -1
  map_one' := by simp
  map_mul' u v := by
    have hnot (w : Fˣ) : (w : F) ∉ O ↔ -(w : F) ∈ O := by
      simp [RealSpectrum.notMem_iff, O.supportIdeal.eq_bot_of_prime, w.ne_zero]
    by_cases hu : (u : F) ∈ O <;> by_cases hv : (v : F) ∈ O
    · simp [hu, hv, show (u : F) * (v : F) ∈ O from O.asSubsemiring.mul_mem hu hv]
    · simpa [hu, hv] using
        (hnot (u * v)).mpr (by simpa using O.asSubsemiring.mul_mem hu ((hnot v).mp hv))
    · simpa [hu, hv] using
        (hnot (u * v)).mpr (by simpa using O.asSubsemiring.mul_mem ((hnot u).mp hu) hv)
    · simp [hu, hv, show (u : F) * (v : F) ∈ O by
        simpa using O.asSubsemiring.mul_mem ((hnot u).mp hu) ((hnot v).mp hv)]

/-- Definitional formula for `RealSpectrum.signHom`: `1` on `u ∈ O` and `-1` otherwise. -/
theorem signHom_def (O : RealSpectrum F) (u : Fˣ) :
    O.signHom u = (let _ := Classical.propDecidable ((u : F) ∈ O); if (u : F) ∈ O then 1 else -1) :=
  rfl

/-- `O.signHom u = 1` if and only if `(u : F) ∈ O`. -/
@[simp, grind =] theorem signHom_eq_one_iff (O : RealSpectrum F) (u : Fˣ) :
    O.signHom u = 1 ↔ (u : F) ∈ O := by
  rw [signHom_def]; split_ifs with h <;> simp [h, show (-1 : ℤˣ) ≠ 1 by decide]
end FieldOrder
end PaperLib.RealSpectrum

namespace Subring

section OrderConvex
variable {F : Type*} [Field F] [LinearOrder F]

/-- A subring `A` of a linearly ordered field `F` is *order-convex* if `(A : Set F)` is an
order-connected (`Set.OrdConnected`) subset of `F`. -/
def IsOrderConvex (A : Subring F) : Prop := (A : Set F).OrdConnected

/-- Definitional unfolding of `Subring.IsOrderConvex` as `Set.OrdConnected` of the carrier. -/
theorem isOrderConvex_def (A : Subring F) : A.IsOrderConvex = (A : Set F).OrdConnected := rfl

/-- Elementwise characterization of `Subring.IsOrderConvex`. -/
@[simp, grind =] theorem isOrderConvex_iff {A : Subring F} :
    A.IsOrderConvex ↔ ∀ ⦃a b x : F⦄, a ∈ A → b ∈ A → a ≤ x → x ≤ b → x ∈ A :=
  ⟨fun h _ _ _ ha hb hax hxb ↦ h.out ha hb ⟨hax, hxb⟩,
   fun h ↦ ⟨fun _ ha _ hb _ hx ↦ h ha hb hx.1 hx.2⟩⟩
end OrderConvex

section OrderConvexValuation
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- A subring `A` of a strictly ordered field `F` is order-convex if and only if `|x| ≤ |y|` and
`y ∈ A` imply `x ∈ A` for all `x, y : F`. -/
theorem isOrderConvex_iff_mem_of_abs_le {A : Subring F} :
    A.IsOrderConvex ↔ ∀ ⦃x y : F⦄, |x| ≤ |y| → y ∈ A → x ∈ A := by
  refine ⟨fun hA x y hxy hy ↦ ?_, fun h ↦ isOrderConvex_iff.mpr fun a b x ha hb hax hxb ↦ ?_⟩
  · have hy_abs : |y| ∈ A := by
      rcases abs_cases y with ⟨heq, -⟩ | ⟨heq, -⟩
      · rwa [heq]
      · rw [heq]; exact A.neg_mem hy
    exact isOrderConvex_iff.mp hA (A.neg_mem hy_abs) hy_abs (abs_le.mp hxy).1 (abs_le.mp hxy).2
  · have habs : |x| ≤ max |a| |b| := abs_le.mpr
      ⟨(neg_le_neg (le_max_of_le_left (neg_le_abs a))).trans (by simpa using hax),
       hxb.trans ((le_abs_self b).trans (le_max_right _ _))⟩
    rcases max_choice |a| |b| with hm | hm <;> rw [hm] at habs
    · exact h habs ha
    · exact h habs hb

/-- Every order-convex subring `A` of a strictly ordered field `F` satisfies the valuation subring
dichotomy `x ∈ A ∨ x⁻¹ ∈ A` for every `x : F`. -/
theorem IsOrderConvex.mem_or_inv_mem {A : Subring F} (hA : A.IsOrderConvex) (x : F) :
    x ∈ A ∨ x⁻¹ ∈ A := by
  rcases le_or_gt |x| 1 with hx | hx
  · exact .inl (isOrderConvex_iff_mem_of_abs_le.mp hA (by simpa using hx) A.one_mem)
  · refine .inr (isOrderConvex_iff_mem_of_abs_le.mp hA ?_ A.one_mem)
    rw [abs_inv, abs_one]
    exact inv_le_one_of_one_le₀ hx.le

/-- The `ValuationSubring F` formed by an order-convex subring `A` of a strictly ordered field
`F`. -/
def IsOrderConvex.toValuationSubring {A : Subring F} (hA : A.IsOrderConvex) :
    ValuationSubring F where
  toSubring := A
  mem_or_inv_mem' := hA.mem_or_inv_mem

/-- The underlying subring of `hA.toValuationSubring` is `A`. -/
theorem IsOrderConvex.toValuationSubring_def {A : Subring F} (hA : A.IsOrderConvex) :
    hA.toValuationSubring.toSubring = A := rfl

/-- Membership in `hA.toValuationSubring` coincides with membership in `A`. -/
@[simp, grind =] theorem IsOrderConvex.mem_toValuationSubring_iff {A : Subring F}
    (hA : A.IsOrderConvex) {x : F} : x ∈ hA.toValuationSubring ↔ x ∈ A := .rfl
end OrderConvexValuation
end Subring

namespace ValuationSubring

section Defs
variable {F : Type*} [Field F] [LinearOrder F]

/-- A valuation subring `V` of a linearly ordered field `F` is *order-convex* if `(V : Set F)` is an
order-connected (`Set.OrdConnected`) subset of `F`. -/
def IsOrderConvex (V : ValuationSubring F) : Prop := (V : Set F).OrdConnected

/-- Definitional unfolding of `ValuationSubring.IsOrderConvex` as `Set.OrdConnected`. -/
theorem isOrderConvex_def (V : ValuationSubring F) : V.IsOrderConvex = (V : Set F).OrdConnected :=
  rfl

/-- Elementwise characterization of `ValuationSubring.IsOrderConvex`. -/
@[simp, grind =] theorem isOrderConvex_iff {V : ValuationSubring F} :
    V.IsOrderConvex ↔ ∀ ⦃a b x : F⦄, a ∈ V → b ∈ V → a ≤ x → x ≤ b → x ∈ V :=
  ⟨fun h _ _ _ ha hb hax hxb ↦ h.out ha hb ⟨hax, hxb⟩,
   fun h ↦ ⟨fun _ ha _ hb _ hx ↦ h ha hb hx.1 hx.2⟩⟩

/-- Downward closure of an order-convex valuation subring on nonnegative elements. -/
theorem IsOrderConvex.mem_of_nonneg_le {V : ValuationSubring F} (hV : V.IsOrderConvex) {x y : F}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ∈ V) : x ∈ V :=
  isOrderConvex_iff.mp hV V.zero_mem hy hx hxy
end Defs
end ValuationSubring

namespace Subring

/-- The `ValuationSubring F` formed by an order-convex subring `A` of a strictly ordered field `F`
is order-convex. -/
theorem IsOrderConvex.isOrderConvex_toValuationSubring {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {A : Subring F} (hA : A.IsOrderConvex) :
    hA.toValuationSubring.IsOrderConvex := hA
end Subring

namespace ValuationSubring

section ArchimedeanDef
variable (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- The *Archimedean (finite-element) valuation subring* `𝒪_arch(F) = {x : F | ∃ n : ℕ, |x| ≤ n}`
of a strictly ordered field `F`. -/
def archimedean : ValuationSubring F where
  carrier := {x : F | ∃ n : ℕ, |x| ≤ n}
  mul_mem' := fun ⟨m, hm⟩ ⟨n, hn⟩ ↦ ⟨m * n, by
    rw [abs_mul, Nat.cast_mul]; exact mul_le_mul hm hn (abs_nonneg _) (Nat.cast_nonneg m)⟩
  one_mem' := ⟨1, by simp⟩
  add_mem' := fun ⟨m, hm⟩ ⟨n, hn⟩ ↦ ⟨m + n, by
    rw [Nat.cast_add]; exact (abs_add_le _ _).trans (add_le_add hm hn)⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := fun ⟨n, hn⟩ ↦ ⟨n, by simpa only [abs_neg] using hn⟩
  mem_or_inv_mem' x := by
    by_cases hx : ∃ n : ℕ, |x| ≤ n; · exact .inl hx
    push Not at hx; exact .inr ⟨1, by
      rw [abs_inv, Nat.cast_one]; exact inv_le_one_of_one_le₀ (by simpa using (hx 1).le)⟩

/-- Carrier characterization of `ValuationSubring.archimedean F`. -/
theorem archimedean_def :
    ((archimedean F : ValuationSubring F) : Set F) = {x : F | ∃ n : ℕ, |x| ≤ n} := rfl
variable {F}
/-- Membership criterion for `ValuationSubring.archimedean F`: `|x|` is bounded by some `n : ℕ`. -/
@[simp, grind =] theorem mem_archimedean_iff {x : F} : x ∈ archimedean F ↔ ∃ n : ℕ, |x| ≤ n := .rfl

/-- An element of `ValuationSubring.archimedean F` lies in its maximal ideal iff it is
infinitesimal (`∀ n : ℕ, n ≠ 0 → |(x : F)| < (n : F)⁻¹`). -/
theorem mem_maximalIdeal_archimedean_iff {x : archimedean F} :
    x ∈ IsLocalRing.maximalIdeal (archimedean F) ↔ ∀ n : ℕ, n ≠ 0 → |(x : F)| < (n : F)⁻¹ := by
  rw [IsLocalRing.mem_maximalIdeal, _root_.mem_nonunits_iff]
  refine ⟨fun hnu n hn0 ↦ ?_, fun hinf ⟨u, hu⟩ ↦ ?_⟩
  · have hn_pos : (0 : F) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    by_contra hge; push Not at hge
    have hx0 : (x : F) ≠ 0 := fun h0 ↦ (inv_pos.mpr hn_pos).not_ge (by simpa [h0] using hge)
    exact hnu (.of_mul_eq_one ⟨(x : F)⁻¹, ⟨n, (abs_inv (x : F)).trans_le
      ((inv_le_comm₀ hn_pos (abs_pos.mpr hx0)).mp hge)⟩⟩ (Subtype.ext (mul_inv_cancel₀ hx0)))
  · have hx0 : (x : F) ≠ 0 := congrArg Subtype.val hu ▸ fun h0 ↦ u.ne_zero (Subtype.ext h0)
    obtain ⟨n, hn⟩ := ((u⁻¹ : (archimedean F)ˣ) : archimedean F).property
    rw [show (((u⁻¹ : (archimedean F)ˣ) : archimedean F) : F) = ((u : archimedean F) : F)⁻¹ from
      map_units_inv (archimedean F).subtype u, congrArg Subtype.val hu, abs_inv] at hn
    exact (Nat.lt_succ_self n).not_ge <| Nat.cast_le.mp <|
      (((lt_inv_comm₀ (Nat.cast_pos.mpr (Nat.succ_pos n)) (abs_pos.mpr hx0)).mpr
        (hinf (n + 1) (Nat.succ_ne_zero n))).trans_le hn).le
end ArchimedeanDef

section Characterization
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {V : ValuationSubring F}

/-- Equivalence (`List.TFAE`) characterizing order-convex valuation subrings `V ⊆ F`. -/
theorem isOrderConvex_tfae (V : ValuationSubring F) :
    List.TFAE
      [V.IsOrderConvex, ∀ ⦃x y : F⦄, 0 ≤ x → x ≤ y → y ∈ V → x ∈ V,
       ∀ ⦃x y : F⦄, |x| ≤ |y| → V.valuation x ≤ V.valuation y,
       (Subtype.val '' (IsLocalRing.maximalIdeal V : Set V)).OrdConnected,
       ∀ m : V, m ∈ IsLocalRing.maximalIdeal V → |(m : F)| < 1,
       ∀ m : V, m ∈ IsLocalRing.maximalIdeal V → (0 : F) < 1 + (m : F)] := by
  tfae_have 1 → 2 := fun hV _ _ hx hxy hy ↦ hV.mem_of_nonneg_le hx hxy hy
  tfae_have 2 → 3 := fun h x y hxy ↦ by
    rcases eq_or_ne y 0 with rfl | hy0
    · simp [abs_eq_zero.mp (le_antisymm (by simpa using hxy) (abs_nonneg x))]
    · have habs : |x / y| ∈ V := h (abs_nonneg _)
        ((abs_div x y).trans_le ((div_le_one₀ (abs_pos.mpr hy0)).mpr hxy)) V.one_mem
      have hdiv : x / y ∈ V := by
        rcases abs_cases (x / y) with ⟨heq, -⟩ | ⟨heq, -⟩
        · rwa [heq] at habs
        · rw [heq] at habs; simpa using V.neg_mem _ habs
      exact (div_le_one₀ ((Valuation.pos_iff V.valuation).mpr hy0)).mp
        (map_div₀ V.valuation x y ▸ (V.valuation_le_one_iff _).mpr hdiv)
  tfae_have 3 → 4 := fun hval ↦ ⟨fun a ha b hb x hx ↦ by
    rcases ha with ⟨ma, hma, rfl⟩; rcases hb with ⟨mb, hmb, rfl⟩
    have habs : |x| ≤ max |(ma : F)| |(mb : F)| := abs_le.mpr
      ⟨(neg_le_neg (le_max_of_le_left (neg_le_abs _))).trans (by simpa using hx.1),
       hx.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
    rcases max_choice |(ma : F)| |(mb : F)| with hm | hm <;> rw [hm] at habs
    · have hv := (hval habs).trans_lt ((V.valuation_lt_one_iff ma).mp hma)
      exact ⟨⟨x, (V.valuation_le_one_iff x).mp hv.le⟩, (V.valuation_lt_one_iff _).mpr hv, rfl⟩
    · have hv := (hval habs).trans_lt ((V.valuation_lt_one_iff mb).mp hmb)
      exact ⟨⟨x, (V.valuation_le_one_iff x).mp hv.le⟩, (V.valuation_lt_one_iff _).mpr hv, rfl⟩⟩
  tfae_have 4 → 5 := fun hconn m hm ↦ by
    by_contra hge; push Not at hge
    have h1 : (1 : F) ∈ Subtype.val '' (IsLocalRing.maximalIdeal V : Set V) := by
      rcases le_or_gt 0 (m : F) with hnn | hneg
      · exact hconn.out ⟨0, Ideal.zero_mem _, rfl⟩ ⟨m, hm, rfl⟩
          ⟨zero_le_one, by rwa [abs_of_nonneg hnn] at hge⟩
      · exact hconn.out ⟨0, Ideal.zero_mem _, rfl⟩ ⟨-m, (IsLocalRing.maximalIdeal V).neg_mem hm,
          rfl⟩ ⟨zero_le_one, by rwa [abs_of_neg hneg] at hge⟩
    rcases h1 with ⟨u, hu_max, hu1⟩; have hu_eq : u = 1 := Subtype.ext hu1
    exact (IsLocalRing.mem_maximalIdeal (1 : V)).mp (hu_eq ▸ hu_max) isUnit_one
  tfae_have 5 → 6 := fun h m hm ↦ by
    linarith [(le_abs_self (-(m : F))).trans_lt
      (by simpa using h (-m) ((IsLocalRing.maximalIdeal V).neg_mem hm))]
  tfae_have 6 → 1 := fun h ↦ by
    have hnn : ∀ ⦃x y : F⦄, 0 ≤ x → x ≤ y → y ∈ V → x ∈ V := fun x y hx hxy hy ↦ by
      by_contra hxV; have hx_pos : 0 < x := hx.lt_of_ne' fun h0 ↦ hxV (h0 ▸ V.zero_mem)
      have hinv_max : (⟨x⁻¹, (V.mem_or_inv_mem x).resolve_left hxV⟩ : V) ∈
          IsLocalRing.maximalIdeal V := by
        rw [IsLocalRing.mem_maximalIdeal, _root_.mem_nonunits_iff]; rintro ⟨u, hu_eq⟩
        have hx_eq : (((u⁻¹ : Vˣ) : V) : F) = x :=
          (map_units_inv V.subtype u).trans (by
            rw [show V.subtype u = x⁻¹ from congrArg Subtype.val hu_eq, inv_inv])
        exact hxV (hx_eq ▸ ((u⁻¹ : Vˣ) : V).property)
      have hpos : (0 : F) < 1 - y * x⁻¹ := by
        simpa [sub_eq_add_neg] using h _ (Ideal.mul_mem_left _ (-⟨y, hy⟩) hinv_max)
      have hlt1 : y * x⁻¹ < 1 := by linarith
      exact (by simpa [inv_mul_cancel_right₀ hx_pos.ne'] using
        mul_lt_mul_of_pos_right hlt1 hx_pos : y < x).not_ge hxy
    exact isOrderConvex_iff.mpr fun a b x ha hb hax hxb ↦ by
      simpa using V.add_mem a (x - a) ha
        (hnn (sub_nonneg.mpr hax) (sub_le_sub_right hxb a) (V.toSubring.sub_mem hb ha))
  tfae_finish

/-- Downward-closure characterization of `V.IsOrderConvex` on `F_{≥ 0}`. -/
theorem isOrderConvex_iff_mem_of_nonneg_le :
    V.IsOrderConvex ↔ ∀ ⦃x y : F⦄, 0 ≤ x → x ≤ y → y ∈ V → x ∈ V := (isOrderConvex_tfae V).out 1 2

/-- Valuation-monotonicity characterization of `V.IsOrderConvex`. -/
theorem isOrderConvex_iff_valuation_le_of_abs_le :
    V.IsOrderConvex ↔ ∀ ⦃x y : F⦄, |x| ≤ |y| → V.valuation x ≤ V.valuation y :=
  (isOrderConvex_tfae V).out 1 3

/-- Maximal-ideal order-convexity characterization of `V.IsOrderConvex`. -/
theorem isOrderConvex_iff_ordConnected_maximalIdeal :
    V.IsOrderConvex ↔ (Subtype.val '' (IsLocalRing.maximalIdeal V : Set V)).OrdConnected :=
  (isOrderConvex_tfae V).out 1 4

/-- Unit-ball maximal-ideal characterization of `V.IsOrderConvex`. -/
theorem isOrderConvex_iff_abs_lt_one_maximalIdeal :
    V.IsOrderConvex ↔ ∀ m : V, m ∈ IsLocalRing.maximalIdeal V → |(m : F)| < 1 :=
  (isOrderConvex_tfae V).out 1 5

/-- Principal-unit positivity characterization `1 + 𝔪_V ⊆ F_{> 0}` of `V.IsOrderConvex`. -/
theorem isOrderConvex_iff_one_add_pos_maximalIdeal :
    V.IsOrderConvex ↔ ∀ m : V, m ∈ IsLocalRing.maximalIdeal V → (0 : F) < 1 + (m : F) :=
  (isOrderConvex_tfae V).out 1 6

/-- Unit-interval characterization `Set.Icc (0 : F) 1 ⊆ V` of `V.IsOrderConvex`. -/
theorem isOrderConvex_iff_Icc_zero_one_subset :
    V.IsOrderConvex ↔ Set.Icc (0 : F) 1 ⊆ V := by
  refine ⟨fun hV x hx ↦ isOrderConvex_iff.mp hV V.zero_mem V.one_mem hx.1 hx.2, fun hIcc ↦ ?_⟩
  refine isOrderConvex_iff_mem_of_nonneg_le.mpr fun x y hx hxy hy ↦ ?_
  rcases eq_or_ne y 0 with rfl | hy0
  · exact (le_antisymm hxy hx).symm ▸ V.zero_mem
  · have hy_pos : 0 < y := (hx.trans hxy).lt_of_ne' hy0
    have hdiv : x / y ∈ V := hIcc ⟨div_nonneg hx hy_pos.le, (div_le_one hy_pos).mpr hxy⟩
    exact (div_mul_cancel₀ x hy0) ▸ V.mul_mem _ _ hdiv hy

/-- Monotonicity of `V.valuation` with respect to absolute value under `V.IsOrderConvex`. -/
theorem IsOrderConvex.valuation_le_of_abs_le (hV : V.IsOrderConvex) {x y : F} (hxy : |x| ≤ |y|) :
    V.valuation x ≤ V.valuation y := isOrderConvex_iff_valuation_le_of_abs_le.mp hV hxy

/-- Order-convexity in `F` of `Subtype.val '' (IsLocalRing.maximalIdeal V : Set V)`. -/
theorem IsOrderConvex.ordConnected_image_maximalIdeal (hV : V.IsOrderConvex) :
    (Subtype.val '' (IsLocalRing.maximalIdeal V : Set V)).OrdConnected :=
  isOrderConvex_iff_ordConnected_maximalIdeal.mp hV

/-- Every element of the maximal ideal of an order-convex valuation subring has `|m| < 1`. -/
theorem IsOrderConvex.abs_lt_one_of_mem_maximalIdeal (hV : V.IsOrderConvex) {m : V}
    (hm : m ∈ IsLocalRing.maximalIdeal V) : |(m : F)| < 1 :=
  isOrderConvex_iff_abs_lt_one_maximalIdeal.mp hV m hm

/-- Every `m ∈ 𝔪_V` in an order-convex valuation subring satisfies `0 < 1 + m` in `F`. -/
theorem IsOrderConvex.one_add_pos_of_mem_maximalIdeal (hV : V.IsOrderConvex) {m : V}
    (hm : m ∈ IsLocalRing.maximalIdeal V) : (0 : F) < 1 + (m : F) :=
  isOrderConvex_iff_one_add_pos_maximalIdeal.mp hV m hm

namespace IsOrderConvex

/-- The induced point in `RealSpectrum (IsLocalRing.ResidueField V)` associated with an order-convex
valuation subring `V ⊆ F`. -/
def residueRealSpectrum (hV : V.IsOrderConvex) : RealSpectrum (IsLocalRing.ResidueField V) where
  asSubsemiring :=
    { carrier := {z | ∃ u : V, 0 ≤ (u : F) ∧ IsLocalRing.residue V u = z}
      zero_mem' := ⟨0, le_rfl, map_zero _⟩, one_mem' := ⟨1, zero_le_one, map_one _⟩
      add_mem' := fun ⟨u, hu, hu_eq⟩ ⟨v, hv, hv_eq⟩ ↦
        ⟨u + v, add_nonneg hu hv, by rw [map_add, hu_eq, hv_eq]⟩
      mul_mem' := fun ⟨u, hu, hu_eq⟩ ⟨v, hv, hv_eq⟩ ↦
        ⟨u * v, mul_nonneg hu hv, by rw [map_mul, hu_eq, hv_eq]⟩ }
  isOrdering := by
    refine ({ mem_of_isSquare := ?_, neg_one_notMem := ?_ } :
      Subsemiring.IsPreordering _).isOrdering_of_isSpanning
        (Subsemiring.isSpanning_def.mpr fun z ↦ ?_)
    · rintro z ⟨y, rfl⟩; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨a * a, mul_self_nonneg (a : F), map_mul _ a a⟩
    · rintro ⟨u, hu, heq⟩
      have hmem : u + 1 ∈ IsLocalRing.maximalIdeal V := by
        rw [← IsLocalRing.residue_eq_zero_iff, map_add, map_one, heq, neg_add_cancel]
      have hm : -(1 + u) ∈ IsLocalRing.maximalIdeal V := by
        simpa [add_comm] using (IsLocalRing.maximalIdeal V).neg_mem hmem
      have : 1 + ((-(1 + u) : V) : F) = -(u : F) := by change 1 + -(1 + (u : F)) = -(u : F); ring
      linarith [hV.one_add_pos_of_mem_maximalIdeal hm]
    · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact (le_total 0 (a : F)).imp (fun ha ↦ ⟨a, ha, rfl⟩)
        (fun ha ↦ ⟨-a, neg_nonneg.mpr ha, map_neg (IsLocalRing.residue V) a⟩)

/-- Carrier formula for `hV.residueRealSpectrum` as the residue image of `V ∩ F_{≥ 0}`. -/
theorem residueRealSpectrum_def (hV : V.IsOrderConvex) :
    (hV.residueRealSpectrum : Set (IsLocalRing.ResidueField V)) =
      {z | ∃ u : V, 0 ≤ (u : F) ∧ IsLocalRing.residue V u = z} := rfl

/-- Membership criterion for `hV.residueRealSpectrum`. -/
@[simp, grind =] theorem mem_residueRealSpectrum_iff (hV : V.IsOrderConvex)
    {z : IsLocalRing.ResidueField V} :
    z ∈ hV.residueRealSpectrum ↔ ∃ u : V, 0 ≤ (u : F) ∧ IsLocalRing.residue V u = z := .rfl

/-- The induced `LinearOrder` on `IsLocalRing.ResidueField V` when `V` is order-convex in `F`. -/
@[instance_reducible] noncomputable def residueLinearOrder (hV : V.IsOrderConvex) :
    LinearOrder (IsLocalRing.ResidueField V) := hV.residueRealSpectrum.linearOrder

/-- Definitional unfolding of `hV.residueLinearOrder` as `hV.residueRealSpectrum.linearOrder`. -/
theorem residueLinearOrder_def (hV : V.IsOrderConvex) :
    hV.residueLinearOrder = hV.residueRealSpectrum.linearOrder := rfl

/-- Equipped with `hV.residueLinearOrder`, `IsLocalRing.ResidueField V` is a strictly ordered ring.
-/
theorem isStrictOrderedRing_residueField (hV : V.IsOrderConvex) :
    @IsStrictOrderedRing (IsLocalRing.ResidueField V) _ hV.residueLinearOrder.toPartialOrder :=
  hV.residueRealSpectrum.isStrictOrderedRing

/-- Nonnegativity criterion `0 ≤ π_V(a) ↔ ∃ u : V, 0 ≤ u ∧ π_V(u) = π_V(a)` in the residue order.
-/
theorem residue_nonneg_iff (hV : V.IsOrderConvex) (a : V) :
    hV.residueLinearOrder.le 0 (IsLocalRing.residue V a) ↔
      ∃ u : V, 0 ≤ (u : F) ∧ IsLocalRing.residue V u = IsLocalRing.residue V a :=
  hV.residueRealSpectrum.linearOrder_nonneg_iff

/-- Monotonicity of `IsLocalRing.residue V` with respect to `hV.residueLinearOrder`. -/
theorem monotone_residue (hV : V.IsOrderConvex) :
    @Monotone V (IsLocalRing.ResidueField V) inferInstance
      hV.residueLinearOrder.toPartialOrder.toPreorder (IsLocalRing.residue V) := fun a b hab ↦ by
  change IsLocalRing.residue V b - IsLocalRing.residue V a ∈ hV.residueRealSpectrum
  exact (map_sub (IsLocalRing.residue V) b a).symm ▸ ⟨b - a, sub_nonneg.mpr hab, rfl⟩

/-- Strict positivity criterion `0 < π_V(a) ↔ IsUnit a ∧ 0 < (a : F)` in the residue order. -/
theorem residue_pos_iff (hV : V.IsOrderConvex) (a : V) :
    hV.residueLinearOrder.lt 0 (IsLocalRing.residue V a) ↔ IsUnit a ∧ 0 < (a : F) := by
  rw [residueLinearOrder_def, RealSpectrum.linearOrder_pos_iff, mem_residueRealSpectrum_iff]
  refine ⟨?_, fun ⟨ha_unit, ha_pos⟩ ↦ ⟨⟨a, ha_pos.le, rfl⟩,
    by rwa [ne_eq, IsLocalRing.residue_eq_zero_iff, IsLocalRing.notMem_maximalIdeal]⟩⟩
  rintro ⟨⟨u, hu_nn, hu_eq⟩, hne0⟩
  have ha_unit : IsUnit a := by
    rwa [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff]
  have hdiff : u - a ∈ IsLocalRing.maximalIdeal V := by
    rwa [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
  rcases le_or_gt (a : F) 0 with ha_le | ha_gt
  · exfalso; have ha_neg : (a : F) < 0 := ha_le.lt_of_ne fun h0 ↦
      hne0 (by rw [show a = 0 from Subtype.ext h0, map_zero])
    obtain ⟨v, rfl⟩ := ha_unit
    have hpos' := hV.one_add_pos_of_mem_maximalIdeal (Ideal.mul_mem_left _ (↑v⁻¹ : V) hdiff)
    have hv_inv : ((v : V) : F) * ((↑v⁻¹ : V) : F) = 1 := congrArg Subtype.val v.mul_inv
    have hu_eq_prod : (u : F) = ((v : V) : F) * (1 + ((↑v⁻¹ * (u - v) : V) : F)) := by
      change (u : F) = ((v : V) : F) * (1 + ((↑v⁻¹ : V) : F) * ((u : F) - ((v : V) : F)))
      linear_combination -((u : F) - ((v : V) : F)) * hv_inv
    exact (mul_neg_of_neg_of_pos ha_neg hpos').not_ge (hu_eq_prod ▸ hu_nn)
  · exact ⟨ha_unit, ha_gt⟩

/-- Uniqueness of the compatible `LinearOrder` on `IsLocalRing.ResidueField V` making
`IsLocalRing.residue V` monotone. -/
theorem residueLinearOrder_unique (hV : V.IsOrderConvex)
    (o : LinearOrder (IsLocalRing.ResidueField V))
    (ho : @IsOrderedRing (IsLocalRing.ResidueField V) _ o.toPartialOrder)
    (hmono : @Monotone V (IsLocalRing.ResidueField V) inferInstance o.toPartialOrder.toPreorder
      (IsLocalRing.residue V)) : o = hV.residueLinearOrder := by
  apply LinearOrder.toPartialOrder_injective; ext x y
  have hcone : ∀ z : IsLocalRing.ResidueField V, o.le 0 z ↔ z ∈ hV.residueRealSpectrum := fun z ↦
    ⟨fun hz ↦ by
      by_contra hnz
      rcases (hV.residueRealSpectrum.mem_or_neg_mem z).resolve_left hnz with ⟨u, hu_nn, hu_eq⟩
      have hmu : o.le 0 (-z) := by simpa [hu_eq] using hmono (show (0 : V) ≤ u from hu_nn)
      let _ := o; exact hnz (le_antisymm (neg_nonneg.mp hmu) hz ▸
        hV.residueRealSpectrum.asSubsemiring.zero_mem),
     fun ⟨u, hu_nn, hu_eq⟩ ↦ by simpa [hu_eq] using hmono (show (0 : V) ≤ u from hu_nn)⟩
  let _ := o; have _ : IsStrictOrderedRing (IsLocalRing.ResidueField V) := inferInstance
  exact sub_nonneg.symm.trans (hcone (y - x))
end IsOrderConvex

/-- `ValuationSubring.archimedean F` is the minimum order-convex valuation subring of `F`. -/
theorem archimedean_le {V : ValuationSubring F} (hV : V.IsOrderConvex) : archimedean F ≤ V :=
  fun _ ⟨n, hn⟩ ↦ isOrderConvex_iff.mp hV (V.neg_mem _ (natCast_mem V n)) (natCast_mem V n)
    (abs_le.mp hn).1 (abs_le.mp hn).2

/-- Order-convex valuation subrings of a strictly ordered field `F` are totally ordered by
inclusion. -/
theorem isOrderConvex_total {V₁ V₂ : ValuationSubring F} (h₁ : V₁.IsOrderConvex)
    (h₂ : V₂.IsOrderConvex) : V₁ ≤ V₂ ∨ V₂ ≤ V₁ := by
  by_cases h12 : V₁ ≤ V₂; · exact .inl h12
  rw [le_iff_mem_imp_mem] at h12; push Not at h12
  obtain ⟨x, hx₁, hx₂⟩ := h12
  refine .inr fun y hy₂ ↦ ?_
  have hle : |y| ≤ |x| := by
    by_contra hgt; push Not at hgt
    exact hx₂ (Subring.isOrderConvex_iff_mem_of_abs_le.mp h₂ hgt.le hy₂)
  exact Subring.isOrderConvex_iff_mem_of_abs_le.mp h₁ hle hx₁
end Characterization

section ArchimedeanProperties
variable (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- `ValuationSubring.archimedean F` is order-convex in `F`. -/
theorem isOrderConvex_archimedean : (archimedean F).IsOrderConvex :=
  isOrderConvex_iff_mem_of_nonneg_le.mpr fun _ y hx hxy ⟨n, hn⟩ ↦
    ⟨n, (abs_of_nonneg hx).trans_le (hxy.trans ((le_abs_self y).trans hn))⟩

/-- Equipped with its induced residue ordering, `IsLocalRing.ResidueField (archimedean F)` is
Archimedean. -/
theorem archimedean_residueField :
    @Archimedean (IsLocalRing.ResidueField (archimedean F)) _
      (isOrderConvex_archimedean F).residueLinearOrder.toPartialOrder := by
  let _ := (isOrderConvex_archimedean F).residueLinearOrder
  have _ := (isOrderConvex_archimedean F).isStrictOrderedRing_residueField
  refine archimedean_iff_nat_lt.mpr fun z ↦ ?_
  obtain ⟨a, rfl⟩ : ∃ a : archimedean F, IsLocalRing.residue (archimedean F) a = z :=
    Ideal.Quotient.mk_surjective z
  obtain ⟨n, hn⟩ := a.property; let u : archimedean F := (n + 1 : ℕ) - a
  have hu1 : (1 : F) ≤ (u : F) := by
    have := (le_abs_self (a : F)).trans hn
    change (1 : F) ≤ ((n + 1 : ℕ) : F) - (a : F); push_cast; linarith
  have hu_pos : (0 : F) < (u : F) := zero_lt_one.trans_le hu1
  have hu_unit : IsUnit u := .of_mul_eq_one ⟨(u : F)⁻¹, ⟨1, by
      rw [abs_inv, abs_of_pos hu_pos, Nat.cast_one]; exact inv_le_one_of_one_le₀ hu1⟩⟩
    (Subtype.ext (mul_inv_cancel₀ hu_pos.ne'))
  have hres_pos := ((isOrderConvex_archimedean F).residue_pos_iff u).mpr ⟨hu_unit, hu_pos⟩
  exact ⟨n + 1, sub_pos.mp ((by simp [u] : IsLocalRing.residue (archimedean F) u =
    ((n + 1 : ℕ) : IsLocalRing.ResidueField (archimedean F)) -
      IsLocalRing.residue (archimedean F) a) ▸ hres_pos)⟩

/-- `ValuationSubring.archimedean F = ⊤` if and only if `F` is Archimedean. -/
@[simp] theorem archimedean_eq_top_iff : archimedean F = ⊤ ↔ Archimedean F := by
  rw [SetLike.ext_iff, archimedean_iff_nat_lt]; simp only [mem_archimedean_iff, mem_top, iff_true]
  exact ⟨fun h x ↦ let ⟨n, hn⟩ := h x
      ⟨n + 1, (le_abs_self x).trans_lt (hn.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self n)))⟩,
    fun h x ↦ let ⟨n, hn⟩ := h |x|; ⟨n, hn.le⟩⟩
end ArchimedeanProperties

end ValuationSubring

end
