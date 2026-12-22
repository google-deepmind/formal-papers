module

public import PaperLib.Order.LinearOrder.Condensation.Basic
public import PaperLib.Order.LinearOrder.Condensation.OrderType

/-!
# Countable Condensation and Condensed Product on Linear Order Types

This module lifts the countable condensation `L ↦ PaperLib.Order.CountableCondensation L` and the
lexicographic product modulo the countable condensation `(M, L) ↦ (M ×ₗ L) / ∼_ω` to
`PaperLib.Order.LinearOrderType.{u}` via `PaperLib.Order.LinearOrderType.map`, establishing
evaluation formulas on representatives, behavior on `0` and `1`, monotonicity under order
embeddability `≤`, and non-degeneracy on nonzero factors.

## Main declarations

- `PaperLib.Order.LinearOrderType.countableCondensation`,
  `PaperLib.Order.LinearOrderType.countableCondensation_def`,
  `PaperLib.Order.LinearOrderType.countableCondensation_mk`,
  `PaperLib.Order.LinearOrderType.countableCondensation_eq_mk_toType`,
  `PaperLib.Order.LinearOrderType.countableCondensation_zero`,
  `PaperLib.Order.LinearOrderType.countableCondensation_one`,
  `PaperLib.Order.LinearOrderType.countableCondensation_mono`
- `PaperLib.Order.LinearOrderType.ccMul`, `PaperLib.Order.LinearOrderType.ccMul_def`,
  `PaperLib.Order.LinearOrderType.ccMul_mk`, `PaperLib.Order.LinearOrderType.ccMul_eq_mk_toType`,
  `PaperLib.Order.LinearOrderType.zero_ccMul`, `PaperLib.Order.LinearOrderType.ccMul_zero`,
  `PaperLib.Order.LinearOrderType.one_ccMul`, `PaperLib.Order.LinearOrderType.ccMul_mono`,
  `PaperLib.Order.LinearOrderType.ccMul_ne_zero`

## References

- J. G. Rosenstein, *Linear Orderings*, Academic Press, 1982, ISBN 978-0-12-597680-0.
- R. Laver, *On Fraïssé's order type conjecture*, Ann. of Math. (2) 93 (1971), 89–111,
  DOI: 10.2307/1970754.
- E. Harzheim, *Ordered Sets*, Springer, 2005, DOI: 10.1007/b104891.
* Jennifer Brown, Ricardo Suárez, *The countable condensation on linear orders*,
  arXiv:2509.14614 (2025) (source licensed under CC BY 4.0).
-/

public section

universe u

namespace PaperLib.Order.LinearOrderType

/-- Countable condensation operator $\sigma \mapsto \sigma / {\sim_\omega}$ on
`PaperLib.Order.LinearOrderType.{u}`, sending `mk L` to
`mk (PaperLib.Order.CountableCondensation L)`. -/
@[expose] noncomputable def countableCondensation : LinearOrderType.{u} → LinearOrderType.{u} :=
  @LinearOrderType.map (fun α _ ↦ PaperLib.Order.CountableCondensation α)
    (fun α _ ↦ PaperLib.Order.instLinearOrderCountableCondensation α)
    (fun e ↦ ⟨PaperLib.OrderIso.countableCondensationCongr e⟩)

/-- Definitional expansion of `PaperLib.Order.LinearOrderType.countableCondensation`. -/
theorem countableCondensation_def :
    countableCondensation.{u} =
      @LinearOrderType.map (fun α _ ↦ PaperLib.Order.CountableCondensation α)
        (fun α _ ↦ PaperLib.Order.instLinearOrderCountableCondensation α)
        (fun e ↦ ⟨PaperLib.OrderIso.countableCondensationCongr e⟩) :=
  rfl

/-- `PaperLib.Order.LinearOrderType.countableCondensation` sends `mk L` to
`mk (PaperLib.Order.CountableCondensation L)`. -/
@[simp, grind =]
theorem countableCondensation_mk (L : Type u) [LinearOrder L] :
    (mk L).countableCondensation = mk (PaperLib.Order.CountableCondensation L) :=
  rfl

/-- Representative-carrier formula for
`PaperLib.Order.LinearOrderType.countableCondensation`. -/
theorem countableCondensation_eq_mk_toType (σ : LinearOrderType.{u}) :
    σ.countableCondensation = mk (PaperLib.Order.CountableCondensation σ.ToType) := by
  conv_lhs => rw [← mk_toType σ]
  rfl

/-- The countable condensation of `0` is `0`. -/
@[simp]
theorem countableCondensation_zero :
    (0 : LinearOrderType.{u}).countableCondensation = 0 :=
  mk_eq_zero_of_isEmpty (PaperLib.Order.CountableCondensation PEmpty.{u + 1})

/-- The countable condensation of `1` is `1`. -/
@[simp]
theorem countableCondensation_one :
    (1 : LinearOrderType.{u}).countableCondensation = 1 := by
  rw [one_def, countableCondensation_mk]
  exact mk_eq.mpr
    (PaperLib.Order.nonempty_countableCondensation_orderIso_punit.{u, u} (L := PUnit.{u + 1}))

/-- `PaperLib.Order.LinearOrderType.countableCondensation` is monotone with respect to order
embeddability `≤`. -/
@[gcongr]
theorem countableCondensation_mono {σ τ : LinearOrderType.{u}} (h : σ ≤ τ) :
    σ.countableCondensation ≤ τ.countableCondensation := by
  induction σ, τ using ind₂ with | mk L₁ L₂ =>
  obtain ⟨f⟩ := mk_le_mk_iff.mp h
  exact mk_le_mk_iff.mpr ⟨PaperLib.OrderEmbedding.countableCondensationMap f⟩

/-- Multiplication modulo the countable condensation on `PaperLib.Order.LinearOrderType.{u}`:
$\sigma \cdot_\omega \tau := (\sigma \cdot \tau) / {\sim_\omega}$. -/
@[expose] noncomputable def ccMul (σ τ : LinearOrderType.{u}) : LinearOrderType.{u} :=
  (σ * τ).countableCondensation

/-- Definitional expansion of `PaperLib.Order.LinearOrderType.ccMul`. -/
theorem ccMul_def (σ τ : LinearOrderType.{u}) :
    σ.ccMul τ = (σ * τ).countableCondensation :=
  rfl

/-- On representatives `mk M` and `mk L`, `ccMul` computes
`mk (PaperLib.Order.CountableCondensation (M ×ₗ L))`. -/
@[simp, grind =]
theorem ccMul_mk (M L : Type u) [LinearOrder M] [LinearOrder L] :
    (mk M).ccMul (mk L) = mk (PaperLib.Order.CountableCondensation (M ×ₗ L)) :=
  rfl

/-- Representative-carrier formula for `PaperLib.Order.LinearOrderType.ccMul`. -/
theorem ccMul_eq_mk_toType (σ τ : LinearOrderType.{u}) :
    σ.ccMul τ = mk (PaperLib.Order.CountableCondensation (σ.ToType ×ₗ τ.ToType)) := by
  conv_lhs => rw [← mk_toType σ, ← mk_toType τ]
  rfl

/-- `0` is a left absorbing element for `ccMul`. -/
@[simp]
theorem zero_ccMul (τ : LinearOrderType.{u}) : (0 : LinearOrderType.{u}).ccMul τ = 0 := by
  rw [ccMul_def, zero_mul, countableCondensation_zero]

/-- `0` is a right absorbing element for `ccMul`. -/
@[simp]
theorem ccMul_zero (σ : LinearOrderType.{u}) : σ.ccMul 0 = 0 := by
  rw [ccMul_def, mul_zero, countableCondensation_zero]

/-- Left multiplication by `1` under `ccMul` applies `countableCondensation`. -/
@[simp]
theorem one_ccMul (τ : LinearOrderType.{u}) :
    (1 : LinearOrderType.{u}).ccMul τ = τ.countableCondensation := by
  rw [ccMul_def, one_mul]

/-- `ccMul` is monotone in both arguments with respect to embeddability `≤`. -/
@[gcongr]
theorem ccMul_mono {σ₁ σ₂ τ₁ τ₂ : LinearOrderType.{u}} (hσ : σ₁ ≤ σ₂) (hτ : τ₁ ≤ τ₂) :
    σ₁.ccMul τ₁ ≤ σ₂.ccMul τ₂ :=
  countableCondensation_mono (mul_le_mul hσ hτ)

/-- `ccMul` of two nonzero linear order types is nonzero. -/
theorem ccMul_ne_zero {σ τ : LinearOrderType.{u}} (hσ : σ ≠ 0) (hτ : τ ≠ 0) :
    σ.ccMul τ ≠ 0 := by
  rw [ccMul_eq_mk_toType, ne_eq, mk_eq_zero_iff, PaperLib.Order.isEmpty_countableCondensation_iff]
  have : Nonempty σ.ToType := nonempty_toType_iff.mpr hσ
  have : Nonempty τ.ToType := nonempty_toType_iff.mpr hτ
  have : Nonempty (σ.ToType ×ₗ τ.ToType) := ⟨toLex (Classical.arbitrary _, Classical.arbitrary _)⟩
  exact not_isEmpty_of_nonempty _

end PaperLib.Order.LinearOrderType
