module

public import PaperLib.Analysis.ErgodicDualityPrinciple.OrderUnit
public import PaperLib.Analysis.Normed.BanachLattice.Basic
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Solid and Abstract `M`-Norms on Compact Continuous Function Lattices

This module equips `C(α, E)` on a compact topological space `α` into a normed lattice `E` with
continuous lattice operations with its solid supremum norm (`ContinuousMap.instHasSolidNorm`) and
abstract `M`-norm (`ContinuousMap.instHasAMNorm`), and records the positive/negative-part norm
identities `norm_eq_max_posPart_negPart` and `norm_eq_add_posPart_negPart` in `AM`- and
`AL`-normed lattice-ordered groups.

## Main declarations

- `ContinuousMap.instHasSolidNorm`, `ContinuousMap.instHasAMNorm`: solid supremum norm and
  abstract `M`-norm on `C(α, E)` when `α` is compact.
- `norm_eq_max_posPart_negPart`, `norm_eq_add_posPart_negPart`: decomposition of `‖x‖` into
  `max ‖x⁺‖ ‖x⁻‖` in `HasAMNorm` spaces and `‖x⁺‖ + ‖x⁻‖` in `HasALNorm` spaces.

## References

* M. D. Acosta, M. Soleimani-Mourchehkhorti, *Bishop-Phelps-Bollob\'as property for positive
  functionals*, arXiv:2106.05935 (2021) (source licensed under CC0 1.0).
-/

public section

namespace ContinuousMap

/-- Continuous maps from a compact space into a normed lattice with topological lattice operations
and a solid norm have a solid supremum norm. -/
instance instHasSolidNorm {α E : Type*} [TopologicalSpace α] [CompactSpace α]
    [NormedAddCommGroup E] [Lattice E] [TopologicalLattice E] [HasSolidNorm E] :
    HasSolidNorm C(α, E) where
  solid f g h := (f.norm_le (norm_nonneg g)).mpr fun x ↦
    (HasSolidNorm.solid (h x)).trans (g.norm_coe_le_norm x)

/-- Continuous maps from a compact space into an `AM`-seminormed topological lattice carry an
abstract `M`-norm under the supremum norm. -/
instance instHasAMNorm {α E : Type*} [TopologicalSpace α] [CompactSpace α]
    [SeminormedAddCommGroup E] [Lattice E] [TopologicalLattice E] [HasAMNorm E] :
    HasAMNorm C(α, E) where
  norm_sup_eq_max f g hf hg := le_antisymm
    ((ContinuousMap.norm_le (f ⊔ g) (le_max_of_le_left (norm_nonneg f))).mpr fun x ↦
      (HasAMNorm.norm_sup_eq_max (hf x) (hg x)).trans_le
        (max_le_max (f.norm_coe_le_norm x) (g.norm_coe_le_norm x)))
    (max_le
      ((f.norm_le (norm_nonneg (f ⊔ g))).mpr fun x ↦
        (le_max_left ‖f x‖ ‖g x‖).trans
          ((HasAMNorm.norm_sup_eq_max (hf x) (hg x)).symm.trans_le
            ((f ⊔ g).norm_coe_le_norm x)))
      ((g.norm_le (norm_nonneg (f ⊔ g))).mpr fun x ↦
        (le_max_right ‖f x‖ ‖g x‖).trans
          ((HasAMNorm.norm_sup_eq_max (hf x) (hg x)).symm.trans_le
            ((f ⊔ g).norm_coe_le_norm x))))

end ContinuousMap

section PosNegNorm

variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]

/-- In a normed lattice-ordered group with an abstract `M`-norm, `‖x‖ = max ‖x⁺‖ ‖x⁻‖`. -/
theorem norm_eq_max_posPart_negPart [HasAMNorm E] (x : E) : ‖x‖ = max ‖x⁺‖ ‖x⁻‖ := by
  rw [← norm_abs_eq_norm x, ← posPart_add_negPart x, ← inf_add_sup x⁺ x⁻,
    posPart_inf_negPart_eq_zero, zero_add,
    norm_sup_eq_max_of_nonneg (posPart_nonneg x) (negPart_nonneg x)]

/-- In a normed lattice-ordered group with an abstract `L`-norm, `‖x‖ = ‖x⁺‖ + ‖x⁻‖`. -/
theorem norm_eq_add_posPart_negPart [HasALNorm E] (x : E) : ‖x‖ = ‖x⁺‖ + ‖x⁻‖ := by
  rw [← norm_abs_eq_norm x, ← posPart_add_negPart x,
    norm_add_eq_add_of_nonneg (posPart_nonneg x) (negPart_nonneg x)]

end PosNegNorm
