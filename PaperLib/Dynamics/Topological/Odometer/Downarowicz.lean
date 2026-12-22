module

public import PaperLib.Dynamics.Topological.Odometer.Basic
public import PaperLib.Dynamics.Topological.Embedding
public import PaperLib.Topology.Instances.CantorSpace

/-!
# Downarowicz Isomorphism, Topological Group Structure, Dyadic Bridge, and Orbit Closures

This module develops the canonical Downarowicz continuous additive group isomorphism
$\mathbb{Z}(s) \simeq_{\mathrm{top}, +} \widetilde{\mathbb{Z}}(s)$ between the digit-carry
odometer `PaperLib.Dynamics.Odometer s` and the inverse-limit odometer
`PaperLib.Dynamics.InvLimOdometer s`, along with its dynamical consequences:

1. **Mixed-radix evaluations and exact carry arithmetic**: the truncated natural-number value
   `PaperLib.Dynamics.Odometer.mixedRadixNat` ($\sum_{i < k} z_i s_0 \cdots s_{i-1}$), its
   modular residue `PaperLib.Dynamics.Odometer.mixedRadixEval`, the exact carry identity
   `PaperLib.Dynamics.Odometer.mixedRadixNat_add_add_mul_carry` in $\mathbb{N}$, and additivity
   and $+1$/$+\tilde{1}$ intertwining in $\mathbb{Z}/(s_0 \cdots s_{k-1})\mathbb{Z}$.
2. **Downarowicz isomorphism and topological group structure**: the explicit inverse
   `PaperLib.Dynamics.Odometer.invLimToOdometerFun`, unconditional continuity of forward and
   inverse maps, the continuous additive group isomorphism
   `PaperLib.Dynamics.Odometer.toInvLim`, topological conjugacy of `addOne s` and
   `InvLimOdometer.addOne s`, and diamond-free `AddCommGroup` and `IsTopologicalAddGroup`
   instances on `Odometer s` reusing `Odometer.instZero` and `Odometer.instAdd`.
3. **Dyadic Cantor-space bridge**: the homeomorphism
   `PaperLib.Dynamics.Odometer.homeomorphCantor` between `Odometer (constBaseSeq 2)` and Cantor
   space `ℕ → Bool`, conjugating `addOne (constBaseSeq 2)` to `PiNat.odometer`.
4. **Forward orbit density and orbit-closure conjugacy**: density of the forward orbit of `0` in
   `InvLimOdometer s` and `Odometer s`, together with the compact-to-Hausdorff orbit-closure
   conjugacy `PaperLib.Dynamics.InvLimOdometer.homeomorphForwardOrbitClosureOfEquivariant` for any
   continuous injective equivariant map `φ : InvLimOdometer s → Y`, and a sharpness witness on
   `consBaseSeq 1 2`.

## Main definitions

- `PaperLib.Dynamics.Odometer.mixedRadixNat`, `PaperLib.Dynamics.Odometer.mixedRadixEval`:
  mixed-radix prefix values and modular evaluations.
- `PaperLib.Dynamics.Odometer.toInvLimFun`, `PaperLib.Dynamics.Odometer.invLimToOdometerFun`,
  `PaperLib.Dynamics.Odometer.toInvLim`: explicit inverse and Downarowicz continuous additive group
  isomorphism.
- `PaperLib.Dynamics.Odometer.instNeg`, `PaperLib.Dynamics.Odometer.instSub`,
  `PaperLib.Dynamics.Odometer.instAddCommGroup`,
  `PaperLib.Dynamics.Odometer.instIsTopologicalAddGroup`: diamond-free topological abelian group
  instances on `Odometer s`.
- `PaperLib.Dynamics.Odometer.homeomorphCantor`: dyadic Cantor-space homeomorphism.
- `PaperLib.Dynamics.InvLimOdometer.homeomorphForwardOrbitClosureOfEquivariant`: equivariant
  orbit-closure homeomorphism.

## Main results

- `PaperLib.Dynamics.Odometer.mixedRadixNat_add_add_mul_carry`,
  `PaperLib.Dynamics.Odometer.mixedRadixEval_add`,
  `PaperLib.Dynamics.Odometer.mixedRadixEval_addOne`,
  `PaperLib.Dynamics.Odometer.mixedRadixEval_addOne_iterate`: exact $\mathbb{N}$-carry identity,
  additivity, and $+1$ progression.
- `PaperLib.Dynamics.Odometer.isTopologicalConjugacy_toInvLim`,
  `PaperLib.Dynamics.Odometer.isTopologicallyConjugate_addOne_invLimAddOne`,
  `PaperLib.Dynamics.Odometer.isTopologicallyConjugate_addOne_piNatOdometer`: Downarowicz and
  dyadic Cantor-space conjugacies.
- `PaperLib.Dynamics.InvLimOdometer.dense_forwardOrbit_zero`,
  `PaperLib.Dynamics.Odometer.dense_forwardOrbit_zero`: forward orbit density.
- Equivariant orbit-closure conjugacy:
`PaperLib.Dynamics.InvLimOdometer.isTopologicalConjugacy_homeomorphForwardOrbitClosureOfEquivariant`

## References

- Tomasz Downarowicz, *Survey of odometers and Toeplitz flows*, Algebraic and Topological Dynamics,
  Contemp. Math. **385**, Amer. Math. Soc. (2005), 7–37, DOI `10.1090/conm/385/07188`.
- Paul R. Halmos and John von Neumann, *Operator methods in classical mechanics, II*, Ann. of Math.
  **43** (1942), 332–350, DOI `10.2307/1968872`.
-/

public section

open Set Function
open _root_.Dynamics
open scoped Topology BigOperators

namespace PaperLib.Dynamics

namespace Odometer

section MixedRadix

/-- Mixed-radix natural number evaluation $\sum_{i=0}^{k-1} z_i s_0 \cdots s_{i-1}$ of the first
`k` digits of `z : Odometer s`, defined recursively on `k`. -/
@[expose]
def mixedRadixNat (s : ℕ → ℕ) : ℕ → Odometer s → ℕ
  | 0, _ => 0
  | k + 1, z => mixedRadixNat s k z + (z.digits k).val * partialProd s k

/-- Closed-form finite-sum expression for `Odometer.mixedRadixNat`. -/
theorem mixedRadixNat_def (s : ℕ → ℕ) (k : ℕ) (z : Odometer s) :
    mixedRadixNat s k z = ∑ i ∈ Finset.range k, (z.digits i).val * partialProd s i := by
  induction k with
  | zero => simp [mixedRadixNat]
  | succ k ih =>
    change mixedRadixNat s k z + (z.digits k).val * partialProd s k = _
    rw [ih, Finset.sum_range_succ]

/-- Base value `mixedRadixNat s 0 z = 0`. -/
@[simp, grind =]
theorem mixedRadixNat_zero (s : ℕ → ℕ) (z : Odometer s) : mixedRadixNat s 0 z = 0 := rfl

/-- Recursive step `mixedRadixNat s (k + 1) z = mixedRadixNat s k z + (z.digits k).val *
partialProd s k`. -/
@[simp, grind =]
theorem mixedRadixNat_succ (s : ℕ → ℕ) (k : ℕ) (z : Odometer s) :
    mixedRadixNat s (k + 1) z = mixedRadixNat s k z + (z.digits k).val * partialProd s k := rfl

/-- Mixed-radix natural evaluation of `0 : Odometer s` vanishes at every level `k`. -/
theorem mixedRadixNat_zero_elem (s : ℕ → ℕ) (k : ℕ) : mixedRadixNat s k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

/-- When all bases are strictly positive, `mixedRadixNat s k z` lies strictly below
`partialProd s k`. -/
theorem mixedRadixNat_lt_partialProd {s : ℕ → ℕ} (hs : ∀ k, 0 < s k) (k : ℕ) (z : Odometer s) :
    mixedRadixNat s k z < partialProd s k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hnz : NeZero (s k) := ⟨(hs k).ne'⟩
    have hz : (z.digits k).val < s k := ZMod.val_lt _
    rw [mixedRadixNat_succ, partialProd_succ]
    calc
      mixedRadixNat s k z + (z.digits k).val * partialProd s k
        < partialProd s k + (z.digits k).val * partialProd s k := Nat.add_lt_add_right ih _
      _ = ((z.digits k).val + 1) * partialProd s k := by ring
      _ ≤ s k * partialProd s k := Nat.mul_le_mul_right _ hz
      _ = partialProd s k * s k := Nat.mul_comm _ _

/-- Truncated level-`k` evaluation of `z : Odometer s` in `ZMod (partialProd s k)`. -/
@[expose]
def mixedRadixEval (s : ℕ → ℕ) (k : ℕ) (z : Odometer s) : ZMod (partialProd s k) :=
  mixedRadixNat s k z

/-- Definitional unfolding of `Odometer.mixedRadixEval`. -/
theorem mixedRadixEval_def (s : ℕ → ℕ) (k : ℕ) (z : Odometer s) :
    mixedRadixEval s k z = ((mixedRadixNat s k z : ℕ) : ZMod (partialProd s k)) := rfl

/-- When all bases are strictly positive, `(mixedRadixEval s k z).val` recovers
`mixedRadixNat s k z`. -/
theorem val_mixedRadixEval {s : ℕ → ℕ} (hs : ∀ k, 0 < s k) (k : ℕ) (z : Odometer s) :
    (mixedRadixEval s k z).val = mixedRadixNat s k z := by
  rw [mixedRadixEval_def, ZMod.val_natCast, Nat.mod_eq_of_lt (mixedRadixNat_lt_partialProd hs k z)]

/-- Mixed-radix modular evaluation of `0 : Odometer s` vanishes at every level `k`. -/
theorem mixedRadixEval_zero_elem (s : ℕ → ℕ) (k : ℕ) : mixedRadixEval s k 0 = 0 := by
  rw [mixedRadixEval_def, mixedRadixNat_zero_elem, Nat.cast_zero]

/-- For every base sequence `s` and `z : Odometer s`, the evaluations `k ↦ mixedRadixEval s k z`
form an inverse-limit compatible sequence. -/
theorem mixedRadixEval_isInvLimCompatible (s : ℕ → ℕ) (z : Odometer s) :
    IsInvLimCompatible s (fun k ↦ mixedRadixEval s k z) := by
  rw [isInvLimCompatible_iff]
  intro k
  rw [mixedRadixEval_def, mixedRadixEval_def, map_natCast, mixedRadixNat_succ, Nat.cast_add,
    Nat.cast_mul, ZMod.natCast_self, mul_zero, _root_.add_zero]

/-- Exact carry identity in $\mathbb{N}$: for strictly positive bases,
`mixedRadixNat s k (z + w) + partialProd s k * carry s z w k` equals
`mixedRadixNat s k z + mixedRadixNat s k w`. -/
theorem mixedRadixNat_add_add_mul_carry {s : ℕ → ℕ} (hs : ∀ k, 0 < s k) (k : ℕ)
    (z w : Odometer s) :
    mixedRadixNat s k (z + w) + partialProd s k * carry s z w k =
      mixedRadixNat s k z + mixedRadixNat s k w := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hval := val_add_digits_add_mul_carry hs z w k
    rw [mixedRadixNat_succ, mixedRadixNat_succ, mixedRadixNat_succ, partialProd_succ]
    calc
      mixedRadixNat s k (z + w) + ((z + w).digits k).val * partialProd s k +
          partialProd s k * s k * carry s z w (k + 1)
        = mixedRadixNat s k (z + w) +
            partialProd s k * (((z + w).digits k).val + s k * carry s z w (k + 1)) := by ring
      _ = mixedRadixNat s k (z + w) +
            partialProd s k * ((z.digits k).val + (w.digits k).val + carry s z w k) := by
          rw [hval]
      _ = (mixedRadixNat s k (z + w) + partialProd s k * carry s z w k) +
            (z.digits k).val * partialProd s k + (w.digits k).val * partialProd s k := by ring
      _ = (mixedRadixNat s k z + mixedRadixNat s k w) +
            (z.digits k).val * partialProd s k + (w.digits k).val * partialProd s k := by rw [ih]
      _ = mixedRadixNat s k z + (z.digits k).val * partialProd s k +
            (mixedRadixNat s k w + (w.digits k).val * partialProd s k) := by ring

/-- When all bases are strictly positive, `mixedRadixEval s k` is additive with respect to carry
addition on `Odometer s`. -/
theorem mixedRadixEval_add {s : ℕ → ℕ} (hs : ∀ k, 0 < s k) (k : ℕ) (z w : Odometer s) :
    mixedRadixEval s k (z + w) = mixedRadixEval s k z + mixedRadixEval s k w := by
  have hnat := congrArg (fun n : ℕ ↦ (n : ZMod (partialProd s k)))
    (mixedRadixNat_add_add_mul_carry hs k z w)
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, _root_.add_zero, Nat.cast_add]
    at hnat
  exact hnat

/-- When `2 ≤ s 0`, the mixed-radix natural value of `Odometer.one s` is `0` at level `0` and `1`
at all positive levels. -/
theorem mixedRadixNat_one_of_le {s : ℕ → ℕ} (hs : 2 ≤ s 0) (k : ℕ) :
    mixedRadixNat s k (Odometer.one s) = if k = 0 then 0 else 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero =>
      have : Fact (1 < s 0) := ⟨hs⟩
      simp [one_zero_digits, ZMod.val_one]
    | succ k =>
      rw [mixedRadixNat_succ, ih, one_succ_digits, ZMod.val_zero, zero_mul, _root_.add_zero,
        ite_eq_right (Nat.succ_ne_zero k), ite_eq_right (Nat.succ_ne_zero (k + 1))]

/-- When `2 ≤ s 0`, `mixedRadixEval s k (Odometer.one s) = 1` for every level `k`. -/
theorem mixedRadixEval_one {s : ℕ → ℕ} (hs : 2 ≤ s 0) (k : ℕ) :
    mixedRadixEval s k (Odometer.one s) = 1 := by
  rw [mixedRadixEval_def, mixedRadixNat_one_of_le hs k]
  cases k with
  | zero =>
    rw [partialProd_zero]
    exact Subsingleton.elim _ _
  | succ k => simp

/-- For every base sequence `s`, `mixedRadixEval s k` intertwines `Odometer.addOne s` with `+ 1`.
-/
theorem mixedRadixEval_addOne {s : ℕ → ℕ} (hs : IsBaseSeq s) (k : ℕ) (z : Odometer s) :
    mixedRadixEval s k (addOne s z) = mixedRadixEval s k z + 1 := by
  rw [addOne_eq_add_one hs z, mixedRadixEval_add hs.pos k z (Odometer.one s),
    mixedRadixEval_one (hs 0) k]

/-- Iterating `Odometer.addOne s` `n` times advances `mixedRadixEval s k` by `n`. -/
theorem mixedRadixEval_addOne_iterate {s : ℕ → ℕ} (hs : IsBaseSeq s) (n k : ℕ) (z : Odometer s) :
    mixedRadixEval s k ((addOne s)^[n] z) = mixedRadixEval s k z + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', mixedRadixEval_addOne hs, ih, Nat.cast_succ, add_assoc]

end MixedRadix

section DownarowiczIsomorphism

/-- Canonical map `Odometer s → InvLimOdometer s` sending `z` to the compatible sequence of its
truncated mixed-radix evaluations `k ↦ mixedRadixEval s k z`. -/
@[expose]
def toInvLimFun (s : ℕ → ℕ) (z : Odometer s) : InvLimOdometer s :=
  ⟨fun k ↦ mixedRadixEval s k z, mixedRadixEval_isInvLimCompatible s z⟩

/-- Definitional formula for `Odometer.toInvLimFun`. -/
theorem toInvLimFun_def (s : ℕ → ℕ) (z : Odometer s) :
    toInvLimFun s z = ⟨fun k ↦ mixedRadixEval s k z, mixedRadixEval_isInvLimCompatible s z⟩ :=
  rfl

@[simp, grind =]
theorem coe_toInvLimFun_apply (s : ℕ → ℕ) (z : Odometer s) (k : ℕ) :
    (toInvLimFun s z : ∀ j, ZMod (partialProd s j)) k = mixedRadixEval s k z := rfl

/-- Explicit inverse map `InvLimOdometer s → Odometer s` recovering the `k`-th base-`s` digit as
`((y.1 (k + 1)).val / partialProd s k : ℕ) : ZMod (s k)`. -/
@[expose]
def invLimToOdometerFun (s : ℕ → ℕ) (y : InvLimOdometer s) : Odometer s :=
  ⟨fun k ↦ (((y.val (k + 1)).val / partialProd s k : ℕ) : ZMod (s k))⟩

/-- Definitional formula for `Odometer.invLimToOdometerFun`. -/
theorem invLimToOdometerFun_def (s : ℕ → ℕ) (y : InvLimOdometer s) :
    invLimToOdometerFun s y =
      ⟨fun k ↦ (((y.val (k + 1)).val / partialProd s k : ℕ) : ZMod (s k))⟩ := rfl

@[simp, grind =]
theorem invLimToOdometerFun_digits (s : ℕ → ℕ) (y : InvLimOdometer s) (k : ℕ) :
    (invLimToOdometerFun s y).digits k =
      ((((y : ∀ j, ZMod (partialProd s j)) (k + 1)).val / partialProd s k : ℕ) : ZMod (s k)) :=
  rfl

/-- Unconditional continuity of `Odometer.toInvLimFun s` for every `s : ℕ → ℕ`. -/
@[fun_prop]
theorem continuous_toInvLimFun (s : ℕ → ℕ) : Continuous (toInvLimFun s) := by
  refine Continuous.subtype_mk (continuous_pi fun k ↦ ?_) _
  have hnat : ∀ m : ℕ, Continuous fun z : Odometer s ↦ mixedRadixNat s m z := by
    intro m
    induction m with
    | zero => simpa using continuous_const
    | succ m ihm =>
      have hdig : Continuous fun z : Odometer s ↦ (z.digits m).val :=
        continuous_of_discreteTopology.comp (continuous_digit s m)
      exact ihm.add (hdig.mul continuous_const)
  exact continuous_of_discreteTopology.comp (hnat k)

/-- Unconditional continuity of `Odometer.invLimToOdometerFun s` for every `s : ℕ → ℕ`. -/
@[fun_prop]
theorem continuous_invLimToOdometerFun (s : ℕ → ℕ) : Continuous (invLimToOdometerFun s) := by
  refine continuous_iff.mpr fun k ↦ ?_
  have hcoord : Continuous fun y : InvLimOdometer s ↦
      (y : ∀ j, ZMod (partialProd s j)) (k + 1) :=
    (continuous_apply (k + 1)).comp continuous_subtypeVal
  exact (continuous_of_discreteTopology
    (f := fun a : ZMod (partialProd s (k + 1)) ↦
      ((a.val / partialProd s k : ℕ) : ZMod (s k)))).comp hcoord

private lemma pos_of_neZero_family (s : ℕ → ℕ) [∀ k, NeZero (s k)] (k : ℕ) : 0 < s k :=
  Nat.pos_of_ne_zero (NeZero.ne (s k))

/-- Left-inverse identity `invLimToOdometerFun s (toInvLimFun s z) = z` when all bases are
nonzero. -/
theorem invLimToOdometerFun_toInvLimFun (s : ℕ → ℕ) [∀ k, NeZero (s k)] (z : Odometer s) :
    invLimToOdometerFun s (toInvLimFun s z) = z := by
  have hs : ∀ j, 0 < s j := pos_of_neZero_family s
  ext k
  rw [invLimToOdometerFun_digits, coe_toInvLimFun_apply, val_mixedRadixEval hs (k + 1) z,
    mixedRadixNat_succ,
    Nat.add_mul_div_right _ _ (partialProd_pos hs k),
    Nat.div_eq_of_lt (mixedRadixNat_lt_partialProd hs k z), Nat.zero_add, ZMod.natCast_zmod_val]

/-- Exact $\mathbb{N}$-evaluation identity for `invLimToOdometerFun s y` when all bases are nonzero:
`mixedRadixNat s k (invLimToOdometerFun s y) = (y.1 k).val`. -/
theorem mixedRadixNat_invLimToOdometerFun (s : ℕ → ℕ) [∀ k, NeZero (s k)] (y : InvLimOdometer s)
    (k : ℕ) :
    mixedRadixNat s k (invLimToOdometerFun s y) =
      ((y : ∀ j, ZMod (partialProd s j)) k).val := by
  have hs : ∀ j, 0 < s j := pos_of_neZero_family s
  induction k with
  | zero =>
    have hlt : ((y : ∀ j, ZMod (partialProd s j)) 0).val < 1 := by
      simpa using ZMod.val_lt ((y : ∀ j, ZMod (partialProd s j)) 0)
    rw [mixedRadixNat_zero]
    omega
  | succ k ih =>
    have hcomp := (mem_invLimOdometerSubgroup_iff.mp y.property) k
    have hyk_cast :
        (((y : ∀ j, ZMod (partialProd s j)) (k + 1)).val : ZMod (partialProd s k)) =
          (y : ∀ j, ZMod (partialProd s j)) k := by
      have hnat := congrArg (ZMod.castHom (partialProd_dvd_succ s k) (ZMod (partialProd s k)))
        (ZMod.natCast_zmod_val ((y : ∀ j, ZMod (partialProd s j)) (k + 1)))
      rw [map_natCast] at hnat
      exact hnat.trans hcomp
    have hmod :
        ((y : ∀ j, ZMod (partialProd s j)) (k + 1)).val % partialProd s k =
          ((y : ∀ j, ZMod (partialProd s j)) k).val := by
      have hv := congrArg ZMod.val hyk_cast
      rwa [ZMod.val_natCast] at hv
    rw [mixedRadixNat_succ, ih, invLimToOdometerFun_digits]
    have hdiv_lt :
        ((y : ∀ j, ZMod (partialProd s j)) (k + 1)).val / partialProd s k < s k := by
      rw [Nat.div_lt_iff_lt_mul (partialProd_pos hs k), Nat.mul_comm]
      simpa [partialProd_succ] using ZMod.val_lt ((y : ∀ j, ZMod (partialProd s j)) (k + 1))
    rw [ZMod.val_natCast_of_lt hdiv_lt, ← hmod, Nat.mul_comm, Nat.mod_add_div]

/-- Right-inverse identity `toInvLimFun s (invLimToOdometerFun s y) = y` when all bases are
nonzero. -/
theorem toInvLimFun_invLimToOdometerFun (s : ℕ → ℕ) [∀ k, NeZero (s k)] (y : InvLimOdometer s) :
    toInvLimFun s (invLimToOdometerFun s y) = y := by
  ext k
  rw [coe_toInvLimFun_apply, mixedRadixEval_def, mixedRadixNat_invLimToOdometerFun s y k,
    ZMod.natCast_zmod_val]

/-- The Downarowicz continuous additive group isomorphism `Odometer s ≃ₜ+ InvLimOdometer s`
between the digit-carry odometer and the inverse-limit odometer when all bases are nonzero. -/
@[expose]
def toInvLim (s : ℕ → ℕ) [∀ k, NeZero (s k)] : Odometer s ≃ₜ+ InvLimOdometer s where
  toFun := toInvLimFun s
  invFun := invLimToOdometerFun s
  left_inv := invLimToOdometerFun_toInvLimFun s
  right_inv := toInvLimFun_invLimToOdometerFun s
  map_add' z w := by
    ext k
    exact mixedRadixEval_add (pos_of_neZero_family s) k z w
  continuous_toFun := continuous_toInvLimFun s
  continuous_invFun := continuous_invLimToOdometerFun s

@[simp, grind =]
theorem coe_toInvLim_apply (s : ℕ → ℕ) [∀ k, NeZero (s k)] (z : Odometer s) (k : ℕ) :
    (toInvLim s z : ∀ j, ZMod (partialProd s j)) k = mixedRadixEval s k z := rfl

@[simp, grind =]
theorem toInvLim_symm_digits (s : ℕ → ℕ) [∀ k, NeZero (s k)] (y : InvLimOdometer s) (k : ℕ) :
    ((toInvLim s).symm y).digits k =
      ((((y : ∀ j, ZMod (partialProd s j)) (k + 1)).val / partialProd s k : ℕ) : ZMod (s k)) :=
  rfl

private lemma toInvLim_zero_aux (s : ℕ → ℕ) [∀ k, NeZero (s k)] : toInvLim s 0 = 0 := by
  ext k
  exact mixedRadixEval_zero_elem s k

/-- When `2 ≤ s 0`, `Odometer.toInvLim s` maps `Odometer.one s` to `InvLimOdometer.one s`. -/
theorem toInvLim_one {s : ℕ → ℕ} [∀ k, NeZero (s k)] (hs : 2 ≤ s 0) :
    toInvLim s (Odometer.one s) = InvLimOdometer.one s := by
  ext k
  exact mixedRadixEval_one hs k

/-- For every odometer base sequence `s`, `(Odometer.toInvLim s).toHomeomorph` is a topological
conjugacy from `Odometer.addOne s` to `InvLimOdometer.addOne s`. -/
theorem isTopologicalConjugacy_toInvLim {s : ℕ → ℕ} [∀ k, NeZero (s k)] (hs : IsBaseSeq s) :
    (toInvLim s).toHomeomorph.IsTopologicalConjugacy (addOne s) (InvLimOdometer.addOne s) := by
  have hconj := (toInvLim s).isTopologicalConjugacy_addRight (toInvLim_one (hs 0))
  rw [Homeomorph.isTopologicalConjugacy_iff] at hconj ⊢
  intro z
  rw [addOne_eq_add_one hs z, InvLimOdometer.addOne_def]
  exact hconj z

/-- For every odometer base sequence `s`, `(Odometer s, addOne s)` and
`(InvLimOdometer s, InvLimOdometer.addOne s)` are topologically conjugate. -/
theorem isTopologicallyConjugate_addOne_invLimAddOne {s : ℕ → ℕ} (hs : IsBaseSeq s) :
    IsTopologicallyConjugate (addOne s) (InvLimOdometer.addOne s) := by
  have : ∀ k, NeZero (s k) := hs.pi_neZero
  exact isTopologicallyConjugate_iff.mpr
    ⟨(toInvLim s).toHomeomorph, isTopologicalConjugacy_toInvLim hs⟩

end DownarowiczIsomorphism

section TopologicalAddGroupStructure

/-- Negation on `Odometer s` pulled back from `InvLimOdometer s` along `Odometer.toInvLim s`. -/
instance instNeg (s : ℕ → ℕ) [∀ k, NeZero (s k)] : Neg (Odometer s) :=
  ⟨fun z ↦ (toInvLim s).symm (-(toInvLim s z))⟩

/-- Subtraction on `Odometer s` pulled back from `InvLimOdometer s` along `Odometer.toInvLim s`. -/
instance instSub (s : ℕ → ℕ) [∀ k, NeZero (s k)] : Sub (Odometer s) :=
  ⟨fun z w ↦ (toInvLim s).symm (toInvLim s z - toInvLim s w)⟩

/-- Definitional unfolding of negation on `Odometer s`. -/
theorem neg_def (s : ℕ → ℕ) [∀ k, NeZero (s k)] (z : Odometer s) :
    -z = (toInvLim s).symm (-(toInvLim s z)) := rfl

/-- Definitional unfolding of subtraction on `Odometer s`. -/
theorem sub_def (s : ℕ → ℕ) [∀ k, NeZero (s k)] (z w : Odometer s) :
    z - w = (toInvLim s).symm (toInvLim s z - toInvLim s w) := rfl

/-- Compact topological abelian group structure on `Odometer s` when all base entries are
nonzero, reusing `Odometer.instZero` and `Odometer.instAdd` without instance diamonds. -/
instance instAddCommGroup (s : ℕ → ℕ) [∀ k, NeZero (s k)] : AddCommGroup (Odometer s) where
  zero := 0
  add := (· + ·)
  neg := (-·)
  sub := (· - ·)
  add_assoc x y z := (toInvLim s).injective (by simp [map_add, add_assoc])
  zero_add x := (toInvLim s).injective (by simp [map_add, toInvLim_zero_aux])
  add_zero x := (toInvLim s).injective (by simp [map_add, toInvLim_zero_aux])
  add_comm x y := (toInvLim s).injective (by simp [map_add, _root_.add_comm])
  neg_add_cancel x := (toInvLim s).injective (by
    rw [map_add, neg_def, ContinuousAddEquiv.apply_symm_apply, neg_add_cancel, toInvLim_zero_aux])
  sub_eq_add_neg x y := (toInvLim s).injective (by
    rw [sub_def, map_add, neg_def, ContinuousAddEquiv.apply_symm_apply,
      ContinuousAddEquiv.apply_symm_apply, sub_eq_add_neg])
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- `Odometer s` with carry addition and product topology is a topological additive group when
all base entries are nonzero. -/
instance instIsTopologicalAddGroup (s : ℕ → ℕ) [∀ k, NeZero (s k)] :
    IsTopologicalAddGroup (Odometer s) :=
  (toInvLim s).toHomeomorph.isInducing.isTopologicalAddGroup
    (toInvLim s : Odometer s ≃+ InvLimOdometer s)

end TopologicalAddGroupStructure

section DyadicCantorBridge

private lemma constBaseSeq_two_digit_eq_cases {k : ℕ} (a : ZMod (constBaseSeq 2 k)) :
    a = 0 ∨ a = 1 := by
  have hk : constBaseSeq 2 k = 2 := constBaseSeq_apply 2 k
  have : NeZero (constBaseSeq 2 k) := ⟨by rw [hk]; exact two_ne_zero⟩
  have ha : a.val < 2 := by simpa [hk] using ZMod.val_lt a
  rcases (by omega : a.val = 0 ∨ a.val = 1) with h | h
  · left; rw [← ZMod.natCast_zmod_val a, h, Nat.cast_zero]
  · right; rw [← ZMod.natCast_zmod_val a, h, Nat.cast_one]

private lemma constBaseSeq_two_zero_ne_one (k : ℕ) : (0 : ZMod (constBaseSeq 2 k)) ≠ 1 := by
  intro h
  have h1 : (1 : ZMod (constBaseSeq 2 k)) = 0 := h.symm
  rw [ZMod.one_eq_zero_iff, constBaseSeq_apply] at h1
  omega

private lemma constBaseSeq_two_one_add_one (k : ℕ) : (1 + 1 : ZMod (constBaseSeq 2 k)) = 0 := by
  rw [← Nat.cast_one, ← Nat.cast_add, constBaseSeq_apply, ZMod.natCast_self]

/-- Canonical homeomorphism between the dyadic odometer `Odometer (constBaseSeq 2)` and Cantor
space `ℕ → Bool`, identifying `0` with `false` and `1` with `true` in each coordinate. -/
@[expose]
def homeomorphCantor : Odometer (constBaseSeq 2) ≃ₜ (ℕ → Bool) where
  toFun z k := decide (z.digits k = 1)
  invFun x := ⟨fun k ↦ if x k then 1 else 0⟩
  left_inv z := by
    ext k
    dsimp only
    rcases constBaseSeq_two_digit_eq_cases (z.digits k) with h | h
    · split_ifs with hd
      · exact absurd (h.symm.trans (decide_eq_true_iff.mp hd)) (constBaseSeq_two_zero_ne_one k)
      · exact h.symm
    · split_ifs with hd
      · exact h.symm
      · exact absurd (decide_eq_true h) hd
  right_inv x := by
    ext k
    dsimp only
    split_ifs with hx
    · rw [hx, decide_eq_true rfl]
    · rw [Bool.eq_false_iff.mpr hx, decide_eq_false (constBaseSeq_two_zero_ne_one k)]
  continuous_toFun := continuous_pi fun k ↦
    (continuous_of_discreteTopology
      (f := fun a : ZMod (constBaseSeq 2 k) ↦ decide (a = 1))).comp
      (continuous_digit (constBaseSeq 2) k)
  continuous_invFun := continuous_iff.mpr fun k ↦
    (continuous_of_discreteTopology
      (f := fun b : Bool ↦ if b then (1 : ZMod (constBaseSeq 2 k)) else 0)).comp
      (continuous_apply k)

@[simp, grind =]
theorem homeomorphCantor_apply (z : Odometer (constBaseSeq 2)) (k : ℕ) :
    homeomorphCantor z k = decide (z.digits k = 1) := rfl

@[simp, grind =]
theorem homeomorphCantor_symm_apply (x : ℕ → Bool) :
    homeomorphCantor.symm x = ⟨fun k ↦ if x k then 1 else 0⟩ := rfl

/-- `Odometer.homeomorphCantor` is a topological conjugacy from `Odometer.addOne (constBaseSeq 2)`
to the Cantor-space dyadic odometer `PiNat.odometer`. -/
theorem isTopologicalConjugacy_addOne_piNatOdometer :
    homeomorphCantor.IsTopologicalConjugacy (addOne (constBaseSeq 2)) PiNat.odometer := by
  rw [Homeomorph.isTopologicalConjugacy_iff]
  intro z
  ext k
  rw [homeomorphCantor_apply, addOne_digits, PiNat.odometer_def]
  have hall : (∀ i < k, z.digits i + 1 = 0) ↔ ∀ i < k, homeomorphCantor z i = true := by
    refine forall₂_congr fun i _ ↦ ?_
    rw [homeomorphCantor_apply, decide_eq_true_iff]
    rcases constBaseSeq_two_digit_eq_cases (z.digits i) with h | h
    · rw [h, _root_.zero_add, eq_comm]
    · rw [h, constBaseSeq_two_one_add_one i]
      exact iff_of_true rfl rfl
  by_cases hc : ∀ i < k, z.digits i + 1 = 0
  · rw [ite_eq_left hc, ite_eq_left (hall.mp hc), homeomorphCantor_apply]
    rcases constBaseSeq_two_digit_eq_cases (z.digits k) with h | h
    · rw [h, _root_.zero_add, decide_eq_true rfl,
        decide_eq_false (constBaseSeq_two_zero_ne_one k)]; rfl
    · rw [h, constBaseSeq_two_one_add_one k,
        decide_eq_false (constBaseSeq_two_zero_ne_one k), decide_eq_true rfl]; rfl
  · rw [ite_eq_right hc, ite_eq_right (fun h ↦ hc (hall.mpr h)), homeomorphCantor_apply]

/-- `(Odometer (constBaseSeq 2), addOne (constBaseSeq 2))` and `(ℕ → Bool, PiNat.odometer)` are
topologically conjugate. -/
theorem isTopologicallyConjugate_addOne_piNatOdometer :
    IsTopologicallyConjugate (addOne (constBaseSeq 2)) PiNat.odometer :=
  isTopologicallyConjugate_iff.mpr ⟨homeomorphCantor, isTopologicalConjugacy_addOne_piNatOdometer⟩

end DyadicCantorBridge

end Odometer

section OrbitDensityAndClosure

namespace InvLimOdometer

/-- When all bases are strictly positive, the forward orbit of `0` under `InvLimOdometer.addOne s`
is dense in `InvLimOdometer s`. -/
theorem dense_forwardOrbit_zero {s : ℕ → ℕ} (hs : ∀ k, 0 < s k) :
    Dense (forwardOrbit (addOne s) 0) := by
  rw [dense_iff_inter_open]
  intro U hU ⟨y, hyU⟩
  rw [isOpen_induced_iff] at hU
  obtain ⟨V, hV, rfl⟩ := hU
  obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.mp hV (y : ∀ k, ZMod (Odometer.partialProd s k)) hyU
  let K : ℕ := I.sup Nat.succ
  have hnz : NeZero (Odometer.partialProd s K) := Odometer.partialProd_neZero hs K
  let n : ℕ := ((y : ∀ k, ZMod (Odometer.partialProd s k)) K).val
  refine ⟨(addOne s)^[n] 0, hIu fun k hk ↦ ?_, iterate_mem_forwardOrbit (addOne s) 0 n⟩
  have hkK : k ≤ K := (Finset.le_sup (f := Nat.succ) hk).trans' (Nat.le_succ k)
  have hcast :
      ZMod.castHom (Odometer.partialProd_dvd_of_le s hkK)
        (ZMod (Odometer.partialProd s k))
        ((y : ∀ j, ZMod (Odometer.partialProd s j)) K) =
        (y : ∀ j, ZMod (Odometer.partialProd s j)) k :=
    (mem_invLimOdometerSubgroup_iff.mp y.property).castHom_of_le hkK
  have hval : (n : ZMod (Odometer.partialProd s k)) =
      (y : ∀ j, ZMod (Odometer.partialProd s j)) k := by
    have h1 := congrArg (ZMod.castHom (Odometer.partialProd_dvd_of_le s hkK)
      (ZMod (Odometer.partialProd s k)))
      (ZMod.natCast_zmod_val ((y : ∀ j, ZMod (Odometer.partialProd s j)) K))
    rw [map_natCast] at h1
    exact h1.trans hcast
  rw [coe_iterate_zero_apply, hval]
  exact (hu k hk).2

/-- When all bases are strictly positive, the forward orbit closure of `0` under
`InvLimOdometer.addOne s` is the entire space `InvLimOdometer s`. -/
theorem forwardOrbitClosure_zero {s : ℕ → ℕ} (hs : ∀ k, 0 < s k) :
    forwardOrbitClosure (addOne s) 0 = Set.univ := by
  rw [forwardOrbitClosure_def, (dense_forwardOrbit_zero hs).closure_eq]

/-- For a continuous equivariant map `φ : InvLimOdometer s → Y` into a Hausdorff space `Y` over a
strictly positive base sequence `s`, `Set.range φ` equals `forwardOrbitClosure T (φ 0)`. -/
theorem range_eq_forwardOrbitClosure_of_equivariant {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {s : ℕ → ℕ} (hs : ∀ k, 0 < s k) {T : Y → Y} {φ : InvLimOdometer s → Y} (hφ : Continuous φ)
    (hsemi : Function.Semiconj φ (addOne s) T) :
    Set.range φ = forwardOrbitClosure T (φ 0) := by
  have : CompactSpace (InvLimOdometer s) := compactSpace_invLimOdometer_of_pos hs
  have horb_img : φ '' forwardOrbit (addOne s) 0 = forwardOrbit T (φ 0) := by
    ext x
    simp only [Set.mem_image, mem_forwardOrbit_iff]
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨j, ((hsemi.iterate_right j).eq 0).symm⟩
    · rintro ⟨j, rfl⟩
      exact ⟨(addOne s)^[j] 0, ⟨j, rfl⟩, (hsemi.iterate_right j).eq 0⟩
  refine Subset.antisymm ?_ ?_
  · rw [forwardOrbitClosure_def, ← horb_img]
    rintro _ ⟨y, rfl⟩
    have hy : y ∈ closure (forwardOrbit (addOne s) 0) := by
      rw [(dense_forwardOrbit_zero hs).closure_eq]
      trivial
    exact image_closure_subset_closure_image hφ ⟨y, hy, rfl⟩
  · rw [forwardOrbitClosure_def]
    refine closure_minimal ?_ hφ.isClosedMap.isClosed_range
    rintro _ ⟨j, rfl⟩
    exact ⟨(addOne s)^[j] 0, (hsemi.iterate_right j).eq 0⟩

/-- Homeomorphism `InvLimOdometer s ≃ₜ forwardOrbitClosure T (φ 0)` induced by a continuous
injective equivariant map `φ : InvLimOdometer s → Y` into a Hausdorff space `Y` over a strictly
positive base sequence `s`. -/
@[expose]
noncomputable def homeomorphForwardOrbitClosureOfEquivariant {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] {s : ℕ → ℕ} (hs : ∀ k, 0 < s k) {T : Y → Y} {φ : InvLimOdometer s → Y}
    (hφ : Continuous φ) (hinj : Function.Injective φ)
    (hsemi : Function.Semiconj φ (addOne s) T) :
    InvLimOdometer s ≃ₜ forwardOrbitClosure T (φ 0) :=
  have : CompactSpace (InvLimOdometer s) := compactSpace_invLimOdometer_of_pos hs
  (homeomorphRangeOfInjectiveEquivariant hφ hinj).trans
    (Homeomorph.setCongr (range_eq_forwardOrbitClosure_of_equivariant hs hφ hsemi))

@[simp]
lemma homeomorphForwardOrbitClosureOfEquivariant_apply {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] {s : ℕ → ℕ} (hs : ∀ k, 0 < s k) {T : Y → Y} {φ : InvLimOdometer s → Y}
    (hφ : Continuous φ) (hinj : Function.Injective φ)
    (hsemi : Function.Semiconj φ (addOne s) T) (y : InvLimOdometer s) :
    homeomorphForwardOrbitClosureOfEquivariant hs hφ hinj hsemi y =
      ⟨φ y, (range_eq_forwardOrbitClosure_of_equivariant hs hφ hsemi).subset
        (Set.mem_range_self y)⟩ := rfl

@[simp]
lemma homeomorphForwardOrbitClosureOfEquivariant_symm_apply {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] {s : ℕ → ℕ} (hs : ∀ k, 0 < s k) {T : Y → Y} {φ : InvLimOdometer s → Y}
    (hφ : Continuous φ) (hinj : Function.Injective φ)
    (hsemi : Function.Semiconj φ (addOne s) T) (y : InvLimOdometer s)
    (hy : φ y ∈ forwardOrbitClosure T (φ 0)) :
    (homeomorphForwardOrbitClosureOfEquivariant hs hφ hinj hsemi).symm ⟨φ y, hy⟩ = y :=
  (homeomorphForwardOrbitClosureOfEquivariant hs hφ hinj hsemi).injective (by simp)

/-- Underlying value in `Y` of `homeomorphForwardOrbitClosureOfEquivariant hs hφ hinj hsemi y`. -/
lemma coe_homeomorphForwardOrbitClosureOfEquivariant_apply {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] {s : ℕ → ℕ} (hs : ∀ k, 0 < s k) {T : Y → Y} {φ : InvLimOdometer s → Y}
    (hφ : Continuous φ) (hinj : Function.Injective φ)
    (hsemi : Function.Semiconj φ (addOne s) T) (y : InvLimOdometer s) :
    (homeomorphForwardOrbitClosureOfEquivariant hs hφ hinj hsemi y : Y) = φ y := rfl

/-- Applying `φ` to `(homeomorphForwardOrbitClosureOfEquivariant hs hφ hinj hsemi).symm x`
recovers `(x : Y)`. -/
lemma apply_homeomorphForwardOrbitClosureOfEquivariant_symm_apply {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] {s : ℕ → ℕ} (hs : ∀ k, 0 < s k) {T : Y → Y}
    {φ : InvLimOdometer s → Y} (hφ : Continuous φ) (hinj : Function.Injective φ)
    (hsemi : Function.Semiconj φ (addOne s) T) (x : forwardOrbitClosure T (φ 0)) :
    φ ((homeomorphForwardOrbitClosureOfEquivariant hs hφ hinj hsemi).symm x) = x :=
  congrArg Subtype.val
    ((homeomorphForwardOrbitClosureOfEquivariant hs hφ hinj hsemi).apply_symm_apply x)

/-- For a continuous map `T : Y → Y` into a Hausdorff space `Y` and a continuous injective
equivariant map `φ : InvLimOdometer s → Y`, `homeomorphForwardOrbitClosureOfEquivariant` is a
topological conjugacy from `InvLimOdometer.addOne s` onto the restriction of `T` to
`forwardOrbitClosure T (φ 0)`. -/
theorem isTopologicalConjugacy_homeomorphForwardOrbitClosureOfEquivariant {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] {s : ℕ → ℕ} (hs : ∀ k, 0 < s k) {T : Y → Y}
    (hT : Continuous T) {φ : InvLimOdometer s → Y} (hφ : Continuous φ)
    (hinj : Function.Injective φ) (hsemi : Function.Semiconj φ (addOne s) T) :
    (homeomorphForwardOrbitClosureOfEquivariant hs hφ hinj hsemi).IsTopologicalConjugacy
      (addOne s) (isClosedInvariant_forwardOrbitClosure hT (φ 0)).restrict := by
  rw [Homeomorph.isTopologicalConjugacy_iff]
  intro y
  apply Subtype.ext
  simp only [homeomorphForwardOrbitClosureOfEquivariant_apply,
    IsClosedInvariant.coe_restrict_apply]
  exact hsemi.eq y

end InvLimOdometer

namespace Odometer

/-- For every odometer base sequence `s`, the forward orbit of `0` under `Odometer.addOne s` is
dense in `Odometer s`. -/
theorem dense_forwardOrbit_zero {s : ℕ → ℕ} (hs : IsBaseSeq s) :
    Dense (forwardOrbit (addOne s) 0) := by
  have : ∀ k, NeZero (s k) := hs.pi_neZero
  have hconj := isTopologicalConjugacy_toInvLim hs
  have himg : (toInvLim s) '' forwardOrbit (addOne s) 0 =
      forwardOrbit (InvLimOdometer.addOne s) 0 := by
    ext y
    simp only [Set.mem_image, mem_forwardOrbit_iff]
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      refine ⟨j, ?_⟩
      calc
        (InvLimOdometer.addOne s)^[j] 0
          = (InvLimOdometer.addOne s)^[j] ((toInvLim s).toHomeomorph 0) := by
            rw [show (toInvLim s).toHomeomorph 0 = 0 from toInvLim_zero_aux s]
        _ = (toInvLim s).toHomeomorph ((addOne s)^[j] 0) := ((hconj.iterate j).eq 0).symm
        _ = toInvLim s ((addOne s)^[j] 0) := rfl
    · rintro ⟨j, rfl⟩
      refine ⟨(addOne s)^[j] 0, ⟨j, rfl⟩, ?_⟩
      calc
        toInvLim s ((addOne s)^[j] 0)
          = (toInvLim s).toHomeomorph ((addOne s)^[j] 0) := rfl
        _ = (InvLimOdometer.addOne s)^[j] ((toInvLim s).toHomeomorph 0) := (hconj.iterate j).eq 0
        _ = (InvLimOdometer.addOne s)^[j] 0 := by
            rw [show (toInvLim s).toHomeomorph 0 = 0 from toInvLim_zero_aux s]
  have hd : Dense ((toInvLim s) '' forwardOrbit (addOne s) 0) := by
    rw [himg]
    exact InvLimOdometer.dense_forwardOrbit_zero hs.pos
  have hpre : (toInvLim s).symm '' ((toInvLim s) '' forwardOrbit (addOne s) 0) =
      forwardOrbit (addOne s) 0 := by
    ext z
    simp
  rw [← hpre]
  exact (toInvLim s).symm.surjective.denseRange.dense_image (toInvLim s).symm.continuous hd

/-- For every odometer base sequence `s`, the forward orbit closure of `0` under `Odometer.addOne s`
is the entire space `Odometer s`. -/
theorem forwardOrbitClosure_zero {s : ℕ → ℕ} (hs : IsBaseSeq s) :
    forwardOrbitClosure (addOne s) 0 = Set.univ := by
  rw [forwardOrbitClosure_def, (dense_forwardOrbit_zero hs).closure_eq]

end Odometer

end OrbitDensityAndClosure

section Witnesses

private theorem exists_nontrivial_dyadic_odometer_witness :
    ∃ s : ℕ → ℕ, Odometer.IsBaseSeq s ∧ Nontrivial (Odometer s) ∧
      Nontrivial (InvLimOdometer s) ∧ Dense (forwardOrbit (Odometer.addOne s) 0) ∧
      IsTopologicallyConjugate (Odometer.addOne s) (InvLimOdometer.addOne s) ∧
      IsTopologicallyConjugate (Odometer.addOne s) PiNat.odometer := by
  have hs : Odometer.IsBaseSeq (Odometer.constBaseSeq 2) :=
    Odometer.isBaseSeq_constBaseSeq_iff.mpr le_rfl
  exact ⟨Odometer.constBaseSeq 2, hs,
    ⟨0, Odometer.one (Odometer.constBaseSeq 2), (Odometer.one_ne_zero hs).symm⟩,
    ⟨0, InvLimOdometer.one (Odometer.constBaseSeq 2), (InvLimOdometer.one_ne_zero hs).symm⟩,
    Odometer.dense_forwardOrbit_zero hs,
    Odometer.isTopologicallyConjugate_addOne_invLimAddOne hs,
    Odometer.isTopologicallyConjugate_addOne_piNatOdometer⟩

private theorem exists_nontrivial_consBaseSeq_two_three_witness :
    let s := Odometer.consBaseSeq 2 3
    Odometer.IsBaseSeq s ∧ Nontrivial (Odometer s) ∧
      (∃ z : Odometer s, Odometer.mixedRadixNat s 2 z = 5 ∧
        Odometer.mixedRadixNat s 2 (Odometer.addOne s z) = 0) ∧
      Dense (forwardOrbit (Odometer.addOne s) 0) ∧
      IsTopologicallyConjugate (Odometer.addOne s) (InvLimOdometer.addOne s) := by
  dsimp only
  have hs : Odometer.IsBaseSeq (Odometer.consBaseSeq 2 3) :=
    Odometer.isBaseSeq_consBaseSeq_iff.mpr ⟨le_rfl, by decide⟩
  let z : Odometer (Odometer.consBaseSeq 2 3) :=
    ⟨fun | 0 => 1 | 1 => 2 | _ => 0⟩
  refine ⟨hs, ⟨0, Odometer.one _, (Odometer.one_ne_zero hs).symm⟩, ⟨z, ?_, ?_⟩,
    Odometer.dense_forwardOrbit_zero hs,
    Odometer.isTopologicallyConjugate_addOne_invLimAddOne hs⟩
  · have h0 : (z.digits 0).val = 1 := by
      change (1 : ZMod (Odometer.consBaseSeq 2 3 0)).val = 1
      rw [Odometer.consBaseSeq_zero]
      decide
    have h1 : (z.digits 1).val = 2 := by
      change (2 : ZMod (Odometer.consBaseSeq 2 3 1)).val = 2
      rw [Odometer.consBaseSeq_succ]
      decide
    have hp1 : Odometer.partialProd (Odometer.consBaseSeq 2 3) 1 = 2 := by
      rw [Odometer.partialProd_one, Odometer.consBaseSeq_zero]
    rw [Odometer.mixedRadixNat_succ, Odometer.mixedRadixNat_succ, Odometer.mixedRadixNat_zero,
      Odometer.partialProd_zero, hp1, h0, h1]
  · have hdig0 : (Odometer.addOne (Odometer.consBaseSeq 2 3) z).digits 0 = 0 := by
      rw [Odometer.addOne_digits, ite_eq_left (fun _ h ↦ by omega)]
      change (1 + 1 : ZMod (Odometer.consBaseSeq 2 3 0)) = 0
      rw [Odometer.consBaseSeq_zero]
      decide
    have hdig1 : (Odometer.addOne (Odometer.consBaseSeq 2 3) z).digits 1 = 0 := by
      rw [Odometer.addOne_digits, ite_eq_left]
      · change (2 + 1 : ZMod (Odometer.consBaseSeq 2 3 1)) = 0
        rw [Odometer.consBaseSeq_succ]
        decide
      · intro i hi
        obtain rfl : i = 0 := by omega
        change (1 + 1 : ZMod (Odometer.consBaseSeq 2 3 0)) = 0
        rw [Odometer.consBaseSeq_zero]
        decide
    simp only [Odometer.mixedRadixNat_succ, Odometer.mixedRadixNat_zero, hdig0, hdig1,
      ZMod.val_zero, zero_mul, _root_.add_zero]

/-- Sharpness witness for the `2 ≤ s 0` hypothesis in `Odometer.toInvLim_one`: on the positive
nontrivial base sequence `consBaseSeq 1 2`, `Odometer.one` is `0` yet `InvLimOdometer.one` is
nonzero, so `Odometer.toInvLim s (Odometer.one s) ≠ InvLimOdometer.one s`. -/
theorem exists_nontrivial_toInvLim_one_ne_of_base_zero_one :
    ∃ s : ℕ → ℕ, (∀ k, 0 < s k) ∧ Nontrivial (Odometer s) ∧
      ∃ (_ : ∀ k, NeZero (s k)),
        Odometer.toInvLim s (Odometer.one s) ≠ InvLimOdometer.one s := by
  let s := Odometer.consBaseSeq 1 2
  have hspos : ∀ k, 0 < s k := fun k ↦ by cases k <;> simp [s]
  have hnz : ∀ k, NeZero (s k) := fun k ↦ ⟨(hspos k).ne'⟩
  refine ⟨s, hspos, ⟨0, ⟨fun | 1 => 1 | _ => 0⟩, fun h ↦ ?_⟩, hnz, fun h ↦ ?_⟩
  · have h1 := congrArg (fun z : Odometer s ↦ z.digits 1) h
    simp only [Odometer.zero_digits] at h1
    change (0 : ZMod (s 1)) = 1 at h1
    rw [show s 1 = 2 from Odometer.consBaseSeq_succ 1 2 0] at h1
    exact absurd h1 (by decide)
  · have h2 := congrArg (fun y : InvLimOdometer s ↦
      (y : ∀ j, ZMod (Odometer.partialProd s j)) 2) h
    have hone0 : Odometer.one s = 0 := by
      ext k
      cases k with
      | zero =>
        rw [Odometer.one_zero_digits, Odometer.zero_digits]
        rw [show s 0 = 1 from Odometer.consBaseSeq_zero 1 2]
        exact Subsingleton.elim _ _
      | succ k => rw [Odometer.one_succ_digits, Odometer.zero_digits]
    rw [hone0, Odometer.coe_toInvLim_apply, Odometer.mixedRadixEval_zero_elem,
      InvLimOdometer.coe_one_apply,
      show Odometer.partialProd s 2 = 2 from by
        rw [Odometer.partialProd_consBaseSeq_succ, pow_one, one_mul]] at h2
    exact absurd h2 (by decide)

end Witnesses

end PaperLib.Dynamics
