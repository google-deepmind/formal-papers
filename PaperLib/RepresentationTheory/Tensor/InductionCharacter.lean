module

public import Mathlib.LinearAlgebra.PiTensorProduct.Finite
public import TauCeti.RepresentationTheory.FDRep.Basic
public import TauCeti.RepresentationTheory.Tensor.Induction.ChangeTransversal.Basic

import PaperLib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.GroupTheory.GroupAction.Period
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.LinearAlgebra.PiTensorProduct.Sigma

/-!
# Cycle-Product Character Formulas for Wreath and Subgroup Tensor Induction

This module proves the trace character formulas for finite indexed tensor maps, permutation
wreath-product tensor representations, and Evens–Dress–Yoshida subgroup tensor induction over an
arbitrary field `k`:

1. Finite indexed tensor trace multiplicativity (`PiTensorProduct.trace_map`) and the single-cycle
   tensor-power trace formula (`PiTensorProduct.trace_map_comp_reindex_finRotate`) via monomial
   bases and cyclic matrix products.
2. The ordered cycle word `TauCeti.WreathProduct.cycleWord`, its conjugation law along the top
   permutation (`TauCeti.WreathProduct.cycleWord_apply_right`), orbit invariance of its trace
   character (`TauCeti.WreathProduct.char_cycleWord_eq_of_mem_orbit`), the orbit-level character
   functional `TauCeti.WreathProduct.orbitChar`, and the wreath-product cycle-product character
   formula (`Representation.char_wreathTensor` and `Representation.char_wreathTensor_eq_prod`).
3. The Evens–Dress–Yoshida character formula for subgroup tensor induction:
   the subgroup-valued coset orbit-power conjugate `Subgroup.cosetOrbitPower`, independence of its
   trace character from both the left transversal and the chosen coset in each `⟨g⟩`-orbit
   (`Subgroup.cosetOrbitChar`), the orbit-product trace formulas for
   `Subgroup.tensorInducedRepresentation` and `Subgroup.ofShrink` tensor induction, and the
   identity, normal-subgroup, and transitive single-cycle specializations.

## Main declarations

* `PiTensorProduct.trace_map`: `LinearMap.trace` of `PiTensorProduct.map f` equals the product of
  the factor traces.
* `TauCeti.WreathProduct.cycleWord`, `TauCeti.WreathProduct.orbitChar`,
  `Representation.char_wreathTensor`, `Representation.char_wreathTensor_eq_prod`: ordered cycle
  word and cycle-product character formula for `ρ.wreathTensor ι`.
* `Subgroup.cosetOrbitPower`, `Subgroup.cosetOrbitChar`,
  `Subgroup.char_tensorInducedRepresentation`,
  `Subgroup.char_tensorInducedRepresentation_eq_prod`,
  `Subgroup.char_ofShrink_tensorInducedRepresentation`: Evens–Dress–Yoshida cycle-product character
  formula for subgroup tensor induction.
* `Subgroup.char_tensorInducedRepresentation_one`,
  `Subgroup.char_tensorInducedRepresentation_of_mem_of_normal`,
  `Subgroup.char_tensorInducedRepresentation_of_orbit_eq_univ`: identity, normal-subgroup, and
  transitive single-cycle specializations.
-/

public section

open scoped TensorProduct

universe u v w x

/-! ### Finite indexed tensor trace multiplicativity and cyclic shift trace -/

namespace PiTensorProduct

section Trace

private theorem sum_prod_chain {k κ : Type*} [Field k] [Fintype κ] [DecidableEq κ] :
    ∀ (m : ℕ) (B : Fin (m + 1) → Matrix κ κ k) (x y : κ),
      (∑ p : Fin m → κ,
        ∏ j : Fin (m + 1),
          B j (@Fin.snoc m (fun _ ↦ κ) p y j) (@Fin.cons m (fun _ ↦ κ) x p j)) =
      ((List.ofFn B).reverse.prod y x)
  | 0, B, x, y => by
    rw [Fintype.sum_subsingleton _ default, Fin.prod_univ_one]
    simp only [List.ofFn_succ, List.ofFn_zero, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.prod_cons, List.prod_nil, mul_one]
    change B 0 (@Fin.snoc 0 (fun _ ↦ κ) default y (Fin.last 0))
      (@Fin.cons 0 (fun _ ↦ κ) x default 0) = B 0 y x
    rw [Fin.snoc_last, Fin.cons_zero]
  | m + 1, B, x, y => by
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m + 1) ↦ κ))
      (fun p : Fin (m + 1) → κ ↦ ∏ j : Fin (m + 2),
        B j (@Fin.snoc (m + 1) (fun _ ↦ κ) p y j) (@Fin.cons (m + 1) (fun _ ↦ κ) x p j)),
      Fintype.sum_prod_type]
    have hstep (z : κ) (q : Fin m → κ) :
        (∏ j : Fin (m + 2),
          B j (@Fin.snoc (m + 1) (fun _ ↦ κ) (@Fin.cons m (fun _ ↦ κ) z q) y j)
            (@Fin.cons (m + 1) (fun _ ↦ κ) x (@Fin.cons m (fun _ ↦ κ) z q) j)) =
        (∏ j : Fin (m + 1),
          B j.succ (@Fin.snoc m (fun _ ↦ κ) q y j) (@Fin.cons m (fun _ ↦ κ) z q j)) *
        B 0 z x := by
      rw [Fin.prod_univ_succ, mul_comm]
      refine congrArg₂ (· * ·) ?_ ?_
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hs : @Fin.snoc (m + 1) (fun _ ↦ κ) (@Fin.cons m (fun _ ↦ κ) z q) y j.succ =
            @Fin.snoc m (fun _ ↦ κ) q y j := by
          refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · simp
          · rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.cons_succ,
              (@Fin.snoc_castSucc m (fun _ ↦ κ) y q i).symm]
        rw [hs, Fin.cons_succ]
      · rw [show (0 : Fin (m + 2)) = Fin.castSucc 0 from rfl, Fin.snoc_castSucc]
        simp only [Fin.castSucc_zero, Fin.cons_zero]
    have h2 (z : κ) :
        (∑ q : Fin m → κ,
          ∏ j : Fin (m + 2),
            B j (@Fin.snoc (m + 1) (fun _ ↦ κ) (Fin.consEquiv (fun _ ↦ κ) (z, q)) y j)
              (@Fin.cons (m + 1) (fun _ ↦ κ) x (Fin.consEquiv (fun _ ↦ κ) (z, q)) j)) =
        ((List.ofFn fun j : Fin (m + 1) ↦ B j.succ).reverse.prod y z) * B 0 z x := by
      simp_rw [Fin.consEquiv_apply, hstep, ← Finset.sum_mul,
        sum_prod_chain m (fun j ↦ B j.succ) z y]
    have hmat : (List.ofFn B).reverse.prod y x =
        ∑ z : κ, ((List.ofFn fun j : Fin (m + 1) ↦ B j.succ).reverse.prod y z) * B 0 z x := by
      rw [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_cons, List.prod_nil,
        mul_one, Matrix.mul_apply]
    rw [hmat]
    exact Fintype.sum_congr _ _ h2

private theorem sum_prod_cycle {k κ : Type*} [Field k] [Fintype κ] [DecidableEq κ]
    (m : ℕ) (B : Fin (m + 1) → Matrix κ κ k) :
    (∑ p : Fin (m + 1) → κ, ∏ j : Fin (m + 1), B j (p j) (p ((finRotate (m + 1)).symm j))) =
      Matrix.trace ((List.ofFn B).reverse.prod) := by
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (m + 1) ↦ κ))
    (fun p : Fin (m + 1) → κ ↦ ∏ j : Fin (m + 1), B j (p j) (p ((finRotate (m + 1)).symm j))),
    Fintype.sum_prod_type, Matrix.trace]
  refine Fintype.sum_congr _ _ fun x ↦ ?_
  rw [Matrix.diag_apply, ← sum_prod_chain m B x x]
  refine Fintype.sum_congr _ _ fun p ↦ ?_
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [Fin.snocEquiv_apply]
  have hrot : @Fin.snoc m (fun _ ↦ κ) p x ((finRotate (m + 1)).symm j) =
      @Fin.cons m (fun _ ↦ κ) x p j := by
    have hfun := congrFun (Fin.snoc_eq_cons_rotate p x) ((finRotate (m + 1)).symm j)
    simpa using hfun
  rw [hrot]

/-- Over a field `k`, the trace of a finite indexed tensor product of endomorphisms
`PiTensorProduct.map f` equals the product of the traces of the coordinate endomorphisms `f i`. -/
@[simp]
theorem trace_map {k : Type u} [Field k] {ι : Type x} [Fintype ι] {M : ι → Type w}
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] [∀ i, Module.Finite k (M i)]
    (f : ∀ i, M i →ₗ[k] M i) :
    LinearMap.trace k (⨂[k] i, M i) (PiTensorProduct.map f) =
      ∏ i, LinearMap.trace k (M i) (f i) := by
  classical
  let b := fun i ↦ Module.finBasis k (M i)
  let B := Basis.piTensorProduct b
  rw [LinearMap.trace_eq_matrix_trace k B]
  simp_rw [LinearMap.trace_eq_matrix_trace k (b _), Matrix.trace, Matrix.diag_apply]
  rw [Fintype.prod_sum]
  refine Fintype.sum_congr _ _ fun p ↦ ?_
  rw [LinearMap.toMatrix_apply, Basis.piTensorProduct_apply, PiTensorProduct.map_tprod,
    Basis.piTensorProduct_repr_tprod_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [LinearMap.toMatrix_apply]

private theorem trace_map_comp_reindex_finRotate {k M : Type*} [Field k]
    [AddCommGroup M] [Module k M] [Module.Finite k M] (m : ℕ) (F : Fin (m + 1) → (M →ₗ[k] M)) :
    LinearMap.trace k (⨂[k] _ : Fin (m + 1), M)
      (PiTensorProduct.map F ∘ₗ
        (PiTensorProduct.reindex k (fun _ : Fin (m + 1) ↦ M) (finRotate (m + 1))).toLinearMap) =
      LinearMap.trace k M (((List.ofFn F).reverse : List (Module.End k M)).prod) := by
  classical
  let b := Module.finBasis k M
  let B := Basis.piTensorProduct (fun _ : Fin (m + 1) ↦ b)
  rw [LinearMap.trace_eq_matrix_trace k B, LinearMap.trace_eq_matrix_trace k b, Matrix.trace]
  have hdiag (p : Fin (m + 1) → Fin (Module.finrank k M)) :
      Matrix.diag (LinearMap.toMatrix B B
        (PiTensorProduct.map F ∘ₗ
          (PiTensorProduct.reindex k (fun _ : Fin (m + 1) ↦ M)
            (finRotate (m + 1))).toLinearMap)) p =
      ∏ j : Fin (m + 1), LinearMap.toMatrix b b (F j) (p j) (p ((finRotate (m + 1)).symm j)) := by
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Basis.piTensorProduct_apply,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, PiTensorProduct.reindex_tprod,
      PiTensorProduct.map_tprod, Basis.piTensorProduct_repr_tprod_apply]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [LinearMap.toMatrix_apply]
  simp_rw [hdiag]
  rw [sum_prod_cycle m (fun j ↦ LinearMap.toMatrix b b (F j))]
  congr 1
  change _ = LinearMap.toMatrixAlgEquiv b _
  rw [map_list_prod (LinearMap.toMatrixAlgEquiv b), List.map_reverse, List.map_ofFn]
  rfl

end Trace

end PiTensorProduct

/-! ### Wreath-product cycle words and cycle-product trace character formula -/

namespace TauCeti.WreathProduct

section CycleWord

variable {D : Type v} {ι : Type x} [Group D]

/-- Ordered cycle word `w_a(i) = d(σ^{m_i - 1}(i)) ⋯ d(σ(i)) d(i) ∈ D` of an element
`a = (d, σ)` in `TauCeti.WreathProduct D ι` at `i : ι`, where
`m_i = Nat.card (MulAction.orbit (Subgroup.zpowers a.right) i)` is the `σ`-orbit length of `i`. -/
noncomputable def cycleWord (a : TauCeti.WreathProduct D ι) (i : ι) : D :=
  ((List.range (Nat.card (MulAction.orbit (Subgroup.zpowers a.right) i))).reverse.map
    fun r ↦ a.left ((a.right ^ r) i)).prod

/-- Unfolding identity for `TauCeti.WreathProduct.cycleWord`. -/
theorem cycleWord_def (a : TauCeti.WreathProduct D ι) (i : ι) :
    a.cycleWord i =
      ((List.range (Nat.card (MulAction.orbit (Subgroup.zpowers a.right) i))).reverse.map
        fun r ↦ a.left ((a.right ^ r) i)).prod := by
  rfl

private theorem natCard_orbit_apply_eq (σ : Equiv.Perm ι) (i : ι) :
    Nat.card (MulAction.orbit (Subgroup.zpowers σ) (σ i)) =
      Nat.card (MulAction.orbit (Subgroup.zpowers σ) i) := by
  have horb : MulAction.orbit (Subgroup.zpowers σ) (σ i) =
      MulAction.orbit (Subgroup.zpowers σ) i :=
    MulAction.orbit_smul (⟨σ, Subgroup.mem_zpowers σ⟩ : Subgroup.zpowers σ) i
  rw [horb]

variable [Finite ι]

private theorem minimalPeriod_eq_natCard_orbit (σ : Equiv.Perm ι) (i : ι) :
    Function.minimalPeriod σ i = Nat.card (MulAction.orbit (Subgroup.zpowers σ) i) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have h1 : Function.minimalPeriod σ i = Function.minimalPeriod (σ • ·) i := rfl
  rw [h1, MulAction.minimalPeriod_eq_card, Nat.card_eq_fintype_card]

/-- On a finite index type `ι`, raising the top permutation `a.right` to the orbit cardinality
`Nat.card (MulAction.orbit (Subgroup.zpowers a.right) i)` fixes `i`. -/
theorem pow_natCard_orbit_apply (a : TauCeti.WreathProduct D ι) (i : ι) :
    (a.right ^ Nat.card (MulAction.orbit (Subgroup.zpowers a.right) i)) i = i := by
  rw [← minimalPeriod_eq_natCard_orbit, Equiv.Perm.coe_pow]
  exact Function.isPeriodicPt_minimalPeriod a.right i

/-- Shifting the basepoint along `a.right` conjugates `a.cycleWord i` by `a.left i`:
`a.cycleWord (a.right i) = a.left i * a.cycleWord i * (a.left i)⁻¹`. -/
theorem cycleWord_apply_right (a : TauCeti.WreathProduct D ι) (i : ι) :
    a.cycleWord (a.right i) = a.left i * a.cycleWord i * (a.left i)⁻¹ := by
  have hm_pos : 0 < Nat.card (MulAction.orbit (Subgroup.zpowers a.right) i) := by
    rw [← minimalPeriod_eq_natCard_orbit]
    have : NeZero (Function.minimalPeriod (a.right • ·) i) := inferInstance
    exact Nat.pos_of_ne_zero this.out
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
  have hn' : Nat.card (MulAction.orbit (Subgroup.zpowers a.right) i) = n + 1 := hn
  rw [cycleWord_def, cycleWord_def, natCard_orbit_apply_eq, hn']
  have hshift : ∀ r, (a.right ^ r) (a.right i) = (a.right ^ (r + 1)) i := fun r ↦ by
    rw [pow_succ, Equiv.Perm.mul_apply]
  simp_rw [hshift]
  have hpow : (a.right ^ (n + 1)) i = i := by rw [← hn']; exact pow_natCard_orbit_apply a i
  have hrange : List.range (n + 1) = 0 :: (List.range n).map Nat.succ := List.range_succ_eq_map
  conv_rhs => rw [hrange]
  rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.map_cons, List.prod_cons, hpow]
  rw [List.reverse_cons, List.map_append, List.prod_append, List.map_singleton,
    List.prod_singleton, pow_zero, Equiv.Perm.coe_one, id_eq, ← List.map_reverse, List.map_map]
  simp only [Function.comp_def, Nat.succ_eq_add_one, mul_assoc, mul_inv_cancel, mul_one]

/-- Over a field `k`, the character value `ρ.character (a.cycleWord i)` is invariant along the
`Subgroup.zpowers a.right`-orbit of `i`. -/
theorem char_cycleWord_eq_of_mem_orbit {k : Type u} {M : Type w} [Field k]
    [AddCommGroup M] [Module k M] (ρ : Representation k D M)
    (a : TauCeti.WreathProduct D ι) {i j : ι}
    (hij : j ∈ MulAction.orbit (Subgroup.zpowers a.right) i) :
    ρ.character (a.cycleWord j) = ρ.character (a.cycleWord i) := by
  have hstep : ∀ x : ι, ρ.character (a.cycleWord (a.right x)) = ρ.character (a.cycleWord x) :=
    fun x ↦ by rw [cycleWord_apply_right, ρ.char_conj]
  have hpow (n : ℕ) (x : ι) :
      ρ.character (a.cycleWord ((a.right ^ n) x)) = ρ.character (a.cycleWord x) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih]
  obtain ⟨⟨_, ⟨z, rfl⟩⟩, rfl⟩ := hij
  change ρ.character (a.cycleWord ((a.right ^ z) i)) = ρ.character (a.cycleWord i)
  cases z with
  | ofNat n => exact hpow n i
  | negSucc n =>
    have hinv := hpow (n + 1) ((a.right ^ Int.negSucc n) i)
    have hcancel : (a.right ^ (n + 1)) ((a.right ^ Int.negSucc n) i) = i := by
      rw [← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add]
      have h0 : ((n + 1 : ℕ) : ℤ) + Int.negSucc n = 0 := by omega
      rw [h0, zpow_zero, Equiv.Perm.coe_one, id_eq]
    rw [hcancel] at hinv
    exact hinv.symm

/-- Orbit-level character functional on `MulAction.orbitRel.Quotient (Subgroup.zpowers a.right) ι`
descending `i ↦ ρ.character (a.cycleWord i)`. -/
noncomputable def orbitChar {k : Type u} {M : Type w} [Field k]
    [AddCommGroup M] [Module k M] (ρ : Representation k D M)
    (a : TauCeti.WreathProduct D ι) :
    MulAction.orbitRel.Quotient (Subgroup.zpowers a.right) ι → k :=
  Quotient.lift (fun i ↦ ρ.character (a.cycleWord i)) fun _ _ h ↦
    char_cycleWord_eq_of_mem_orbit ρ a h

/-- Evaluation of `TauCeti.WreathProduct.orbitChar` on the orbit class `Quotient.mk'' i`. -/
@[simp, grind =]
theorem orbitChar_mk {k : Type u} {M : Type w} [Field k]
    [AddCommGroup M] [Module k M] (ρ : Representation k D M)
    (a : TauCeti.WreathProduct D ι) (i : ι) :
    orbitChar ρ a (Quotient.mk'' i) = ρ.character (a.cycleWord i) := by
  rfl

/-- Evaluating `orbitChar ρ a O` at any representative `i ∈ O.orbit` yields
`ρ.character (a.cycleWord i)`. -/
theorem orbitChar_eq_of_mem_orbit {k : Type u} {M : Type w} [Field k]
    [AddCommGroup M] [Module k M] (ρ : Representation k D M)
    (a : TauCeti.WreathProduct D ι)
    {O : MulAction.orbitRel.Quotient (Subgroup.zpowers a.right) ι} {i : ι} (hi : i ∈ O.orbit) :
    orbitChar ρ a O = ρ.character (a.cycleWord i) := by
  rw [← MulAction.orbitRel.Quotient.mem_orbit.mp hi, orbitChar_mk]

end CycleWord

end TauCeti.WreathProduct

namespace Representation

section WreathCharacter

private theorem ofFn_eq_map_range {α : Type*} :
    ∀ (m : ℕ) (f : ℕ → α), List.ofFn (fun j : Fin m ↦ f j) = (List.range m).map f
  | 0, _ => rfl
  | m + 1, f => by
    rw [List.ofFn_succ, List.range_succ_eq_map, List.map_cons, List.map_map,
      ← ofFn_eq_map_range m (f ∘ Nat.succ)]
    rfl

private noncomputable def orbitFinEquiv {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) (i : ι) (n : ℕ)
    (hn : Nat.card (MulAction.orbit (Subgroup.zpowers σ) i) = n + 1) :
    Fin (n + 1) ≃ MulAction.orbit (Subgroup.zpowers σ) i := by
  have hcard : Function.minimalPeriod (σ • ·) i = n + 1 :=
    (TauCeti.WreathProduct.minimalPeriod_eq_natCard_orbit σ i).trans hn
  have : NeZero (Function.minimalPeriod (σ • ·) i) := ⟨by omega⟩
  exact (finCongr hcard.symm).trans
    ((ZMod.finEquiv (Function.minimalPeriod (σ • ·) i)).toEquiv.trans
      (MulAction.orbitZPowersEquiv σ i).symm)

private theorem orbitFinEquiv_apply_val {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) (i : ι) (n : ℕ)
    (hn : Nat.card (MulAction.orbit (Subgroup.zpowers σ) i) = n + 1) (j : Fin (n + 1)) :
    ((orbitFinEquiv σ i n hn j : MulAction.orbit (Subgroup.zpowers σ) i) : ι) =
      (σ ^ (j : ℕ)) i := by
  have hcard : Function.minimalPeriod (σ • ·) i = n + 1 :=
    (TauCeti.WreathProduct.minimalPeriod_eq_natCard_orbit σ i).trans hn
  have : NeZero (Function.minimalPeriod (σ • ·) i) := ⟨by omega⟩
  dsimp only [orbitFinEquiv, _root_.Equiv.trans_apply, RingEquiv.toEquiv_eq_coe,
    RingEquiv.coe_toEquiv]
  rw [ZMod.finEquiv_apply, finCongr_apply, Fin.val_cast, ← Int.cast_natCast (j : ℕ),
    MulAction.orbitZPowersEquiv_symm_apply' _ _ (j : ℕ)]
  change ((((⟨σ, Subgroup.mem_zpowers σ⟩ : Subgroup.zpowers σ) ^ (j : ℤ) : Subgroup.zpowers σ) :
    Equiv.Perm ι) • i) = _
  rw [Subgroup.coe_zpow, zpow_natCast, Equiv.Perm.smul_def]

private theorem orbitFinEquiv_finRotate {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) (i : ι) (n : ℕ)
    (hn : Nat.card (MulAction.orbit (Subgroup.zpowers σ) i) = n + 1) (j : Fin (n + 1)) :
    ((orbitFinEquiv σ i n hn (finRotate (n + 1) j) : MulAction.orbit (Subgroup.zpowers σ) i) : ι) =
      σ (orbitFinEquiv σ i n hn j : ι) := by
  rw [orbitFinEquiv_apply_val, orbitFinEquiv_apply_val]
  by_cases hj : j = Fin.last n
  · subst hj
    rw [finRotate_last, Fin.val_zero, pow_zero, Equiv.Perm.coe_one, id_eq, Fin.val_last]
    have hm : Function.minimalPeriod σ i = n + 1 :=
      (TauCeti.WreathProduct.minimalPeriod_eq_natCard_orbit σ i).trans hn
    have hpow : (σ ^ (n + 1)) i = i := by
      rw [← hm, Equiv.Perm.coe_pow]
      exact Function.isPeriodicPt_minimalPeriod σ i
    rw [pow_succ', Equiv.Perm.mul_apply] at hpow
    exact hpow.symm
  · rw [coe_finRotate_of_ne_last hj, pow_succ', Equiv.Perm.mul_apply]

private noncomputable def orbitPerm {ι : Type*} (σ : Equiv.Perm ι)
    (O : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) ι) :
    Equiv.Perm O.orbit where
  toFun x := ⟨σ x.val,
    MulAction.orbitRel.Quotient.mapsTo_smul_orbit
      (⟨σ, Subgroup.mem_zpowers σ⟩ : Subgroup.zpowers σ) O x.property⟩
  invFun x := ⟨σ.symm x.val,
    MulAction.orbitRel.Quotient.mapsTo_smul_orbit
      (⟨σ⁻¹, Subgroup.inv_mem _ (Subgroup.mem_zpowers σ)⟩ : Subgroup.zpowers σ) O x.property⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply x.val)
  right_inv x := Subtype.ext (σ.apply_symm_apply x.val)

private noncomputable def orbitOp {k D ι M : Type*} [CommSemiring k] [Group D]
    [AddCommMonoid M] [Module k M] (ρ : Representation k D M) (a : TauCeti.WreathProduct D ι)
    (O : MulAction.orbitRel.Quotient (Subgroup.zpowers a.right) ι) :
    Module.End k (⨂[k] _ : O.orbit, M) :=
  PiTensorProduct.map (fun x : O.orbit ↦ ρ (a.left x.val)) ∘ₗ
    (PiTensorProduct.reindex k (fun _ : O.orbit ↦ M) (orbitPerm a.right O)).toLinearMap

private noncomputable def orbitRegroupEquiv {k ι M : Type*} [CommSemiring k] [Fintype ι]
    [AddCommMonoid M] [Module k M] (σ : Equiv.Perm ι) :
    (⨂[k] O : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) ι, ⨂[k] _ : O.orbit, M) ≃ₗ[k]
      (⨂[k] _ : ι, M) :=
  have : Finite (MulAction.orbitRel.Quotient (Subgroup.zpowers σ) ι) :=
    Finite.of_surjective (Quotient.mk'' : ι → _) Quotient.mk''_surjective
  (PiTensorProduct.sigmaEquiv (R := k) (M := fun _ _ ↦ M)).trans
    (PiTensorProduct.reindex k (fun _ ↦ M)
      (MulAction.selfEquivSigmaOrbits' (Subgroup.zpowers σ) ι).symm)

private theorem orbitRegroupEquiv_conj {k D ι M : Type*} [CommSemiring k] [Group D] [Fintype ι]
    [AddCommMonoid M] [Module k M] (ρ : Representation k D M) (a : TauCeti.WreathProduct D ι) :
    (orbitRegroupEquiv (M := M) (k := k) a.right).conj (PiTensorProduct.map (orbitOp ρ a)) =
      ρ.wreathTensor ι a := by
  have : Finite (MulAction.orbitRel.Quotient (Subgroup.zpowers a.right) ι) :=
    Finite.of_surjective (Quotient.mk'' : ι → _) Quotient.mk''_surjective
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro m
  dsimp only [LinearMap.compMultilinearMap_apply, LinearEquiv.conj_apply_apply, orbitRegroupEquiv,
    LinearEquiv.trans_symm, LinearEquiv.trans_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]
  rw [PiTensorProduct.reindex_symm, _root_.Equiv.symm_symm, PiTensorProduct.reindex_tprod,
    PiTensorProduct.sigmaEquiv_symm_tprod, PiTensorProduct.map_tprod]
  have hinner : (fun i : MulAction.orbitRel.Quotient (Subgroup.zpowers a.right) ι ↦
      orbitOp ρ a i
        (PiTensorProduct.tprod k fun j : i.orbit ↦
          m ((MulAction.selfEquivSigmaOrbits' (Subgroup.zpowers a.right) ι).symm ⟨i, j⟩))) =
      fun i ↦ PiTensorProduct.tprod k fun j : i.orbit ↦
        ρ (a.left j.val)
          (m ((MulAction.selfEquivSigmaOrbits' (Subgroup.zpowers a.right) ι).symm
            ⟨i, (orbitPerm a.right i).symm j⟩)) := by
    funext i
    simp [orbitOp]
  rw [hinner, PiTensorProduct.sigmaEquiv_tprod, PiTensorProduct.reindex_tprod,
    Representation.wreathTensor_apply_tprod]
  rfl

private theorem trace_orbitOp {k D ι M : Type*} [Field k] [Group D] [Finite ι]
    [AddCommGroup M] [Module k M] [Module.Finite k M]
    (ρ : Representation k D M) (a : TauCeti.WreathProduct D ι)
    (O : MulAction.orbitRel.Quotient (Subgroup.zpowers a.right) ι)
    (i : ι) (hi : i ∈ O.orbit) :
    LinearMap.trace k (⨂[k] _ : O.orbit, M) (orbitOp ρ a O) = ρ.character (a.cycleWord i) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hOeq : O.orbit = MulAction.orbit (Subgroup.zpowers a.right) i := by
    have hmk : (Quotient.mk'' i : MulAction.orbitRel.Quotient (Subgroup.zpowers a.right) ι) = O :=
      MulAction.orbitRel.Quotient.mem_orbit.mp hi
    rw [← hmk, MulAction.orbitRel.Quotient.orbit_mk]
  have hm_pos : 0 < Nat.card (MulAction.orbit (Subgroup.zpowers a.right) i) := by
    classical
    have : Nonempty (MulAction.orbit (Subgroup.zpowers a.right) i) :=
      (MulAction.nonempty_orbit i).to_subtype
    exact Nat.card_pos
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
  let e : Fin (n + 1) ≃ O.orbit := (orbitFinEquiv a.right i n hn).trans (Set.equivOfEq hOeq.symm)
  let E : (⨂[k] _ : Fin (n + 1), M) ≃ₗ[k] (⨂[k] _ : O.orbit, M) :=
    PiTensorProduct.reindex k (fun _ ↦ M) e
  let F : Fin (n + 1) → (M →ₗ[k] M) := fun j ↦ ρ (a.left ((a.right ^ (j : ℕ)) i))
  have hconj : E.conj (PiTensorProduct.map F ∘ₗ
      (PiTensorProduct.reindex k (fun _ : Fin (n + 1) ↦ M) (finRotate (n + 1))).toLinearMap) =
      orbitOp ρ a O := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro m
    dsimp only [LinearMap.compMultilinearMap_apply, LinearEquiv.conj_apply_apply, E, orbitOp,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [PiTensorProduct.reindex_symm, PiTensorProduct.reindex_tprod,
      PiTensorProduct.reindex_tprod, PiTensorProduct.map_tprod, PiTensorProduct.reindex_tprod,
      PiTensorProduct.reindex_tprod, PiTensorProduct.map_tprod]
    congr 1
    funext x
    have he_val : ∀ j : Fin (n + 1), (e j : ι) = (orbitFinEquiv a.right i n hn j : ι) :=
      fun _ ↦ rfl
    have hval : (a.right ^ (e.symm x : ℕ)) i = x.val := by
      rw [← orbitFinEquiv_apply_val a.right i n hn (e.symm x), ← he_val]
      exact congrArg Subtype.val (e.apply_symm_apply x)
    have hrot : e ((finRotate (n + 1)).symm (e.symm x)) = (orbitPerm a.right O).symm x := by
      apply (orbitPerm a.right O).injective
      rw [_root_.Equiv.apply_symm_apply]
      apply Subtype.ext
      change a.right (e ((finRotate (n + 1)).symm (e.symm x)) : ι) = x.val
      rw [he_val, ← orbitFinEquiv_finRotate, _root_.Equiv.apply_symm_apply, ← he_val]
      exact congrArg Subtype.val (e.apply_symm_apply x)
    dsimp only [F]
    rw [_root_.Equiv.symm_symm, hval, hrot]
  rw [← hconj, LinearMap.trace_conj', PiTensorProduct.trace_map_comp_reindex_finRotate]
  have hn' : Nat.card (MulAction.orbit (Subgroup.zpowers a.right) i) = n + 1 := hn
  rw [Representation.character, TauCeti.WreathProduct.cycleWord_def, hn']
  congr 1
  have hlist : (List.ofFn F).reverse =
      ((List.range (n + 1)).reverse.map fun r ↦ a.left ((a.right ^ r) i)).map ρ := by
    rw [ofFn_eq_map_range (n + 1) (fun r ↦ ρ (a.left ((a.right ^ r) i))),
      ← List.map_reverse, List.map_map]
    rfl
  rw [hlist, ← map_list_prod]

variable {k : Type u} {D : Type v} {M : Type w} [Field k] [Group D]
  [AddCommGroup M] [Module k M] [Module.Finite k M]

/-- **Wreath-product cycle-product trace character formula** (`finprod` form). Over any field `k`,
the trace character of `ρ.wreathTensor ι` at `a = (d, σ)` equals the product over all
`⟨σ⟩`-orbits `O` on `ι` of `TauCeti.WreathProduct.orbitChar ρ a O`. -/
theorem char_wreathTensor (ρ : Representation k D M) (ι : Type x) [Finite ι]
    (a : TauCeti.WreathProduct D ι) :
    (ρ.wreathTensor ι).character a =
      ∏ᶠ O : MulAction.orbitRel.Quotient (Subgroup.zpowers a.right) ι, a.orbitChar ρ O := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have : Finite (MulAction.orbitRel.Quotient (Subgroup.zpowers a.right) ι) :=
    Finite.of_surjective (Quotient.mk'' : ι → _) Quotient.mk''_surjective
  let _ : Fintype (MulAction.orbitRel.Quotient (Subgroup.zpowers a.right) ι) :=
    Fintype.ofFinite _
  let _ : ∀ O : MulAction.orbitRel.Quotient (Subgroup.zpowers a.right) ι, Fintype O.orbit :=
    fun O ↦ Fintype.ofFinite O.orbit
  rw [finprod_eq_prod_of_fintype, Representation.character, ← orbitRegroupEquiv_conj ρ a,
    LinearMap.trace_conj', PiTensorProduct.trace_map]
  refine Finset.prod_congr rfl fun O _ ↦ ?_
  obtain ⟨i, hi⟩ := O.nonempty_orbit
  rw [trace_orbitOp ρ a O i hi, a.orbitChar_eq_of_mem_orbit ρ hi]

/-- **Wreath-product cycle-product trace character formula** (`Finset.prod` form). -/
theorem char_wreathTensor_eq_prod (ρ : Representation k D M) (ι : Type x) [Finite ι]
    (a : TauCeti.WreathProduct D ι)
    [Fintype (MulAction.orbitRel.Quotient (Subgroup.zpowers a.right) ι)] :
    (ρ.wreathTensor ι).character a =
      ∏ O : MulAction.orbitRel.Quotient (Subgroup.zpowers a.right) ι, a.orbitChar ρ O := by
  rw [char_wreathTensor, finprod_eq_prod_of_fintype]

/-- **Wreath-product cycle-product trace character formula** evaluated on an arbitrary choice of
orbit representatives `rep : MulAction.orbitRel.Quotient (Subgroup.zpowers a.right) ι → ι`. -/
theorem char_wreathTensor_eq_prod_rep (ρ : Representation k D M) (ι : Type x) [Finite ι]
    (a : TauCeti.WreathProduct D ι)
    [Fintype (MulAction.orbitRel.Quotient (Subgroup.zpowers a.right) ι)]
    (rep : MulAction.orbitRel.Quotient (Subgroup.zpowers a.right) ι → ι)
    (hrep : ∀ O, rep O ∈ O.orbit) :
    (ρ.wreathTensor ι).character a =
      ∏ O : MulAction.orbitRel.Quotient (Subgroup.zpowers a.right) ι,
        ρ.character (a.cycleWord (rep O)) := by
  rw [char_wreathTensor_eq_prod]
  exact Finset.prod_congr rfl fun O _ ↦ a.orbitChar_eq_of_mem_orbit ρ (hrep O)

end WreathCharacter

end Representation

/-! ### Evens–Dress–Yoshida cycle-product character formula for subgroup tensor induction -/

namespace Subgroup

open TauCeti

section CosetOrbitPower

variable {G : Type v} [Group G] (U : Subgroup G)

private theorem prod_lWord_range_succ_reverse (r_s : G ⧸ U → G) (g : G) (x : G ⧸ U) :
    ∀ n : ℕ,
      (((List.range (n + 1)).reverse.map fun r ↦ lWord U r_s (g ^ r • x) g).prod) =
        (r_s (g ^ n • x))⁻¹ * g ^ (n + 1) * r_s (g⁻¹ • x)
  | 0 => by simp [lWord_def]
  | n + 1 => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.prod_cons, prod_lWord_range_succ_reverse r_s g x n]
    simp only [lWord_def]
    have hsmul : g⁻¹ • (g ^ (n + 1) • x) = g ^ n • x := by
      rw [pow_succ', ← mul_smul, inv_mul_cancel_left]
    rw [hsmul, pow_succ' g (n + 1)]
    group

variable [U.FiniteIndex]

/-- For a finite-index subgroup `U ≤ G`, acting on a coset `x : G ⧸ U` by `g ^ m_x` (where `m_x` is
the `⟨g⟩`-orbit cardinality of `x`) fixes `x`. -/
theorem pow_natCard_orbit_smul_coset (g : G) (x : G ⧸ U) :
    g ^ Nat.card (MulAction.orbit (Subgroup.zpowers g) x) • x = x := by
  let _ := U.fintypeQuotientOfFiniteIndex
  classical
  have hm : MulAction.period g x = Nat.card (MulAction.orbit (Subgroup.zpowers g) x) := by
    rw [MulAction.period_eq_minimalPeriod, MulAction.minimalPeriod_eq_card,
      Nat.card_eq_fintype_card]
  rw [← hm, MulAction.pow_period_smul]

/-- For a finite-index subgroup `U ≤ G`, left transversal `s`, `g : G`, and coset `x : G ⧸ U` with
`⟨g⟩`-orbit length `m_x`, the conjugate `r_s(x)⁻¹ * g ^ m_x * r_s(x)` lies in `U`. -/
theorem inv_leftTransversalRep_mul_pow_mem (s : U.LeftTransversal) (g : G) (x : G ⧸ U) :
    (leftTransversalRep U s x)⁻¹ *
      g ^ Nat.card (MulAction.orbit (Subgroup.zpowers g) x) *
      leftTransversalRep U s x ∈ U := by
  have hfix := pow_natCard_orbit_smul_coset U g x
  have hword := lWord_mem U (leftTransversalRep U s) (leftTransversalRep_mk U s)
    x (g ^ Nat.card (MulAction.orbit (Subgroup.zpowers g) x))
  have hinv : (g ^ Nat.card (MulAction.orbit (Subgroup.zpowers g) x))⁻¹ • x = x := by
    rw [inv_smul_eq_iff, hfix]
  rwa [lWord_def, hinv] at hword

/-- The subgroup element `r_s(x)⁻¹ * g ^ |⟨g⟩ • x| * r_s(x) ∈ U` entering the Evens–Dress–Yoshida
cycle-product character formula at coset `x : G ⧸ U`. -/
noncomputable def cosetOrbitPower (s : U.LeftTransversal) (g : G) (x : G ⧸ U) : U :=
  ⟨(leftTransversalRep U s x)⁻¹ *
      g ^ Nat.card (MulAction.orbit (Subgroup.zpowers g) x) *
      leftTransversalRep U s x,
    inv_leftTransversalRep_mul_pow_mem U s g x⟩

/-- Coercion of `Subgroup.cosetOrbitPower` to the ambient group `G`. -/
@[simp, grind =]
theorem coe_cosetOrbitPower (s : U.LeftTransversal) (g : G) (x : G ⧸ U) :
    (U.cosetOrbitPower s g x : G) =
      (leftTransversalRep U s x)⁻¹ *
        g ^ Nat.card (MulAction.orbit (Subgroup.zpowers g) x) *
        leftTransversalRep U s x := by
  rfl

omit [U.FiniteIndex] in
private theorem monomialHom_right_pow_apply (s : U.LeftTransversal) (g : G) (r : ℕ) (x : G ⧸ U) :
    ((U.monomialHom s g).right ^ r) x = g ^ r • x := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, monomialHom_right, ← mul_smul, ← pow_succ']

omit [U.FiniteIndex] in
private theorem orbit_monomialHom_eq (s : U.LeftTransversal) (g : G) (x : G ⧸ U) :
    MulAction.orbit (Subgroup.zpowers (U.monomialHom s g).right) x =
      MulAction.orbit (Subgroup.zpowers g) x := by
  have hhom : (U.monomialHom s g).right = MulAction.toPermHom G (G ⧸ U) g := by
    ext y
    exact monomialHom_right U s g y
  ext y
  simp only [MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨_, ⟨z, rfl⟩⟩, rfl⟩
    refine ⟨⟨g ^ z, Subgroup.zpow_mem_zpowers g z⟩, ?_⟩
    change g ^ z • x = (((U.monomialHom s g).right ^ z) x)
    rw [hhom, ← map_zpow, MulAction.toPermHom_apply, MulAction.toPerm_apply]
  · rintro ⟨⟨_, ⟨z, rfl⟩⟩, rfl⟩
    refine ⟨⟨(U.monomialHom s g).right ^ z, Subgroup.zpow_mem_zpowers _ z⟩, ?_⟩
    change (((U.monomialHom s g).right ^ z) x) = g ^ z • x
    rw [hhom, ← map_zpow, MulAction.toPermHom_apply, MulAction.toPerm_apply]

private theorem monomialHom_left_mul_cycleWord_mul_inv (s : U.LeftTransversal) (g : G) (x : G ⧸ U) :
    (U.monomialHom s g).left x * (U.monomialHom s g).cycleWord x *
        ((U.monomialHom s g).left x)⁻¹ =
      U.cosetOrbitPower s g x := by
  have horb := orbit_monomialHom_eq U s g x
  have hm_pos : 0 < Nat.card (MulAction.orbit (Subgroup.zpowers g) x) := by
    let _ := U.fintypeQuotientOfFiniteIndex
    classical
    have : Nonempty (MulAction.orbit (Subgroup.zpowers g) x) :=
      (MulAction.nonempty_orbit x).to_subtype
    exact Nat.card_pos
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
  have hn' : Nat.card (MulAction.orbit (Subgroup.zpowers g) x) = n + 1 := hn
  apply Subtype.ext
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, coe_cosetOrbitPower,
    WreathProduct.cycleWord_def, horb, hn']
  have hcoe_prod : (((List.range (n + 1)).reverse.map
      fun r ↦ (U.monomialHom s g).left (((U.monomialHom s g).right ^ r) x)).prod : G) =
      (((List.range (n + 1)).reverse.map
        fun r ↦ lWord U (leftTransversalRep U s) (g ^ r • x) g).prod) := by
    change U.subtype _ = _
    rw [map_list_prod, List.map_map]
    refine congrArg List.prod (congrArg (List.map · (List.range (n + 1)).reverse) ?_)
    funext r
    simp [monomialHom_right_pow_apply]
  rw [hcoe_prod, prod_lWord_range_succ_reverse U (leftTransversalRep U s) g x n]
  have hfix : g ^ (n + 1) • x = x := hn' ▸ pow_natCard_orbit_smul_coset U g x
  have hpred : g ^ n • x = g⁻¹ • x := by
    calc
      g ^ n • x = g⁻¹ • (g ^ (n + 1) • x) := by rw [pow_succ', ← mul_smul, inv_mul_cancel_left]
      _ = g⁻¹ • x := by rw [hfix]
  rw [hpred]
  simp only [monomialHom_left, lWord_def]
  group

end CosetOrbitPower

section EDYCharacter

variable {k : Type u} {G : Type v} {M : Type w} [Field k] [Group G]
  (U : Subgroup G) [U.FiniteIndex] [AddCommGroup M] [Module k M]

/-- Evaluating `ρ.character` on `U.cosetOrbitPower s g x` agrees with evaluating `ρ.character` on
the monomial wreath cycle word `(U.monomialHom s g).cycleWord x`. -/
theorem char_cycleWord_monomialHom (s : U.LeftTransversal) (ρ : Representation k U M)
    (g : G) (x : G ⧸ U) :
    ρ.character ((U.monomialHom s g).cycleWord x) = ρ.character (U.cosetOrbitPower s g x) := by
  rw [← monomialHom_left_mul_cycleWord_mul_inv U s g x, ρ.char_conj]

/-- Independence of `ρ.character (U.cosetOrbitPower s g x)` from the choice of left transversal `s`.
-/
theorem char_cosetOrbitPower_eq_of_transversal (s t : U.LeftTransversal)
    (ρ : Representation k U M) (g : G) (x : G ⧸ U) :
    ρ.character (U.cosetOrbitPower s g x) = ρ.character (U.cosetOrbitPower t g x) := by
  let d : U := ⟨transversalDiff U (leftTransversalRep U s) (leftTransversalRep U t) x,
    transversalDiff_mem U _ _ (leftTransversalRep_mk U s) (leftTransversalRep_mk U t) x⟩
  have hconj : U.cosetOrbitPower s g x = d * U.cosetOrbitPower t g x * d⁻¹ := by
    apply Subtype.ext
    simp only [d, Subgroup.coe_mul, Subgroup.coe_inv, coe_cosetOrbitPower, transversalDiff_def]
    group
  rw [hconj, ρ.char_conj]

/-- Orbit invariance of `ρ.character (U.cosetOrbitPower s g x)` along `Subgroup.zpowers g`-orbits
on `G ⧸ U`. -/
theorem char_cosetOrbitPower_eq_of_mem_orbit (s : U.LeftTransversal) (ρ : Representation k U M)
    (g : G) {x y : G ⧸ U} (hxy : y ∈ MulAction.orbit (Subgroup.zpowers g) x) :
    ρ.character (U.cosetOrbitPower s g y) = ρ.character (U.cosetOrbitPower s g x) := by
  let _ := U.fintypeQuotientOfFiniteIndex
  rw [← char_cycleWord_monomialHom, ← char_cycleWord_monomialHom]
  exact (U.monomialHom s g).char_cycleWord_eq_of_mem_orbit ρ
    ((orbit_monomialHom_eq U s g x).symm ▸ hxy)

/-- Canonical transversal-independent orbit-level character functional on
`MulAction.orbitRel.Quotient (Subgroup.zpowers g) (G ⧸ U)` assigning to each `⟨g⟩`-orbit `O` the
character value `ρ.character (r_s(x)⁻¹ * g ^ |O| * r_s(x))` for any transversal `s` and coset
`x ∈ O`. -/
noncomputable def cosetOrbitChar (ρ : Representation k U M) (g : G) :
    MulAction.orbitRel.Quotient (Subgroup.zpowers g) (G ⧸ U) → k :=
  let s : U.LeftTransversal := ⟨Set.range Quotient.out,
    Subgroup.isComplement_range_left QuotientGroup.out_eq'⟩
  Quotient.lift (fun x : G ⧸ U ↦ ρ.character (U.cosetOrbitPower s g x)) fun _ _ h ↦
    char_cosetOrbitPower_eq_of_mem_orbit U s ρ g h

/-- Evaluating `Subgroup.cosetOrbitChar` at `Quotient.mk'' x` equals
`ρ.character (U.cosetOrbitPower s g x)` for every left transversal `s`. -/
theorem cosetOrbitChar_mk (s : U.LeftTransversal) (ρ : Representation k U M)
    (g : G) (x : G ⧸ U) :
    U.cosetOrbitChar ρ g (Quotient.mk'' x) = ρ.character (U.cosetOrbitPower s g x) :=
  char_cosetOrbitPower_eq_of_transversal U _ s ρ g x

/-- Evaluating `Subgroup.cosetOrbitChar` on an orbit `O` agrees with
`ρ.character (U.cosetOrbitPower s g x)` for any left transversal `s` and any coset `x ∈ O.orbit`. -/
theorem cosetOrbitChar_eq_of_mem_orbit (s : U.LeftTransversal) (ρ : Representation k U M)
    (g : G) {O : MulAction.orbitRel.Quotient (Subgroup.zpowers g) (G ⧸ U)} {x : G ⧸ U}
    (hx : x ∈ O.orbit) :
    U.cosetOrbitChar ρ g O = ρ.character (U.cosetOrbitPower s g x) := by
  rw [← MulAction.orbitRel.Quotient.mem_orbit.mp hx, cosetOrbitChar_mk U s]

private noncomputable def orbitQuotientMonomialEquiv (s : U.LeftTransversal) (g : G) :
    MulAction.orbitRel.Quotient (Subgroup.zpowers (U.monomialHom s g).right) (G ⧸ U) ≃
      MulAction.orbitRel.Quotient (Subgroup.zpowers g) (G ⧸ U) :=
  Quotient.congr (_root_.Equiv.refl (G ⧸ U)) fun x y ↦ by
    change x ∈ MulAction.orbit _ y ↔ x ∈ MulAction.orbit _ y
    rw [orbit_monomialHom_eq]

variable [Module.Finite k M]

/-- **Evens–Dress–Yoshida character formula for tensor induction** (`finprod` form). Over any field
`k` and finite-index subgroup `U ≤ G` with left transversal `s`, the trace character of
`U.tensorInducedRepresentation s ρ` at `g : G` equals the product over all `⟨g⟩`-orbits `O` on
`G ⧸ U` of `U.cosetOrbitChar ρ g O` (and is in particular independent of `s`). -/
theorem char_tensorInducedRepresentation (s : U.LeftTransversal)
    (ρ : Representation k U M) (g : G) :
    (U.tensorInducedRepresentation s ρ).character g =
      ∏ᶠ O : MulAction.orbitRel.Quotient (Subgroup.zpowers g) (G ⧸ U),
        U.cosetOrbitChar ρ g O := by
  classical
  let _ := U.fintypeQuotientOfFiniteIndex
  have : Finite
      (MulAction.orbitRel.Quotient (Subgroup.zpowers (U.monomialHom s g).right) (G ⧸ U)) :=
    Finite.of_surjective (Quotient.mk'' : G ⧸ U → _) Quotient.mk''_surjective
  have : Finite (MulAction.orbitRel.Quotient (Subgroup.zpowers g) (G ⧸ U)) :=
    Finite.of_surjective (Quotient.mk'' : G ⧸ U → _) Quotient.mk''_surjective
  let _ : Fintype
      (MulAction.orbitRel.Quotient (Subgroup.zpowers (U.monomialHom s g).right) (G ⧸ U)) :=
    Fintype.ofFinite _
  let _ : Fintype (MulAction.orbitRel.Quotient (Subgroup.zpowers g) (G ⧸ U)) := Fintype.ofFinite _
  have hpull : (U.tensorInducedRepresentation s ρ).character g =
      (ρ.wreathTensor (G ⧸ U)).character (U.monomialHom s g) := by
    rw [Representation.character, Representation.character]
    congr 1
    exact LinearMap.ext (U.tensorInducedRepresentation_apply s ρ g)
  rw [hpull, ρ.char_wreathTensor_eq_prod, finprod_eq_prod_of_fintype]
  refine Fintype.prod_equiv (orbitQuotientMonomialEquiv U s g) _ _ fun O ↦ ?_
  induction O using Quotient.inductionOn with
  | _ x =>
    change (U.monomialHom s g).orbitChar ρ (Quotient.mk'' x) =
      U.cosetOrbitChar ρ g (Quotient.mk'' x)
    rw [WreathProduct.orbitChar_mk, cosetOrbitChar_mk U s, char_cycleWord_monomialHom]

/-- **Evens–Dress–Yoshida character formula for tensor induction** (`Finset.prod` form). -/
theorem char_tensorInducedRepresentation_eq_prod (s : U.LeftTransversal)
    (ρ : Representation k U M) (g : G)
    [Fintype (MulAction.orbitRel.Quotient (Subgroup.zpowers g) (G ⧸ U))] :
    (U.tensorInducedRepresentation s ρ).character g =
      ∏ O : MulAction.orbitRel.Quotient (Subgroup.zpowers g) (G ⧸ U),
        U.cosetOrbitChar ρ g O := by
  rw [char_tensorInducedRepresentation, finprod_eq_prod_of_fintype]

/-- **Evens–Dress–Yoshida character formula** evaluated on any system of coset orbit
representatives `rep : MulAction.orbitRel.Quotient (Subgroup.zpowers g) (G ⧸ U) → G ⧸ U`. -/
theorem char_tensorInducedRepresentation_eq_prod_rep (s : U.LeftTransversal)
    (ρ : Representation k U M) (g : G)
    [Fintype (MulAction.orbitRel.Quotient (Subgroup.zpowers g) (G ⧸ U))]
    (rep : MulAction.orbitRel.Quotient (Subgroup.zpowers g) (G ⧸ U) → G ⧸ U)
    (hrep : ∀ O, rep O ∈ O.orbit) :
    (U.tensorInducedRepresentation s ρ).character g =
      ∏ O : MulAction.orbitRel.Quotient (Subgroup.zpowers g) (G ⧸ U),
        ρ.character (U.cosetOrbitPower s g (rep O)) := by
  rw [char_tensorInducedRepresentation_eq_prod]
  exact Finset.prod_congr rfl fun O _ ↦ U.cosetOrbitChar_eq_of_mem_orbit s ρ g (hrep O)

/-- **Evens–Dress–Yoshida character formula** for the universe-shrunk `FDRep k G` object
`FDRep.ofShrink (U.tensorInducedRepresentation s V.ρ)`. -/
theorem char_ofShrink_tensorInducedRepresentation (s : U.LeftTransversal)
    (V : FDRep k U) (g : G) :
    (let _ := U.fintypeQuotientOfFiniteIndex
    FDRep.ofShrink (U.tensorInducedRepresentation s V.ρ)).character g =
      ∏ᶠ O : MulAction.orbitRel.Quotient (Subgroup.zpowers g) (G ⧸ U),
        U.cosetOrbitChar V.ρ g O := by
  let _ := U.fintypeQuotientOfFiniteIndex
  rw [FDRep.character_ofShrink, char_tensorInducedRepresentation]

/-! ### Identity, normal-subgroup, and transitive single-cycle specializations -/

/-- Specialization at `g = 1`: the character of `U.tensorInducedRepresentation s ρ` at the identity
equals `(Module.finrank k M : k) ^ U.index`. -/
theorem char_tensorInducedRepresentation_one (s : U.LeftTransversal)
    (ρ : Representation k U M) :
    (U.tensorInducedRepresentation s ρ).character 1 = (Module.finrank k M : k) ^ U.index := by
  let _ := U.fintypeQuotientOfFiniteIndex
  rw [Representation.character, map_one, LinearMap.trace_one,
    PiTensorProduct.finrank_piTensorProduct]
  simp [U.index_eq_card, Nat.card_eq_fintype_card]

omit [Field k] [U.FiniteIndex] [AddCommGroup M] [Module k M] [Module.Finite k M] in
private noncomputable def singletonOrbitQuotientEquiv {g : G} (hfix : ∀ x : G ⧸ U, g • x = x) :
    (G ⧸ U) ≃ MulAction.orbitRel.Quotient (Subgroup.zpowers g) (G ⧸ U) where
  toFun := Quotient.mk''
  invFun := Quotient.lift id fun x y hxy ↦ by
    obtain ⟨⟨_, ⟨z, rfl⟩⟩, rfl⟩ := hxy
    have hz (n : ℕ) : (g ^ n) • y = y := by
      induction n with
      | zero => rw [pow_zero, one_smul]
      | succ n ih => rw [pow_succ', mul_smul, ih, hfix]
    change g ^ z • y = y
    cases z with
    | ofNat n =>
      change g ^ (n : ℤ) • y = y
      rw [zpow_natCast]
      exact hz n
    | negSucc n =>
      rw [zpow_negSucc, inv_smul_eq_iff, hz (n + 1)]
  left_inv _ := rfl
  right_inv O := Quotient.inductionOn O fun _ ↦ rfl

/-- Specialization to a normal finite-index subgroup `U ◁ G` at an element `u ∈ U`: every
`⟨u⟩`-orbit on `G ⧸ U` is a singleton and the tensor-induced character at `u` is the product over
all cosets `x : G ⧸ U` of `ρ.character ⟨r_s(x)⁻¹ * u * r_s(x), ...⟩`. -/
theorem char_tensorInducedRepresentation_of_mem_of_normal [U.Normal] [Fintype (G ⧸ U)]
    (s : U.LeftTransversal) (ρ : Representation k U M) {u : G} (hu : u ∈ U) :
    (U.tensorInducedRepresentation s ρ).character u =
      ∏ x : G ⧸ U,
        ρ.character ⟨(leftTransversalRep U s x)⁻¹ * u * leftTransversalRep U s x,
          by simpa [mul_assoc] using ‹U.Normal›.conj_mem u hu (leftTransversalRep U s x)⁻¹⟩ := by
  classical
  have hfix : ∀ x : G ⧸ U, u • x = x := fun x ↦ by
    induction x using QuotientGroup.induction_on with
    | H g =>
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq]
      simpa [mul_assoc] using ‹U.Normal›.conj_mem u⁻¹ (U.inv_mem hu) g⁻¹
  let e := singletonOrbitQuotientEquiv U hfix
  let _ : Fintype (MulAction.orbitRel.Quotient (Subgroup.zpowers u) (G ⧸ U)) :=
    Fintype.ofEquiv (G ⧸ U) e
  rw [char_tensorInducedRepresentation_eq_prod]
  refine (Fintype.prod_equiv e _ _ fun x ↦ ?_).symm
  symm
  change U.cosetOrbitChar ρ u (Quotient.mk'' x) = _
  rw [cosetOrbitChar_mk U s]
  congr 1
  apply Subtype.ext
  have hcard : Nat.card (MulAction.orbit (Subgroup.zpowers u) x) = 1 := by
    have hm := MulAction.minimalPeriod_eq_card (a := u) (b := x)
    have hp : Function.minimalPeriod (u • ·) x = 1 := by
      rw [← MulAction.period_eq_minimalPeriod, MulAction.period_eq_one_iff]
      exact hfix x
    rw [Nat.card_eq_fintype_card, ← hm, hp]
  rw [coe_cosetOrbitPower, hcard, pow_one]

/-- Specialization to a single transitive cycle: if `g : G` permutes `G ⧸ U` transitively in a
single `⟨g⟩`-orbit around `x₀ : G ⧸ U`, then `U.tensorInducedRepresentation s ρ` has character
`ρ.character ⟨r_s(x₀)⁻¹ * g ^ U.index * r_s(x₀), ...⟩` at `g`. -/
theorem char_tensorInducedRepresentation_of_orbit_eq_univ
    (s : U.LeftTransversal) (ρ : Representation k U M) (g : G) (x₀ : G ⧸ U)
    (htrans : ∀ x : G ⧸ U, x ∈ MulAction.orbit (Subgroup.zpowers g) x₀) :
    (U.tensorInducedRepresentation s ρ).character g =
      ρ.character ⟨(leftTransversalRep U s x₀)⁻¹ * g ^ U.index * leftTransversalRep U s x₀, by
        have horb : MulAction.orbit (Subgroup.zpowers g) x₀ = Set.univ :=
          Set.eq_univ_of_forall htrans
        have hcard : Nat.card (MulAction.orbit (Subgroup.zpowers g) x₀) = U.index := by
          rw [horb, Nat.card_univ, ← U.index_eq_card]
        simpa [hcard] using inv_leftTransversalRep_mul_pow_mem U s g x₀⟩ := by
  classical
  have hsub : Subsingleton (MulAction.orbitRel.Quotient (Subgroup.zpowers g) (G ⧸ U)) :=
    ⟨by
      rintro ⟨x⟩ ⟨y⟩
      exact Quotient.eq''.mpr (MulAction.mem_orbit_trans (htrans x)
        (MulAction.mem_orbit_symm.mp (htrans y)))⟩
  let _ : Fintype (MulAction.orbitRel.Quotient (Subgroup.zpowers g) (G ⧸ U)) :=
    @Fintype.ofSubsingleton _ (Quotient.mk'' x₀) hsub
  rw [char_tensorInducedRepresentation_eq_prod,
    Fintype.prod_subsingleton _ (Quotient.mk'' x₀), cosetOrbitChar_mk U s]
  congr 1
  apply Subtype.ext
  have horb : MulAction.orbit (Subgroup.zpowers g) x₀ = Set.univ :=
    Set.eq_univ_of_forall htrans
  have hcard : Nat.card (MulAction.orbit (Subgroup.zpowers g) x₀) = U.index := by
    rw [horb, Nat.card_univ, ← U.index_eq_card]
  rw [coe_cosetOrbitPower, hcard]

end EDYCharacter

end Subgroup

end
