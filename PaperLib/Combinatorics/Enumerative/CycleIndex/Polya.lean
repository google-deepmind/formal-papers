module

public import PaperLib.Combinatorics.Enumerative.CycleIndex.Basic
public import PaperLib.GroupTheory.GroupAction.WeightedBurnside
public import PaperLib.Combinatorics.Hypergraph.Uniform
public import Mathlib.GroupTheory.GroupAction.DomAct.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Perm.Partition

/-!
# Pólya Enumeration Theory and Uniform Hypergraph Isomorphism Classes

This module develops Pólya's weighted enumeration theorem for the domain permutation action of
`Gᵈᵐᵃ` (`DomMulAct G`) on colorings `α → C`, permutation-image invariance of cycle indices, and
the generating polynomial for isomorphism classes of finite `r`-uniform hypergraphs:

1. **Coloring weights and fixed colorings**: `MulAction.coloringWeight`, `Gᵈᵐᵃ`-invariance
   (`MulAction.coloringWeight_smul`), `MulAction.smul_eq_self_iff_sameCycle`, and
   `MulAction.fixedFunEquivSameCycleQuotient`.
2. **Fixed-point weight sum & Pólya Enumeration Theorem**:
   `MulAction.sum_fixedBy_domMulAct_coloringWeight`,
   `MulAction.card_nsmul_sum_orbitWeight_coloringWeight`,
   `MulAction.card_mul_sum_orbitWeight_coloringWeight`,
   `MulAction.sum_orbitWeight_coloringWeight_eq_aeval_cycleIndex`, and
   `MulAction.card_quotient_domMulAct_fun_eq_eval_cycleIndex`.
3. **Permutation-image invariance**: `MulAction.unnormalizedCycleIndex_eq_card_ker_nsmul_range`,
   `MulAction.cycleIndex_eq_cycleIndex_range`, and
   `MulAction.cycleIndexSubst_eq_cycleIndexSubst_range`.
4. **Uniform hypergraph isomorphism classes**: `MulAction.uniformHypergraphEquivFunBool`,
   `MulAction.uniformHypergraph_isIso_iff_orbitRel`,
   `MulAction.uniformHypergraphIsoQuotientEquiv`,
   `MulAction.cycleIndexSubst_perm_powersetCard_one_add_X`, and
   `MulAction.eval_one_cycleIndexSubst_perm_powersetCard`.
5. **Concrete witnesses**: the $S_3$ simple-graph generating polynomial `1 + X + X ^ 2 + X ^ 3`
   (`4` isomorphism classes) and a hypothesis-sharpness counterexample for orbit invariance.

## Main declarations

- `MulAction.coloringWeight`, `coloringWeight_def`, `coloringWeight_apply`, `coloringWeight_smul`,
  `coloringWeight_one`
- `MulAction.smul_eq_self_iff_sameCycle`, `fixedFunEquivSameCycleQuotient`,
  `fixedByDomMulActEquivSameCycleQuotient`
- `MulAction.sum_fixedBy_domMulAct_coloringWeight`, `sum_filter_domMulAct_coloringWeight`,
  `finsum_fixedBy_domMulAct_coloringWeight`
- `MulAction.card_nsmul_sum_orbitWeight_coloringWeight`,
  `card_mul_sum_orbitWeight_coloringWeight`,
  `sum_orbitWeight_coloringWeight_eq_aeval_cycleIndex`,
  `sum_orbitWeight_coloringWeight_eq_eval_cycleIndex`,
  `card_quotient_domMulAct_fun_eq_eval_cycleIndex`, `cycleIndexSubst_eq_aeval_cycleIndex`
- `MulAction.unnormalizedCycleIndex_eq_card_ker_nsmul_range`, `cycleIndex_eq_cycleIndex_range`,
  `cycleIndexSubst_eq_cycleIndexSubst_range`, `unnormalizedCycleIndex_eq_range_of_faithfulSMul`
- `MulAction.uniformHypergraphEquivFunBool`, `uniformHypergraph_isIso_iff_orbitRel`,
  `uniformHypergraphIsoQuotientEquiv`, `uniformHypergraphEdgeCount`,
  `cycleIndexSubst_perm_powersetCard_one_add_X`, `eval_one_cycleIndexSubst_perm_powersetCard`
- `MulAction.cycleIndexSubst_perm_fin_three_powersetCard_two`,
  `natCard_uniformHypergraph_isIso_two_fin_three`,
  `exists_non_orbitInvariant_coloring_weight_perm_fin_two`

## References

* Arjun Maniyar, *Enumeration of $n$-plexes*, arXiv:2601.04258 (2026) (source licensed under CC
  BY 4.0).
-/

public section

namespace MulAction

/-! ### 1. Coloring weights and orbit invariance -/

section ColoringWeight

/-- The multiplicative weight $\prod_{x \in \alpha} w(\varphi(x))$ of a coloring
$\varphi : \alpha \to C$ under a color weight $w : C \to S$ valued in a commutative monoid $S$. -/
def coloringWeight {α C S : Type*} [Fintype α] [CommMonoid S] (w : C → S) (φ : α → C) : S :=
  ∏ x : α, w (φ x)

/-- Definitional unfolding of `MulAction.coloringWeight` as a function on colorings. -/
theorem coloringWeight_def {α C S : Type*} [Fintype α] [CommMonoid S] (w : C → S) :
    (coloringWeight w : (α → C) → S) = fun φ ↦ ∏ x : α, w (φ x) := by rfl

/-- Evaluating `MulAction.coloringWeight w` at a coloring `φ : α → C`. -/
@[simp]
theorem coloringWeight_apply {α C S : Type*} [Fintype α] [CommMonoid S] (w : C → S)
    (φ : α → C) : coloringWeight w φ = ∏ x : α, w (φ x) := by rfl

/-- The coloring weight `coloringWeight w` is invariant under the domain permutation action of
`Gᵈᵐᵃ` on `α → C`. -/
theorem coloringWeight_smul {G α C S : Type*} [Group G] [MulAction G α] [Fintype α]
    [CommMonoid S] (w : C → S) (c : Gᵈᵐᵃ) (φ : α → C) :
    coloringWeight w (c • φ) = coloringWeight w φ := by
  rw [coloringWeight_apply, coloringWeight_apply]
  exact Fintype.prod_equiv (toPerm (DomMulAct.mk.symm c)) _ _ fun _ ↦ rfl

/-- Under the constant weight `1`, every coloring has weight `1`. -/
theorem coloringWeight_one {α C S : Type*} [Fintype α] [CommMonoid S] (φ : α → C) :
    coloringWeight (fun _ : C ↦ (1 : S)) φ = 1 := by simp

end ColoringWeight

/-! ### 2. Fixed colorings and cycle quotients -/

section FixedColorings

/-- A coloring `φ : α → C` is fixed by `DomMulAct.mk g` if and only if `φ` is constant on every
cycle of `toPerm g : Equiv.Perm α`. -/
theorem smul_eq_self_iff_sameCycle {G α C : Type*} [Group G] [MulAction G α] (g : G)
    (φ : α → C) :
    DomMulAct.mk g • φ = φ ↔ ∀ x y : α, (toPerm g : Equiv.Perm α).SameCycle x y → φ x = φ y := by
  constructor
  · intro h x y hxy
    have hstep : ∀ z : α, φ ((toPerm g : Equiv.Perm α) z) = φ z := fun z ↦ congrFun h z
    have hstep_inv : ∀ z : α, φ ((toPerm g : Equiv.Perm α)⁻¹ z) = φ z := fun z ↦ by
      simpa using (hstep ((toPerm g : Equiv.Perm α)⁻¹ z)).symm
    have hzpow : ∀ (k : ℤ) (z : α), φ (((toPerm g : Equiv.Perm α) ^ k) z) = φ z := by
      intro k
      induction k using Int.induction_on with
      | zero => intro _; rfl
      | succ _ ih => intro z; rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hstep]
      | pred _ ih => intro z; rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, hstep_inv]
    rcases hxy with ⟨i, rfl⟩
    exact (hzpow i x).symm
  · intro h
    funext x
    exact h ((toPerm g : Equiv.Perm α) x) x
      (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ x))

/-- Equivalence between `DomMulAct.mk g`-fixed colorings `{φ : α → C // DomMulAct.mk g • φ = φ}`
and functions on the cycle quotient `Quotient (Equiv.Perm.SameCycle.setoid (toPerm g)) → C`. -/
def fixedFunEquivSameCycleQuotient {G α C : Type*} [Group G] [MulAction G α] (g : G) :
    {φ : α → C // DomMulAct.mk g • φ = φ} ≃
      (Quotient (Equiv.Perm.SameCycle.setoid (toPerm g : Equiv.Perm α)) → C) where
  toFun φ := Quotient.lift φ.val fun _ _ h ↦
      (smul_eq_self_iff_sameCycle g φ.val).mp φ.property _ _ h
  invFun ψ :=
    ⟨fun x ↦ ψ (Quotient.mk _ x),
      (smul_eq_self_iff_sameCycle g _).mpr fun _ _ h ↦ congrArg ψ (Quotient.sound h)⟩
  left_inv _ := Subtype.ext (funext fun _ ↦ rfl)
  right_inv _ := funext fun q ↦ Quotient.inductionOn q fun _ ↦ rfl

/-- Evaluating `fixedFunEquivSameCycleQuotient g φ` at a cycle class `Quotient.mk _ x` recovers
`φ.1 x`. -/
@[simp]
theorem fixedFunEquivSameCycleQuotient_apply {G α C : Type*} [Group G] [MulAction G α]
    (g : G) (φ : {φ : α → C // DomMulAct.mk g • φ = φ}) (x : α) :
    fixedFunEquivSameCycleQuotient g φ
      (Quotient.mk (Equiv.Perm.SameCycle.setoid (toPerm g : Equiv.Perm α)) x) = φ.val x := by rfl

/-- Evaluating `(fixedFunEquivSameCycleQuotient g).symm ψ` at `x : α` yields
`ψ (Quotient.mk _ x)`. -/
@[simp]
theorem fixedFunEquivSameCycleQuotient_symm_apply {G α C : Type*} [Group G] [MulAction G α]
    (g : G) (ψ : Quotient (Equiv.Perm.SameCycle.setoid (toPerm g : Equiv.Perm α)) → C) (x : α) :
    ((fixedFunEquivSameCycleQuotient g).symm ψ).val x =
      ψ (Quotient.mk (Equiv.Perm.SameCycle.setoid (toPerm g : Equiv.Perm α)) x) := by rfl

/-- Equivalence between `fixedBy (α → C) (DomMulAct.mk g)` and functions on the cycle quotient
`Quotient (Equiv.Perm.SameCycle.setoid (toPerm g)) → C`. -/
def fixedByDomMulActEquivSameCycleQuotient {G α C : Type*} [Group G] [MulAction G α] (g : G) :
    fixedBy (α → C) (DomMulAct.mk g) ≃
      (Quotient (Equiv.Perm.SameCycle.setoid (toPerm g : Equiv.Perm α)) → C) :=
  (Equiv.subtypeEquivRight fun _ ↦ mem_fixedBy).trans (fixedFunEquivSameCycleQuotient g)

/-- Evaluating `fixedByDomMulActEquivSameCycleQuotient g φ` at `Quotient.mk _ x` recovers
`φ.1 x`. -/
@[simp]
theorem fixedByDomMulActEquivSameCycleQuotient_apply {G α C : Type*} [Group G] [MulAction G α]
    (g : G) (φ : fixedBy (α → C) (DomMulAct.mk g)) (x : α) :
    fixedByDomMulActEquivSameCycleQuotient g φ
      (Quotient.mk (Equiv.Perm.SameCycle.setoid (toPerm g : Equiv.Perm α)) x) = φ.val x := by rfl

/-- Evaluating `(fixedByDomMulActEquivSameCycleQuotient g).symm ψ` at `x : α` yields
`ψ (Quotient.mk _ x)`. -/
@[simp]
theorem fixedByDomMulActEquivSameCycleQuotient_symm_apply {G α C : Type*} [Group G]
    [MulAction G α] (g : G)
    (ψ : Quotient (Equiv.Perm.SameCycle.setoid (toPerm g : Equiv.Perm α)) → C) (x : α) :
    ((fixedByDomMulActEquivSameCycleQuotient g).symm ψ).val x =
      ψ (Quotient.mk (Equiv.Perm.SameCycle.setoid (toPerm g : Equiv.Perm α)) x) := by rfl

end FixedColorings

/-! ### 3. Fixed-point weight sum identity -/

section FixedWeightSum

/-- **Fixed-point weight sum identity**: summing `coloringWeight w` over all colorings fixed by
`DomMulAct.mk g` equals evaluating `Equiv.Perm.cycleMonomial ℕ (toPerm g)` at the power sums
`k ↦ ∑ c : C, w c ^ (k : ℕ)`. -/
theorem sum_fixedBy_domMulAct_coloringWeight {G α C S : Type*} [Group G] [MulAction G α]
    [Fintype α] [DecidableEq α] [Fintype C] [CommSemiring S] (w : C → S) (g : G)
    [Fintype (fixedBy (α → C) (DomMulAct.mk g))] :
    ∑ φ : fixedBy (α → C) (DomMulAct.mk g), coloringWeight w φ.val =
      MvPolynomial.eval₂ (Nat.castRingHom S) (fun k : ℕ+ ↦ ∑ c : C, w c ^ (k : ℕ))
        (Equiv.Perm.cycleMonomial ℕ (toPerm g : Equiv.Perm α)) := by
  classical
  let O := orbitRel.Quotient (Subgroup.zpowers (toPerm g : Equiv.Perm α)) α
  let _ := Fintype.ofFinite O
  let eO : O ≃ Quotient (Equiv.Perm.SameCycle.setoid (toPerm g : Equiv.Perm α)) :=
    Quotient.congrRight fun _ _ ↦ (toPerm g : Equiv.Perm α).orbitRel_zpowers_apply
  let e : fixedBy (α → C) (DomMulAct.mk g) ≃ (O → C) :=
    (fixedByDomMulActEquivSameCycleQuotient g).trans (Equiv.arrowCongr eO.symm (Equiv.refl C))
  have he_apply :
      ∀ (φ : fixedBy (α → C) (DomMulAct.mk g)) (x : α), (e φ) (Quotient.mk'' x) = φ.val x := by
    intro φ x
    change (fixedByDomMulActEquivSameCycleQuotient g φ) (eO (Quotient.mk'' x)) = φ.val x
    have hq : eO (Quotient.mk'' x) =
        Quotient.mk (Equiv.Perm.SameCycle.setoid (toPerm g : Equiv.Perm α)) x := rfl
    rw [hq, fixedByDomMulActEquivSameCycleQuotient_apply]
  have hlhs_equiv :
      ∑ φ : fixedBy (α → C) (DomMulAct.mk g), coloringWeight w φ.val =
        ∑ ψ : O → C, coloringWeight w (fun x ↦ ψ (Quotient.mk'' x)) := by
    refine Fintype.sum_equiv e _ _ fun φ ↦ ?_
    simp only [coloringWeight_apply]
    exact Fintype.prod_congr _ _ fun x ↦ by rw [he_apply]
  have hcard : ∀ ω : O, Fintype.card {x : α // (Quotient.mk'' x : O) = ω} = Nat.card ω.orbit := by
    intro ω
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ orbitRel.Quotient.mem_orbit.symm)
  have hterm :
      ∀ ψ : O → C, coloringWeight w (fun x ↦ ψ (Quotient.mk'' x)) =
        ∏ ω : O, w (ψ ω) ^ Nat.card ω.orbit := by
    intro ψ
    rw [coloringWeight_apply]
    have hfib :
        ∏ p : Σ ω : O, {x : α // (Quotient.mk'' x : O) = ω}, w (ψ p.1) =
          ∏ x : α, w (ψ (Quotient.mk'' x)) :=
      Fintype.prod_equiv (Equiv.sigmaFiberEquiv (Quotient.mk'' : α → O))
        (fun p ↦ w (ψ p.1)) (fun x ↦ w (ψ (Quotient.mk'' x))) fun p ↦ by
          simp [Equiv.sigmaFiberEquiv, p.2.property]
    rw [← hfib, Fintype.prod_sigma]
    refine Fintype.prod_congr _ _ fun ω ↦ ?_
    dsimp only
    rw [Finset.prod_const, Finset.card_univ, hcard]
  have hprod :
      (∏ ω : O, ∑ c : C, w c ^ Nat.card ω.orbit) =
        ∑ ψ : O → C, ∏ ω : O, w (ψ ω) ^ Nat.card ω.orbit :=
    Fintype.prod_sum (ι := O) (κ := fun _ ↦ C) (fun ω c ↦ w c ^ Nat.card ω.orbit)
  have hlhs :
      ∑ φ : fixedBy (α → C) (DomMulAct.mk g), coloringWeight w φ.val =
        ∏ ω : O, ∑ c : C, w c ^ Nat.card ω.orbit := by
    rw [hlhs_equiv]; simp_rw [hterm]; exact hprod.symm
  have hrhs :
      MvPolynomial.eval₂ (Nat.castRingHom S) (fun k : ℕ+ ↦ ∑ c : C, w c ^ (k : ℕ))
          (Equiv.Perm.cycleMonomial ℕ (toPerm g : Equiv.Perm α)) =
        ∏ ω : O, ∑ c : C, w c ^ Nat.card ω.orbit := by
    let F : ℕ+ → S := fun k ↦ ∑ c : C, w c ^ (k : ℕ)
    change (MvPolynomial.eval₂Hom (Nat.castRingHom S) F)
      (Equiv.Perm.cycleMonomial ℕ (toPerm g : Equiv.Perm α)) = _
    rw [Equiv.Perm.cycleMonomial_eq_prod_parts, map_multiset_prod, Multiset.map_map,
      ← (toPerm g : Equiv.Perm α).fullCycleType_def,
      (toPerm g : Equiv.Perm α).fullCycleType_eq_map_card_orbit, Multiset.map_map,
      Finset.prod_eq_multiset_prod]
    convert congrArg Multiset.prod (Multiset.map_congr rfl fun ω _ ↦ ?_)
    have _ : Nonempty ω.orbit := (orbitRel.Quotient.nonempty_orbit ω).to_subtype
    have hpos : 0 < Nat.card ω.orbit := Nat.card_pos
    dsimp only [Function.comp_def]
    rw [dite_eq_left hpos, MvPolynomial.eval₂Hom_X']; rfl
  exact hlhs.trans hrhs.symm

/-- `Finset.filter` version of `sum_fixedBy_domMulAct_coloringWeight`. -/
theorem sum_filter_domMulAct_coloringWeight {G α C S : Type*} [Group G] [MulAction G α]
    [Fintype α] [DecidableEq α] [Fintype C] [DecidableEq C] [CommSemiring S] (w : C → S)
    (g : G) :
    ∑ φ ∈ Finset.univ.filter (fun φ : α → C ↦ DomMulAct.mk g • φ = φ), coloringWeight w φ =
      MvPolynomial.eval₂ (Nat.castRingHom S) (fun k : ℕ+ ↦ ∑ c : C, w c ^ (k : ℕ))
        (Equiv.Perm.cycleMonomial ℕ (toPerm g : Equiv.Perm α)) := by
  classical
  let _ := Fintype.ofFinite (fixedBy (α → C) (DomMulAct.mk g))
  rw [← sum_fixedBy_domMulAct_coloringWeight w g]
  convert Finset.sum_subtype (Finset.univ.filter fun φ : α → C ↦ DomMulAct.mk g • φ = φ)
    (p := (· ∈ fixedBy (α → C) (DomMulAct.mk g)))
    (fun φ ↦ by simp [mem_fixedBy]) (coloringWeight w)

/-- `finsum` version of `sum_fixedBy_domMulAct_coloringWeight`, requiring no `DecidableEq C` or
`Fintype (fixedBy ...)` instance. -/
theorem finsum_fixedBy_domMulAct_coloringWeight {G α C S : Type*} [Group G] [MulAction G α]
    [Fintype α] [DecidableEq α] [Fintype C] [CommSemiring S] (w : C → S) (g : G) :
    ∑ᶠ φ : fixedBy (α → C) (DomMulAct.mk g), coloringWeight w φ.val =
      MvPolynomial.eval₂ (Nat.castRingHom S) (fun k : ℕ+ ↦ ∑ c : C, w c ^ (k : ℕ))
        (Equiv.Perm.cycleMonomial ℕ (toPerm g : Equiv.Perm α)) := by
  classical
  let _ := Fintype.ofFinite (fixedBy (α → C) (DomMulAct.mk g))
  rw [finsum_eq_sum_of_fintype]
  exact sum_fixedBy_domMulAct_coloringWeight w g

end FixedWeightSum

/-! ### 4. Weighted Pólya Enumeration Theorem -/

section PolyaTheorem

/-- **Weighted Pólya Enumeration Theorem (unnormalized semiring form)**: for a finite group `G`
acting on `α`, a finite color set `C`, and a weight `w : C → S` valued in a commutative semiring
`S`, `|G|` times the sum of coloring orbit weights equals the evaluation of
`unnormalizedCycleIndex G α` at the power sums `k ↦ ∑ c : C, w c ^ (k : ℕ)`. -/
theorem card_nsmul_sum_orbitWeight_coloringWeight {G α C S : Type*} [Group G] [MulAction G α]
    [Fintype G] [Fintype α] [Fintype C] [Fintype (orbitRel.Quotient Gᵈᵐᵃ (α → C))]
    [CommSemiring S] (w : C → S) :
    Fintype.card G •
        ∑ ω : orbitRel.Quotient Gᵈᵐᵃ (α → C),
          orbitWeight (coloringWeight (α := α) w) (coloringWeight_smul w) ω =
      MvPolynomial.eval₂ (Nat.castRingHom S) (fun k : ℕ+ ↦ ∑ c : C, w c ^ (k : ℕ))
        (unnormalizedCycleIndex G α) := by
  classical
  let _ := Classical.decEq α
  have _ : Finite Gᵈᵐᵃ := Finite.of_equiv G DomMulAct.mk
  let _ := Fintype.ofFinite Gᵈᵐᵃ
  let _ (c : Gᵈᵐᵃ) := Fintype.ofFinite (fixedBy (α → C) c)
  have hburn := card_nsmul_sum_orbitWeight_eq_sum_sum_fixedBy (G := Gᵈᵐᵃ) (X := α → C)
    (coloringWeight (α := α) w) (coloringWeight_smul w)
  have hcard : Fintype.card G = Fintype.card Gᵈᵐᵃ := Fintype.card_congr DomMulAct.mk
  rw [hcard, hburn]
  have hreindex :
      ∑ g : G, ∑ φ : fixedBy (α → C) (DomMulAct.mk g), coloringWeight w φ.val =
        ∑ c : Gᵈᵐᵃ, ∑ φ : fixedBy (α → C) c, coloringWeight w φ.val :=
    Fintype.sum_equiv DomMulAct.mk
      (fun g : G ↦ ∑ φ : fixedBy (α → C) (DomMulAct.mk g), coloringWeight w φ.val)
      (fun c : Gᵈᵐᵃ ↦ ∑ φ : fixedBy (α → C) c, coloringWeight w φ.val)
      fun _ ↦ rfl
  rw [← hreindex]
  simp_rw [sum_fixedBy_domMulAct_coloringWeight]
  rw [unnormalizedCycleIndex_def, MvPolynomial.eval₂_sum]

/-- **Weighted Pólya Enumeration Theorem (unnormalized `ℕ`-multiplication form)**. -/
theorem card_mul_sum_orbitWeight_coloringWeight {G α C : Type*} [Group G] [MulAction G α]
    [Fintype G] [Fintype α] [Fintype C] [Fintype (orbitRel.Quotient Gᵈᵐᵃ (α → C))]
    (w : C → ℕ) :
    Fintype.card G *
        ∑ ω : orbitRel.Quotient Gᵈᵐᵃ (α → C),
          orbitWeight (coloringWeight (α := α) w) (coloringWeight_smul w) ω =
      MvPolynomial.eval (fun k : ℕ+ ↦ ∑ c : C, w c ^ (k : ℕ)) (unnormalizedCycleIndex G α) := by
  rw [← smul_eq_mul]
  exact card_nsmul_sum_orbitWeight_coloringWeight w

/-- **Weighted Pólya Enumeration Theorem (`ℚ`-algebra form)**: for any commutative `ℚ`-algebra
`R` and color weight `w : C → R`, the sum of coloring orbit weights equals `MvPolynomial.aeval` of
`cycleIndex G α` at `k ↦ ∑ c : C, w c ^ (k : ℕ)`. -/
theorem sum_orbitWeight_coloringWeight_eq_aeval_cycleIndex {G α C R : Type*} [Group G]
    [MulAction G α] [Fintype G] [Fintype α] [Fintype C]
    [Fintype (orbitRel.Quotient Gᵈᵐᵃ (α → C))] [CommRing R] [Algebra ℚ R] (w : C → R) :
    ∑ ω : orbitRel.Quotient Gᵈᵐᵃ (α → C),
        orbitWeight (coloringWeight (α := α) w) (coloringWeight_smul w) ω =
      MvPolynomial.aeval (fun k : ℕ+ ↦ ∑ c : C, w c ^ (k : ℕ)) (cycleIndex G α) := by
  have hcomp : (algebraMap ℚ R).comp (Nat.castRingHom ℚ) = Nat.castRingHom R := by
    ext
    simp
  rw [cycleIndex_def, map_mul, MvPolynomial.algHom_C, MvPolynomial.aeval_def,
    MvPolynomial.eval₂_map, hcomp, ← card_nsmul_sum_orbitWeight_coloringWeight w, nsmul_eq_mul,
    ← mul_assoc]
  have hne : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcancel : algebraMap ℚ R (Fintype.card G : ℚ)⁻¹ * (Fintype.card G : R) = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, inv_mul_cancel₀ hne, map_one]
  rw [hcancel, one_mul]

/-- **Weighted Pólya Enumeration Theorem (`ℚ`-valued form)** using `MvPolynomial.eval`. -/
theorem sum_orbitWeight_coloringWeight_eq_eval_cycleIndex {G α C : Type*} [Group G]
    [MulAction G α] [Fintype G] [Fintype α] [Fintype C]
    [Fintype (orbitRel.Quotient Gᵈᵐᵃ (α → C))] (w : C → ℚ) :
    ∑ ω : orbitRel.Quotient Gᵈᵐᵃ (α → C),
        orbitWeight (coloringWeight (α := α) w) (coloringWeight_smul w) ω =
      MvPolynomial.eval (fun k : ℕ+ ↦ ∑ c : C, w c ^ (k : ℕ)) (cycleIndex G α) := by
  simpa [MvPolynomial.aeval_def] using sum_orbitWeight_coloringWeight_eq_aeval_cycleIndex w

/-- **Unweighted Pólya–Burnside coloring count (`ℚ` form)**: the number of `G`-equivalence classes
of colorings `α → C` equals `MvPolynomial.eval (fun _ ↦ (Fintype.card C : ℚ)) (cycleIndex G α)`.
-/
theorem card_quotient_domMulAct_fun_eq_eval_cycleIndex (G α C : Type*) [Group G] [MulAction G α]
    [Fintype G] [Fintype α] [Fintype C] [Fintype (orbitRel.Quotient Gᵈᵐᵃ (α → C))] :
    (Fintype.card (orbitRel.Quotient Gᵈᵐᵃ (α → C)) : ℚ) =
      MvPolynomial.eval (fun _ ↦ (Fintype.card C : ℚ)) (cycleIndex G α) := by
  have h := sum_orbitWeight_coloringWeight_eq_eval_cycleIndex (G := G) (α := α)
    (fun _ : C ↦ (1 : ℚ))
  have horb : ∀ ω : orbitRel.Quotient Gᵈᵐᵃ (α → C),
      orbitWeight (coloringWeight (α := α) fun _ : C ↦ (1 : ℚ))
        (coloringWeight_smul fun _ : C ↦ (1 : ℚ)) ω = 1 :=
    fun ω ↦ Quotient.inductionOn ω fun φ ↦ coloringWeight_one φ
  simpa [horb] using h

/-- **Unweighted Pólya–Burnside coloring count (`ℕ` form)**. -/
theorem card_quotient_domMulAct_fun_mul_card_eq_eval_unnormalizedCycleIndex (G α C : Type*)
    [Group G] [MulAction G α] [Fintype G] [Fintype α] [Fintype C]
    [Fintype (orbitRel.Quotient Gᵈᵐᵃ (α → C))] :
    Fintype.card (orbitRel.Quotient Gᵈᵐᵃ (α → C)) * Fintype.card G =
      MvPolynomial.eval (fun _ ↦ Fintype.card C) (unnormalizedCycleIndex G α) := by
  have h := card_mul_sum_orbitWeight_coloringWeight (G := G) (α := α) (fun _ : C ↦ 1)
  have horb : ∀ ω : orbitRel.Quotient Gᵈᵐᵃ (α → C),
      orbitWeight (coloringWeight (α := α) fun _ : C ↦ 1)
        (coloringWeight_smul fun _ : C ↦ 1) ω = 1 :=
    fun ω ↦ Quotient.inductionOn ω fun φ ↦ coloringWeight_one φ
  simpa [horb, mul_comm] using h

/-- Expressing `cycleIndexSubst G α f` as `MvPolynomial.aeval` of `cycleIndex G α`. -/
theorem cycleIndexSubst_eq_aeval_cycleIndex (G α : Type*) [Group G] [MulAction G α] [Fintype G]
    [Fintype α] {R : Type*} [CommRing R] [Algebra ℚ R] (f : Polynomial R) :
    cycleIndexSubst G α f =
      MvPolynomial.aeval (fun k : ℕ+ ↦ f.comp (Polynomial.X ^ (k : ℕ))) (cycleIndex G α) := by
  rw [cycleIndexSubst_def, MvPolynomial.aeval_def]
  rfl

end PolyaTheorem

/-! ### 5. Permutation-image invariance of cycle indices -/

section RangeInvariance

private theorem card_fiber_toPermHom_rangeRestrict {G α : Type*} [Group G] [MulAction G α]
    [Fintype (toPermHom G α).ker]
    (σ : MonoidHom.range (toPermHom G α))
    [Fintype {g : G // (toPermHom G α).rangeRestrict g = σ}] :
    Fintype.card {g : G // (toPermHom G α).rangeRestrict g = σ} =
      Fintype.card (toPermHom G α).ker := by
  obtain ⟨g₀, hg₀⟩ := σ.property
  refine Fintype.card_congr ?_
  refine
    { toFun := fun g ↦ ⟨g₀⁻¹ * g.val, ?_⟩
      invFun := fun k ↦ ⟨g₀ * k.val, ?_⟩
      left_inv := fun g ↦ Subtype.ext (mul_inv_cancel_left g₀ g.val)
      right_inv := fun k ↦ Subtype.ext (inv_mul_cancel_left g₀ k.val) }
  · have hg : (toPermHom G α) g.val = σ.val := congrArg Subtype.val g.property
    rw [MonoidHom.mem_ker, map_mul, map_inv, hg, hg₀, inv_mul_cancel]
  · rw [Subtype.ext_iff, MonoidHom.coe_rangeRestrict, map_mul, MonoidHom.mem_ker.mp k.property,
      mul_one, hg₀]

private theorem card_eq_card_ker_mul_card_range_toPermHom (G α : Type*) [Group G] [MulAction G α]
    [Fintype G] [Fintype (toPermHom G α).ker] [Fintype (MonoidHom.range (toPermHom G α))] :
    Fintype.card G =
      Fintype.card (toPermHom G α).ker * Fintype.card (MonoidHom.range (toPermHom G α)) := by
  classical
  have hfib := Fintype.sum_equiv (Equiv.sigmaFiberEquiv (toPermHom G α).rangeRestrict)
    (fun _ ↦ (1 : ℕ)) (fun _ ↦ (1 : ℕ)) fun _ ↦ rfl
  rw [Fintype.sum_sigma] at hfib
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hfib
  simp_rw [card_fiber_toPermHom_rangeRestrict, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_comm] at hfib
  exact hfib.symm

/-- The unnormalized cycle index of `G` acting on `α` equals `|(toPermHom G α).ker|` times the
unnormalized cycle index of the permutation image `MonoidHom.range (toPermHom G α)` on `α`. -/
theorem unnormalizedCycleIndex_eq_card_ker_nsmul_range (G α : Type*) [Group G] [MulAction G α]
    [Fintype G] [Fintype α] [Fintype (toPermHom G α).ker]
    [Fintype (MonoidHom.range (toPermHom G α))] :
    unnormalizedCycleIndex G α =
      Fintype.card (toPermHom G α).ker •
        unnormalizedCycleIndex (MonoidHom.range (toPermHom G α)) α := by
  classical
  let _ := Classical.decEq α
  rw [unnormalizedCycleIndex_def, unnormalizedCycleIndex_def]
  have hfib :=
    Fintype.sum_equiv (Equiv.sigmaFiberEquiv (toPermHom G α).rangeRestrict)
      (fun p ↦ Equiv.Perm.cycleMonomial ℕ (toPerm p.1.val : Equiv.Perm α))
      (fun g ↦ Equiv.Perm.cycleMonomial ℕ (toPerm g : Equiv.Perm α)) fun p ↦ by
        congr 1
        ext a
        exact congrArg (fun σ : Equiv.Perm α ↦ σ a) (congrArg Subtype.val p.2.property).symm
  rw [← hfib, Fintype.sum_sigma]
  simp_rw [Finset.sum_const, Finset.card_univ, card_fiber_toPermHom_rangeRestrict]
  rw [← Finset.smul_sum]
  rfl

/-- Replacing `G` by its faithful permutation image `MonoidHom.range (toPermHom G α)` preserves
the normalized cycle index. -/
theorem cycleIndex_eq_cycleIndex_range (G α : Type*) [Group G] [MulAction G α] [Fintype G]
    [Fintype α] [Fintype (MonoidHom.range (toPermHom G α))] :
    cycleIndex (MonoidHom.range (toPermHom G α)) α = cycleIndex G α := by
  classical
  let _ := Fintype.ofFinite (toPermHom G α).ker
  have hker_ne : (Fintype.card (toPermHom G α).ker : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcard :
      (Fintype.card G : ℚ) =
        (Fintype.card (toPermHom G α).ker : ℚ) *
          (Fintype.card (MonoidHom.range (toPermHom G α)) : ℚ) := by
    exact_mod_cast card_eq_card_ker_mul_card_range_toPermHom G α
  rw [cycleIndex_def, cycleIndex_def]
  conv_rhs =>
    rw [unnormalizedCycleIndex_eq_card_ker_nsmul_range, map_nsmul,
      nsmul_eq_mul, ← MvPolynomial.C_eq_natCast, hcard, mul_inv_rev, MvPolynomial.C_mul,
      mul_assoc, ← mul_assoc (MvPolynomial.C (Fintype.card (toPermHom G α).ker : ℚ)⁻¹),
      ← MvPolynomial.C_mul, inv_mul_cancel₀ hker_ne, MvPolynomial.C_1, one_mul]

/-- Replacing `G` by its faithful permutation image `MonoidHom.range (toPermHom G α)` preserves
Pólya polynomial substitutions. -/
theorem cycleIndexSubst_eq_cycleIndexSubst_range (G α : Type*) [Group G] [MulAction G α]
    [Fintype G] [Fintype α] [Fintype (MonoidHom.range (toPermHom G α))]
    {R : Type*} [CommRing R] [Algebra ℚ R] (f : Polynomial R) :
    cycleIndexSubst (MonoidHom.range (toPermHom G α)) α f = cycleIndexSubst G α f := by
  rw [cycleIndexSubst_def, cycleIndexSubst_def, cycleIndex_eq_cycleIndex_range]

/-- When `G` acts faithfully on `α`, `unnormalizedCycleIndex (MonoidHom.range (toPermHom G α)) α`
agrees with `unnormalizedCycleIndex G α`. -/
theorem unnormalizedCycleIndex_eq_range_of_faithfulSMul (G α : Type*) [Group G] [MulAction G α]
    [Fintype G] [Fintype α] [FaithfulSMul G α] [Fintype (MonoidHom.range (toPermHom G α))] :
    unnormalizedCycleIndex (MonoidHom.range (toPermHom G α)) α = unnormalizedCycleIndex G α := by
  classical
  let _ := Fintype.ofFinite (toPermHom G α).ker
  have hker : (toPermHom G α).ker = ⊥ :=
    (Subgroup.eq_bot_iff_forall _).mpr fun g hg ↦
      toPerm_injective
        ((by simpa [MonoidHom.mem_ker] using hg :
            toPerm g = (1 : Equiv.Perm α)).trans
          (MulAction.toPerm_one (G := G) (α := α)).symm)
  have hcard : Fintype.card (toPermHom G α).ker = 1 :=
    Fintype.card_eq_one_iff.mpr
      ⟨⟨1, OneMemClass.one_mem _⟩, fun x ↦
        Subtype.ext ((Subgroup.eq_bot_iff_forall _).mp hker x.val x.property)⟩
  conv_rhs => rw [unnormalizedCycleIndex_eq_card_ker_nsmul_range, hcard, one_nsmul]

end RangeInvariance

/-! ### 6. Generating polynomial for uniform hypergraph isomorphism classes -/

section UniformHypergraphEnumeration

/-- Equivalence between `r`-uniform hypergraphs on `α` and Boolean indicator functions on
`r`-element subsets `Set.powersetCard α r`. -/
def uniformHypergraphEquivFunBool (r : ℕ) (α : Type*) [Fintype α] [DecidableEq α] :
    TauCeti.UniformHypergraph r α ≃ (Set.powersetCard α r → Bool) where
  toFun H s := decide (s.val ∈ H.edges)
  invFun f :=
    { edges := (Finset.univ.filter fun s : Set.powersetCard α r ↦ f s = true).map
        ⟨Subtype.val, Subtype.val_injective⟩
      edge_card := fun _ he ↦ by
        rcases Finset.mem_map.mp he with ⟨s, _, rfl⟩
        exact s.property }
  left_inv H := by
    ext e
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      decide_eq_true_eq, Function.Embedding.coeFn_mk]
    refine ⟨?_, fun he ↦ ⟨⟨e, H.edge_card e he⟩, he, rfl⟩⟩
    rintro ⟨s, hs, rfl⟩
    exact hs
  right_inv f := by
    funext s
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Subtype.coe_inj, exists_eq_right]
    cases f s <;> decide

/-- Evaluating `uniformHypergraphEquivFunBool r α H` at `s` decides `s.1 ∈ H.edges`. -/
@[simp]
theorem uniformHypergraphEquivFunBool_apply (r : ℕ) (α : Type*) [Fintype α] [DecidableEq α]
    (H : TauCeti.UniformHypergraph r α) (s : Set.powersetCard α r) :
    uniformHypergraphEquivFunBool r α H s = decide (s.val ∈ H.edges) := by rfl

/-- Membership of `s.1` in the edges of `(uniformHypergraphEquivFunBool r α).symm f` is
equivalent to `f s = true`. -/
@[simp]
theorem mem_edges_uniformHypergraphEquivFunBool_symm {r : ℕ} {α : Type*} [Fintype α]
    [DecidableEq α] (f : Set.powersetCard α r → Bool) (s : Set.powersetCard α r) :
    s.val ∈ ((uniformHypergraphEquivFunBool r α).symm f).edges ↔ f s = true := by
  have h := congrFun ((uniformHypergraphEquivFunBool r α).apply_symm_apply f) s
  rw [uniformHypergraphEquivFunBool_apply] at h
  rw [← decide_eq_true_eq (p := s.val ∈ ((uniformHypergraphEquivFunBool r α).symm f).edges), h]

/-- The edge count of `H` equals the number of `r`-subsets mapped to `true` by
`uniformHypergraphEquivFunBool r α H`. -/
theorem card_edges_uniformHypergraphEquivFunBool {r : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (H : TauCeti.UniformHypergraph r α) :
    H.edges.card =
      (Finset.univ.filter fun s : Set.powersetCard α r ↦
        uniformHypergraphEquivFunBool r α H s = true).card := by
  refine Finset.card_bij (fun e he ↦ ⟨e, H.edge_card e he⟩) ?_ ?_ ?_
  · intro e he
    simp [he]
  · intro e₁ _ e₂ _ hEq
    exact congrArg Subtype.val hEq
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, uniformHypergraphEquivFunBool_apply,
      decide_eq_true_eq] at hs
    exact ⟨s.val, hs, Subtype.ext rfl⟩

/-- Pushing `H` forward along a permutation `σ : Equiv.Perm α` corresponds under
`uniformHypergraphEquivFunBool` to acting by `(DomMulAct.mk σ)⁻¹` on
`Set.powersetCard α r → Bool`. -/
theorem uniformHypergraphEquivFunBool_mapEquiv {r : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (H : TauCeti.UniformHypergraph r α) :
    uniformHypergraphEquivFunBool r α (H.mapEquiv σ) =
      (DomMulAct.mk σ)⁻¹ • uniformHypergraphEquivFunBool r α H := by
  funext s
  rw [uniformHypergraphEquivFunBool_apply, ← DomMulAct.mk_inv, DomMulAct.smul_apply,
    Equiv.symm_apply_apply, uniformHypergraphEquivFunBool_apply, decide_eq_decide,
    TauCeti.UniformHypergraph.mem_mapEquiv_edges_iff]
  have hmap : s.val.map σ.symm.toEmbedding = ((σ⁻¹ • s : Set.powersetCard α r) : Finset α) := by
    ext a
    simp [Set.powersetCard.coe_smul, Finset.mem_smul_finset, Equiv.Perm.smul_def,
      Equiv.symm_apply_eq]
  rw [hmap]

/-- Acting by `c : (Equiv.Perm α)ᵈᵐᵃ` on `uniformHypergraphEquivFunBool r α H` corresponds to
pushing `H` forward along `(DomMulAct.mk.symm c)⁻¹`. -/
theorem smul_uniformHypergraphEquivFunBool {r : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (c : (Equiv.Perm α)ᵈᵐᵃ) (H : TauCeti.UniformHypergraph r α) :
    c • uniformHypergraphEquivFunBool r α H =
      uniformHypergraphEquivFunBool r α (H.mapEquiv (DomMulAct.mk.symm c)⁻¹) := by
  have hc : c = (DomMulAct.mk (DomMulAct.mk.symm c)⁻¹)⁻¹ := by
    rw [DomMulAct.mk_inv, inv_inv, Equiv.apply_symm_apply]
  conv_lhs => rw [hc]
  exact (uniformHypergraphEquivFunBool_mapEquiv (DomMulAct.mk.symm c)⁻¹ H).symm

/-- Two `r`-uniform hypergraphs on `α` are isomorphic if and only if their Boolean indicator
functions lie in the same `(Equiv.Perm α)ᵈᵐᵃ`-orbit. -/
theorem uniformHypergraph_isIso_iff_orbitRel {r : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (F H : TauCeti.UniformHypergraph r α) :
    F.IsIso H ↔
      orbitRel (Equiv.Perm α)ᵈᵐᵃ (Set.powersetCard α r → Bool)
        (uniformHypergraphEquivFunBool r α F) (uniformHypergraphEquivFunBool r α H) := by
  rw [orbitRel_apply, mem_orbit_iff]
  constructor
  · intro h
    rcases TauCeti.UniformHypergraph.isIso_iff.mp h with ⟨φ⟩
    refine ⟨DomMulAct.mk φ.toEquiv, ?_⟩
    have hinv : DomMulAct.mk φ.toEquiv • uniformHypergraphEquivFunBool r α H =
        uniformHypergraphEquivFunBool r α (H.mapEquiv φ.toEquiv.symm) :=
      smul_uniformHypergraphEquivFunBool (DomMulAct.mk φ.toEquiv) H
    have hmap : H.mapEquiv φ.toEquiv.symm = F := by
      simpa using φ.symm.mapEquiv_eq
    rw [hinv, hmap]
  · rintro ⟨c, hc⟩
    have hF : H.mapEquiv (DomMulAct.mk.symm c)⁻¹ = F :=
      (uniformHypergraphEquivFunBool r α).injective
        ((smul_uniformHypergraphEquivFunBool c H).symm.trans hc)
    exact (TauCeti.UniformHypergraph.isIso_iff.mpr
      ⟨hF ▸ H.isoMapEquiv (DomMulAct.mk.symm c)⁻¹⟩).symm

/-- Equivalence between isomorphism classes of `r`-uniform hypergraphs on `α` and
`(Equiv.Perm α)ᵈᵐᵃ`-orbits of Boolean functions on `Set.powersetCard α r`. -/
def uniformHypergraphIsoQuotientEquiv (r : ℕ) (α : Type*) [Fintype α] [DecidableEq α] :
    Quotient (⟨TauCeti.UniformHypergraph.IsIso, TauCeti.UniformHypergraph.isIso_equivalence⟩ :
      Setoid (TauCeti.UniformHypergraph r α)) ≃
      orbitRel.Quotient (Equiv.Perm α)ᵈᵐᵃ (Set.powersetCard α r → Bool) where
  toFun := Quotient.lift (fun H ↦ Quotient.mk'' (uniformHypergraphEquivFunBool r α H))
    fun _ _ h ↦ Quotient.sound' ((uniformHypergraph_isIso_iff_orbitRel _ _).mp h)
  invFun := Quotient.lift
    (fun f ↦ Quotient.mk _ ((uniformHypergraphEquivFunBool r α).symm f))
    fun _ _ h ↦ Quotient.sound <| by
      change TauCeti.UniformHypergraph.IsIso _ _
      rw [uniformHypergraph_isIso_iff_orbitRel]
      simpa using h
  left_inv q := Quotient.inductionOn q fun _ ↦ by simp
  right_inv q := Quotient.inductionOn q fun _ ↦ by simp

/-- Evaluating `uniformHypergraphIsoQuotientEquiv r α` on an isomorphism class `Quotient.mk _ H`.
-/
@[simp]
theorem uniformHypergraphIsoQuotientEquiv_mk (r : ℕ) (α : Type*) [Fintype α] [DecidableEq α]
    (H : TauCeti.UniformHypergraph r α) :
    uniformHypergraphIsoQuotientEquiv r α
        (Quotient.mk ⟨TauCeti.UniformHypergraph.IsIso,
          TauCeti.UniformHypergraph.isIso_equivalence⟩ H) =
      Quotient.mk'' (uniformHypergraphEquivFunBool r α H) := by rfl

/-- Evaluating `(uniformHypergraphIsoQuotientEquiv r α).symm` on an orbit class `Quotient.mk'' f`.
-/
@[simp]
theorem uniformHypergraphIsoQuotientEquiv_symm_mk'' (r : ℕ) (α : Type*) [Fintype α]
    [DecidableEq α] (f : Set.powersetCard α r → Bool) :
    (uniformHypergraphIsoQuotientEquiv r α).symm (Quotient.mk'' f) =
      Quotient.mk ⟨TauCeti.UniformHypergraph.IsIso,
        TauCeti.UniformHypergraph.isIso_equivalence⟩
        ((uniformHypergraphEquivFunBool r α).symm f) := by rfl

/-- The common edge count of all `r`-uniform hypergraphs in an isomorphism class. -/
def uniformHypergraphEdgeCount {r : ℕ} {α : Type*} :
    Quotient (⟨TauCeti.UniformHypergraph.IsIso, TauCeti.UniformHypergraph.isIso_equivalence⟩ :
      Setoid (TauCeti.UniformHypergraph r α)) → ℕ :=
  Quotient.lift (fun H ↦ H.edges.card) fun _ _ h ↦
    (TauCeti.UniformHypergraph.isIso_iff.mp h).elim fun φ ↦ φ.card_edges_eq

/-- Definitional unfolding of `MulAction.uniformHypergraphEdgeCount`. -/
theorem uniformHypergraphEdgeCount_def {r : ℕ} {α : Type*} :
    (uniformHypergraphEdgeCount (r := r) (α := α)) =
      Quotient.lift (fun H ↦ H.edges.card) fun _ _ h ↦
        (TauCeti.UniformHypergraph.isIso_iff.mp h).elim fun φ ↦ φ.card_edges_eq := by rfl

/-- Evaluating `MulAction.uniformHypergraphEdgeCount` on the isomorphism class of `H`. -/
@[simp]
theorem uniformHypergraphEdgeCount_mk {r : ℕ} {α : Type*} (H : TauCeti.UniformHypergraph r α) :
    uniformHypergraphEdgeCount
      (Quotient.mk ⟨TauCeti.UniformHypergraph.IsIso,
        TauCeti.UniformHypergraph.isIso_equivalence⟩ H) = H.edges.card := by rfl

/-- The Pólya substitution `cycleIndexSubst (Equiv.Perm α) (Set.powersetCard α r) (1 + X)`
equals the generating polynomial `∑ C, X ^ uniformHypergraphEdgeCount C` over isomorphism classes
of `r`-uniform hypergraphs on `α`. -/
theorem cycleIndexSubst_perm_powersetCard_one_add_X_eq_sum (r : ℕ) (α : Type*) [Fintype α]
    [DecidableEq α]
    [Fintype (Quotient (⟨TauCeti.UniformHypergraph.IsIso,
      TauCeti.UniformHypergraph.isIso_equivalence⟩ : Setoid (TauCeti.UniformHypergraph r α)))] :
    cycleIndexSubst (Equiv.Perm α) (Set.powersetCard α r) (1 + Polynomial.X : Polynomial ℚ) =
      ∑ C : Quotient (⟨TauCeti.UniformHypergraph.IsIso,
        TauCeti.UniformHypergraph.isIso_equivalence⟩ : Setoid (TauCeti.UniformHypergraph r α)),
        (Polynomial.X : Polynomial ℚ) ^ uniformHypergraphEdgeCount C := by
  classical
  let _ := Fintype.ofFinite (orbitRel.Quotient (Equiv.Perm α)ᵈᵐᵃ (Set.powersetCard α r → Bool))
  let w : Bool → Polynomial ℚ := fun b ↦ if b then Polynomial.X else 1
  have hpow :
      (fun k : ℕ+ ↦ ((1 + Polynomial.X : Polynomial ℚ).comp (Polynomial.X ^ (k : ℕ)))) =
        (fun k : ℕ+ ↦ ∑ b : Bool, w b ^ (k : ℕ)) := by
    funext k; simp [w, Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp, add_comm]
  rw [cycleIndexSubst_eq_aeval_cycleIndex, hpow,
    ← sum_orbitWeight_coloringWeight_eq_aeval_cycleIndex w]
  refine (Fintype.sum_equiv (uniformHypergraphIsoQuotientEquiv r α) _ _ fun C ↦ ?_).symm
  induction C using Quotient.inductionOn with
  | h H =>
    rw [uniformHypergraphIsoQuotientEquiv_mk, orbitWeight_mk'', uniformHypergraphEdgeCount_mk,
      coloringWeight_apply]
    let p : Set.powersetCard α r → Prop := fun s ↦ uniformHypergraphEquivFunBool r α H s = true
    have hsplit :
        (∏ s : Set.powersetCard α r, w (uniformHypergraphEquivFunBool r α H s)) =
          (∏ _ ∈ Finset.univ.filter p, Polynomial.X) *
            ∏ _ ∈ Finset.univ.filter (fun s ↦ ¬ p s), (1 : Polynomial ℚ) := by
      rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ) (p := p)
        (f := fun s ↦ w (uniformHypergraphEquivFunBool r α H s))]
      congr 1
      · refine Finset.prod_congr rfl fun s hs ↦ ?_
        have hs' : uniformHypergraphEquivFunBool r α H s = true := (Finset.mem_filter.mp hs).2
        simp [w, hs']
      · refine Finset.prod_congr rfl fun s hs ↦ ?_
        have hs' : uniformHypergraphEquivFunBool r α H s ≠ true := (Finset.mem_filter.mp hs).2
        simp [w, hs']
    rw [hsplit, Finset.prod_const_one, mul_one, Finset.prod_const,
      ← card_edges_uniformHypergraphEquivFunBool]

/-- **Generating polynomial coefficient theorem**: the `X^k` coefficient of
`cycleIndexSubst (Equiv.Perm α) (Set.powersetCard α r) (1 + Polynomial.X)` counts the
isomorphism classes of `r`-uniform hypergraphs on `α` having `k` edges. -/
theorem cycleIndexSubst_perm_powersetCard_one_add_X (r : ℕ) (α : Type*) [Fintype α]
    [DecidableEq α]
    [Fintype (Quotient (⟨TauCeti.UniformHypergraph.IsIso,
      TauCeti.UniformHypergraph.isIso_equivalence⟩ : Setoid (TauCeti.UniformHypergraph r α)))]
    (k : ℕ) :
    (cycleIndexSubst (Equiv.Perm α) (Set.powersetCard α r)
        (1 + Polynomial.X : Polynomial ℚ)).coeff k =
      (Fintype.card {C : Quotient (⟨TauCeti.UniformHypergraph.IsIso,
        TauCeti.UniformHypergraph.isIso_equivalence⟩ : Setoid (TauCeti.UniformHypergraph r α)) //
          uniformHypergraphEdgeCount C = k} : ℚ) := by
  rw [cycleIndexSubst_perm_powersetCard_one_add_X_eq_sum, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_X_pow]
  rw [Finset.sum_boole]
  norm_cast
  rw [← Fintype.card_subtype]
  exact congrArg Nat.cast (Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ eq_comm))

/-- `Nat.card` version of `cycleIndexSubst_perm_powersetCard_one_add_X` requiring no explicit
`Fintype` instance on the isomorphism quotient. -/
theorem coeff_cycleIndexSubst_perm_powersetCard_one_add_X_natCard (r : ℕ) (α : Type*) [Fintype α]
    [DecidableEq α] (k : ℕ) :
    (cycleIndexSubst (Equiv.Perm α) (Set.powersetCard α r)
        (1 + Polynomial.X : Polynomial ℚ)).coeff k =
      (Nat.card {C : Quotient (⟨TauCeti.UniformHypergraph.IsIso,
        TauCeti.UniformHypergraph.isIso_equivalence⟩ : Setoid (TauCeti.UniformHypergraph r α)) //
          uniformHypergraphEdgeCount C = k} : ℚ) := by
  classical
  have _ : Finite (TauCeti.UniformHypergraph r α) :=
    Finite.of_equiv _ (uniformHypergraphEquivFunBool r α).symm
  let _ := Fintype.ofFinite (Quotient (⟨TauCeti.UniformHypergraph.IsIso,
    TauCeti.UniformHypergraph.isIso_equivalence⟩ : Setoid (TauCeti.UniformHypergraph r α)))
  rw [cycleIndexSubst_perm_powersetCard_one_add_X, Nat.card_eq_fintype_card]

/-- Evaluating `cycleIndexSubst (Equiv.Perm α) (Set.powersetCard α r) (1 + Polynomial.X)` at `1`
counts the total number of isomorphism classes of `r`-uniform hypergraphs on `α`. -/
theorem eval_one_cycleIndexSubst_perm_powersetCard (r : ℕ) (α : Type*) [Fintype α]
    [DecidableEq α]
    [Fintype (Quotient (⟨TauCeti.UniformHypergraph.IsIso,
      TauCeti.UniformHypergraph.isIso_equivalence⟩ : Setoid (TauCeti.UniformHypergraph r α)))] :
    (cycleIndexSubst (Equiv.Perm α) (Set.powersetCard α r)
        (1 + Polynomial.X : Polynomial ℚ)).eval 1 =
      (Fintype.card (Quotient (⟨TauCeti.UniformHypergraph.IsIso,
        TauCeti.UniformHypergraph.isIso_equivalence⟩ :
          Setoid (TauCeti.UniformHypergraph r α))) : ℚ) := by
  rw [cycleIndexSubst_perm_powersetCard_one_add_X_eq_sum, Polynomial.eval_finsetSum]; simp

/-- `Nat.card` version of `eval_one_cycleIndexSubst_perm_powersetCard` requiring no explicit
`Fintype` instance on the isomorphism quotient. -/
theorem eval_one_cycleIndexSubst_perm_powersetCard_natCard (r : ℕ) (α : Type*) [Fintype α]
    [DecidableEq α] :
    (cycleIndexSubst (Equiv.Perm α) (Set.powersetCard α r)
        (1 + Polynomial.X : Polynomial ℚ)).eval 1 =
      (Nat.card (Quotient (⟨TauCeti.UniformHypergraph.IsIso,
        TauCeti.UniformHypergraph.isIso_equivalence⟩ :
          Setoid (TauCeti.UniformHypergraph r α))) : ℚ) := by
  classical
  have _ : Finite (TauCeti.UniformHypergraph r α) :=
    Finite.of_equiv _ (uniformHypergraphEquivFunBool r α).symm
  let _ := Fintype.ofFinite (Quotient (⟨TauCeti.UniformHypergraph.IsIso,
    TauCeti.UniformHypergraph.isIso_equivalence⟩ : Setoid (TauCeti.UniformHypergraph r α)))
  rw [eval_one_cycleIndexSubst_perm_powersetCard, Nat.card_eq_fintype_card]

/-- Natural-number version of `eval_one_cycleIndexSubst_perm_powersetCard` for the unnormalized
substitution over `ℕ`. -/
theorem eval_one_unnormalizedCycleIndexSubst_perm_powersetCard (r : ℕ) (α : Type*) [Fintype α]
    [DecidableEq α]
    [Fintype (Quotient (⟨TauCeti.UniformHypergraph.IsIso,
      TauCeti.UniformHypergraph.isIso_equivalence⟩ : Setoid (TauCeti.UniformHypergraph r α)))] :
    (unnormalizedCycleIndexSubst (Equiv.Perm α) (Set.powersetCard α r)
        (1 + Polynomial.X : Polynomial ℕ)).eval 1 =
      Fintype.card (Equiv.Perm α) *
        Fintype.card (Quotient (⟨TauCeti.UniformHypergraph.IsIso,
          TauCeti.UniformHypergraph.isIso_equivalence⟩ :
            Setoid (TauCeti.UniformHypergraph r α))) := by
  have hsub :
      Polynomial.map (Nat.castRingHom ℚ)
          (unnormalizedCycleIndexSubst (Equiv.Perm α) (Set.powersetCard α r)
            (1 + Polynomial.X : Polynomial ℕ)) =
        unnormalizedCycleIndexSubst (Equiv.Perm α) (Set.powersetCard α r)
          (1 + Polynomial.X : Polynomial ℚ) := by
    rw [unnormalizedCycleIndexSubst_def, unnormalizedCycleIndexSubst_def,
      ← Polynomial.coe_mapRingHom, MvPolynomial.hom_eval₂]
    refine congrArg₂ (MvPolynomial.eval₂ · · (unnormalizedCycleIndex _ _))
      (by ext; simp) (funext fun _ ↦ by simp)
  have heval := congrArg (Polynomial.eval (1 : ℚ))
    (card_mul_cycleIndexSubst_eq_unnormalizedCycleIndexSubst (Equiv.Perm α)
      (Set.powersetCard α r) (1 + Polynomial.X : Polynomial ℚ))
  rw [Polynomial.eval_mul, Polynomial.eval_C, eval_one_cycleIndexSubst_perm_powersetCard,
    ← hsub, Polynomial.eval_map, ← map_one (Nat.castRingHom ℚ), Polynomial.eval₂_hom] at heval
  exact Nat.cast_injective (R := ℚ) (by simpa [Nat.cast_mul] using heval.symm)

end UniformHypergraphEnumeration

/-! ### 7. Concrete witnesses and hypothesis-sharpness counterexample -/

section Witnesses

private theorem univ_perm_fin_three :
    (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2, finRotate 3, (finRotate 3)⁻¹} := by
  ext σ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  revert σ; decide

/-- The unnormalized cycle index of $\mathrm{Sym}(\mathrm{Fin}\,3)$ acting on
$\mathrm{Fin}\,3$ is $y_1^3 + 3 y_1 y_2 + 2 y_3$. -/
theorem unnormalizedCycleIndex_perm_fin_three :
    unnormalizedCycleIndex (Equiv.Perm (Fin 3)) (Fin 3) =
      (MvPolynomial.X 1 : MvPolynomial ℕ+ ℕ) ^ 3 +
        3 * MvPolynomial.X 1 * MvPolynomial.X 2 + 2 * MvPolynomial.X 3 := by
  have h1 : (1 : Equiv.Perm (Fin 3)) ∉ ({Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
      finRotate 3, (finRotate 3)⁻¹} : Finset (Equiv.Perm (Fin 3))) := by decide
  have h2 : Equiv.swap (0 : Fin 3) 1 ∉ ({Equiv.swap 0 2, Equiv.swap 1 2, finRotate 3,
      (finRotate 3)⁻¹} : Finset (Equiv.Perm (Fin 3))) := by decide
  have h3 : Equiv.swap (0 : Fin 3) 2 ∉
      ({Equiv.swap 1 2, finRotate 3, (finRotate 3)⁻¹} : Finset (Equiv.Perm (Fin 3))) := by decide
  have h4 : Equiv.swap (1 : Fin 3) 2 ∉
      ({finRotate 3, (finRotate 3)⁻¹} : Finset (Equiv.Perm (Fin 3))) := by decide
  have h5 : (finRotate 3 : Equiv.Perm (Fin 3)) ≠ (finRotate 3)⁻¹ := by decide
  have hcyc : (finRotate 3 : Equiv.Perm (Fin 3)).IsCycle := isCycle_finRotate_of_le (by decide)
  have hsupp : (finRotate 3 : Equiv.Perm (Fin 3)).supportFinset.card = 3 := by
    rw [supportFinset_finRotate_of_le (by decide), Finset.card_univ, Fintype.card_fin]
  have hm_rot : Equiv.Perm.cycleMonomial ℕ (finRotate 3 : Equiv.Perm (Fin 3)) =
      MvPolynomial.X 3 := by
    rw [Equiv.Perm.cycleMonomial_of_isCycle ℕ hcyc]
    simp only [hsupp, Fintype.card_fin, Nat.sub_self, pow_zero, mul_one]; rfl
  rw [unnormalizedCycleIndex_def, univ_perm_fin_three, Finset.sum_insert h1, Finset.sum_insert h2,
    Finset.sum_insert h3, Finset.sum_insert h4, Finset.sum_pair h5]
  change Equiv.Perm.cycleMonomial ℕ (1 : Equiv.Perm (Fin 3)) +
      (Equiv.Perm.cycleMonomial ℕ (Equiv.swap (0 : Fin 3) 1) +
        (Equiv.Perm.cycleMonomial ℕ (Equiv.swap (0 : Fin 3) 2) +
          (Equiv.Perm.cycleMonomial ℕ (Equiv.swap (1 : Fin 3) 2) +
            (Equiv.Perm.cycleMonomial ℕ (finRotate 3) +
              Equiv.Perm.cycleMonomial ℕ (finRotate 3)⁻¹)))) = _
  rw [Equiv.Perm.cycleMonomial_one, Equiv.Perm.cycleMonomial_swap ℕ (by decide),
    Equiv.Perm.cycleMonomial_swap ℕ (by decide), Equiv.Perm.cycleMonomial_swap ℕ (by decide),
    Equiv.Perm.cycleMonomial_inv, hm_rot]
  simp only [Fintype.card_fin]; ring

/-- The normalized cycle index of $\mathrm{Sym}(\mathrm{Fin}\,3)$ acting on $\mathrm{Fin}\,3$ is
$\frac{1}{6}(y_1^3 + 3 y_1 y_2 + 2 y_3)$. -/
theorem cycleIndex_perm_fin_three :
    cycleIndex (Equiv.Perm (Fin 3)) (Fin 3) =
      (1 / 6 : ℚ) • ((MvPolynomial.X 1 : MvPolynomial ℕ+ ℚ) ^ 3 +
        3 * MvPolynomial.X 1 * MvPolynomial.X 2 + 2 * MvPolynomial.X 3) := by
  have hfac : (Nat.factorial 3 : ℚ) = 6 := by decide
  rw [cycleIndex_eq_smul, unnormalizedCycleIndex_perm_fin_three, Fintype.card_perm,
    Fintype.card_fin, hfac]
  norm_num [map_add, map_mul, map_pow]

/-- Concrete generating polynomial for simple graphs (`2`-uniform hypergraphs) on `Fin 3`:
$Z(S_3, \{0, 1, 2\}^{(2)}; 1 + x) = 1 + x + x^2 + x^3$. -/
theorem cycleIndexSubst_perm_fin_three_powersetCard_two :
    cycleIndexSubst (Equiv.Perm (Fin 3)) (Set.powersetCard (Fin 3) 2)
        (1 + Polynomial.X : Polynomial ℚ) =
      1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
  have hci : cycleIndex (Equiv.Perm (Fin 3)) (Set.powersetCard (Fin 3) 2) =
      cycleIndex (Equiv.Perm (Fin 3)) (Fin 3) := by
    rw [← cycleIndex_perm_fin_three_powersetCard_one_eq_two, cycleIndex_powersetCard_one]
  rw [cycleIndexSubst_def, hci, cycleIndex_perm_fin_three,
    show MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap ℚ ℚ)) =
      MvPolynomial.eval₂ Polynomial.C from rfl]
  simp only [MvPolynomial.smul_eq_C_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
    MvPolynomial.eval₂_add, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X,
    MvPolynomial.eval₂_ofNat, Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp,
    PNat.val_ofNat, pow_one]
  have hfactor :
      (1 + Polynomial.X : Polynomial ℚ) ^ 3 +
          3 * (1 + Polynomial.X) * (1 + Polynomial.X ^ 2) + 2 * (1 + Polynomial.X ^ 3) =
        Polynomial.C (6 : ℚ) * (1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3) := by
    simp only [Polynomial.C_ofNat]; ring
  rw [hfactor, ← mul_assoc, ← Polynomial.C_mul, show (1 / 6 : ℚ) * 6 = 1 by norm_num,
    Polynomial.C_1, one_mul]

/-- There are `4` isomorphism classes of `2`-uniform hypergraphs (simple graphs) on `Fin 3`. -/
theorem natCard_uniformHypergraph_isIso_two_fin_three :
    Nat.card (Quotient (⟨TauCeti.UniformHypergraph.IsIso,
      TauCeti.UniformHypergraph.isIso_equivalence⟩ :
        Setoid (TauCeti.UniformHypergraph 2 (Fin 3)))) = 4 := by
  have h := eval_one_cycleIndexSubst_perm_powersetCard_natCard 2 (Fin 3)
  rw [cycleIndexSubst_perm_fin_three_powersetCard_two] at h
  norm_num at h
  exact_mod_cast h.symm

/-- Hypothesis-sharpness counterexample showing orbit-invariance cannot be dropped from the
weighted coloring orbit-sum identity: for `(Equiv.Perm (Fin 2))ᵈᵐᵃ` acting on `Fin 2 → Fin 2`, the
non-orbit-invariant weight `w φ = if φ 0 = 0 then 0 else 1` has representative sum `∑ᶠ ω, w ω.out`
an integer, whereas the fixed-point average `(1 / |S₂|) ∑ g, ∑_{φ ∈ Fix(g)} w φ` equals `3 / 2`.
-/
theorem exists_non_orbitInvariant_coloring_weight_perm_fin_two :
    let w : (Fin 2 → Fin 2) → ℚ := fun φ ↦ if φ 0 = 0 then 0 else 1
    (∃ (c : (Equiv.Perm (Fin 2))ᵈᵐᵃ) (φ : Fin 2 → Fin 2), w (c • φ) ≠ w φ) ∧
      (∑ᶠ ω : orbitRel.Quotient (Equiv.Perm (Fin 2))ᵈᵐᵃ (Fin 2 → Fin 2), w ω.out) ≠
        (Fintype.card (Equiv.Perm (Fin 2)) : ℚ)⁻¹ *
          ∑ g : Equiv.Perm (Fin 2),
            ∑ φ ∈ Finset.univ.filter (fun φ : Fin 2 → Fin 2 ↦ DomMulAct.mk g • φ = φ), w φ := by
  dsimp only
  refine ⟨⟨DomMulAct.mk (Equiv.swap 0 1), fun i ↦ i, by decide⟩, ?_⟩
  classical
  let Q := orbitRel.Quotient (Equiv.Perm (Fin 2))ᵈᵐᵃ (Fin 2 → Fin 2)
  let _ := Fintype.ofFinite Q
  let wNat : (Fin 2 → Fin 2) → ℕ := fun φ ↦ if φ 0 = 0 then 0 else 1
  have hw_cast : ∀ φ : Fin 2 → Fin 2, (if φ 0 = 0 then (0 : ℚ) else 1) = (wNat φ : ℚ) :=
    fun φ ↦ by by_cases h : φ 0 = 0 <;> simp [wNat, h]
  have hlhs :
      (∑ᶠ ω : Q, if ω.out 0 = 0 then (0 : ℚ) else 1) = ((∑ ω : Q, wNat ω.out : ℕ) : ℚ) := by
    rw [finsum_eq_sum_of_fintype]; simp_rw [hw_cast]; norm_cast
  have hcard : Fintype.card (Equiv.Perm (Fin 2)) = 2 := by decide
  have hsum_nat :
      (∑ g : Equiv.Perm (Fin 2),
          ∑ φ ∈ Finset.univ.filter (fun φ : Fin 2 → Fin 2 ↦ DomMulAct.mk g • φ = φ),
            wNat φ) = 3 := by decide
  have hsum :
      (∑ g : Equiv.Perm (Fin 2),
          ∑ φ ∈ Finset.univ.filter (fun φ : Fin 2 → Fin 2 ↦ DomMulAct.mk g • φ = φ),
            if φ 0 = 0 then (0 : ℚ) else 1) = 3 := by
    simpa [hw_cast] using congrArg (Nat.cast (R := ℚ)) hsum_nat
  rw [hlhs, hcard, hsum]
  intro heq
  have hmul : ((∑ ω : Q, wNat ω.out : ℕ) : ℚ) * 2 = 3 := by rw [heq]; norm_num
  have hnat : (∑ ω : Q, wNat ω.out) * 2 = 3 := by exact_mod_cast hmul
  omega

end Witnesses

end MulAction
