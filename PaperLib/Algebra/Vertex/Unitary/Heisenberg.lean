module

public import PaperLib.Algebra.Vertex.Morphism.Subalgebra
public import PaperLib.Algebra.Vertex.Unitary.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic

import PaperLib.Algebra.Vertex.Borcherds.Basic
import PaperLib.Algebra.Vertex.Borcherds.LieQuotient

/-!
# Commutant Subalgebras and Unitary Heisenberg Tensor Decomposition

Commutant vertex subalgebras, generated vertex subalgebras, rank-$1$ Heisenberg conformal vectors,
exact Heisenberg inner-product orthogonality, and unitary tensor decompositions
$\langle w \rangle \otimes_{\mathbb{C}} \mathrm{Com}(\langle w \rangle, V) \simeq_{\mathbb{C}} V$
for `TauCeti.FormalVertexAxioms`:

1. **Commutants and generated vertex subalgebras**: `commutant`, `isVertexSubalgebra_commutant`,
   mode commutativity between $S$ and $\mathrm{Com}(S, V)$, `generatedSubalgebra`, and the
   singleton commutant criterion `mem_commutant_generatedSubalgebra_singleton_iff`.
2. **Rank-$1$ Heisenberg conformal vector**: `lie_ncoeff_heisenberg`,
   `isConformalVector_heisenbergSubalgebra` ($\omega^1 = \frac{1}{2} w_{(-1)} w$ of central
   charge $1$), and `conformal_sub_heisenberg_mem_commutant`
   ($\omega - \omega^1 \in \mathrm{Com}(\langle w \rangle, V)$).
3. **Unitary Heisenberg tensor decomposition**: `heisMonomial`, exact orthogonality
   `heisMonomial_inner`, `heisenbergCommutantEquiv : ⟨w⟩ ⊗[ℂ] Com(⟨w⟩, V) ≃ₗ[ℂ] V`, and
   tensor-product mode compatibility `heisenbergCommutantEquiv_ncoeff_tmul`.

## Main declarations

- `TauCeti.FormalVertexAxioms.commutant`,
  `TauCeti.FormalVertexAxioms.isVertexSubalgebra_commutant`,
  `TauCeti.FormalVertexAxioms.generatedSubalgebra`,
  `TauCeti.FormalVertexAxioms.isVertexSubalgebra_generatedSubalgebra`,
  `TauCeti.FormalVertexAxioms.mem_commutant_generatedSubalgebra_iff`,
  `TauCeti.FormalVertexAxioms.mem_commutant_generatedSubalgebra_singleton_iff`.
- `TauCeti.FormalVertexAxioms.lie_ncoeff_heisenberg`,
  `TauCeti.FormalVertexAxioms.heisenbergConformal_mem`,
  `TauCeti.FormalVertexAxioms.isConformalVector_heisenbergSubalgebra`,
  `TauCeti.FormalVertexAxioms.conformal_sub_heisenberg_mem_commutant_of_isPrimary`,
  `TauCeti.FormalVertexAxioms.conformal_sub_heisenberg_mem_commutant`.
- `TauCeti.FormalVertexAxioms.heisMonomial`,
  `TauCeti.FormalVertexAxioms.heisMonomial_inner`,
  `TauCeti.FormalVertexAxioms.heisenbergCommutantEquiv`,
  `TauCeti.FormalVertexAxioms.heisenbergCommutantEquiv_tmul`,
  `TauCeti.FormalVertexAxioms.heisenbergCommutantEquiv_ncoeff_tmul`.

## References

* Masahiko Miyamoto, *Rationality of holomorphic vertex operator algebras*, arXiv:2303.12268
  (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset VertexOperator PaperLib.Algebra.Vertex.FormalVertexAxioms
open scoped TensorProduct VertexOperator

namespace TauCeti.FormalVertexAxioms

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Commutants and generated vertex subalgebras -/

section CommutantAndGenerated

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The **commutant** `{ v ∈ V | ∀ α ∈ S, ∀ n : ℕ, α_{(n)} v = 0 }` of `S ≤ V`. -/
def commutant (A : FormalVertexAxioms R V) (S : Submodule R V) : Submodule R V where
  carrier := { v : V | ∀ ⦃α : V⦄, α ∈ S → ∀ n : ℕ, ((A.field α)[[n]]) v = 0 }
  zero_mem' _ _ _ := by simp
  add_mem' {u v} hu hv _ hα n := by rw [map_add, hu hα n, hv hα n, add_zero]
  smul_mem' r {v} hv _ hα n := by rw [map_smul, hv hα n, smul_zero]

lemma commutant_def (A : FormalVertexAxioms R V) (S : Submodule R V) :
    (A.commutant S : Set V) =
      { v : V | ∀ ⦃α : V⦄, α ∈ S → ∀ n : ℕ, ((A.field α)[[n]]) v = 0 } := by rfl

@[simp, grind =] theorem mem_commutant_iff {A : FormalVertexAxioms R V} {S : Submodule R V}
    {v : V} : v ∈ A.commutant S ↔ ∀ ⦃α : V⦄, α ∈ S → ∀ n : ℕ, ((A.field α)[[n]]) v = 0 := by rfl

/-- Over a `ℚ`-algebra `R`, `A.commutant S` is a vertex subalgebra of `A`. -/
theorem isVertexSubalgebra_commutant [Algebra ℚ R] (A : FormalVertexAxioms R V)
    (S : Submodule R V) : IsVertexSubalgebra A (A.commutant S) := by
  rw [isVertexSubalgebra_iff]
  refine ⟨fun α _ n ↦ A.ncoeff_field_apply_vacuum_of_nonneg α n (Nat.cast_nonneg n),
    fun u hu v hv m α hα n ↦ ?_⟩
  have hcomm := LinearMap.congr_fun (A.lie_ncoeff_natCast α u n m) v
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hv hα n, map_zero,
    sub_zero, LinearMap.sum_apply] at hcomm
  rw [hcomm]; exact sum_eq_zero fun j _ ↦ by
    rw [LinearMap.smul_apply, hu hα j, map_zero, map_zero, Pi.zero_apply, LinearMap.zero_apply,
      smul_zero]

/-- All modes of `α ∈ S` commute with all modes of `b ∈ A.commutant S`. -/
theorem commute_ncoeff_of_mem_commutant [Algebra ℚ R] (A : FormalVertexAxioms R V)
    {S : Submodule R V} {α b : V} (hα : α ∈ S) (hb : b ∈ A.commutant S) (m n : ℤ) :
    Commute ((A.field α)[[m]]) ((A.field b)[[n]]) := by
  rw [commute_iff_eq, ← sub_eq_zero]; ext x
  have h := A.lie_ncoeff_apply_eq_finsum α b x m n; rw [Ring.lie_def] at h; rw [h]
  exact finsum_eq_zero_of_forall_eq_zero fun j ↦ by
    rw [hb hα j, map_zero, map_zero, Pi.zero_apply, LinearMap.zero_apply, smul_zero]

/-- Symmetry of the `(-1)`-mode between `α ∈ S` and `b ∈ A.commutant S`:
`α_{(-1)} b = b_{(-1)} α`. -/
theorem ncoeff_neg_one_comm_of_mem_commutant [Algebra ℚ R] (A : FormalVertexAxioms R V)
    {S : Submodule R V} {α b : V} (hα : α ∈ S) (hb : b ∈ A.commutant S) :
    ((A.field α)[[-1]]) b = ((A.field b)[[-1]]) α := by
  calc ((A.field α)[[-1]]) b = (((A.field α)[[-1]] * (A.field b)[[-1]]) A.vacuum) := by
        rw [mul_apply_eq_comp, A.ncoeff_neg_one_field_apply_vacuum]
    _ = (((A.field b)[[-1]] * (A.field α)[[-1]]) A.vacuum) := by
        rw [(A.commute_ncoeff_of_mem_commutant hα hb (-1) (-1)).eq]
    _ = ((A.field b)[[-1]]) α := by rw [mul_apply_eq_comp, A.ncoeff_neg_one_field_apply_vacuum]

/-- Modes of a vertex subalgebra `S` commute past the `(-1)`-creation map on `b ∈ A.commutant S`:
`α_{(m)} (β_{(-1)} b) = (α_{(m)} β)_{(-1)} b`. -/
theorem ncoeff_ncoeff_neg_one_of_mem_commutant [Algebra ℚ R] (A : FormalVertexAxioms R V)
    {S : Submodule R V} (hS : IsVertexSubalgebra A S) {α β b : V} (hα : α ∈ S) (hβ : β ∈ S)
    (hb : b ∈ A.commutant S) (m : ℤ) :
    ((A.field α)[[m]]) (((A.field β)[[-1]]) b) = ((A.field (((A.field α)[[m]]) β))[[-1]]) b := by
  rw [A.ncoeff_neg_one_comm_of_mem_commutant hβ hb, ← mul_apply_eq_comp,
    (A.commute_ncoeff_of_mem_commutant hα hb m (-1)).eq, mul_apply_eq_comp,
    ← A.ncoeff_neg_one_comm_of_mem_commutant (hS.ncoeff_mem hα hβ m) hb]

/-- Modes of `b ∈ A.commutant S` commute past `(-1)`-modes of `β ∈ S`:
`b_{(m)} (β_{(-1)} b') = β_{(-1)} (b_{(m)} b')`. -/
theorem ncoeff_commutant_ncoeff_neg_one [Algebra ℚ R] (A : FormalVertexAxioms R V)
    {S : Submodule R V} {β b b' : V} (hβ : β ∈ S) (hb : b ∈ A.commutant S) (m : ℤ) :
    ((A.field b)[[m]]) (((A.field β)[[-1]]) b') = ((A.field β)[[-1]]) (((A.field b)[[m]]) b') := by
  rw [← mul_apply_eq_comp, (A.commute_ncoeff_of_mem_commutant hβ hb (-1) m).symm.eq,
    mul_apply_eq_comp]

/-- The **vertex subalgebra generated by `S ⊆ V`**. -/
def generatedSubalgebra (A : FormalVertexAxioms R V) (S : Set V) : Submodule R V :=
  sInf { U : Submodule R V | IsVertexSubalgebra A U ∧ S ⊆ (U : Set V) }

lemma generatedSubalgebra_def (A : FormalVertexAxioms R V) (S : Set V) :
    A.generatedSubalgebra S =
      sInf { U : Submodule R V | IsVertexSubalgebra A U ∧ S ⊆ (U : Set V) } := by rfl

/-- `A.generatedSubalgebra S` is a vertex subalgebra of `A`. -/
theorem isVertexSubalgebra_generatedSubalgebra (A : FormalVertexAxioms R V) (S : Set V) :
    IsVertexSubalgebra A (A.generatedSubalgebra S) := isVertexSubalgebra_sInf fun _ hU ↦ hU.1

/-- The generating set `S` is contained in `A.generatedSubalgebra S`. -/
theorem subset_generatedSubalgebra (A : FormalVertexAxioms R V) (S : Set V) :
    S ⊆ (A.generatedSubalgebra S : Set V) := fun _ hx ↦ Submodule.mem_sInf.mpr fun _ hU ↦ hU.2 hx

/-- Universal property of `A.generatedSubalgebra S` among vertex subalgebras `U`. -/
theorem generatedSubalgebra_le_iff (A : FormalVertexAxioms R V) (S : Set V)
    {U : Submodule R V} (hU : IsVertexSubalgebra A U) :
    A.generatedSubalgebra S ≤ U ↔ S ⊆ (U : Set V) :=
  ⟨fun h ↦ (A.subset_generatedSubalgebra S).trans h, fun h ↦ sInf_le ⟨hU, h⟩⟩

/-- General commutant criterion for `A.generatedSubalgebra S`. -/
theorem mem_commutant_generatedSubalgebra_iff [Algebra ℚ R] (A : FormalVertexAxioms R V)
    (S : Set V) (v : V) :
    v ∈ A.commutant (A.generatedSubalgebra S) ↔ ∀ a ∈ S, ∀ n : ℕ, ((A.field a)[[n]]) v = 0 := by
  refine ⟨fun hv a ha n ↦ hv (A.subset_generatedSubalgebra S ha) n, fun hv ↦ ?_⟩
  let U : Submodule R V :=
    { carrier := { α : V | ∀ n : ℕ, ((A.field α)[[n]]) v = 0 }
      zero_mem' := fun _ ↦ by simp
      add_mem' := fun {a b} ha hb n ↦ by simp [ha n, hb n]
      smul_mem' := fun r {a} ha n ↦ by simp [ha n] }
  have hU_sub : IsVertexSubalgebra A U := by
    rw [isVertexSubalgebra_iff]
    refine ⟨fun n ↦ by simp [A.ncoeff_field_vacuum_of_ne (by omega : (n : ℤ) ≠ -1)],
      fun a ha b hb q n ↦ ?_⟩
    rw [show ((A.field (((A.field a)[[q]]) b))[[(n : ℤ)]]) v = _ from A.borcherds_iterate a b v q n]
    have hs1 : (∑ᶠ i : ℕ, (-1 : ℤ) ^ i • Ring.choose q i •
        ((A.field a)[[q - i]]) (((A.field b)[[(n : ℤ) + i]]) v)) = 0 :=
      finsum_eq_zero_of_forall_eq_zero fun i ↦ by
        rw [show (n : ℤ) + (i : ℤ) = ↑(n + i) by omega, hb (n + i), map_zero, smul_zero, smul_zero]
    have hs2 : (∑ᶠ i : ℕ, (-1 : ℤ) ^ i • Ring.choose q i • (q.negOnePow : ℤ) •
        ((A.field b)[[(n : ℤ) + q - i]]) (((A.field a)[[(i : ℤ)]]) v)) = 0 :=
      finsum_eq_zero_of_forall_eq_zero fun i ↦ by
        rw [ha i, map_zero, smul_zero, smul_zero, smul_zero]
    rw [hs1, hs2, sub_self]
  exact fun α hα n ↦ ((A.generatedSubalgebra_le_iff S hU_sub).mpr hv) hα n

/-- Singleton commutant criterion: `v ∈ A.commutant ⟨w⟩ ↔ ∀ n : ℕ, w_{(n)} v = 0`. -/
theorem mem_commutant_generatedSubalgebra_singleton_iff [Algebra ℚ R] (A : FormalVertexAxioms R V)
    (w v : V) :
    v ∈ A.commutant (A.generatedSubalgebra {w}) ↔ ∀ n : ℕ, ((A.field w)[[n]]) v = 0 := by
  rw [A.mem_commutant_generatedSubalgebra_iff]; simp

end CommutantAndGenerated

/-! ### 2. Rank-$1$ Heisenberg conformal vector and commutant stress tensor -/

section HeisenbergConformal

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]

/-- **Heisenberg commutator relations**: `[w_{(m)}, w_{(n)}] = m δ_{m+n, 0} · 1`. -/
theorem lie_ncoeff_heisenberg (A : FormalVertexAxioms R V) {w : V}
    (hw0 : ((A.field w)[[0]]) w = 0) (hw1 : ((A.field w)[[1]]) w = A.vacuum)
    (hw2 : ∀ n : ℤ, 2 ≤ n → ((A.field w)[[n]]) w = 0) (m n : ℤ) :
    ⁅(A.field w)[[m]], (A.field w)[[n]]⁆ =
      (if m + n = 0 then (m : R) else 0) • (1 : Module.End R V) := by
  obtain ⟨N, hN⟩ := A.exists_isLocalOfOrder w w
  have hsum : ⁅(A.field w)[[m]], (A.field w)[[n]]⁆ =
      ∑ j ∈ range 2, Ring.choose m j • (A.field (((A.field w)[[j]]) w))[[m + n - j]] := by
    rw [A.lie_ncoeff_eq_sum_of_isLocalOfOrder (hN.mono (le_max_left N 2)) m n]
    symm; refine sum_subset (range_mono (le_max_right N 2)) fun j _ hj ↦ ?_
    rw [mem_range, not_lt] at hj
    rw [hw2 j (by omega), map_zero, map_zero, Pi.zero_apply, smul_zero]
  rw [hsum, sum_range_succ, sum_range_one]
  simp only [Nat.cast_zero, Nat.cast_one, Ring.choose_zero_right, Ring.choose_one_right, one_smul,
    hw0, hw1, map_zero, Pi.zero_apply, zero_add, A.ncoeff_field_vacuum]
  split_ifs with h1 h2 h2
  · rw [← Int.cast_smul_eq_zsmul R]
  · omega
  · omega
  · simp

end HeisenbergConformal

section HeisenbergConformalField

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

omit [CharZero K] in
/-- `(2 : K)⁻¹ • w_{(-1)} w ∈ A.generatedSubalgebra {w}`. -/
theorem heisenbergConformal_mem (A : FormalVertexAxioms K V) (w : V) :
    (2 : K)⁻¹ • ((A.field w)[[-1]]) w ∈ A.generatedSubalgebra {w} :=
  (A.generatedSubalgebra {w}).smul_mem _ ((A.isVertexSubalgebra_generatedSubalgebra {w}).ncoeff_mem
    (A.subset_generatedSubalgebra {w} (Set.mem_singleton w))
    (A.subset_generatedSubalgebra {w} (Set.mem_singleton w)) (-1))

private lemma ncoeff_heisenbergConformal_apply (A : FormalVertexAxioms K V) {w : V}
    (hw0 : ((A.field w)[[0]]) w = 0) (hw1 : ((A.field w)[[1]]) w = A.vacuum)
    (hw2 : ∀ n : ℤ, 2 ≤ n → ((A.field w)[[n]]) w = 0) (j : ℕ) :
    ((A.field w)[[j]]) ((2 : K)⁻¹ • ((A.field w)[[-1]]) w) = if j = 1 then w else 0 := by
  rw [map_smul]
  have hcomm := LinearMap.congr_fun (A.lie_ncoeff_heisenberg hw0 hw1 hw2 j (-1)) w
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    sub_eq_iff_eq_add] at hcomm
  rw [hcomm]
  rcases j with _ | j; · simp [hw0]
  rcases j with _ | j
  · rw [show ((0 + 1 : ℕ) : ℤ) = 1 by rfl, add_neg_cancel,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      Int.cast_one, one_smul, one_apply_eq_self, hw1, A.ncoeff_neg_one_field_apply_vacuum,
      ← two_smul K w, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  · have hne : ((j + 1 + 1 : ℕ) : ℤ) + (-1 : ℤ) ≠ 0 := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_smul, LinearMap.zero_apply, zero_add,
      hw2 _ (by omega), map_zero, smul_zero, ite_eq_right_iff.mpr fun h ↦ by omega]

private lemma lie_virasoroMode_heisenbergConformal_ncoeff (A : FormalVertexAxioms K V) {w : V}
    (hw0 : ((A.field w)[[0]]) w = 0) (hw1 : ((A.field w)[[1]]) w = A.vacuum)
    (hw2 : ∀ n : ℤ, 2 ≤ n → ((A.field w)[[n]]) w = 0) (m n : ℤ) :
    ⁅A.virasoroMode ((2 : K)⁻¹ • ((A.field w)[[-1]]) w) m, (A.field w)[[n]]⁆ =
      -(n : K) • (A.field w)[[m + n]] := by
  let ω₁ : V := (2 : K)⁻¹ • ((A.field w)[[-1]]) w
  have hflip : ⁅(A.field w)[[n]], A.virasoroMode ω₁ m⁆ = (n : K) • (A.field w)[[m + n]] := by
    obtain ⟨N, hN⟩ := A.exists_isLocalOfOrder w ω₁
    rw [A.virasoroMode_def,
      A.lie_ncoeff_eq_sum_of_isLocalOfOrder (hN.mono (le_max_left N 2)) n (m + 1)]
    have hsub : (∑ j ∈ range 2, Ring.choose n j •
          (A.field (((A.field w)[[j]]) ω₁))[[n + (m + 1) - j]]) =
        ∑ j ∈ range (max N 2), Ring.choose n j •
          (A.field (((A.field w)[[j]]) ω₁))[[n + (m + 1) - j]] :=
      sum_subset (range_mono (le_max_right N 2)) fun j _ hj ↦ by
        rw [mem_range, not_lt] at hj
        have h0 := A.ncoeff_heisenbergConformal_apply hw0 hw1 hw2 j
        rw [ite_eq_right_iff.mpr fun h ↦ by omega] at h0
        rw [show ((A.field w)[[j]]) ω₁ = 0 from h0, map_zero, map_zero, Pi.zero_apply, smul_zero]
    rw [← hsub, sum_range_succ, sum_range_one]
    have h0 : ((A.field w)[[0]]) ω₁ = 0 := by
      have h := A.ncoeff_heisenbergConformal_apply hw0 hw1 hw2 0
      rwa [Nat.cast_zero, ite_eq_right_iff.mpr fun hc ↦ absurd hc zero_ne_one] at h
    have h1 : ((A.field w)[[1]]) ω₁ = w := by
      have h := A.ncoeff_heisenbergConformal_apply hw0 hw1 hw2 1
      rwa [Nat.cast_one, ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc] at h
    rw [Nat.cast_zero, Nat.cast_one, Ring.choose_zero_right, Ring.choose_one_right,
      h0, h1, map_zero, map_zero, Pi.zero_apply, smul_zero, zero_add,
      show n + (m + 1) - 1 = m + n by omega, ← Int.cast_smul_eq_zsmul K]
  rw [← lie_skew, hflip, neg_smul]

/-- **Rank-$1$ Heisenberg conformal vector**: `(2 : K)⁻¹ • w_{(-1)} w` is a conformal vector of
central charge `1` on `A.generatedSubalgebra {w}`. -/
theorem isConformalVector_heisenbergSubalgebra (A : FormalVertexAxioms K V) {w : V}
    (hw0 : ((A.field w)[[0]]) w = 0) (hw1 : ((A.field w)[[1]]) w = A.vacuum)
    (hw2 : ∀ n : ℤ, 2 ≤ n → ((A.field w)[[n]]) w = 0) :
    (A.isVertexSubalgebra_generatedSubalgebra {w}).formalVertexAxioms.IsConformalVector
      ⟨(2 : K)⁻¹ • ((A.field w)[[-1]]) w, A.heisenbergConformal_mem w⟩ 1 := by
  let H := A.generatedSubalgebra {w}; let hH := A.isVertexSubalgebra_generatedSubalgebra {w}
  let ω₁ : V := (2 : K)⁻¹ • ((A.field w)[[-1]]) w
  have hmode (m : ℤ) (hm : 0 ≤ m) : A.virasoroMode ω₁ m ω₁ = (2 : K)⁻¹ •
      (((A.field w)[[m - 1]]) w + ((A.field w)[[-1]]) (((A.field w)[[m - 1]]) A.vacuum)) := by
    rw [map_smul]; congr 1
    have h1 := LinearMap.congr_fun
      (A.lie_virasoroMode_heisenbergConformal_ncoeff hw0 hw1 hw2 m (-1)) w
    have h2 := LinearMap.congr_fun
      (A.lie_virasoroMode_heisenbergConformal_ncoeff hw0 hw1 hw2 m (-1)) A.vacuum
    rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      sub_eq_iff_eq_add, LinearMap.smul_apply, Int.cast_neg, Int.cast_one, neg_neg, one_smul,
      show m + (-1 : ℤ) = m - 1 by omega] at h1
    rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      A.ncoeff_neg_one_field_apply_vacuum, A.virasoroMode_apply_vacuum_of_ge_neg_one ω₁ (by omega),
      map_zero, sub_zero, LinearMap.smul_apply, Int.cast_neg, Int.cast_one, neg_neg, one_smul,
      show m + (-1 : ℤ) = m - 1 by omega] at h2
    rw [h1, h2]
  have hT_sub : H ≤
      { carrier := { x : V | ((A.field ω₁)[[0]]) x = A.translation x }
        zero_mem' := by simp
        add_mem' := fun {a b} ha hb ↦ by
          change ((A.field ω₁)[[0]]) (a + b) = A.translation (a + b)
          rw [map_add, map_add, ha, hb]
        smul_mem' := fun r {a} ha ↦ by
          have ha' : ((A.field ω₁)[[0]]) a = A.translation a := ha
          calc ((A.field ω₁)[[0]]) (r • a) = r • ((A.field ω₁)[[0]]) a := map_smul _ r a
            _ = r • A.translation a := by rw [ha']
            _ = A.translation (r • a) := (map_smul _ r a).symm } := by
    refine (A.generatedSubalgebra_le_iff {w} ?_).mpr ?_
    · rw [isVertexSubalgebra_iff]
      refine ⟨by simp, fun a ha b hb n ↦ ?_⟩
      change ((A.field ω₁)[[0]]) (((A.field a)[[n]]) b) = A.translation (((A.field a)[[n]]) b)
      rw [A.ncoeff_zero_ncoeff_apply, A.translation_ncoeff_apply, ha, hb]
    · intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx
      change ((A.field ω₁)[[0]]) x = A.translation x
      have hcomm := LinearMap.congr_fun
        (A.lie_virasoroMode_heisenbergConformal_ncoeff hw0 hw1 hw2 (-1) (-1)) A.vacuum
      rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
        A.ncoeff_neg_one_field_apply_vacuum, A.virasoroMode_apply_vacuum_of_ge_neg_one ω₁ le_rfl,
        map_zero, sub_zero, LinearMap.smul_apply, Int.cast_neg, Int.cast_one, neg_neg, one_smul,
        A.virasoroMode_apply, show (-1 : ℤ) + 1 = 0 by omega,
        show (-1 : ℤ) + (-1 : ℤ) = -2 by omega, ← A.translation_apply] at hcomm
      exact hcomm
  rw [hH.formalVertexAxioms.isConformalVector_iff_field]
  refine ⟨?_, ?_, ?_, ?_, fun j hj ↦ ?_⟩
  · ext x; rw [hH.coe_ncoeff_formalVertexAxioms_field_apply, hH.coe_formalVertexAxioms_translation]
    exact hT_sub x.property
  · apply Subtype.ext; rw [hH.coe_ncoeff_formalVertexAxioms_field_apply]
    have h0 := hmode 0 le_rfl
    rw [A.virasoroMode_apply, zero_add, zero_sub, A.ncoeff_neg_one_field_apply_vacuum] at h0
    rw [h0, ← two_smul K (((A.field w)[[-1]]) w), smul_comm, Submodule.coe_smul]
  · apply Subtype.ext; rw [hH.coe_ncoeff_formalVertexAxioms_field_apply]
    have h1 := hmode 1 (by omega)
    rw [A.virasoroMode_apply, show (1 : ℤ) + 1 = 2 by omega, sub_self, hw0,
      A.ncoeff_field_apply_vacuum_of_nonneg w 0 le_rfl, map_zero, add_zero, smul_zero] at h1
    exact h1
  · apply Subtype.ext
    rw [hH.coe_ncoeff_formalVertexAxioms_field_apply, Submodule.coe_smul,
      hH.formalVertexAxioms_vacuum]
    have h2 := hmode 2 (by omega)
    rw [A.virasoroMode_apply, show (2 : ℤ) + 1 = 3 by omega, show (2 : ℤ) - 1 = 1 by omega, hw1,
      A.ncoeff_field_apply_vacuum_of_nonneg w 1 (by omega), map_zero, add_zero] at h2
    exact h2.trans (by rw [one_div])
  · apply Subtype.ext; rw [hH.coe_ncoeff_formalVertexAxioms_field_apply]
    have hm := hmode (j - 1) (by omega)
    rw [A.virasoroMode_apply, show j - 1 + 1 = j by omega, hw2 (j - 1 - 1) (by omega),
      A.ncoeff_field_apply_vacuum_of_nonneg w (j - 1 - 1) (by omega), map_zero, add_zero,
      smul_zero] at hm
    exact hm

/-- For a primary weight-$1$ Heisenberg generator `w`, `ω - ω¹` lies in `A.commutant ⟨w⟩`. -/
theorem conformal_sub_heisenberg_mem_commutant_of_isPrimary (A : FormalVertexAxioms K V)
    {ω w : V} {c : K} (hω : A.IsConformalVector ω c) (hprim : A.IsPrimary ω w 1)
    (hw0 : ((A.field w)[[0]]) w = 0) (hw1 : ((A.field w)[[1]]) w = A.vacuum)
    (hw2 : ∀ n : ℤ, 2 ≤ n → ((A.field w)[[n]]) w = 0) :
    ω - (2 : K)⁻¹ • ((A.field w)[[-1]]) w ∈ A.commutant (A.generatedSubalgebra {w}) := by
  rw [A.mem_commutant_generatedSubalgebra_singleton_iff]; intro n
  rw [map_sub, sub_eq_zero, A.ncoeff_heisenbergConformal_apply hw0 hw1 hw2 n]
  have htrunc : ∀ j : ℕ, 2 ≤ j → ((A.field ω)[[(n : ℤ) + j]]) w = 0 := fun j hj ↦ by
    have hp := hprim.virasoroMode_apply_eq_zero_of_ge_one (n := (n : ℤ) + j - 1) (by omega)
    simpa [A.virasoroMode_apply, show (n : ℤ) + j - 1 + 1 = (n : ℤ) + j by omega] using hp
  rw [A.ncoeff_apply_eq_sum_translation_pow w ω n htrunc, sum_range_succ, sum_range_one]
  have hL0 : ((A.field ω)[[1]]) w = w := by
    simpa [A.virasoroMode_apply, hasConformalWeight_iff] using hprim.hasConformalWeight
  have hL1 : ((A.field ω)[[2]]) w = 0 := by
    simpa [A.virasoroMode_apply] using hprim.isQuasiPrimary.virasoroMode_one_apply
  rcases n with _ | n
  · have h2pow : ((2 : ℤ).negOnePow : ℤ) = 1 := by decide
    simp only [Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
      inv_one, map_one, pow_zero, pow_one, one_apply_eq_self, one_smul, zero_ne_one, ↓reduceIte,
      Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_smul,
      hω.ncoeff_zero_eq_translation, hL0]
    rw [show (1 : ℤ) + 1 = 2 by omega, h2pow, one_smul, neg_add_cancel]
  · rcases n with _ | n
    · have h2pow : ((2 : ℤ).negOnePow : ℤ) = 1 := by decide
      rw [show ((0 + 1 : ℕ) : ℤ) = 1 by rfl, Nat.cast_zero, add_zero,
        show (1 : ℤ) + 1 = 2 by omega, h2pow, one_smul, hL0, hL1, map_zero, smul_zero, smul_zero,
        add_zero]
      simp
    · have h0 : ((A.field ω)[[↑(n + 1 + 1) + (0 : ℕ)]]) w = 0 := by
        simpa [A.virasoroMode_apply] using
          hprim.virasoroMode_apply_eq_zero_of_ge_one (n := ((n + 1 + 1 : ℕ) : ℤ) - 1) (by omega)
      have h1 : ((A.field ω)[[↑(n + 1 + 1) + (1 : ℕ)]]) w = 0 := by
        simpa [A.virasoroMode_apply] using
          hprim.virasoroMode_apply_eq_zero_of_ge_one (n := ((n + 1 + 1 : ℕ) : ℤ)) (by omega)
      rw [h0, h1, map_zero, map_zero, smul_zero, smul_zero, smul_zero, smul_zero, add_zero,
        ite_eq_right_iff.mpr fun h ↦ by omega]

/-- In a nonnegatively graded VOA (`∀ n < 0, weight n = ⊥`), for a weight-$1$ Heisenberg
generator `w` with `L_1 w = 0`, `ω - (2 : K)⁻¹ • w_{(-1)} w ∈ A.commutant ⟨w⟩`. -/
theorem conformal_sub_heisenberg_mem_commutant (A : FormalVertexAxioms K V)
    {ω w : V} {c : K} {weight : ℤ → Submodule K V}
    (hω : A.IsConformalVector ω c) (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
    (hneg : ∀ n : ℤ, n < 0 → weight n = ⊥) (hw_wt : w ∈ weight 1) (hwL1 : A.virasoroMode ω 1 w = 0)
    (hw0 : ((A.field w)[[0]]) w = 0) (hw1 : ((A.field w)[[1]]) w = A.vacuum)
    (hw2 : ∀ n : ℤ, 2 ≤ n → ((A.field w)[[n]]) w = 0) :
    ω - (2 : K)⁻¹ • ((A.field w)[[-1]]) w ∈ A.commutant (A.generatedSubalgebra {w}) := by
  have hω_mem : ω ∈ weight 2 := by
    rw [hgr.mem_weight_iff, A.virasoroMode_apply, show (0 : ℤ) + 1 = 1 by omega]
    simpa using hω.ncoeff_one_apply_self
  have hprim : A.IsPrimary ω w 1 := by
    rw [isPrimary_iff]
    refine ⟨by simpa using hgr.eigenspace 1 hw_wt, fun m hm ↦ ?_⟩
    rcases eq_or_lt_of_le hm with rfl | hm2; · exact hwL1
    rw [A.virasoroMode_apply]; have hmem := hgr.ncoeff_mem (m + 1) hω_mem hw_wt
    rw [show 2 + 1 - (m + 1) - 1 = 1 - m by omega, hneg (1 - m) (by omega),
      Submodule.mem_bot] at hmem
    exact hmem
  exact A.conformal_sub_heisenberg_mem_commutant_of_isPrimary hω hprim hw0 hw1 hw2

end HeisenbergConformalField

/-! ### 3. Heisenberg monomials and unitary tensor decomposition -/

section HeisenbergDecomposition

private lemma finsupp_single_add_sub_eq (m : ℕ+) {μ : ℕ+ →₀ ℕ} (hm : μ m ≠ 0) :
    Finsupp.single m 1 + (μ - Finsupp.single m 1) = μ := by
  ext n; simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
  split_ifs with h; · subst h; omega
  · simp

private lemma finsupp_ind {P : (ℕ+ →₀ ℕ) → Prop} (h0 : P 0)
    (hstep : ∀ (m : ℕ+) (μ : ℕ+ →₀ ℕ), P μ → P (Finsupp.single m 1 + μ)) (μ : ℕ+ →₀ ℕ) :
    P μ := by
  have hdeg : ∀ d : ℕ, ∀ μ : ℕ+ →₀ ℕ, (μ.sum fun _ k ↦ k) = d → P μ := fun d ↦ by
    induction d with
    | zero =>
      intro μ hμ; have hμ0 : μ = 0 := by
        ext n; by_contra hn
        have hle : μ n ≤ ∑ x ∈ μ.support, μ x := single_le_sum (f := fun x ↦ μ x)
          (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hn)
        have hpos : 0 < μ n := Nat.pos_of_ne_zero hn
        change ∑ x ∈ μ.support, μ x = 0 at hμ; omega
      exact hμ0 ▸ h0
    | succ d ih =>
      intro μ hμ
      have hne : μ.support.Nonempty := Finset.ne_empty_iff_nonempty.mp fun hemp ↦ by
        rw [Finsupp.sum, hemp, sum_empty] at hμ; omega
      obtain ⟨m, hm⟩ := hne
      let μ' : ℕ+ →₀ ℕ := μ - Finsupp.single m 1
      have heq := finsupp_single_add_sub_eq m (Finsupp.mem_support_iff.mp hm)
      have hsum : (μ'.sum fun _ k ↦ k) = d := by
        have h1 : (Finsupp.single m 1 + μ').sum (fun _ k ↦ k) =
            (Finsupp.single m 1).sum (fun _ k ↦ k) + μ'.sum (fun _ k ↦ k) :=
          Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
        rw [heq, hμ, Finsupp.sum_single_index rfl] at h1; omega
      exact heq ▸ hstep m μ' (ih μ' hsum)
  exact hdeg (μ.sum fun _ k ↦ k) μ rfl

private lemma list_prod_perm_of_commute {M : Type*} [Monoid M] {l₁ l₂ : List M}
    (hp : l₁.Perm l₂) (hcomm : ∀ x ∈ l₁, ∀ y ∈ l₁, Commute x y) : l₁.prod = l₂.prod := by
  induction hp with
  | nil => rfl
  | cons x _ ih =>
    simp only [List.prod_cons]; congr 1
    exact ih fun a ha b hb ↦ hcomm a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb)
  | swap x y _ =>
    simp only [List.prod_cons, ← mul_assoc]; congr 1; exact (hcomm y (by simp) x (by simp)).eq
  | trans h₁ _ ih₁ ih₂ =>
    exact (ih₁ hcomm).trans (ih₂ fun a ha b hb ↦ hcomm a (h₁.symm.subset ha) b (h₁.symm.subset hb))

private lemma list_prod_map_pow_single_add {M : Type*} [Monoid M] (f : ℕ+ → M)
    (hcomm : ∀ m n : ℕ+, Commute (f m) (f n)) (m : ℕ+) (μ : ℕ+ →₀ ℕ) :
    (((Finsupp.single m 1 + μ).support.sort (· ≤ ·)).map
        fun n : ℕ+ ↦ f n ^ ((Finsupp.single m 1 + μ : ℕ+ →₀ ℕ) n)).prod =
      f m * ((μ.support.sort (· ≤ ·)).map fun n : ℕ+ ↦ f n ^ μ n).prod := by
  let ν : ℕ+ →₀ ℕ := Finsupp.single m 1 + μ
  have hsupp : ν.support = insert m μ.support := by
    ext n; simp only [ν, Finsupp.mem_support_iff, add_apply, Finsupp.single_apply,
      mem_insert]
    by_cases hnm : m = n; · subst hnm; simp
    · simp [Ne.symm hnm]
  have hcp : ∀ {l : List ℕ+} (g : ℕ+ → ℕ), ∀ x ∈ l.map fun n ↦ f n ^ g n,
      ∀ y ∈ l.map fun n ↦ f n ^ g n, Commute x y := fun _ _ hx _ hy ↦ by
    rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; rcases List.mem_map.mp hy with ⟨b, _, rfl⟩
    exact (hcomm a b).pow_pow _ _
  have hmap_rest : ∀ l : List ℕ+, m ∉ l →
      l.map (fun n : ℕ+ ↦ f n ^ ν n) = l.map (fun n : ℕ+ ↦ f n ^ μ n) := fun l hl ↦
    List.map_congr_left fun n hn ↦ by
      have hnm : n ≠ m := fun h ↦ hl (h ▸ hn)
      change f n ^ (Finsupp.single m 1 n + μ n) = f n ^ μ n
      rw [Finsupp.single_eq_of_ne hnm, zero_add]
  by_cases hm : m ∈ μ.support
  · let l := (μ.support.erase m).sort (· ≤ ·)
    have hperm : (μ.support.sort (· ≤ ·)).Perm (m :: l) :=
      (List.perm_ext_iff_of_nodup (sort_nodup _ _)
        (List.nodup_cons.mpr ⟨by simp, sort_nodup _ _⟩)).mpr fun n ↦ by
          simp only [mem_sort, List.mem_cons, mem_erase]
          by_cases hnm : n = m; · subst hnm; simp [hm]
          · simp [hnm]
    have hlhs : ((ν.support.sort (· ≤ ·)).map fun n : ℕ+ ↦ f n ^ ν n).prod =
        f m ^ (1 + μ m) * (l.map fun n : ℕ+ ↦ f n ^ μ n).prod := by
      rw [hsupp, insert_eq_of_mem hm,
        list_prod_perm_of_commute (hperm.map fun n : ℕ+ ↦ f n ^ ν n) (hcp _),
        List.map_cons, List.prod_cons, hmap_rest l (by simp [l])]
      change f m ^ (Finsupp.single m 1 m + μ m) * _ = _; rw [Finsupp.single_eq_same]
    have hrhs : ((μ.support.sort (· ≤ ·)).map fun n : ℕ+ ↦ f n ^ μ n).prod =
        f m ^ μ m * (l.map fun n : ℕ+ ↦ f n ^ μ n).prod := by
      rw [list_prod_perm_of_commute (hperm.map fun n : ℕ+ ↦ f n ^ μ n) (hcp _),
        List.map_cons, List.prod_cons]
    change ((ν.support.sort (· ≤ ·)).map fun n : ℕ+ ↦ f n ^ ν n).prod = _
    rw [hlhs, hrhs, ← mul_assoc, ← pow_succ', add_comm 1 (μ m)]
  · have hperm : ((insert m μ.support).sort (· ≤ ·)).Perm (m :: μ.support.sort (· ≤ ·)) :=
      (List.perm_ext_iff_of_nodup (sort_nodup _ _)
        (List.nodup_cons.mpr ⟨by simp [hm], sort_nodup _ _⟩)).mpr fun _ ↦ by simp
    change ((ν.support.sort (· ≤ ·)).map fun n : ℕ+ ↦ f n ^ ν n).prod = _
    rw [hsupp, list_prod_perm_of_commute (hperm.map fun n : ℕ+ ↦ f n ^ ν n) (hcp _),
      List.map_cons, List.prod_cons, hmap_rest _ (by simp [hm])]
    change f m ^ (Finsupp.single m 1 m + μ m) * _ = _
    rw [Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp hm, add_zero, pow_one]

section HeisMonomialGeneral

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Product of negative Heisenberg modes `∏_{n ∈ supp μ} w_{(-n)}^{μ n}` applied to `b`. -/
def heisMonomial (A : FormalVertexAxioms R V) (w : V) (μ : ℕ+ →₀ ℕ) (b : V) : V :=
  (((μ.support.sort (· ≤ ·)).map fun n : ℕ+ ↦ ((A.field w)[[-((n : ℕ) : ℤ)]]) ^ μ n).prod) b

lemma heisMonomial_def (A : FormalVertexAxioms R V) (w : V) (μ : ℕ+ →₀ ℕ) (b : V) :
    A.heisMonomial w μ b = (((μ.support.sort (· ≤ ·)).map
      fun n : ℕ+ ↦ ((A.field w)[[-((n : ℕ) : ℤ)]]) ^ μ n).prod) b := by rfl

@[simp, grind =] theorem heisMonomial_zero (A : FormalVertexAxioms R V) (w b : V) :
    A.heisMonomial w 0 b = b := by simp [heisMonomial]

@[simp] theorem heisMonomial_add_right (A : FormalVertexAxioms R V) (w : V) (μ : ℕ+ →₀ ℕ)
    (b₁ b₂ : V) :
    A.heisMonomial w μ (b₁ + b₂) = A.heisMonomial w μ b₁ + A.heisMonomial w μ b₂ := by
  simp [heisMonomial]

@[simp] theorem heisMonomial_smul_right (A : FormalVertexAxioms R V) (w : V) (μ : ℕ+ →₀ ℕ)
    (r : R) (b : V) : A.heisMonomial w μ (r • b) = r • A.heisMonomial w μ b := by
  simp [heisMonomial]

/-- Single-step creation rule for Heisenberg monomials: adding one mode `w_{(-m)}` prepends
`((A.field w)[[-m]])`. -/
theorem heisMonomial_single_add [Algebra ℚ R] (A : FormalVertexAxioms R V) {w : V}
    (hw0 : ((A.field w)[[0]]) w = 0) (hw1 : ((A.field w)[[1]]) w = A.vacuum)
    (hw2 : ∀ n : ℤ, 2 ≤ n → ((A.field w)[[n]]) w = 0) (m : ℕ+) (μ : ℕ+ →₀ ℕ) (b : V) :
    A.heisMonomial w (Finsupp.single m 1 + μ) b =
      ((A.field w)[[-((m : ℕ) : ℤ)]]) (A.heisMonomial w μ b) := by
  have hcomm : ∀ a b : ℕ+, Commute ((A.field w)[[-((a : ℕ) : ℤ)]])
      ((A.field w)[[-((b : ℕ) : ℤ)]]) := fun a b ↦ by
    rw [commute_iff_eq, ← sub_eq_zero, ← Ring.lie_def, A.lie_ncoeff_heisenberg hw0 hw1 hw2]
    have ha : 0 < (a : ℕ) := a.pos; have hb : 0 < (b : ℕ) := b.pos
    simp [show -((a : ℕ) : ℤ) + -((b : ℕ) : ℤ) ≠ 0 by omega]
  rw [heisMonomial_def, list_prod_map_pow_single_add _ hcomm m μ, mul_apply_eq_comp,
    heisMonomial_def]

/-- Every Heisenberg monomial applied to `A.vacuum` belongs to `A.generatedSubalgebra {w}`. -/
theorem heisMonomial_vacuum_mem_generatedSubalgebra [Algebra ℚ R] (A : FormalVertexAxioms R V)
    {w : V} (hw0 : ((A.field w)[[0]]) w = 0) (hw1 : ((A.field w)[[1]]) w = A.vacuum)
    (hw2 : ∀ n : ℤ, 2 ≤ n → ((A.field w)[[n]]) w = 0) (μ : ℕ+ →₀ ℕ) :
    A.heisMonomial w μ A.vacuum ∈ A.generatedSubalgebra {w} := by
  refine finsupp_ind (P := fun μ ↦ A.heisMonomial w μ A.vacuum ∈ A.generatedSubalgebra {w}) ?_ ?_ μ
  · rw [A.heisMonomial_zero]; exact (A.isVertexSubalgebra_generatedSubalgebra {w}).vacuum_mem
  · intro m ν hν; rw [A.heisMonomial_single_add hw0 hw1 hw2]
    exact (A.isVertexSubalgebra_generatedSubalgebra {w}).ncoeff_mem
      (A.subset_generatedSubalgebra {w} (Set.mem_singleton w)) hν _

/-- For `b ∈ A.commutant (A.generatedSubalgebra {w})`, applying
`(A.heisMonomial w μ A.vacuum)_{(-1)}` to `b` equals `A.heisMonomial w μ b`. -/
theorem ncoeff_neg_one_heisMonomial_vacuum [Algebra ℚ R] (A : FormalVertexAxioms R V) {w : V}
    (hw0 : ((A.field w)[[0]]) w = 0) (hw1 : ((A.field w)[[1]]) w = A.vacuum)
    (hw2 : ∀ n : ℤ, 2 ≤ n → ((A.field w)[[n]]) w = 0)
    (μ : ℕ+ →₀ ℕ) {b : V} (hb : b ∈ A.commutant (A.generatedSubalgebra {w})) :
    ((A.field (A.heisMonomial w μ A.vacuum))[[-1]]) b = A.heisMonomial w μ b := by
  refine finsupp_ind (P := fun μ ↦
    ((A.field (A.heisMonomial w μ A.vacuum))[[-1]]) b = A.heisMonomial w μ b) (by simp) ?_ μ
  intro m ν ih
  rw [A.heisMonomial_single_add hw0 hw1 hw2, A.heisMonomial_single_add hw0 hw1 hw2, ← ih]
  exact (A.ncoeff_ncoeff_neg_one_of_mem_commutant (A.isVertexSubalgebra_generatedSubalgebra {w})
    (A.subset_generatedSubalgebra {w} (Set.mem_singleton w))
    (A.heisMonomial_vacuum_mem_generatedSubalgebra hw0 hw1 hw2 ν) hb _).symm

private lemma ncoeff_pos_heisMonomial_of_eq_zero [Algebra ℚ R] (A : FormalVertexAxioms R V) {w : V}
    (hw0 : ((A.field w)[[0]]) w = 0) (hw1 : ((A.field w)[[1]]) w = A.vacuum)
    (hw2 : ∀ n : ℤ, 2 ≤ n → ((A.field w)[[n]]) w = 0)
    (m : ℕ+) {b : V} (hb : b ∈ A.commutant (A.generatedSubalgebra {w})) (ν : ℕ+ →₀ ℕ) :
    ν m = 0 → ((A.field w)[[(m : ℕ)]]) (A.heisMonomial w ν b) = 0 := by
  refine finsupp_ind (P := fun ν ↦ ν m = 0 → ((A.field w)[[(m : ℕ)]]) (A.heisMonomial w ν b) = 0)
    (fun _ ↦ by
      rw [A.heisMonomial_zero]
      exact (A.mem_commutant_generatedSubalgebra_singleton_iff w b).mp hb m) ?_ ν
  intro k ν ih hkν
  have hkm : k ≠ m := fun h ↦ by subst h; simp at hkν
  have hνm : ν m = 0 := by
    have h1 : (Finsupp.single k 1) m + ν m = 0 := hkν
    rwa [Finsupp.single_eq_of_ne hkm.symm, zero_add] at h1
  rw [A.heisMonomial_single_add hw0 hw1 hw2]
  have hcomm := LinearMap.congr_fun
    (A.lie_ncoeff_heisenberg hw0 hw1 hw2 (m : ℕ) (-((k : ℕ) : ℤ))) (A.heisMonomial w ν b)
  have hne : ((m : ℕ) : ℤ) + -((k : ℕ) : ℤ) ≠ 0 := fun h ↦
    hkm (Subtype.ext (by omega : (k : ℕ) = (m : ℕ)))
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_smul, LinearMap.zero_apply, Ring.lie_def,
    LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, ih hνm, map_zero, sub_zero] at hcomm
  exact hcomm

private lemma ncoeff_pos_heisMonomial_single_add [Algebra ℚ R] (A : FormalVertexAxioms R V) {w : V}
    (hw0 : ((A.field w)[[0]]) w = 0) (hw1 : ((A.field w)[[1]]) w = A.vacuum)
    (hw2 : ∀ n : ℤ, 2 ≤ n → ((A.field w)[[n]]) w = 0)
    (m : ℕ+) {b : V} (hb : b ∈ A.commutant (A.generatedSubalgebra {w})) (ν : ℕ+ →₀ ℕ) :
    ((A.field w)[[(m : ℕ)]]) (A.heisMonomial w (Finsupp.single m 1 + ν) b) =
      (((m : ℕ) * (ν m + 1) : ℕ) : R) • A.heisMonomial w ν b := by
  have hrec : ∀ d : ℕ, ∀ ν : ℕ+ →₀ ℕ, ν m = d →
      ((A.field w)[[(m : ℕ)]]) (A.heisMonomial w (Finsupp.single m 1 + ν) b) =
        (((m : ℕ) * (d + 1) : ℕ) : R) • A.heisMonomial w ν b := fun d ↦ by
    induction d with
    | zero =>
      intro ν hν; rw [A.heisMonomial_single_add hw0 hw1 hw2]
      have hcomm := LinearMap.congr_fun
        (A.lie_ncoeff_heisenberg hw0 hw1 hw2 (m : ℕ) (-((m : ℕ) : ℤ))) (A.heisMonomial w ν b)
      rw [add_neg_cancel, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Ring.lie_def,
        LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
        A.ncoeff_pos_heisMonomial_of_eq_zero hw0 hw1 hw2 m hb ν hν,
        map_zero, sub_zero, LinearMap.smul_apply, one_apply_eq_self] at hcomm
      simpa using hcomm
    | succ d ih =>
      intro ν hν; let ν' : ℕ+ →₀ ℕ := ν - Finsupp.single m 1
      have heq : Finsupp.single m 1 + ν' = ν := finsupp_single_add_sub_eq m (by omega)
      rw [A.heisMonomial_single_add hw0 hw1 hw2]
      have hcomm := LinearMap.congr_fun
        (A.lie_ncoeff_heisenberg hw0 hw1 hw2 (m : ℕ) (-((m : ℕ) : ℤ))) (A.heisMonomial w ν b)
      rw [add_neg_cancel, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Ring.lie_def,
        LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, sub_eq_iff_eq_add,
        LinearMap.smul_apply, one_apply_eq_self] at hcomm
      rw [hcomm, ← heq, ih ν' (by simp [ν', hν]), map_smul,
        ← A.heisMonomial_single_add hw0 hw1 hw2, heq, ← add_smul]
      congr 1; push_cast; ring
  exact hrec (ν m) ν rfl

private lemma span_heisMonomial_vacuum_eq [Algebra ℚ R] (A : FormalVertexAxioms R V) {w : V}
    (hw0 : (A.field w)[[0]] = 0) (hw1 : ((A.field w)[[1]]) w = A.vacuum)
    (hw2 : ∀ n : ℤ, 2 ≤ n → ((A.field w)[[n]]) w = 0) :
    Submodule.span R (Set.range fun μ : ℕ+ →₀ ℕ ↦ A.heisMonomial w μ A.vacuum) =
      A.generatedSubalgebra {w} := by
  have hw0w : ((A.field w)[[0]]) w = 0 := by rw [hw0]; rfl
  let M : Submodule R V :=
    Submodule.span R (Set.range fun μ : ℕ+ →₀ ℕ ↦ A.heisMonomial w μ A.vacuum)
  refine le_antisymm (Submodule.span_le.mpr ?_) ((A.generatedSubalgebra_le_iff {w} ?_).mpr ?_)
  · rintro _ ⟨μ, rfl⟩; exact A.heisMonomial_vacuum_mem_generatedSubalgebra hw0w hw1 hw2 μ
  · have hvacC : A.vacuum ∈ A.commutant (A.generatedSubalgebra {w}) :=
      (A.isVertexSubalgebra_commutant _).vacuum_mem
    have hw_closed : ∀ (k : ℤ) {x : V}, x ∈ M → ((A.field w)[[k]]) x ∈ M := by
      intro k x hx
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact M.add_mem ha hb)
        (fun r _ _ ha ↦ by rw [map_smul]; exact M.smul_mem r ha) hx
      rintro _ ⟨ν, rfl⟩
      rcases lt_trichotomy k 0 with hk | rfl | hk
      · let m : ℕ+ := ⟨(-k).toNat, by omega⟩
        rw [show k = -((m : ℕ) : ℤ) by simp only [m, PNat.mk_coe]; omega,
          ← A.heisMonomial_single_add hw0w hw1 hw2]
        exact Submodule.subset_span ⟨Finsupp.single m 1 + ν, rfl⟩
      · rw [hw0, LinearMap.zero_apply]; exact M.zero_mem
      · let m : ℕ+ := ⟨k.toNat, by omega⟩
        rw [show k = ((m : ℕ) : ℤ) by simp only [m, PNat.mk_coe]; omega]
        by_cases hνm : ν m = 0
        · rw [A.ncoeff_pos_heisMonomial_of_eq_zero hw0w hw1 hw2 m hvacC ν hνm]; exact M.zero_mem
        · let ν' : ℕ+ →₀ ℕ := ν - Finsupp.single m 1
          rw [← finsupp_single_add_sub_eq m hνm,
            A.ncoeff_pos_heisMonomial_single_add hw0w hw1 hw2 m hvacC ν']
          exact M.smul_mem _ (Submodule.subset_span ⟨ν', rfl⟩)
    have hmon_closed : ∀ μ : ℕ+ →₀ ℕ, ∀ {x : V}, x ∈ M → ∀ n : ℤ,
        ((A.field (A.heisMonomial w μ A.vacuum))[[n]]) x ∈ M := by
      refine finsupp_ind (P := fun μ ↦ ∀ {x : V}, x ∈ M → ∀ n : ℤ,
        ((A.field (A.heisMonomial w μ A.vacuum))[[n]]) x ∈ M) ?_ ?_
      · intro x hx n; rw [A.heisMonomial_zero, A.ncoeff_field_vacuum]; split_ifs
        · simpa using hx
        · simp
      · intro m ν ih x hx n; rw [A.heisMonomial_single_add hw0w hw1 hw2]
        obtain ⟨K₁, hK₁⟩ :=
          (A.field (A.heisMonomial w ν A.vacuum)).exists_forall_ncoeff_apply_eq_zero x
        obtain ⟨K₂, hK₂⟩ := (A.field w).exists_forall_ncoeff_apply_eq_zero x
        rw [A.borcherds_iterate_eq_sum w (A.heisMonomial w ν A.vacuum) x (-((m : ℕ) : ℤ)) n
          (M := max (K₁ + n.natAbs) K₂) (fun i hi ↦ hK₁ _ (by omega)) (fun i hi ↦ hK₂ _ (by omega))]
        refine Submodule.sum_mem M fun i _ ↦ ?_
        rw [← Int.cast_smul_eq_zsmul R, ← Int.cast_smul_eq_zsmul R, ← Int.cast_smul_eq_zsmul R]
        exact M.smul_mem _ (M.smul_mem _ (M.sub_mem (hw_closed _ (ih hx _))
          (M.smul_mem _ (ih (hw_closed _ hx) _))))
    rw [isVertexSubalgebra_iff]
    refine ⟨Submodule.subset_span ⟨0, A.heisMonomial_zero w A.vacuum⟩, fun a ha b hb n ↦ ?_⟩
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ h1 h2 ↦ by simp only [map_add]; exact M.add_mem h1 h2)
      (fun r _ _ h1 ↦ by simp only [map_smul]; exact M.smul_mem r h1) ha
    rintro _ ⟨μ, rfl⟩; exact hmon_closed μ hb n
  · intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx
    refine Submodule.subset_span ⟨Finsupp.single 1 1, ?_⟩
    change A.heisMonomial x (Finsupp.single 1 1) A.vacuum = x
    rw [show Finsupp.single (1 : ℕ+) 1 = Finsupp.single 1 1 + 0 from (add_zero _).symm,
      A.heisMonomial_single_add hw0w hw1 hw2, A.heisMonomial_zero]
    exact A.ncoeff_neg_one_field_apply_vacuum x

end HeisMonomialGeneral

section UnitaryHeisenberg

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- **Exact Heisenberg inner-product orthogonality**: for `b, b' ∈ A.commutant ⟨w⟩`,
`B (heisMonomial w μ b) (heisMonomial w ν b')` vanishes for `μ ≠ ν` and equals
`(∏ n ∈ μ.support, n^(μ n) * (μ n)!) * B b b'` for `μ = ν`. -/
theorem heisMonomial_inner (A : FormalVertexAxioms ℂ V) {ω w : V}
    {weight : ℤ → Submodule ℂ V} {φ : A.AntiLinearInvolution ω} {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
    (hU : A.IsUnitary ω weight φ B) (hw_wt : w ∈ weight 1) (hwL1 : A.virasoroMode ω 1 w = 0)
    (hw0 : ((A.field w)[[0]]) w = 0) (hw1 : ((A.field w)[[1]]) w = A.vacuum)
    (hw2 : ∀ n : ℤ, 2 ≤ n → ((A.field w)[[n]]) w = 0) (hφw : φ w = -w)
    {b b' : V} (hb : b ∈ A.commutant (A.generatedSubalgebra {w}))
    (hb' : b' ∈ A.commutant (A.generatedSubalgebra {w})) (μ ν : ℕ+ →₀ ℕ) :
    B (A.heisMonomial w μ b) (A.heisMonomial w ν b') =
      if μ = ν then
        (∏ n ∈ μ.support, ((n : ℕ) : ℂ) ^ (μ n) * ((μ n).factorial : ℂ)) * B b b'
      else 0 := by
  have hadj (n : ℤ) (u v : V) : B (((A.field w)[[-n]]) u) v = B u (((A.field w)[[n]]) v) := by
    have h := hU.weight_one_primary_adjoint hw_wt hwL1 n u v
    rwa [hφw, map_neg, map_neg, Pi.neg_apply, LinearMap.neg_apply, map_neg, neg_neg] at h
  revert ν
  refine finsupp_ind (P := fun μ ↦ ∀ ν : ℕ+ →₀ ℕ,
      B (A.heisMonomial w μ b) (A.heisMonomial w ν b') =
        if μ = ν then (∏ n ∈ μ.support, ((n : ℕ) : ℂ) ^ (μ n) * ((μ n).factorial : ℂ)) * B b b'
        else 0) ?_ ?_ μ
  · intro ν; by_cases hν : ν = 0; · subst hν; simp
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hν, A.heisMonomial_zero]
    obtain ⟨m, hm⟩ := Finsupp.support_nonempty_iff.mpr hν
    rw [← finsupp_single_add_sub_eq m (Finsupp.mem_support_iff.mp hm),
      A.heisMonomial_single_add hw0 hw1 hw2,
      ← hadj (-((m : ℕ) : ℤ)) b (A.heisMonomial w (ν - Finsupp.single m 1) b'), neg_neg,
      (A.mem_commutant_generatedSubalgebra_singleton_iff w b).mp hb m, map_zero,
      LinearMap.zero_apply]
  · intro m μ' ih ν
    rw [A.heisMonomial_single_add hw0 hw1 hw2, hadj (m : ℕ)]
    by_cases hνm : ν m = 0
    · have hne : Finsupp.single m 1 + μ' ≠ ν := fun h ↦ by
        have hm0 := DFunLike.congr_fun h m; simp [hνm] at hm0
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne,
        A.ncoeff_pos_heisMonomial_of_eq_zero hw0 hw1 hw2 m hb' ν hνm, map_zero]
    · let ν' : ℕ+ →₀ ℕ := ν - Finsupp.single m 1
      rw [← finsupp_single_add_sub_eq m hνm,
        A.ncoeff_pos_heisMonomial_single_add hw0 hw1 hw2 m hb' ν', map_smulₛₗ,
        smul_eq_mul, map_natCast, ih ν']
      by_cases hμν : μ' = ν'
      · subst hμν
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
          ← mul_assoc]; congr 1
        have hprod_eq : ∀ s : Finset ℕ+, m ∉ s →
            ∏ n ∈ s, ((n : ℕ) : ℂ) ^ ((Finsupp.single m 1 + ν' : ℕ+ →₀ ℕ) n) *
                ((((Finsupp.single m 1 + ν' : ℕ+ →₀ ℕ) n)).factorial : ℂ) =
              ∏ n ∈ s, ((n : ℕ) : ℂ) ^ ν' n * ((ν' n).factorial : ℂ) := fun s hs ↦
          prod_congr rfl fun n hn ↦ by
            have hnm : n ≠ m := fun h ↦ hs (h ▸ hn)
            rw [add_apply, Finsupp.single_eq_of_ne hnm, zero_add]
        have hsupp : (Finsupp.single m 1 + ν').support = insert m ν'.support := by
          ext n; simp only [Finsupp.mem_support_iff, add_apply, Finsupp.single_apply,
            mem_insert]
          by_cases hnm : m = n; · subst hnm; simp
          · simp [Ne.symm hnm]
        rw [hsupp]
        by_cases hm : m ∈ ν'.support
        · rw [insert_eq_of_mem hm, ← mul_prod_erase _ _ hm, ← mul_prod_erase _ _ hm,
            hprod_eq _ (notMem_erase m _), add_apply, Finsupp.single_eq_same,
            add_comm 1 (ν' m), pow_succ, Nat.factorial_succ]; push_cast; ring
        · rw [prod_insert hm, hprod_eq _ hm, add_apply, Finsupp.single_eq_same,
            Finsupp.notMem_support_iff.mp hm, add_zero, pow_one, Nat.factorial_one, Nat.cast_one,
            mul_one]; simp
      · have hne : Finsupp.single m 1 + μ' ≠ Finsupp.single m 1 + ν' :=
          fun h ↦ hμν (add_left_cancel h)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hμν,
          ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]

private lemma exists_add_orthogonal {E : Type*} [AddCommGroup E] [Module ℂ E] [Module.Finite ℂ E]
    (B : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ) (hB : ∀ x : E, x ≠ 0 → B x x ≠ 0) (U : Submodule ℂ E) (x : E) :
    ∃ u ∈ U, ∃ v : E, x = u + v ∧ ∀ y ∈ U, B v y = 0 := by
  have hrec : ∀ n : ℕ, ∀ U : Submodule ℂ E, Module.finrank ℂ U = n →
      ∀ x : E, ∃ u ∈ U, ∃ v : E, x = u + v ∧ ∀ y ∈ U, B v y = 0 := fun n ↦ by
    induction n with
    | zero =>
      intro U hU x; have hbot : U = ⊥ := Submodule.finrank_eq_zero.mp hU
      refine ⟨0, U.zero_mem, x, (zero_add x).symm, fun y hy ↦ ?_⟩
      rw [hbot, Submodule.mem_bot] at hy; simp [hy]
    | succ n ih =>
      intro U hU x; have hne : U ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hU; omega
      obtain ⟨e, heU, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      have hBee : B e e ≠ 0 := hB e he0
      let U' : Submodule ℂ E :=
        { carrier := { y : E | y ∈ U ∧ B y e = 0 }
          zero_mem' := ⟨U.zero_mem, by simp⟩
          add_mem' := fun {a b} ha hb ↦ ⟨U.add_mem ha.1 hb.1, by simp [ha.2, hb.2]⟩
          smul_mem' := fun r {a} ha ↦ ⟨U.smul_mem r ha.1, by simp [ha.2]⟩ }
      have hproj : ∀ y ∈ U, y - (B y e / B e e) • e ∈ U' := fun y hy ↦
        ⟨U.sub_mem hy (U.smul_mem _ heU), by
          rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
            div_mul_cancel₀ _ hBee, sub_self]⟩
      have hfr_lt : Module.finrank ℂ U' < n + 1 := by
        rw [← hU]; exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (fun _ hy ↦ hy.1)
          fun h ↦ hBee (by have : e ∈ U' := h.symm ▸ heU; exact this.2))
      have hfr_eq : Module.finrank ℂ U' = n := by
        have hle := Submodule.finrank_mono (show U ≤ U' ⊔ Submodule.span ℂ {e} from fun y hy ↦ by
          rw [show y = (y - (B y e / B e e) • e) + (B y e / B e e) • e by abel]
          exact Submodule.add_mem_sup (hproj y hy)
            (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
        have hsup := Submodule.finrank_sup_add_finrank_inf_eq U' (Submodule.span ℂ {e})
        have hspan : Module.finrank ℂ (Submodule.span ℂ ({e} : Set E)) ≤ 1 :=
          finrank_span_le_card ({e} : Set E)
        omega
      let c : ℂ := B x e / B e e
      obtain ⟨u', hu', v, hv_eq, hv_orth⟩ := ih U' hfr_eq (x - c • e)
      have hve : B v e = 0 := by
        rw [show v = (x - c • e) - u' from eq_sub_of_add_eq' hv_eq.symm, map_sub,
          LinearMap.sub_apply, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
          smul_eq_mul, div_mul_cancel₀ _ hBee, sub_self, hu'.2, sub_zero]
      refine ⟨c • e + u', U.add_mem (U.smul_mem c heU) hu'.1, v,
        by rw [add_assoc, ← hv_eq, add_sub_cancel], fun y hy ↦ ?_⟩
      rw [show y = (B y e / B e e) • e + (y - (B y e / B e e) • e) by abel, map_add, map_smulₛₗ,
        hve, hv_orth _ (hproj y hy), smul_zero, add_zero]
  exact hrec (Module.finrank ℂ U) U rfl x

private def heisenbergCommutantMap (A : FormalVertexAxioms ℂ V) (w : V) :
    (A.generatedSubalgebra {w}) ⊗[ℂ] (A.commutant (A.generatedSubalgebra {w})) →ₗ[ℂ] V :=
  TensorProduct.lift (LinearMap.mk₂ ℂ
    (fun (α : A.generatedSubalgebra {w}) (b : A.commutant (A.generatedSubalgebra {w})) ↦
      ((A.field α.val)[[-1]]) b.val)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp))

/-- **Unitary Heisenberg--Commutant Tensor Decomposition**: `α ⊗ₜ b ↦ α_{(-1)} b` is a `ℂ`-linear
equivalence `⟨w⟩ ⊗[ℂ] Com(⟨w⟩, V) ≃ₗ[ℂ] V`. -/
def heisenbergCommutantEquiv (A : FormalVertexAxioms ℂ V) {ω w : V} {c : ℂ}
    {weight : ℤ → Submodule ℂ V} {φ : A.AntiLinearInvolution ω} {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
    (hω : A.IsConformalVector ω c) (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
    (hU : A.IsUnitary ω weight φ B) (hvac : A.vacuum ≠ 0)
    (hw_wt : w ∈ weight 1) (hwL1 : A.virasoroMode ω 1 w = 0)
    (hw0 : (A.field w)[[0]] = 0) (hw1 : ((A.field w)[[1]]) w = A.vacuum)
    (hw2 : ∀ n : ℤ, 2 ≤ n → ((A.field w)[[n]]) w = 0) (hφw : φ w = -w) :
    (A.generatedSubalgebra {w}) ⊗[ℂ] (A.commutant (A.generatedSubalgebra {w})) ≃ₗ[ℂ] V :=
  LinearEquiv.ofBijective (heisenbergCommutantMap A w) <| by
    have hw0w : ((A.field w)[[0]]) w = 0 := by rw [hw0]; rfl
    let H := A.generatedSubalgebra {w}; let C := A.commutant H; let f := heisenbergCommutantMap A w
    have hvacC : A.vacuum ∈ C := (A.isVertexSubalgebra_commutant H).vacuum_mem
    have hprod_ne : ∀ μ : ℕ+ →₀ ℕ,
        (∏ n ∈ μ.support, ((n : ℕ) : ℂ) ^ (μ n) * ((μ n).factorial : ℂ)) ≠ 0 := fun μ ↦
      prod_ne_zero_iff.mpr fun n _ ↦ mul_ne_zero
        (pow_ne_zero _ (Nat.cast_ne_zero.mpr n.ne_zero))
        (Nat.cast_ne_zero.mpr (μ n).factorial_ne_zero)
    let genVec : (ℕ+ →₀ ℕ) → H := fun μ ↦
      ⟨A.heisMonomial w μ A.vacuum, A.heisMonomial_vacuum_mem_generatedSubalgebra hw0w hw1 hw2 μ⟩
    have hli : LinearIndependent ℂ genVec := by
      rw [linearIndependent_iff']; intro s g hsum ν hν
      have h0 : ∑ μ ∈ s, g μ • A.heisMonomial w μ A.vacuum = 0 := by
        simpa [genVec] using congrArg Subtype.val hsum
      have hB : B (∑ μ ∈ s, g μ • A.heisMonomial w μ A.vacuum)
          (A.heisMonomial w ν A.vacuum) = 0 := by rw [h0, map_zero, LinearMap.zero_apply]
      rw [map_sum, LinearMap.sum_apply, sum_eq_single ν (fun μ _ hμν ↦ by
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul,
            A.heisMonomial_inner hU hw_wt hwL1 hw0w hw1 hw2 hφw hvacC hvacC μ ν,
            ite_eq_right_iff.mpr fun h ↦ absurd h hμν, mul_zero])
        (fun h ↦ absurd hν h), map_smul, LinearMap.smul_apply, smul_eq_mul,
        A.heisMonomial_inner hU hw_wt hwL1 hw0w hw1 hw2 hφw hvacC hvacC ν ν,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hB
      exact (mul_eq_zero.mp hB).resolve_right
        (mul_ne_zero (hprod_ne ν) (hU.self_eq_zero_iff.not.mpr hvac))
    have hspan : Submodule.span ℂ (Set.range genVec) = ⊤ := by
      rw [eq_top_iff]; intro α _
      have hα : α.val ∈ Submodule.span ℂ
          (Set.range fun μ : ℕ+ →₀ ℕ ↦ A.heisMonomial w μ A.vacuum) := by
        rw [A.span_heisMonomial_vacuum_eq hw0 hw1 hw2]; exact α.property
      have hmap : (Submodule.span ℂ (Set.range genVec)).map H.subtype =
          Submodule.span ℂ (Set.range fun μ : ℕ+ →₀ ℕ ↦ A.heisMonomial w μ A.vacuum) := by
        rw [Submodule.map_span, ← Set.range_comp]; rfl
      rw [← hmap, Submodule.mem_map] at hα; obtain ⟨β, hβ, hβα⟩ := hα
      exact (Subtype.ext hβα) ▸ hβ
    let bH : Module.Basis (ℕ+ →₀ ℕ) ℂ H := Module.Basis.mk hli hspan.ge
    have hbH_apply : ∀ μ, bH μ = genVec μ := fun μ ↦ Module.Basis.mk_apply hli hspan.ge μ
    refine ⟨?_, ?_⟩
    · let coord : (ℕ+ →₀ ℕ) → (H ⊗[ℂ] C) →ₗ[ℂ] C := fun μ ↦
        TensorProduct.lift (LinearMap.mk₂ ℂ (fun α b ↦ (bH.repr α μ) • b)
          (fun _ _ _ ↦ by rw [map_add, add_apply, add_smul])
          (fun _ _ _ ↦ by rw [map_smul, smul_apply, smul_eq_mul, mul_smul])
          (fun _ _ _ ↦ by rw [smul_add]) (fun _ _ _ ↦ by rw [smul_comm]))
      have hexpand : ∀ t : H ⊗[ℂ] C, ∃ s : Finset (ℕ+ →₀ ℕ),
          (∀ μ, μ ∉ s → coord μ t = 0) ∧ t = ∑ μ ∈ s, (bH μ) ⊗ₜ[ℂ] (coord μ t) := fun t ↦
        TensorProduct.inductionOn t
          (fun α b ↦ ⟨(bH.repr α).support,
            fun μ hμ ↦ by
              change (bH.repr α μ) • b = 0; rw [Finsupp.notMem_support_iff.mp hμ, zero_smul],
            by have hα_eq : α = ∑ μ ∈ (bH.repr α).support, (bH.repr α μ) • bH μ := by
                 simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
                   (bH.linearCombination_repr α).symm
               calc α ⊗ₜ[ℂ] b = (∑ μ ∈ (bH.repr α).support, (bH.repr α μ) • bH μ) ⊗ₜ[ℂ] b := by
                      rw [← hα_eq]
                  _ = ∑ μ ∈ (bH.repr α).support, (bH μ) ⊗ₜ[ℂ] ((bH.repr α μ) • b) := by
                      rw [TensorProduct.sum_tmul]
                      exact sum_congr rfl fun μ _ ↦ TensorProduct.smul_tmul _ _ _
                  _ = ∑ μ ∈ (bH.repr α).support, (bH μ) ⊗ₜ[ℂ] (coord μ (α ⊗ₜ[ℂ] b)) := rfl⟩)
          (fun x y ⟨sx, hxz, hxe⟩ ⟨sy, hyz, hye⟩ ↦ ⟨sx ∪ sy, fun μ hμ ↦ by
              rw [mem_union, not_or] at hμ; rw [map_add, hxz μ hμ.1, hyz μ hμ.2, add_zero],
            by conv_lhs => rw [hxe, hye]
               have hsx : ∑ μ ∈ sx, (bH μ) ⊗ₜ[ℂ] (coord μ x) =
                   ∑ μ ∈ sx ∪ sy, (bH μ) ⊗ₜ[ℂ] (coord μ x) :=
                 sum_subset subset_union_left fun μ _ hμ ↦ by
                   rw [hxz μ hμ, TensorProduct.tmul_zero]
               have hsy : ∑ μ ∈ sy, (bH μ) ⊗ₜ[ℂ] (coord μ y) =
                   ∑ μ ∈ sx ∪ sy, (bH μ) ⊗ₜ[ℂ] (coord μ y) :=
                 sum_subset subset_union_right fun μ _ hμ ↦ by
                   rw [hyz μ hμ, TensorProduct.tmul_zero]
               rw [hsx, hsy, ← sum_add_distrib]
               exact sum_congr rfl fun μ _ ↦ by rw [map_add, TensorProduct.tmul_add]⟩)
      rw [injective_iff_map_eq_zero]; intro t ht; obtain ⟨s, _, hteq⟩ := hexpand t
      have hft : ∑ μ ∈ s, A.heisMonomial w μ (coord μ t).val = 0 := by
        have hft' : f (∑ μ ∈ s, (bH μ) ⊗ₜ[ℂ] (coord μ t)) = 0 := hteq ▸ ht
        rw [map_sum] at hft'; rw [← hft']; refine sum_congr rfl fun μ _ ↦ ?_
        change A.heisMonomial w μ (coord μ t).val = ((A.field (bH μ).val)[[-1]]) (coord μ t).val
        rw [hbH_apply]
        exact (A.ncoeff_neg_one_heisMonomial_vacuum hw0w hw1 hw2 μ (coord μ t).property).symm
      have hzero : ∀ ν ∈ s, coord ν t = 0 := fun ν hν ↦ by
        have hB : B (∑ μ ∈ s, A.heisMonomial w μ (coord μ t).val)
            (A.heisMonomial w ν (coord ν t).val) = 0 := by rw [hft, map_zero, LinearMap.zero_apply]
        rw [map_sum, LinearMap.sum_apply, sum_eq_single ν (fun μ _ hμν ↦ by
            rw [A.heisMonomial_inner hU hw_wt hwL1 hw0w hw1 hw2 hφw (coord μ t).property
                (coord ν t).property,
              ite_eq_right_iff.mpr fun h ↦ absurd h hμν]) (fun h ↦ absurd hν h),
          A.heisMonomial_inner hU hw_wt hwL1 hw0w hw1 hw2 hφw (coord ν t).property
              (coord ν t).property,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hB
        exact Subtype.ext (hU.self_eq_zero_iff.mp ((mul_eq_zero.mp hB).resolve_left (hprod_ne ν)))
      rw [hteq]; exact sum_eq_zero fun ν hν ↦ by rw [hzero ν hν, TensorProduct.tmul_zero]
    · rw [← LinearMap.range_eq_top, eq_top_iff, ← hgr.isInternal.submodule_iSup_eq_top]
      refine iSup_le fun k ↦ ?_
      rcases lt_or_ge k 0 with hk | hk; · rw [hU.weight_eq_bot_of_neg hω hgr hk]; exact bot_le
      have hR_closed : ∀ (m : ℤ) {z : V}, z ∈ LinearMap.range f →
          ((A.field w)[[m]]) z ∈ LinearMap.range f := by
        rintro m _ ⟨t, rfl⟩
        refine TensorProduct.inductionOn t (fun α b ↦ ?_)
          (fun x y hx hy ↦ by rw [map_add, map_add]; exact (LinearMap.range f).add_mem hx hy)
        refine ⟨⟨((A.field w)[[m]]) α.val, (A.isVertexSubalgebra_generatedSubalgebra {w}).ncoeff_mem
          (A.subset_generatedSubalgebra {w} (Set.mem_singleton w)) α.property m⟩ ⊗ₜ[ℂ] b, ?_⟩
        exact (A.ncoeff_ncoeff_neg_one_of_mem_commutant
          (A.isVertexSubalgebra_generatedSubalgebra {w})
          (A.subset_generatedSubalgebra {w} (Set.mem_singleton w)) α.property b.property m).symm
      have hind : ∀ n : ℕ, weight (n : ℤ) ≤ LinearMap.range f := fun n ↦ by
        induction n using Nat.strong_induction_on with
        | ind n ih =>
          intro x hx
          have : Module.Finite ℂ (weight (n : ℤ)) := hgr.finiteDim (n : ℤ)
          let Bw : (weight (n : ℤ)) →ₗ[ℂ] (weight (n : ℤ)) →ₗ⋆[ℂ] ℂ :=
            { toFun := fun u ↦ (B u.val).comp (weight (n : ℤ)).subtype
              map_add' := fun _ _ ↦ by ext; simp
              map_smul' := fun _ _ ↦ by ext; simp }
          obtain ⟨u, huU, v, hxv, hv_orth⟩ := exists_add_orthogonal Bw
            (fun u hu ↦ hU.self_eq_zero_iff.not.mpr fun h0 ↦ hu (Subtype.ext h0))
            ((LinearMap.range f).comap (weight (n : ℤ)).subtype) ⟨x, hx⟩
          have hvC : v.val ∈ C := by
            rw [A.mem_commutant_generatedSubalgebra_singleton_iff]; intro r
            rcases r with _ | r; · rw [Nat.cast_zero, hw0, LinearMap.zero_apply]
            have hwr_wt : ((A.field w)[[(r + 1 : ℕ)]]) v.val ∈ weight ((n : ℤ) - (r + 1 : ℕ)) := by
              have hm := hgr.ncoeff_mem (r + 1 : ℕ) hw_wt v.property
              rwa [show (1 : ℤ) + (n : ℤ) - ((r + 1 : ℕ) : ℤ) - 1 =
                (n : ℤ) - ((r + 1 : ℕ) : ℤ) by omega] at hm
            have hwr_mem : ((A.field w)[[(r + 1 : ℕ)]]) v.val ∈ LinearMap.range f := by
              rcases lt_or_ge ((n : ℤ) - ((r + 1 : ℕ) : ℤ)) 0 with hlt | hge
              · rw [hU.weight_eq_bot_of_neg hω hgr hlt, Submodule.mem_bot] at hwr_wt
                rw [hwr_wt]; exact (LinearMap.range f).zero_mem
              · let d : ℕ := ((n : ℤ) - ((r + 1 : ℕ) : ℤ)).toNat
                have hd : (d : ℤ) = (n : ℤ) - ((r + 1 : ℕ) : ℤ) := Int.toNat_of_nonneg hge
                exact ih d (by omega) (hd.symm ▸ hwr_wt)
            let y : V := ((A.field w)[[-((r + 1 : ℕ) : ℤ)]]) (((A.field w)[[(r + 1 : ℕ)]]) v.val)
            have hy_wt : y ∈ weight (n : ℤ) := by
              have hm := hgr.ncoeff_mem (-((r + 1 : ℕ) : ℤ)) hw_wt hwr_wt
              rwa [show (1 : ℤ) + ((n : ℤ) - ((r + 1 : ℕ) : ℤ)) -
                (-((r + 1 : ℕ) : ℤ)) - 1 = (n : ℤ) by omega] at hm
            have hBy : B v.val y = 0 := hv_orth ⟨y, hy_wt⟩ (hR_closed _ hwr_mem)
            have hadj := hU.weight_one_primary_adjoint hw_wt hwL1
              (-((r + 1 : ℕ) : ℤ)) v.val (((A.field w)[[(r + 1 : ℕ)]]) v.val)
            rw [neg_neg, hφw, map_neg, map_neg, Pi.neg_apply, LinearMap.neg_apply, map_neg,
              neg_neg] at hadj
            rw [← hadj] at hBy; exact hU.self_eq_zero_iff.mp hBy
          have hv_mem : v.val ∈ LinearMap.range f :=
            ⟨⟨A.vacuum, (A.isVertexSubalgebra_generatedSubalgebra {w}).vacuum_mem⟩ ⊗ₜ[ℂ]
              ⟨v.val, hvC⟩, by simp [f, heisenbergCommutantMap]⟩
          rw [show x = u.val + v.val from congrArg Subtype.val hxv]
          exact (LinearMap.range f).add_mem huU hv_mem
      lift k to ℕ using hk; exact hind k

@[simp, grind =] theorem heisenbergCommutantEquiv_tmul (A : FormalVertexAxioms ℂ V) {ω w : V}
    {c : ℂ} {weight : ℤ → Submodule ℂ V} {φ : A.AntiLinearInvolution ω} {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
    (hω : A.IsConformalVector ω c) (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
    (hU : A.IsUnitary ω weight φ B) (hvac : A.vacuum ≠ 0)
    (hw_wt : w ∈ weight 1) (hwL1 : A.virasoroMode ω 1 w = 0)
    (hw0 : (A.field w)[[0]] = 0) (hw1 : ((A.field w)[[1]]) w = A.vacuum)
    (hw2 : ∀ n : ℤ, 2 ≤ n → ((A.field w)[[n]]) w = 0) (hφw : φ w = -w)
    (α : A.generatedSubalgebra {w}) (b : A.commutant (A.generatedSubalgebra {w})) :
    A.heisenbergCommutantEquiv hω hgr hU hvac hw_wt hwL1 hw0 hw1 hw2 hφw (α ⊗ₜ[ℂ] b) =
      ((A.field α.val)[[-1]]) b.val := by rfl

/-- **Full tensor-product mode compatibility** of `heisenbergCommutantEquiv` on pure tensors. -/
theorem heisenbergCommutantEquiv_ncoeff_tmul (A : FormalVertexAxioms ℂ V) {ω w : V} {c : ℂ}
    {weight : ℤ → Submodule ℂ V} {φ : A.AntiLinearInvolution ω} {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
    (hω : A.IsConformalVector ω c) (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
    (hU : A.IsUnitary ω weight φ B) (hvac : A.vacuum ≠ 0)
    (hw_wt : w ∈ weight 1) (hwL1 : A.virasoroMode ω 1 w = 0)
    (hw0 : (A.field w)[[0]] = 0) (hw1 : ((A.field w)[[1]]) w = A.vacuum)
    (hw2 : ∀ n : ℤ, 2 ≤ n → ((A.field w)[[n]]) w = 0) (hφw : φ w = -w)
    (α β : A.generatedSubalgebra {w}) (b b' : A.commutant (A.generatedSubalgebra {w})) (m : ℤ) :
    ((A.field (A.heisenbergCommutantEquiv hω hgr hU hvac hw_wt hwL1 hw0 hw1 hw2 hφw
          (α ⊗ₜ[ℂ] b)))[[m]])
        (A.heisenbergCommutantEquiv hω hgr hU hvac hw_wt hwL1 hw0 hw1 hw2 hφw (β ⊗ₜ[ℂ] b')) =
      ∑ᶠ k : ℤ, A.heisenbergCommutantEquiv hω hgr hU hvac hw_wt hwL1 hw0 hw1 hw2 hφw
        (⟨((A.field α.val)[[k]]) β.val,
            (A.isVertexSubalgebra_generatedSubalgebra {w}).ncoeff_mem α.property β.property k⟩ ⊗ₜ[ℂ]
          ⟨((A.field b.val)[[m - k - 1]]) b'.val,
            (A.isVertexSubalgebra_commutant _).ncoeff_mem b.property b'.property (m - k - 1)⟩) := by
  let hH := A.isVertexSubalgebra_generatedSubalgebra {w}
  let hC := A.isVertexSubalgebra_commutant (A.generatedSubalgebra {w})
  simp only [heisenbergCommutantEquiv_tmul]
  obtain ⟨K₁, hK₁⟩ :=
      (A.field b.val).exists_forall_ncoeff_apply_eq_zero (((A.field β.val)[[-1]]) b'.val)
  obtain ⟨K₂, hK₂⟩ :=
      (A.field α.val).exists_forall_ncoeff_apply_eq_zero (((A.field β.val)[[-1]]) b'.val)
  obtain ⟨K₃, hK₃⟩ := (A.field b.val).exists_forall_ncoeff_apply_eq_zero b'.val
  obtain ⟨K₄, hK₄⟩ := (A.field α.val).exists_forall_ncoeff_apply_eq_zero β.val
  let K : ℕ := max (max (K₁ + m.natAbs) K₂) (max (K₃ + m.natAbs) K₄)
  rw [A.borcherds_iterate_eq_sum α.val b.val (((A.field β.val)[[-1]]) b'.val) (-1) m (M := K)
    (fun i hi ↦ hK₁ _ (by omega)) (fun i hi ↦ hK₂ _ (by omega))]
  have hterm (i : ℕ) : (-1 : ℤ) ^ i • Ring.choose (-1 : ℤ) i •
      (((A.field α.val)[[-1 - i]]) (((A.field b.val)[[m + i]]) (((A.field β.val)[[-1]]) b'.val)) -
        ((-1 : ℤ).negOnePow : ℤ) •
          ((A.field b.val)[[m +
              -1 - i]]) (((A.field α.val)[[(i : ℤ)]]) (((A.field β.val)[[-1]]) b'.val))) =
      ((A.field (((A.field α.val)[[-1 - i]]) β.val))[[-1]]) (((A.field b.val)[[m + i]]) b'.val) +
        ((A.field (((A.field α.val)[[(i : ℤ)]]) β.val))[[-1]]) (((A.field b.val)[[m - 1 -
            i]]) b'.val) := by
    have hch : (-1 : ℤ) ^ i * Ring.choose (-1 : ℤ) i = 1 := by
      rw [Ring.choose_neg, Units.smul_def, zsmul_eq_mul, Int.coe_negOnePow_natCast,
        show (1 : ℤ) + i - 1 = (i : ℕ) by omega, Ring.choose_natCast, Nat.choose_self,
        Nat.cast_one, mul_one]
      simp [← pow_add, ← two_mul, (even_two_mul i).neg_one_pow]
    rw [smul_smul, hch, one_smul, Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg,
      Units.val_one, neg_one_smul, sub_neg_eq_add,
      A.ncoeff_commutant_ncoeff_neg_one β.property b.property (m + i),
      A.ncoeff_ncoeff_neg_one_of_mem_commutant hH α.property β.property
          (hC.ncoeff_mem b.property b'.property (m + i)) (-1 - i),
      A.ncoeff_ncoeff_neg_one_of_mem_commutant hH α.property β.property b'.property (i : ℤ),
      A.ncoeff_commutant_ncoeff_neg_one (hH.ncoeff_mem α.property β.property (i : ℤ)) b.property
          (m + -1 - i),
      show m + (-1 : ℤ) - i = m - 1 - i by omega]
  rw [sum_congr rfl (fun i _ ↦ hterm i), sum_add_distrib]; symm
  let F : ℤ → V := fun k ↦
    ((A.field (((A.field α.val)[[k]]) β.val))[[-1]]) (((A.field b.val)[[m - k - 1]]) b'.val)
  have hsupp : Function.support F ⊆ (Finset.Ico (-(K : ℤ)) (K : ℤ) : Set ℤ) := by
    intro k hk; rw [mem_coe, Finset.mem_Ico]; by_contra! h; apply hk; dsimp only [F]
    by_cases hkl : k < -(K : ℤ)
    · rw [hK₃ (m - k - 1) (by omega), map_zero]
    · rw [hK₄ k (by omega), map_zero, map_zero, Pi.zero_apply, LinearMap.zero_apply]
  rw [finsum_eq_sum_of_support_subset F hsupp]
  have hsplit : Finset.Ico (-(K : ℤ)) (K : ℤ) =
      (range K).image (fun i : ℕ ↦ -(i : ℤ) - 1) ∪ (range K).image (fun i : ℕ ↦ (i : ℤ)) := by
    ext k; simp only [Finset.mem_Ico, mem_union, mem_image, mem_range]; constructor
    · intro ⟨h1, h2⟩; rcases lt_or_ge k 0 with hk | hk
      · left; exact ⟨(-k - 1).toNat, by omega, by omega⟩
      · right; exact ⟨k.toNat, by omega, by omega⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) <;> omega
  have hdisj : Disjoint ((range K).image (fun i : ℕ ↦ -(i : ℤ) - 1))
      ((range K).image (fun i : ℕ ↦ (i : ℤ))) := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, hj⟩ := mem_image.mp h2; omega
  rw [hsplit, sum_union hdisj,
    sum_image (fun _ _ _ _ h ↦ by omega), sum_image (fun _ _ _ _ h ↦ by omega)]
  congr 1
  · exact sum_congr rfl fun i _ ↦ by
      dsimp only [F]
      rw [show -(i : ℤ) - 1 = -1 - (i : ℤ) by omega, show m - (-1 - (i : ℤ)) - 1 = m + i by omega]
  · exact sum_congr rfl fun i _ ↦ by
      dsimp only [F]; rw [show m - (i : ℤ) - 1 = m - 1 - (i : ℤ) by omega]

end UnitaryHeisenberg

end HeisenbergDecomposition

end TauCeti.FormalVertexAxioms
