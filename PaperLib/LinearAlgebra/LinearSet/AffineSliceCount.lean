module

public import PaperLib.FieldTheory.FiniteDirection.Defs
public import PaperLib.LinearAlgebra.LinearSet.Basic
public import PaperLib.LinearAlgebra.LinearSet.BlockingSet
public import Mathlib.Algebra.Field.ZMod

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Affine Coset Counting, Complement Graph Slices, and Bose–Burton Hyperplane Bounds

Let `F` be a finite field of order `q = Nat.card F` and let `V` be a finite-dimensional `F`-vector
space of dimension `n = Module.finrank F V ≥ 2`. Given a point set `S ⊆ V` of cardinality
`S.ncard = q ^ (n - 1)` with projective direction set `D = Projectivization.affineDirectionSet F S`,
this `PaperLib` module establishes the affine-slice counting, graph-parameterization, and
hyperplane direction-bound foundations underlying Storme and Sziklai (2001) and Ball (2008):

1. **Non-determined directions and exact coset intersection `1`**:
   Whenever `D` satisfies the strict Rédei-type direction bound
   `2 * D.ncard < (q + 3) * q ^ (n - 2) + 2 * Projectivization.qSum q (n - 2)`,
   `D` is a proper subset of `ℙ F V` (`∃ P₀, P₀ ∉ D`), and for every `P ∉ D` and `v : V`, the
   affine line coset `{w : V | w - v ∈ P.submodule}` meets `S` in `1` point.
2. **Complement graph parameterization and univariate slice bridge (`sliceFn`)**:
   For any `P₀ = Projectivization.mk F u₀ hu₀ ∉ D` and any complement `W : Submodule F V`
   (`IsCompl (Submodule.span F {u₀}) W`), `S` is the graph `{x | ∃ w : W, (w : V) + g w • u₀ = x}`
   of a unique function `g : W → F` (`g 0 = 0 ↔ 0 ∈ S`). Restricting `g` to any affine line in `W`
   via `sliceFn g w₀ v t = g (w₀ + t • v)` (`v ≠ 0`) embeds `FiniteField.directionSet` injectively
   into `D ∩ {P | P.submodule ≤ Submodule.span F {(v : V), u₀}}`, identifies univariate
   `FiniteField.lineIntersectionCount` with ambient affine-line intersection cardinalities, and
   transfers secant-line multiplicity divisibility to `FiniteField.HasLineMultiplicityDvd`.
3. **Hyperplane coset constancy and Bose–Burton direction lower bound**:
   Any `(n - 1)`-dimensional subspace `H₀ ≤ V` containing at least one direction outside `D` has
   every affine coset `{x : V | x - v ∈ H₀}` meeting `S` in `q ^ (n - 2)` points. For `3 ≤ n`,
   Bose–Burton `2`-blocking on `ℙ F H₀` forces every subset `T ⊆ H₀` of size `q ^ (n - 2)` to
   determine at least `Projectivization.qSum q (n - 2)` projective directions.
4. **Ground producers and hypothesis-sharpness counterexamples**:
   Closed `0`-binder producers on `Fin 3 → ZMod 3` and `Fin 3 → ZMod 5` together with four
   sharpness counterexamples showing necessity of the strict direction inequality, the missing
   hyperplane direction, the slice size `q ^ (n - 2)`, and the ambient size `q ^ (n - 1)`.

## References

* Olga Polverino, Paolo Santonastaso, John Sheekey, Ferdinando Zullo, *Divisible linear rank
  metric codes*, arXiv:2211.08180 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization

namespace LinearAlgebra.LinearSet.AffineSliceCount

/-! ### 1. Non-Determined Directions and Exact Affine-Line Intersection One -/

section NonDeterminedDirections

/-- Over a finite ambient module `V`, every coset `{w : V | w - v ∈ P.submodule}` meets `S` in at
most one point if and only if `P ∉ Projectivization.affineDirectionSet F S`. -/
theorem ncard_inter_coset_le_one_iff_notMem {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Finite V] {S : Set V} {P : ℙ F V} :
    (∀ v : V, (S ∩ {w : V | w - v ∈ P.submodule}).ncard ≤ 1) ↔
      P ∉ Projectivization.affineDirectionSet F S := by
  induction P using Projectivization.ind with | h d hd =>
  constructor
  · intro hall hmem
    rcases hmem with ⟨u₁, hu₁, u₂, hu₂, hne, hmk⟩
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff F (u₁ - u₂) d hne hd).mp hmk
    have hcd : (c : F) • d = u₁ - u₂ := by
      simpa [Units.smul_def] using hc
    have hu₁_mem : u₁ ∈ S ∩ {w : V | w - u₂ ∈ (Projectivization.mk F d hd).submodule} := by
      refine ⟨hu₁, ?_⟩
      rw [Set.mem_ofPred_eq, Projectivization.submodule_mk, Submodule.mem_span_singleton]
      exact ⟨(c : F), hcd⟩
    have hu₂_mem : u₂ ∈ S ∩ {w : V | w - u₂ ∈ (Projectivization.mk F d hd).submodule} := by
      refine ⟨hu₂, ?_⟩
      rw [Set.mem_ofPred_eq, sub_self]
      exact (Projectivization.mk F d hd).submodule.zero_mem
    have hpair : ({u₁, u₂} : Set V) ⊆
        S ∩ {w : V | w - u₂ ∈ (Projectivization.mk F d hd).submodule} := by
      intro x hx
      rcases hx with rfl | rfl
      · exact hu₁_mem
      · exact hu₂_mem
    have hcard2 : ({u₁, u₂} : Set V).ncard = 2 := Set.ncard_pair (sub_ne_zero.mp hne)
    have hle := (Set.ncard_le_ncard hpair (Set.toFinite _)).trans (hall u₂)
    omega
  · intro hnot v
    rw [Set.ncard_le_one_iff_eq]
    rcases Set.eq_empty_or_nonempty
        (S ∩ {w : V | w - v ∈ (Projectivization.mk F d hd).submodule}) with hemp | ⟨x₀, hx₀⟩
    · exact Or.inl hemp
    · refine Or.inr ⟨x₀, Set.eq_singleton_iff_unique_mem.mpr ⟨hx₀, fun x hx ↦ ?_⟩⟩
      by_contra hne
      apply hnot
      rw [Projectivization.mem_affineDirectionSet_iff]
      have hsub : x - x₀ ∈ (Projectivization.mk F d hd).submodule := by
        have h1 : x - v ∈ (Projectivization.mk F d hd).submodule := hx.2
        have h0 : x₀ - v ∈ (Projectivization.mk F d hd).submodule := hx₀.2
        have hdiff := (Projectivization.mk F d hd).submodule.sub_mem h1 h0
        rwa [sub_sub_sub_cancel_right] at hdiff
      rw [Projectivization.submodule_mk, Submodule.mem_span_singleton] at hsub
      obtain ⟨c, hc⟩ := hsub
      have hc0 : c ≠ 0 := by
        intro h0
        apply sub_ne_zero.mpr hne
        rw [← hc, h0, zero_smul]
      exact ⟨x, hx.1, x₀, hx₀.1, sub_ne_zero.mpr hne,
        (Projectivization.mk_eq_mk_iff F (x - x₀) d (sub_ne_zero.mpr hne) hd).mpr
          ⟨Units.mk0 c hc0, by simpa [Units.smul_def] using hc⟩⟩

/-- Under the strict Storme–Sziklai Rédei-type direction bound (`2 ≤ Module.finrank F V`), the
direction set `Projectivization.affineDirectionSet F S` has strictly fewer points than `ℙ F V`. -/
theorem ncard_affineDirectionSet_lt_univ {F V : Type*} [Field F] [Finite F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (hn : 2 ≤ Module.finrank F V) {S : Set V}
    (hD : 2 * (Projectivization.affineDirectionSet F S).ncard <
      (Nat.card F + 3) * Nat.card F ^ (Module.finrank F V - 2) +
        2 * Projectivization.qSum (Nat.card F) (Module.finrank F V - 2)) :
    (Projectivization.affineDirectionSet F S).ncard < (Set.univ : Set (ℙ F V)).ncard := by
  have hq2 : 2 ≤ Nat.card F := Finite.one_lt_card
  rw [Projectivization.ncard_univ_eq_qSum]
  set k := Module.finrank F V - 2
  have hnk : Module.finrank F V = k + 2 := (Nat.sub_add_cancel hn).symm
  rw [hnk, Projectivization.qSum_succ, Projectivization.qSum_succ]
  have hpow : Nat.card F ^ (k + 1) = Nat.card F * Nat.card F ^ k := pow_succ' (Nat.card F) k
  rw [hpow]
  have hcoeff : (Nat.card F + 3) * Nat.card F ^ k ≤
      (2 * Nat.card F + 2) * Nat.card F ^ k := by
    refine Nat.mul_le_mul_right (Nat.card F ^ k) ?_
    omega
  have hsum : 2 * (Projectivization.qSum (Nat.card F) k + Nat.card F ^ k +
      Nat.card F * Nat.card F ^ k) =
      (2 * Nat.card F + 2) * Nat.card F ^ k + 2 * Projectivization.qSum (Nat.card F) k := by
    ring
  omega

/-- Under the strict Storme–Sziklai direction bound (`2 ≤ Module.finrank F V`), there exists at
least one projective direction `P₀ : ℙ F V` not determined by `S`. -/
theorem exists_notMem_affineDirectionSet {F V : Type*} [Field F] [Finite F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (hn : 2 ≤ Module.finrank F V) {S : Set V}
    (hD : 2 * (Projectivization.affineDirectionSet F S).ncard <
      (Nat.card F + 3) * Nat.card F ^ (Module.finrank F V - 2) +
        2 * Projectivization.qSum (Nat.card F) (Module.finrank F V - 2)) :
    ∃ P₀ : ℙ F V, P₀ ∉ Projectivization.affineDirectionSet F S := by
  have hlt := ncard_affineDirectionSet_lt_univ hn hD
  by_contra hall
  push Not at hall
  have heq : Projectivization.affineDirectionSet F S = Set.univ := Set.eq_univ_iff_forall.mpr hall
  rw [heq] at hlt
  exact lt_irrefl _ hlt

/-- **Exact affine-line intersection one (`Part 1` of `storme_sziklai_line_multiplicity`)**: if
`S ⊆ V` has cardinality `Nat.card F ^ (Module.finrank F V - 1)` and `P ∉ affineDirectionSet F S`,
then every affine line coset `{w : V | w - v ∈ P.submodule}` meets `S` in `1` point. -/
theorem ncard_inter_coset_eq_one_of_notMem {F V : Type*} [Field F] [Finite F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {S : Set V}
    (hS : S.ncard = Nat.card F ^ (Module.finrank F V - 1))
    {P : ℙ F V} (hP : P ∉ Projectivization.affineDirectionSet F S) (v : V) :
    (S ∩ {w : V | w - v ∈ P.submodule}).ncard = 1 := by
  classical
  have hfinV : Finite V := Module.finite_of_finite F
  let instFV : Fintype V := Fintype.ofFinite V
  let π : V →ₗ[F] V ⧸ P.submodule := P.submodule.mkQ
  have hfinQ : Finite (V ⧸ P.submodule) := Module.finite_of_finite F
  let instFQ : Fintype (V ⧸ P.submodule) := Fintype.ofFinite (V ⧸ P.submodule)
  have hdimQ : Module.finrank F (V ⧸ P.submodule) = Module.finrank F V - 1 := by
    have hadd := Submodule.finrank_quotient_add_finrank P.submodule
    rw [P.finrank_submodule] at hadd
    omega
  have hcardQ : Fintype.card (V ⧸ P.submodule) = Nat.card F ^ (Module.finrank F V - 1) := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F), hdimQ]
  let Sfin : Finset V := S.toFinset
  let fib : V ⧸ P.submodule → Finset V := fun q ↦ Sfin.filter (fun w ↦ π w = q)
  have hcoset_eq : ∀ u : V,
      ((fib (π u) : Set V)) = S ∩ {w : V | w - u ∈ P.submodule} := by
    intro u
    ext w
    simp only [fib, Sfin, Finset.mem_coe, Finset.mem_filter, Set.mem_toFinset, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    refine and_congr_right fun _ ↦ ?_
    rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  have hfib_le : ∀ q : V ⧸ P.submodule, (fib q).card ≤ 1 := by
    intro q
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective P.submodule q
    change (fib (π u)).card ≤ 1
    rw [← Set.ncard_coe_finset, hcoset_eq u]
    exact (ncard_inter_coset_le_one_iff_notMem.mpr hP) u
  have hsum_eq : ∑ q : V ⧸ P.submodule, (fib q).card = ∑ _q : V ⧸ P.submodule, 1 := by
    have hpart : Sfin.card = ∑ q ∈ Finset.univ, (fib q).card :=
      Finset.card_eq_sum_card_fiberwise (f := π) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
    have hScard : Sfin.card = Nat.card F ^ (Module.finrank F V - 1) := by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset]
      exact hS
    rw [← hpart, hScard, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hcardQ]
  have hall_eq : ∀ q ∈ (Finset.univ : Finset (V ⧸ P.submodule)), (fib q).card = 1 :=
    (Finset.sum_eq_sum_iff_of_le (fun q _ ↦ hfib_le q)).mp hsum_eq
  have hv1 : (fib (π v)).card = 1 := hall_eq (π v) (Finset.mem_univ _)
  rw [← hcoset_eq v, Set.ncard_coe_finset]
  exact hv1

end NonDeterminedDirections

/-! ### 2. Complement Graph Parameterization and Univariate Slice Bridge -/

section ComplementGraphAndSlices

/-- Given `P₀ = Projectivization.mk F u₀ hu₀ ∉ affineDirectionSet F S`, `S.ncard = q ^ (n - 1)`,
and any complement `W` of `Submodule.span F {u₀}`, there exists a unique function `g : W → F`
whose graph `{x : V | ∃ w : W, (w : V) + g w • u₀ = x}` equals `S`. -/
theorem existsUnique_graph_of_notMem_affineDirectionSet {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {S : Set V}
    (hS : S.ncard = Nat.card F ^ (Module.finrank F V - 1)) {u₀ : V} (hu₀ : u₀ ≠ 0)
    (hP₀ : Projectivization.mk F u₀ hu₀ ∉ Projectivization.affineDirectionSet F S)
    {W : Submodule F V} (hW : IsCompl (Submodule.span F {u₀}) W) :
    ∃! g : W → F, S = {x : V | ∃ w : W, (w : V) + g w • u₀ = x} := by
  have hex_t : ∀ w : W, ∃ t : F, (w : V) + t • u₀ ∈ S := by
    intro w
    have h1 := ncard_inter_coset_eq_one_of_notMem hS hP₀ (w : V)
    obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp h1
    have hx_mem : x ∈ S ∩ {y : V | y - (w : V) ∈ (Projectivization.mk F u₀ hu₀).submodule} := by
      rw [hx]
      exact Set.mem_singleton x
    have hspan : x - (w : V) ∈ Submodule.span F {u₀} := by
      have h2 := hx_mem.2
      rwa [Set.mem_ofPred_eq, Projectivization.submodule_mk] at h2
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hspan
    refine ⟨t, ?_⟩
    have hwx : (w : V) + t • u₀ = x := by
      rw [ht, add_sub_cancel]
    rw [hwx]
    exact hx_mem.1
  choose g hg using hex_t
  have huniq_pt : ∀ (w₁ w₂ : W) (t₁ t₂ : F),
      (w₁ : V) + t₁ • u₀ = (w₂ : V) + t₂ • u₀ → w₁ = w₂ ∧ t₁ = t₂ := by
    intro w₁ w₂ t₁ t₂ heq
    have hdiff : (t₁ - t₂) • u₀ = (w₂ : V) - (w₁ : V) := by
      rw [sub_smul]
      exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm ((t₁ • u₀)), heq, add_comm])
    have hmem_span : (t₁ - t₂) • u₀ ∈ Submodule.span F {u₀} :=
      Submodule.mem_span_singleton.mpr ⟨t₁ - t₂, rfl⟩
    have hmem_W : (t₁ - t₂) • u₀ ∈ W := by
      rw [hdiff]
      exact W.sub_mem w₂.property w₁.property
    have hzero : (t₁ - t₂) • u₀ = 0 := Submodule.disjoint_def.mp hW.disjoint _ hmem_span hmem_W
    have ht_eq : t₁ = t₂ :=
      sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right hu₀)
    have hw_eq : w₁ = w₂ := by
      apply Subtype.ext
      have hw0 : (w₂ : V) - (w₁ : V) = 0 := hdiff.symm.trans hzero
      exact (sub_eq_zero.mp hw0).symm
    exact ⟨hw_eq, ht_eq⟩
  have hSg : S = {x : V | ∃ w : W, (w : V) + g w • u₀ = x} := by
    ext x
    constructor
    · intro hxS
      have htop : x ∈ (Submodule.span F {u₀}) ⊔ W := by
        rw [hW.sup_eq_top]
        exact Submodule.mem_top
      obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp htop
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hy
      let w : W := ⟨z, hz⟩
      have hx_eq : (w : V) + t • u₀ = x := by
        simpa [w, add_comm] using hyz
      have h1 := ncard_inter_coset_eq_one_of_notMem hS hP₀ (w : V)
      obtain ⟨y₀, hy₀⟩ := Set.ncard_eq_one.mp h1
      have hx_in : x ∈ S ∩ {u : V | u - (w : V) ∈ (Projectivization.mk F u₀ hu₀).submodule} := by
        refine ⟨hxS, ?_⟩
        rw [Set.mem_ofPred_eq, Projectivization.submodule_mk, Submodule.mem_span_singleton]
        exact ⟨t, by rw [← hx_eq, add_sub_cancel_left]⟩
      have hgw_in : ((w : V) + g w • u₀) ∈
          S ∩ {u : V | u - (w : V) ∈ (Projectivization.mk F u₀ hu₀).submodule} := by
        refine ⟨hg w, ?_⟩
        rw [Set.mem_ofPred_eq, Projectivization.submodule_mk, Submodule.mem_span_singleton]
        exact ⟨g w, by rw [add_sub_cancel_left]⟩
      have hgw_y₀ : (w : V) + g w • u₀ = y₀ := Set.mem_singleton_iff.mp (hy₀ ▸ hgw_in)
      have hx_y₀ : x = y₀ := Set.mem_singleton_iff.mp (hy₀ ▸ hx_in)
      exact ⟨w, hgw_y₀.trans hx_y₀.symm⟩
    · rintro ⟨w, rfl⟩
      exact hg w
  refine ⟨g, hSg, fun g' hg' ↦ ?_⟩
  funext w
  have hmem' : (w : V) + g w • u₀ ∈ {x : V | ∃ w' : W, (w' : V) + g' w' • u₀ = x} := by
    rw [← hg']
    exact hg w
  obtain ⟨w', hw'⟩ := hmem'
  obtain ⟨rfl, hgg'⟩ := huniq_pt w' w (g' w') (g w) hw'
  exact hgg'

/-- For a complement graph `S = {x : V | ∃ w : W, (w : V) + g w • u₀ = x}`, we have `g 0 = 0` if
and only if `(0 : V) ∈ S`. -/
theorem graph_zero_eq_zero_iff_zero_mem {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {u₀ : V} (hu₀ : u₀ ≠ 0) {W : Submodule F V} (hW : IsCompl (Submodule.span F {u₀}) W)
    {g : W → F} {S : Set V} (hSg : S = {x : V | ∃ w : W, (w : V) + g w • u₀ = x}) :
    g 0 = 0 ↔ (0 : V) ∈ S := by
  rw [hSg]
  constructor
  · intro hg0
    exact ⟨0, by simp [hg0]⟩
  · rintro ⟨w, hw⟩
    have hspan : (-g w) • u₀ ∈ Submodule.span F {u₀} :=
      Submodule.mem_span_singleton.mpr ⟨-g w, rfl⟩
    have hweq : (-g w) • u₀ = (w : V) := by
      rw [neg_smul]
      exact neg_eq_iff_add_eq_zero.mpr (by rwa [add_comm])
    have hw_mem : (-g w) • u₀ ∈ W := by
      rw [hweq]
      exact w.property
    have h0 : (-g w) • u₀ = 0 := Submodule.disjoint_def.mp hW.disjoint _ hspan hw_mem
    have hw0 : w = 0 := by
      apply Subtype.ext
      exact hweq.symm.trans h0
    subst hw0
    exact neg_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hu₀)

/-- The univariate slice function `t ↦ g (w₀ + t • v)` of `g : W → F` along the affine line through
`w₀ : W` in direction `v : W`. -/
def sliceFn {F W : Type*} [Field F] [AddCommGroup W] [Module F W]
    (g : W → F) (w₀ v : W) : F → F :=
  fun t ↦ g (w₀ + t • v)

/-- Pointwise evaluation of `sliceFn`. -/
@[scoped simp]
theorem sliceFn_apply {F W : Type*} [Field F] [AddCommGroup W] [Module F W]
    (g : W → F) (w₀ v : W) (t : F) :
    sliceFn g w₀ v t = g (w₀ + t • v) := rfl

/-- When `W` is disjoint from `Submodule.span F {u₀}` and `v : W` is nonzero, `(v : V) + m • u₀` is
nonzero for every scalar `m : F`. -/
theorem coe_add_smul_ne_zero {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {u₀ : V} {W : Submodule F V} (hW : IsCompl (Submodule.span F {u₀}) W)
    {v : W} (hv : v ≠ 0) (m : F) :
    (v : V) + m • u₀ ≠ 0 := by
  intro h0
  have hveq : (-m) • u₀ = (v : V) := by
    rw [neg_smul]
    exact neg_eq_iff_add_eq_zero.mpr (by rwa [add_comm])
  have hspan : (-m) • u₀ ∈ Submodule.span F {u₀} :=
    Submodule.mem_span_singleton.mpr ⟨-m, rfl⟩
  have hw : (-m) • u₀ ∈ W := by
    rw [hveq]
    exact v.property
  have hz : (-m) • u₀ = 0 := Submodule.disjoint_def.mp hW.disjoint _ hspan hw
  exact hv (Subtype.ext (hveq.symm.trans hz))

/-- The projective slope embedding `m ↦ Projectivization.mk F ((v : V) + m • u₀) _` is injective
whenever `u₀ ≠ 0`, `IsCompl (Submodule.span F {u₀}) W`, and `v ≠ 0`. -/
theorem mk_coe_add_smul_injective {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {u₀ : V} (hu₀ : u₀ ≠ 0) {W : Submodule F V} (hW : IsCompl (Submodule.span F {u₀}) W)
    {v : W} (hv : v ≠ 0) :
    Function.Injective (fun m : F ↦
      Projectivization.mk F ((v : V) + m • u₀) (coe_add_smul_ne_zero hW hv m)) := by
  intro m₁ m₂ hmk
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff F _ _
    (coe_add_smul_ne_zero hW hv m₁) (coe_add_smul_ne_zero hW hv m₂)).mp hmk
  have hc' : (c : F) • ((v : V) + m₂ • u₀) = (v : V) + m₁ • u₀ := by
    simpa [Units.smul_def] using hc
  have hrel : (m₁ - (c : F) * m₂) • u₀ = ((c : F) - 1) • (v : V) := by
    rw [sub_smul, sub_smul, one_smul, mul_smul]
    calc m₁ • u₀ - (c : F) • (m₂ • u₀)
        = ((v : V) + m₁ • u₀) - ((v : V) + (c : F) • (m₂ • u₀)) := by abel
      _ = (c : F) • ((v : V) + m₂ • u₀) - ((v : V) + (c : F) • (m₂ • u₀)) := by rw [hc']
      _ = (c : F) • (v : V) - (v : V) := by
          rw [smul_add]
          abel
  have hspan : (m₁ - (c : F) * m₂) • u₀ ∈ Submodule.span F {u₀} :=
    Submodule.mem_span_singleton.mpr ⟨m₁ - (c : F) * m₂, rfl⟩
  have hw : (m₁ - (c : F) * m₂) • u₀ ∈ W := by
    rw [hrel]
    exact W.smul_mem ((c : F) - 1) v.property
  have hzero : (m₁ - (c : F) * m₂) • u₀ = 0 :=
    Submodule.disjoint_def.mp hW.disjoint _ hspan hw
  have hv_ne : (v : V) ≠ 0 := fun h0 ↦ hv (Subtype.ext h0)
  have hc1 : (c : F) = 1 :=
    sub_eq_zero.mp ((smul_eq_zero.mp (hrel.symm.trans hzero)).resolve_right hv_ne)
  have hm0 : m₁ - m₂ = 0 := by
    have h1 := (smul_eq_zero.mp hzero).resolve_right hu₀
    rwa [hc1, one_mul] at h1
  exact sub_eq_zero.mp hm0

/-- Every slope `m ∈ FiniteField.directionSet (sliceFn g w₀ v)` determines the projective direction
`Projectivization.mk F ((v : V) + m • u₀) _ ∈ Projectivization.affineDirectionSet F S`. -/
theorem mk_coe_add_smul_mem_affineDirectionSet {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {u₀ : V} {W : Submodule F V} (hW : IsCompl (Submodule.span F {u₀}) W)
    {g : W → F} {S : Set V} (hSg : S = {x : V | ∃ w : W, (w : V) + g w • u₀ = x})
    (w₀ : W) {v : W} (hv : v ≠ 0) {m : F}
    (hm : m ∈ FiniteField.directionSet (sliceFn g w₀ v)) :
    Projectivization.mk F ((v : V) + m • u₀) (coe_add_smul_ne_zero hW hv m) ∈
      Projectivization.affineDirectionSet F S := by
  obtain ⟨t₁, t₂, htne, hdiv⟩ := FiniteField.mem_directionSet.mp hm
  have hsub_ne : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr htne
  have hg_diff : g (w₀ + t₁ • v) - g (w₀ + t₂ • v) = m * (t₁ - t₂) := by
    have hdiv' : (g (w₀ + t₁ • v) - g (w₀ + t₂ • v)) / (t₁ - t₂) = m := hdiv
    exact (div_eq_iff hsub_ne).mp hdiv'
  let w₁ : W := w₀ + t₁ • v
  let w₂ : W := w₀ + t₂ • v
  let x₁ : V := (w₁ : V) + g w₁ • u₀
  let x₂ : V := (w₂ : V) + g w₂ • u₀
  have hx₁ : x₁ ∈ S := by
    rw [hSg]
    exact ⟨w₁, rfl⟩
  have hx₂ : x₂ ∈ S := by
    rw [hSg]
    exact ⟨w₂, rfl⟩
  have hxdiff : x₁ - x₂ = (t₁ - t₂) • ((v : V) + m • u₀) := by
    have hwdiff : (w₁ : V) - (w₂ : V) = (t₁ - t₂) • (v : V) := by
      change ((w₀ + t₁ • v : W) : V) - ((w₀ + t₂ • v : W) : V) = (t₁ - t₂) • (v : V)
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, sub_smul]
      abel
    calc x₁ - x₂
        = ((w₁ : V) - (w₂ : V)) + (g w₁ - g w₂) • u₀ := by
            simp only [x₁, x₂, sub_smul]
            abel
      _ = (t₁ - t₂) • (v : V) + (m * (t₁ - t₂)) • u₀ := by rw [hwdiff, hg_diff]
      _ = (t₁ - t₂) • ((v : V) + m • u₀) := by
            rw [smul_add, mul_comm m (t₁ - t₂), mul_smul]
  have hx_ne : x₁ - x₂ ≠ 0 := by
    rw [hxdiff]
    exact smul_ne_zero hsub_ne (coe_add_smul_ne_zero hW hv m)
  refine ⟨x₁, hx₁, x₂, hx₂, hx_ne, ?_⟩
  refine (Projectivization.mk_eq_mk_iff F (x₁ - x₂) ((v : V) + m • u₀) hx_ne
    (coe_add_smul_ne_zero hW hv m)).mpr ⟨Units.mk0 (t₁ - t₂) hsub_ne, ?_⟩
  simpa [Units.smul_def] using hxdiff.symm

/-- Planar-slice direction count inequality: `(FiniteField.directionSet (sliceFn g w₀ v)).ncard` is
at most the number of projective directions of `S` lying in `Submodule.span F {(v : V), u₀}`. -/
theorem ncard_directionSet_sliceFn_le {F V : Type*} [Field F] [Finite F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {u₀ : V} (hu₀ : u₀ ≠ 0)
    {W : Submodule F V} (hW : IsCompl (Submodule.span F {u₀}) W)
    {g : W → F} {S : Set V} (hSg : S = {x : V | ∃ w : W, (w : V) + g w • u₀ = x})
    (w₀ : W) {v : W} (hv : v ≠ 0) :
    (FiniteField.directionSet (sliceFn g w₀ v)).ncard ≤
      (Projectivization.affineDirectionSet F S ∩
        {P : ℙ F V | P.submodule ≤ Submodule.span F {(v : V), u₀}}).ncard := by
  have hfinV : Finite V := Module.finite_of_finite F
  have hfinP : Finite (ℙ F V) := inferInstance
  let φ : F → ℙ F V := fun m ↦
    Projectivization.mk F ((v : V) + m • u₀) (coe_add_smul_ne_zero hW hv m)
  have hφ_inj : Function.Injective φ := mk_coe_add_smul_injective hu₀ hW hv
  have hsub : φ '' FiniteField.directionSet (sliceFn g w₀ v) ⊆
      Projectivization.affineDirectionSet F S ∩
        {P : ℙ F V | P.submodule ≤ Submodule.span F {(v : V), u₀}} := by
    rintro P ⟨m, hm, rfl⟩
    refine ⟨mk_coe_add_smul_mem_affineDirectionSet hW hSg w₀ hv hm, ?_⟩
    rw [Set.mem_ofPred_eq, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
    have hv_mem : (v : V) ∈ Submodule.span F {(v : V), u₀} :=
      Submodule.subset_span (Set.mem_insert (v : V) {u₀})
    have hu_mem : u₀ ∈ Submodule.span F {(v : V), u₀} :=
      Submodule.subset_span (Set.mem_insert_of_mem (v : V) rfl)
    exact Submodule.add_mem _ hv_mem (Submodule.smul_mem _ m hu_mem)
  rw [← Set.ncard_image_of_injective _ hφ_inj]
  exact Set.ncard_le_ncard hsub (Set.toFinite _)

/-- Exact univariate-to-affine line-intersection count equality for `sliceFn g w₀ v` at slope `m`
and intercept `c`. -/
theorem lineIntersectionCount_sliceFn {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {u₀ : V} (hu₀ : u₀ ≠ 0) {W : Submodule F V} (hW : IsCompl (Submodule.span F {u₀}) W)
    {g : W → F} {S : Set V} (hSg : S = {x : V | ∃ w : W, (w : V) + g w • u₀ = x})
    (w₀ : W) {v : W} (hv : v ≠ 0) (m c : F) :
    FiniteField.lineIntersectionCount (sliceFn g w₀ v) m c =
      (S ∩ {x : V | x - ((w₀ : V) + c • u₀) ∈
        (Projectivization.mk F ((v : V) + m • u₀)
          (coe_add_smul_ne_zero hW hv m)).submodule}).ncard := by
  rw [FiniteField.lineIntersectionCount_def]
  refine Set.ncard_congr
    (fun t _ ↦ ((w₀ + t • v : W) : V) + (c + m * t) • u₀)
    (fun t ht ↦ ?_)
    (fun t₁ t₂ _ _ heq ↦ ?_)
    (fun x hx ↦ ?_)
  · have ht' : g (w₀ + t • v) - m * t = c := ht
    have hgt : g (w₀ + t • v) = c + m * t := by linear_combination ht'
    refine ⟨?_, ?_⟩
    · rw [hSg]
      exact ⟨w₀ + t • v, by rw [hgt]⟩
    · rw [Set.mem_ofPred_eq, Projectivization.submodule_mk, Submodule.mem_span_singleton]
      refine ⟨t, ?_⟩
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, smul_add, add_smul, mul_comm m t,
        mul_smul]
      abel
  · have hdiff : (t₁ - t₂) • ((v : V) + m • u₀) = 0 := by
      calc (t₁ - t₂) • ((v : V) + m • u₀)
          = (((w₀ + t₁ • v : W) : V) + (c + m * t₁) • u₀) -
              (((w₀ + t₂ • v : W) : V) + (c + m * t₂) • u₀) := by
                simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, smul_add, sub_smul,
                  add_smul, mul_comm m, mul_smul]
                abel
        _ = 0 := sub_eq_zero.mpr heq
    exact sub_eq_zero.mp
      ((smul_eq_zero.mp hdiff).resolve_right (coe_add_smul_ne_zero hW hv m))
  · rcases hx with ⟨hxS, hxL⟩
    rw [Set.mem_ofPred_eq, Projectivization.submodule_mk, Submodule.mem_span_singleton] at hxL
    obtain ⟨t, ht⟩ := hxL
    have hx_eq : ((w₀ + t • v : W) : V) + (c + m * t) • u₀ = x := by
      calc ((w₀ + t • v : W) : V) + (c + m * t) • u₀
          = ((w₀ : V) + c • u₀) + t • ((v : V) + m • u₀) := by
              simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, smul_add, add_smul,
                mul_comm m t, mul_smul]
              abel
        _ = ((w₀ : V) + c • u₀) + (x - ((w₀ : V) + c • u₀)) := by rw [ht]
        _ = x := add_sub_cancel _ _
    have hxS' : x ∈ {y : V | ∃ w' : W, (w' : V) + g w' • u₀ = y} := by
      rwa [← hSg]
    obtain ⟨w', hw'⟩ := hxS'
    have hcomb : (g w' - (c + m * t)) • u₀ = ((w₀ + t • v : W) : V) - (w' : V) := by
      rw [sub_smul]
      calc g w' • u₀ - (c + m * t) • u₀
          = ((w' : V) + g w' • u₀) - (((w₀ + t • v : W) : V) + (c + m * t) • u₀) +
              (((w₀ + t • v : W) : V) - (w' : V)) := by abel
        _ = (x - x) + (((w₀ + t • v : W) : V) - (w' : V)) := by rw [hw', hx_eq]
        _ = ((w₀ + t • v : W) : V) - (w' : V) := by rw [sub_self, zero_add]
    have hspan : (g w' - (c + m * t)) • u₀ ∈ Submodule.span F {u₀} :=
      Submodule.mem_span_singleton.mpr ⟨g w' - (c + m * t), rfl⟩
    have hw_mem : (g w' - (c + m * t)) • u₀ ∈ W := by
      rw [hcomb]
      exact W.sub_mem (w₀ + t • v).property w'.property
    have h0 : (g w' - (c + m * t)) • u₀ = 0 :=
      Submodule.disjoint_def.mp hW.disjoint _ hspan hw_mem
    have hw'_eq : w' = w₀ + t • v := by
      apply Subtype.ext
      exact (sub_eq_zero.mp (hcomb.symm.trans h0)).symm
    have hgw : g (w₀ + t • v) = c + m * t := by
      rw [← hw'_eq]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hu₀)
    refine ⟨t, ?_, hx_eq⟩
    change g (w₀ + t • v) - m * t = c
    rw [hgw, add_sub_cancel_right]

/-- Multiplicity transfer from ambient secant affine lines to univariate slices `sliceFn g w₀ v`
(`Projectivization.HasAffineLineMultiplicityDvd F s S →
  FiniteField.HasLineMultiplicityDvd s (sliceFn g w₀ v)`). -/
theorem hasLineMultiplicityDvd_sliceFn {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {u₀ : V} (hu₀ : u₀ ≠ 0) {W : Submodule F V} (hW : IsCompl (Submodule.span F {u₀}) W)
    {g : W → F} {S : Set V} (hSg : S = {x : V | ∃ w : W, (w : V) + g w • u₀ = x})
    {s : ℕ}
    (hmult : ∀ P ∈ Projectivization.affineDirectionSet F S, ∀ y : V,
      s ∣ (S ∩ {x : V | x - y ∈ P.submodule}).ncard)
    (w₀ : W) {v : W} (hv : v ≠ 0) :
    FiniteField.HasLineMultiplicityDvd s (sliceFn g w₀ v) := by
  intro m hm c
  rw [lineIntersectionCount_sliceFn hu₀ hW hSg w₀ hv m c]
  exact hmult _ (mk_coe_add_smul_mem_affineDirectionSet hW hSg w₀ hv hm) ((w₀ : V) + c • u₀)

end ComplementGraphAndSlices

/-! ### 3. Hyperplane Coset Constancy and Bose–Burton Slice Direction Bound -/

section HyperplaneCosetsAndBoseBurton

/-- **Hyperplane coset constancy**: if `S ⊆ V` has cardinality `q ^ (n - 1)` and `H₀ ≤ V`
of dimension `n - 1` contains at least one projective direction outside `affineDirectionSet F S`,
then every affine coset `{x : V | x - v ∈ H₀}` meets `S` in `q ^ (n - 2)` points. -/
theorem ncard_inter_hyperplane_coset_eq {F V : Type*} [Field F] [Finite F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {S : Set V}
    (hS : S.ncard = Nat.card F ^ (Module.finrank F V - 1))
    {H₀ : Submodule F V} (hH₀ : Module.finrank F H₀ = Module.finrank F V - 1)
    (hex : ∃ P : ℙ F V, P.submodule ≤ H₀ ∧ P ∉ Projectivization.affineDirectionSet F S)
    (v : V) :
    (S ∩ {x : V | x - v ∈ H₀}).ncard = Nat.card F ^ (Module.finrank F V - 2) := by
  classical
  obtain ⟨P, hPH₀, hP⟩ := hex
  have hfinV : Finite V := Module.finite_of_finite F
  let L₀ : Submodule F H₀ := P.submodule.comap H₀.subtype
  have hL₀_map : L₀.map H₀.subtype = P.submodule := by
    rw [Submodule.map_comap_subtype, inf_eq_right]
    exact hPH₀
  have hL₀_dim : Module.finrank F L₀ = 1 := by
    have hmap_dim := Submodule.finrank_map_subtype_eq H₀ L₀
    rw [hL₀_map, P.finrank_submodule] at hmap_dim
    exact hmap_dim.symm
  have hfinHQ : Finite (H₀ ⧸ L₀) := Module.finite_of_finite F
  let instFHQ : Fintype (H₀ ⧸ L₀) := Fintype.ofFinite (H₀ ⧸ L₀)
  have hQ_dim : Module.finrank F (H₀ ⧸ L₀) = Module.finrank F V - 2 := by
    have hadd := Submodule.finrank_quotient_add_finrank L₀
    rw [hL₀_dim, hH₀] at hadd
    omega
  have hcardQ : Fintype.card (H₀ ⧸ L₀) = Nat.card F ^ (Module.finrank F V - 2) := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F) (V := H₀ ⧸ L₀), hQ_dim]
  let instFV : Fintype V := Fintype.ofFinite V
  let Cfin : Finset V := (S ∩ {x : V | x - v ∈ H₀}).toFinset
  let φ : {x : V // x ∈ Cfin} → H₀ ⧸ L₀ := fun x ↦
    L₀.mkQ ⟨x.val - v, (Set.mem_toFinset.mp x.property).2⟩
  let fibQ : H₀ ⧸ L₀ → Finset {x : V // x ∈ Cfin} :=
    fun q ↦ Finset.univ.filter (fun x ↦ φ x = q)
  have hfib_one : ∀ q : H₀ ⧸ L₀, (fibQ q).card = 1 := by
    intro q
    obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective L₀ q
    have hbij : (fibQ (L₀.mkQ h)).card =
        (S ∩ {x : V | x - (v + (h : V)) ∈ P.submodule}).ncard := by
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_congr
        (fun x _ ↦ x.val)
        (fun x hx ↦ ?_)
        (fun x₁ x₂ _ _ heq ↦ Subtype.ext heq)
        (fun y hy ↦ ?_)
      · have hxC : x.val ∈ S ∩ {z : V | z - v ∈ H₀} := Set.mem_toFinset.mp x.property
        have hφx : L₀.mkQ ⟨x.val - v, hxC.2⟩ = L₀.mkQ h :=
          (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
        have hker : (⟨x.val - v, hxC.2⟩ : H₀) - h ∈ L₀ := by
          rw [← Submodule.ker_mkQ L₀, LinearMap.mem_ker, map_sub, sub_eq_zero]
          exact hφx
        have hPmem : (x.val - v) - (h : V) ∈ P.submodule := hker
        refine ⟨hxC.1, ?_⟩
        rw [Set.mem_ofPred_eq, sub_add_eq_sub_sub]
        exact hPmem
      · rcases hy with ⟨hyS, hyP⟩
        have hyH : y - v ∈ H₀ := by
          have h1 : y - (v + (h : V)) ∈ H₀ := hPH₀ hyP
          have h2 := H₀.add_mem h1 h.property
          have heq : (y - (v + (h : V))) + (h : V) = y - v := by abel
          rwa [heq] at h2
        have hyC : y ∈ Cfin := Set.mem_toFinset.mpr ⟨hyS, hyH⟩
        refine ⟨⟨y, hyC⟩, ?_, rfl⟩
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        change L₀.mkQ ⟨y - v, hyH⟩ = L₀.mkQ h
        rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]
        change (y - v) - (h : V) ∈ P.submodule
        rw [← sub_add_eq_sub_sub]
        exact hyP
    change (fibQ (L₀.mkQ h)).card = 1
    rw [hbij]
    exact ncard_inter_coset_eq_one_of_notMem hS hP (v + (h : V))
  have htot : Fintype.card {x : V // x ∈ Cfin} = ∑ q ∈ Finset.univ, (fibQ q).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (f := φ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.sum_congr rfl (fun q _ ↦ hfib_one q), Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one, hcardQ, Fintype.card_coe] at htot
  rw [← Set.coe_toFinset (S ∩ {x : V | x - v ∈ H₀}), Set.ncard_coe_finset]
  exact htot

/-- **Intrinsic Bose–Burton direction lower bound**: in any `F`-vector space `U` of dimension at
least `2` over a finite field `F`, every subset `T ⊆ U` of cardinality
`Nat.card F ^ (Module.finrank F U - 1)` determines at least
`Projectivization.qSum (Nat.card F) (Module.finrank F U - 1)` projective directions in `ℙ F U`. -/
theorem qSum_le_ncard_affineDirectionSet_of_ncard_eq_pow {F U : Type*} [Field F] [Finite F]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U] (hU : 2 ≤ Module.finrank F U)
    {T : Set U} (hT : T.ncard = Nat.card F ^ (Module.finrank F U - 1)) :
    Projectivization.qSum (Nat.card F) (Module.finrank F U - 1) ≤
      (Projectivization.affineDirectionSet F T).ncard := by
  have hfinU : Finite U := Module.finite_of_finite F
  have hblock : Projectivization.IsBlockingSet 2 (Projectivization.affineDirectionSet F T) := by
    intro L hL
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    let π : U →ₗ[F] U ⧸ L.submodule := L.submodule.mkQ
    have hinj : Function.Injective (fun x : T ↦ π x.val) := by
      intro x y hxy
      by_contra hne
      have hval_ne : x.val - y.val ≠ 0 := sub_ne_zero.mpr fun hv ↦ hne (Subtype.ext hv)
      have hker : x.val - y.val ∈ L.submodule := by
        rw [← Submodule.ker_mkQ L.submodule, LinearMap.mem_ker, map_sub, sub_eq_zero]
        exact hxy
      let p : ℙ F U := Projectivization.mk F (x.val - y.val) hval_ne
      have hpL : p ∈ L := (Projectivization.Subspace.mem_submodule_iff L hval_ne).mp hker
      have hpD : p ∈ Projectivization.affineDirectionSet F T :=
        ⟨x.val, x.property, y.val, y.property, hval_ne, rfl⟩
      have hp_inter : p ∈ (L : Set (ℙ F U)) ∩ Projectivization.affineDirectionSet F T :=
        ⟨hpL, hpD⟩
      rw [hemp] at hp_inter
      exact hp_inter
    have hdimQ : Module.finrank F (U ⧸ L.submodule) = Module.finrank F U - 2 := by
      have hadd := Submodule.finrank_quotient_add_finrank L.submodule
      rw [hL] at hadd
      omega
    have hfinUQ : Finite (U ⧸ L.submodule) := Module.finite_of_finite F
    have hle_card : Nat.card T ≤ Nat.card (U ⧸ L.submodule) :=
      Nat.card_le_card_of_injective _ hinj
    rw [Nat.card_coe_set_eq T, hT,
      Module.natCard_eq_pow_finrank (K := F) (V := U ⧸ L.submodule), hdimQ] at hle_card
    have hq1 : 1 < Nat.card F := Finite.one_lt_card
    have hlt_pow : Nat.card F ^ (Module.finrank F U - 2) <
        Nat.card F ^ (Module.finrank F U - 1) :=
      Nat.pow_lt_pow_right hq1 (by omega)
    omega
  have hbb := Projectivization.bose_burton_card_le (K := F) (V := U) (k := 2) (by omega) hU hblock
  have hidx : Module.finrank F U - 2 + 1 = Module.finrank F U - 1 := by omega
  rwa [hidx] at hbb

/-- **Bose–Burton direction bound on `(n - 1)`-dimensional hyperplane slices**: for
`3 ≤ Module.finrank F V`, any `(n - 1)`-dimensional subspace `H₀ : Submodule F V`, and any subset
`T : Set H₀` of size `Nat.card F ^ (Module.finrank F V - 2)`, `T` determines at least
`Projectivization.qSum (Nat.card F) (Module.finrank F V - 2)` directions in `ℙ F H₀`. -/
theorem qSum_le_ncard_affineDirectionSet_hyperplane_slice {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (hn : 3 ≤ Module.finrank F V)
    {H₀ : Submodule F V} (hH₀ : Module.finrank F H₀ = Module.finrank F V - 1)
    {T : Set H₀} (hT : T.ncard = Nat.card F ^ (Module.finrank F V - 2)) :
    Projectivization.qSum (Nat.card F) (Module.finrank F V - 2) ≤
      (Projectivization.affineDirectionSet F T).ncard := by
  have hH₀2 : 2 ≤ Module.finrank F H₀ := by omega
  have hsub : Module.finrank F H₀ - 1 = Module.finrank F V - 2 := by omega
  rw [← hsub] at hT ⊢
  exact qSum_le_ncard_affineDirectionSet_of_ncard_eq_pow hH₀2 hT

/-- Combining hyperplane coset constancy with the Bose–Burton slice bound: for
`3 ≤ Module.finrank F V`, `S.ncard = q ^ (n - 1)`, and `H₀ : Submodule F V` of dimension `n - 1`
containing a direction outside `affineDirectionSet F S`, at least
`Projectivization.qSum (Nat.card F) (Module.finrank F V - 2)` directions of `S` lie in `H₀`. -/
theorem qSum_le_ncard_affineDirectionSet_inter_hyperplane {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (hn : 3 ≤ Module.finrank F V)
    {S : Set V} (hS : S.ncard = Nat.card F ^ (Module.finrank F V - 1))
    {H₀ : Submodule F V} (hH₀ : Module.finrank F H₀ = Module.finrank F V - 1)
    (hex : ∃ P : ℙ F V, P.submodule ≤ H₀ ∧ P ∉ Projectivization.affineDirectionSet F S) :
    Projectivization.qSum (Nat.card F) (Module.finrank F V - 2) ≤
      (Projectivization.affineDirectionSet F S ∩ {P : ℙ F V | P.submodule ≤ H₀}).ncard := by
  have hfinV : Finite V := Module.finite_of_finite F
  have hfinP : Finite (ℙ F V) := inferInstance
  let T₀ : Set H₀ := {h : H₀ | (h : V) ∈ S}
  have hT₀_card : T₀.ncard = Nat.card F ^ (Module.finrank F V - 2) := by
    rw [← ncard_inter_hyperplane_coset_eq hS hH₀ hex 0]
    refine Set.ncard_congr
      (fun h _ ↦ (h : V))
      (fun h hh ↦ ⟨hh, by simp⟩)
      (fun h₁ h₂ _ _ heq ↦ Subtype.ext heq)
      (fun x ⟨hxS, hxH⟩ ↦ ⟨⟨x, by simpa using hxH⟩, hxS, rfl⟩)
  have hlow := qSum_le_ncard_affineDirectionSet_hyperplane_slice hn hH₀ hT₀_card
  let ι : ℙ F H₀ → ℙ F V := Projectivization.map H₀.subtype H₀.subtype_injective
  have hι_inj : Function.Injective ι :=
    Projectivization.map_injective H₀.subtype H₀.subtype_injective
  have hsub : ι '' Projectivization.affineDirectionSet F T₀ ⊆
      Projectivization.affineDirectionSet F S ∩ {P : ℙ F V | P.submodule ≤ H₀} := by
    rintro P ⟨q, ⟨h₁, hh₁, h₂, hh₂, hne, rfl⟩, rfl⟩
    have hv_ne : (h₁ : V) - (h₂ : V) ≠ 0 := fun h0 ↦ hne (Subtype.ext h0)
    have hmap : ι (Projectivization.mk F (h₁ - h₂) hne) =
        Projectivization.mk F ((h₁ : V) - (h₂ : V)) hv_ne :=
      Projectivization.map_mk H₀.subtype H₀.subtype_injective (h₁ - h₂) hne
    rw [hmap]
    refine ⟨⟨(h₁ : V), hh₁, (h₂ : V), hh₂, hv_ne, rfl⟩, ?_⟩
    rw [Set.mem_ofPred_eq, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
    exact H₀.sub_mem h₁.property h₂.property
  calc Projectivization.qSum (Nat.card F) (Module.finrank F V - 2)
      ≤ (Projectivization.affineDirectionSet F T₀).ncard := hlow
    _ = (ι '' Projectivization.affineDirectionSet F T₀).ncard :=
        (Set.ncard_image_of_injective _ hι_inj).symm
    _ ≤ (Projectivization.affineDirectionSet F S ∩ {P : ℙ F V | P.submodule ≤ H₀}).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)

end HyperplaneCosetsAndBoseBurton

/-! ### 4. Ground Producers on `Fin 3 → ZMod 3` and `Fin 3 → ZMod 5` and Sharpness Theorems -/

section GroundProducersAndSharpness

/-- Scoped primality fact enabling `Field (ZMod 5)` for `0`-binder ground producers. -/
scoped instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- Concrete coordinate hyperplane `{x | x 2 = 0}` in `Fin 3 → ZMod 3`. -/
def coordPlaneZMod3 : Submodule (ZMod 3) (Fin 3 → ZMod 3) :=
  LinearMap.ker (LinearMap.proj (2 : Fin 3))

/-- The coordinate plane `coordPlaneZMod3` in `Fin 3 → ZMod 3` has `ZMod 3`-dimension `2`. -/
theorem finrank_coordPlaneZMod3 :
    Module.finrank (ZMod 3) coordPlaneZMod3 = 2 := by
  have hsurj : Function.Surjective
      (LinearMap.proj (2 : Fin 3) : (Fin 3 → ZMod 3) →ₗ[ZMod 3] ZMod 3) := by
    intro c
    refine ⟨![0, 0, c], ?_⟩
    simp
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (LinearMap.proj (2 : Fin 3) : (Fin 3 → ZMod 3) →ₗ[ZMod 3] ZMod 3)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    Module.finrank_fin_fun] at hrn
  change Module.finrank (ZMod 3)
    (LinearMap.ker (LinearMap.proj (2 : Fin 3) : (Fin 3 → ZMod 3) →ₗ[ZMod 3] ZMod 3)) = 2
  omega

/-- Concrete `9`-point parabolic cylinder `{x | x 2 = (x 0) ^ 2}` in `Fin 3 → ZMod 3`. -/
def parabolicSetZMod3 : Set (Fin 3 → ZMod 3) :=
  {x : Fin 3 → ZMod 3 | x 2 = (x 0) ^ 2}

/-- The parabolic cylinder `parabolicSetZMod3` in `Fin 3 → ZMod 3` has cardinality `9`. -/
theorem ncard_parabolicSetZMod3 : Set.ncard parabolicSetZMod3 = 9 := by
  let φ : ZMod 3 × ZMod 3 → Fin 3 → ZMod 3 := fun ab ↦ ![ab.1, ab.2, ab.1 ^ 2]
  have hφ_inj : Function.Injective φ := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
    have ha : a₁ = a₂ := by simpa [φ] using congr_fun heq 0
    have hb : b₁ = b₂ := by simpa [φ] using congr_fun heq 1
    exact Prod.ext ha hb
  have himg : φ '' Set.univ = parabolicSetZMod3 := by
    ext x
    simp only [Set.mem_image, Set.mem_univ, true_and, parabolicSetZMod3, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨a, b⟩, rfl⟩
      simp [φ]
    · intro hx
      refine ⟨(x 0, x 1), ?_⟩
      ext i
      fin_cases i
      · simp [φ]
      · simp [φ]
      · simpa [φ] using hx.symm
  rw [← himg, Set.ncard_image_of_injective _ hφ_inj, Set.ncard_univ, Nat.card_prod, Nat.card_zmod]

/-- Concrete `0`-binder univariate slice of `parabolicSetZMod3` over `coordPlaneZMod3` constructed
via `sliceFn`. -/
def parabolicSliceZMod3 : ZMod 3 → ZMod 3 :=
  sliceFn (fun w : coordPlaneZMod3 ↦ (w.val 0) ^ 2) 0
    ⟨![1, 0, 0], by simp [coordPlaneZMod3]⟩

/-- The parabolic `1`D slice `parabolicSliceZMod3` determines every slope in `ZMod 3`. -/
theorem directionSet_parabolicSliceZMod3_eq_univ :
    FiniteField.directionSet parabolicSliceZMod3 = Set.univ := by
  have heq : parabolicSliceZMod3 = fun t : ZMod 3 ↦ t ^ 2 := by
    funext t
    simp [parabolicSliceZMod3, sliceFn]
  rw [heq]
  ext d
  simp only [FiniteField.mem_directionSet, Set.mem_univ, iff_true]
  by_cases hd : d = 0
  · subst hd
    have hne : (1 : ZMod 3) ≠ -1 := by
      intro h
      have hchar : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
      have h20 : (2 : ZMod 3) = 0 := by linear_combination h
      have h10 : (1 : ZMod 3) = 0 := by linear_combination hchar - h20
      exact one_ne_zero h10
    exact ⟨1, -1, hne, by simp⟩
  · refine ⟨d, 0, hd, ?_⟩
    rw [zero_pow two_ne_zero, sub_zero, sub_zero, sq, mul_div_cancel_right₀ d hd]

/-- Concrete `25`-point hyperplane `{x | x 2 = 2 * x 0 + x 1}` in `Fin 3 → ZMod 5`. -/
def hyperplaneSetZMod5 : Set (Fin 3 → ZMod 5) :=
  {x : Fin 3 → ZMod 5 | x 2 = 2 * x 0 + x 1}

/-- The hyperplane `hyperplaneSetZMod5` in `Fin 3 → ZMod 5` has cardinality `25`. -/
theorem ncard_hyperplaneSetZMod5 : Set.ncard hyperplaneSetZMod5 = 25 := by
  let φ : ZMod 5 × ZMod 5 → Fin 3 → ZMod 5 := fun ab ↦ ![ab.1, ab.2, 2 * ab.1 + ab.2]
  have hφ_inj : Function.Injective φ := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
    have ha : a₁ = a₂ := by simpa [φ] using congr_fun heq 0
    have hb : b₁ = b₂ := by simpa [φ] using congr_fun heq 1
    exact Prod.ext ha hb
  have himg : φ '' Set.univ = hyperplaneSetZMod5 := by
    ext x
    simp only [Set.mem_image, Set.mem_univ, true_and, hyperplaneSetZMod5, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨a, b⟩, rfl⟩
      simp [φ]
    · intro hx
      refine ⟨(x 0, x 1), ?_⟩
      ext i
      fin_cases i
      · simp [φ]
      · simp [φ]
      · simpa [φ] using hx.symm
  rw [← himg, Set.ncard_image_of_injective _ hφ_inj, Set.ncard_univ, Nat.card_prod, Nat.card_zmod]

/-- Concrete `0`-binder univariate slice on `Fin 3 → ZMod 5` along `(1, 1, 0)` constructed via
`sliceFn`. -/
def linearSliceZMod5 : ZMod 5 → ZMod 5 :=
  sliceFn
    (fun w : LinearMap.ker (LinearMap.proj (2 : Fin 3) : (Fin 3 → ZMod 5) →ₗ[ZMod 5] ZMod 5) ↦
      2 * w.val 0 + w.val 1)
    0
    ⟨![1, 1, 0], by simp⟩

/-- The linear `1`D slice `linearSliceZMod5` determines the unique slope `{3}` in `ZMod 5`. -/
theorem directionSet_linearSliceZMod5_eq_singleton :
    FiniteField.directionSet linearSliceZMod5 = {3} := by
  have heq : linearSliceZMod5 = fun t : ZMod 5 ↦ 3 * t + 0 := by
    funext t
    simp only [linearSliceZMod5, sliceFn, zero_add, Submodule.coe_smul_of_tower, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [heq]
  exact FiniteField.directionSet_affine_linear (3 : ZMod 5) 0

/-- **Sharpness 1 (Storme–Sziklai direction-bound threshold on `Fin 3 → ZMod 3`)**: the parabolic
cylinder `parabolicSetZMod3` has size `9 = 3 ^ (3 - 1)` and satisfies equality `2 * D.ncard = 20`
in the Storme–Sziklai bound `(3 + 3) * 3 ^ 1 + 2 * qSum 3 1 = 20`, while admitting a determined
direction whose affine line meets `parabolicSetZMod3` in `2` points (`¬ 3 ∣ 2`). -/
theorem sharpness_direction_bound_zmod_three :
    parabolicSetZMod3.ncard = 9 ∧
      2 * (Projectivization.affineDirectionSet (ZMod 3) parabolicSetZMod3).ncard =
        (Nat.card (ZMod 3) + 3) * Nat.card (ZMod 3) ^ 1 +
          2 * Projectivization.qSum (Nat.card (ZMod 3)) 1 ∧
      ¬ ∀ P ∈ Projectivization.affineDirectionSet (ZMod 3) parabolicSetZMod3,
        ∀ v : Fin 3 → ZMod 3,
          3 ∣ (parabolicSetZMod3 ∩ {w | w - v ∈ P.submodule}).ncard := by
  have hchar3 : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
  refine ⟨ncard_parabolicSetZMod3, ?_, ?_⟩
  · rw [Nat.card_zmod, Projectivization.qSum_one]
    let e010 : Fin 3 → ZMod 3 := ![0, 1, 0]
    have he010 : e010 ≠ 0 := by
      intro h0
      have h1 := congr_fun h0 (1 : Fin 3)
      simp [e010] at h1
    let ψ : ZMod 3 × ZMod 3 → ℙ (ZMod 3) (Fin 3 → ZMod 3) := fun ab ↦
      Projectivization.mk (ZMod 3) ![1, ab.1, ab.2] (by
        intro h0
        have h1 := congr_fun h0 (0 : Fin 3)
        simp at h1)
    have hψ_inj : Function.Injective ψ := by
      intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' (ZMod 3) _ _ _ _).mp h
      have hc1 : c = 1 := by simpa using congr_fun hc 0
      have ha : a₁ = a₂ := by simpa [hc1] using (congr_fun hc 1).symm
      have hb : b₁ = b₂ := by simpa [hc1] using (congr_fun hc 2).symm
      exact Prod.ext ha hb
    have hnotMem : Projectivization.mk (ZMod 3) e010 he010 ∉ Set.range ψ := by
      rintro ⟨⟨a, b⟩, h⟩
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' (ZMod 3) _ _ _ _).mp h
      have h0 : (1 : ZMod 3) = 0 := by simpa [e010] using (congr_fun hc 0).symm
      exact one_ne_zero h0
    have hD_eq : Projectivization.affineDirectionSet (ZMod 3) parabolicSetZMod3 =
        insert (Projectivization.mk (ZMod 3) e010 he010) (Set.range ψ) := by
      ext P
      induction P using Projectivization.ind with | h v hv =>
      constructor
      · rintro ⟨u, hu, w, hw, hne, hmk⟩
        by_cases hx : u 0 = w 0
        · left
          have hu2 : u 2 = (u 0) ^ 2 := hu
          have hw2 : w 2 = (w 0) ^ 2 := hw
          have hz : (u - w) 2 = 0 := by
            simp only [Pi.sub_apply, hu2, hw2, hx, sub_self]
          have hx0 : (u - w) 0 = 0 := sub_eq_zero.mpr hx
          have h1 : Projectivization.mk (ZMod 3) (u - w) hne =
              Projectivization.mk (ZMod 3) e010 he010 := by
            refine (Projectivization.mk_eq_mk_iff' (ZMod 3) _ _ _ _).mpr ⟨(u - w) 1, ?_⟩
            ext i
            fin_cases i
            · simpa [e010] using hx0.symm
            · simp [e010]
            · simpa [e010] using hz.symm
          exact hmk.symm.trans h1
        · right
          have hx0 : (u - w) 0 ≠ 0 := sub_ne_zero.mpr hx
          refine ⟨(((u - w) 0)⁻¹ * (u - w) 1, ((u - w) 0)⁻¹ * (u - w) 2), ?_⟩
          refine (hmk.symm.trans ?_).symm
          refine (Projectivization.mk_eq_mk_iff' (ZMod 3) _ _ _ _).mpr ⟨(u - w) 0, ?_⟩
          ext i
          fin_cases i
          · simp
          · simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
            exact mul_inv_cancel_left₀ hx0 _
          · simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
            exact mul_inv_cancel_left₀ hx0 _
      · rintro (hP | ⟨⟨a, b⟩, hP⟩)
        · let u0 : Fin 3 → ZMod 3 := ![0, 1, 0]
          have hdiff0 : u0 - 0 = e010 := by simp [u0, e010]
          have hne0 : u0 - 0 ≠ 0 := by rwa [hdiff0]
          refine ⟨u0, by simp [parabolicSetZMod3, u0], 0, by simp [parabolicSetZMod3], hne0, ?_⟩
          have hmk0 : Projectivization.mk (ZMod 3) (u0 - 0) hne0 =
              Projectivization.mk (ZMod 3) e010 he010 := by
            refine (Projectivization.mk_eq_mk_iff' (ZMod 3) _ _ _ _).mpr ⟨1, ?_⟩
            rw [one_smul, hdiff0]
          exact hmk0.trans hP.symm
        · let x : ZMod 3 := 2 * b + 1
          let u : Fin 3 → ZMod 3 := ![x + 1, a, (x + 1) ^ 2]
          let w : Fin 3 → ZMod 3 := ![x, 0, x ^ 2]
          have huw : u - w = ![1, a, b] := by
            ext i
            fin_cases i
            · simp [u, w]
            · simp [u, w]
            · change (2 * b + 1 + 1) ^ 2 - (2 * b + 1) ^ 2 = b
              linear_combination (b + 1) * hchar3
          have hne : u - w ≠ 0 := by
            rw [huw]
            intro h0
            have h1 := congr_fun h0 (0 : Fin 3)
            simp at h1
          refine ⟨u, by simp [parabolicSetZMod3, u], w, by simp [parabolicSetZMod3, w], hne, ?_⟩
          have hmk1 : Projectivization.mk (ZMod 3) (u - w) hne = ψ (a, b) := by
            refine (Projectivization.mk_eq_mk_iff' (ZMod 3) _ _ _ _).mpr ⟨1, ?_⟩
            rw [one_smul, huw]
          exact hmk1.trans hP
    rw [hD_eq, Set.ncard_insert_of_notMem hnotMem (Set.toFinite _),
      Set.ncard_range_of_injective hψ_inj, Nat.card_prod, Nat.card_zmod]
    norm_num
  · intro hall
    let e100 : Fin 3 → ZMod 3 := ![1, 0, 0]
    have he100 : e100 ≠ 0 := by
      intro h0
      have h1 := congr_fun h0 (0 : Fin 3)
      simp [e100] at h1
    let u₁ : Fin 3 → ZMod 3 := ![1, 0, 1]
    let u₂ : Fin 3 → ZMod 3 := ![-1, 0, 1]
    have hu₁ : u₁ ∈ parabolicSetZMod3 := by simp [parabolicSetZMod3, u₁]
    have hu₂ : u₂ ∈ parabolicSetZMod3 := by simp [parabolicSetZMod3, u₂]
    have h20 : (2 : ZMod 3) ≠ 0 := by
      intro h0
      have h10 : (1 : ZMod 3) = 0 := by linear_combination hchar3 - h0
      exact one_ne_zero h10
    have hdiff12 : u₁ - u₂ = (2 : ZMod 3) • e100 := by
      ext i
      fin_cases i
      · simp only [u₁, u₂, e100, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul]
        ring
      · simp [u₁, u₂, e100]
      · simp [u₁, u₂, e100]
    have hne12 : u₁ - u₂ ≠ 0 := by
      rw [hdiff12]
      exact smul_ne_zero h20 he100
    have hPmem : Projectivization.mk (ZMod 3) e100 he100 ∈
        Projectivization.affineDirectionSet (ZMod 3) parabolicSetZMod3 := by
      refine ⟨u₁, hu₁, u₂, hu₂, hne12, ?_⟩
      refine (Projectivization.mk_eq_mk_iff' (ZMod 3) _ _ _ _).mpr ⟨2, ?_⟩
      exact hdiff12.symm
    have hinter_eq : parabolicSetZMod3 ∩
        {w : Fin 3 → ZMod 3 | w - ![0, 0, 1] ∈
          (Projectivization.mk (ZMod 3) e100 he100).submodule} = {u₁, u₂} := by
      ext w
      simp only [Set.mem_inter_iff, parabolicSetZMod3, Set.mem_ofPred_eq,
        Projectivization.submodule_mk, Submodule.mem_span_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨hw2, c, hc⟩
        have hw0 : w 0 = c := by
          have h0 := congr_fun hc 0
          simpa [e100] using h0.symm
        have hw1 : w 1 = 0 := by
          have h1 := congr_fun hc 1
          simpa [e100] using h1.symm
        have hw2_one : w 2 = 1 := by
          have h2 := congr_fun hc 2
          simp only [e100, Matrix.cons_val, Pi.smul_apply, smul_eq_mul, mul_zero,
            Pi.sub_apply] at h2
          exact sub_eq_zero.mp h2.symm
        have hc_sq : c ^ 2 = 1 := by
          rw [← hw0, ← hw2, hw2_one]
        have hfac : (c - 1) * (c + 1) = 0 := by linear_combination hc_sq
        rcases mul_eq_zero.mp hfac with hc1 | hcm1
        · left
          have hc_eq : c = 1 := sub_eq_zero.mp hc1
          ext i
          fin_cases i
          · simp [u₁, hw0, hc_eq]
          · simp [u₁, hw1]
          · simp [u₁, hw2_one]
        · right
          have hc_eq : c = -1 := eq_neg_of_add_eq_zero_left hcm1
          ext i
          fin_cases i
          · simp [u₂, hw0, hc_eq]
          · simp [u₂, hw1]
          · simp [u₂, hw2_one]
      · rintro (rfl | rfl)
        · refine ⟨hu₁, 1, ?_⟩
          ext i
          fin_cases i
          · simp [u₁, e100]
          · simp [u₁, e100]
          · simp [u₁, e100]
        · refine ⟨hu₂, -1, ?_⟩
          ext i
          fin_cases i
          · simp [u₂, e100]
          · simp [u₂, e100]
          · simp [u₂, e100]
    have hu_ne : u₁ ≠ u₂ := by
      intro heq
      exact hne12 (sub_eq_zero.mpr heq)
    have hdvd := hall _ hPmem ![0, 0, 1]
    rw [hinter_eq, Set.ncard_pair hu_ne] at hdvd
    omega

/-- **Sharpness 2 (Hyperplane coset constancy fails without a missing direction in `H₀`)**: in
`Fin 3 → ZMod 3`, `S = (coordPlaneZMod3 : Set (Fin 3 → ZMod 3))` has `S.ncard = 9 = 3 ^ (3 - 1)`
and `Module.finrank (ZMod 3) coordPlaneZMod3 = 2 = 3 - 1`, every projective direction in
`coordPlaneZMod3` lies in `affineDirectionSet (ZMod 3) S`, and the origin coset meets `S` in
`9 ≠ 3 ^ (3 - 2)` points. -/
theorem sharpness_hyperplane_coset_missing_dir_zmod_three :
    (coordPlaneZMod3 : Set (Fin 3 → ZMod 3)).ncard = 9 ∧
      (∀ P : ℙ (ZMod 3) (Fin 3 → ZMod 3), P.submodule ≤ coordPlaneZMod3 →
        P ∈ Projectivization.affineDirectionSet (ZMod 3)
          (coordPlaneZMod3 : Set (Fin 3 → ZMod 3))) ∧
      ((coordPlaneZMod3 : Set (Fin 3 → ZMod 3)) ∩
        {x : Fin 3 → ZMod 3 | x - 0 ∈ coordPlaneZMod3}).ncard = 9 := by
  have hcard : (coordPlaneZMod3 : Set (Fin 3 → ZMod 3)).ncard = 9 := by
    rw [← Nat.card_coe_set_eq]
    have hpow : Nat.card coordPlaneZMod3 = 3 ^ 2 := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod 3) (V := coordPlaneZMod3),
        finrank_coordPlaneZMod3, Nat.card_zmod]
    exact hpow
  refine ⟨hcard, ?_, ?_⟩
  · intro P hle
    induction P using Projectivization.ind with | h v hv =>
    have hvH : v ∈ coordPlaneZMod3 := by
      apply hle
      rw [Projectivization.submodule_mk]
      exact Submodule.mem_span_singleton_self v
    exact ⟨v, hvH, 0, coordPlaneZMod3.zero_mem, by simpa using hv, by simp⟩
  · have hinter : (coordPlaneZMod3 : Set (Fin 3 → ZMod 3)) ∩
        {x : Fin 3 → ZMod 3 | x - 0 ∈ coordPlaneZMod3} =
        (coordPlaneZMod3 : Set (Fin 3 → ZMod 3)) := by
      ext x
      simp
    rw [hinter, hcard]

/-- **Sharpness 3 (Bose–Burton hyperplane-slice bound fails for smaller slice cardinality)**: in
`Fin 4 → ZMod 3` (`n = 4 ≥ 3`), the hyperplane `H₀ = LinearMap.ker (LinearMap.proj 3)` has
dimension `3 = 4 - 1`, and there exists a `1`-dimensional line `T : Set H₀` of size
`T.ncard = 3 < 9 = 3 ^ (4 - 2)` with `(affineDirectionSet (ZMod 3) T).ncard = 1 < 4 = qSum 3 2`. -/
theorem sharpness_bose_burton_slice_card_zmod_three :
    ∃ (H₀ : Submodule (ZMod 3) (Fin 4 → ZMod 3)) (T : Set H₀),
      Module.finrank (ZMod 3) H₀ = 3 ∧
      T.ncard = 3 ∧
      (Projectivization.affineDirectionSet (ZMod 3) T).ncard <
        Projectivization.qSum (Nat.card (ZMod 3)) 2 := by
  let H₀ : Submodule (ZMod 3) (Fin 4 → ZMod 3) :=
    LinearMap.ker (LinearMap.proj (3 : Fin 4))
  have hsurj : Function.Surjective
      (LinearMap.proj (3 : Fin 4) : (Fin 4 → ZMod 3) →ₗ[ZMod 3] ZMod 3) := by
    intro c
    refine ⟨![0, 0, 0, c], ?_⟩
    simp
  have hH₀_dim : Module.finrank (ZMod 3) H₀ = 3 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker
      (LinearMap.proj (3 : Fin 4) : (Fin 4 → ZMod 3) →ₗ[ZMod 3] ZMod 3)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      Module.finrank_fin_fun] at hrn
    change Module.finrank (ZMod 3)
      (LinearMap.ker (LinearMap.proj (3 : Fin 4) : (Fin 4 → ZMod 3) →ₗ[ZMod 3] ZMod 3)) = 3
    omega
  let e₀ : H₀ := ⟨![1, 0, 0, 0], by simp [H₀]⟩
  have he₀ : e₀ ≠ 0 := by
    intro h0
    have hval := congr_fun (congrArg Subtype.val h0) (0 : Fin 4)
    simp [e₀] at hval
  let L : Submodule (ZMod 3) H₀ := Submodule.span (ZMod 3) {e₀}
  refine ⟨H₀, (L : Set H₀), hH₀_dim, ?_, ?_⟩
  · have hbij : (L : Set H₀) = (fun c : ZMod 3 ↦ c • e₀) '' Set.univ := by
      ext x
      simp only [SetLike.mem_coe, L, Submodule.mem_span_singleton, Set.mem_image, Set.mem_univ,
        true_and]
    have hinj : Function.Injective (fun c : ZMod 3 ↦ c • e₀) :=
      smul_left_injective (ZMod 3) he₀
    rw [hbij, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_zmod]
  · have hdir : Projectivization.affineDirectionSet (ZMod 3) (L : Set H₀) =
        {Projectivization.mk (ZMod 3) e₀ he₀} := by
      ext p
      simp only [Set.mem_singleton_iff]
      constructor
      · rintro ⟨u, hu, w, hw, hne, rfl⟩
        have hdiff : u - w ∈ L := L.sub_mem hu hw
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hdiff
        exact (Projectivization.mk_eq_mk_iff' (ZMod 3) _ _ hne he₀).mpr ⟨c, hc⟩
      · rintro rfl
        exact ⟨e₀, Submodule.mem_span_singleton_self e₀, 0, L.zero_mem,
          by simpa using he₀, by simp⟩
    rw [hdir, Set.ncard_singleton, Nat.card_zmod, Projectivization.qSum_succ,
      Projectivization.qSum_one]
    norm_num

/-- **Sharpness 4 (Exact line-intersection one fails at `S.ncard = q ^ (n - 1) - 1` on
`Fin 3 → ZMod 5`)**: puncturing `hyperplaneSetZMod5` at `0` yields a set `S` of size
`24 = 5 ^ (3 - 1) - 1` admitting a non-determined direction `P₀` whose affine line through `0`
meets `S` in `0` points (`≠ 1`). -/
theorem sharpness_non_determined_line_card_zmod_five :
    ∃ (S : Set (Fin 3 → ZMod 5)) (P₀ : ℙ (ZMod 5) (Fin 3 → ZMod 5)),
      S.ncard = 24 ∧
      P₀ ∉ Projectivization.affineDirectionSet (ZMod 5) S ∧
      (S ∩ {w : Fin 3 → ZMod 5 | w - 0 ∈ P₀.submodule}).ncard = 0 := by
  let S : Set (Fin 3 → ZMod 5) := hyperplaneSetZMod5 \ {0}
  let u₀ : Fin 3 → ZMod 5 := ![0, 0, 1]
  have hu₀ : u₀ ≠ 0 := by
    intro h0
    have h2 := congr_fun h0 (2 : Fin 3)
    simp [u₀] at h2
  let P₀ : ℙ (ZMod 5) (Fin 3 → ZMod 5) := Projectivization.mk (ZMod 5) u₀ hu₀
  refine ⟨S, P₀, ?_, ?_, ?_⟩
  · have h0_mem : ({(0 : Fin 3 → ZMod 5)} : Set (Fin 3 → ZMod 5)) ⊆ hyperplaneSetZMod5 := by
      rw [Set.singleton_subset_iff]
      simp [hyperplaneSetZMod5]
    rw [Set.ncard_sdiff h0_mem (Set.toFinite _), ncard_hyperplaneSetZMod5, Set.ncard_singleton]
  · rintro ⟨x, hx, y, hy, hne, hmk⟩
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff (ZMod 5) (x - y) u₀ hne hu₀).mp hmk
    have hc' : (c : ZMod 5) • u₀ = x - y := by simpa [Units.smul_def] using hc
    have h0 : (x - y) 0 = 0 := by simpa [u₀] using (congr_fun hc' 0).symm
    have h1 : (x - y) 1 = 0 := by simpa [u₀] using (congr_fun hc' 1).symm
    have h2 : (x - y) 2 = (c : ZMod 5) := by simpa [u₀] using (congr_fun hc' 2).symm
    have hxH : x 2 = 2 * x 0 + x 1 := hx.1
    have hyH : y 2 = 2 * y 0 + y 1 := hy.1
    have hc_zero : (c : ZMod 5) = 0 := by
      calc (c : ZMod 5) = x 2 - y 2 := h2.symm
        _ = (2 * x 0 + x 1) - (2 * y 0 + y 1) := by rw [hxH, hyH]
        _ = 2 * (x - y) 0 + (x - y) 1 := by
            simp only [Pi.sub_apply]
            ring
        _ = 0 := by
            rw [h0, h1]
            ring
    exact c.ne_zero hc_zero
  · have hemp : S ∩ {w : Fin 3 → ZMod 5 | w - 0 ∈ P₀.submodule} = ∅ := by
      ext w
      simp only [Set.mem_inter_iff, S, Set.mem_sdiff, hyperplaneSetZMod5, Set.mem_ofPred_eq,
        Set.mem_singleton_iff, sub_zero, P₀, Projectivization.submodule_mk,
        Submodule.mem_span_singleton, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨hwH, hw0⟩, c, rfl⟩
      apply hw0
      have hc0 : c = 0 := by simpa [u₀] using hwH
      rw [hc0, zero_smul]
    rw [hemp, Set.ncard_empty]

end GroundProducersAndSharpness

end LinearAlgebra.LinearSet.AffineSliceCount
