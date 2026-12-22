module

public import PaperLib.Algebra.Lie.Abelianization
public import PaperLib.Algebra.Lie.Generation
public import PaperLib.Algebra.Lie.Homology.Capability
public import PaperLib.Algebra.Lie.NilpotentGeneration
public import PaperLib.Algebra.Lie.OuterAction
public import PaperLib.Algebra.Lie.SchurMultiplier.Heisenberg

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.FinCases

/-!
# Central Quotients, Minimal Generation, Schur Bounds, and Capable Lie Algebras

This module develops the general theory of central quotients `L ⧸ LieAlgebra.center R L`,
minimal Lie generating cardinalities, Schur and converse-of-Schur dimension bounds, and capable Lie
algebras:

1. **Minimal number of Lie generators (`LieAlgebra.minGen`) and Burnside's formula**:
   The invariant `LieAlgebra.minGen R L : ℕ` (least `k` with `LieAlgebra.IsGeneratedByCard R L k`,
   or `0` if none exists), attainment on finitely generated modules, congruence under `LieEquiv`,
   monotonicity along surjective Lie homomorphisms, characterizations of `minGen = 0` and
   abelianness when `minGen ≤ 1`, and Burnside's generation rank formula
   `minGen K L = Module.finrank K (L ⧸ derivedSeries K L 1)` for finite-dimensional nilpotent Lie
   algebras over any field `K`.
2. **Moneyhun's Schur bound and Arabyani--Saeedi's converse-of-Schur bound**:
   Over any field `K`, finite-dimensionality of `L ⧸ center K L` of dimension `m` forces
   `derivedSeries K L 1` to be finite-dimensional of dimension at most `m * (m - 1) / 2`
   (`2 * finrank K (derivedSeries K L 1) ≤ m * (m - 1)`), while generation of `L ⧸ center K L` by
   `d` elements together with finite-dimensionality of `derivedSeries K L 1` forces
   `L ⧸ center K L` to be finite-dimensional with
   `finrank K (L ⧸ center K L) ≤ d * finrank K (derivedSeries K L 1)`.
3. **Capable Lie algebras and Heisenberg capability**:
   Using the canonical capability class `LieAlgebra.IsCapable` from
   `PaperLib.Algebra.Lie.Homology.Capability` (re-exported via the compatibility alias
   `LieAlgebra.IsCapable'`), proves non-capability of nontrivial one-generated Lie algebras and the
   capability criterion for `SymplecticHeisenbergLie R m × AbelianLie M` (`1 ≤ m`): capable if and
   only if `m = 1`.

## Main declarations

* `LieAlgebra.minGen`, `LieAlgebra.isGeneratedByCard_minGen`, `LieAlgebra.minGen_le_iff`,
  `LieAlgebra.minGen_congr`, `LieAlgebra.minGen_eq_zero_iff`,
  `LieAlgebra.two_le_minGen_of_not_isLieAbelian`,
  `LieAlgebra.minGen_eq_finrank_quotient_derived`,
  `LieAlgebra.minGen_eq_finrank_sub_finrank_derived`.
* `LieAlgebra.finiteDimensional_derived_of_quotient_center`,
  `LieAlgebra.two_mul_finrank_derived_le_finrank_quotient_center`,
  `LieAlgebra.finiteDimensional_quotient_center_of_derived`,
  `LieAlgebra.finrank_quotient_center_le_mul_finrank_derived`,
  `LieAlgebra.finrank_quotient_center_le_minGen_mul_finrank_derived`.
* `LieAlgebra.IsCapable'` (compatibility alias for `LieAlgebra.IsCapable`),
  `LieAlgebra.not_isCapable_of_nontrivial_of_isGeneratedByCard_one`,
  `LieAlgebra.not_isCapable_heisenberg_prod_of_two_le`,
  `LieAlgebra.isCapable_heisenberg_one_prod_abelianLie`,
  `LieAlgebra.isCapable_heisenberg_prod_abelianLie_iff`.
-/

public section

namespace LieAlgebra

private lemma mkQ_eq_zero_iff_mem {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {I : LieIdeal R L} {x : L} :
    I.mkQ x = 0 ↔ x ∈ I := by
  rw [← LieHom.mem_ker, LieIdeal.mkQ_ker]

private lemma derivedSeries_one_eq_lowerCentralSeries_one {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] :
    derivedSeries R L 1 = LieModule.lowerCentralSeries R L L 1 := by
  rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero,
    LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]

section MinGen

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Every Lie algebra that is finitely generated as an `R`-module is generated as an `R`-Lie
algebra by finitely many elements. -/
theorem exists_isGeneratedByCard_of_moduleFinite [Module.Finite R L] :
    ∃ k : ℕ, IsGeneratedByCard R L k := by
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R) (M := L)
  refine ⟨S.card, ⟨S, le_rfl, ?_⟩⟩
  apply LieSubalgebra.toSubmodule_injective
  rw [LieSubalgebra.top_toSubmodule, eq_top_iff, ← hS]
  exact LieSubalgebra.submodule_span_le_lieSpan

/-- Minimal number of `R`-Lie algebra generators of `L`, defined as the greatest lower bound in `ℕ`
of `{k : ℕ | IsGeneratedByCard R L k}` (equal to `0` when `L` is not finitely generated). -/
noncomputable def minGen : ℕ :=
  sInf {k : ℕ | IsGeneratedByCard R L k}

/-- Unfolding identity for `LieAlgebra.minGen`. -/
theorem minGen_def : minGen R L = sInf {k : ℕ | IsGeneratedByCard R L k} := by
  rfl

variable {R L}

/-- If `L` admits some finite generating set, `minGen R L` is attained as a generating cardinality.
-/
theorem isGeneratedByCard_minGen_of_exists (h : ∃ k : ℕ, IsGeneratedByCard R L k) :
    IsGeneratedByCard R L (minGen R L) := by
  obtain ⟨k, hk⟩ := h
  exact Nat.sInf_mem (s := {n : ℕ | IsGeneratedByCard R L n}) ⟨k, hk⟩

/-- When `L` is finitely generated as an `R`-module, `L` is generated by `minGen R L` elements. -/
theorem isGeneratedByCard_minGen [Module.Finite R L] :
    IsGeneratedByCard R L (minGen R L) :=
  isGeneratedByCard_minGen_of_exists (exists_isGeneratedByCard_of_moduleFinite R L)

/-- Any finite generating cardinality `k` of `L` bounds `minGen R L` from above. -/
theorem minGen_le_of_isGeneratedByCard {k : ℕ} (hk : IsGeneratedByCard R L k) :
    minGen R L ≤ k :=
  Nat.sInf_le hk

/-- For a module-finite Lie algebra `L`, `minGen R L ≤ k` if and only if `L` is generated by at
most `k` elements. -/
@[simp]
theorem minGen_le_iff [Module.Finite R L] {k : ℕ} :
    minGen R L ≤ k ↔ IsGeneratedByCard R L k :=
  ⟨fun h ↦ (isGeneratedByCard_minGen (R := R) (L := L)).mono h, minGen_le_of_isGeneratedByCard⟩

/-- Minimal generation rank is invariant under Lie algebra equivalences. -/
theorem minGen_congr {L' : Type*} [LieRing L'] [LieAlgebra R L'] (e : L ≃ₗ⁅R⁆ L') :
    minGen R L = minGen R L' := by
  simp only [minGen_def, isGeneratedByCard_congr e]

/-- Minimal generation rank does not increase along surjective Lie algebra homomorphisms out of a
module-finite source. -/
theorem minGen_le_of_surjective [Module.Finite R L] {L' : Type*} [LieRing L'] [LieAlgebra R L']
    (f : L →ₗ⁅R⁆ L') (hf : Function.Surjective f) :
    minGen R L' ≤ minGen R L :=
  minGen_le_of_isGeneratedByCard ((isGeneratedByCard_minGen (R := R) (L := L)).of_surjective f hf)

private lemma subsingleton_iff_isGeneratedByCard_zero :
    Subsingleton L ↔ IsGeneratedByCard R L 0 := by
  constructor
  · intro hsub
    refine ⟨∅, le_rfl, eq_top_iff.mpr fun x _ ↦ ?_⟩
    rw [Subsingleton.elim x 0]
    exact zero_mem _
  · rintro ⟨S, hcard, hspan⟩
    have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    rw [hS, Finset.coe_empty] at hspan
    have hbot : LieSubalgebra.lieSpan R L (∅ : Set L) = ⊥ :=
      eq_bot_iff.mpr (LieSubalgebra.lieSpan_le.mpr (Set.empty_subset _))
    rw [hbot] at hspan
    refine ⟨fun x y ↦ ?_⟩
    have hx : x ∈ (⊥ : LieSubalgebra R L) := hspan ▸ LieSubalgebra.mem_top x
    have hy : y ∈ (⊥ : LieSubalgebra R L) := hspan ▸ LieSubalgebra.mem_top y
    have hx0 : x = 0 := (LieSubalgebra.mem_bot (R := R) (L := L) (x := x)).mp hx
    have hy0 : y = 0 := (LieSubalgebra.mem_bot (R := R) (L := L) (x := y)).mp hy
    rw [hx0, hy0]

/-- A subsingleton Lie algebra has `minGen R L = 0`. -/
@[simp]
theorem minGen_eq_zero_of_subsingleton [Subsingleton L] : minGen R L = 0 :=
  Nat.eq_zero_of_le_zero
    (minGen_le_of_isGeneratedByCard (subsingleton_iff_isGeneratedByCard_zero.mp inferInstance))

/-- For a module-finite Lie algebra `L`, `minGen R L = 0` if and only if `L` is a subsingleton. -/
theorem minGen_eq_zero_iff [Module.Finite R L] :
    minGen R L = 0 ↔ Subsingleton L := by
  constructor
  · intro h0
    exact subsingleton_iff_isGeneratedByCard_zero.mpr
      (h0 ▸ isGeneratedByCard_minGen (R := R) (L := L))
  · intro hsub
    exact @minGen_eq_zero_of_subsingleton R L _ _ _ hsub

/-- Any Lie algebra generated by at most one element is abelian. -/
theorem isLieAbelian_of_isGeneratedByCard_one (h : IsGeneratedByCard R L 1) :
    IsLieAbelian L := by
  obtain ⟨S, hcard, hspan⟩ := h
  have hex : ∃ x : L, (S : Set L) ⊆ {x} := by
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨0, by simp⟩
    · have h1 : S.card = 1 := le_antisymm hcard (Finset.card_pos.mpr ⟨x, hx⟩)
      obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp h1
      exact ⟨y, by simp⟩
  obtain ⟨x, hxS⟩ := hex
  let H : LieSubalgebra R L :=
    { toSubmodule := R ∙ x
      lie_mem' := by
        intro a b ha hb
        change a ∈ R ∙ x at ha
        change b ∈ R ∙ x at hb
        rw [Submodule.mem_span_singleton] at ha hb
        rcases ha with ⟨r, rfl⟩
        rcases hb with ⟨s, rfl⟩
        change ⁅r • x, s • x⁆ ∈ R ∙ x
        simp }
  have htop : (⊤ : LieSubalgebra R L) ≤ H := by
    rw [← hspan]
    exact LieSubalgebra.lieSpan_le.mpr
      (hxS.trans (Set.singleton_subset_iff.mpr (Submodule.mem_span_singleton_self x)))
  refine ⟨fun a b ↦ ?_⟩
  have ha : a ∈ R ∙ x := htop (LieSubalgebra.mem_top a)
  have hb : b ∈ R ∙ x := htop (LieSubalgebra.mem_top b)
  rw [Submodule.mem_span_singleton] at ha hb
  rcases ha with ⟨r, rfl⟩
  rcases hb with ⟨s, rfl⟩
  simp

/-- Every non-abelian module-finite Lie algebra requires at least two generators. -/
theorem two_le_minGen_of_not_isLieAbelian [Module.Finite R L] (h : ¬ IsLieAbelian L) :
    2 ≤ minGen R L := by
  by_contra hlt
  have hle : minGen R L ≤ 1 := by omega
  exact h (isLieAbelian_of_isGeneratedByCard_one (minGen_le_iff.mp hle))

end MinGen

section BurnsideGeneration

variable (K : Type*) [Field K]

/-- For a finite-dimensional abelian Lie algebra over a field `K`, the minimal number of Lie
generators equals the vector-space dimension `Module.finrank K A`. -/
theorem minGen_eq_finrank_of_isLieAbelian (A : Type*) [LieRing A] [LieAlgebra K A]
    [IsLieAbelian A] [FiniteDimensional K A] :
    minGen K A = Module.finrank K A := by
  classical
  apply le_antisymm
  · let b := Module.finBasis K A
    let S : Finset A := Finset.univ.image b
    refine minGen_le_of_isGeneratedByCard ⟨S, ?_, ?_⟩
    · exact Finset.card_image_le.trans (by simp)
    · apply LieSubalgebra.toSubmodule_injective
      rw [LieSubalgebra.top_toSubmodule, eq_top_iff]
      have hb : Submodule.span K (Set.range b) = ⊤ := b.span_eq
      rw [← hb]
      have hset : (S : Set A) = Set.range b := by simp [S]
      rw [← hset]
      exact LieSubalgebra.submodule_span_le_lieSpan
  · obtain ⟨S, hcard, hspan⟩ := isGeneratedByCard_minGen (R := K) (L := A)
    let H : LieSubalgebra K A :=
      { toSubmodule := Submodule.span K (S : Set A)
        lie_mem' := by
          intro a b _ _
          change ⁅a, b⁆ ∈ Submodule.span K (S : Set A)
          rw [LieModule.IsTrivial.trivial a b]
          exact zero_mem _ }
    have hle : (⊤ : LieSubalgebra K A) ≤ H := by
      rw [← hspan]
      exact LieSubalgebra.lieSpan_le.mpr Submodule.subset_span
    have htop : Submodule.span K (S : Set A) = ⊤ :=
      top_unique fun x hx ↦ hle hx
    have hfr : Module.finrank K A ≤ S.card := by
      rw [← finrank_top, ← htop]
      exact finrank_span_finset_le_card S
    exact hfr.trans hcard

/-- **Burnside's generation rank formula for nilpotent Lie algebras**: for any finite-dimensional
nilpotent Lie algebra `L` over a field `K`, the minimal number of Lie generators equals the
dimension of the abelianization `L ⧸ derivedSeries K L 1`. -/
theorem minGen_eq_finrank_quotient_derived (L : Type*) [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [LieRing.IsNilpotent L] :
    minGen K L = Module.finrank K (L ⧸ derivedSeries K L 1) := by
  classical
  apply le_antisymm
  · let Q := L ⧸ derivedSeries K L 1
    let b := Module.finBasis K Q
    let liftFn : Fin (Module.finrank K Q) → L :=
      fun i ↦ Function.surjInv (derivedSeries K L 1).surjective_mkQ (b i)
    let S : Finset L := Finset.univ.image liftFn
    refine minGen_le_of_isGeneratedByCard ⟨S, ?_, ?_⟩
    · exact Finset.card_image_le.trans (by simp [Q])
    · apply LieSubalgebra.lieSpan_eq_top_of_sup_lowerCentralSeries_one_eq_top
      rw [← derivedSeries_one_eq_lowerCentralSeries_one, eq_top_iff]
      intro x _
      let q : Q := (derivedSeries K L 1).mkQ x
      have hq : q ∈ Submodule.span K (Set.range b) := by
        rw [b.span_eq]
        trivial
      let π : L →ₗ[K] Q := (derivedSeries K L 1).toSubmodule.mkQ
      have hmk_eq : ∀ y : L, (derivedSeries K L 1).mkQ y = π y := fun _ ↦ rfl
      have hrange : Set.range b = π '' (S : Set L) := by
        ext u
        simp only [S, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range,
          Set.mem_image]
        constructor
        · rintro ⟨i, rfl⟩
          refine ⟨liftFn i, ⟨i, rfl⟩, ?_⟩
          rw [← hmk_eq]
          exact Function.surjInv_eq (derivedSeries K L 1).surjective_mkQ (b i)
        · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
          refine ⟨i, ?_⟩
          rw [← hmk_eq]
          exact (Function.surjInv_eq (derivedSeries K L 1).surjective_mkQ (b i)).symm
      rw [hrange, ← Submodule.map_span] at hq
      rcases Submodule.mem_map.mp hq with ⟨s, hs, hsx⟩
      refine Submodule.mem_sup.mpr ⟨s, hs, x - s, ?_, add_sub_cancel s x⟩
      have hker : (derivedSeries K L 1).mkQ (x - s) = 0 := by
        rw [map_sub, hmk_eq x, hmk_eq s, hsx]
        exact sub_self q
      exact mkQ_eq_zero_iff_mem.mp hker
  · have hAb : minGen K (LieAlgebra.Abelianization K L) =
        Module.finrank K (LieAlgebra.Abelianization K L) :=
      minGen_eq_finrank_of_isLieAbelian K (LieAlgebra.Abelianization K L)
    have hsurj : minGen K (LieAlgebra.Abelianization K L) ≤ minGen K L :=
      minGen_le_of_surjective (LieAlgebra.Abelianization.mk K L)
        (LieAlgebra.Abelianization.mk_surjective K L)
    have hfr : Module.finrank K (LieAlgebra.Abelianization K L) =
        Module.finrank K (L ⧸ derivedSeries K L 1) := rfl
    omega

/-- For a finite-dimensional nilpotent Lie algebra `L` over a field `K`,
`minGen K L = finrank K L - finrank K (derivedSeries K L 1)`. -/
theorem minGen_eq_finrank_sub_finrank_derived (L : Type*) [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [LieRing.IsNilpotent L] :
    minGen K L = Module.finrank K L - Module.finrank K (derivedSeries K L 1) := by
  rw [minGen_eq_finrank_quotient_derived]
  have h := Submodule.finrank_quotient_add_finrank (derivedSeries K L 1).toSubmodule
  have hq : Module.finrank K (L ⧸ (derivedSeries K L 1).toSubmodule) =
      Module.finrank K (L ⧸ derivedSeries K L 1) := rfl
  have hd : Module.finrank K ↥(derivedSeries K L 1).toSubmodule =
      Module.finrank K (derivedSeries K L 1) := rfl
  omega

end BurnsideGeneration

section SchurAndConverseBounds

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

private lemma derived_le_span_strict_pairs {m : ℕ}
    (b : Module.Basis (Fin m) K (L ⧸ center K L))
    (g : Fin m → L) (hg : ∀ i, (center K L).mkQ (g i) = b i) :
    (derivedSeries K L 1).toSubmodule ≤
      Submodule.span K
        (Set.range fun p : {ij : Fin m × Fin m // ij.1 < ij.2} ↦ ⁅g p.val.1, g p.val.2⁆) := by
  let P := Submodule.span K
    (Set.range fun p : {ij : Fin m × Fin m // ij.1 < ij.2} ↦ ⁅g p.val.1, g p.val.2⁆)
  have hpair : ∀ i j : Fin m, ⁅g i, g j⁆ ∈ P := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact Submodule.subset_span ⟨⟨(i, j), hij⟩, rfl⟩
    · simp
    · rw [← lie_skew]
      exact neg_mem (Submodule.subset_span ⟨⟨(j, i), hji⟩, rfl⟩)
  have hdecomp : ∀ x : L, x - ∑ i : Fin m, b.repr ((center K L).mkQ x) i • g i ∈ center K L := by
    intro x
    apply mkQ_eq_zero_iff_mem.mp
    rw [map_sub, map_sum]
    have hsum : ∑ i : Fin m, (center K L).mkQ (b.repr ((center K L).mkQ x) i • g i) =
        (center K L).mkQ x := by
      trans ∑ i : Fin m, b.repr ((center K L).mkQ x) i • b i
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, hg i]
      · exact b.sum_repr ((center K L).mkQ x)
    rw [hsum, sub_self]
  rw [derivedSeries_one_eq_lowerCentralSeries_one, LieModule.lowerCentralSeries_succ,
    LieModule.lowerCentralSeries_zero, LieSubmodule.lieIdeal_oper_eq_linear_span',
    Submodule.span_le]
  rintro _ ⟨x, -, y, -, rfl⟩
  let zx := x - ∑ i : Fin m, b.repr ((center K L).mkQ x) i • g i
  let zy := y - ∑ j : Fin m, b.repr ((center K L).mkQ y) j • g j
  have hzx : zx ∈ center K L := hdecomp x
  have hzy : zy ∈ center K L := hdecomp y
  have hx_eq : x = (∑ i : Fin m, b.repr ((center K L).mkQ x) i • g i) + zx := by simp [zx]
  have hy_eq : y = (∑ j : Fin m, b.repr ((center K L).mkQ y) j • g j) + zy := by simp [zy]
  rw [hx_eq, hy_eq, add_lie, lie_add, lie_add]
  have hz1 : ⁅∑ i : Fin m, b.repr ((center K L).mkQ x) i • g i, zy⁆ = 0 := hzy _
  have hz2 : ⁅zx, ∑ j : Fin m, b.repr ((center K L).mkQ y) j • g j⁆ = 0 := by
    rw [← lie_skew, hzx _, neg_zero]
  have hz3 : ⁅zx, zy⁆ = 0 := hzy zx
  rw [hz1, hz2, hz3, add_zero, add_zero, add_zero]
  have hsum_left : ∀ (s : Finset (Fin m)) (w : L),
      (∀ i : Fin m, ⁅g i, w⁆ ∈ P) →
      ⁅∑ i ∈ s, b.repr ((center K L).mkQ x) i • g i, w⁆ ∈ P := by
    intro s w hw
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s _ ih =>
      rw [Finset.sum_cons, add_lie, smul_lie]
      exact add_mem (Submodule.smul_mem P _ (hw i)) ih
  refine hsum_left Finset.univ _ fun i ↦ ?_
  induction (Finset.univ : Finset (Fin m)) using Finset.cons_induction with
  | empty => simp
  | cons j s _ ih =>
    rw [Finset.sum_cons, lie_add, lie_smul]
    exact add_mem (Submodule.smul_mem P _ (hpair i j)) ih

private lemma two_mul_card_strict_pairs (m : ℕ) :
    2 * Fintype.card {ij : Fin m × Fin m // ij.1 < ij.2} = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ n ih =>
    have hcard : Fintype.card {ij : Fin (n + 1) × Fin (n + 1) // ij.1 < ij.2} =
        Fintype.card {ij : Fin n × Fin n // ij.1 < ij.2} + n := by
      classical
      let emb1 : {ij : Fin n × Fin n // ij.1 < ij.2} ↪
          {ij : Fin (n + 1) × Fin (n + 1) // ij.1 < ij.2} :=
        ⟨fun p ↦ ⟨(p.val.1.castSucc, p.val.2.castSucc), Fin.castSucc_lt_castSucc_iff.mpr
            p.property⟩,
          fun p q h ↦ by
            apply Subtype.ext
            apply Prod.ext
            · exact Fin.castSucc_injective _ (congrArg (fun z ↦ z.val.1) h)
            · exact Fin.castSucc_injective _ (congrArg (fun z ↦ z.val.2) h)⟩
      let emb2 : Fin n ↪ {ij : Fin (n + 1) × Fin (n + 1) // ij.1 < ij.2} :=
        ⟨fun i ↦ ⟨(i.castSucc, Fin.last n), Fin.castSucc_lt_last i⟩,
          fun i j h ↦ Fin.castSucc_injective _ (congrArg (fun z ↦ z.val.1) h)⟩
      let eSum : {ij : Fin n × Fin n // ij.1 < ij.2} ⊕ Fin n ≃
          {ij : Fin (n + 1) × Fin (n + 1) // ij.1 < ij.2} :=
        Equiv.ofBijective (Sum.elim emb1 emb2) ⟨by
          rintro (p | i) (q | j) h
          · exact congrArg Sum.inl (emb1.injective h)
          · exfalso
            exact (Fin.castSucc_lt_last p.val.2).ne (congrArg (fun z ↦ z.val.2) h)
          · exfalso
            exact (Fin.castSucc_lt_last q.val.2).ne (congrArg (fun z ↦ z.val.2) h).symm
          · exact congrArg Sum.inr (emb2.injective h), by
          rintro ⟨⟨a, b⟩, hab⟩
          rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
          · have ha : a < Fin.last n := hab.trans (Fin.castSucc_lt_last b')
            obtain ⟨a', rfl⟩ := Fin.eq_castSucc_of_ne_last ha.ne
            exact ⟨Sum.inl ⟨(a', b'), Fin.castSucc_lt_castSucc_iff.mp hab⟩, rfl⟩
          · obtain ⟨a', rfl⟩ := Fin.eq_castSucc_of_ne_last hab.ne
            exact ⟨Sum.inr a', rfl⟩⟩
      have hc := Fintype.card_congr eSum
      rw [Fintype.card_sum, Fintype.card_fin] at hc
      exact hc.symm
    rw [hcard, Nat.mul_add, ih]
    cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      ring

/-- **Schur's theorem for Lie algebras**: if `L ⧸ center K L` is finite-dimensional over `K`,
then `derivedSeries K L 1` is finite-dimensional over `K`. -/
theorem finiteDimensional_derived_of_quotient_center
    [FiniteDimensional K (L ⧸ center K L)] :
    FiniteDimensional K (derivedSeries K L 1) := by
  classical
  let b := Module.finBasis K (L ⧸ center K L)
  let g := fun i ↦ Function.surjInv (center K L).surjective_mkQ (b i)
  have hg : ∀ i, (center K L).mkQ (g i) = b i :=
    fun i ↦ Function.surjInv_eq (center K L).surjective_mkQ (b i)
  have hle := derived_le_span_strict_pairs b g hg
  let S : Finset L := Finset.univ.image
    (fun p : {ij : Fin (Module.finrank K (L ⧸ center K L)) ×
        Fin (Module.finrank K (L ⧸ center K L)) // ij.1 < ij.2} ↦ ⁅g p.val.1, g p.val.2⁆)
  have hfg : (Submodule.span K (S : Set L)).FG := Submodule.fg_span (Finset.finite_toSet S)
  have hfin : FiniteDimensional K (Submodule.span K (S : Set L)) :=
    Module.Finite.iff_fg.mpr hfg
  have hsub : (derivedSeries K L 1).toSubmodule ≤ Submodule.span K (S : Set L) := by
    simpa [S] using hle
  exact FiniteDimensional.of_injective (Submodule.inclusion hsub)
    (Submodule.inclusion_injective hsub)

/-- **Moneyhun's bound**: if `L ⧸ center K L` is finite-dimensional of dimension `m`, then
`2 * finrank K (derivedSeries K L 1) ≤ m * (m - 1)`. -/
theorem two_mul_finrank_derived_le_finrank_quotient_center
    [FiniteDimensional K (L ⧸ center K L)] :
    2 * Module.finrank K (derivedSeries K L 1) ≤
      Module.finrank K (L ⧸ center K L) * (Module.finrank K (L ⧸ center K L) - 1) := by
  classical
  let b := Module.finBasis K (L ⧸ center K L)
  let g := fun i ↦ Function.surjInv (center K L).surjective_mkQ (b i)
  have hg : ∀ i, (center K L).mkQ (g i) = b i :=
    fun i ↦ Function.surjInv_eq (center K L).surjective_mkQ (b i)
  have hle := derived_le_span_strict_pairs b g hg
  let idx := {ij : Fin (Module.finrank K (L ⧸ center K L)) ×
      Fin (Module.finrank K (L ⧸ center K L)) // ij.1 < ij.2}
  let S : Finset L := Finset.univ.image (fun p : idx ↦ ⁅g p.val.1, g p.val.2⁆)
  have hsub : (derivedSeries K L 1).toSubmodule ≤ Submodule.span K (S : Set L) := by
    simpa [S] using hle
  have hfd : FiniteDimensional K (Submodule.span K (S : Set L)) :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span (Finset.finite_toSet S))
  have hfdD : FiniteDimensional K (derivedSeries K L 1) :=
    finiteDimensional_derived_of_quotient_center
  have h1 : Module.finrank K ↥(derivedSeries K L 1).toSubmodule ≤
      Module.finrank K (Submodule.span K (S : Set L)) :=
    Submodule.finrank_mono hsub
  have h1' : Module.finrank K (derivedSeries K L 1) ≤
      Module.finrank K (Submodule.span K (S : Set L)) := h1
  have h2 : Module.finrank K (Submodule.span K (S : Set L)) ≤ S.card :=
    finrank_span_finset_le_card S
  have h3 : S.card ≤ Fintype.card idx := Finset.card_image_le
  have h4 : 2 * Fintype.card idx =
      Module.finrank K (L ⧸ center K L) * (Module.finrank K (L ⧸ center K L) - 1) :=
    two_mul_card_strict_pairs (Module.finrank K (L ⧸ center K L))
  omega

private noncomputable def commutatorTupleFromQuotient
    (S : Finset (L ⧸ center K L)) :
    (L ⧸ center K L) →ₗ[K] (S → derivedSeries K L 1) := by
  let g : S → L := fun s ↦ Function.surjInv (center K L).surjective_mkQ s.val
  let Φ : L →ₗ[K] (S → derivedSeries K L 1) :=
    { toFun := fun y s ↦ ⟨⁅y, g s⁆, by
        rw [derivedSeries_one_eq_lowerCentralSeries_one, LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top y) (LieSubmodule.mem_top (g s))⟩
      map_add' := fun y₁ y₂ ↦ by ext s; simp
      map_smul' := fun r y ↦ by ext s; simp }
  have hker : (center K L).toSubmodule ≤ LinearMap.ker Φ := by
    intro z hz
    ext s
    change ⁅z, g s⁆ = 0
    rw [← lie_skew, hz (g s), neg_zero]
  exact (center K L).toSubmodule.liftQ Φ hker

private lemma commutatorTupleFromQuotient_injective
    {S : Finset (L ⧸ center K L)}
    (hspan : LieSubalgebra.lieSpan K (L ⧸ center K L) (S : Set (L ⧸ center K L)) = ⊤) :
    Function.Injective (commutatorTupleFromQuotient (K := K) (L := L) S) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro q hq
  obtain ⟨y, rfl⟩ := (center K L).toSubmodule.mkQ_surjective q
  have hy_ker : ∀ s : S, ⁅y, Function.surjInv (center K L).surjective_mkQ s.val⁆ = 0 := by
    intro s
    exact Subtype.ext_iff.mp (congrFun hq s)
  let C : LieSubalgebra K (L ⧸ center K L) :=
    (TauCeti.lieAnnihilator K L y).map (center K L).mkQ
  have hsub : (S : Set (L ⧸ center K L)) ⊆ (C : Set (L ⧸ center K L)) := by
    intro u hu
    refine ⟨Function.surjInv (center K L).surjective_mkQ u, ?_,
      Function.surjInv_eq (center K L).surjective_mkQ u⟩
    change Function.surjInv (center K L).surjective_mkQ u ∈ TauCeti.lieAnnihilator K L y
    rw [TauCeti.mem_lieAnnihilator, ← lie_skew, hy_ker ⟨u, hu⟩, neg_zero]
  have htop : (⊤ : LieSubalgebra K (L ⧸ center K L)) ≤ C := by
    rw [← hspan]
    exact LieSubalgebra.lieSpan_le.mpr hsub
  have hyZ : y ∈ center K L := by
    intro x
    have hxC : (center K L).mkQ x ∈ C := htop (LieSubalgebra.mem_top _)
    rcases hxC with ⟨x', hx', hmk⟩
    have hmk' : (center K L).mkQ x' = (center K L).mkQ x := hmk
    have hdiff : x - x' ∈ center K L := by
      apply mkQ_eq_zero_iff_mem.mp
      rw [map_sub, hmk', sub_self]
    have hx'm : x' ∈ TauCeti.lieAnnihilator K L y := hx'
    have hx'y : ⁅x', y⁆ = 0 := (TauCeti.mem_lieAnnihilator (R := K) (L := L)).mp hx'm
    have hxy : ⁅x - x', y⁆ + ⁅x', y⁆ = ⁅x, y⁆ := by
      rw [← add_lie, sub_add_cancel]
    rw [← hxy, hx'y, add_zero, ← lie_skew, hdiff y, neg_zero]
  exact (Submodule.Quotient.mk_eq_zero _).mpr hyZ

/-- **Converse of Schur's theorem for Lie algebras (finiteness)**: if `L ⧸ center K L` is finitely
generated as a `K`-Lie algebra and `derivedSeries K L 1` is finite-dimensional over `K`, then
`L ⧸ center K L` is finite-dimensional over `K`. -/
theorem finiteDimensional_quotient_center_of_derived {d : ℕ}
    (hg : IsGeneratedByCard K (L ⧸ center K L) d)
    [FiniteDimensional K (derivedSeries K L 1)] :
    FiniteDimensional K (L ⧸ center K L) := by
  obtain ⟨S, -, hspan⟩ := hg
  exact FiniteDimensional.of_injective (commutatorTupleFromQuotient S)
    (commutatorTupleFromQuotient_injective hspan)

/-- **Arabyani--Saeedi inequality**: if `L ⧸ center K L` is generated by at most `d` elements and
`derivedSeries K L 1` is finite-dimensional over `K`, then
`finrank K (L ⧸ center K L) ≤ d * finrank K (derivedSeries K L 1)`. -/
theorem finrank_quotient_center_le_mul_finrank_derived {d : ℕ}
    (hg : IsGeneratedByCard K (L ⧸ center K L) d)
    [FiniteDimensional K (derivedSeries K L 1)] :
    Module.finrank K (L ⧸ center K L) ≤ d * Module.finrank K (derivedSeries K L 1) := by
  obtain ⟨S, hcard, hspan⟩ := hg
  have hle := LinearMap.finrank_le_finrank_of_injective
    (f := commutatorTupleFromQuotient (K := K) (L := L) S)
    (commutatorTupleFromQuotient_injective hspan)
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    smul_eq_mul] at hle
  exact hle.trans (Nat.mul_le_mul_right _ hcard)

/-- For any finite-dimensional Lie algebra `L` over a field `K`,
`finrank K (L ⧸ center K L) ≤ minGen K (L ⧸ center K L) * finrank K (derivedSeries K L 1)`. -/
theorem finrank_quotient_center_le_minGen_mul_finrank_derived [FiniteDimensional K L] :
    Module.finrank K (L ⧸ center K L) ≤
      minGen K (L ⧸ center K L) * Module.finrank K (derivedSeries K L 1) :=
  finrank_quotient_center_le_mul_finrank_derived
    (isGeneratedByCard_minGen (R := K) (L := L ⧸ center K L))

end SchurAndConverseBounds

section Capability

universe u v

/-- Compatibility alias for `LieAlgebra.IsCapable`. -/
abbrev IsCapable' (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L] : Prop :=
  IsCapable R L

/-- Compatibility alias for `LieAlgebra.IsCapable.exists_quotient_center`. -/
theorem IsCapable'.exists_quotient_center {R : Type u} {L : Type v}
    {instR : CommRing R} {instL : LieRing L} {instA : LieAlgebra R L}
    [self : IsCapable' R L] :
    ∃ (E : Type v) (_ : LieRing E) (_ : LieAlgebra R E), Nonempty ((E ⧸ center R E) ≃ₗ⁅R⁆ L) :=
  IsCapable.exists_quotient_center (self := self)

/-- Compatibility alias for `LieAlgebra.IsCapable.of_lieEquiv`. -/
theorem IsCapable'.of_lieEquiv {R : Type u} {L L' : Type v} [CommRing R]
    [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']
    (h : IsCapable' R L) (e : L ≃ₗ⁅R⁆ L') : IsCapable' R L' :=
  IsCapable.of_lieEquiv h e

/-- Compatibility alias for `LieAlgebra.IsCapable.quotient_center`. -/
theorem IsCapable'.quotient_center (R : Type u) (L : Type v) [CommRing R] [LieRing L]
    [LieAlgebra R L] : IsCapable' R (L ⧸ center R L) :=
  IsCapable.quotient_center R L

/-- No nontrivial one-generated Lie algebra is capable. -/
theorem not_isCapable_of_nontrivial_of_isGeneratedByCard_one
    {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L] [Nontrivial L]
    (hg : IsGeneratedByCard R L 1) : ¬ IsCapable R L := by
  rintro ⟨⟨E, _, _, ⟨φ⟩⟩⟩
  have hgE : IsGeneratedByCard R (E ⧸ center R E) 1 :=
    (isGeneratedByCard_congr φ.symm).mp hg
  obtain ⟨S, hcard, hspan⟩ := hgE
  have hex : ∃ q : E ⧸ center R E, (S : Set (E ⧸ center R E)) ⊆ {q} := by
    rcases S.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
    · exact ⟨0, by simp⟩
    · have h1 : S.card = 1 := le_antisymm hcard (Finset.card_pos.mpr ⟨q, hq⟩)
      obtain ⟨q', rfl⟩ := Finset.card_eq_one.mp h1
      exact ⟨q', by simp⟩
  obtain ⟨q, hqS⟩ := hex
  obtain ⟨x, rfl⟩ := (center R E).surjective_mkQ q
  let H : LieSubalgebra R (E ⧸ center R E) :=
    { toSubmodule := R ∙ (center R E).mkQ x
      lie_mem' := by
        intro a b ha hb
        change a ∈ R ∙ (center R E).mkQ x at ha
        change b ∈ R ∙ (center R E).mkQ x at hb
        rw [Submodule.mem_span_singleton] at ha hb
        rcases ha with ⟨r, rfl⟩
        rcases hb with ⟨s, rfl⟩
        change ⁅r • (center R E).mkQ x, s • (center R E).mkQ x⁆ ∈ R ∙ (center R E).mkQ x
        simp }
  have htop : (⊤ : LieSubalgebra R (E ⧸ center R E)) ≤ H := by
    rw [← hspan]
    exact LieSubalgebra.lieSpan_le.mpr
      (hqS.trans (Set.singleton_subset_iff.mpr (Submodule.mem_span_singleton_self _)))
  have hdecomp : ∀ w : E, ∃ r : R, w - r • x ∈ center R E := by
    intro w
    have hw : (center R E).mkQ w ∈ R ∙ (center R E).mkQ x := htop (LieSubalgebra.mem_top _)
    rcases Submodule.mem_span_singleton.mp hw with ⟨r, hr⟩
    refine ⟨r, mkQ_eq_zero_iff_mem.mp ?_⟩
    rw [map_sub, map_smul, hr, sub_self]
  have hZtop : center R E = ⊤ := by
    rw [eq_top_iff]
    intro b _ a
    obtain ⟨ra, hra⟩ := hdecomp a
    obtain ⟨rb, hrb⟩ := hdecomp b
    have ha_eq : a = ra • x + (a - ra • x) := by abel
    have hb_eq : b = rb • x + (b - rb • x) := by abel
    rw [ha_eq, hb_eq, add_lie, lie_add, lie_add]
    have h1 : ⁅ra • x, b - rb • x⁆ = 0 := hrb (ra • x)
    have h2 : ⁅a - ra • x, rb • x⁆ = 0 := by rw [← lie_skew, hra (rb • x), neg_zero]
    have h3 : ⁅a - ra • x, b - rb • x⁆ = 0 := hrb (a - ra • x)
    rw [h1, h2, h3]
    simp
  obtain ⟨u, v, huv⟩ := exists_pair_ne L
  apply huv
  apply φ.symm.injective
  obtain ⟨eu, heu⟩ := (center R E).surjective_mkQ (φ.symm u)
  obtain ⟨ev, hev⟩ := (center R E).surjective_mkQ (φ.symm v)
  have hdiff : eu - ev ∈ center R E := by rw [hZtop]; trivial
  have hmk : (center R E).mkQ eu = (center R E).mkQ ev := by
    rw [← sub_eq_zero, ← map_sub]
    exact mkQ_eq_zero_iff_mem.mpr hdiff
  change φ.symm u = φ.symm v
  rw [← heu, ← hev, hmk]

/-- **Non-capability of higher Heisenberg products (`m ≥ 2`)**: over any nontrivial commutative
ring `R`, `SymplecticHeisenbergLie R m × A` is not capable for any `2 ≤ m` and any abelian
`R`-Lie algebra `A`. -/
theorem not_isCapable_heisenberg_prod_of_two_le {R : Type u} [CommRing R] [Nontrivial R]
    {m : ℕ} (hm : 2 ≤ m) (A : Type v) [LieRing A] [LieAlgebra R A] [IsLieAbelian A] :
    ¬ IsCapable R (SymplecticHeisenbergLie R m × A) := by
  classical
  rintro ⟨⟨E, _, _, ⟨φ⟩⟩⟩
  let i0 : Fin (2 * m) := ⟨0, by omega⟩
  let i1 : Fin (2 * m) := ⟨1, by omega⟩
  let i2 : Fin (2 * m) := ⟨2, by omega⟩
  let i3 : Fin (2 * m) := ⟨3, by omega⟩
  have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have hi02 : i0 ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp [i0, i2] at this; omega
  have hi03 : i0 ≠ i3 := by intro h; have := congrArg Fin.val h; dsimp [i0, i3] at this; omega
  have hi12 : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
  have hi13 : i1 ≠ i3 := by intro h; have := congrArg Fin.val h; dsimp [i1, i3] at this; omega
  let p₀ : SymplecticHeisenbergLie R m × A := (⟨Pi.single i0 1, 0⟩, 0)
  let q₀ : SymplecticHeisenbergLie R m × A := (⟨Pi.single i1 1, 0⟩, 0)
  let p₁ : SymplecticHeisenbergLie R m × A := (⟨Pi.single i2 1, 0⟩, 0)
  let q₁ : SymplecticHeisenbergLie R m × A := (⟨Pi.single i3 1, 0⟩, 0)
  let zBar : SymplecticHeisenbergLie R m × A := (⟨0, 1⟩, 0)
  have hsymp01 : SymplecticHeisenbergLie.sympForm (Pi.single i0 (1 : R))
      (Pi.single i1 (1 : R)) = 1 := by
    rw [SymplecticHeisenbergLie.sympForm_def, Finset.sum_eq_single ⟨0, by omega⟩]
    · simp [i0, i1]
    · intro k _ hk
      have hk0 : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
      have hne0 : (⟨2 * k.val, by omega⟩ : Fin (2 * m)) ≠ i0 := by
        intro h; have := congrArg Fin.val h; dsimp [i0] at this; omega
      have hne1 : (⟨2 * k.val, by omega⟩ : Fin (2 * m)) ≠ i1 := by
        intro h; have := congrArg Fin.val h; dsimp [i1] at this; omega
      simp [hne0, hne1]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsymp23 : SymplecticHeisenbergLie.sympForm (Pi.single i2 (1 : R))
      (Pi.single i3 (1 : R)) = 1 := by
    rw [SymplecticHeisenbergLie.sympForm_def, Finset.sum_eq_single ⟨1, by omega⟩]
    · simp [i2, i3]
    · intro k _ hk
      have hk1 : k.val ≠ 1 := fun h ↦ hk (Fin.ext h)
      have hne2 : (⟨2 * k.val, by omega⟩ : Fin (2 * m)) ≠ i2 := by
        intro h; have := congrArg Fin.val h; dsimp [i2] at this; omega
      have hne3 : (⟨2 * k.val, by omega⟩ : Fin (2 * m)) ≠ i3 := by
        intro h; have := congrArg Fin.val h; dsimp [i3] at this; omega
      simp [hne2, hne3]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsymp_orth0 : ∀ u : Fin (2 * m) → R, u i0 = 0 → u i1 = 0 →
      SymplecticHeisenbergLie.sympForm u (Pi.single i0 1) = 0 ∧
        SymplecticHeisenbergLie.sympForm u (Pi.single i1 1) = 0 := by
    intro u hu0 hu1
    constructor
    · rw [SymplecticHeisenbergLie.sympForm_def]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k.val = 0
      · have h0 : (⟨2 * k.val, by omega⟩ : Fin (2 * m)) = i0 := Fin.ext (by dsimp [i0]; omega)
        have h1 : (⟨2 * k.val + 1, by omega⟩ : Fin (2 * m)) = i1 := Fin.ext (by dsimp [i1]; omega)
        rw [h0, h1, hu0, hu1]; simp
      · have hne0 : (⟨2 * k.val, by omega⟩ : Fin (2 * m)) ≠ i0 := by
          intro h; have := congrArg Fin.val h; dsimp [i0] at this; omega
        have hne1 : (⟨2 * k.val + 1, by omega⟩ : Fin (2 * m)) ≠ i0 := by
          intro h; have := congrArg Fin.val h; dsimp [i0] at this; omega
        simp [hne0, hne1]
    · rw [SymplecticHeisenbergLie.sympForm_def]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k.val = 0
      · have h0 : (⟨2 * k.val, by omega⟩ : Fin (2 * m)) = i0 := Fin.ext (by dsimp [i0]; omega)
        have h1 : (⟨2 * k.val + 1, by omega⟩ : Fin (2 * m)) = i1 := Fin.ext (by dsimp [i1]; omega)
        rw [h0, h1, hu0, hu1]; simp
      · have hne0 : (⟨2 * k.val, by omega⟩ : Fin (2 * m)) ≠ i1 := by
          intro h; have := congrArg Fin.val h; dsimp [i1] at this; omega
        have hne1 : (⟨2 * k.val + 1, by omega⟩ : Fin (2 * m)) ≠ i1 := by
          intro h; have := congrArg Fin.val h; dsimp [i1] at this; omega
        simp [hne0, hne1]
  have hsymp_orth1 : ∀ u : Fin (2 * m) → R, u i2 = 0 → u i3 = 0 →
      SymplecticHeisenbergLie.sympForm u (Pi.single i2 1) = 0 ∧
        SymplecticHeisenbergLie.sympForm u (Pi.single i3 1) = 0 := by
    intro u hu2 hu3
    constructor
    · rw [SymplecticHeisenbergLie.sympForm_def]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k.val = 1
      · have h2 : (⟨2 * k.val, by omega⟩ : Fin (2 * m)) = i2 := Fin.ext (by dsimp [i2]; omega)
        have h3 : (⟨2 * k.val + 1, by omega⟩ : Fin (2 * m)) = i3 := Fin.ext (by dsimp [i3]; omega)
        rw [h2, h3, hu2, hu3]; simp
      · have hne2 : (⟨2 * k.val, by omega⟩ : Fin (2 * m)) ≠ i2 := by
          intro h; have := congrArg Fin.val h; dsimp [i2] at this; omega
        have hne3 : (⟨2 * k.val + 1, by omega⟩ : Fin (2 * m)) ≠ i2 := by
          intro h; have := congrArg Fin.val h; dsimp [i2] at this; omega
        simp [hne2, hne3]
    · rw [SymplecticHeisenbergLie.sympForm_def]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k.val = 1
      · have h2 : (⟨2 * k.val, by omega⟩ : Fin (2 * m)) = i2 := Fin.ext (by dsimp [i2]; omega)
        have h3 : (⟨2 * k.val + 1, by omega⟩ : Fin (2 * m)) = i3 := Fin.ext (by dsimp [i3]; omega)
        rw [h2, h3, hu2, hu3]; simp
      · have hne2 : (⟨2 * k.val, by omega⟩ : Fin (2 * m)) ≠ i3 := by
          intro h; have := congrArg Fin.val h; dsimp [i3] at this; omega
        have hne3 : (⟨2 * k.val + 1, by omega⟩ : Fin (2 * m)) ≠ i3 := by
          intro h; have := congrArg Fin.val h; dsimp [i3] at this; omega
        simp [hne2, hne3]
  obtain ⟨x₀, hx₀⟩ := (center R E).surjective_mkQ (φ.symm p₀)
  obtain ⟨y₀, hy₀⟩ := (center R E).surjective_mkQ (φ.symm q₀)
  obtain ⟨x₁, hx₁⟩ := (center R E).surjective_mkQ (φ.symm p₁)
  obtain ⟨y₁, hy₁⟩ := (center R E).surjective_mkQ (φ.symm q₁)
  let c : E := ⁅x₀, y₀⁆
  have hmk_c : φ ((center R E).mkQ c) = zBar := by
    have hmc : (center R E).mkQ c = ⁅(center R E).mkQ x₀, (center R E).mkQ y₀⁆ :=
      (center R E).mkQ.map_lie x₀ y₀
    rw [hmc, hx₀, hy₀, φ.map_lie, φ.apply_symm_apply, φ.apply_symm_apply]
    ext <;> simp [p₀, q₀, zBar, hsymp01]
  have hmk_c1 : φ ((center R E).mkQ ⁅x₁, y₁⁆) = zBar := by
    have hmc : (center R E).mkQ ⁅x₁, y₁⁆ = ⁅(center R E).mkQ x₁, (center R E).mkQ y₁⁆ :=
      (center R E).mkQ.map_lie x₁ y₁
    rw [hmc, hx₁, hy₁, φ.map_lie, φ.apply_symm_apply, φ.apply_symm_apply]
    ext <;> simp [p₁, q₁, zBar, hsymp23]
  have hc_diff : c - ⁅x₁, y₁⁆ ∈ center R E := by
    apply mkQ_eq_zero_iff_mem.mp
    rw [map_sub, sub_eq_zero]
    exact φ.injective (hmk_c.trans hmk_c1.symm)
  have hcomm_Z : ∀ u v : E,
      ⁅φ ((center R E).mkQ u), φ ((center R E).mkQ v)⁆ = 0 → ⁅u, v⁆ ∈ center R E := by
    intro u v hbr0
    apply mkQ_eq_zero_iff_mem.mp
    apply φ.injective
    change φ ((center R E).mkQ ⁅u, v⁆) = φ 0
    have hmc : (center R E).mkQ ⁅u, v⁆ = ⁅(center R E).mkQ u, (center R E).mkQ v⁆ :=
      (center R E).mkQ.map_lie u v
    rw [map_zero, hmc, φ.map_lie, hbr0]
  have hjac_zero : ∀ w a b : E, ⁅w, a⁆ ∈ center R E → ⁅w, b⁆ ∈ center R E → ⁅w, ⁅a, b⁆⁆ = 0 := by
    intro w a b hwa hwb
    rw [leibniz_lie, hwb a, add_zero, ← lie_skew ⁅w, a⁆ b, hwa b, neg_zero]
  have hx₀c : ⁅x₀, c⁆ = 0 := by
    have h1 : ⁅x₀, x₁⁆ ∈ center R E := by
      refine hcomm_Z x₀ x₁ ?_
      rw [hx₀, hx₁, φ.apply_symm_apply, φ.apply_symm_apply]
      ext
      · simp
      · exact (hsymp_orth1 (Pi.single i0 1)
          (Pi.single_eq_of_ne hi02.symm _) (Pi.single_eq_of_ne hi03.symm _)).1
      · exact LieModule.IsTrivial.trivial _ _
    have h2 : ⁅x₀, y₁⁆ ∈ center R E := by
      refine hcomm_Z x₀ y₁ ?_
      rw [hx₀, hy₁, φ.apply_symm_apply, φ.apply_symm_apply]
      ext
      · simp
      · exact (hsymp_orth1 (Pi.single i0 1)
          (Pi.single_eq_of_ne hi02.symm _) (Pi.single_eq_of_ne hi03.symm _)).2
      · exact LieModule.IsTrivial.trivial _ _
    have h3 : ⁅x₀, ⁅x₁, y₁⁆⁆ = 0 := hjac_zero x₀ x₁ y₁ h1 h2
    have h4 : ⁅x₀, c - ⁅x₁, y₁⁆⁆ = 0 := hc_diff x₀
    rw [lie_sub, h3, sub_zero] at h4
    exact h4
  have hy₀c : ⁅y₀, c⁆ = 0 := by
    have h1 : ⁅y₀, x₁⁆ ∈ center R E := by
      refine hcomm_Z y₀ x₁ ?_
      rw [hy₀, hx₁, φ.apply_symm_apply, φ.apply_symm_apply]
      ext
      · simp
      · exact (hsymp_orth1 (Pi.single i1 1)
          (Pi.single_eq_of_ne hi12.symm _) (Pi.single_eq_of_ne hi13.symm _)).1
      · exact LieModule.IsTrivial.trivial _ _
    have h2 : ⁅y₀, y₁⁆ ∈ center R E := by
      refine hcomm_Z y₀ y₁ ?_
      rw [hy₀, hy₁, φ.apply_symm_apply, φ.apply_symm_apply]
      ext
      · simp
      · exact (hsymp_orth1 (Pi.single i1 1)
          (Pi.single_eq_of_ne hi12.symm _) (Pi.single_eq_of_ne hi13.symm _)).2
      · exact LieModule.IsTrivial.trivial _ _
    have h3 : ⁅y₀, ⁅x₁, y₁⁆⁆ = 0 := hjac_zero y₀ x₁ y₁ h1 h2
    have h4 : ⁅y₀, c - ⁅x₁, y₁⁆⁆ = 0 := hc_diff y₀
    rw [lie_sub, h3, sub_zero] at h4
    exact h4
  have hcZ : c ∈ center R E := by
    intro w
    let u := (φ ((center R E).mkQ w)).1.vec
    let w' : E := w - u i0 • x₀ - u i1 • y₀
    have hφw'_eq : φ ((center R E).mkQ w') =
        φ ((center R E).mkQ w) - u i0 • p₀ - u i1 • q₀ := by
      simp only [w', map_sub, map_smul, hx₀, hy₀, φ.apply_symm_apply]
    have hφw' : (φ ((center R E).mkQ w')).1.vec i0 = 0 ∧
        (φ ((center R E).mkQ w')).1.vec i1 = 0 := by
      rw [hφw'_eq]
      constructor
      · change u i0 - u i0 * p₀.1.vec i0 - u i1 * q₀.1.vec i0 = 0
        dsimp [p₀, q₀]
        rw [Pi.single_eq_same, Pi.single_eq_of_ne hi01]
        ring
      · change u i1 - u i0 * p₀.1.vec i1 - u i1 * q₀.1.vec i1 = 0
        dsimp [p₀, q₀]
        rw [Pi.single_eq_same, Pi.single_eq_of_ne hi01.symm]
        ring
    have hw'x : ⁅w', x₀⁆ ∈ center R E := by
      refine hcomm_Z w' x₀ ?_
      rw [hx₀, φ.apply_symm_apply]
      ext
      · simp
      · exact (hsymp_orth0 _ hφw'.1 hφw'.2).1
      · simp [p₀]
    have hw'y : ⁅w', y₀⁆ ∈ center R E := by
      refine hcomm_Z w' y₀ ?_
      rw [hy₀, φ.apply_symm_apply]
      ext
      · simp
      · exact (hsymp_orth0 _ hφw'.1 hφw'.2).2
      · simp [q₀]
    have hw'c : ⁅w', c⁆ = 0 := hjac_zero w' x₀ y₀ hw'x hw'y
    have hw_eq : w = w' + u i0 • x₀ + u i1 • y₀ := by dsimp [w']; abel
    rw [hw_eq, add_lie, add_lie, hw'c, smul_lie, smul_lie, hx₀c, hy₀c]
    simp
  have hzBar0 : zBar = 0 := by
    rw [← hmk_c, mkQ_eq_zero_iff_mem.mpr hcZ, map_zero]
  have h10 : (1 : R) = 0 := congrArg (fun p ↦ p.1.centerCoord) hzBar0
  exact one_ne_zero h10

private structure HeisenbergCapableCover (R : Type u) (M : Type v) where
  s : R
  v0 : R
  v1 : R
  v2 : R
  m1 : M
  m2 : M

namespace HeisenbergCapableCover

section Instances

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

private def toProdEquiv :
    HeisenbergCapableCover R M ≃ (R × R × R × R) × (M × M) where
  toFun x := ((x.s, x.v0, x.v1, x.v2), (x.m1, x.m2))
  invFun p := ⟨p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance instAddCommGroup : AddCommGroup (HeisenbergCapableCover R M) :=
  toProdEquiv.addCommGroup

private instance instModule : Module R (HeisenbergCapableCover R M) :=
  ({ toProdEquiv with map_add' := fun _ _ ↦ rfl } :
    HeisenbergCapableCover R M ≃+ (R × R × R × R) × (M × M)).module R

private instance instLieRing : LieRing (HeisenbergCapableCover R M) where
  bracket x y :=
    ⟨0, 0, x.s * y.v0 - y.s * x.v0, x.s * y.v1 - y.s * x.v1, 0, x.s • y.m1 - y.s • x.m1⟩
  add_lie a b c := by
    change HeisenbergCapableCover.mk 0 0 ((a.s + b.s) * c.v0 - c.s * (a.v0 + b.v0))
        ((a.s + b.s) * c.v1 - c.s * (a.v1 + b.v1)) 0
        ((a.s + b.s) • c.m1 - c.s • (a.m1 + b.m1)) =
      HeisenbergCapableCover.mk (0 + 0) (0 + 0)
        ((a.s * c.v0 - c.s * a.v0) + (b.s * c.v0 - c.s * b.v0))
        ((a.s * c.v1 - c.s * a.v1) + (b.s * c.v1 - c.s * b.v1)) (0 + 0)
        ((a.s • c.m1 - c.s • a.m1) + (b.s • c.m1 - c.s • b.m1))
    congr 1 <;> [simp; simp; ring; ring; simp;
      (rw [add_smul, smul_add]; abel)]
  lie_add a b c := by
    change HeisenbergCapableCover.mk 0 0 (a.s * (b.v0 + c.v0) - (b.s + c.s) * a.v0)
        (a.s * (b.v1 + c.v1) - (b.s + c.s) * a.v1) 0
        (a.s • (b.m1 + c.m1) - (b.s + c.s) • a.m1) =
      HeisenbergCapableCover.mk (0 + 0) (0 + 0)
        ((a.s * b.v0 - b.s * a.v0) + (a.s * c.v0 - c.s * a.v0))
        ((a.s * b.v1 - b.s * a.v1) + (a.s * c.v1 - c.s * a.v1)) (0 + 0)
        ((a.s • b.m1 - b.s • a.m1) + (a.s • c.m1 - c.s • a.m1))
    congr 1 <;> [simp; simp; ring; ring; simp;
      (rw [smul_add, add_smul]; abel)]
  lie_self a := by
    change HeisenbergCapableCover.mk 0 0 (a.s * a.v0 - a.s * a.v0)
        (a.s * a.v1 - a.s * a.v1) 0 (a.s • a.m1 - a.s • a.m1) =
      HeisenbergCapableCover.mk 0 0 0 0 0 0
    simp
  leibniz_lie a b c := by
    change HeisenbergCapableCover.mk 0 0
        (a.s * 0 - 0 * a.v0)
        (a.s * (b.s * c.v0 - c.s * b.v0) - 0 * a.v1) 0
        (a.s • (0 : M) - (0 : R) • a.m1) =
      HeisenbergCapableCover.mk (0 + 0) (0 + 0)
        ((0 * c.v0 - c.s * 0) + (b.s * 0 - 0 * b.v0))
        ((0 * c.v1 - c.s * (a.s * b.v0 - b.s * a.v0)) +
          (b.s * (a.s * c.v0 - c.s * a.v0) - 0 * b.v1)) (0 + 0)
        (((0 : R) • c.m1 - c.s • (0 : M)) + (b.s • (0 : M) - (0 : R) • b.m1))
    congr 1 <;> [simp; simp; ring; ring; simp; simp]

private instance instLieAlgebra : LieAlgebra R (HeisenbergCapableCover R M) where
  lie_smul r a b := by
    change HeisenbergCapableCover.mk 0 0
        (a.s * (r * b.v0) - (r * b.s) * a.v0)
        (a.s * (r * b.v1) - (r * b.s) * a.v1) 0
        (a.s • (r • b.m1) - (r * b.s) • a.m1) =
      HeisenbergCapableCover.mk (r * 0) (r * 0)
        (r * (a.s * b.v0 - b.s * a.v0))
        (r * (a.s * b.v1 - b.s * a.v1)) (r • (0 : M))
        (r • (a.s • b.m1 - b.s • a.m1))
    congr 1
    · simp
    · simp
    · ring
    · ring
    · simp
    · rw [smul_sub, ← mul_smul a.s r, ← mul_smul r a.s, ← mul_smul r b.s, mul_comm a.s r]

end Instances

end HeisenbergCapableCover

/-- **Capability of three-dimensional Heisenberg plus abelian factors (`m = 1`)**: over any
commutative ring `R` and any `R`-module `M`, `SymplecticHeisenbergLie R 1 × AbelianLie M` is a
capable `R`-Lie algebra. -/
theorem isCapable_heisenberg_one_prod_abelianLie (R : Type u) [CommRing R] (M : Type v)
    [AddCommGroup M] [Module R M] :
    IsCapable R (SymplecticHeisenbergLie R 1 × AbelianLie M) := by
  let E := HeisenbergCapableCover R M
  let π : E →ₗ⁅R⁆ SymplecticHeisenbergLie R 1 × AbelianLie M :=
    { toFun := fun p ↦ (⟨![p.s, p.v0], p.v1⟩, ⟨p.m1⟩)
      map_add' := fun p q ↦ by
        ext i
        · fin_cases i <;> rfl
        · rfl
        · rfl
      map_smul' := fun r p ↦ by
        ext i
        · fin_cases i <;> rfl
        · rfl
        · rfl
      map_lie' := fun {p q} ↦ by
        ext i
        · fin_cases i <;> rfl
        · change p.s * q.v0 - q.s * p.v0 =
            SymplecticHeisenbergLie.sympForm (n := 1) ![p.s, p.v0] ![q.s, q.v0]
          simp [SymplecticHeisenbergLie.sympForm_def, mul_comm q.s p.v0]
        · rfl }
  have hsurj : Function.Surjective π := by
    rintro ⟨⟨u, c⟩, ⟨m₀⟩⟩
    refine ⟨⟨u 0, u 1, c, 0, m₀, 0⟩, ?_⟩
    ext i
    · fin_cases i <;> rfl
    · rfl
    · rfl
  have hker : π.ker = center R E := by
    ext p
    rw [LieHom.mem_ker, LieModule.mem_maxTrivSubmodule]
    constructor
    · intro hp q
      have hs : p.s = 0 := congrFun (congrArg (fun z ↦ z.1.vec) hp) 0
      have hv0 : p.v0 = 0 := congrFun (congrArg (fun z ↦ z.1.vec) hp) 1
      have hv1 : p.v1 = 0 := congrArg (fun z ↦ z.1.centerCoord) hp
      have hm1 : p.m1 = 0 := congrArg (fun z ↦ z.2.val) hp
      change HeisenbergCapableCover.mk 0 0 (q.s * p.v0 - p.s * q.v0)
          (q.s * p.v1 - p.s * q.v1) 0 (q.s • p.m1 - p.s • q.m1) =
        HeisenbergCapableCover.mk 0 0 0 0 0 0
      simp [hs, hv0, hv1, hm1]
    · intro hpZ
      have h1 := hpZ ⟨1, 0, 0, 0, 0, 0⟩
      have hv0 : p.v0 = 0 := by
        have h := congrArg HeisenbergCapableCover.v1 h1
        change 1 * p.v0 - p.s * 0 = 0 at h
        simpa using h
      have hv1 : p.v1 = 0 := by
        have h := congrArg HeisenbergCapableCover.v2 h1
        change 1 * p.v1 - p.s * 0 = 0 at h
        simpa using h
      have hm1 : p.m1 = 0 := by
        have h := congrArg HeisenbergCapableCover.m2 h1
        change (1 : R) • p.m1 - p.s • (0 : M) = 0 at h
        simpa using h
      have h2 := hpZ ⟨0, 1, 0, 0, 0, 0⟩
      have hs : p.s = 0 := by
        have h := congrArg HeisenbergCapableCover.v1 h2
        change 0 * p.v0 - p.s * 1 = 0 at h
        simpa using h
      ext i
      · fin_cases i <;> simp [π, hs, hv0]
      · simp [π, hv1]
      · simp [π, hm1]
  have heq : Nonempty ((E ⧸ center R E) ≃ₗ⁅R⁆ SymplecticHeisenbergLie R 1 × AbelianLie M) := by
    rw [← hker]
    exact ⟨π.quotKerEquivOfSurjective hsurj⟩
  exact ⟨⟨E, inferInstance, inferInstance, heq⟩⟩

/-- **Heisenberg capability criterion**: over any nontrivial commutative ring `R`, for `1 ≤ m` and
any `R`-module `M`, `SymplecticHeisenbergLie R m × AbelianLie M` is capable if and only if `m = 1`.
-/
theorem isCapable_heisenberg_prod_abelianLie_iff {R : Type u} [CommRing R] [Nontrivial R]
    {m : ℕ} (hm : 1 ≤ m) (M : Type v) [AddCommGroup M] [Module R M] :
    IsCapable R (SymplecticHeisenbergLie R m × AbelianLie M) ↔ m = 1 := by
  constructor
  · intro hcap
    by_contra hne
    exact not_isCapable_heisenberg_prod_of_two_le (by omega) (AbelianLie M) hcap
  · rintro rfl
    exact isCapable_heisenberg_one_prod_abelianLie R M

end Capability

end LieAlgebra
