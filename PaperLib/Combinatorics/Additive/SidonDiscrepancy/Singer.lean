module

public import PaperLib.Combinatorics.Additive.Sidon
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Dimension.Finrank

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HeathBrownPrimes
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Singer Planar Difference Sets and Asymptotic Extremal Sidon Lower Bounds

This module formalizes planar difference sets, the extremal Sidon cardinality `F₂(N)` on
`{1, ..., N}`, Singer's 1938 cyclic planar difference set construction in `ZMod (q ^ 2 + q + 1)`,
and the resulting unconditional asymptotic formula `|F₂(N) - N ^ (1 / 2)| ≤ C * N ^ (1 / 3)`.

## Main declarations

* `PaperLib.Finset.IsPlanarDiffSet`, `PaperLib.Finset.isPlanarDiffSet_def`,
  `PaperLib.Finset.isPlanarDiffSet_iff`, `PaperLib.Finset.IsPlanarDiffSet.isAddSidon`,
  `PaperLib.Finset.IsPlanarDiffSet.sub_self_eq_univ`,
  `PaperLib.Finset.IsPlanarDiffSet.card_mul_pred_add_one`,
  `PaperLib.Finset.isPlanarDiffSet_iff_nonempty_isAddSidon_and_card`: planar difference sets in
  additive groups and their equivalence with extremal Sidon sets.
* `PaperLib.Int.maxSidonCardIcc`, `PaperLib.Int.maxSidonCardIcc_def`,
  `PaperLib.Int.maxSidonCardIcc_zero`, `PaperLib.Int.one_le_maxSidonCardIcc`,
  `PaperLib.Int.card_le_maxSidonCardIcc`, `PaperLib.Int.exists_isAddSidon_card_eq_maxSidonCardIcc`,
  `PaperLib.Int.maxSidonCardIcc_eq_sup_range`,
  `PaperLib.Int.maxSidonCardIcc_lt_sqrt_add_rpow_quarter_add_one`: extremal Sidon cardinality
  `F₂(N)` on `{1, ..., N} ⊆ ℤ`, translation equivalence with `{0, ..., N - 1}`, and Erdős–Turán
  bound.
* `PaperLib.ZMod.singerDiffSet`, `PaperLib.ZMod.singerDiffSet_def`,
  `PaperLib.ZMod.mem_singerDiffSet_iff`, `PaperLib.ZMod.map_zpow_eq_zero_iff_val`,
  `PaperLib.ZMod.card_singerDiffSet`, `PaperLib.ZMod.isPlanarDiffSet_singerDiffSet`,
  `PaperLib.ZMod.isAddSidon_singerDiffSet`, `PaperLib.ZMod.singerDiffSet_sub_self_eq_univ`,
  `PaperLib.ZMod.exists_singerPlanarDiffSet`, `PaperLib.ZMod.isPlanarDiffSet_zmod_seven`,
  `PaperLib.ZMod.isPlanarDiffSet_zmod_thirteen`: cyclic Singer sets, Singer's planar difference
  set theorem for all primes `q`, and explicit witnesses for `q = 2, 3`.
* `PaperLib.Int.exists_isAddSidon_Icc_of_prime`,
  `PaperLib.Int.add_one_le_maxSidonCardIcc_prime_sq_add_add_one`,
  `PaperLib.Int.sub_rpow_le_maxSidonCardIcc_of_exists_prime`,
  `PaperLib.Int.exists_isAddSidon_Icc_sub_rpow_le_of_exists_prime`,
  `PaperLib.Int.exists_abs_maxSidonCardIcc_sub_sqrt_le`,
  `PaperLib.Int.exists_abs_maxSidonCardIcc_sub_realSqrt_le`: integer lifting, short-interval prime
  transfer, and unconditional `O(N ^ (1 / 3))` asymptotic formula for
  `PaperLib.Int.maxSidonCardIcc N` via Heath-Brown's short-interval prime theorem under standard
  Lean axioms.

## References

* J. Singer, *A theorem in finite projective geometry and some applications to number theory*,
  Trans. Amer. Math. Soc. **43** (1938), no. 3, 377–385.
* P. Erdős and P. Turán, *On a problem of Sidon in additive number theory, and on some related
  problems*, J. London Math. Soc. **s1-16** (1941), no. 4, 212–215.
* D. R. Hughes and F. Piper, *Design Theory*, Cambridge University Press, 1985.
* D. R. Heath-Brown, *The number of primes in a short interval*, J. Reine Angew. Math. **389**
  (1988), 22–63.
* K. O'Bryant, *A complete annotated bibliography of work related to Sidon sequences*,
  Electron. J. Combin., Dynamic Survey DS11 (2004).
* T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press, 2006.
* Miquel Ortega, Sean Prendiville, *Extremal Sidon sets are Fourier uniform, with applications
  to partition regularity*, arXiv:2110.13447 (2021) (source licensed under CC BY 4.0).
-/

public section

open _root_.Finset
open scoped Pointwise

namespace PaperLib.Finset

section PlanarDiffSet

variable {G : Type*} [AddGroup G]

/-- A finite subset `D` of an additive group `G` is a *planar difference set* if every nonzero
element `g ∈ G` admits a unique pair `(a, b) ∈ D × D` with `a - b = g`. -/
@[expose]
def IsPlanarDiffSet (D : Finset G) : Prop :=
  ∀ g : G, g ≠ 0 → ∃! p : G × G, p.1 ∈ D ∧ p.2 ∈ D ∧ p.1 - p.2 = g

/-- Definitional equality unfolding `PaperLib.Finset.IsPlanarDiffSet`. -/
theorem isPlanarDiffSet_def (D : Finset G) :
    IsPlanarDiffSet D =
      (∀ g : G, g ≠ 0 → ∃! p : G × G, p.1 ∈ D ∧ p.2 ∈ D ∧ p.1 - p.2 = g) :=
  rfl

/-- Logical characterization of `PaperLib.Finset.IsPlanarDiffSet` by unique difference
representations. -/
@[grind =]
theorem isPlanarDiffSet_iff {D : Finset G} :
    IsPlanarDiffSet D ↔ ∀ g : G, g ≠ 0 → ∃! p : G × G, p.1 ∈ D ∧ p.2 ∈ D ∧ p.1 - p.2 = g :=
  Iff.rfl

/-- A finite subset `D` of an additive group `G` with decidable equality is a planar difference set
if and only if every nonzero element `g ∈ G` has difference multiplicity `1` in `D ×ˢ D`. -/
theorem isPlanarDiffSet_iff_card_filter_eq_one [DecidableEq G] {D : Finset G} :
    IsPlanarDiffSet D ↔ ∀ g : G, g ≠ 0 → #((D ×ˢ D).filter fun p ↦ p.1 - p.2 = g) = 1 := by
  simp only [isPlanarDiffSet_iff, card_eq_one, eq_singleton_iff_unique_mem, mem_filter,
    mem_product, and_assoc, ExistsUnique]

/-- Decidability of `PaperLib.Finset.IsPlanarDiffSet` for subsets of finite additive groups with
decidable equality. -/
instance IsPlanarDiffSet.instDecidable [Fintype G] [DecidableEq G] {D : Finset G} :
    Decidable (IsPlanarDiffSet D) :=
  decidable_of_iff
    (∀ g : G, g ≠ 0 → #((D ×ˢ D).filter fun p ↦ p.1 - p.2 = g) = 1)
    isPlanarDiffSet_iff_card_filter_eq_one.symm

/-- Every planar difference set in a nontrivial finite additive group is nonempty. -/
theorem IsPlanarDiffSet.nonempty [Fintype G] (hG : 1 < Fintype.card G) {D : Finset G}
    (hD : IsPlanarDiffSet D) : D.Nonempty := by
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp hG
  obtain ⟨g, hg⟩ := exists_ne (0 : G)
  obtain ⟨p, hp, -⟩ := hD g hg
  exact ⟨p.1, hp.1⟩

end PlanarDiffSet

section PlanarDiffSetComm

variable {G : Type*} [AddCommGroup G]

/-- Every planar difference set in an additive commutative group is an additive Sidon set. -/
theorem IsPlanarDiffSet.isAddSidon {D : Finset G} (hD : IsPlanarDiffSet D) :
    Set.IsAddSidon (D : Set G) := by
  rw [Set.isAddSidon_iff_sub_eq_sub]
  intro a ha b hb c hc d hd hab hsub
  obtain ⟨p, -, hp_uniq⟩ := hD (a - b) (sub_ne_zero.mpr hab)
  have h1 : (a, b) = p := hp_uniq (a, b) ⟨mem_coe.mp ha, mem_coe.mp hb, rfl⟩
  have h2 : (c, d) = p := hp_uniq (c, d) ⟨mem_coe.mp hc, mem_coe.mp hd, hsub.symm⟩
  exact Prod.mk.inj (h1.trans h2.symm)

/-- A nonempty planar difference set `D` in a finite additive commutative group covers the entire
group as differences: `D - D = Finset.univ`. -/
theorem IsPlanarDiffSet.sub_self_eq_univ [Fintype G] [DecidableEq G] {D : Finset G}
    (hD : IsPlanarDiffSet D) (hDne : D.Nonempty) : D - D = Finset.univ := by
  ext g
  simp only [mem_sub, mem_univ, iff_true]
  rcases eq_or_ne g 0 with rfl | hg
  · obtain ⟨a, ha⟩ := hDne
    exact ⟨a, ha, a, ha, sub_self a⟩
  · obtain ⟨p, hp, -⟩ := hD g hg
    exact ⟨p.1, hp.1, p.2, hp.2.1, hp.2.2⟩

/-- A planar difference set `D` in a nontrivial finite additive commutative group covers the entire
group as differences: `D - D = Finset.univ`. -/
theorem IsPlanarDiffSet.sub_self_eq_univ_of_one_lt_card [Fintype G] [DecidableEq G]
    (hG : 1 < Fintype.card G) {D : Finset G} (hD : IsPlanarDiffSet D) : D - D = Finset.univ :=
  hD.sub_self_eq_univ (hD.nonempty hG)

/-- Any planar difference set `D` in a finite additive commutative group satisfies the extremal
packing equality `#D * (#D - 1) + 1 = Fintype.card G`. -/
theorem IsPlanarDiffSet.card_mul_pred_add_one [Fintype G] {D : Finset G}
    (hD : IsPlanarDiffSet D) : #D * (#D - 1) + 1 = Fintype.card G := by
  classical
  rcases D.eq_empty_or_nonempty with rfl | hDne
  · have huniq : ∀ g : G, g = 0 := by
      intro g
      by_contra hg
      obtain ⟨p, hp, -⟩ := hD g hg
      exact notMem_empty _ hp.1
    have : Unique G := ⟨⟨0⟩, huniq⟩
    rw [card_empty, zero_mul, zero_add, Fintype.card_unique]
  · exact (card_mul_pred_add_one_eq_card_iff_sub_self_eq_univ hDne hD.isAddSidon).mpr
      (hD.sub_self_eq_univ hDne)

/-- A nonempty subset `D` of a finite additive commutative group `G` is a planar difference set
if and only if `D` is an additive Sidon set and `D - D = Finset.univ`. -/
theorem isPlanarDiffSet_iff_isAddSidon_and_sub_self_eq_univ [Fintype G] [DecidableEq G]
    {D : Finset G} (hDne : D.Nonempty) :
    IsPlanarDiffSet D ↔ Set.IsAddSidon (D : Set G) ∧ D - D = Finset.univ := by
  refine ⟨fun hD ↦ ⟨hD.isAddSidon, hD.sub_self_eq_univ hDne⟩, ?_⟩
  rintro ⟨hS, hsub⟩ g hg
  have hg_mem : g ∈ D - D := hsub.symm ▸ mem_univ g
  rw [mem_sub] at hg_mem
  rcases hg_mem with ⟨a, ha, b, hb, hab⟩
  refine ⟨(a, b), ⟨ha, hb, hab⟩, ?_⟩
  rintro ⟨c, d⟩ ⟨hc, hd, hcd⟩
  have hne : a ≠ b := by
    rintro rfl
    exact hg (by simpa using hab.symm)
  obtain ⟨rfl, rfl⟩ := (Set.isAddSidon_iff_sub_eq_sub.mp hS) ha hb hc hd hne (hab.trans hcd.symm)
  rfl

/-- A nonempty subset `D` of a finite additive commutative group `G` is a planar difference set
if and only if `D` is an additive Sidon set and `#D * (#D - 1) + 1 = Fintype.card G`. -/
theorem isPlanarDiffSet_iff_isAddSidon_and_card [Fintype G] {D : Finset G} (hDne : D.Nonempty) :
    IsPlanarDiffSet D ↔ Set.IsAddSidon (D : Set G) ∧ #D * (#D - 1) + 1 = Fintype.card G := by
  classical
  rw [isPlanarDiffSet_iff_isAddSidon_and_sub_self_eq_univ hDne]
  exact and_congr_right fun hS ↦ (card_mul_pred_add_one_eq_card_iff_sub_self_eq_univ hDne hS).symm

/-- In a nontrivial finite additive commutative group `G`, a subset `D` is a planar difference set
if and only if `D` is nonempty, `Set.IsAddSidon (D : Set G)`, and
`#D * (#D - 1) + 1 = Fintype.card G`. -/
theorem isPlanarDiffSet_iff_nonempty_isAddSidon_and_card [Fintype G] (hG : 1 < Fintype.card G)
    {D : Finset G} :
    IsPlanarDiffSet D ↔
      D.Nonempty ∧ Set.IsAddSidon (D : Set G) ∧ #D * (#D - 1) + 1 = Fintype.card G := by
  refine ⟨fun hD ↦ ?_, fun ⟨hDne, hS, hcard⟩ ↦ ?_⟩
  · have hDne := hD.nonempty hG
    exact ⟨hDne, (isPlanarDiffSet_iff_isAddSidon_and_card hDne).mp hD⟩
  · exact (isPlanarDiffSet_iff_isAddSidon_and_card hDne).mpr ⟨hS, hcard⟩

/-- In a nontrivial finite additive commutative group `G`, a subset `D` is a planar difference set
if and only if `Set.IsAddSidon (D : Set G)` and `D - D = Finset.univ`. -/
theorem isPlanarDiffSet_iff_isAddSidon_and_sub_self_eq_univ_of_one_lt_card [Fintype G]
    [DecidableEq G] (hG : 1 < Fintype.card G) {D : Finset G} :
    IsPlanarDiffSet D ↔ Set.IsAddSidon (D : Set G) ∧ D - D = Finset.univ := by
  have : Nonempty G := Fintype.card_pos_iff.mp (by omega)
  refine ⟨fun hD ↦ ?_, fun ⟨hS, hsub⟩ ↦ ?_⟩
  · have hDne := hD.nonempty hG
    exact ⟨hD.isAddSidon, hD.sub_self_eq_univ hDne⟩
  · have hDne : D.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      subst h
      have h0 : (0 : G) ∈ (∅ : Finset G) - ∅ := hsub.symm ▸ mem_univ 0
      simp at h0
    exact (isPlanarDiffSet_iff_isAddSidon_and_sub_self_eq_univ hDne).mpr ⟨hS, hsub⟩

end PlanarDiffSetComm

end PaperLib.Finset

namespace PaperLib.Int

section MaxSidonCard

/-- The extremal cardinality `F₂(N)` of an additive Sidon subset of `{1, ..., N} ⊆ ℤ`. -/
@[expose]
def maxSidonCardIcc (N : ℕ) : ℕ :=
  ((Finset.Icc 1 (N : ℤ)).powerset.filter fun S : Finset ℤ ↦ Set.IsAddSidon (S : Set ℤ)).sup
    Finset.card

/-- Definitional equality unfolding `PaperLib.Int.maxSidonCardIcc`. -/
theorem maxSidonCardIcc_def (N : ℕ) :
    maxSidonCardIcc N =
      ((Finset.Icc 1 (N : ℤ)).powerset.filter fun S : Finset ℤ ↦ Set.IsAddSidon (S : Set ℤ)).sup
        Finset.card :=
  rfl

/-- At `N = 0`, the interval `{1, ..., 0} ⊆ ℤ` is empty, so `PaperLib.Int.maxSidonCardIcc 0 = 0`. -/
@[simp]
theorem maxSidonCardIcc_zero : maxSidonCardIcc 0 = 0 := by
  simp [maxSidonCardIcc]

/-- Every additive Sidon subset `S ⊆ Finset.Icc 1 (N : ℤ)` has cardinality at most
`PaperLib.Int.maxSidonCardIcc N`. -/
theorem card_le_maxSidonCardIcc {N : ℕ} {S : Finset ℤ} (hSN : S ⊆ Finset.Icc 1 (N : ℤ))
    (hS : Set.IsAddSidon (S : Set ℤ)) : #S ≤ maxSidonCardIcc N :=
  Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hSN, hS⟩)

/-- For every `N : ℕ`, there exists an additive Sidon subset `S ⊆ Finset.Icc 1 (N : ℤ)` attaining
cardinality `#S = Int.maxSidonCardIcc N`. -/
theorem exists_isAddSidon_card_eq_maxSidonCardIcc (N : ℕ) :
    ∃ S : Finset ℤ, S ⊆ Finset.Icc 1 (N : ℤ) ∧ Set.IsAddSidon (S : Set ℤ) ∧
      #S = maxSidonCardIcc N := by
  have hne :
      ((Finset.Icc 1 (N : ℤ)).powerset.filter
        fun S : Finset ℤ ↦ Set.IsAddSidon (S : Set ℤ)).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp⟩⟩
  obtain ⟨S, hS_mem, hS_eq⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [mem_filter, mem_powerset] at hS_mem
  exact ⟨S, hS_mem.1, hS_mem.2, hS_eq.symm⟩

/-- For every `N ≥ 1`, `1 ≤ Int.maxSidonCardIcc N`. -/
theorem one_le_maxSidonCardIcc {N : ℕ} (hN : 1 ≤ N) : 1 ≤ maxSidonCardIcc N := by
  have hsub : ({1} : Finset ℤ) ⊆ Finset.Icc 1 (N : ℤ) := by
    intro x hx
    rw [mem_singleton] at hx
    subst hx
    simp only [mem_Icc, le_refl, true_and]
    exact_mod_cast hN
  simpa using card_le_maxSidonCardIcc hsub (by simp)

/-- For every `N : ℕ`, `Int.maxSidonCardIcc N ≤ N`. -/
theorem maxSidonCardIcc_le (N : ℕ) : maxSidonCardIcc N ≤ N := by
  obtain ⟨S, hSN, _, hcard⟩ := exists_isAddSidon_card_eq_maxSidonCardIcc N
  rw [← hcard]
  calc
    #S ≤ #(Finset.Icc 1 (N : ℤ)) := card_le_card hSN
    _ = N := by simp

/-- `PaperLib.Int.maxSidonCardIcc` is monotone in `N`. -/
theorem maxSidonCardIcc_mono {M N : ℕ} (hMN : M ≤ N) :
    maxSidonCardIcc M ≤ maxSidonCardIcc N := by
  obtain ⟨S, hSM, hS, hcard⟩ := exists_isAddSidon_card_eq_maxSidonCardIcc M
  rw [← hcard]
  refine card_le_maxSidonCardIcc (hSM.trans fun x hx ↦ ?_) hS
  rw [mem_Icc] at hx ⊢
  exact ⟨hx.1, hx.2.trans (by exact_mod_cast hMN)⟩

private lemma isAddSidon_image_natCast_iff {A : Finset ℕ} :
    Set.IsAddSidon ((A.image (Nat.cast : ℕ → ℤ) : Finset ℤ) : Set ℤ) ↔
      Set.IsAddSidon (A : Set ℕ) := by
  rw [Set.isAddSidon_iff, Set.isAddSidon_iff]
  constructor
  · intro h a ha b hb c hc d hd habcd
    have hmem : ∀ {x : ℕ}, x ∈ (A : Set ℕ) →
        (x : ℤ) ∈ ((A.image (Nat.cast : ℕ → ℤ) : Finset ℤ) : Set ℤ) :=
      fun hx ↦ mem_coe.mpr (mem_image_of_mem _ (mem_coe.mp hx))
    have hcast : (a : ℤ) + (b : ℤ) = (c : ℤ) + (d : ℤ) := by exact_mod_cast habcd
    rcases h (hmem ha) (hmem hb) (hmem hc) (hmem hd) hcast with ⟨hac, hbd⟩ | ⟨had, hbc⟩
    · exact Or.inl ⟨Nat.cast_injective hac, Nat.cast_injective hbd⟩
    · exact Or.inr ⟨Nat.cast_injective had, Nat.cast_injective hbc⟩
  · intro h a ha b hb c hc d hd habcd
    rcases mem_image.mp (mem_coe.mp ha) with ⟨a', ha', rfl⟩
    rcases mem_image.mp (mem_coe.mp hb) with ⟨b', hb', rfl⟩
    rcases mem_image.mp (mem_coe.mp hc) with ⟨c', hc', rfl⟩
    rcases mem_image.mp (mem_coe.mp hd) with ⟨d', hd', rfl⟩
    have hnat : a' + b' = c' + d' := by exact_mod_cast habcd
    rcases h ha' hb' hc' hd' hnat with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

private lemma isAddSidon_image_add_one_iff {S : Finset ℤ} :
    Set.IsAddSidon ((S.image (· + (1 : ℤ)) : Finset ℤ) : Set ℤ) ↔
      Set.IsAddSidon (S : Set ℤ) := by
  have hcoe : ((S.image (· + (1 : ℤ)) : Finset ℤ) : Set ℤ) = (1 : ℤ) +ᵥ (S : Set ℤ) := by
    ext x
    simp only [mem_coe, mem_image, Set.mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨y, hy, add_comm 1 y ▸ h⟩,
      fun ⟨y, hy, h⟩ ↦ ⟨y, hy, add_comm y 1 ▸ h⟩⟩
  rw [hcoe, Set.isAddSidon_vadd_set]

private lemma image_add_one_subset_Icc_iff {N : ℕ} {S : Finset ℤ} :
    S.image (· + (1 : ℤ)) ⊆ Finset.Icc 1 (N : ℤ) ↔
      S ⊆ (Finset.range N).image (Nat.cast : ℕ → ℤ) := by
  constructor
  · intro h x hx
    have hmem := mem_Icc.mp (h (mem_image_of_mem _ hx))
    refine mem_image.mpr ⟨x.toNat, mem_range.mpr (by omega), by omega⟩
  · intro h y hy
    rcases mem_image.mp hy with ⟨x, hx, rfl⟩
    rcases mem_image.mp (h hx) with ⟨k, hk, rfl⟩
    rw [mem_range] at hk
    rw [mem_Icc]
    omega

/-- Translating by `-1` identifies `PaperLib.Int.maxSidonCardIcc N` with the maximum cardinality
of an additive Sidon subset of `{0, ..., N - 1} ⊆ ℤ`. -/
theorem maxSidonCardIcc_eq_sup_range_int (N : ℕ) :
    maxSidonCardIcc N =
      (((Finset.range N).image (Nat.cast : ℕ → ℤ)).powerset.filter
        fun S : Finset ℤ ↦ Set.IsAddSidon (S : Set ℤ)).sup Finset.card := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hSN, hS, hcard⟩ := exists_isAddSidon_card_eq_maxSidonCardIcc N
    let S' : Finset ℤ := S.image (· + (-1 : ℤ))
    have hS'_sub : S' ⊆ (Finset.range N).image (Nat.cast : ℕ → ℤ) := by
      intro y hy
      rw [mem_image] at hy
      rcases hy with ⟨x, hx, rfl⟩
      have hxI := hSN hx
      rw [mem_Icc] at hxI
      rw [mem_image]
      refine ⟨(x - 1).toNat, mem_range.mpr (by omega), by omega⟩
    have hS'_sidon : Set.IsAddSidon (S' : Set ℤ) := by
      have hcoe : (S' : Set ℤ) = (-1 : ℤ) +ᵥ (S : Set ℤ) := by
        ext y
        simp only [S', mem_coe, mem_image, Set.mem_vadd_set, vadd_eq_add]
        exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, add_comm (-1) x ▸ h⟩,
          fun ⟨x, hx, h⟩ ↦ ⟨x, hx, add_comm x (-1) ▸ h⟩⟩
      rw [hcoe, Set.isAddSidon_vadd_set]
      exact hS
    have hS'_card : #S' = #S := card_image_of_injective _ (add_left_injective _)
    rw [← hcard, ← hS'_card]
    exact Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hS'_sub, hS'_sidon⟩)
  · refine Finset.sup_le fun S hS ↦ ?_
    rw [mem_filter, mem_powerset] at hS
    have hsub := image_add_one_subset_Icc_iff.mpr hS.1
    have hsid := isAddSidon_image_add_one_iff.mpr hS.2
    have hcard : #(S.image (· + (1 : ℤ))) = #S := card_image_of_injective _ (add_left_injective _)
    rw [← hcard]
    exact card_le_maxSidonCardIcc hsub hsid

/-- Translating by `-1` and projecting to `ℕ` identifies `PaperLib.Int.maxSidonCardIcc N` with
the maximum cardinality of an additive Sidon subset of `Finset.range N`. -/
theorem maxSidonCardIcc_eq_sup_range (N : ℕ) :
    maxSidonCardIcc N =
      ((Finset.range N).powerset.filter fun A : Finset ℕ ↦ Set.IsAddSidon (A : Set ℕ)).sup
        Finset.card := by
  rw [maxSidonCardIcc_eq_sup_range_int]
  refine le_antisymm (Finset.sup_le fun S hS ↦ ?_) (Finset.sup_le fun A hA ↦ ?_)
  · rw [mem_filter, mem_powerset] at hS
    let A : Finset ℕ := S.image Int.toNat
    have hA_eq : A.image (Nat.cast : ℕ → ℤ) = S := by
      ext y
      simp only [A, mem_image]
      constructor
      · rintro ⟨n, ⟨z, hz, rfl⟩, rfl⟩
        obtain ⟨k, _, rfl⟩ := mem_image.mp (hS.1 hz)
        simpa using hz
      · intro hy
        obtain ⟨k, _, rfl⟩ := mem_image.mp (hS.1 hy)
        exact ⟨k, ⟨k, hy, rfl⟩, rfl⟩
    have hA_sub : A ⊆ Finset.range N := by
      intro n hn
      rcases mem_image.mp hn with ⟨z, hz, rfl⟩
      obtain ⟨k, hk, rfl⟩ := mem_image.mp (hS.1 hz)
      simpa using hk
    have hA_sid : Set.IsAddSidon (A : Set ℕ) :=
      isAddSidon_image_natCast_iff.mp (hA_eq ▸ hS.2)
    have hcard : #A = #S := by
      rw [← hA_eq, card_image_of_injective _ Nat.cast_injective]
    rw [← hcard]
    exact Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hA_sub, hA_sid⟩)
  · rw [mem_filter, mem_powerset] at hA
    have hsub : A.image (Nat.cast : ℕ → ℤ) ⊆ (Finset.range N).image (Nat.cast : ℕ → ℤ) :=
      image_subset_image hA.1
    have hsid := isAddSidon_image_natCast_iff.mpr hA.2
    have hcard : #(A.image (Nat.cast : ℕ → ℤ)) = #A :=
      card_image_of_injective _ Nat.cast_injective
    rw [← hcard]
    exact Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hsub, hsid⟩)

/-- For every `N : ℕ`, there exists an additive Sidon subset `A ⊆ Finset.range N` in `ℕ` with
`#A = Int.maxSidonCardIcc N`. -/
theorem exists_isAddSidon_range_card_eq_maxSidonCardIcc (N : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Finset.range N ∧ Set.IsAddSidon (A : Set ℕ) ∧
      #A = maxSidonCardIcc N := by
  rw [maxSidonCardIcc_eq_sup_range]
  have hne :
      ((Finset.range N).powerset.filter fun A : Finset ℕ ↦ Set.IsAddSidon (A : Set ℕ)).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp⟩⟩
  obtain ⟨A, hA_mem, hA_eq⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [mem_filter, mem_powerset] at hA_mem
  exact ⟨A, hA_mem.1, hA_mem.2, hA_eq.symm⟩

/-- Erdős–Turán upper bound on `PaperLib.Int.maxSidonCardIcc`: for every `N ≥ 1`,
`(PaperLib.Int.maxSidonCardIcc N : ℝ) < Real.sqrt N + (N : ℝ) ^ (1 / 4 : ℝ) + 1`. -/
theorem maxSidonCardIcc_lt_sqrt_add_rpow_quarter_add_one {N : ℕ} (hN : 1 ≤ N) :
    (maxSidonCardIcc N : ℝ) < Real.sqrt N + (N : ℝ) ^ (1 / 4 : ℝ) + 1 := by
  obtain ⟨A, hAN, hA, hcard⟩ := exists_isAddSidon_range_card_eq_maxSidonCardIcc N
  rw [← hcard]
  exact Finset.card_lt_sqrt_add_rpow_quarter_add_one hN hAN hA

end MaxSidonCard

end PaperLib.Int

namespace PaperLib.ZMod

section SingerDef

/-- The cyclic Singer set `D(q, ζ, T) ⊆ ZMod (q ^ 2 + q + 1)` associated to a prime `q`, a
generator `ζ : Lˣ`, and a linear functional `T : L →ₗ[ZMod q] ZMod q`, consisting of residue
classes `k` whose canonical lift `k.val` satisfies `T ((ζ ^ k.val : Lˣ) : L) = 0`. -/
@[expose]
def singerDiffSet (q : ℕ) [Fact q.Prime] {L : Type*} [Field L] [Algebra (ZMod q) L]
    (ζ : Lˣ) (T : L →ₗ[ZMod q] ZMod q) : Finset (ZMod (q ^ 2 + q + 1)) :=
  Finset.univ.filter fun k ↦ T ((ζ ^ k.val : Lˣ) : L) = 0

/-- Definitional equality unfolding `PaperLib.ZMod.singerDiffSet`. -/
theorem singerDiffSet_def (q : ℕ) [Fact q.Prime] {L : Type*} [Field L] [Algebra (ZMod q) L]
    (ζ : Lˣ) (T : L →ₗ[ZMod q] ZMod q) :
    singerDiffSet q ζ T = Finset.univ.filter fun k ↦ T ((ζ ^ k.val : Lˣ) : L) = 0 :=
  rfl

/-- Membership criterion for `PaperLib.ZMod.singerDiffSet`. -/
@[simp, grind =]
theorem mem_singerDiffSet_iff {q : ℕ} [Fact q.Prime] {L : Type*} [Field L] [Algebra (ZMod q) L]
    {ζ : Lˣ} {T : L →ₗ[ZMod q] ZMod q} {k : ZMod (q ^ 2 + q + 1)} :
    k ∈ singerDiffSet q ζ T ↔ T ((ζ ^ k.val : Lˣ) : L) = 0 := by
  simp [singerDiffSet]

end SingerDef

section SingerTheory

private lemma card_of_finrank_three (q : ℕ) [hq : Fact q.Prime] {L : Type*} [Field L] [Fintype L]
    [Algebra (ZMod q) L] (hdim : Module.finrank (ZMod q) L = 3) :
    Fintype.card L = q ^ 3 := by
  rw [@Module.card_eq_pow_finrank (K := ZMod q) (V := L), ZMod.card, hdim]

private lemma card_units_of_finrank_three (q : ℕ) [hq : Fact q.Prime] {L : Type*} [Field L]
    [Finite L] [Algebra (ZMod q) L] (hdim : Module.finrank (ZMod q) L = 3) :
    Nat.card Lˣ = q ^ 3 - 1 := by
  classical
  have : Fintype L := Fintype.ofFinite L
  rw [Nat.card_eq_fintype_card, Fintype.card_units, card_of_finrank_three q hdim]

private lemma q_sub_one_mul_singer_eq (q : ℕ) (hq : 1 ≤ q) :
    (q - 1) * (q ^ 2 + q + 1) = q ^ 3 - 1 := by
  have hpow : 1 ≤ q ^ 3 := Nat.one_le_pow 3 q hq
  zify [hq, hpow]
  ring

/-- In a cubic extension `L / ZMod q`, an element `ζ : Lˣ` generates `Lˣ` if and only if
`orderOf ζ = q ^ 3 - 1`. -/
theorem orderOf_eq_iff_forall_mem_zpowers {q : ℕ} [hq : Fact q.Prime] {L : Type*} [Field L]
    [Finite L] [Algebra (ZMod q) L] (hdim : Module.finrank (ZMod q) L = 3) (ζ : Lˣ) :
    orderOf ζ = q ^ 3 - 1 ↔ ∀ u : Lˣ, u ∈ Subgroup.zpowers ζ := by
  have : Fintype L := Fintype.ofFinite L
  have hcard : Nat.card Lˣ = q ^ 3 - 1 := card_units_of_finrank_three q hdim
  constructor
  · intro hord u
    have htop : Subgroup.zpowers ζ = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      rw [Nat.card_zpowers, hord, ← hcard]
    rw [htop]
    trivial
  · intro hgen
    have htop : Subgroup.zpowers ζ = ⊤ := eq_top_iff.mpr fun u _ ↦ hgen u
    rw [← Nat.card_zpowers, htop, Subgroup.card_top, hcard]

private lemma units_mem_primeSubfield_iff {q : ℕ} [hq : Fact q.Prime] {L : Type*} [Field L]
    [Finite L] [Algebra (ZMod q) L] (x : Lˣ) :
    (∃ c : (ZMod q)ˣ, algebraMap (ZMod q) L (c : ZMod q) = (x : L)) ↔ (x : L) ^ (q - 1) = 1 := by
  classical
  have : Fintype L := Fintype.ofFinite L
  constructor
  · rintro ⟨c, hc⟩
    have hpow : (c : ZMod q) ^ (q - 1) = 1 := by
      simpa [ZMod.card] using FiniteField.pow_card_sub_one_eq_one (c : ZMod q) c.ne_zero
    rw [← hc, ← map_pow, hpow, map_one]
  · intro hxpow
    let P : Polynomial L := Polynomial.X ^ (q - 1) - 1
    have hq2 : 2 ≤ q := hq.out.two_le
    have hdeg : P.natDegree = q - 1 := by
      simpa [P] using Polynomial.natDegree_X_pow_sub_C (n := q - 1) (1 : L)
    have hPne : P ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hdeg
      omega
    let S : Finset L := Finset.univ.image fun c : (ZMod q)ˣ ↦ algebraMap (ZMod q) L (c : ZMod q)
    have hinj : Function.Injective (fun c : (ZMod q)ˣ ↦ algebraMap (ZMod q) L (c : ZMod q)) :=
      (RingHom.injective _).comp Units.val_injective
    have hScard : #S = q - 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_units, ZMod.card]
    have hSsub : S ⊆ P.roots.toFinset := by
      intro y hy
      rcases mem_image.mp hy with ⟨c, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne]
      simp only [P, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one]
      have hpow : (c : ZMod q) ^ (q - 1) = 1 := by
        simpa [ZMod.card] using FiniteField.pow_card_sub_one_eq_one (c : ZMod q) c.ne_zero
      rw [← map_pow, hpow, map_one, sub_self]
    have hroots_card : #P.roots.toFinset ≤ q - 1 := by
      calc
        #P.roots.toFinset ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ = q - 1 := hdeg
    have hSeq : S = P.roots.toFinset := Finset.eq_of_subset_of_card_le hSsub (by omega)
    have hx_root : (x : L) ∈ P.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne]
      simp only [P, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one, hxpow, sub_self]
    rw [← hSeq, mem_image] at hx_root
    rcases hx_root with ⟨c, _, hc⟩
    exact ⟨c, hc⟩

/-- In a cubic extension `L / ZMod q` with multiplicative generator `ζ : Lˣ`, an integer power
`ζ ^ m` belongs to the prime subfield `(ZMod q)ˣ` if and only if `q ^ 2 + q + 1 ∣ m`. -/
theorem zpow_mem_range_algebraMap_iff {q : ℕ} [hq : Fact q.Prime] {L : Type*} [Field L]
    [Finite L] [Algebra (ZMod q) L] (hdim : Module.finrank (ZMod q) L = 3) {ζ : Lˣ}
    (hζ : ∀ u : Lˣ, u ∈ Subgroup.zpowers ζ) (m : ℤ) :
    (∃ c : (ZMod q)ˣ, algebraMap (ZMod q) L (c : ZMod q) = ((ζ ^ m : Lˣ) : L)) ↔
      ((q ^ 2 + q + 1 : ℕ) : ℤ) ∣ m := by
  have hord : orderOf ζ = q ^ 3 - 1 := (orderOf_eq_iff_forall_mem_zpowers hdim ζ).mpr hζ
  have hq1 : 1 ≤ q := hq.out.pos
  have hprod : (q - 1) * (q ^ 2 + q + 1) = q ^ 3 - 1 := q_sub_one_mul_singer_eq q hq1
  rw [units_mem_primeSubfield_iff]
  have hpow_eq : ((ζ ^ m : Lˣ) : L) ^ (q - 1) = 1 ↔ ζ ^ (m * ((q - 1 : ℕ) : ℤ)) = 1 := by
    rw [← Units.val_pow_eq_pow_val, Units.val_eq_one, ← zpow_natCast (ζ ^ m), ← zpow_mul]
  rw [hpow_eq, ← orderOf_dvd_iff_zpow_eq_one, hord, ← hprod]
  push_cast
  have hpos : (0 : ℤ) < (q - 1 : ℤ) := by
    have hq2 : 2 ≤ q := hq.out.two_le
    omega
  rw [Int.natCast_sub hq1, Nat.cast_one]
  constructor
  · intro hdvd
    exact (Int.mul_dvd_mul_iff_left hpos.ne').mp (by simpa [mul_comm] using hdvd)
  · intro hdvd
    simpa [mul_comm] using Int.mul_dvd_mul_left ((q : ℤ) - 1) hdvd

/-- Well-definedness modulo `q ^ 2 + q + 1`: for any `m : ℤ` and any `ZMod q`-linear functional
`T : L →ₗ[ZMod q] ZMod q`, `T ((ζ ^ m : Lˣ) : L) = 0` if and only if
`T ((ζ ^ (m : ZMod (q ^ 2 + q + 1)).val : Lˣ) : L) = 0`. -/
theorem map_zpow_eq_zero_iff_val {q : ℕ} [hq : Fact q.Prime] {L : Type*} [Field L] [Finite L]
    [Algebra (ZMod q) L] (hdim : Module.finrank (ZMod q) L = 3) {ζ : Lˣ}
    (hζ : ∀ u : Lˣ, u ∈ Subgroup.zpowers ζ) (T : L →ₗ[ZMod q] ZMod q) (m : ℤ) :
    T ((ζ ^ m : Lˣ) : L) = 0 ↔ T ((ζ ^ (m : ZMod (q ^ 2 + q + 1)).val : Lˣ) : L) = 0 := by
  let v := q ^ 2 + q + 1
  let k : ZMod v := (m : ZMod v)
  have hdvd : (v : ℤ) ∣ m - (k.val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast [k]
    simp
  obtain ⟨c, hc⟩ := (zpow_mem_range_algebraMap_iff hdim hζ (m - (k.val : ℤ))).mpr hdvd
  have hmul : ((ζ ^ m : Lˣ) : L) = (c : ZMod q) • ((ζ ^ k.val : Lˣ) : L) := by
    calc
      ((ζ ^ m : Lˣ) : L) = ((ζ ^ (m - (k.val : ℤ) + (k.val : ℤ)) : Lˣ) : L) := by ring_nf
      _ = ((ζ ^ (m - (k.val : ℤ)) : Lˣ) : L) * ((ζ ^ (k.val : ℤ) : Lˣ) : L) := by
        rw [zpow_add, Units.val_mul]
      _ = algebraMap (ZMod q) L (c : ZMod q) * ((ζ ^ k.val : Lˣ) : L) := by
        rw [hc, zpow_natCast]
      _ = (c : ZMod q) • ((ζ ^ k.val : Lˣ) : L) := (Algebra.smul_def _ _).symm
  rw [hmul, T.map_smul, smul_eq_mul, mul_eq_zero]
  exact or_iff_right c.ne_zero

private lemma zpow_val_proj_inj {q : ℕ} [hq : Fact q.Prime] {L : Type*} [Field L] [Finite L]
    [Algebra (ZMod q) L] (hdim : Module.finrank (ZMod q) L = 3) {ζ : Lˣ}
    (hζ : ∀ u : Lˣ, u ∈ Subgroup.zpowers ζ) {k₁ k₂ : ZMod (q ^ 2 + q + 1)}
    (h : Projectivization.mk (ZMod q) ((ζ ^ k₁.val : Lˣ) : L) (Units.ne_zero _) =
      Projectivization.mk (ZMod q) ((ζ ^ k₂.val : Lˣ) : L) (Units.ne_zero _)) :
    k₁ = k₂ := by
  rw [Projectivization.mk_eq_mk_iff] at h
  rcases h with ⟨c, hc⟩
  have hunit : algebraMap (ZMod q) L (c : ZMod q) =
      ((ζ ^ ((k₁.val : ℤ) - (k₂.val : ℤ)) : Lˣ) : L) := by
    have hmul : algebraMap (ZMod q) L (c : ZMod q) * ((ζ ^ k₂.val : Lˣ) : L) =
        ((ζ ^ k₁.val : Lˣ) : L) := by
      rwa [← Algebra.smul_def]
    calc
      algebraMap (ZMod q) L (c : ZMod q)
          = (algebraMap (ZMod q) L (c : ZMod q) * ((ζ ^ k₂.val : Lˣ) : L)) *
              ((ζ ^ (-(k₂.val : ℤ)) : Lˣ) : L) := by
            rw [mul_assoc, ← zpow_natCast, ← Units.val_mul, ← zpow_add, add_neg_cancel,
              zpow_zero, Units.val_one, mul_one]
      _ = ((ζ ^ k₁.val : Lˣ) : L) * ((ζ ^ (-(k₂.val : ℤ)) : Lˣ) : L) := by rw [hmul]
      _ = ((ζ ^ ((k₁.val : ℤ) - (k₂.val : ℤ)) : Lˣ) : L) := by
            rw [← zpow_natCast, ← Units.val_mul, ← zpow_add, sub_eq_add_neg]
  have hdvd : ((q ^ 2 + q + 1 : ℕ) : ℤ) ∣ (k₁.val : ℤ) - (k₂.val : ℤ) :=
    (zpow_mem_range_algebraMap_iff hdim hζ _).mp ⟨c, hunit⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdvd
  push_cast at hdvd
  simp only [ZMod.natCast_zmod_val, sub_eq_zero] at hdvd
  exact hdvd

private lemma finrank_ker_eq_two {q : ℕ} [Fact q.Prime] {L : Type*} [Field L] [Finite L]
    [Algebra (ZMod q) L] (hdim : Module.finrank (ZMod q) L = 3) {T : L →ₗ[ZMod q] ZMod q}
    (hT : T ≠ 0) :
    Module.finrank (ZMod q) (LinearMap.ker T) = 2 := by
  have hfin : Module.Finite (ZMod q) L := Module.Finite.of_finite
  have hrn := T.finrank_range_add_finrank_ker
  have hrange_pos : 0 < Module.finrank (ZMod q) (LinearMap.range T) :=
    Module.finrank_pos_iff.mpr
      (Submodule.nontrivial_iff_ne_bot.mpr (mt LinearMap.range_eq_bot.mp hT))
  have hrange_le : Module.finrank (ZMod q) (LinearMap.range T) ≤ 1 := by
    calc
      Module.finrank (ZMod q) (LinearMap.range T) ≤ Module.finrank (ZMod q) (ZMod q) :=
        Submodule.finrank_le _
      _ = 1 := Module.finrank_self (ZMod q)
  omega

/-- The cyclic Singer set `PaperLib.ZMod.singerDiffSet q ζ T` has cardinality `q + 1`. -/
theorem card_singerDiffSet {q : ℕ} [hq : Fact q.Prime] {L : Type*} [Field L] [Finite L]
    [Algebra (ZMod q) L] (hdim : Module.finrank (ZMod q) L = 3) {ζ : Lˣ}
    (hζ : ∀ u : Lˣ, u ∈ Subgroup.zpowers ζ) {T : L →ₗ[ZMod q] ZMod q} (hT : T ≠ 0) :
    #(singerDiffSet q ζ T) = q + 1 := by
  classical
  have : Fintype L := Fintype.ofFinite L
  let H := LinearMap.ker T
  have hHdim : Module.finrank (ZMod q) H = 2 := finrank_ker_eq_two hdim hT
  let f : singerDiffSet q ζ T → Projectivization (ZMod q) H := fun k ↦
    Projectivization.mk (ZMod q) ⟨((ζ ^ k.val.val : Lˣ) : L), mem_singerDiffSet_iff.mp k.property⟩
      (by simp)
  have hf_bij : Function.Bijective f := by
    constructor
    · intro k₁ k₂ hfk
      apply Subtype.ext
      apply zpow_val_proj_inj hdim hζ
      rw [Projectivization.mk_eq_mk_iff] at hfk ⊢
      rcases hfk with ⟨c, hc⟩
      exact ⟨c, congrArg Subtype.val hc⟩
    · intro p
      induction p using Projectivization.ind with
      | h w hw =>
        have hwL : (w : L) ≠ 0 := Subtype.coe_injective.ne hw
        let u : Lˣ := Units.mk0 (w : L) hwL
        obtain ⟨n, hn⟩ := hζ u
        let k : ZMod (q ^ 2 + q + 1) := (n : ZMod (q ^ 2 + q + 1))
        have hk_mem : k ∈ singerDiffSet q ζ T := by
          rw [mem_singerDiffSet_iff, ← map_zpow_eq_zero_iff_val hdim hζ T n]
          have hwn : ((ζ ^ n : Lˣ) : L) = (w : L) := congrArg Units.val hn
          rw [hwn]
          exact w.property
        refine ⟨⟨k, hk_mem⟩, ?_⟩
        have hdvd : ((q ^ 2 + q + 1 : ℕ) : ℤ) ∣ n - (k.val : ℤ) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast [k]
          simp
        obtain ⟨c, hc⟩ := (zpow_mem_range_algebraMap_iff hdim hζ (n - (k.val : ℤ))).mpr hdvd
        rw [Projectivization.mk_eq_mk_iff]
        refine ⟨c⁻¹, Subtype.ext ?_⟩
        change ((c⁻¹ : (ZMod q)ˣ) : ZMod q) • (w : L) = ((ζ ^ k.val : Lˣ) : L)
        have hw_eq : (w : L) = (c : ZMod q) • ((ζ ^ k.val : Lˣ) : L) := by
          calc
            (w : L) = ((ζ ^ n : Lˣ) : L) := (congrArg Units.val hn).symm
            _ = ((ζ ^ (n - (k.val : ℤ) + (k.val : ℤ)) : Lˣ) : L) := by ring_nf
            _ = ((ζ ^ (n - (k.val : ℤ)) : Lˣ) : L) * ((ζ ^ (k.val : ℤ) : Lˣ) : L) := by
              rw [zpow_add, Units.val_mul]
            _ = algebraMap (ZMod q) L (c : ZMod q) * ((ζ ^ k.val : Lˣ) : L) := by
              rw [hc, zpow_natCast]
            _ = (c : ZMod q) • ((ζ ^ k.val : Lˣ) : L) := (Algebra.smul_def _ _).symm
        rw [hw_eq, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  rw [← Fintype.card_coe (singerDiffSet q ζ T)]
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (Equiv.ofBijective f hf_bij),
    Projectivization.card_of_finrank_two (ZMod q) H hHdim, Nat.card_eq_fintype_card, ZMod.card]

private lemma hyperplane_shift_ne_self {q : ℕ} [hq : Fact q.Prime] {L : Type*} [Field L]
    [Finite L] [Algebra (ZMod q) L] (hdim : Module.finrank (ZMod q) L = 3) {ζ : Lˣ}
    (hζ : ∀ u : Lˣ, u ∈ Subgroup.zpowers ζ) {T : L →ₗ[ZMod q] ZMod q} (hT : T ≠ 0)
    {d : ZMod (q ^ 2 + q + 1)} (hd : d ≠ 0) :
    (LinearMap.ker T).comap (LinearMap.mulLeft (ZMod q) ((ζ ^ d.val : Lˣ) : L)) ≠
      LinearMap.ker T := by
  let H := LinearMap.ker T
  let μ : L := ((ζ ^ d.val : Lˣ) : L)
  intro heq
  have hmulH : ∀ x ∈ H, μ * x ∈ H := fun x hx ↦ by
    have hx' : x ∈ LinearMap.ker T := hx
    rw [← heq] at hx'
    exact hx'
  have hμ_notMem : μ ∉ (⊥ : IntermediateField (ZMod q) L) := by
    intro hmem
    rw [IntermediateField.mem_bot] at hmem
    rcases hmem with ⟨c, hc⟩
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero] at hc
      exact Units.ne_zero (ζ ^ d.val) hc.symm
    have hunit : ∃ u : (ZMod q)ˣ, algebraMap (ZMod q) L (u : ZMod q) =
        ((ζ ^ (d.val : ℤ) : Lˣ) : L) :=
      ⟨Units.mk0 c hc0, by rw [zpow_natCast]; exact hc⟩
    have hdvd : ((q ^ 2 + q + 1 : ℕ) : ℤ) ∣ (d.val : ℤ) :=
      (zpow_mem_range_algebraMap_iff hdim hζ (d.val : ℤ)).mp hunit
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdvd
    push_cast at hdvd
    simp only [ZMod.natCast_zmod_val] at hdvd
    exact hd hdvd
  let K : IntermediateField (ZMod q) L := IntermediateField.adjoin (ZMod q) {μ}
  have hK_ne_bot : K ≠ ⊥ := by
    intro hbot
    apply hμ_notMem
    rw [← hbot]
    exact IntermediateField.mem_adjoin_simple_self (ZMod q) μ
  have hK_gt_one : 1 < Module.finrank (ZMod q) K := by
    have hfin : Module.Finite (ZMod q) K := Module.Finite.of_finite
    have hpos : 0 < Module.finrank (ZMod q) K := Module.finrank_pos
    have hne1 : Module.finrank (ZMod q) K ≠ 1 :=
      mt IntermediateField.finrank_eq_one_iff.mp hK_ne_bot
    omega
  have htower : Module.finrank (ZMod q) K * Module.finrank K L = 3 := by
    rw [Module.finrank_mul_finrank (ZMod q) K L, hdim]
  have hdvd3 : Module.finrank (ZMod q) K ∣ 3 := ⟨Module.finrank K L, htower.symm⟩
  have hK_eq_three : Module.finrank (ZMod q) K = 3 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdvd3 with h1 | h3
    · omega
    · exact h3
  have hK_top : K = ⊤ := by
    have hsub : K.toSubalgebra = ⊤ := by
      have hfinL : FiniteDimensional (ZMod q) (⊤ : Subalgebra (ZMod q) L) :=
        Module.Finite.of_finite
      refine Subalgebra.eq_of_le_of_finrank_eq le_top ?_
      change Module.finrank (ZMod q) K = Module.finrank (ZMod q) (⊤ : Subalgebra (ZMod q) L)
      rw [hK_eq_three, subalgebra_top_finrank_eq_submodule_top_finrank, finrank_top, hdim]
    exact IntermediateField.toSubalgebra_injective hsub
  have hfinL : Module.Finite (ZMod q) L := Module.Finite.of_finite
  have halg : Algebra.IsAlgebraic (ZMod q) L := Algebra.IsAlgebraic.of_finite (ZMod q) L
  have hadj_top : Algebra.adjoin (ZMod q) {μ} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (halg.isAlgebraic μ)]
    change K.toSubalgebra = ⊤
    rw [hK_top, IntermediateField.top_toSubalgebra]
  have hHdim : Module.finrank (ZMod q) H = 2 := finrank_ker_eq_two hdim hT
  have hH_nontriv : Nontrivial H :=
    Module.nontrivial_of_finrank_pos (R := ZMod q) (M := H) (by rw [hHdim]; decide)
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  have hx₀_ne : (x₀ : L) ≠ 0 := Subtype.coe_injective.ne hx₀
  have hpoly : ∀ P : Polynomial (ZMod q), Polynomial.aeval μ P * (x₀ : L) ∈ H := by
    intro P
    induction P using Polynomial.induction_on with
    | C a =>
      rw [Polynomial.aeval_C, ← Algebra.smul_def]
      exact H.smul_mem a x₀.property
    | add p₁ p₂ hp₁ hp₂ =>
      rw [map_add, add_mul]
      exact H.add_mem hp₁ hp₂
    | monomial n a h =>
      rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X,
        mul_comm (Polynomial.aeval μ (Polynomial.C a * Polynomial.X ^ n)) μ, mul_assoc μ]
      exact hmulH _ h
  have hH_top : H = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro z
    have hmem_adj : z * (x₀ : L)⁻¹ ∈ Algebra.adjoin (ZMod q) {μ} := by
      rw [hadj_top]; trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem_adj
    rcases hmem_adj with ⟨P, hP⟩
    change Polynomial.aeval μ P = z * (x₀ : L)⁻¹ at hP
    have hz : z = Polynomial.aeval μ P * (x₀ : L) := by
      rw [hP, mul_assoc, inv_mul_cancel₀ hx₀_ne, mul_one]
    rw [hz]
    exact hpoly P
  have hH_three : Module.finrank (ZMod q) H = 3 := by
    rw [hH_top, finrank_top, hdim]
  omega

/-- **Singer's Planar Difference Set Theorem**: for any prime `q`, cubic extension `L / ZMod q`,
generator `ζ` of `Lˣ`, and nonzero `ZMod q`-linear functional `T : L →ₗ[ZMod q] ZMod q`,
the cyclic Singer set `PaperLib.ZMod.singerDiffSet q ζ T` is a planar difference set in
`ZMod (q ^ 2 + q + 1)`. -/
theorem isPlanarDiffSet_singerDiffSet {q : ℕ} [hq : Fact q.Prime] {L : Type*} [Field L]
    [Finite L] [Algebra (ZMod q) L] (hdim : Module.finrank (ZMod q) L = 3) {ζ : Lˣ}
    (hζ : ∀ u : Lˣ, u ∈ Subgroup.zpowers ζ) {T : L →ₗ[ZMod q] ZMod q} (hT : T ≠ 0) :
    PaperLib.Finset.IsPlanarDiffSet (singerDiffSet q ζ T) := by
  classical
  let H := LinearMap.ker T
  have hHdim : Module.finrank (ZMod q) H = 2 := finrank_ker_eq_two hdim hT
  have hfinL : FiniteDimensional (ZMod q) L := Module.Finite.of_finite
  intro d hd
  let μ : L := ((ζ ^ d.val : Lˣ) : L)
  let φ : L ≃ₗ[ZMod q] L := LinearEquiv.ofBijective (LinearMap.mulLeft (ZMod q) μ)
    ⟨mul_right_injective₀ (Units.ne_zero _),
      LinearMap.injective_iff_surjective.mp (mul_right_injective₀ (Units.ne_zero _))⟩
  let Hd := H.comap (LinearMap.mulLeft (ZMod q) μ)
  have hHd_eq_map : Hd = H.map φ.symm.toLinearMap := by
    ext x
    simp only [Hd, Submodule.mem_comap, LinearMap.mulLeft_apply, Submodule.mem_map,
      LinearEquiv.coe_toLinearMap]
    constructor
    · intro hx
      refine ⟨φ x, hx, ?_⟩
      exact φ.symm_apply_apply x
    · rintro ⟨y, hy, rfl⟩
      change φ (φ.symm y) ∈ H
      rw [φ.apply_symm_apply]
      exact hy
  have hHd_dim : Module.finrank (ZMod q) Hd = 2 := by
    rw [hHd_eq_map, LinearEquiv.finrank_map_eq, hHdim]
  have hHd_ne : Hd ≠ H := hyperplane_shift_ne_self hdim hζ hT hd
  have hH_lt_sup : H < H ⊔ Hd := by
    refine lt_of_le_of_ne le_sup_left fun heq ↦ hHd_ne ?_
    exact Submodule.eq_of_le_of_finrank_eq (heq ▸ le_sup_right) (hHd_dim.trans hHdim.symm)
  have hsup_dim : Module.finrank (ZMod q) (H ⊔ Hd : Submodule (ZMod q) L) = 3 := by
    have hlt := Submodule.finrank_lt_finrank_of_lt hH_lt_sup
    have hle := Submodule.finrank_le (H ⊔ Hd)
    omega
  have hinf_dim : Module.finrank (ZMod q) (H ⊓ Hd : Submodule (ZMod q) L) = 1 := by
    have hgr := Submodule.finrank_sup_add_finrank_inf_eq H Hd
    omega
  have hinf_nontriv : Nontrivial (H ⊓ Hd : Submodule (ZMod q) L) :=
    Module.nontrivial_of_finrank_pos (R := ZMod q) (M := (H ⊓ Hd : Submodule (ZMod q) L))
      (by rw [hinf_dim]; decide)
  obtain ⟨w, hw⟩ := exists_ne (0 : (H ⊓ Hd : Submodule (ZMod q) L))
  have hw_ne : (w : L) ≠ 0 := Subtype.coe_injective.ne hw
  obtain ⟨m, hm⟩ := hζ (Units.mk0 (w : L) hw_ne)
  let b₀ : ZMod (q ^ 2 + q + 1) := (m : ZMod (q ^ 2 + q + 1))
  let a₀ : ZMod (q ^ 2 + q + 1) := b₀ + d
  have hb₀_mem : b₀ ∈ singerDiffSet q ζ T := by
    rw [mem_singerDiffSet_iff, ← map_zpow_eq_zero_iff_val hdim hζ T m]
    have hwm : ((ζ ^ m : Lˣ) : L) = (w : L) := congrArg Units.val hm
    rw [hwm]
    exact w.property.1
  have ha₀_mem : a₀ ∈ singerDiffSet q ζ T := by
    rw [mem_singerDiffSet_iff]
    have ha_eq : (((b₀.val + d.val : ℕ) : ℤ) : ZMod (q ^ 2 + q + 1)) = a₀ := by
      simp [a₀]
    rw [← ha_eq, ← map_zpow_eq_zero_iff_val hdim hζ T ((b₀.val + d.val : ℕ) : ℤ)]
    have hstep1 : ((ζ ^ ((b₀.val + d.val : ℕ) : ℤ) : Lˣ) : L) =
        μ * ((ζ ^ b₀.val : Lˣ) : L) := by
      dsimp only [μ]
      rw [← Units.val_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_add, Int.natCast_add,
        add_comm (b₀.val : ℤ)]
    have hdvd : ((q ^ 2 + q + 1 : ℕ) : ℤ) ∣ m - (b₀.val : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast [b₀]
      simp
    obtain ⟨c, hc⟩ := (zpow_mem_range_algebraMap_iff hdim hζ (m - (b₀.val : ℤ))).mpr hdvd
    have hmul : (w : L) = (c : ZMod q) • ((ζ ^ b₀.val : Lˣ) : L) := by
      calc
        (w : L) = ((ζ ^ m : Lˣ) : L) := (congrArg Units.val hm).symm
        _ = ((ζ ^ (m - (b₀.val : ℤ) + (b₀.val : ℤ)) : Lˣ) : L) := by ring_nf
        _ = ((ζ ^ (m - (b₀.val : ℤ)) : Lˣ) : L) * ((ζ ^ (b₀.val : ℤ) : Lˣ) : L) := by
          rw [zpow_add, Units.val_mul]
        _ = algebraMap (ZMod q) L (c : ZMod q) * ((ζ ^ b₀.val : Lˣ) : L) := by
          rw [hc, zpow_natCast]
        _ = (c : ZMod q) • ((ζ ^ b₀.val : Lˣ) : L) := (Algebra.smul_def _ _).symm
    have hb_in_Hd : ((ζ ^ b₀.val : Lˣ) : L) ∈ Hd := by
      have hw_Hd : (w : L) ∈ Hd := w.property.2
      rw [hmul] at hw_Hd
      have hsc : ((c⁻¹ : (ZMod q)ˣ) : ZMod q) • ((c : ZMod q) • ((ζ ^ b₀.val : Lˣ) : L)) ∈ Hd :=
        Hd.smul_mem (c⁻¹ : (ZMod q)ˣ) hw_Hd
      rwa [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at hsc
    rw [hstep1]
    exact hb_in_Hd
  refine ⟨(a₀, b₀), ⟨ha₀_mem, hb₀_mem, by simp [a₀]⟩, ?_⟩
  rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
  dsimp only at ha hb hab
  have ha_eq_bd : a = b + d := (eq_add_of_sub_eq hab).trans (add_comm d b)
  have hb_in_H : ((ζ ^ b.val : Lˣ) : L) ∈ H := mem_singerDiffSet_iff.mp hb
  have hb_in_Hd : ((ζ ^ b.val : Lˣ) : L) ∈ Hd := by
    have ha_in_H : ((ζ ^ a.val : Lˣ) : L) ∈ H := mem_singerDiffSet_iff.mp ha
    change μ * ((ζ ^ b.val : Lˣ) : L) ∈ H
    change T (μ * ((ζ ^ b.val : Lˣ) : L)) = 0
    have hstep : μ * ((ζ ^ b.val : Lˣ) : L) = ((ζ ^ ((b.val + d.val : ℕ) : ℤ) : Lˣ) : L) := by
      dsimp only [μ]
      rw [← Units.val_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_add, Int.natCast_add,
        add_comm (b.val : ℤ)]
    rw [hstep, map_zpow_eq_zero_iff_val hdim hζ T ((b.val + d.val : ℕ) : ℤ)]
    have hcast : (((b.val + d.val : ℕ) : ℤ) : ZMod (q ^ 2 + q + 1)) = a := by
      simp [ha_eq_bd]
    rw [hcast]
    exact ha_in_H
  have hspan_top : (ZMod q) ∙ w = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hw).trans hinf_dim.symm)
  have hb_mem_span : (⟨((ζ ^ b.val : Lˣ) : L), ⟨hb_in_H, hb_in_Hd⟩⟩ :
      (H ⊓ Hd : Submodule (ZMod q) L)) ∈ (ZMod q) ∙ w := by
    rw [hspan_top]; trivial
  rw [Submodule.mem_span_singleton] at hb_mem_span
  rcases hb_mem_span with ⟨c₁, hc₁⟩
  have hc₁_ne : c₁ ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc₁
    exact Units.ne_zero (ζ ^ b.val) (congrArg Subtype.val hc₁).symm
  have hdvd : ((q ^ 2 + q + 1 : ℕ) : ℤ) ∣ m - (b₀.val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast [b₀]
    simp
  obtain ⟨c₂, hc₂⟩ := (zpow_mem_range_algebraMap_iff hdim hζ (m - (b₀.val : ℤ))).mpr hdvd
  have hproj_eq : Projectivization.mk (ZMod q) ((ζ ^ b.val : Lˣ) : L) (Units.ne_zero _) =
      Projectivization.mk (ZMod q) ((ζ ^ b₀.val : Lˣ) : L) (Units.ne_zero _) := by
    rw [Projectivization.mk_eq_mk_iff]
    refine ⟨Units.mk0 c₁ hc₁_ne * c₂, ?_⟩
    have hw_eq : (w : L) = (c₂ : ZMod q) • ((ζ ^ b₀.val : Lˣ) : L) := by
      calc
        (w : L) = ((ζ ^ m : Lˣ) : L) := (congrArg Units.val hm).symm
        _ = ((ζ ^ (m - (b₀.val : ℤ) + (b₀.val : ℤ)) : Lˣ) : L) := by ring_nf
        _ = ((ζ ^ (m - (b₀.val : ℤ)) : Lˣ) : L) * ((ζ ^ (b₀.val : ℤ) : Lˣ) : L) := by
          rw [zpow_add, Units.val_mul]
        _ = algebraMap (ZMod q) L (c₂ : ZMod q) * ((ζ ^ b₀.val : Lˣ) : L) := by
          rw [hc₂, zpow_natCast]
        _ = (c₂ : ZMod q) • ((ζ ^ b₀.val : Lˣ) : L) := (Algebra.smul_def _ _).symm
    have hval := congrArg Subtype.val hc₁
    change c₁ • (w : L) = ((ζ ^ b.val : Lˣ) : L) at hval
    rw [← hval, hw_eq, smul_smul]
    rfl
  have hbb₀ : b = b₀ := zpow_val_proj_inj hdim hζ hproj_eq
  subst hbb₀
  exact Prod.ext ha_eq_bd rfl

/-- The cyclic Singer set `PaperLib.ZMod.singerDiffSet q ζ T` is an additive Sidon set in
`ZMod (q ^ 2 + q + 1)`. -/
theorem isAddSidon_singerDiffSet {q : ℕ} [Fact q.Prime] {L : Type*} [Field L] [Finite L]
    [Algebra (ZMod q) L] (hdim : Module.finrank (ZMod q) L = 3) {ζ : Lˣ}
    (hζ : ∀ u : Lˣ, u ∈ Subgroup.zpowers ζ) {T : L →ₗ[ZMod q] ZMod q} (hT : T ≠ 0) :
    Set.IsAddSidon ((singerDiffSet q ζ T : Finset (ZMod (q ^ 2 + q + 1))) :
      Set (ZMod (q ^ 2 + q + 1))) :=
  (isPlanarDiffSet_singerDiffSet hdim hζ hT).isAddSidon

/-- The difference set `D - D` of a cyclic Singer set `D = PaperLib.ZMod.singerDiffSet q ζ T` covers
all of `ZMod (q ^ 2 + q + 1)`. -/
theorem singerDiffSet_sub_self_eq_univ {q : ℕ} [Fact q.Prime] {L : Type*} [Field L] [Finite L]
    [Algebra (ZMod q) L] (hdim : Module.finrank (ZMod q) L = 3) {ζ : Lˣ}
    (hζ : ∀ u : Lˣ, u ∈ Subgroup.zpowers ζ) {T : L →ₗ[ZMod q] ZMod q} (hT : T ≠ 0) :
    singerDiffSet q ζ T - singerDiffSet q ζ T = Finset.univ := by
  have hcard : #(singerDiffSet q ζ T) = q + 1 := card_singerDiffSet hdim hζ hT
  have hne : (singerDiffSet q ζ T).Nonempty := Finset.card_pos.mp (by omega)
  exact (isPlanarDiffSet_singerDiffSet hdim hζ hT).sub_self_eq_univ hne

/-- For every prime `q`, there exists a planar difference set `D ⊆ ZMod (q ^ 2 + q + 1)` of
cardinality `q + 1` which is an additive Sidon set and satisfies `D - D = Finset.univ`. -/
theorem exists_singerPlanarDiffSet {q : ℕ} (hq : q.Prime) :
    ∃ D : Finset (ZMod (q ^ 2 + q + 1)), #D = q + 1 ∧ PaperLib.Finset.IsPlanarDiffSet D ∧
      Set.IsAddSidon (D : Set (ZMod (q ^ 2 + q + 1))) ∧ D - D = Finset.univ := by
  have : Fact q.Prime := ⟨hq⟩
  let L := GaloisField q 3
  have : Fintype L := Fintype.ofFinite L
  have hdim : Module.finrank (ZMod q) L = 3 := GaloisField.finrank q (by decide)
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := Lˣ)
  let b := Module.finBasisOfFinrankEq (ZMod q) L hdim
  let T : L →ₗ[ZMod q] ZMod q := b.coord 0
  have hT : T ≠ 0 := by
    intro h0
    have h1 : T (b 0) = 1 := by simp [T]
    rw [h0, LinearMap.zero_apply] at h1
    exact zero_ne_one h1
  exact ⟨singerDiffSet q ζ T, card_singerDiffSet hdim hζ hT,
    isPlanarDiffSet_singerDiffSet hdim hζ hT, isAddSidon_singerDiffSet hdim hζ hT,
    singerDiffSet_sub_self_eq_univ hdim hζ hT⟩

/-- Explicit witness for `q = 2`: `{0, 1, 3} ⊆ ZMod 7` is a planar difference set of cardinality
`3`. -/
theorem isPlanarDiffSet_zmod_seven :
    #({0, 1, 3} : Finset (ZMod 7)) = 3 ∧
      PaperLib.Finset.IsPlanarDiffSet ({0, 1, 3} : _root_.Finset (ZMod 7)) := by
  decide

/-- Explicit witness for `q = 3`: `{0, 1, 3, 9} ⊆ ZMod 13` is a planar difference set of
cardinality `4`. -/
theorem isPlanarDiffSet_zmod_thirteen :
    #({0, 1, 3, 9} : Finset (ZMod 13)) = 4 ∧
      PaperLib.Finset.IsPlanarDiffSet ({0, 1, 3, 9} : _root_.Finset (ZMod 13)) := by
  decide

end SingerTheory

end PaperLib.ZMod

namespace PaperLib.Int

section IntervalLift

/-- For every prime `q`, lifting a Singer difference set in `ZMod (q ^ 2 + q + 1)` to
`{1, ..., q ^ 2 + q + 1} ⊆ ℤ` yields an additive Sidon set of cardinality `q + 1`. -/
theorem exists_isAddSidon_Icc_of_prime {q : ℕ} (hq : q.Prime) :
    ∃ S : Finset ℤ, S ⊆ Finset.Icc 1 (q ^ 2 + q + 1 : ℤ) ∧ #S = q + 1 ∧
      Set.IsAddSidon (S : Set ℤ) := by
  obtain ⟨D, hDcard, _, hDSidon, _⟩ := PaperLib.ZMod.exists_singerPlanarDiffSet hq
  let v := q ^ 2 + q + 1
  let ι : ZMod v → ℤ := fun r ↦ ((r - 1).val : ℤ) + 1
  have hι_inj : Function.Injective ι := by
    intro r₁ r₂ h
    have hcast : ((ι r₁ : ℤ) : ZMod v) = ((ι r₂ : ℤ) : ZMod v) := congrArg Int.cast h
    simpa [ι] using hcast
  let S : Finset ℤ := D.image ι
  refine ⟨S, ?_, ?_, ?_⟩
  · intro x hx
    rcases mem_image.mp hx with ⟨r, _, rfl⟩
    rw [mem_Icc]
    have hlt : (r - 1).val + 1 ≤ v := ZMod.val_lt (r - 1)
    have hle : (((r - 1).val + 1 : ℕ) : ℤ) ≤ (q : ℤ) ^ 2 + (q : ℤ) + 1 := by
      exact_mod_cast hlt
    push_cast at hle
    exact ⟨by dsimp only [ι]; omega, hle⟩
  · rw [Finset.card_image_of_injective D hι_inj, hDcard]
  · rw [Set.isAddSidon_iff]
    intro a ha b hb c hc d hd habcd
    rcases mem_image.mp (mem_coe.mp ha) with ⟨r₁, hr₁, rfl⟩
    rcases mem_image.mp (mem_coe.mp hb) with ⟨r₂, hr₂, rfl⟩
    rcases mem_image.mp (mem_coe.mp hc) with ⟨r₃, hr₃, rfl⟩
    rcases mem_image.mp (mem_coe.mp hd) with ⟨r₄, hr₄, rfl⟩
    have hmod : r₁ + r₂ = r₃ + r₄ := by
      have hcast : ((ι r₁ + ι r₂ : ℤ) : ZMod v) = ((ι r₃ + ι r₄ : ℤ) : ZMod v) :=
        congrArg Int.cast habcd
      simpa [ι] using hcast
    rcases (Set.isAddSidon_iff.mp hDSidon) hr₁ hr₂ hr₃ hr₄ hmod with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

/-- For every prime `q`, `q + 1 ≤ PaperLib.Int.maxSidonCardIcc (q ^ 2 + q + 1)`. -/
theorem add_one_le_maxSidonCardIcc_prime_sq_add_add_one {q : ℕ} (hq : q.Prime) :
    q + 1 ≤ maxSidonCardIcc (q ^ 2 + q + 1) := by
  obtain ⟨S, hsub, hcard, hS⟩ := exists_isAddSidon_Icc_of_prime hq
  rw [← hcard]
  exact card_le_maxSidonCardIcc (by simpa using hsub) hS

/-- Conditional short-interval prime transfer: if `α > 0` and every interval `[x - x ^ α, x]`
with `x ≥ X₁ ≥ 2` contains a prime, then there exists `C > 0` such that every interval
`{1, ..., N}` (`N ≥ 1`) contains an additive Sidon set of size at least
`N ^ (1 / 2) - C * N ^ (α / 2)`. -/
theorem exists_isAddSidon_Icc_sub_rpow_le_of_exists_prime {α X₁ : ℝ} (hα0 : 0 < α)
    (hX₁ : 2 ≤ X₁) (hprime : ∀ x : ℝ, X₁ ≤ x → ∃ p : ℕ, p.Prime ∧ x - x ^ α ≤ (p : ℝ) ∧
      (p : ℝ) ≤ x) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ∃ S : Finset ℤ, S ⊆ Finset.Icc 1 (N : ℤ) ∧ Set.IsAddSidon (S : Set ℤ) ∧
        (N : ℝ) ^ (1 / 2 : ℝ) - C * (N : ℝ) ^ (α / 2) ≤ (#S : ℝ) := by
  refine ⟨X₁ + 1, by linarith, fun N hN ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := by linarith
  have hsqrt_eq : Real.sqrt (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow N
  by_cases hbig : (X₁ + 1) ^ 2 ≤ (N : ℝ)
  · have hsqrt_ge : X₁ + 1 ≤ Real.sqrt (N : ℝ) := by
      exact Real.le_sqrt_of_sq_le hbig
    let x : ℝ := Real.sqrt (N : ℝ) - 1
    have hx_ge : X₁ ≤ x := by dsimp [x]; linarith
    have hx_pos : 0 < x := by linarith
    obtain ⟨q, hq_prime, hq_lo, hq_hi⟩ := hprime x hx_ge
    have hq_sq_le : (q ^ 2 + q + 1 : ℕ) ≤ N := by
      have hcast : ((q ^ 2 + q + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
        have h1 : (q : ℝ) ^ 2 + (q : ℝ) + 1 ≤ x ^ 2 + x + 1 := by nlinarith
        have hsqrt_sq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hN0
        push_cast
        linarith
      exact_mod_cast hcast
    obtain ⟨S, hS_sub, hS_card, hS_sidon⟩ := exists_isAddSidon_Icc_of_prime hq_prime
    have hS_subN : S ⊆ Finset.Icc 1 (N : ℤ) := by
      intro s hs
      have hs' := hS_sub hs
      rw [mem_Icc] at hs' ⊢
      have hq_sq_int : (q : ℤ) ^ 2 + (q : ℤ) + 1 ≤ (N : ℤ) := by exact_mod_cast hq_sq_le
      exact ⟨hs'.1, hs'.2.trans hq_sq_int⟩
    refine ⟨S, hS_subN, hS_sidon, ?_⟩
    have hx_le_sqrt : x ≤ Real.sqrt (N : ℝ) := by dsimp [x]; linarith
    have hx_rpow_le : x ^ α ≤ (N : ℝ) ^ (α / 2) := by
      calc
        x ^ α ≤ (Real.sqrt (N : ℝ)) ^ α := Real.rpow_le_rpow hx_pos.le hx_le_sqrt hα0.le
        _ = ((N : ℝ) ^ (1 / 2 : ℝ)) ^ α := by rw [hsqrt_eq]
        _ = (N : ℝ) ^ (α / 2) := by rw [← Real.rpow_mul hN0]; ring_nf
    have hC1 : 1 ≤ X₁ + 1 := by linarith
    have hrpow_nn : 0 ≤ (N : ℝ) ^ (α / 2) := by positivity
    have hmul : (N : ℝ) ^ (α / 2) ≤ (X₁ + 1) * (N : ℝ) ^ (α / 2) :=
      le_mul_of_one_le_left hrpow_nn hC1
    have hcard_ge : (q : ℝ) + 1 ≤ (#S : ℝ) := by
      exact_mod_cast hS_card.ge
    linarith [hsqrt_eq]
  · push Not at hbig
    have hsqrt_lt : Real.sqrt (N : ℝ) < X₁ + 1 := by
      exact (Real.sqrt_lt' (by linarith)).mpr hbig
    have hrpow_one_le : 1 ≤ (N : ℝ) ^ (α / 2) :=
      Real.one_le_rpow hN1 (by linarith)
    have hmul : X₁ + 1 ≤ (X₁ + 1) * (N : ℝ) ^ (α / 2) :=
      le_mul_of_one_le_right (by linarith) hrpow_one_le
    refine ⟨{1}, ?_, by simp, ?_⟩
    · intro s hs
      rw [mem_singleton] at hs
      subst hs
      simp only [mem_Icc, le_refl, true_and]
      exact_mod_cast hN
    · rw [card_singleton, Nat.cast_one, ← hsqrt_eq]
      linarith

/-- Conditional short-interval prime transfer for `PaperLib.Int.maxSidonCardIcc`. -/
theorem sub_rpow_le_maxSidonCardIcc_of_exists_prime {α X₁ : ℝ} (hα0 : 0 < α)
    (hX₁ : 2 ≤ X₁) (hprime : ∀ x : ℝ, X₁ ≤ x → ∃ p : ℕ, p.Prime ∧ x - x ^ α ≤ (p : ℝ) ∧
      (p : ℝ) ≤ x) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (N : ℝ) ^ (1 / 2 : ℝ) - C * (N : ℝ) ^ (α / 2) ≤ (maxSidonCardIcc N : ℝ) := by
  obtain ⟨C, hC, h⟩ := exists_isAddSidon_Icc_sub_rpow_le_of_exists_prime hα0 hX₁ hprime
  refine ⟨C, hC, fun N hN ↦ ?_⟩
  obtain ⟨S, hSN, hS, hbound⟩ := h N hN
  have hle : (#S : ℝ) ≤ (maxSidonCardIcc N : ℝ) := by
    exact_mod_cast card_le_maxSidonCardIcc hSN hS
  exact hbound.trans hle

private lemma exists_prime_sub_rpow_two_thirds :
    ∃ X₁ : ℝ, 2 ≤ X₁ ∧ ∀ x : ℝ, X₁ ≤ x →
      ∃ p : ℕ, p.Prime ∧ x - x ^ (2 / 3 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ x := by
  obtain ⟨X₀, _, hHB⟩ :=
    Nat.exists_prime_gt_and_le_add_rpow (θ := 2 / 3) (by norm_num) (by norm_num)
  refine ⟨max 8 (2 * X₀), le_trans (by norm_num) (le_max_left _ _), fun x hx ↦ ?_⟩
  have hx8 : 8 ≤ x := (le_max_left _ _).trans hx
  have hx2X₀ : 2 * X₀ ≤ x := (le_max_right _ _).trans hx
  have hx_third : 2 ≤ x ^ (1 / 3 : ℝ) := by
    have h8 : (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← h8]
    exact Real.rpow_le_rpow (by norm_num) hx8 (by norm_num)
  have hx_split : x ^ (2 / 3 : ℝ) * x ^ (1 / 3 : ℝ) = x := by
    rw [← Real.rpow_add (by linarith)]
    norm_num
  have hx_two_thirds_le : x ^ (2 / 3 : ℝ) ≤ x / 2 := by
    have hrpow_nn : 0 ≤ x ^ (2 / 3 : ℝ) := by positivity
    have h2mul : 2 * x ^ (2 / 3 : ℝ) ≤ x ^ (1 / 3 : ℝ) * x ^ (2 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right hx_third hrpow_nn
    linarith [hx_split]
  let y : ℝ := x - x ^ (2 / 3 : ℝ)
  have hy_ge : X₀ ≤ y := by dsimp [y]; linarith
  have hy_nn : 0 ≤ y := by linarith
  have hy_le : y ≤ x := sub_le_self x (by positivity)
  obtain ⟨p, hp_prime, hpy_lo, hpy_hi⟩ := hHB y hy_ge
  have hy_rpow_le : y ^ (2 / 3 : ℝ) ≤ x ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow hy_nn hy_le (by norm_num)
  exact ⟨p, hp_prime, hpy_lo.le, hpy_hi.trans (by dsimp [y]; linarith)⟩

/-- Unconditional asymptotic extremal Sidon cardinality: there exists an absolute constant `C > 0`
such that for every integer `N ≥ 1`,
`N ^ (1 / 2) - C * N ^ (1 / 3) ≤ F₂(N)` and `|F₂(N) - N ^ (1 / 2)| ≤ C * N ^ (1 / 3)`. -/
theorem exists_abs_maxSidonCardIcc_sub_sqrt_le :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (N : ℝ) ^ (1 / 2 : ℝ) - C * (N : ℝ) ^ (1 / 3 : ℝ) ≤ (maxSidonCardIcc N : ℝ) ∧
        |(maxSidonCardIcc N : ℝ) - (N : ℝ) ^ (1 / 2 : ℝ)| ≤ C * (N : ℝ) ^ (1 / 3 : ℝ) := by
  obtain ⟨X₁, hX₁, hprime⟩ := exists_prime_sub_rpow_two_thirds
  obtain ⟨C₁, _, hlo⟩ :=
    sub_rpow_le_maxSidonCardIcc_of_exists_prime (α := 2 / 3) (by norm_num) hX₁ hprime
  refine ⟨max 2 C₁, lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun N hN ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_third_ge : 1 ≤ (N : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
  have hN_quarter_le : (N : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hloN := hlo N hN
  norm_num at hloN
  have hloC : (N : ℝ) ^ (1 / 2 : ℝ) - max 2 C₁ * (N : ℝ) ^ (1 / 3 : ℝ) ≤
      (maxSidonCardIcc N : ℝ) := by
    have hmul : C₁ * (N : ℝ) ^ (1 / 3 : ℝ) ≤ max 2 C₁ * (N : ℝ) ^ (1 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    linarith
  have hhiN := maxSidonCardIcc_lt_sqrt_add_rpow_quarter_add_one hN
  rw [Real.sqrt_eq_rpow] at hhiN
  have hhiC : (maxSidonCardIcc N : ℝ) - (N : ℝ) ^ (1 / 2 : ℝ) ≤
      max 2 C₁ * (N : ℝ) ^ (1 / 3 : ℝ) := by
    have h2 : 2 * (N : ℝ) ^ (1 / 3 : ℝ) ≤ max 2 C₁ * (N : ℝ) ^ (1 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    linarith
  refine ⟨hloC, abs_le.mpr ⟨?_, hhiC⟩⟩
  linarith

/-- Unconditional asymptotic extremal Sidon cardinality written with `Real.sqrt N`: there exists an
absolute constant `C > 0` such that for every integer `N ≥ 1`,
`Real.sqrt N - C * N ^ (1 / 3) ≤ F₂(N)` and `|F₂(N) - Real.sqrt N| ≤ C * N ^ (1 / 3)`. -/
theorem exists_abs_maxSidonCardIcc_sub_realSqrt_le :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      Real.sqrt N - C * (N : ℝ) ^ (1 / 3 : ℝ) ≤ (maxSidonCardIcc N : ℝ) ∧
        |(maxSidonCardIcc N : ℝ) - Real.sqrt N| ≤ C * (N : ℝ) ^ (1 / 3 : ℝ) := by
  simpa [Real.sqrt_eq_rpow] using exists_abs_maxSidonCardIcc_sub_sqrt_le

end IntervalLift

end PaperLib.Int
