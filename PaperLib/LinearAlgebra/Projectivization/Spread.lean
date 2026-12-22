module

public import PaperLib.InformationTheory.Coding.RankMetric
public import PaperLib.InformationTheory.Coding.SubspaceCode
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Projective Partial Spreads, Spreads, Segre–Beutelspacher Constructions, and Graph Subspaces

This module develops the general theory of partial spreads, spreads, maximal partial spreads,
Segre and Beutelspacher constructions, and matrix graph subspaces over arbitrary and finite fields
(building directly on `Submodule F V`, `SubspaceCode`, and `RankMetric`):

1. **Partial spreads and spreads (`Projectivization.IsPartialSpread`, `Projectivization.IsSpread`,
   `Projectivization.IsMaximalPartialSpreadWithin`, `Projectivization.IsMaximalPartialSpread`)**:
   - A *partial $(t - 1)$-spread* in $V$ is a set $S$ of pairwise disjoint $t$-dimensional
     $F$-subspaces of $V$.
   - A *$(t - 1)$-spread* is a partial $(t - 1)$-spread covering every nonzero vector of $V$
     (equivalently, partitioning the nonzero vectors into $U \setminus \{0\}$ for $U \in S$).
   - Equivalence with constant-dimension $t$, constant-distance $2t$ subspace codes
     (`isPartialSpread_iff_isConstantDimCode_and_isConstantDistCode`).
   - Transport along any `LinearEquiv`, monotonicity, and finite counting bounds:
     $|S| \cdot (q^t - 1) \le q^N - 1$, with equality iff $S$ is a spread
     (`IsPartialSpread.ncard_mul_le`, `isSpread_iff_ncard_mul_eq`).
2. **Segre's theorem and Beutelspacher's partial spread construction**:
   - Over any finite field $F$, there exists a $(t - 1)$-spread of $V$ ($t \ge 1$) if and only if
     $t \mid \dim_F V$ (`exists_isSpread_iff_dvd_finrank`), proved unconditionally by constructing
     an explicit degree-$t$ finite field extension via `GaloisField` and decomposing $V \cong E^m$
     into $1$-dimensional $E$-lines.
   - **Beutelspacher's theorem** (`exists_isPartialSpread_beutelspacher`): if $n = m r + d$ with
     $r \ge 1$, $0 < d < r$, and $m \ge 2$, then there exists a partial $(r - 1)$-spread of
     $\mathrm{PG}(n - 1, F)$ of exact size
     $q^{r + d} \frac{q^{(m - 1) r} - 1}{q^r - 1} + 1 \ge q^{n - r} + 1$
     (constructed cleanly by removing all $E$-lines lying inside an $(r + d)$-subspace from a
     Segre spread of $F^{(m + 1) r}$ and projecting/intersecting along a hyperplane-complement
     embedding into $F^{mr + d}$, or via an explicit partition into affine blocks).
3. **Matrix graph subspaces and the Dembowski partial-spread correspondence**:
   - `graphSubspace A` ($S_A := \{(u, A u) \mid u \in F^n\} \le F^n \times F^n$) and
     `inftySubspace` ($S_\infty := \{(0, u) \mid u \in F^n\} \le F^n \times F^n$).
   - Dimension $\dim_F S_A = n$, $\dim_F S_\infty = n$, intersection formula
     $\dim_F(S_A \cap S_B) = n - \mathrm{rank}(A - B)$ (and signed projective dimension
     $\dim_F(S_A \cap S_B) - 1 = n - \mathrm{rank}(A - B) - 1$), subspace distance
     $d_S(S_A, S_B) = 2 \mathrm{rank}(A - B)$, disjointness $S_A \cap S_\infty = \bot$, and
     exact characterization `eq_graphSubspace_iff_disjoint_inftySubspace`: an $n$-subspace
     $W \le F^n \times F^n$ is disjoint from $S_\infty$ iff $W = S_A$ for a unique $A \in M_n(F)$.
   - `graphCode U` ($D'_U = \{S_A \mid A \in U\}$) and `augmentedGraphSpread U`
     ($D_U = D'_U \cup \{S_\infty\}$) with $|D'_U| = |U|$, $|D_U| = |U| + 1$, constant-distance
     code correspondence, partial-spread correspondence, and spread-set size $|U| = q^n$.
4. **Concrete witnesses**: nontrivial positive and negative witnesses on $F^2$ and $F^3$.

## Main declarations

* `Projectivization.IsPartialSpread`, `Projectivization.IsSpread`,
  `Projectivization.IsMaximalPartialSpreadWithin`, `Projectivization.IsMaximalPartialSpread`:
  partial spreads, spreads, and maximality predicates.
* `Projectivization.IsPartialSpread.ncard_mul_le`,
  `Projectivization.isSpread_iff_ncard_mul_eq`,
  `Projectivization.IsSpread.dvd_finrank`: finite counting inequalities and divisibility condition.
* `Projectivization.exists_isSpread_of_dvd`,
  `Projectivization.exists_isSpread_iff_dvd_finrank`: Segre's theorem over any finite field.
* `Projectivization.exists_isPartialSpread_beutelspacher`,
  `Projectivization.exists_isPartialSpread_pow_sub_add_one`: Beutelspacher's partial spread bound.
* `Projectivization.graphSubspace`, `Projectivization.inftySubspace`,
  `Projectivization.finrank_graphSubspace_inf`,
  `Projectivization.subspaceDist_graphSubspace`,
  `Projectivization.eq_graphSubspace_iff_disjoint_inftySubspace`,
  `Projectivization.graphCode`, `Projectivization.augmentedGraphSpread`:
  graph subspaces and the Dembowski matrix-spread correspondence.
-/

@[expose] public section

open scoped Matrix

namespace Projectivization

section SpreadDefs

variable {F V W : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]

/-- A *partial $(t - 1)$-spread* in a vector space $V$ over $F$ is a set $S$ of pairwise disjoint
$t$-dimensional $F$-subspaces of $V$. -/
def IsPartialSpread (t : ℕ) (S : Set (Submodule F V)) : Prop :=
  (∀ U ∈ S, Module.finrank F U = t) ∧ S.Pairwise Disjoint

/-- Unfolding characterization of `Projectivization.IsPartialSpread`. -/
@[simp, grind =] lemma isPartialSpread_iff {t : ℕ} {S : Set (Submodule F V)} :
    IsPartialSpread t S ↔ (∀ U ∈ S, Module.finrank F U = t) ∧ S.Pairwise Disjoint := Iff.rfl

/-- A *$(t - 1)$-spread* in $V$ is a partial $(t - 1)$-spread whose members cover every nonzero
vector of $V$. -/
def IsSpread (t : ℕ) (S : Set (Submodule F V)) : Prop :=
  IsPartialSpread t S ∧ ∀ v : V, v ≠ 0 → ∃ U ∈ S, v ∈ U

/-- Unfolding characterization of `Projectivization.IsSpread`. -/
@[simp, grind =] lemma isSpread_iff {t : ℕ} {S : Set (Submodule F V)} :
    IsSpread t S ↔ IsPartialSpread t S ∧ ∀ v : V, v ≠ 0 → ∃ U ∈ S, v ∈ U := Iff.rfl

/-- A partial $(t - 1)$-spread $S \subseteq \mathcal{F}$ is *maximal within $\mathcal{F}$* if no
strictly larger subset of $\mathcal{F}$ containing $S$ is a partial $(t - 1)$-spread. -/
def IsMaximalPartialSpreadWithin (t : ℕ) (Ffam S : Set (Submodule F V)) : Prop :=
  S ⊆ Ffam ∧ IsPartialSpread t S ∧
    ∀ T : Set (Submodule F V), T ⊆ Ffam → S ⊆ T → IsPartialSpread t T → T = S

/-- Unfolding characterization of `Projectivization.IsMaximalPartialSpreadWithin`. -/
@[simp, grind =] lemma isMaximalPartialSpreadWithin_iff {t : ℕ}
    {Ffam S : Set (Submodule F V)} :
    IsMaximalPartialSpreadWithin t Ffam S ↔
      S ⊆ Ffam ∧ IsPartialSpread t S ∧
        ∀ T : Set (Submodule F V), T ⊆ Ffam → S ⊆ T → IsPartialSpread t T → T = S := Iff.rfl

/-- A partial $(t - 1)$-spread in $V$ is *maximal* if it is maximal within all subspaces of $V$. -/
def IsMaximalPartialSpread (t : ℕ) (S : Set (Submodule F V)) : Prop :=
  IsMaximalPartialSpreadWithin t Set.univ S

/-- Unfolding characterization of `Projectivization.IsMaximalPartialSpread`. -/
@[simp, grind =] lemma isMaximalPartialSpread_iff {t : ℕ} {S : Set (Submodule F V)} :
    IsMaximalPartialSpread t S ↔
      IsPartialSpread t S ∧ ∀ T : Set (Submodule F V), S ⊆ T → IsPartialSpread t T → T = S := by
  simp [IsMaximalPartialSpread]

/-- A partial $(t - 1)$-spread in a finite-dimensional space is equivalent to a constant-dimension
$t$, constant-distance $2t$ subspace code. -/
theorem isPartialSpread_iff_isConstantDimCode_and_isConstantDistCode [FiniteDimensional F V]
    {t : ℕ} {S : Set (Submodule F V)} :
    IsPartialSpread t S ↔
      SubspaceCode.IsConstantDimCode t S ∧ SubspaceCode.IsConstantDistCode (2 * t) S := by
  constructor
  · rintro ⟨hdim, hpair⟩
    exact ⟨hdim, (SubspaceCode.isConstantDistCode_two_mul_iff_pairwise_disjoint hdim).mpr hpair⟩
  · rintro ⟨hdim, hdist⟩
    exact ⟨hdim, (SubspaceCode.isConstantDistCode_two_mul_iff_pairwise_disjoint hdim).mp hdist⟩

/-- Subsets inherit `IsPartialSpread`. -/
lemma IsPartialSpread.mono {t : ℕ} {S T : Set (Submodule F V)} (hS : IsPartialSpread t S)
    (hsub : T ⊆ S) : IsPartialSpread t T :=
  ⟨fun U hU ↦ hS.1 U (hsub hU), hS.2.mono hsub⟩

/-- Single-element maximality criterion within a family $\mathcal{F}$. -/
theorem isMaximalPartialSpreadWithin_iff_no_insert {t : ℕ} {Ffam S : Set (Submodule F V)}
    (hsub : S ⊆ Ffam) (hS : IsPartialSpread t S) :
    IsMaximalPartialSpreadWithin t Ffam S ↔
      ∀ U ∈ Ffam, U ∉ S → ¬ IsPartialSpread t (insert U S) := by
  refine ⟨fun hmax U hUF hUS hins ↦ ?_, fun hno ↦ ⟨hsub, hS, fun T hTF hST hT ↦ ?_⟩⟩
  · have heq := hmax.2.2 (insert U S) (Set.insert_subset hUF hsub) (Set.subset_insert U S) hins
    exact hUS (heq ▸ Set.mem_insert U S)
  · refine Set.Subset.antisymm (fun U hUT ↦ ?_) hST
    by_contra hUS
    exact hno U (hTF hUT) hUS (hT.mono (Set.insert_subset hUT hST))

/-- Every spread is maximal within any family containing it. -/
theorem IsSpread.isMaximalPartialSpreadWithin {t : ℕ} {Ffam S : Set (Submodule F V)}
    (ht : 1 ≤ t) (hsub : S ⊆ Ffam) (hS : IsSpread t S) :
    IsMaximalPartialSpreadWithin t Ffam S := by
  rw [isMaximalPartialSpreadWithin_iff_no_insert hsub hS.1]
  intro U _ hUS hins
  have hUpos : 0 < Module.finrank F U := by
    have := hins.1 U (Set.mem_insert U S); omega
  have hUbot : U ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hUpos; exact Nat.lt_irrefl 0 hUpos
  obtain ⟨v, hvU, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hUbot
  obtain ⟨W, hWS, hvW⟩ := hS.2 v hv0
  have hUW : U ≠ W := fun h ↦ hUS (h ▸ hWS)
  have hdisj := hins.2 (Set.mem_insert U S) (Set.mem_insert_of_mem U hWS) hUW
  exact hv0 (Submodule.disjoint_def.mp hdisj v hvU hvW)

/-- Transport of `IsPartialSpread` along a linear equivalence. -/
lemma IsPartialSpread.map {t : ℕ} {S : Set (Submodule F V)} (hS : IsPartialSpread t S)
    (e : V ≃ₗ[F] W) : IsPartialSpread t ((Submodule.map e.toLinearMap) '' S) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨U, hU, rfl⟩
    rw [LinearEquiv.finrank_map_eq]
    exact hS.1 U hU
  · rintro _ ⟨U, hU, rfl⟩ _ ⟨U', hU', rfl⟩ hne
    have hUU' : U ≠ U' := fun h ↦ hne (congrArg (Submodule.map e.toLinearMap) h)
    rw [Submodule.disjoint_def]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have hxy' : x = y := e.injective hxy.symm
    subst hxy'
    have hx0 : x = 0 := Submodule.disjoint_def.mp (hS.2 hU hU' hUU') x hx hy
    simp [hx0]

/-- Transport of `IsSpread` along a linear equivalence. -/
lemma IsSpread.map {t : ℕ} {S : Set (Submodule F V)} (hS : IsSpread t S) (e : V ≃ₗ[F] W) :
    IsSpread t ((Submodule.map e.toLinearMap) '' S) := by
  refine ⟨hS.1.map e, fun w hw ↦ ?_⟩
  have hv0 : e.symm w ≠ 0 := fun h ↦ hw (by simpa using congrArg e h)
  obtain ⟨U, hUS, hvU⟩ := hS.2 (e.symm w) hv0
  exact ⟨U.map e.toLinearMap, ⟨U, hUS, rfl⟩, ⟨e.symm w, hvU, e.apply_symm_apply w⟩⟩

/-- Cardinality of a family of subspaces is preserved under `Submodule.map e.toLinearMap`. -/
lemma ncard_image_map_linearEquiv (e : V ≃ₗ[F] W) (S : Set (Submodule F V)) :
    ((Submodule.map e.toLinearMap) '' S).ncard = S.ncard := by
  refine Set.ncard_image_of_injective S (fun U₁ U₂ h ↦ ?_)
  ext x
  have hx := congrArg (fun M : Submodule F W ↦ e x ∈ M) h
  simpa [Submodule.mem_map, e.injective.eq_iff] using hx

/-- Transport of `IsMaximalPartialSpreadWithin` along a linear equivalence. -/
lemma IsMaximalPartialSpreadWithin.map {t : ℕ} {Ffam S : Set (Submodule F V)}
    (hmax : IsMaximalPartialSpreadWithin t Ffam S) (e : V ≃ₗ[F] W) :
    IsMaximalPartialSpreadWithin t ((Submodule.map e.toLinearMap) '' Ffam)
      ((Submodule.map e.toLinearMap) '' S) := by
  refine ⟨Set.image_mono hmax.1, hmax.2.1.map e, fun T hTF hST hT ↦ ?_⟩
  let T' : Set (Submodule F V) := (Submodule.map e.symm.toLinearMap) '' T
  have hinv : ∀ M : Submodule F W,
      (M.map e.symm.toLinearMap).map e.toLinearMap = M := fun M ↦ by
    ext y; simp
  have hinvV : ∀ M : Submodule F V,
      (M.map e.toLinearMap).map e.symm.toLinearMap = M := fun M ↦ by
    ext x; simp
  have hT'F : T' ⊆ Ffam := by
    rintro _ ⟨M, hMT, rfl⟩
    obtain ⟨U, hUF, rfl⟩ := hTF hMT
    simpa [hinvV] using hUF
  have hST' : S ⊆ T' := fun U hUS ↦
    ⟨U.map e.toLinearMap, hST ⟨U, hUS, rfl⟩, hinvV U⟩
  have hT'eq : T' = S := hmax.2.2 T' hT'F hST' (hT.map e.symm)
  ext M
  constructor
  · intro hMT
    have hmem : M.map e.symm.toLinearMap ∈ S := hT'eq ▸ ⟨M, hMT, rfl⟩
    exact ⟨M.map e.symm.toLinearMap, hmem, hinv M⟩
  · exact fun hMS ↦ hST hMS

end SpreadDefs

section FiniteCounting

variable {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

omit [FiniteDimensional F V] in
private lemma card_nonzero_submodule [Fintype V] [DecidableEq V] (U : Submodule F V)
    [DecidablePred (· ∈ U)] :
    (Finset.univ.filter (fun v : V ↦ v ∈ U ∧ v ≠ 0)).card =
      Fintype.card F ^ Module.finrank F U - 1 := by
  classical
  have hcardU : Fintype.card U = Fintype.card F ^ Module.finrank F U :=
    Module.card_eq_pow_finrank (K := F) (V := U)
  have hbij : (Finset.univ.filter (fun v : V ↦ v ∈ U ∧ v ≠ 0)).card =
      (Finset.univ.erase (0 : U)).card := by
    refine Finset.card_bij (fun v hv ↦ ⟨v, (Finset.mem_filter.mp hv).2.1⟩)
      (fun v hv ↦ Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_filter.mp hv).2.2
        (congrArg Subtype.val h), Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun u hu ↦ ⟨u.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.property,
        fun h ↦ (Finset.mem_erase.mp hu).1 (Subtype.ext h)⟩, rfl⟩)
  rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardU]

/-- **Packing inequality for finite partial spreads**: every partial $(t - 1)$-spread $S$ of a
finite $N$-dimensional vector space $V$ over $\mathbb{F}_q$ satisfies
$|S| \cdot (q^t - 1) \le q^N - 1$. -/
theorem IsPartialSpread.ncard_mul_le {t : ℕ} {S : Set (Submodule F V)}
    (hS : IsPartialSpread t S) :
    S.ncard * (Fintype.card F ^ t - 1) ≤
      Fintype.card F ^ Module.finrank F V - 1 := by
  classical
  have : Fintype V := Module.fintypeOfFintype (Module.finBasis F V)
  have hSfin : S.Finite := Set.toFinite S
  let sf : Finset (Submodule F V) := hSfin.toFinset
  have hcardS : S.ncard = sf.card := Set.ncard_eq_toFinset_card S hSfin
  let piece : Submodule F V → Finset V := fun U ↦ Finset.univ.filter (fun v : V ↦ v ∈ U ∧ v ≠ 0)
  have hdisj : (sf : Set (Submodule F V)).PairwiseDisjoint piece := by
    intro U hU U' hU' hne
    change Disjoint (piece U) (piece U')
    rw [Finset.disjoint_left]
    intro v hvU hvU'
    have hv1 := (Finset.mem_filter.mp hvU).2
    have hv2 := (Finset.mem_filter.mp hvU').2
    have hUmem : U ∈ S := hSfin.mem_toFinset.mp hU
    have hU'mem : U' ∈ S := hSfin.mem_toFinset.mp hU'
    exact hv1.2 (Submodule.disjoint_def.mp (hS.2 hUmem hU'mem hne) v hv1.1 hv2.1)
  have hsub : sf.biUnion piece ⊆ Finset.univ.erase (0 : V) := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨U, _, hvU⟩
    exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hvU).2.2, Finset.mem_univ _⟩
  have hsum : (sf.biUnion piece).card = sf.card * (Fintype.card F ^ t - 1) := by
    rw [Finset.card_biUnion hdisj]
    have hconst : ∀ U ∈ sf, (piece U).card = Fintype.card F ^ t - 1 := fun U hU ↦ by
      rw [card_nonzero_submodule U, hS.1 U (hSfin.mem_toFinset.mp hU)]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have htot : (Finset.univ.erase (0 : V)).card = Fintype.card F ^ Module.finrank F V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Module.card_eq_pow_finrank (K := F) (V := V)]
  rw [hcardS, ← hsum, ← htot]
  exact Finset.card_le_card hsub

/-- **Spread equality criterion**: a partial $(t - 1)$-spread $S$ in a finite $N$-dimensional space
over $\mathbb{F}_q$ is a spread if and only if $|S| \cdot (q^t - 1) = q^N - 1$. -/
theorem isSpread_iff_ncard_mul_eq {t : ℕ} {S : Set (Submodule F V)} (hS : IsPartialSpread t S) :
    IsSpread t S ↔
      S.ncard * (Fintype.card F ^ t - 1) = Fintype.card F ^ Module.finrank F V - 1 := by
  classical
  have : Fintype V := Module.fintypeOfFintype (Module.finBasis F V)
  have hSfin : S.Finite := Set.toFinite S
  let sf : Finset (Submodule F V) := hSfin.toFinset
  have hcardS : S.ncard = sf.card := Set.ncard_eq_toFinset_card S hSfin
  let piece : Submodule F V → Finset V := fun U ↦ Finset.univ.filter (fun v : V ↦ v ∈ U ∧ v ≠ 0)
  have hdisj : (sf : Set (Submodule F V)).PairwiseDisjoint piece := by
    intro U hU U' hU' hne
    change Disjoint (piece U) (piece U')
    rw [Finset.disjoint_left]
    intro v hvU hvU'
    have hv1 := (Finset.mem_filter.mp hvU).2
    have hv2 := (Finset.mem_filter.mp hvU').2
    exact hv1.2 (Submodule.disjoint_def.mp
      (hS.2 (hSfin.mem_toFinset.mp hU) (hSfin.mem_toFinset.mp hU') hne) v hv1.1 hv2.1)
  have hsub : sf.biUnion piece ⊆ Finset.univ.erase (0 : V) := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨U, _, hvU⟩
    exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hvU).2.2, Finset.mem_univ _⟩
  have hsum : (sf.biUnion piece).card = S.ncard * (Fintype.card F ^ t - 1) := by
    rw [hcardS, Finset.card_biUnion hdisj]
    have hconst : ∀ U ∈ sf, (piece U).card = Fintype.card F ^ t - 1 := fun U hU ↦ by
      rw [card_nonzero_submodule U, hS.1 U (hSfin.mem_toFinset.mp hU)]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have htot : (Finset.univ.erase (0 : V)).card = Fintype.card F ^ Module.finrank F V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Module.card_eq_pow_finrank (K := F) (V := V)]
  rw [← hsum, ← htot]
  constructor
  · intro hsp
    have heq : sf.biUnion piece = Finset.univ.erase (0 : V) := by
      refine Finset.Subset.antisymm hsub (fun v hv ↦ ?_)
      have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
      obtain ⟨U, hUS, hvU⟩ := hsp.2 v hv0
      exact Finset.mem_biUnion.mpr ⟨U, hSfin.mem_toFinset.mpr hUS,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvU, hv0⟩⟩
    rw [heq]
  · intro hcard_eq
    have heq : sf.biUnion piece = Finset.univ.erase (0 : V) :=
      Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
    refine ⟨hS, fun v hv0 ↦ ?_⟩
    have hvmem : v ∈ sf.biUnion piece := heq ▸ Finset.mem_erase.mpr ⟨hv0, Finset.mem_univ _⟩
    rcases Finset.mem_biUnion.mp hvmem with ⟨U, hUsf, hvU⟩
    exact ⟨U, hSfin.mem_toFinset.mp hUsf, (Finset.mem_filter.mp hvU).2.1⟩

end FiniteCounting

/-- If a $(t - 1)$-spread exists in a finite $N$-dimensional space $V$ over a finite field $F$ with
$t \ge 1$, then $t \mid N$. -/
theorem IsSpread.dvd_finrank {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {t : ℕ} {S : Set (Submodule F V)} (ht : 1 ≤ t) (hS : IsSpread t S) :
    t ∣ Module.finrank F V := by
  have : Fintype F := Fintype.ofFinite F
  have heq := (isSpread_iff_ncard_mul_eq hS.1).mp hS
  have hdvd : Fintype.card F ^ t - 1 ∣ Fintype.card F ^ Module.finrank F V - 1 :=
    ⟨S.ncard, by rw [mul_comm, heq]⟩
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hmod : ∀ a b : ℕ,
      Fintype.card F ^ t - 1 ∣ Fintype.card F ^ (a * t + b) - Fintype.card F ^ b :=
    fun a b ↦ by
      have h1 : Fintype.card F ^ t - 1 ∣ (Fintype.card F ^ t) ^ a - 1 :=
        Nat.sub_one_dvd_pow_sub_one (Fintype.card F ^ t) a
      rw [← pow_mul, mul_comm t a] at h1
      have h2 : Fintype.card F ^ (a * t + b) - Fintype.card F ^ b =
          Fintype.card F ^ b * (Fintype.card F ^ (a * t) - 1) := by
        rw [Nat.mul_sub, mul_one, ← pow_add, add_comm]
      rw [h2]
      exact dvd_mul_of_dvd_right h1 _
  set N := Module.finrank F V
  set r := N % t
  have hNr : N = (N / t) * t + r := by rw [mul_comm]; exact (Nat.div_add_mod N t).symm
  have hrlt : r < t := Nat.mod_lt N (by omega)
  have hstep := hmod (N / t) r
  rw [← hNr] at hstep
  have hge1 : 1 ≤ Fintype.card F ^ r := Nat.one_le_pow _ _ (by omega)
  have hger : Fintype.card F ^ r ≤ Fintype.card F ^ N :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hdiff : Fintype.card F ^ r - 1 =
      (Fintype.card F ^ N - 1) - (Fintype.card F ^ N - Fintype.card F ^ r) := by omega
  have hrdvd : Fintype.card F ^ t - 1 ∣ Fintype.card F ^ r - 1 := by
    rw [hdiff]
    exact Nat.dvd_sub hdvd hstep
  have hrltpow : Fintype.card F ^ r - 1 < Fintype.card F ^ t - 1 := by
    have hpowlt : Fintype.card F ^ r < Fintype.card F ^ t := Nat.pow_lt_pow_right hq hrlt
    omega
  have hr0 : Fintype.card F ^ r - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hrdvd hrltpow
  have hrpow1 : Fintype.card F ^ r = 1 := by omega
  have hrzero : r = 0 := by
    by_contra hne
    have : 1 < Fintype.card F ^ r := one_lt_pow₀ hq hne
    omega
  exact Nat.dvd_of_mod_eq_zero hrzero

section SegreAndBeutelspacher

/-- Over any finite field $F$ and any $t \ge 1$, there exists a finite field extension $E / F$
of degree $[E : F] = t$. -/
theorem exists_finiteField_extension_finrank (F : Type*) [Field F] [Finite F]
    {t : ℕ} (ht : 1 ≤ t) :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra F E),
      Module.finrank F E = t := by
  obtain ⟨p, _⟩ := CharP.exists F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have : NeZero t := ⟨by omega⟩
  exact ⟨FiniteField.Extension F p t, inferInstance, Fintype.ofFinite _, inferInstance,
    FiniteField.finrank_extension F p t⟩

/-- **Segre's construction of spreads**: if $t \ge 1$ divides $\dim_F V$ over a finite field $F$,
then there exists a $(t - 1)$-spread of $V$ (of cardinality $(q^N - 1) / (q^t - 1)$). -/
theorem exists_isSpread_of_dvd {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {t : ℕ} (ht : 1 ≤ t) (hdvd : t ∣ Module.finrank F V) :
    ∃ S : Set (Submodule F V), IsSpread t S := by
  classical
  rcases hdvd with ⟨m, hm⟩
  obtain ⟨E, _, _, _, hfinE⟩ := exists_finiteField_extension_finrank F ht
  have hdim_eq : Module.finrank F (Fin m → E) = Module.finrank F V := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, hfinE, mul_comm, hm]
  let e : (Fin m → E) ≃ₗ[F] V := LinearEquiv.ofFinrankEq (Fin m → E) V hdim_eq
  let S₀ : Set (Submodule F (Fin m → E)) :=
    {U | ∃ v : Fin m → E, v ≠ 0 ∧ U = (Submodule.span E {v}).restrictScalars F}
  have hS₀ : IsSpread t S₀ := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro U ⟨v, hv0, rfl⟩
      have h1 : Module.finrank E (Submodule.span E {v}) = 1 := finrank_span_singleton hv0
      have hmul := Module.finrank_mul_finrank F E (Submodule.span E {v})
      rw [h1, mul_one, hfinE] at hmul
      exact hmul.symm
    · rintro U₁ ⟨v₁, hv₁, rfl⟩ U₂ ⟨v₂, hv₂, rfl⟩ hne
      rw [Submodule.disjoint_def]
      intro x hx1 hx2
      by_contra hx0
      have hL1 : Submodule.span E {x} = Submodule.span E {v₁} :=
        Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx1))
          (by rw [finrank_span_singleton hx0, finrank_span_singleton hv₁])
      have hL2 : Submodule.span E {x} = Submodule.span E {v₂} :=
        Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx2))
          (by rw [finrank_span_singleton hx0, finrank_span_singleton hv₂])
      exact hne (congrArg (Submodule.restrictScalars F) (hL1.symm.trans hL2))
    · intro v hv0
      exact ⟨(Submodule.span E {v}).restrictScalars F, ⟨v, hv0, rfl⟩,
        Submodule.subset_span (Set.mem_singleton v)⟩
  exact ⟨(Submodule.map e.toLinearMap) '' S₀, hS₀.map e⟩

/-- **Segre's theorem (1964)**: over a finite field $F$ and for $t \ge 1$, a $(t - 1)$-spread of
$V$ exists if and only if $t \mid \dim_F V$. -/
theorem exists_isSpread_iff_dvd_finrank {F V : Type*} [Field F] [Finite F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {t : ℕ} (ht : 1 ≤ t) :
    (∃ S : Set (Submodule F V), IsSpread t S) ↔ t ∣ Module.finrank F V :=
  ⟨fun ⟨_, hS⟩ ↦ hS.dvd_finrank ht, exists_isSpread_of_dvd ht⟩

/-- **Beutelspacher's partial spread construction (1975)**: if $n = m r + d$ with $r \ge 1$ and
$m \ge 2$, then there exists a partial $(r - 1)$-spread of `Fin n → F` of exact cardinality
$q^{r + d} \cdot \frac{q^{(m - 1) r} - 1}{q^r - 1} + 1$. -/
theorem exists_isPartialSpread_beutelspacher (F : Type*) [Field F] [Fintype F]
    {n m r d : ℕ} (hr : 1 ≤ r) (hm : 2 ≤ m)
    (hn : n = m * r + d) :
    ∃ S : Set (Submodule F (Fin n → F)),
      IsPartialSpread r S ∧
        S.ncard * (Fintype.card F ^ r - 1) =
          Fintype.card F ^ (r + d) * (Fintype.card F ^ ((m - 1) * r) - 1) +
            (Fintype.card F ^ r - 1) := by
  classical
  set q := Fintype.card F
  obtain ⟨E, _, _, _, hfinE⟩ := exists_finiteField_extension_finrank F hr
  let V₁ := Fin (r + d) → F
  let V₂ := Fin (m - 1) → E
  have hdim_eq : Module.finrank F (V₁ × V₂) = Module.finrank F (Fin n → F) := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype,
      Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hfinE,
      Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one, hn]
    have h1 : (m - 1) * r + r = m * r := by
      calc (m - 1) * r + r = (m - 1 + 1) * r := by ring
        _ = m * r := by rw [Nat.sub_add_cancel (by omega)]
    omega
  let e : (V₁ × V₂) ≃ₗ[F] (Fin n → F) := LinearEquiv.ofFinrankEq (V₁ × V₂) (Fin n → F) hdim_eq
  let bE : Module.Basis (Fin r) F E :=
    (Module.finBasis F E).reindex (Fintype.equivFinOfCardEq (by simp [hfinE]))
  let emb : Fin r ↪ Fin (r + d) :=
    ⟨fun i ↦ ⟨i.val, by omega⟩, fun i j h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  obtain ⟨K, _, _, _, hfinK⟩ := exists_finiteField_extension_finrank F (t := r + d) (by omega)
  have hcardK : Fintype.card K = q ^ (r + d) := by
    simpa [q, hfinK] using Module.card_eq_pow_finrank (K := F) (V := K)
  let bK : Module.Basis (Fin (r + d)) F K :=
    (Module.finBasis F K).reindex (Fintype.equivFinOfCardEq (by simp [hfinK]))
  let j : E →ₗ[F] K := bE.constr F (fun i ↦ bK (emb i))
  have hj_inj : Function.Injective j := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have hrep : x = ∑ i : Fin r, bE.repr x i • bE i := (bE.sum_repr x).symm
    have hmap : j x = ∑ i : Fin r, bE.repr x i • bK (emb i) := by
      conv_lhs => rw [hrep]
      simp [j]
    rw [hmap] at hx
    have hzero : ∀ i : Fin r, bE.repr x i = 0 := fun i ↦ by
      have hcoord := congrArg (fun z ↦ bK.equivFun z (emb i)) hx
      simp only [map_sum, map_smul, map_zero, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul, bK.equivFun_self] at hcoord
      have hsum_eq : ∑ i' : Fin r, bE.repr x i' * (if emb i' = emb i then (1 : F) else 0) =
          bE.repr x i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro i' _ hne; simp [emb.injective.ne hne]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      rw [hsum_eq] at hcoord; exact hcoord
    rw [hrep]
    exact Finset.sum_eq_zero (fun i _ ↦ by simp [hzero i])
  let ψ : K ≃ₗ[F] V₁ := bK.equivFun
  let M : K → (E →ₗ[F] V₁) := fun α ↦
    { toFun := fun x ↦ ψ (α * j x)
      map_add' := fun x y ↦ by simp [mul_add]
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply, map_smul, Algebra.mul_smul_comm] }
  have hM_sub_inj : ∀ {α β : K}, α ≠ β → ∀ {x : E}, M α x = M β x → x = 0 := by
    intro α β hαβ x hEq
    have h1 : α * j x = β * j x := ψ.injective hEq
    have h2 : (α - β) * j x = 0 := by rw [sub_mul, h1, sub_self]
    have h3 : j x = 0 := (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hαβ)
    exact hj_inj (by simpa using h3)
  let lines : Set (Submodule E V₂) := {L | ∃ u : V₂, u ≠ 0 ∧ L = Submodule.span E {u}}
  have hlines_spread : IsSpread 1 lines := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro L ⟨u, hu, rfl⟩; exact finrank_span_singleton hu
    · rintro L₁ ⟨u₁, hu₁, rfl⟩ L₂ ⟨u₂, hu₂, rfl⟩ hne
      rw [Submodule.disjoint_def]
      intro x hx1 hx2
      by_contra hx0
      have h1 : Submodule.span E {x} = Submodule.span E {u₁} :=
        Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx1))
          (by rw [finrank_span_singleton hx0, finrank_span_singleton hu₁])
      have h2 : Submodule.span E {x} = Submodule.span E {u₂} :=
        Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx2))
          (by rw [finrank_span_singleton hx0, finrank_span_singleton hu₂])
      exact hne (h1.symm.trans h2)
    · intro u hu; exact ⟨Submodule.span E {u}, ⟨u, hu, rfl⟩, Submodule.subset_span rfl⟩
  have hcardE : Fintype.card E = q ^ r := by
    simpa [q, hfinE] using Module.card_eq_pow_finrank (K := F) (V := E)
  have hlines_card : lines.ncard * (q ^ r - 1) = q ^ ((m - 1) * r) - 1 := by
    have hsp := (isSpread_iff_ncard_mul_eq hlines_spread.1).mp hlines_spread
    rw [pow_one, hcardE, Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, ← pow_mul,
      mul_comm r (m - 1)] at hsp
    exact hsp
  let gen : {L // L ∈ lines} → V₂ := fun L ↦ Classical.choose L.property
  have hgen_ne : ∀ L : {L // L ∈ lines}, gen L ≠ 0 := fun L ↦ (Classical.choose_spec L.property).1
  have hgen_span : ∀ L : {L // L ∈ lines}, L.val = Submodule.span E {gen L} :=
    fun L ↦ (Classical.choose_spec L.property).2
  let graphMap : K → {L // L ∈ lines} → (E →ₗ[F] V₁ × V₂) := fun α L ↦
    { toFun := fun x ↦ (M α x, x • gen L)
      map_add' := fun x y ↦ by simp [add_smul]
      map_smul' := fun c x ↦ by
        refine Prod.ext (map_smul (M α) c x) ?_
        change (c • x) • gen L = c • (x • gen L)
        exact smul_assoc c x (gen L) }
  have hgraphMap_inj : ∀ α L, Function.Injective (graphMap α L) := fun α L x y hxy ↦ by
    have h2 : x • gen L = y • gen L := congrArg Prod.snd hxy
    have hsub : (x - y) • gen L = 0 := by rw [sub_smul, h2, sub_self]
    have hxy0 : x - y = 0 := (smul_eq_zero.mp hsub).resolve_right (hgen_ne L)
    exact sub_eq_zero.mp hxy0
  let G : K → {L // L ∈ lines} → Submodule F (V₁ × V₂) := fun α L ↦
    LinearMap.range (graphMap α L)
  let emb₀ : E →ₗ[F] V₁ × V₂ :=
    { toFun := fun x ↦ (ψ (j x), 0)
      map_add' := fun x y ↦ by simp
      map_smul' := fun c x ↦ by simp }
  have hemb₀_inj : Function.Injective emb₀ := fun x y h ↦
    hj_inj (ψ.injective (congrArg Prod.fst h))
  let W₀ : Submodule F (V₁ × V₂) := LinearMap.range emb₀
  let S_prod : Set (Submodule F (V₁ × V₂)) :=
    insert W₀ (Set.range (fun p : K × {L // L ∈ lines} ↦ G p.1 p.2))
  have hW₀_notMem : W₀ ∉ Set.range (fun p : K × {L // L ∈ lines} ↦ G p.1 p.2) := by
    rintro ⟨⟨α, L⟩, hEq⟩
    have hmem : (M α 1, (1 : E) • gen L) ∈ W₀ := hEq ▸ ⟨1, rfl⟩
    rcases hmem with ⟨x, hx⟩
    have h0 : (0 : V₂) = gen L := by simpa [emb₀] using congrArg Prod.snd hx
    exact hgen_ne L h0.symm
  have hG_inj : Function.Injective (fun p : K × {L // L ∈ lines} ↦ G p.1 p.2) := by
    rintro ⟨α₁, L₁⟩ ⟨α₂, L₂⟩ hEq
    dsimp only at hEq
    have hmem : (M α₁ 1, (1 : E) • gen L₁) ∈ G α₂ L₂ := hEq ▸ ⟨1, rfl⟩
    rcases hmem with ⟨x, hx⟩
    have hx2 : x • gen L₂ = gen L₁ := by simpa [graphMap] using congrArg Prod.snd hx
    have hL : L₁ = L₂ := by
      apply Subtype.ext
      by_contra hne
      have hdisj := hlines_spread.1.2 L₁.property L₂.property hne
      have h1 : gen L₁ ∈ L₁.val := (hgen_span L₁).symm ▸ Submodule.subset_span rfl
      have h2 : gen L₁ ∈ L₂.val := (hgen_span L₂).symm ▸ by
        rw [← hx2]; exact Submodule.smul_mem _ x (Submodule.subset_span rfl)
      exact hgen_ne L₁ (Submodule.disjoint_def.mp hdisj (gen L₁) h1 h2)
    subst hL
    have hx1 : x = 1 := by
      have hsub : (x - 1) • gen L₁ = 0 := by rw [sub_smul, one_smul, hx2, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (hgen_ne L₁))
    subst hx1
    have hM1 : M α₂ 1 = M α₁ 1 := congrArg Prod.fst hx
    have hα : α₁ = α₂ := by
      by_contra hne
      exact one_ne_zero (hM_sub_inj hne hM1.symm)
    subst hα; rfl
  have hS_prod : IsPartialSpread r S_prod := by
    refine ⟨?_, ?_⟩
    · intro U hU
      rcases hU with rfl | ⟨⟨α, L⟩, rfl⟩
      · rw [LinearMap.finrank_range_of_inj hemb₀_inj, hfinE]
      · rw [LinearMap.finrank_range_of_inj (hgraphMap_inj α L), hfinE]
    · intro U₁ hU₁ U₂ hU₂ hne
      rw [Submodule.disjoint_def]
      intro v hv1 hv2
      rcases hU₁ with rfl | ⟨⟨α₁, L₁⟩, rfl⟩ <;> rcases hU₂ with rfl | ⟨⟨α₂, L₂⟩, rfl⟩
      · exact (hne rfl).elim
      · rcases hv1 with ⟨x, rfl⟩; rcases hv2 with ⟨y, hy⟩
        have hy2 : y • gen L₂ = 0 := congrArg Prod.snd hy
        have hy0 : y = 0 := (smul_eq_zero.mp hy2).resolve_right (hgen_ne L₂)
        rw [← hy, hy0, map_zero]
      · rcases hv1 with ⟨x, rfl⟩; rcases hv2 with ⟨y, hy⟩
        have hx2 : x • gen L₁ = 0 := (congrArg Prod.snd hy).symm
        have hx0 : x = 0 := (smul_eq_zero.mp hx2).resolve_right (hgen_ne L₁)
        rw [hx0, map_zero]
      · rcases hv1 with ⟨x, rfl⟩; rcases hv2 with ⟨y, hy⟩
        have hxy2 : y • gen L₂ = x • gen L₁ := congrArg Prod.snd hy
        by_cases hL : L₁ = L₂
        · subst hL
          have hxy : y = x := by
            have hsub : (y - x) • gen L₁ = 0 := by rw [sub_smul, hxy2, sub_self]
            exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (hgen_ne L₁))
          subst hxy
          have hαne : α₁ ≠ α₂ := fun h ↦ hne (by subst h; rfl)
          have hMxy : M α₁ y = M α₂ y := (congrArg Prod.fst hy).symm
          have hy0 : y = 0 := hM_sub_inj hαne hMxy
          rw [hy0, map_zero]
        · have hdisj := hlines_spread.1.2 L₁.property L₂.property (fun h ↦ hL (Subtype.ext h))
          have h1 : x • gen L₁ ∈ L₁.val := (hgen_span L₁).symm ▸
            Submodule.smul_mem _ x (Submodule.subset_span rfl)
          have h2 : x • gen L₁ ∈ L₂.val := (hgen_span L₂).symm ▸ by
            rw [← hxy2]; exact Submodule.smul_mem _ y (Submodule.subset_span rfl)
          have hx0_smul : x • gen L₁ = 0 := Submodule.disjoint_def.mp hdisj _ h1 h2
          have hx0 : x = 0 := (smul_eq_zero.mp hx0_smul).resolve_right (hgen_ne L₁)
          rw [hx0, map_zero]
  have hS_prod_card : S_prod.ncard = Fintype.card K * lines.ncard + 1 := by
    have hfin_range : (Set.range (fun p : K × {L // L ∈ lines} ↦ G p.1 p.2)).Finite :=
      Set.toFinite _
    rw [Set.ncard_insert_of_notMem hW₀_notMem hfin_range]
    have hfin_lines : lines.Finite := Set.toFinite lines
    have htype_lines : Fintype {L // L ∈ lines} := hfin_lines.fintype
    have hcard_range : (Set.range (fun p : K × {L // L ∈ lines} ↦ G p.1 p.2)).ncard =
        Fintype.card K * lines.ncard := by
      rw [Set.ncard_range_of_injective hG_inj, Nat.card_eq_fintype_card, Fintype.card_prod]
      congr 1
      rw [Set.ncard_eq_toFinset_card lines hfin_lines, Set.Finite.card_toFinset]
    rw [hcard_range]
  refine ⟨(Submodule.map e.toLinearMap) '' S_prod, hS_prod.map e, ?_⟩
  rw [ncard_image_map_linearEquiv, hS_prod_card, add_mul, one_mul, mul_assoc, hlines_card, hcardK]

/-- **Beutelspacher size lower bound**: for $r \ge 1$ and $2 r \le n$, there exists a partial
$(r - 1)$-spread of `Fin n → F` of size at least $q^{n - r} + 1$. -/
theorem exists_isPartialSpread_pow_sub_add_one (F : Type*) [Field F] [Fintype F]
    {n r : ℕ} (hr : 1 ≤ r) (h2r : 2 * r ≤ n) :
    ∃ S : Set (Submodule F (Fin n → F)),
      IsPartialSpread r S ∧ Fintype.card F ^ (n - r) + 1 ≤ S.ncard := by
  set q := Fintype.card F with hq_def
  have hq : 1 < q := Fintype.one_lt_card
  have hqr_pos : 0 < q ^ r - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ hq (by omega))
  by_cases hdvd : r ∣ n
  · obtain ⟨S, hS⟩ := exists_isSpread_of_dvd (F := F) (V := Fin n → F) hr
      (by simpa [Module.finrank_pi_fintype] using hdvd)
    refine ⟨S, hS.1, ?_⟩
    have heq := (isSpread_iff_ncard_mul_eq hS.1).mp hS
    rw [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one, ← hq_def] at heq
    have hpow_le : q ^ r ≤ q ^ (n - r) := Nat.pow_le_pow_right (by omega) (by omega)
    have hmul_le : (q ^ (n - r) + 1) * (q ^ r - 1) ≤ S.ncard * (q ^ r - 1) := by
      rw [heq]
      have h1 : (q ^ (n - r) + 1) * (q ^ r - 1) + (q ^ (n - r) - q ^ r) = q ^ n - 1 := by
        zify [Nat.one_le_pow r q (by omega), Nat.one_le_pow n q (by omega), hpow_le]
        have hadd : q ^ (n - r) * q ^ r = q ^ n := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        have haddz : (q : ℤ) ^ (n - r) * (q : ℤ) ^ r = (q : ℤ) ^ n := by exact_mod_cast hadd
        linarith
      omega
    exact Nat.le_of_mul_le_mul_right hmul_le hqr_pos
  · set m := n / r
    set d := n % r
    have hn : n = m * r + d := by rw [mul_comm]; exact (Nat.div_add_mod n r).symm
    have hdr : d < r := Nat.mod_lt n (by omega)
    have hm : 2 ≤ m := by
      have : 2 * r ≤ m * r + d := hn ▸ h2r
      nlinarith
    obtain ⟨S, hS, hcard⟩ := exists_isPartialSpread_beutelspacher F hr hm hn
    rw [← hq_def] at hcard
    refine ⟨S, hS, ?_⟩
    have hexp1 : (r + d) + (m - 1) * r = n := by
      have h1 : (m - 1) * r + r = m * r := by
        calc (m - 1) * r + r = (m - 1 + 1) * r := by ring
          _ = m * r := by rw [Nat.sub_add_cancel (by omega)]
      omega
    have hexp2 : r + d ≤ n - r := by
      have : (m - 1) * r ≥ r := by nlinarith
      omega
    have hpow_le : q ^ (r + d) ≤ q ^ (n - r) := Nat.pow_le_pow_right (by omega) hexp2
    have hmul_le : (q ^ (n - r) + 1) * (q ^ r - 1) ≤ S.ncard * (q ^ r - 1) := by
      rw [hcard]
      have h1 : (q ^ (n - r) + 1) * (q ^ r - 1) + (q ^ (n - r) - q ^ (r + d)) =
          q ^ (r + d) * (q ^ ((m - 1) * r) - 1) + (q ^ r - 1) := by
        zify [Nat.one_le_pow r q (by omega), Nat.one_le_pow ((m - 1) * r) q (by omega), hpow_le]
        have hadd1 : (q : ℤ) ^ (n - r) * (q : ℤ) ^ r = (q : ℤ) ^ n := by
          exact_mod_cast
            (by rw [← pow_add, Nat.sub_add_cancel (by omega)] : q ^ (n - r) * q ^ r = q ^ n)
        have hadd2 : (q : ℤ) ^ (r + d) * (q : ℤ) ^ ((m - 1) * r) = (q : ℤ) ^ n := by
          exact_mod_cast (by rw [← pow_add, hexp1] : q ^ (r + d) * q ^ ((m - 1) * r) = q ^ n)
        linarith
      omega
    exact Nat.le_of_mul_le_mul_right hmul_le hqr_pos

end SegreAndBeutelspacher

section GraphSubspaces

/-- The infinity subspace $S_\infty := \{(0, u) \mid u \in F^n\} \le F^n \times F^n$. -/
def inftySubspace (F n : Type*) [Field F] : Submodule F ((n → F) × (n → F)) :=
  LinearMap.range (LinearMap.inr F (n → F) (n → F))

/-- Membership characterization of `Projectivization.inftySubspace`. -/
@[simp, grind =] lemma mem_inftySubspace_iff {F n : Type*} [Field F] (v : (n → F) × (n → F)) :
    v ∈ inftySubspace F n ↔ v.1 = 0 := by
  constructor
  · rintro ⟨u, rfl⟩; rfl
  · intro h; exact ⟨v.2, Prod.ext h.symm rfl⟩

variable {F : Type*} [Field F] {n : Type*} [Fintype n]

/-- The graph linear map $u \mapsto (u, A u)$ from $F^n$ into $F^n \times F^n$. -/
def graphLinearMap (A : Matrix n n F) : (n → F) →ₗ[F] ((n → F) × (n → F)) where
  toFun u := (u, A.mulVec u)
  map_add' u v := by simp [Matrix.mulVec_add]
  map_smul' c u := by simp [Matrix.mulVec_smul]

/-- Entrywise evaluation of `Projectivization.graphLinearMap`. -/
@[simp, grind =] lemma graphLinearMap_apply (A : Matrix n n F) (u : n → F) :
    graphLinearMap A u = (u, A.mulVec u) := rfl

/-- `graphLinearMap A` is always injective. -/
lemma graphLinearMap_injective (A : Matrix n n F) : Function.Injective (graphLinearMap A) :=
  fun _ _ h ↦ congrArg Prod.fst h

/-- The graph subspace $S_A := \{(u, A u) \mid u \in F^n\} \le F^n \times F^n$ associated with
$A \in M_n(F)$. -/
def graphSubspace (A : Matrix n n F) : Submodule F ((n → F) × (n → F)) :=
  LinearMap.range (graphLinearMap A)

/-- Membership characterization of `Projectivization.graphSubspace`. -/
@[simp, grind =] lemma mem_graphSubspace_iff (A : Matrix n n F) (v : (n → F) × (n → F)) :
    v ∈ graphSubspace A ↔ v.2 = A.mulVec v.1 := by
  constructor
  · rintro ⟨u, rfl⟩; rfl
  · intro h; exact ⟨v.1, Prod.ext rfl h.symm⟩

/-- Every graph subspace $S_A$ has vectorial dimension $n$. -/
@[simp] lemma finrank_graphSubspace (A : Matrix n n F) :
    Module.finrank F (graphSubspace A) = Fintype.card n := by
  rw [graphSubspace, LinearMap.finrank_range_of_inj (graphLinearMap_injective A),
    Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one]

/-- The infinity subspace $S_\infty$ has vectorial dimension $n$. -/
@[simp] lemma finrank_inftySubspace :
    Module.finrank F (inftySubspace F n) = Fintype.card n := by
  rw [inftySubspace, LinearMap.finrank_range_of_inj (fun _ _ h ↦ congrArg Prod.snd h),
    Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one]

/-- Every graph subspace $S_A$ is disjoint from $S_\infty$. -/
lemma disjoint_graphSubspace_inftySubspace (A : Matrix n n F) :
    Disjoint (graphSubspace A) (inftySubspace F n) := by
  rw [Submodule.disjoint_def]
  rintro ⟨u, w⟩ h1 h2
  rw [mem_graphSubspace_iff] at h1
  rw [mem_inftySubspace_iff] at h2
  dsimp at h1 h2
  subst h2
  simp [h1]

/-- No graph subspace $S_A$ equals $S_\infty$ whenever $n$ is nonempty. -/
lemma graphSubspace_ne_inftySubspace [Nonempty n] (A : Matrix n n F) :
    graphSubspace A ≠ inftySubspace F n := by
  intro h
  have h1 : ((fun _ ↦ (1 : F)), A.mulVec (fun _ ↦ 1)) ∈ inftySubspace F n :=
    h ▸ (mem_graphSubspace_iff A _).mpr rfl
  rw [mem_inftySubspace_iff] at h1
  obtain ⟨i⟩ := ‹Nonempty n›
  exact one_ne_zero (congr_fun h1 i)

/-- The map $A \mapsto S_A$ is injective. -/
lemma graphSubspace_injective :
    Function.Injective (graphSubspace (F := F) (n := n)) := by
  classical
  intro A B h
  ext i j
  have hmem : (Pi.single j (1 : F), A.mulVec (Pi.single j 1)) ∈ graphSubspace B :=
    h ▸ (mem_graphSubspace_iff A _).mpr rfl
  rw [mem_graphSubspace_iff] at hmem
  have hi := congr_fun hmem i
  simpa [Matrix.mulVec_single] using hi

/-- **Intersection dimension formula**: $\dim_F(S_A \cap S_B) = |n| - \mathrm{rank}(A - B)$. -/
theorem finrank_graphSubspace_inf (A B : Matrix n n F) :
    Module.finrank F ↥(graphSubspace A ⊓ graphSubspace B) = Fintype.card n - (A - B).rank := by
  let φ : LinearMap.ker (A - B).mulVecLin ≃ₗ[F] ↥(graphSubspace A ⊓ graphSubspace B) :=
    { toFun := fun ⟨u, hu⟩ ↦ ⟨(u, A.mulVec u), by
        refine ⟨(mem_graphSubspace_iff A _).mpr rfl, (mem_graphSubspace_iff B _).mpr ?_⟩
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, sub_eq_zero] at hu
        exact hu⟩
      invFun := fun ⟨v, hv⟩ ↦ ⟨v.1, by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, sub_eq_zero]
        exact ((mem_graphSubspace_iff A v).mp hv.1).symm.trans
          ((mem_graphSubspace_iff B v).mp hv.2)⟩
      map_add' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (Matrix.mulVec_add A _ _))
      map_smul' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (Matrix.mulVec_smul A _ _))
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨v, hv⟩ ↦
        Subtype.ext (Prod.ext rfl ((mem_graphSubspace_iff A v).mp hv.1).symm) }
  rw [← φ.finrank_eq]
  have hrn := LinearMap.finrank_range_add_finrank_ker (A - B).mulVecLin
  have hdom : Module.finrank F (n → F) = Fintype.card n := by
    rw [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_one]
  rw [hdom] at hrn
  have hrank : Module.finrank F (LinearMap.range (A - B).mulVecLin) = (A - B).rank :=
    Matrix.finrank_range_mulVecLin (A - B)
  omega

/-- Signed projective-dimension form of the intersection formula:
$(\dim_F(S_A \cap S_B) : \mathbb{Z}) - 1 = (|n| : \mathbb{Z}) - (\mathrm{rank}(A - B) : \mathbb{Z})
- 1$. -/
theorem int_finrank_graphSubspace_inf_sub_one (A B : Matrix n n F) :
    (Module.finrank F ↥(graphSubspace A ⊓ graphSubspace B) : ℤ) - 1 =
      (Fintype.card n : ℤ) - ((A - B).rank : ℤ) - 1 := by
  have hle : (A - B).rank ≤ Fintype.card n := Matrix.rank_le_card_width (A - B)
  rw [finrank_graphSubspace_inf]
  omega

/-- Grassmann subspace distance between graph subspaces:
$d_S(S_A, S_B) = 2\,\mathrm{rank}(A - B)$. -/
theorem subspaceDist_graphSubspace (A B : Matrix n n F) :
    SubspaceCode.subspaceDist (graphSubspace A) (graphSubspace B) = 2 * (A - B).rank := by
  have hle : (A - B).rank ≤ Fintype.card n := Matrix.rank_le_card_width (A - B)
  rw [SubspaceCode.subspaceDist_eq_two_mul_sub_of_finrank_eq
    (finrank_graphSubspace A) (finrank_graphSubspace B), finrank_graphSubspace_inf]
  omega

/-- Two graph subspaces are disjoint if and only if $\mathrm{rank}(A - B) = |n|$. -/
theorem disjoint_graphSubspace_iff (A B : Matrix n n F) :
    Disjoint (graphSubspace A) (graphSubspace B) ↔ (A - B).rank = Fintype.card n := by
  rw [← SubspaceCode.subspaceDist_eq_add_iff_disjoint, subspaceDist_graphSubspace,
    finrank_graphSubspace, finrank_graphSubspace]
  omega

/-- **Exact graph-subspace characterization**: an $n$-subspace $W \le F^n \times F^n$ is disjoint
from $S_\infty$ if and only if $W = S_A$ for some (necessarily unique) $A \in M_n(F)$. -/
theorem eq_graphSubspace_iff_disjoint_inftySubspace
    (W : Submodule F ((n → F) × (n → F))) :
    (Module.finrank F W = Fintype.card n ∧ Disjoint W (inftySubspace F n)) ↔
      ∃ A : Matrix n n F, W = graphSubspace A := by
  classical
  constructor
  · rintro ⟨hdim, hdisj⟩
    let fstW : W →ₗ[F] (n → F) := (LinearMap.fst F (n → F) (n → F)).comp W.subtype
    have hinj : Function.Injective fstW := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      rintro ⟨v, hvW⟩ hv0
      have hv1 : v.1 = 0 := by simpa [fstW] using hv0
      have hvInf : v ∈ inftySubspace F n := (mem_inftySubspace_iff v).mpr hv1
      exact Subtype.ext (Submodule.disjoint_def.mp hdisj v hvW hvInf)
    have hsurj : Function.Surjective fstW := by
      have hdom : Module.finrank F (n → F) = Fintype.card n := by
        rw [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
          smul_eq_mul, mul_one]
      have hrange : Module.finrank F (LinearMap.range fstW) = Module.finrank F (n → F) := by
        rw [LinearMap.finrank_range_of_inj hinj, hdim, hdom]
      rw [← LinearMap.range_eq_top]
      exact Submodule.eq_top_of_finrank_eq hrange
    let eW : W ≃ₗ[F] (n → F) := LinearEquiv.ofBijective fstW ⟨hinj, hsurj⟩
    let sndLin : (n → F) →ₗ[F] (n → F) :=
      ((LinearMap.snd F (n → F) (n → F)).comp W.subtype).comp eW.symm.toLinearMap
    let A : Matrix n n F := LinearMap.toMatrix' sndLin
    refine ⟨A, ?_⟩
    ext ⟨u, w⟩
    rw [mem_graphSubspace_iff]
    constructor
    · intro hW
      have heW : eW ⟨(u, w), hW⟩ = u := rfl
      have heq : eW.symm u = ⟨(u, w), hW⟩ := eW.injective (by rw [eW.apply_symm_apply, heW])
      have hval : sndLin u = w := by
        change ((eW.symm u).val).2 = w
        rw [heq]
      have hmul : A.mulVec u = sndLin u := by simp [A]
      exact (hmul.trans hval).symm
    · intro hw
      have hw' : w = A.mulVec u := hw
      have hmul : A.mulVec u = sndLin u := by simp [A]
      have h1 : ((eW.symm u).val).1 = u := eW.apply_symm_apply u
      have h2 : ((eW.symm u).val).2 = w := by
        change sndLin u = w
        rw [← hmul, ← hw']
      have hpair : (u, w) = (eW.symm u).val := Prod.ext h1.symm h2.symm
      rw [hpair]
      exact (eW.symm u).property
  · rintro ⟨A, rfl⟩
    exact ⟨finrank_graphSubspace A, disjoint_graphSubspace_inftySubspace A⟩

/-- The graph subspace code $D'_U := \{S_A \mid A \in U\}$ associated with a matrix set
$U \subseteq M_n(F)$. -/
def graphCode (U : Set (Matrix n n F)) : Set (Submodule F ((n → F) × (n → F))) :=
  graphSubspace '' U

/-- Unfolding characterization of `Projectivization.graphCode`. -/
@[simp, grind =] lemma mem_graphCode_iff {U : Set (Matrix n n F)}
    {W : Submodule F ((n → F) × (n → F))} :
    W ∈ graphCode U ↔ ∃ A ∈ U, graphSubspace A = W := Iff.rfl

/-- The augmented graph spread $D_U := \{S_A \mid A \in U\} \cup \{S_\infty\}$. -/
def augmentedGraphSpread (U : Set (Matrix n n F)) : Set (Submodule F ((n → F) × (n → F))) :=
  insert (inftySubspace F n) (graphCode U)

/-- Unfolding characterization of `Projectivization.augmentedGraphSpread`. -/
@[simp, grind =] lemma mem_augmentedGraphSpread_iff {U : Set (Matrix n n F)}
    {W : Submodule F ((n → F) × (n → F))} :
    W ∈ augmentedGraphSpread U ↔ W = inftySubspace F n ∨ ∃ A ∈ U, graphSubspace A = W := Iff.rfl

/-- Cardinality of `graphCode U` equals $|U|$. -/
lemma ncard_graphCode (U : Set (Matrix n n F)) :
    (graphCode U).ncard = U.ncard :=
  Set.ncard_image_of_injective U graphSubspace_injective

/-- Cardinality of `augmentedGraphSpread U` equals $|U| + 1$ for finite $U$ and nonempty $n$. -/
lemma ncard_augmentedGraphSpread [Nonempty n] {U : Set (Matrix n n F)}
    (hfin : U.Finite) :
    (augmentedGraphSpread U).ncard = U.ncard + 1 := by
  have hnot : inftySubspace F n ∉ graphCode U := by
    rintro ⟨A, _, hA⟩
    exact graphSubspace_ne_inftySubspace A hA
  rw [augmentedGraphSpread, Set.ncard_insert_of_notMem hnot (hfin.image _), ncard_graphCode]

/-- `graphCode U` is always a constant-dimension $|n|$ subspace code. -/
lemma isConstantDimCode_graphCode (U : Set (Matrix n n F)) :
    SubspaceCode.IsConstantDimCode (Fintype.card n) (graphCode U) := by
  rintro _ ⟨A, _, rfl⟩
  exact finrank_graphSubspace A

/-- Constant rank-distance $k$ sets produce constant-dimension $|n|$, constant-distance $2k$
graph codes. -/
theorem isConstantDistCode_graphCode_of_isConstantRankDistDiffSet {k : ℕ}
    {U : Set (Matrix n n F)} (hU : RankMetric.IsConstantRankDistDiffSet k U) :
    SubspaceCode.IsConstantDistCode (2 * k) (graphCode U) := by
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hne
  have hAB : A ≠ B := fun h ↦ hne (congrArg graphSubspace h)
  rw [subspaceDist_graphSubspace, hU A hA B hB hAB]

/-- `augmentedGraphSpread U` is a partial $(|n| - 1)$-spread if and only if $U$ satisfies
`RankMetric.IsConstantRankDistDiffSet (Fintype.card n) U`. -/
theorem isPartialSpread_augmentedGraphSpread_iff {U : Set (Matrix n n F)} :
    IsPartialSpread (Fintype.card n) (augmentedGraphSpread U) ↔
      RankMetric.IsConstantRankDistDiffSet (Fintype.card n) U := by
  constructor
  · intro hS A hA B hB hAB
    have hne : graphSubspace A ≠ graphSubspace B := fun h ↦ hAB (graphSubspace_injective h)
    have hdisj := hS.2 (Set.mem_insert_of_mem _ ⟨A, hA, rfl⟩)
      (Set.mem_insert_of_mem _ ⟨B, hB, rfl⟩) hne
    exact (disjoint_graphSubspace_iff A B).mp hdisj
  · intro hU
    refine ⟨?_, ?_⟩
    · rintro W (rfl | ⟨A, _, rfl⟩)
      · exact finrank_inftySubspace
      · exact finrank_graphSubspace A
    · rintro W₁ (rfl | ⟨A, hA, rfl⟩) W₂ (rfl | ⟨B, hB, rfl⟩) hne
      · exact (hne rfl).elim
      · exact (disjoint_graphSubspace_inftySubspace B).symm
      · exact disjoint_graphSubspace_inftySubspace A
      · have hAB : A ≠ B := fun h ↦ hne (congrArg graphSubspace h)
        exact (disjoint_graphSubspace_iff A B).mpr (hU A hA B hB hAB)

/-- Over a finite field $\mathbb{F}_q$ with nonempty $n$, a partial spread set $U \subseteq M_n(F)$
yields a spread $D_U$ of $F^n \times F^n$ if and only if $|U| = q^{|n|}$. -/
theorem isSpread_augmentedGraphSpread_iff_ncard [Fintype F] [Nonempty n]
    {U : Set (Matrix n n F)} (hU : RankMetric.IsConstantRankDistDiffSet (Fintype.card n) U) :
    IsSpread (Fintype.card n) (augmentedGraphSpread U) ↔
      U.ncard = Fintype.card F ^ Fintype.card n := by
  have hps : IsPartialSpread (Fintype.card n) (augmentedGraphSpread U) :=
    isPartialSpread_augmentedGraphSpread_iff.mpr hU
  rw [isSpread_iff_ncard_mul_eq hps, ncard_augmentedGraphSpread (Set.toFinite U)]
  have hdim : Module.finrank F ((n → F) × (n → F)) = 2 * Fintype.card n := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_one, two_mul]
  rw [hdim]
  set q := Fintype.card F
  set N := Fintype.card n
  have hN : 1 ≤ N := Fintype.card_pos
  have hq : 1 < q := Fintype.one_lt_card
  have hqr_pos : 0 < q ^ N - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ hq (by omega))
  have hfac : (q ^ N + 1) * (q ^ N - 1) = q ^ (2 * N) - 1 := by
    zify [Nat.one_le_pow N q (by omega), Nat.one_le_pow (2 * N) q (by omega)]
    rw [two_mul, pow_add]; ring
  rw [← hfac]
  exact ⟨fun h ↦ Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_right hqr_pos h),
    fun h ↦ by rw [h]⟩

end GraphSubspaces

section ConcreteWitnesses

/-- Positive witness: `Fin 2 → ZMod 2` admits a $0$-spread (1-dimensional subspaces) of size `3`. -/
theorem exists_isSpread_fin_two_zmod_two :
    ∃ S : Set (Submodule (ZMod 2) (Fin 2 → ZMod 2)), IsSpread 1 S ∧ S.ncard = 3 := by
  obtain ⟨S, hS⟩ := exists_isSpread_of_dvd (F := ZMod 2) (V := Fin 2 → ZMod 2) le_rfl (by simp)
  have hcard := (isSpread_iff_ncard_mul_eq hS.1).mp hS
  rw [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one, ZMod.card] at hcard
  exact ⟨S, hS, by omega⟩

/-- Negative witness: `Fin 3 → ZMod 2` admits no $1$-spread (2-dimensional subspaces) since
$2 \nmid 3$. -/
theorem not_exists_isSpread_two_fin_three_zmod_two :
    ¬ ∃ S : Set (Submodule (ZMod 2) (Fin 3 → ZMod 2)), IsSpread 2 S := by
  rw [exists_isSpread_iff_dvd_finrank (by decide)]
  rw [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]
  decide

end ConcreteWitnesses

end Projectivization
