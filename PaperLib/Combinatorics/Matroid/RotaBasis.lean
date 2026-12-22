module

public import PaperLib.Combinatorics.Matroid.Representable
public import PaperLib.LinearAlgebra.Basis.RotaBasisConjecture

import PaperLib.Combinatorics.Matroid.BasisExchange

/-!
# Rainbow Independent Sets, Brualdi Exchange, and Rota's and Kahn's Basis Conjectures

Coloured basis families, parallel-inflation pullback matroids, rainbow independent sets,
transversal bases, Brualdi's coloured basis-exchange embedding via Hall's marriage theorem,
(under standard Lean axioms) `Prop` formulations of Rota's and Kahn's Basis Conjectures
(`RiemannHypothesis` pattern,
never `megatheorem`), low-rank unconditional cases (`n ≤ 2` for Rota, `n ≤ 1` for Kahn), the
division-ring vector-space bridge to `Module.RotaBasisConjectureOn`, and positive/negative
witnesses on `unifOn Set.univ 2` (`Fin 3`) and `Fin 2 → ℚ`.

## Main declarations
* `Matroid.colouredUniv`, `Matroid.colouredSlice`, `Matroid.colouredMatroid`: coloured universe,
  slices, and parallel-inflation pullback `M.comapOn (colouredUniv B) Prod.fst`.
* `Matroid.IsRainbowIndep`, `Matroid.IsTransversalBase`, `Matroid.HasDisjointTransversalBases`:
  rainbow independent sets, transversal bases, disjoint collections, and parallel inflation.
* `Matroid.IsRainbowIndep.exists_exchange_inj`, `Matroid.IsRainbowIndep.exchangeEmbedding`:
  Brualdi's coloured basis-exchange embedding `S ↪ α` into any base `B₀` via Hall's theorem.
* `Matroid.RotaBasisConjecture*`, `Matroid.HasKahnRowSelection`, `Matroid.KahnBasisConjecture*`:
  open conjecture `Prop`s, implications, and low-rank proofs (`n ≤ 2` Rota, `n ≤ 1` Kahn).
* `Module.HasDisjointTransversalBases`, `Matroid.vectorMatroid_id_isBase_range`,
  `Matroid.vectorMatroid_id_rank_eq_finrank`, `RotaBasisConjectureOn.module_rotaBasisConjectureOn`:
  division-ring vector-space bridge and `Module.rotaBasisConjectureFor_two_divisionRing`.
-/

@[expose] public section
open Set Function

/-! ### 1. Coloured Universe, Slices, and Parallel-Inflation Pullback Matroid -/

namespace Matroid
section ColouredUniverse

variable {α ι : Type*} {M : Matroid α} {B : ι → Set α} {S T : Set (α × ι)} {c : ι} {p : α × ι}

/-- Coloured universe associated to `B : ι → Set α`: pairs `(x, c)` with `x ∈ B c`. -/
def colouredUniv (B : ι → Set α) : Set (α × ι) := {p | p.1 ∈ B p.2}

/-- Unfolded definition of `Matroid.colouredUniv`. -/
lemma colouredUniv_def (B : ι → Set α) : colouredUniv B = {p | p.1 ∈ B p.2} := rfl

/-- Membership in `colouredUniv B` tests `p.1 ∈ B p.2`. -/
@[simp, grind =] lemma mem_colouredUniv_iff : p ∈ colouredUniv B ↔ p.1 ∈ B p.2 := Iff.rfl

/-- Colour slice of colour `c` in `colouredUniv B`: pairs `(x, c)` with `x ∈ B c`. -/
def colouredSlice (B : ι → Set α) (c : ι) : Set (α × ι) := (fun x ↦ (x, c)) '' B c

/-- Unfolded definition of `Matroid.colouredSlice`. -/
lemma colouredSlice_def (B : ι → Set α) (c : ι) :
    colouredSlice B c = (fun x ↦ (x, c)) '' B c := rfl

/-- Membership in `colouredSlice B c` holds iff `p.1 ∈ B c` and `p.2 = c`. -/
@[simp, grind =] lemma mem_colouredSlice_iff : p ∈ colouredSlice B c ↔ p.1 ∈ B c ∧ p.2 = c :=
  ⟨fun ⟨_, hx, h⟩ ↦ h ▸ ⟨hx, rfl⟩, fun ⟨hx, hc⟩ ↦ ⟨p.1, hx, Prod.ext rfl hc.symm⟩⟩

/-- The coloured universe is the union of its colour slices. -/
lemma iUnion_colouredSlice (B : ι → Set α) : (⋃ c, colouredSlice B c) = colouredUniv B := by
  ext p; simp only [mem_iUnion, mem_colouredSlice_iff, mem_colouredUniv_iff]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ h2 ▸ h1, fun h ↦ ⟨p.2, h, rfl⟩⟩

/-- Distinct colour slices are pairwise disjoint. -/
lemma pairwise_disjoint_colouredSlice (B : ι → Set α) :
    Pairwise (Disjoint on colouredSlice B) := fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦
  hne ((mem_colouredSlice_iff.mp h₁).2.symm.trans (mem_colouredSlice_iff.mp h₂).2)

/-- If `ι` is finite and every `B c` is finite, then `colouredUniv B` is finite. -/
lemma finite_colouredUniv [Finite ι] (hfin : ∀ c, (B c).Finite) : (colouredUniv B).Finite := by
  rw [← iUnion_colouredSlice]; exact finite_iUnion fun c ↦ (hfin c).image _

/-- Every colour slice has the same `ℕ∞`-cardinality as `B c`. -/
@[simp] lemma encard_colouredSlice (B : ι → Set α) (c : ι) :
    (colouredSlice B c).encard = (B c).encard :=
  Function.Injective.encard_image (fun _ _ h ↦ (Prod.mk.inj h).1) (B c)

/-- Every colour slice has the same `ncard` as `B c`. -/
@[simp] lemma ncard_colouredSlice (B : ι → Set α) (c : ι) :
    (colouredSlice B c).ncard = (B c).ncard := by
  rw [ncard_def, encard_colouredSlice, ← ncard_def]

/-- Parallel-inflation pullback matroid `M.comapOn (colouredUniv B) Prod.fst` on `α × ι`. -/
def colouredMatroid (M : Matroid α) (B : ι → Set α) : Matroid (α × ι) :=
  M.comapOn (colouredUniv B) Prod.fst

/-- Unfolded definition of `Matroid.colouredMatroid`. -/
lemma colouredMatroid_def (M : Matroid α) (B : ι → Set α) :
    M.colouredMatroid B = M.comapOn (colouredUniv B) Prod.fst := rfl

/-- The ground set of `M.colouredMatroid B` is `colouredUniv B`. -/
@[simp, grind =] lemma colouredMatroid_ground (M : Matroid α) (B : ι → Set α) :
    (M.colouredMatroid B).E = colouredUniv B := rfl

/-- Independence in `M.colouredMatroid B` is `M`-independence and `InjOn Prod.fst` inside
`colouredUniv B`. -/
@[simp, grind =] lemma colouredMatroid_indep_iff : (M.colouredMatroid B).Indep S ↔
    M.Indep (Prod.fst '' S) ∧ S.InjOn Prod.fst ∧ S ⊆ colouredUniv B := comapOn_indep_iff

/-- Finite-rank permanence for `M.colouredMatroid B`. -/
instance instRankFiniteColouredMatroid [M.RankFinite] : (M.colouredMatroid B).RankFinite := by
  rw [colouredMatroid_def]; infer_instance

/-- When `∀ c, B c ⊆ M.E` and `∃ c, M.IsBase (B c)`, bases of `M.colouredMatroid B` are subsets
`S ⊆ colouredUniv B` with `S.InjOn Prod.fst` and `M.IsBase (Prod.fst '' S)`. -/
theorem colouredMatroid_isBase_iff (hsub : ∀ c, B c ⊆ M.E) (hbase : ∃ c, M.IsBase (B c)) :
    (M.colouredMatroid B).IsBase S ↔
      M.IsBase (Prod.fst '' S) ∧ S.InjOn Prod.fst ∧ S ⊆ colouredUniv B := by
  rw [colouredMatroid_def, comapOn_isBase_iff]
  have hU : Prod.fst '' colouredUniv B = ⋃ c, B c := by ext x; simp [mem_colouredUniv_iff]
  have hXE : Prod.fst '' colouredUniv B ⊆ M.E := hU ▸ iUnion_subset hsub
  obtain ⟨c₀, hc₀⟩ := hbase
  have hspan : M.E ⊆ M.closure (Prod.fst '' colouredUniv B) :=
    hc₀.closure_eq ▸ M.closure_subset_closure (hU ▸ subset_iUnion B c₀)
  refine ⟨fun ⟨hb, hi, hS⟩ ↦ ⟨?_, hi, hS⟩, fun ⟨hB, hi, hS⟩ ↦ ⟨?_, hi, hS⟩⟩
  · have hb' := (isBasis'_iff_isBasis hXE).mp hb
    exact hb'.indep.isBase_of_ground_subset_closure (hspan.trans hb'.closure_eq_closure.ge)
  · rw [isBasis'_iff_isBasis hXE]
    exact hB.indep.isBasis_of_subset_of_subset_closure (image_mono hS)
      (hXE.trans hB.closure_eq.symm.subset)

/-- When `∀ c, B c ⊆ M.E` and `∃ c, M.IsBase (B c)`, `(M.colouredMatroid B).rank = M.rank`. -/
theorem colouredMatroid_rank_eq (hsub : ∀ c, B c ⊆ M.E) (hbase : ∃ c, M.IsBase (B c)) :
    (M.colouredMatroid B).rank = M.rank := by
  obtain ⟨c₀, hc₀⟩ := hbase
  have hslice : (M.colouredMatroid B).IsBase (colouredSlice B c₀) := by
    rw [colouredMatroid_isBase_iff hsub ⟨c₀, hc₀⟩]
    refine ⟨by convert hc₀; ext x; simp [colouredSlice_def], fun _ hp _ hq heq ↦
      Prod.ext heq ((mem_colouredSlice_iff.mp hp).2.trans (mem_colouredSlice_iff.mp hq).2.symm),
      fun p hp ↦ ?_⟩
    rw [mem_colouredSlice_iff] at hp; rw [mem_colouredUniv_iff, hp.2]; exact hp.1
  rw [rank_def, ← hslice.encard_eq_eRank, encard_colouredSlice, hc₀.encard_eq_eRank, rank_def]

end ColouredUniverse

/-! ### 2. Rainbow Independent Sets and Transversal Bases -/

section RainbowAndTransversal

variable {α ι : Type*} {M : Matroid α} {B : ι → Set α} {S T : Set (α × ι)} {k l : ℕ}

/-- A subset `S ⊆ α × ι` is a *rainbow independent set* (RIS) for `M` and `B` if
`S ⊆ colouredUniv B`, both projections are injective on `S`, and `M.Indep (Prod.fst '' S)`. -/
def IsRainbowIndep (M : Matroid α) (B : ι → Set α) (S : Set (α × ι)) : Prop :=
  S ⊆ colouredUniv B ∧ S.InjOn Prod.fst ∧ S.InjOn Prod.snd ∧ M.Indep (Prod.fst '' S)

/-- Unfolded definition of `Matroid.IsRainbowIndep`. -/
lemma isRainbowIndep_def (M : Matroid α) (B : ι → Set α) (S : Set (α × ι)) :
    M.IsRainbowIndep B S =
      (S ⊆ colouredUniv B ∧ S.InjOn Prod.fst ∧ S.InjOn Prod.snd ∧ M.Indep (Prod.fst '' S)) := rfl

/-- Logical characterization of `Matroid.IsRainbowIndep`. -/
@[simp, grind =] lemma isRainbowIndep_iff : M.IsRainbowIndep B S ↔
    S ⊆ colouredUniv B ∧ S.InjOn Prod.fst ∧ S.InjOn Prod.snd ∧ M.Indep (Prod.fst '' S) := Iff.rfl

/-- Rainbow independence in `M` is independence in `M.colouredMatroid B` plus distinct colours. -/
lemma isRainbowIndep_iff_colouredMatroid_indep :
    M.IsRainbowIndep B S ↔ (M.colouredMatroid B).Indep S ∧ S.InjOn Prod.snd := by
  rw [isRainbowIndep_iff, colouredMatroid_indep_iff]; tauto

/-- The empty set is always a rainbow independent set. -/
lemma isRainbowIndep_empty (M : Matroid α) (B : ι → Set α) : M.IsRainbowIndep B ∅ :=
  ⟨empty_subset _, injOn_empty _, injOn_empty _, by simp⟩

/-- Every subset of a rainbow independent set is rainbow independent. -/
lemma IsRainbowIndep.subset (hS : M.IsRainbowIndep B S) (hTS : T ⊆ S) : M.IsRainbowIndep B T :=
  ⟨hTS.trans hS.1, hS.2.1.mono hTS, hS.2.2.1.mono hTS, hS.2.2.2.subset (image_mono hTS)⟩

/-- A rainbow independent set lies inside `colouredUniv B`. -/
lemma IsRainbowIndep.subset_colouredUniv (hS : M.IsRainbowIndep B S) : S ⊆ colouredUniv B := hS.1

/-- `Prod.fst` is injective on any rainbow independent set. -/
lemma IsRainbowIndep.injOn_fst (hS : M.IsRainbowIndep B S) : S.InjOn Prod.fst := hS.2.1

/-- `Prod.snd` is injective on any rainbow independent set. -/
lemma IsRainbowIndep.injOn_snd (hS : M.IsRainbowIndep B S) : S.InjOn Prod.snd := hS.2.2.1

/-- The first-coordinate projection of a rainbow independent set is independent in `M`. -/
lemma IsRainbowIndep.indep_fst (hS : M.IsRainbowIndep B S) : M.Indep (Prod.fst '' S) := hS.2.2.2

/-- In a finite-rank matroid, every rainbow independent set is finite. -/
lemma IsRainbowIndep.finite [M.RankFinite] (hS : M.IsRainbowIndep B S) : S.Finite :=
  hS.indep_fst.finite.of_finite_image hS.injOn_fst

/-- The `ncard` of `Prod.fst '' S` equals `S.ncard` for a rainbow independent set `S`. -/
lemma IsRainbowIndep.ncard_fst_image (hS : M.IsRainbowIndep B S) :
    (Prod.fst '' S).ncard = S.ncard := hS.injOn_fst.ncard_image

/-- The `ncard` of `Prod.snd '' S` equals `S.ncard` for a rainbow independent set `S`. -/
lemma IsRainbowIndep.ncard_snd_image (hS : M.IsRainbowIndep B S) :
    (Prod.snd '' S).ncard = S.ncard := hS.injOn_snd.ncard_image

/-- In a finite-rank matroid, every rainbow independent set satisfies `S.ncard ≤ M.rank`. -/
lemma IsRainbowIndep.ncard_le_rank [M.RankFinite] (hS : M.IsRainbowIndep B S) :
    S.ncard ≤ M.rank := by
  rw [← hS.ncard_fst_image, ← hS.indep_fst.rk_eq_ncard]; exact M.rk_le_rank _

/-- In a finite-rank matroid, every `Finset (α × ι)` rainbow independent set has `card ≤ rank`. -/
lemma IsRainbowIndep.card_le_rank [M.RankFinite] {S : Finset (α × ι)}
    (hS : M.IsRainbowIndep B (S : Set (α × ι))) : S.card ≤ M.rank := by
  simpa [ncard_coe_finset] using hS.ncard_le_rank

/-- A subset `S ⊆ α × ι` is a *transversal base* for `M` and `B` if it is rainbow independent and
`M.IsBase (Prod.fst '' S)`. -/
def IsTransversalBase (M : Matroid α) (B : ι → Set α) (S : Set (α × ι)) : Prop :=
  M.IsRainbowIndep B S ∧ M.IsBase (Prod.fst '' S)

/-- Unfolded definition of `Matroid.IsTransversalBase`. -/
lemma isTransversalBase_def (M : Matroid α) (B : ι → Set α) (S : Set (α × ι)) :
    M.IsTransversalBase B S = (M.IsRainbowIndep B S ∧ M.IsBase (Prod.fst '' S)) := rfl

/-- Logical characterization of `Matroid.IsTransversalBase`. -/
@[simp, grind =] lemma isTransversalBase_iff :
    M.IsTransversalBase B S ↔ M.IsRainbowIndep B S ∧ M.IsBase (Prod.fst '' S) := Iff.rfl

/-- Every transversal base has `ncard` equal to `M.rank`. -/
lemma IsTransversalBase.ncard_eq_rank (hS : M.IsTransversalBase B S) : S.ncard = M.rank := by
  rw [← hS.1.ncard_fst_image, hS.2.ncard_eq_rank]

/-- Under `[Fintype ι]` with `Fintype.card ι = M.rank`, every transversal base uses every colour
in `ι`. -/
lemma IsTransversalBase.snd_image_eq_univ [Fintype ι]
    (hcard : Fintype.card ι = M.rank) (hS : M.IsTransversalBase B S) :
    Prod.snd '' S = Set.univ := by
  have hnc : (Prod.snd '' S).ncard = (Set.univ : Set ι).ncard := by
    rw [hS.1.ncard_snd_image, hS.ncard_eq_rank, ← hcard, ncard_univ, Nat.card_eq_fintype_card]
  exact eq_of_subset_of_ncard_le (subset_univ _) hnc.ge finite_univ

/-- In a finite-rank matroid, `S` is a transversal base iff it is rainbow independent of size
`M.rank`. -/
theorem isTransversalBase_iff_ncard_eq [M.RankFinite] :
    M.IsTransversalBase B S ↔ M.IsRainbowIndep B S ∧ S.ncard = M.rank := by
  refine ⟨fun h ↦ ⟨h.1, h.ncard_eq_rank⟩, fun ⟨hS, hnc⟩ ↦ ⟨hS, ?_⟩⟩
  refine hS.indep_fst.isBase_of_eRk_ge hS.indep_fst.finite ?_
  rw [hS.indep_fst.eRk_eq_encard, ← cast_rank_eq M, ← hnc, ← hS.ncard_fst_image,
    hS.indep_fst.finite.cast_ncard_eq]

/-- Under `[Fintype ι] [M.RankFinite]` with `Fintype.card ι = M.rank`, a `Finset (α × ι)` is a
transversal base iff it is rainbow independent and has `S.card = Fintype.card ι`. -/
lemma isTransversalBase_iff_card_eq [Fintype ι] [M.RankFinite]
    (hcard : Fintype.card ι = M.rank) {S : Finset (α × ι)} :
    M.IsTransversalBase B (S : Set (α × ι)) ↔
      M.IsRainbowIndep B (S : Set (α × ι)) ∧ S.card = Fintype.card ι := by
  rw [isTransversalBase_iff_ncard_eq, ncard_coe_finset, hcard]

private lemma isTransversalBase_iff_colouredMatroid_isBase (hsub : ∀ c, B c ⊆ M.E)
    (hbase : ∃ c, M.IsBase (B c)) :
    M.IsTransversalBase B S ↔ (M.colouredMatroid B).IsBase S ∧ S.InjOn Prod.snd := by
  rw [isTransversalBase_iff, isRainbowIndep_iff, colouredMatroid_isBase_iff hsub hbase]
  exact ⟨fun ⟨⟨hU, hf, hs, _⟩, hB⟩ ↦ ⟨⟨hB, hf, hU⟩, hs⟩,
    fun ⟨⟨hB, hf, hU⟩, hs⟩ ↦ ⟨⟨hU, hf, hs, hB.indep⟩, hB⟩⟩

/-- Existence of `k` pairwise disjoint transversal bases of `M` for `B`. -/
def HasDisjointTransversalBases (M : Matroid α) (B : ι → Set α) (k : ℕ) : Prop :=
  ∃ T : Fin k → Set (α × ι), Pairwise (Disjoint on T) ∧ ∀ r, M.IsTransversalBase B (T r)

/-- Logical characterization of `Matroid.HasDisjointTransversalBases`. -/
@[grind =] lemma hasDisjointTransversalBases_iff : M.HasDisjointTransversalBases B k ↔
    ∃ T : Fin k → Set (α × ι), Pairwise (Disjoint on T) ∧ ∀ r, M.IsTransversalBase B (T r) :=
  Iff.rfl

/-- Every matroid and colour family trivially admits `0` disjoint transversal bases. -/
@[simp] lemma hasDisjointTransversalBases_zero (M : Matroid α) (B : ι → Set α) :
    M.HasDisjointTransversalBases B 0 := ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩

/-- Monotonicity of `HasDisjointTransversalBases` downwards in `k`. -/
lemma HasDisjointTransversalBases.mono (hkl : l ≤ k) (h : M.HasDisjointTransversalBases B k) :
    M.HasDisjointTransversalBases B l := by
  obtain ⟨T, hdisj, hbase⟩ := h
  exact ⟨fun r ↦ T (Fin.castLE hkl r),
    fun _ _ hne ↦ hdisj (fun h ↦ hne (Fin.castLE_injective hkl h)), fun r ↦ hbase _⟩

/-- Under `[Fintype ι]` with `Fintype.card ι = M.rank`, `k` disjoint transversal bases require
at least `k` elements in each finite colour class `B c`. -/
lemma HasDisjointTransversalBases.le_ncard [Fintype ι]
    (hcard : Fintype.card ι = M.rank) {c : ι} (hfin : (B c).Finite)
    (h : M.HasDisjointTransversalBases B k) : k ≤ (B c).ncard := by
  obtain ⟨T, hdisj, hbase⟩ := h
  have hex : ∀ r : Fin k, ∃ x ∈ B c, (x, c) ∈ T r := fun r ↦ by
    obtain ⟨⟨x, c'⟩, hx, hc'⟩ := (hbase r).snd_image_eq_univ hcard ▸ mem_univ c
    dsimp only at hc'; subst hc'; exact ⟨x, (hbase r).1.subset_colouredUniv hx, hx⟩
  choose f hfB hfT using hex
  have hinj : Injective f := fun r₁ r₂ heq ↦ by
    by_contra hne; exact Set.disjoint_left.mp (hdisj hne) (hfT r₁) (heq ▸ hfT r₂)
  calc k = (Set.range f).ncard := by
        rw [ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
    _ ≤ (B c).ncard := ncard_le_ncard (range_subset_iff.mpr hfB) hfin

/-- **Parallel-inflation reduction**: when `∀ c, B c ⊆ M.E` and `∃ c, M.IsBase (B c)`, having `k`
disjoint transversal bases in `M` for `B` is equivalent to having `k` disjoint transversal bases
in `M.colouredMatroid B` for the pairwise disjoint slices `colouredSlice B`. -/
theorem hasDisjointTransversalBases_colouredMatroid_iff (hsub : ∀ c, B c ⊆ M.E)
    (hbase : ∃ c, M.IsBase (B c)) :
    (M.colouredMatroid B).HasDisjointTransversalBases (colouredSlice B) k ↔
      M.HasDisjointTransversalBases B k := by
  let g : α × ι → (α × ι) × ι := fun p ↦ (p, p.2)
  have hginj : Injective g := fun _ _ h ↦ (Prod.mk.inj h).1
  constructor
  · rintro ⟨T, hdisj, htb⟩
    refine ⟨fun r ↦ Prod.fst '' T r, fun r₁ r₂ hne ↦ Set.disjoint_left.mpr ?_, fun r ↦ ?_⟩
    · rintro _ ⟨⟨_, c₁⟩, hp₁, rfl⟩ ⟨⟨_, c₂⟩, hp₂, heq⟩
      dsimp only at heq; subst heq
      have hce : c₁ = c₂ := (mem_colouredSlice_iff.mp ((htb r₁).1.1 hp₁)).2.symm.trans
        (mem_colouredSlice_iff.mp ((htb r₂).1.1 hp₂)).2
      subst hce; exact Set.disjoint_left.mp (hdisj hne) hp₁ hp₂
    · rw [isTransversalBase_iff_colouredMatroid_isBase hsub hbase]
      refine ⟨(htb r).2, fun _ ⟨⟨_, _⟩, hq₁, rfl⟩ _ ⟨⟨_, _⟩, hq₂, rfl⟩ hsnd ↦ ?_⟩
      have hc₁ := (mem_colouredSlice_iff.mp ((htb r).1.1 hq₁)).2
      have hc₂ := (mem_colouredSlice_iff.mp ((htb r).1.1 hq₂)).2
      exact (Prod.mk.inj ((htb r).1.injOn_snd hq₁ hq₂ (hc₁.symm.trans (hsnd.trans hc₂)))).1
  · rintro ⟨T, hdisj, htb⟩
    refine ⟨fun r ↦ g '' T r, fun _ _ hne ↦ disjoint_image_of_injective hginj (hdisj hne),
      fun r ↦ ?_⟩
    have hfst : Prod.fst '' (g '' T r) = T r := by
      ext p; exact ⟨fun ⟨_, ⟨_, hq, h⟩, h'⟩ ↦ h' ▸ congrArg Prod.fst h ▸ hq,
        fun hp ↦ ⟨g p, ⟨p, hp, rfl⟩, rfl⟩⟩
    have htb' := (isTransversalBase_iff_colouredMatroid_isBase hsub hbase).mp (htb r)
    refine ⟨⟨?_, ?_, ?_, by rw [hfst]; exact htb'.1.indep⟩, by rw [hfst]; exact htb'.1⟩
    · rintro _ ⟨_, hp, rfl⟩; exact mem_colouredSlice_iff.mpr ⟨(htb r).1.1 hp, rfl⟩
    · rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩ heq; exact congrArg g heq
    · rintro _ ⟨_, hp₁, rfl⟩ _ ⟨_, hp₂, rfl⟩ hsnd; exact congrArg g (htb'.2 hp₁ hp₂ hsnd)

end RainbowAndTransversal

/-! ### 3. Brualdi Coloured Basis-Exchange Embedding -/

section BrualdiExchange

variable {α ι : Type*} {M : Matroid α} {B : ι → Set α}

/-- **Brualdi's coloured basis-exchange embedding**: for a finite-rank matroid `M`, finite rainbow
independent set `S : Finset (α × ι)`, and base `B₀` of `M`, there exists `φ : S ↪ α` such that
for every `p : S`: `φ p ∈ B₀`, `φ p ∉ Prod.fst '' ((S : Set (α × ι)) \ {p.1})`, and
`M.Indep (insert (φ p) (Prod.fst '' ((S : Set (α × ι)) \ {p.1})))`.

Proved via Hall's marriage theorem (`Finset.all_card_le_biUnion_card_iff_existsInjective'`). -/
theorem IsRainbowIndep.exists_exchange_inj [M.RankFinite] {S : Finset (α × ι)}
    (hS : M.IsRainbowIndep B (S : Set (α × ι))) {B₀ : Set α} (hBb : M.IsBase B₀) :
    ∃ φ : S ↪ α, ∀ p : S, φ p ∈ B₀ ∧ φ p ∉ Prod.fst '' ((S : Set (α × ι)) \ {p.val}) ∧
      M.Indep (insert (φ p) (Prod.fst '' ((S : Set (α × ι)) \ {p.val}))) := by
  classical
  let Bfin : Finset α := hBb.finite.toFinset
  let t : S → Finset α := fun p ↦ Bfin.filter fun y ↦
    y ∉ Prod.fst '' ((S : Set (α × ι)) \ {p.val}) ∧
    M.Indep (insert y (Prod.fst '' ((S : Set (α × ι)) \ {p.val})))
  have hHall : ∀ W : Finset S, W.card ≤ (W.biUnion t).card := by
    intro W; by_cases hW : W = ∅
    · simp [hW]
    obtain ⟨p₀, hp₀W⟩ := Finset.ne_empty_iff_nonempty.mp hW
    let Wset : Finset (α × ι) := W.map (Function.Embedding.subtype _)
    have hWsub : Wset ⊆ S := fun _ hx ↦ by
      rcases Finset.mem_map.mp hx with ⟨p, _, rfl⟩; exact p.property
    let I : Set α := Prod.fst '' (S : Set (α × ι))
    let J : Set α := Prod.fst '' ((S \ Wset : Finset (α × ι)) : Set (α × ι))
    have hSW_card : (S \ Wset).card + W.card = S.card := by
      rw [← Finset.card_map (Function.Embedding.subtype _)]
      exact Finset.card_sdiff_add_card_eq_card hWsub
    have hJ_sub_I : J ⊆ I := image_mono (by exact_mod_cast Finset.sdiff_subset)
    have hJ_indep : M.Indep J := hS.indep_fst.subset hJ_sub_I
    have hJ_ncard : J.ncard = (S \ Wset).card := by
      rw [(hS.injOn_fst.mono (by exact_mod_cast Finset.sdiff_subset)).ncard_image, ncard_coe_finset]
    have mem_W : ∀ {q : α × ι}, q ∈ S → q.1 ∉ J → ∃ p ∈ W, p.val = q := fun {q} hqS hqJ ↦ by
      have hqW : q ∈ Wset := by
        by_contra hnot; exact hqJ ⟨q, Finset.mem_sdiff.mpr ⟨hqS, hnot⟩, rfl⟩
      rcases Finset.mem_map.mp hqW with ⟨p, hpW, hpq⟩; exact ⟨p, hpW, hpq⟩
    let N' : Finset α := Bfin.filter fun y ↦ y ∉ M.closure J
    let Nin : Finset α := Bfin.filter fun y ↦ y ∈ M.closure J
    have hBsplit : Nin.card + N'.card = Bfin.card :=
      Finset.card_filter_add_card_filter_not (fun y ↦ y ∈ M.closure J)
    have hBcard : Bfin.card = M.rank := by
      rw [← ncard_coe_finset, hBb.finite.coe_toFinset, hBb.ncard_eq_rank]
    have hNin_le : Nin.card ≤ (S \ Wset).card := by
      have hsubB : (Nin : Set α) ⊆ B₀ := fun _ hy ↦
        hBb.finite.mem_toFinset.mp (Finset.mem_filter.mp hy).1
      calc Nin.card = (Nin : Set α).ncard := (ncard_coe_finset Nin).symm
        _ = M.rk (Nin : Set α) := (hBb.indep.subset hsubB).rk_eq_ncard.symm
        _ ≤ M.rk (M.closure J) := M.rk_mono fun _ hy ↦ (Finset.mem_filter.mp hy).2
        _ = (S \ Wset).card := by rw [M.rk_closure_eq, hJ_indep.rk_eq_ncard, hJ_ncard]
    have hW_le_N' : W.card ≤ N'.card := by
      have : S.card ≤ Bfin.card := hBcard.symm ▸ hS.card_le_rank; omega
    have hN'_sub : N' ⊆ W.biUnion t := by
      intro y hy; obtain ⟨hyB, hycl⟩ := Finset.mem_filter.mp hy
      rw [hBb.finite.mem_toFinset] at hyB
      have hyE : y ∈ M.E := hBb.subset_ground hyB
      have hyJ : y ∉ J := fun h ↦ hycl (M.subset_closure J hJ_indep.subset_ground h)
      have hyJ_ind : M.Indep (insert y J) := hJ_indep.insert_indep_iff.mpr (Or.inl ⟨hyE, hycl⟩)
      have hdiff_eq : ∀ p : S, Prod.fst '' ((S : Set (α × ι)) \ {p.val}) = I \ {p.val.1} :=
          fun p ↦ by
        ext z; simp only [mem_image, mem_sdiff, mem_singleton_iff, I]
        exact ⟨fun ⟨r, ⟨hrS, hrne⟩, hrz⟩ ↦
            ⟨⟨r, hrS, hrz⟩, fun h ↦ hrne (hS.injOn_fst hrS p.property (hrz.trans h))⟩,
          fun ⟨⟨r, hrS, hrz⟩, hzne⟩ ↦ ⟨r, ⟨hrS, fun h ↦ hzne (hrz ▸ congrArg Prod.fst h)⟩, hrz⟩⟩
      rw [Finset.mem_biUnion]
      by_cases hyI : y ∈ I
      · rcases hyI with ⟨q, hqS, rfl⟩; obtain ⟨p, hpW, rfl⟩ := mem_W hqS hyJ
        have hpI : p.val.1 ∈ I := ⟨p.val, p.property, rfl⟩
        exact ⟨p, hpW, Finset.mem_filter.mpr ⟨hBb.finite.mem_toFinset.mpr hyB,
          by rw [hdiff_eq]; exact fun h ↦ h.2 rfl,
          by rw [hdiff_eq, insert_sdiff_self_of_mem hpI]; exact hS.indep_fst⟩⟩
      · by_cases hyI_ind : M.Indep (insert y I)
        · exact ⟨p₀, hp₀W, Finset.mem_filter.mpr ⟨hBb.finite.mem_toFinset.mpr hyB,
            fun h ↦ hyI (image_mono sdiff_subset h),
            hyI_ind.subset (insert_subset_insert (image_mono sdiff_subset))⟩⟩
        · have hyI_sub : insert y I ⊆ M.E := insert_subset hyE hS.indep_fst.subset_ground
          obtain ⟨K, hKbas, hJK⟩ :=
            hyJ_ind.subset_isBasis_of_subset (insert_subset_insert hJ_sub_I) hyI_sub
          have hIbas : M.IsBasis I (insert y I) :=
            hS.indep_fst.isBasis_of_forall_insert (subset_insert y I) fun _ ⟨hz1, hz2⟩ ↦ by
              rw [(mem_insert_iff.mp hz1).resolve_right hz2, dep_iff]; exact ⟨hyI_ind, hyI_sub⟩
          have hIfin : I.Finite := S.finite_toSet.image Prod.fst
          obtain ⟨x, hx_ins, hxK⟩ := exists_of_ssubset
            (hKbas.subset.ssubset_of_ne fun heq ↦ hyI_ind (heq ▸ hKbas.indep))
          have hK_eq : K = (insert y I) \ {x} :=
            eq_of_subset_of_ncard_le (subset_sdiff_singleton hKbas.subset hxK)
              (by rw [ncard_sdiff_singleton_of_mem hx_ins, ncard_insert_of_notMem hyI hIfin,
                Nat.add_sub_cancel, ← hKbas.rk_eq_ncard, hIbas.rk_eq_ncard])
              ((hIfin.insert y).subset sdiff_subset)
          have hxy : x ≠ y := fun h ↦ hxK (h ▸ hJK (mem_insert y J))
          rcases (mem_insert_iff.mp hx_ins).resolve_left hxy with ⟨q, hqS, rfl⟩
          obtain ⟨p, hpW, rfl⟩ := mem_W hqS fun h ↦ hxK (hJK (mem_insert_of_mem y h))
          exact ⟨p, hpW, Finset.mem_filter.mpr ⟨hBb.finite.mem_toFinset.mpr hyB,
            fun h ↦ hyI (image_mono sdiff_subset h),
            by rw [hdiff_eq, insert_sdiff_singleton_comm hxy.symm, ← hK_eq]; exact hKbas.indep⟩⟩
    exact hW_le_N'.trans (Finset.card_le_card hN'_sub)
  obtain ⟨f, hfinj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
  exact ⟨⟨f, hfinj⟩, fun p ↦ let hp := Finset.mem_filter.mp (hft p)
    ⟨hBb.finite.mem_toFinset.mp hp.1, hp.2.1, hp.2.2⟩⟩

/-- Canonical choice of Brualdi coloured basis-exchange embedding `S ↪ α` into a base `B₀`. -/
noncomputable def IsRainbowIndep.exchangeEmbedding [M.RankFinite] {S : Finset (α × ι)}
    (hS : M.IsRainbowIndep B (S : Set (α × ι))) {B₀ : Set α} (hBb : M.IsBase B₀) : S ↪ α :=
  (hS.exists_exchange_inj hBb).choose

/-- Unfolded definition of `Matroid.IsRainbowIndep.exchangeEmbedding`. -/
lemma IsRainbowIndep.exchangeEmbedding_def [M.RankFinite] {S : Finset (α × ι)}
    (hS : M.IsRainbowIndep B (S : Set (α × ι))) {B₀ : Set α} (hBb : M.IsBase B₀) :
    hS.exchangeEmbedding hBb = (hS.exists_exchange_inj hBb).choose := rfl

/-- Every value of `hS.exchangeEmbedding hBb` belongs to `B₀`. -/
lemma IsRainbowIndep.exchangeEmbedding_mem [M.RankFinite] {S : Finset (α × ι)}
    (hS : M.IsRainbowIndep B (S : Set (α × ι))) {B₀ : Set α} (hBb : M.IsBase B₀) (p : S) :
    hS.exchangeEmbedding hBb p ∈ B₀ := ((hS.exists_exchange_inj hBb).choose_spec p).1

/-- `hS.exchangeEmbedding hBb p` lies outside `Prod.fst '' ((S : Set (α × ι)) \ {p.1})`. -/
lemma IsRainbowIndep.exchangeEmbedding_notMem [M.RankFinite] {S : Finset (α × ι)}
    (hS : M.IsRainbowIndep B (S : Set (α × ι))) {B₀ : Set α} (hBb : M.IsBase B₀) (p : S) :
    hS.exchangeEmbedding hBb p ∉ Prod.fst '' ((S : Set (α × ι)) \ {p.val}) :=
  ((hS.exists_exchange_inj hBb).choose_spec p).2.1

/-- Replacing `p.1` in `Prod.fst '' S` by `hS.exchangeEmbedding hBb p` yields an independent set. -/
lemma IsRainbowIndep.exchangeEmbedding_indep [M.RankFinite] {S : Finset (α × ι)}
    (hS : M.IsRainbowIndep B (S : Set (α × ι))) {B₀ : Set α} (hBb : M.IsBase B₀) (p : S) :
    M.Indep (insert (hS.exchangeEmbedding hBb p) (Prod.fst '' ((S : Set (α × ι)) \ {p.val}))) :=
  ((hS.exists_exchange_inj hBb).choose_spec p).2.2

end BrualdiExchange

/-! ### 4. Canonical Open Conjecture `Prop`s: Rota's and Kahn's Basis Conjectures -/

section Conjectures

universe u

variable {α ι ρ : Type*} {M : Matroid α}

/-- **Matroid Rota Basis Conjecture** on a finite index type `ι`: whenever `M.eRank = card ι`,
every `ι`-indexed family of bases of `M` admits `Fintype.card ι` disjoint transversal bases. -/
def RotaBasisConjectureOn (M : Matroid α) (ι : Type*) [Fintype ι] : Prop :=
  M.eRank = (Fintype.card ι : ℕ∞) →
    ∀ B : ι → Set α, (∀ c, M.IsBase (B c)) → M.HasDisjointTransversalBases B (Fintype.card ι)

/-- Logical characterization of `Matroid.RotaBasisConjectureOn`. -/
@[grind =] lemma rotaBasisConjectureOn_iff (M : Matroid α) (ι : Type*) [Fintype ι] :
    M.RotaBasisConjectureOn ι ↔ (M.eRank = (Fintype.card ι : ℕ∞) →
      ∀ B : ι → Set α, (∀ c, M.IsBase (B c)) →
        M.HasDisjointTransversalBases B (Fintype.card ι)) := Iff.rfl

/-- **Matroid Rota Basis Conjecture** at rank `n : ℕ`, defined on `Fin n`. -/
def RotaBasisConjectureFor (M : Matroid α) (n : ℕ) : Prop := M.RotaBasisConjectureOn (Fin n)

/-- Logical characterization of `Matroid.RotaBasisConjectureFor`. -/
@[grind =] lemma rotaBasisConjectureFor_iff (M : Matroid α) (n : ℕ) :
    M.RotaBasisConjectureFor n ↔ (M.eRank = (n : ℕ∞) →
      ∀ B : Fin n → Set α, (∀ c, M.IsBase (B c)) → M.HasDisjointTransversalBases B n) := by
  simp [RotaBasisConjectureFor, rotaBasisConjectureOn_iff]

/-- **Global Matroid Rota Basis Conjecture** in universe `u` ((under standard Lean axioms) `Prop`).
-/
def RotaBasisConjecture : Prop :=
  ∀ (α : Type u) (M : Matroid α) (n : ℕ), M.RotaBasisConjectureFor n

/-- Logical characterization of `Matroid.RotaBasisConjecture`. -/
@[grind =] lemma rotaBasisConjecture_iff : RotaBasisConjecture.{u} ↔
    ∀ (α : Type u) (M : Matroid α) (n : ℕ), M.RotaBasisConjectureFor n := Iff.rfl

/-- Kahn-style partial row selection of size at least `k` from a matrix `B : ρ → ι → Set α`. -/
def HasKahnRowSelection (M : Matroid α) {ρ ι : Type*} (B : ρ → ι → Set α) (k : ℕ) : Prop :=
  ∃ (b : ρ → ι → α) (L : Set ρ),
    L.Finite ∧ (∀ i j, b i j ∈ B i j) ∧
    (∀ j, Set.InjOn (fun i ↦ b i j) L ∧ M.Indep ((fun i ↦ b i j) '' L)) ∧
    (∀ i ∈ L, Function.Injective (b i) ∧ M.IsBase (Set.range (b i))) ∧ k ≤ L.ncard

/-- Logical characterization of `Matroid.HasKahnRowSelection`. -/
@[grind =] lemma hasKahnRowSelection_iff {B : ρ → ι → Set α} {k : ℕ} :
    M.HasKahnRowSelection B k ↔ ∃ (b : ρ → ι → α) (L : Set ρ),
      L.Finite ∧ (∀ i j, b i j ∈ B i j) ∧
      (∀ j, Set.InjOn (fun i ↦ b i j) L ∧ M.Indep ((fun i ↦ b i j) '' L)) ∧
      (∀ i ∈ L, Function.Injective (b i) ∧ M.IsBase (Set.range (b i))) ∧ k ≤ L.ncard := Iff.rfl

/-- Whenever every entry `B i j` is nonempty, a `0`-row Kahn selection exists. -/
lemma hasKahnRowSelection_zero {B : ρ → ι → Set α} (hB : ∀ i j, (B i j).Nonempty) :
    M.HasKahnRowSelection B 0 :=
  ⟨fun i j ↦ (hB i j).choose, ∅, finite_empty, fun i j ↦ (hB i j).choose_spec,
    fun _ ↦ ⟨injOn_empty _, by simp⟩, fun _ h ↦ False.elim h, Nat.zero_le _⟩

/-- Monotonicity of `HasKahnRowSelection` downwards in `k`. -/
lemma HasKahnRowSelection.mono {B : ρ → ι → Set α} {k l : ℕ} (hkl : l ≤ k)
    (h : M.HasKahnRowSelection B k) : M.HasKahnRowSelection B l := by
  obtain ⟨b, L, hfin, hb, hcol, hrow, hk⟩ := h
  exact ⟨b, L, hfin, hb, hcol, hrow, hkl.trans hk⟩

/-- Any Kahn row selection on a finite row type `ρ` satisfies `k ≤ Fintype.card ρ`. -/
lemma HasKahnRowSelection.le_card [Fintype ρ] {B : ρ → ι → Set α} {k : ℕ}
    (h : M.HasKahnRowSelection B k) : k ≤ Fintype.card ρ := by
  obtain ⟨_, L, _, _, _, _, hk⟩ := h
  exact hk.trans <| (ncard_le_ncard (subset_univ L) finite_univ).trans_eq
    (by rw [ncard_univ, Nat.card_eq_fintype_card])

/-- When `B i j = B₀ j` is constant down every column, a `k`-row Kahn selection yields `k`
pairwise disjoint transversal bases for `B₀`. -/
theorem HasKahnRowSelection.hasDisjointTransversalBases {B₀ : ι → Set α} {k : ℕ}
    (h : M.HasKahnRowSelection (fun (_ : ρ) j ↦ B₀ j) k) :
    M.HasDisjointTransversalBases B₀ k := by
  classical
  obtain ⟨b, L, hfin, hb, hcol, hrow, hk⟩ := h
  let _ : Fintype L := hfin.fintype
  have hcard : k ≤ Fintype.card L := by rwa [ncard_eq_toFinset_card' L, toFinset_card] at hk
  let e : Fin (Fintype.card L) ≃ L := (Fintype.equivFin L).symm
  let f : Fin k → ρ := fun r ↦ (e (Fin.castLE hcard r)).val
  have hf_mem : ∀ r, f r ∈ L := fun r ↦ (e (Fin.castLE hcard r)).property
  have hf_inj : Injective f := fun _ _ heq ↦
    Fin.castLE_injective hcard (e.injective (Subtype.ext heq))
  refine ⟨fun r ↦ Set.range (fun j : ι ↦ (b (f r) j, j)), fun r₁ r₂ hne ↦ Set.disjoint_left.mpr ?_,
    fun r ↦ ?_⟩
  · rintro _ ⟨j₁, rfl⟩ ⟨j₂, hj⟩
    have hj_eq : j₁ = j₂ := (Prod.mk.inj hj).2.symm; subst hj_eq
    exact hne (hf_inj ((hcol j₁).1 (hf_mem r₁) (hf_mem r₂) (Prod.mk.inj hj).1.symm))
  · have hfst : Prod.fst '' Set.range (fun j : ι ↦ (b (f r) j, j)) = Set.range (b (f r)) := by
      ext x; simp
    have hr := hrow (f r) (hf_mem r)
    refine ⟨⟨?_, ?_, ?_, by rw [hfst]; exact hr.2.indep⟩, by rw [hfst]; exact hr.2⟩
    · rintro _ ⟨j, rfl⟩; exact hb (f r) j
    · rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ heq; have := hr.1 heq; subst this; rfl
    · rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ heq; dsimp only at heq; subst heq; rfl

/-- **Kahn's Basis Conjecture** on a finite index type `ι`. -/
def KahnBasisConjectureOn (M : Matroid α) (ι : Type*) [Fintype ι] : Prop :=
  M.eRank = (Fintype.card ι : ℕ∞) →
    ∀ B : ι → ι → Set α, (∀ i j, M.IsBase (B i j)) →
      ∃ b : ι → ι → α, (∀ i j, b i j ∈ B i j) ∧
        (∀ j, Function.Injective (fun i ↦ b i j) ∧ M.IsBase (Set.range (fun i ↦ b i j))) ∧
        (∀ i, Function.Injective (b i) ∧ M.IsBase (Set.range (b i)))

/-- Logical characterization of `Matroid.KahnBasisConjectureOn`. -/
@[grind =] lemma kahnBasisConjectureOn_iff (M : Matroid α) (ι : Type*) [Fintype ι] :
    M.KahnBasisConjectureOn ι ↔ (M.eRank = (Fintype.card ι : ℕ∞) →
      ∀ B : ι → ι → Set α, (∀ i j, M.IsBase (B i j)) →
        ∃ b : ι → ι → α, (∀ i j, b i j ∈ B i j) ∧
          (∀ j, Function.Injective (fun i ↦ b i j) ∧ M.IsBase (Set.range (fun i ↦ b i j))) ∧
          (∀ i, Function.Injective (b i) ∧ M.IsBase (Set.range (b i)))) := Iff.rfl

/-- **Kahn's Basis Conjecture** at rank `n : ℕ`, defined on `Fin n`. -/
def KahnBasisConjectureFor (M : Matroid α) (n : ℕ) : Prop := M.KahnBasisConjectureOn (Fin n)

/-- Logical characterization of `Matroid.KahnBasisConjectureFor`. -/
@[grind =] lemma kahnBasisConjectureFor_iff (M : Matroid α) (n : ℕ) :
    M.KahnBasisConjectureFor n ↔ (M.eRank = (n : ℕ∞) →
      ∀ B : Fin n → Fin n → Set α, (∀ i j, M.IsBase (B i j)) →
        ∃ b : Fin n → Fin n → α, (∀ i j, b i j ∈ B i j) ∧
          (∀ j, Function.Injective (fun i ↦ b i j) ∧ M.IsBase (Set.range (fun i ↦ b i j))) ∧
          (∀ i, Function.Injective (b i) ∧ M.IsBase (Set.range (b i)))) := by
  simp [KahnBasisConjectureFor, kahnBasisConjectureOn_iff]

/-- **Global Kahn Basis Conjecture** in universe `u` ((under standard Lean axioms) `Prop`). -/
def KahnBasisConjecture : Prop :=
  ∀ (α : Type u) (M : Matroid α) (n : ℕ), M.KahnBasisConjectureFor n

/-- Logical characterization of `Matroid.KahnBasisConjecture`. -/
@[grind =] lemma kahnBasisConjecture_iff : KahnBasisConjecture.{u} ↔
    ∀ (α : Type u) (M : Matroid α) (n : ℕ), M.KahnBasisConjectureFor n := Iff.rfl

/-- Kahn's basis conjecture on `ι` implies Rota's basis conjecture on `ι`. -/
theorem KahnBasisConjectureOn.rotaBasisConjectureOn [Fintype ι]
    (h : M.KahnBasisConjectureOn ι) : M.RotaBasisConjectureOn ι := by
  intro hr B hB
  obtain ⟨b, hb, hcol, hrow⟩ := h hr (fun _ j ↦ B j) (fun _ j ↦ hB j)
  exact HasKahnRowSelection.hasDisjointTransversalBases ⟨b, Set.univ, finite_univ, hb,
    fun j ↦ ⟨(hcol j).1.injOn, by rw [image_univ]; exact (hcol j).2.indep⟩,
    fun i _ ↦ hrow i, by rw [ncard_univ, Nat.card_eq_fintype_card]⟩

/-- Kahn's basis conjecture at rank `n` implies Rota's basis conjecture at rank `n`. -/
theorem KahnBasisConjectureFor.rotaBasisConjectureFor {n : ℕ}
    (h : M.KahnBasisConjectureFor n) : M.RotaBasisConjectureFor n :=
  KahnBasisConjectureOn.rotaBasisConjectureOn h

/-- The global Kahn basis conjecture implies the global Rota basis conjecture. -/
theorem KahnBasisConjecture.rotaBasisConjecture
    (h : KahnBasisConjecture.{u}) : RotaBasisConjecture.{u} :=
  fun α M n ↦ (h α M n).rotaBasisConjectureFor

/-! #### Unconditional Low-Rank Cases -/

/-- Rota's basis conjecture holds unconditionally at rank `0` for every matroid `M`. -/
theorem rotaBasisConjectureFor_zero (M : Matroid α) : M.RotaBasisConjectureFor 0 := by
  rw [rotaBasisConjectureFor_iff]; exact fun _ B _ ↦ hasDisjointTransversalBases_zero M B

/-- Kahn's basis conjecture holds unconditionally at rank `0` for every matroid `M`. -/
theorem kahnBasisConjectureFor_zero (M : Matroid α) : M.KahnBasisConjectureFor 0 := by
  rw [kahnBasisConjectureFor_iff]
  exact fun _ _ _ ↦
    ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j, fun i ↦ Fin.elim0 i⟩

/-- Kahn's basis conjecture holds unconditionally at rank `1` for every matroid `M`. -/
theorem kahnBasisConjectureFor_one (M : Matroid α) : M.KahnBasisConjectureFor 1 := by
  rw [kahnBasisConjectureFor_iff]; intro hr B hB
  have h1 : (B 0 0).encard = 1 := by rw [(hB 0 0).encard_eq_eRank, hr]; rfl
  obtain ⟨x, hx⟩ := encard_eq_one.mp h1
  have hrng : Set.range (fun _ : Fin 1 ↦ x) = {x} := by ext z; simp [eq_comm]
  refine ⟨fun _ _ ↦ x, fun i j ↦ by rw [Fin.eq_zero i, Fin.eq_zero j, hx]; exact mem_singleton x,
    fun _ ↦ ⟨injective_of_subsingleton _, by rw [hrng, ← hx]; exact hB 0 0⟩,
    fun _ ↦ ⟨injective_of_subsingleton _, by rw [hrng, ← hx]; exact hB 0 0⟩⟩

/-- Rota's basis conjecture holds unconditionally at rank `1` for every matroid `M`. -/
theorem rotaBasisConjectureFor_one (M : Matroid α) : M.RotaBasisConjectureFor 1 :=
  (kahnBasisConjectureFor_one M).rotaBasisConjectureFor

private lemma isTransversalBase_pair_fin_two {M : Matroid α} {B : Fin 2 → Set α}
    {x y : α} (hx : x ∈ B 0) (hy : y ∈ B 1) (hxy : x ≠ y) (hbase : M.IsBase {x, y}) :
    M.IsTransversalBase B {(x, (0 : Fin 2)), (y, (1 : Fin 2))} := by
  have hfst : Prod.fst '' ({(x, (0 : Fin 2)), (y, (1 : Fin 2))} : Set (α × Fin 2)) = {x, y} := by
    ext z; simp
  refine ⟨⟨fun p hp ↦ hp.elim (fun h ↦ h ▸ hx) (fun h ↦ h ▸ hy), ?_, ?_,
    by rw [hfst]; exact hbase.indep⟩, by rw [hfst]; exact hbase⟩
  · rintro _ (rfl | rfl) _ (rfl | rfl) heq <;> dsimp only at heq <;>
      first | rfl | exact (hxy heq).elim | exact (hxy heq.symm).elim
  · rintro _ (rfl | rfl) _ (rfl | rfl) heq <;> dsimp only at heq <;>
      first | rfl | exact absurd heq (by decide)

private lemma pairwise_disjoint_pair_fin_two {x₀ x₁ y₀ y₁ : α} (hx : x₀ ≠ x₁) (hy : y₀ ≠ y₁) :
    Pairwise (Disjoint on ![(({(x₀, (0 : Fin 2)), (y₀, (1 : Fin 2))} : Set (α × Fin 2))),
      {(x₁, (0 : Fin 2)), (y₁, (1 : Fin 2))}]) := by
  have hd : Disjoint ({(x₀, (0 : Fin 2)), (y₀, (1 : Fin 2))} : Set (α × Fin 2))
      {(x₁, (0 : Fin 2)), (y₁, (1 : Fin 2))} := Set.disjoint_left.mpr fun _ hp₁ hp₂ ↦ by
    rcases hp₁ with rfl | rfl <;> rcases hp₂ with h | h <;>
      simp only [mem_singleton_iff, Prod.mk.injEq] at h <;>
      first | exact hx h.1 | exact hy h.1 | exact absurd h.2 (by decide)
  intro r₁ r₂ hne; fin_cases r₁ <;> fin_cases r₂ <;>
    first | exact (hne rfl).elim | exact hd | exact hd.symm

private lemma pair_sdiff_left {x y : α} (hxy : x ≠ y) : ({x, y} : Set α) \ {x} = {y} := by
  ext z; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
  exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_left hne, fun h ↦ ⟨Or.inr h, h ▸ hxy.symm⟩⟩

/-- Rota's basis conjecture holds unconditionally at rank `2` for **every** matroid `M`, proved via
symmetric basis exchange (`Matroid.IsBase.symmetric_exchange`). -/
theorem rotaBasisConjectureFor_two (M : Matroid α) : M.RotaBasisConjectureFor 2 := by
  rw [rotaBasisConjectureFor_iff]; intro hr B hB
  obtain ⟨a₀, a₁, ha_ne, h0⟩ := Set.encard_eq_two.mp
    (by rw [(hB 0).encard_eq_eRank, hr]; rfl : (B 0).encard = 2)
  obtain ⟨b₀, b₁, hb_ne, h1⟩ := Set.encard_eq_two.mp
    (by rw [(hB 1).encard_eq_eRank, hr]; rfl : (B 1).encard = 2)
  have hpair_ne : ∀ {u v : α}, M.IsBase {u, v} → u ≠ v := fun {u v} huv heq ↦ by
    subst heq; have hc : ({u, u} : Set α).encard = 2 := by rw [huv.encard_eq_eRank, hr]; rfl
    simp at hc
  have handle_diff : ∀ {x y : α}, x ≠ y → B 0 = {x, y} → x ∉ B 1 →
      M.HasDisjointTransversalBases B 2 := fun {x y} hxy hB0eq hxnot ↦ by
    obtain ⟨w, ⟨hw1, _⟩, hbase1, hbase2⟩ :=
      (hB 0).symmetric_exchange (hB 1) ⟨hB0eq ▸ mem_insert x {y}, hxnot⟩
    have hB1_diff : ∃ v ∈ B 1, v ≠ w ∧ B 1 \ {w} = {v} := by
      rw [h1] at hw1 ⊢; rcases hw1 with rfl | rfl
      · exact ⟨b₁, Or.inr rfl, hb_ne.symm, pair_sdiff_left hb_ne⟩
      · exact ⟨b₀, Or.inl rfl, hb_ne, by rw [pair_comm]; exact pair_sdiff_left hb_ne.symm⟩
    obtain ⟨v, hv1, hvw, hB1_sdiff⟩ := hB1_diff
    rw [hB0eq, pair_sdiff_left hxy] at hbase1; rw [hB1_sdiff] at hbase2
    have hbase1' : M.IsBase {y, w} := by rwa [pair_comm]
    refine ⟨_, pairwise_disjoint_pair_fin_two hxy hvw, fun r ↦ ?_⟩
    fin_cases r
    · exact isTransversalBase_pair_fin_two (hB0eq ▸ mem_insert x {y}) hv1 (hpair_ne hbase2) hbase2
    · exact isTransversalBase_pair_fin_two (hB0eq ▸ mem_insert_of_mem x (mem_singleton y)) hw1
        (hpair_ne hbase1') hbase1'
  by_cases ha0 : a₀ ∈ B 1
  · by_cases ha1 : a₁ ∈ B 1
    · refine ⟨_, pairwise_disjoint_pair_fin_two ha_ne ha_ne.symm, fun r ↦ ?_⟩
      fin_cases r
      · exact isTransversalBase_pair_fin_two (h0 ▸ mem_insert a₀ {a₁}) ha1 ha_ne (h0 ▸ hB 0)
      · exact isTransversalBase_pair_fin_two (h0 ▸ mem_insert_of_mem a₀ (mem_singleton a₁)) ha0
          ha_ne.symm (by rw [pair_comm, ← h0]; exact hB 0)
    · exact handle_diff ha_ne.symm (by rw [h0, pair_comm]) ha1
  · exact handle_diff ha_ne h0 ha0

end Conjectures
end Matroid

/-! ### 5. Division-Ring / Vector-Space Bridge -/

namespace Module
section SemiringDisjointTransversal
variable {R V ι : Type*} [Semiring R] [AddCommMonoid V] [Module R V]

/-- Existence of `k` pairwise disjoint transversal basis families formed from `B`. -/
def HasDisjointTransversalBases (B : ι → Basis ι R V) (k : ℕ) : Prop :=
  ∃ c : Fin k → ι → ι, (∀ r, IsBasisFamily R (fun i ↦ B i (c r i))) ∧
    ∀ i, Function.Injective (fun r ↦ c r i)

/-- Logical characterization of `Module.HasDisjointTransversalBases`. -/
@[grind =] lemma hasDisjointTransversalBases_iff (B : ι → Basis ι R V) (k : ℕ) :
    HasDisjointTransversalBases B k ↔ ∃ c : Fin k → ι → ι,
      (∀ r, IsBasisFamily R (fun i ↦ B i (c r i))) ∧ ∀ i, Function.Injective (fun r ↦ c r i) :=
  Iff.rfl

/-- Every tuple of bases trivially admits `0` disjoint transversal bases. -/
@[simp] lemma hasDisjointTransversalBases_zero (B : ι → Basis ι R V) :
    HasDisjointTransversalBases B 0 := ⟨Fin.elim0, fun r ↦ Fin.elim0 r, fun _ r ↦ Fin.elim0 r⟩

/-- Monotonicity of `Module.HasDisjointTransversalBases` downwards in `k`. -/
lemma HasDisjointTransversalBases.mono {B : ι → Basis ι R V} {k l : ℕ} (hkl : l ≤ k)
    (h : HasDisjointTransversalBases B k) : HasDisjointTransversalBases B l :=
  let ⟨c, hbas, hinj⟩ := h
  ⟨fun r ↦ c (Fin.castLE hkl r), fun r ↦ hbas (Fin.castLE hkl r),
    fun i _ _ heq ↦ Fin.castLE_injective hkl (hinj i heq)⟩

/-- For finite nonempty `ι`, no tuple of bases admits more than `Fintype.card ι` disjoint
transversal bases. -/
lemma not_hasDisjointTransversalBases_of_card_lt [Fintype ι] [Nonempty ι]
    (B : ι → Basis ι R V) {k : ℕ} (hk : Fintype.card ι < k) :
    ¬ HasDisjointTransversalBases B k := fun ⟨c, _, hinj⟩ ↦ by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hle := Fintype.card_le_of_injective (fun r ↦ c r i₀) (hinj i₀)
  rw [Fintype.card_fin] at hle; omega

/-- For finite `ι`, having `Fintype.card ι` disjoint transversal bases is equivalent to the
permutation-tuple formulation in `Module.RotaBasisConjectureOn`. -/
theorem hasDisjointTransversalBases_card_iff [Fintype ι] (B : ι → Basis ι R V) :
    HasDisjointTransversalBases B (Fintype.card ι) ↔
      ∃ σ : ι → Equiv.Perm ι, ∀ j : ι, IsBasisFamily R (fun i ↦ B i (σ i j)) := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  refine ⟨fun ⟨c, hbas, hinj⟩ ↦ ⟨fun i ↦ Equiv.ofBijective (fun j ↦ c (e j) i)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨(hinj i).comp e.injective, rfl⟩),
      fun j ↦ by simpa [Equiv.ofBijective_apply] using hbas (e j)⟩,
    fun ⟨σ, hσ⟩ ↦ ⟨fun r i ↦ σ i (e.symm r), fun r ↦ hσ (e.symm r),
      fun i _ _ heq ↦ e.symm.injective ((σ i).injective heq)⟩⟩
end SemiringDisjointTransversal
end Module

namespace Matroid
section VectorSpaceBridge
variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- A subset `S : Set V` is a base of `vectorMatroid K id Set.univ` iff it is linearly independent
and spans `V`. -/
theorem vectorMatroid_id_isBase_iff {S : Set V} :
    (vectorMatroid K (id : V → V) Set.univ).IsBase S ↔
      LinearIndependent K ((↑) : S → V) ∧ Submodule.span K S = ⊤ :=
  ⟨fun hB ↦ ⟨hB.indep.2, eq_top_iff.mpr fun v _ ↦ by
      have hv : v ∈ (vectorMatroid K (id : V → V) Set.univ).closure S := by
        rw [hB.closure_eq, vectorMatroid_ground]; exact mem_univ v
      simpa [mem_vectorMatroid_closure_iff] using hv⟩,
    fun ⟨hli, hspan⟩ ↦ ((vectorMatroid_indep_iff (K := K)).mpr
      ⟨subset_univ S, hli⟩).isBase_of_ground_subset_closure fun v _ ↦ by
        rw [mem_vectorMatroid_closure_iff]; exact ⟨mem_univ v, by simp [image_id', hspan]⟩⟩

/-- The range of any bundled `Module.Basis ι K V` is a base of `vectorMatroid K id Set.univ`. -/
theorem vectorMatroid_id_isBase_range {ι : Type*} (b : Module.Basis ι K V) :
    (vectorMatroid K (id : V → V) Set.univ).IsBase (Set.range b) :=
  vectorMatroid_id_isBase_iff.mpr ⟨(linearIndependent_equiv
    (Equiv.ofBijective (Set.rangeFactorization b)
      ⟨fun _ _ h ↦ b.injective (congrArg Subtype.val h), Set.rangeFactorization_surjective⟩)).mp
      b.linearIndependent, b.span_eq⟩

private lemma finite_span_id_univ [Module.Finite K V] :
    Module.Finite K ↥(Submodule.span K ((id : V → V) '' Set.univ)) := by
  have hspan : Submodule.span K ((id : V → V) '' Set.univ) = ⊤ := by simp
  rw [hspan]; exact Module.Finite.equiv (Submodule.topEquiv (R := K) (M := V)).symm

/-- When `V` is finite-dimensional over `K`, `vectorMatroid K id Set.univ` has finite rank. -/
instance instRankFiniteVectorMatroidId [Module.Finite K V] :
    RankFinite (vectorMatroid K (id : V → V) Set.univ) :=
  let _ := finite_span_id_univ (K := K) (V := V)
  instRankFiniteVectorMatroid K (id : V → V) Set.univ

/-- The natural-number rank of `vectorMatroid K id Set.univ` equals `Module.finrank K V`. -/
theorem vectorMatroid_id_rank_eq_finrank [Module.Finite K V] :
    (vectorMatroid K (id : V → V) Set.univ).rank = Module.finrank K V := by
  have := finite_span_id_univ (K := K) (V := V)
  have hspan : Submodule.span K ((id : V → V) '' Set.univ) = ⊤ := by simp
  rw [vectorMatroid_rank_eq_finrank K (id : V → V) Set.univ, hspan]; exact finrank_top K V

/-- Over any division ring `K` and finite-dimensional `K`-module `V`, `k` pairwise disjoint
transversal bases of `vectorMatroid K id Set.univ` for `Set.range (B i)` are equivalent to
`Module.HasDisjointTransversalBases B k`. -/
theorem hasDisjointTransversalBases_vectorMatroid_id_iff [Module.Finite K V] {ι : Type*}
    (B : ι → Module.Basis ι K V) (k : ℕ) :
    (vectorMatroid K (id : V → V) Set.univ).HasDisjointTransversalBases
      (fun i ↦ Set.range (B i)) k ↔ Module.HasDisjointTransversalBases B k := by
  classical
  let M := vectorMatroid K (id : V → V) Set.univ
  constructor
  · rintro ⟨T, hdisj, htb⟩
    by_cases hι : IsEmpty ι
    · refine ⟨fun _ i ↦ hι.elim i, fun r ↦ ?_, fun i ↦ hι.elim i⟩
      have hT : T r = ∅ := by ext ⟨_, i⟩; exact hι.elim i
      have hspan := (vectorMatroid_id_isBase_iff.mp (by simpa [hT] using (htb r).2)).2
      exact (Module.isBasisFamily_iff _).mpr
        ⟨linearIndependent_empty_type, by simpa [Set.range_eq_empty] using hspan⟩
    · obtain ⟨i₀⟩ := not_isEmpty_iff.mp hι
      have : Finite ι := Module.Finite.finite_basis (B i₀)
      let _ : Fintype ι := Fintype.ofFinite ι
      have hcard : Fintype.card ι = M.rank := by
        rw [vectorMatroid_id_rank_eq_finrank, Module.finrank_eq_card_basis (B i₀)]
      have hex : ∀ (r : Fin k) (i : ι), ∃ j : ι, (B i j, i) ∈ T r := fun r i ↦ by
        obtain ⟨⟨v, i'⟩, hv, hi'⟩ := (htb r).snd_image_eq_univ hcard ▸ mem_univ i
        dsimp only at hi'; subst hi'
        obtain ⟨j, hj⟩ := (htb r).1.1 hv; dsimp only at hj; exact ⟨j, hj.symm ▸ hv⟩
      choose c hc using hex
      refine ⟨c, fun r ↦ ?_, fun i r₁ r₂ heq ↦ ?_⟩
      · have hrng : Set.range (fun i : ι ↦ B i (c r i)) = Prod.fst '' T r := by
          ext v; exact ⟨fun ⟨i, hi⟩ ↦ ⟨(B i (c r i), i), hc r i, hi⟩,
            fun ⟨⟨_, i⟩, hv, hv'⟩ ↦
              ⟨i, hv' ▸ (Prod.mk.inj ((htb r).1.injOn_snd hv (hc r i) rfl)).1.symm⟩⟩
        have hinj_r : Injective (fun i : ι ↦ B i (c r i)) := fun i₁ i₂ heq ↦
          (Prod.mk.inj ((htb r).1.injOn_fst (hc r i₁) (hc r i₂) heq)).2
        obtain ⟨hli_set, hspan_set⟩ := vectorMatroid_id_isBase_iff.mp (htb r).2
        rw [Module.isBasisFamily_iff]; refine ⟨?_, by rw [hrng, hspan_set]⟩
        let e : ι ≃ ↥(Prod.fst '' T r) := Equiv.ofBijective
          (fun i ↦ ⟨B i (c r i), by rw [← hrng]; exact mem_range_self i⟩)
          ⟨fun _ _ h ↦ hinj_r (congrArg Subtype.val h), fun ⟨v, hv⟩ ↦ by
            rw [← hrng] at hv; obtain ⟨i, rfl⟩ := hv; exact ⟨i, rfl⟩⟩
        exact (linearIndependent_equiv e).mpr hli_set
      · by_contra hne
        have h2 : (B i (c r₂ i), i) ∈ T r₂ := hc r₂ i
        dsimp only at heq; rw [← heq] at h2
        exact Set.disjoint_left.mp (hdisj hne) (hc r₁ i) h2
  · rintro ⟨c, hbas, hinj⟩
    refine ⟨fun r ↦ Set.range (fun i : ι ↦ (B i (c r i), i)),
      fun r₁ r₂ hne ↦ Set.disjoint_left.mpr ?_, fun r ↦ ?_⟩
    · rintro _ ⟨i₁, rfl⟩ ⟨i₂, hi⟩
      have hi_eq : i₁ = i₂ := (Prod.mk.inj hi).2.symm; subst hi_eq
      exact hne (hinj i₁ ((B i₁).injective (Prod.mk.inj hi).1.symm))
    · have hfst : Prod.fst '' Set.range (fun i : ι ↦ (B i (c r i), i)) =
          Set.range (fun i : ι ↦ B i (c r i)) := by ext v; simp
      have hbase_r : M.IsBase (Set.range (fun i : ι ↦ B i (c r i))) := by
        simpa [Module.IsBasisFamily.coe_toBasis] using
          vectorMatroid_id_isBase_range (hbas r).toBasis
      refine ⟨⟨?_, ?_, ?_, by rw [hfst]; exact hbase_r.indep⟩, by rw [hfst]; exact hbase_r⟩
      · rintro _ ⟨i, rfl⟩; exact mem_range_self (c r i)
      · rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ heq
        have := (hbas r).linearIndependent.injective heq; subst this; rfl
      · rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ heq; dsimp only at heq; subst heq; rfl

/-- Bridge from matroid Rota's basis conjecture on `vectorMatroid K id Set.univ` to
`Module.RotaBasisConjectureOn K V ι` over **any** division ring `K`. -/
theorem RotaBasisConjectureOn.module_rotaBasisConjectureOn {ι : Type*} [Fintype ι]
    (h : (vectorMatroid K (id : V → V) Set.univ).RotaBasisConjectureOn ι) :
    Module.RotaBasisConjectureOn K V ι := by
  by_cases hι : IsEmpty ι
  · exact Module.rotaBasisConjectureOn_of_subsingleton
  · obtain ⟨i₀⟩ := not_isEmpty_iff.mp hι
    intro B
    have : Module.Finite K V := Module.Finite.of_basis (B i₀)
    have hr : (vectorMatroid K (id : V → V) Set.univ).eRank = (Fintype.card ι : ℕ∞) := by
      rw [← cast_rank_eq _, vectorMatroid_id_rank_eq_finrank, Module.finrank_eq_card_basis (B i₀)]
    exact (Module.hasDisjointTransversalBases_card_iff B).mp
      ((hasDisjointTransversalBases_vectorMatroid_id_iff B (Fintype.card ι)).mp
        (h hr (fun i ↦ Set.range (B i)) (fun i ↦ vectorMatroid_id_isBase_range (B i))))

/-- The global matroid Rota Basis Conjecture implies `Module.RotaBasisConjecture F` for every
field `F` in the same universe. -/
theorem RotaBasisConjecture.module_rotaBasisConjecture.{u} (h : RotaBasisConjecture.{u})
    (F : Type u) [Field F] : Module.RotaBasisConjecture F := fun n ↦
  (h (Fin n → F) (vectorMatroid F (id : (Fin n → F) → (Fin n → F)) Set.univ)
    n).module_rotaBasisConjectureOn

end VectorSpaceBridge

end Matroid

namespace Module

/-- At order `n = 2`, `Module.RotaBasisConjectureFor` holds unconditionally over **every** division
ring `K` (generalizing the commutative-field proof via matroid symmetric exchange). -/
theorem rotaBasisConjectureFor_two_divisionRing {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] : RotaBasisConjectureFor K V 2 :=
  (Matroid.rotaBasisConjectureFor_two
    (Matroid.vectorMatroid K (id : V → V) Set.univ)).module_rotaBasisConjectureOn

end Module

/-! ### 6. Non-Vacuity and Non-Tautology Witnesses -/

namespace Matroid
section Witnesses

private lemma unifOn_fin_three_rank : (unifOn (Set.univ : Set (Fin 3)) 2).rank = 2 := by
  simp [← unif_def]

private lemma isBase_unifOn_fin_three_pair {x y : Fin 3} (hne : x ≠ y) :
    (unifOn (Set.univ : Set (Fin 3)) 2).IsBase {x, y} := by
  have hle : ((2 : ℕ) : ℕ∞) ≤ (Set.univ : Set (Fin 3)).encard := by
    rw [encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]; norm_num
  rw [unifOn_isBase_iff_of_le hle]; exact ⟨subset_univ _, by simpa using encard_pair hne⟩

/-- Positive witness for `IsRainbowIndep` on `unifOn Set.univ 2 : Matroid (Fin 3)`. -/
theorem isRainbowIndep_unifOn_fin_three_witness :
    (unifOn (Set.univ : Set (Fin 3)) 2).IsRainbowIndep ![({0, 1} : Set (Fin 3)), {1, 2}]
      {((0 : Fin 3), (0 : Fin 2)), ((2 : Fin 3), (1 : Fin 2))} :=
  (isTransversalBase_pair_fin_two (by simp) (by simp) (by decide)
    (isBase_unifOn_fin_three_pair (by decide))).1

/-- Negative witness for `IsRainbowIndep` on `unifOn Set.univ 2 : Matroid (Fin 3)`. -/
theorem not_isRainbowIndep_unifOn_fin_three_witness :
    ¬ (unifOn (Set.univ : Set (Fin 3)) 2).IsRainbowIndep ![({0, 1} : Set (Fin 3)), {1, 2}]
      {((0 : Fin 3), (0 : Fin 2)), ((1 : Fin 3), (0 : Fin 2))} := fun h ↦
  absurd (congrArg Prod.fst (h.injOn_snd (mem_insert _ _) (mem_insert_of_mem _ (mem_singleton _))
    rfl)) (by decide)

/-- Positive witness for `IsTransversalBase` on `unifOn Set.univ 2 : Matroid (Fin 3)`. -/
theorem isTransversalBase_unifOn_fin_three_witness :
    (unifOn (Set.univ : Set (Fin 3)) 2).IsTransversalBase ![({0, 1} : Set (Fin 3)), {1, 2}]
      {((0 : Fin 3), (0 : Fin 2)), ((2 : Fin 3), (1 : Fin 2))} :=
  isTransversalBase_pair_fin_two (by simp) (by simp) (by decide)
    (isBase_unifOn_fin_three_pair (by decide))

/-- Negative witness for `IsTransversalBase` on `unifOn Set.univ 2 : Matroid (Fin 3)`. -/
theorem not_isTransversalBase_unifOn_fin_three_witness :
    ¬ (unifOn (Set.univ : Set (Fin 3)) 2).IsTransversalBase ![({0, 1} : Set (Fin 3)), {1, 2}]
      {((0 : Fin 3), (0 : Fin 2))} := fun h ↦ by
  have hnc := h.ncard_eq_rank; rw [ncard_singleton, unifOn_fin_three_rank] at hnc
  exact absurd hnc (by decide)

/-- Positive witness for `HasDisjointTransversalBases` on `unifOn Set.univ 2 : Matroid (Fin 3)`. -/
theorem hasDisjointTransversalBases_unifOn_fin_three_witness :
    (unifOn (Set.univ : Set (Fin 3)) 2).HasDisjointTransversalBases
      ![({0, 1} : Set (Fin 3)), {1, 2}] 2 := by
  refine ⟨![{((0 : Fin 3), (0 : Fin 2)), ((1 : Fin 3), (1 : Fin 2))},
      {((1 : Fin 3), (0 : Fin 2)), ((2 : Fin 3), (1 : Fin 2))}],
    pairwise_disjoint_pair_fin_two (by decide) (by decide), fun r ↦ ?_⟩
  fin_cases r <;> exact isTransversalBase_pair_fin_two (by simp) (by simp) (by decide)
    (isBase_unifOn_fin_three_pair (by decide))

/-- Negative witness for `HasDisjointTransversalBases` on `unifOn Set.univ 2 : Matroid (Fin 3)`. -/
theorem not_hasDisjointTransversalBases_unifOn_fin_three_witness :
    ¬ (unifOn (Set.univ : Set (Fin 3)) 2).HasDisjointTransversalBases
      ![({0, 1} : Set (Fin 3)), {1, 2}] 3 := fun h ↦ by
  have hle := h.le_ncard (by rw [Fintype.card_fin, unifOn_fin_three_rank]) (c := 0) (Set.toFinite _)
  have hnc : ((![({0, 1} : Set (Fin 3)), {1, 2}] : Fin 2 → Set (Fin 3)) 0).ncard = 2 := by
    simp [ncard_pair (by decide : (0 : Fin 3) ≠ 1)]
  omega

/-- Positive witness for `HasKahnRowSelection` on `unifOn Set.univ 2 : Matroid (Fin 3)`. -/
theorem hasKahnRowSelection_unifOn_fin_three_witness :
    (unifOn (Set.univ : Set (Fin 3)) 2).HasKahnRowSelection
      (fun (_ : Fin 2) j ↦ ![({0, 1} : Set (Fin 3)), {1, 2}] j) 2 := by
  let b : Fin 2 → Fin 2 → Fin 3 := fun | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 2
  have hpair : ∀ f : Fin 2 → Fin 3, Set.range f = {f 0, f 1} := fun f ↦ by
    ext x; simp [Fin.exists_fin_two]; tauto
  refine ⟨b, Set.univ, finite_univ, fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [b],
    fun j ↦ ⟨fun i₁ _ i₂ _ h ↦ by fin_cases j <;> fin_cases i₁ <;> fin_cases i₂ <;> simp_all [b],
      by rw [image_univ]; fin_cases j <;>
        exact (hpair _) ▸ (isBase_unifOn_fin_three_pair (by decide)).indep⟩,
    fun i _ ↦ ⟨fun j₁ j₂ h ↦ by fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;> simp_all [b],
      by fin_cases i <;> exact (hpair _) ▸ isBase_unifOn_fin_three_pair (by decide)⟩,
    by simp [ncard_univ]⟩

/-- Negative witness for `HasKahnRowSelection` on `unifOn Set.univ 2 : Matroid (Fin 3)`. -/
theorem not_hasKahnRowSelection_unifOn_fin_three_witness :
    ¬ (unifOn (Set.univ : Set (Fin 3)) 2).HasKahnRowSelection
      (fun (_ : Fin 2) j ↦ ![({0, 1} : Set (Fin 3)), {1, 2}] j) 3 := fun h ↦ by
  have hle := h.le_card; rw [Fintype.card_fin] at hle; omega

end Witnesses
end Matroid

namespace Module
/-- Positive witness for `Module.HasDisjointTransversalBases` on `Fin 2 → ℚ`. -/
theorem hasDisjointTransversalBases_fin_two_rat_witness :
    HasDisjointTransversalBases (fun _ : Fin 2 ↦ Pi.basisFun ℚ (Fin 2)) 2 := by
  refine ⟨![![0, 1], ![1, 0]], fun r ↦ ?_,
    fun i r₁ r₂ h ↦ by fin_cases i <;> fin_cases r₁ <;> fin_cases r₂ <;> simp_all⟩
  fin_cases r
  · exact (show (fun i : Fin 2 ↦ Pi.basisFun ℚ (Fin 2) (![![0, 1], ![1, 0]] 0 i)) =
      Pi.basisFun ℚ (Fin 2) by ext i j; fin_cases i <;> rfl) ▸ isBasisFamily_piBasisFun
  · exact (show (fun i : Fin 2 ↦ Pi.basisFun ℚ (Fin 2) (![![0, 1], ![1, 0]] 1 i)) =
      (Pi.basisFun ℚ (Fin 2)) ∘ (Equiv.swap (0 : Fin 2) 1) by ext i j; fin_cases i <;> rfl) ▸
      isBasisFamily_piBasisFun.comp_equiv (Equiv.swap (0 : Fin 2) 1)

/-- Negative witness for `Module.HasDisjointTransversalBases` on `Fin 2 → ℚ`. -/
theorem not_hasDisjointTransversalBases_fin_two_rat_witness :
    ¬ HasDisjointTransversalBases (fun _ : Fin 2 ↦ Pi.basisFun ℚ (Fin 2)) 3 :=
  not_hasDisjointTransversalBases_of_card_lt _ (by simp)
end Module
