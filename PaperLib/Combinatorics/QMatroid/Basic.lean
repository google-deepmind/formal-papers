module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.Order.Closure
public import TauCeti.Order.Lattice.Submodular

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Q-Matroids: Axioms, Closure, Flats, Minors, Uniform Q-Matroids, and Equivalences

This module defines $q$-matroids (`QMatroid F E`) on the subspace lattice `Submodule F E` of a
finite-dimensional left vector space `E` over a division ring `F` and develops their core
combinatorial theory: rank inequalities, closure operator and Steinitz–Mac Lane vector exchange,
independent/dependent spaces, bases and rank recovery, circuits, open spaces, flats, hyperplanes,
the complete lattice `QMatroid.Flat`, uniform/trivial/free $q$-matroids, restriction and quotient
contraction minors, linear and lattice equivalences, and concrete witnesses over `ZMod 2`.

## Main declarations

- `QMatroid`, `QMatroid.rank`, `QMatroid.rk_bot`, `QMatroid.rk_top`, `QMatroid.isSubmodular_rk`,
  `QMatroid.rk_sup_eq_of_forall_mem`, `QMatroid.rk_sub_le_rk_sup_add_finrank`.
- `QMatroid.IsIndep`, `QMatroid.IsDep`, `QMatroid.IsBasis`, `QMatroid.IsIndep.exists_le_isBasis`,
  `QMatroid.rk_eq_sSup_finrank_isIndep`, `QMatroid.ext_of_isIndep_iff`.
- `QMatroid.IsCircuit`, `QMatroid.IsOpen`, `QMatroid.IsFlat`, `QMatroid.IsHyperplane`,
  `QMatroid.closure`, `QMatroid.closure_exchange`, `QMatroid.isFlat_eq_sInf_isHyperplane`.
- `QMatroid.Flat`, `QMatroid.Flat.ofClosure`, `QMatroid.Flat.instCompleteLattice`.
- `QMatroid.uniform`, `QMatroid.trivial`, `QMatroid.free`, `QMatroid.restrict`, `QMatroid.contract`.
- `QMatroid.comap`, `QMatroid.mapEquiv`, `QMatroid.Equiv`, `QMatroid.IsEquiv`,
  `QMatroid.LatticeEquiv`.

## References

* Heide Gluesing-Luerssen, Benjamin Jany, *Decompositions of q-Matroids Using Cyclic Flats*,
  arXiv:2302.02260 (2023) (source licensed under CC BY 4.0).
-/

public section

open Submodule

/-! ### 1. Core Q-Matroid Structure and Rank Axioms -/

/-- A $q$-matroid on a finite-dimensional left vector space `E` over a division ring `F`. -/
@[ext]
structure QMatroid (F E : Type*) [DivisionRing F] [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] where
  /-- The rank function assigning a natural number to each `F`-subspace of `E`. -/
  rk : Submodule F E → ℕ
  /-- (R1) Dimension-boundedness: every subspace has rank at most its dimension over `F`. -/
  rk_le_finrank : ∀ V : Submodule F E, rk V ≤ Module.finrank F V
  /-- (R2) Monotonicity: subspace inclusion preserves rank inequalities. -/
  rk_mono : Monotone rk
  /-- (R3) Submodularity: `rk (V ⊔ W) + rk (V ⊓ W) ≤ rk V + rk W`. -/
  rk_submodular : ∀ V W : Submodule F E, rk (V ⊔ W) + rk (V ⊓ W) ≤ rk V + rk W

namespace QMatroid

section RankProperties

variable {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- Extensionality for $q$-matroids in terms of pointwise equality of rank functions. -/
theorem ext_rk {M₁ M₂ : QMatroid F E} (h : ∀ V : Submodule F E, M₁.rk V = M₂.rk V) :
    M₁ = M₂ := QMatroid.ext (funext h)

/-- Ambient rank of a $q$-matroid `M`, equal to `M.rk ⊤`. -/
@[expose] def rank (M : QMatroid F E) : ℕ := M.rk ⊤

/-- Unfolded definition of `QMatroid.rank`. -/
theorem rank_def (M : QMatroid F E) : M.rank = M.rk ⊤ := rfl

/-- The rank of the zero subspace is `0`. -/
@[simp] theorem rk_bot (M : QMatroid F E) : M.rk ⊥ = 0 := by
  have h := M.rk_le_finrank ⊥; rw [finrank_bot] at h; exact Nat.eq_zero_of_le_zero h

/-- The rank of the top subspace `⊤` equals `M.rank`. -/
@[simp] theorem rk_top (M : QMatroid F E) : M.rk ⊤ = M.rank := rfl

/-- Every subspace has rank at most the ambient rank `M.rank`. -/
theorem rk_le_rank (M : QMatroid F E) (V : Submodule F E) : M.rk V ≤ M.rank := M.rk_mono le_top

/-- The ambient rank of `M` is at most `Module.finrank F E`. -/
theorem rank_le_finrank (M : QMatroid F E) : M.rank ≤ Module.finrank F E := by
  have h := M.rk_le_finrank ⊤; rwa [finrank_top] at h

/-- The rank function of a $q$-matroid is submodular (`TauCeti.IsSubmodular`). -/
theorem isSubmodular_rk (M : QMatroid F E) : TauCeti.IsSubmodular M.rk :=
  (TauCeti.isSubmodular_def M.rk).mpr M.rk_submodular

omit [FiniteDimensional F E] in
private lemma finrank_span_singleton_le (x : E) : Module.finrank F (F ∙ x) ≤ 1 := by
  by_cases hx : x = 0
  · subst hx; rw [span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
  · exact (finrank_span_singleton hx).le

/-- Adjoining a single vector increases rank by at most `1`. -/
theorem rk_sup_span_singleton_le (M : QMatroid F E) (V : Submodule F E) (x : E) :
    M.rk (V ⊔ F ∙ x) ≤ M.rk V + 1 := by
  have hsub := M.rk_submodular V (F ∙ x)
  have hle := M.rk_le_finrank (F ∙ x)
  have hfin : Module.finrank F (F ∙ x) ≤ 1 := finrank_span_singleton_le x
  omega

/-- Adjoining a single vector either preserves rank or increases it by `1`. -/
theorem rk_sup_span_singleton_eq_or (M : QMatroid F E) (V : Submodule F E) (x : E) :
    M.rk (V ⊔ F ∙ x) = M.rk V ∨ M.rk (V ⊔ F ∙ x) = M.rk V + 1 := by
  have hlo := M.rk_mono (le_sup_left : V ≤ V ⊔ F ∙ x)
  have hhi := M.rk_sup_span_singleton_le V x
  omega

/-- The rank of a join is at most the sum of the ranks. -/
theorem rk_sup_le_add (M : QMatroid F E) (V W : Submodule F E) :
    M.rk (V ⊔ W) ≤ M.rk V + M.rk W := by have h := M.rk_submodular V W; omega

omit [FiniteDimensional F E] in
private lemma exists_isCompl_within {A B : Submodule F E} (hAB : A ≤ B) :
    ∃ C : Submodule F E, C ≤ B ∧ A ⊓ C = ⊥ ∧ A ⊔ C = B := by
  obtain ⟨C', hC'⟩ := Submodule.exists_isCompl (A.comap B.subtype)
  refine ⟨C'.map B.subtype, map_subtype_le B C', ?_, ?_⟩
  · rw [eq_bot_iff]; intro x ⟨hxA, hxC⟩
    rcases mem_map.mp hxC with ⟨⟨y, hyB⟩, hyC', hyeq⟩
    have hyx : y = x := hyeq
    subst hyx
    have hmem : (⟨y, hyB⟩ : B) ∈ A.comap B.subtype ⊓ C' := ⟨hxA, hyC'⟩
    rw [hC'.inf_eq_bot, Submodule.mem_bot] at hmem
    exact congrArg Subtype.val hmem
  · refine le_antisymm (sup_le hAB (map_subtype_le B C')) fun x hxB ↦ ?_
    have hmem : (⟨x, hxB⟩ : B) ∈ A.comap B.subtype ⊔ C' := hC'.sup_eq_top ▸ Submodule.mem_top
    rcases mem_sup.mp hmem with ⟨⟨a, _⟩, ha, ⟨c, _⟩, hc, hsum⟩
    have hsum' : a + c = x := congrArg Subtype.val hsum
    rw [← hsum']
    exact add_mem (mem_sup_left ha) (mem_sup_right (mem_map_of_mem hc))

/-- Nullity monotonicity: for `A ≤ B`, `M.rk B + finrank F A ≤ M.rk A + finrank F B`. -/
theorem rk_sub_le_rk_sup_add_finrank (M : QMatroid F E) {A B : Submodule F E} (hAB : A ≤ B) :
    M.rk B + Module.finrank F A ≤ M.rk A + Module.finrank F B := by
  obtain ⟨C, _, hinf, hsup⟩ := exists_isCompl_within hAB
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq A C
  have hsub := M.rk_submodular A C
  have hC := M.rk_le_finrank C
  rw [hsup, hinf, finrank_bot, add_zero] at hdim
  rw [hsup, hinf, M.rk_bot, add_zero] at hsub
  omega

private lemma rk_sup_eq_of_forall_mem_aux (M : QMatroid F E) {V : Submodule F E} :
    ∀ n (W : Submodule F E), Module.finrank F W = n →
      (∀ w ∈ W, M.rk (V ⊔ F ∙ w) = M.rk V) → M.rk (V ⊔ W) = M.rk V
  | 0, W, hn, _ => by rw [finrank_eq_zero.mp hn, sup_bot_eq]
  | n + 1, W, hn, h => by
    obtain ⟨W', hW'W, hdimW'⟩ :=
      Submodule.exists_le_and_finrank_eq W (by omega : n ≤ Module.finrank F W)
    have hnotle : ¬ W ≤ W' := fun hle ↦ by have := Submodule.finrank_mono hle; omega
    obtain ⟨w, hwW, hwW'⟩ := not_le_iff_exists_mem_notMem.mp hnotle
    have hsup := Submodule.sup_span_singleton_eq_of_le_of_finrank_eq hW'W hwW hwW' (by omega)
    have hW' := rk_sup_eq_of_forall_mem_aux M n W' hdimW' fun u hu ↦ h u (hW'W hu)
    have hw := h w hwW
    have hsub := M.rk_submodular (V ⊔ W') (V ⊔ F ∙ w)
    have hjoin : (V ⊔ W') ⊔ (V ⊔ F ∙ w) = V ⊔ W := by
      rw [← hsup]; exact le_antisymm (sup_le (sup_le le_sup_left (le_sup_left.trans le_sup_right))
        (sup_le le_sup_left (le_sup_right.trans le_sup_right)))
        (sup_le (le_sup_left.trans le_sup_left)
          (sup_le (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_right)))
    have hmeet := M.rk_mono (le_inf le_sup_left le_sup_left : V ≤ (V ⊔ W') ⊓ (V ⊔ F ∙ w))
    have hlo := M.rk_mono (le_sup_left : V ≤ V ⊔ W)
    rw [hjoin] at hsub; omega

/-- Closure absorption: if adjoining every vector of `W` preserves `M.rk V`, then
`M.rk (V ⊔ W) = M.rk V`. -/
theorem rk_sup_eq_of_forall_mem (M : QMatroid F E) {V W : Submodule F E}
    (h : ∀ w ∈ W, M.rk (V ⊔ F ∙ w) = M.rk V) : M.rk (V ⊔ W) = M.rk V :=
  rk_sup_eq_of_forall_mem_aux M (Module.finrank F W) W rfl h

/-- Monotonicity of dependence: if `W ≤ V` and `M.rk (W ⊔ F ∙ x) = M.rk W`, then
`M.rk (V ⊔ F ∙ x) = M.rk V`. -/
theorem rk_sup_span_singleton_of_le (M : QMatroid F E) {W V : Submodule F E} {x : E}
    (hWV : W ≤ V) (hx : M.rk (W ⊔ F ∙ x) = M.rk W) : M.rk (V ⊔ F ∙ x) = M.rk V := by
  have hsub := M.rk_submodular V (W ⊔ F ∙ x)
  have hjoin : V ⊔ (W ⊔ F ∙ x) = V ⊔ F ∙ x := by rw [← sup_assoc, sup_eq_left.mpr hWV]
  have hmeet := M.rk_mono (le_inf hWV le_sup_left : W ≤ V ⊓ (W ⊔ F ∙ x))
  have hlo := M.rk_mono (le_sup_left : V ≤ V ⊔ F ∙ x)
  rw [hjoin] at hsub; omega

end RankProperties

/-! ### 2. Independent Spaces, Bases, Circuits, and Open Spaces -/

section Spaces

variable {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- A subspace `I` is independent in `M` if `M.rk I = Module.finrank F I`. -/
@[expose] def IsIndep (M : QMatroid F E) (I : Submodule F E) : Prop := M.rk I = Module.finrank F I

/-- Unfolded characterization of `QMatroid.IsIndep`. -/
theorem isIndep_def (M : QMatroid F E) (I : Submodule F E) :
    M.IsIndep I ↔ M.rk I = Module.finrank F I := Iff.rfl

/-- Extract `M.rk I = Module.finrank F I` from `M.IsIndep I`. -/
theorem IsIndep.rk_eq_finrank {M : QMatroid F E} {I : Submodule F E} (hI : M.IsIndep I) :
    M.rk I = Module.finrank F I := hI

/-- The zero subspace is independent in every $q$-matroid. -/
@[simp] theorem isIndep_bot (M : QMatroid F E) : M.IsIndep ⊥ := by
  rw [isIndep_def, M.rk_bot, finrank_bot]

/-- Every subspace of an independent subspace is independent. -/
theorem IsIndep.mono {M : QMatroid F E} {I J : Submodule F E} (hJ : M.IsIndep J)
    (hIJ : I ≤ J) : M.IsIndep I := by
  have hnull := M.rk_sub_le_rk_sup_add_finrank hIJ
  have hle := M.rk_le_finrank I
  rw [hJ.rk_eq_finrank] at hnull
  exact le_antisymm hle (by omega)

/-- A subspace `V` is dependent in `M` if it is not independent. -/
@[expose] def IsDep (M : QMatroid F E) (V : Submodule F E) : Prop := ¬ M.IsIndep V

/-- Unfolded characterization of `QMatroid.IsDep`. -/
theorem isDep_def (M : QMatroid F E) (V : Submodule F E) : M.IsDep V ↔ ¬ M.IsIndep V := Iff.rfl

/-- A subspace `V` is dependent iff `M.rk V < Module.finrank F V`. -/
theorem isDep_iff_rk_lt_finrank (M : QMatroid F E) (V : Submodule F E) :
    M.IsDep V ↔ M.rk V < Module.finrank F V := by
  rw [isDep_def, isIndep_def]; have h := M.rk_le_finrank V; omega

/-- The zero subspace is not dependent. -/
@[simp] theorem not_isDep_bot (M : QMatroid F E) : ¬ M.IsDep ⊥ := by simp [isDep_def]

/-- A subspace `I` is a basis of `V` in `M` if `I ≤ V`, `M.IsIndep I`, and `M.rk I = M.rk V`. -/
@[expose] def IsBasis (M : QMatroid F E) (I V : Submodule F E) : Prop :=
  I ≤ V ∧ M.IsIndep I ∧ M.rk I = M.rk V

/-- Unfolded characterization of `QMatroid.IsBasis`. -/
theorem isBasis_def (M : QMatroid F E) (I V : Submodule F E) :
    M.IsBasis I V ↔ I ≤ V ∧ M.IsIndep I ∧ M.rk I = M.rk V := Iff.rfl

/-- Every basis of `V` has dimension equal to `M.rk V`. -/
theorem IsBasis.finrank_eq_rk {M : QMatroid F E} {I V : Submodule F E} (h : M.IsBasis I V) :
    Module.finrank F I = M.rk V := h.2.1.rk_eq_finrank.symm.trans h.2.2

private lemma exists_le_isBasis_aux (M : QMatroid F E) (V : Submodule F E) :
    ∀ d (I : Submodule F E), Module.finrank F V - Module.finrank F I = d →
      I ≤ V → M.IsIndep I → ∃ B, I ≤ B ∧ M.IsBasis B V := by
  intro d; induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro I hd hIV hI
    by_cases hrk : M.rk I = M.rk V
    · exact ⟨I, le_rfl, hIV, hI, hrk⟩
    · have hex : ∃ x ∈ V, M.rk (I ⊔ F ∙ x) ≠ M.rk I := by
        by_contra hnone; push Not at hnone
        have hsup := M.rk_sup_eq_of_forall_mem hnone
        rw [sup_eq_right.mpr hIV] at hsup; exact hrk hsup.symm
      obtain ⟨x, hxV, hxrk⟩ := hex
      have hxI : x ∉ I := fun hx ↦ hxrk (by rw [sup_eq_left.mpr (span_le.mpr (by simpa))])
      let I' : Submodule F E := I ⊔ F ∙ x
      have hI'V : I' ≤ V := sup_le hIV (span_le.mpr (Set.singleton_subset_iff.mpr hxV))
      have hdimI' : Module.finrank F I' = Module.finrank F I + 1 :=
        Submodule.finrank_sup_span_singleton hxI
      have hrkI' : M.rk I' = M.rk I + 1 := by
        rcases M.rk_sup_span_singleton_eq_or I x with h | h <;> [exact absurd h hxrk; exact h]
      have hI' : M.IsIndep I' := by rw [isIndep_def, hrkI', hdimI', hI.rk_eq_finrank]
      have hle_V := Submodule.finrank_mono hI'V
      obtain ⟨B, hI'B, hB⟩ := ih _ (by omega : Module.finrank F V - Module.finrank F I' < d)
        I' rfl hI'V hI'
      exact ⟨B, le_sup_left.trans hI'B, hB⟩

/-- Basis extension: every independent subspace `I ≤ V` extends to a basis of `V`. -/
theorem IsIndep.exists_le_isBasis {M : QMatroid F E} {I V : Submodule F E}
    (hI : M.IsIndep I) (hIV : I ≤ V) : ∃ B, I ≤ B ∧ M.IsBasis B V :=
  exists_le_isBasis_aux M V (Module.finrank F V - Module.finrank F I) I rfl hIV hI

/-- Every subspace `V` admits a basis in `M`. -/
theorem exists_isBasis (M : QMatroid F E) (V : Submodule F E) : ∃ B, M.IsBasis B V :=
  let ⟨B, _, hB⟩ := M.isIndep_bot.exists_le_isBasis (bot_le : ⊥ ≤ V); ⟨B, hB⟩

/-- A subspace `I` is a basis of `V` iff `I` is maximal among independent subspaces of `V`. -/
theorem isBasis_iff_maximal_isIndep (M : QMatroid F E) {I V : Submodule F E} :
    M.IsBasis I V ↔ Maximal (fun J ↦ J ≤ V ∧ M.IsIndep J) I := by
  refine ⟨fun ⟨hIV, hI, hrk⟩ ↦ ⟨⟨hIV, hI⟩, fun J ⟨hJV, hJ⟩ hIJ ↦ ?_⟩, fun ⟨⟨hIV, hI⟩, hmax⟩ ↦ ?_⟩
  · have hdim : Module.finrank F J ≤ Module.finrank F I := by
      rw [← hJ.rk_eq_finrank, ← hI.rk_eq_finrank, hrk]; exact M.rk_mono hJV
    exact (Submodule.eq_of_le_of_finrank_eq hIJ (le_antisymm (Submodule.finrank_mono hIJ) hdim)).ge
  · obtain ⟨B, hIB, hBV, hB, hBrk⟩ := hI.exists_le_isBasis hIV
    exact ⟨hIV, hI, (le_antisymm hIB (hmax ⟨hBV, hB⟩ hIB)) ▸ hBrk⟩

/-- Rank recovery: `M.rk V` equals the supremum of dimensions of independent subspaces of `V`. -/
theorem rk_eq_sSup_finrank_isIndep (M : QMatroid F E) (V : Submodule F E) :
    M.rk V = sSup ((fun I : Submodule F E ↦ Module.finrank F I) '' {I | I ≤ V ∧ M.IsIndep I}) := by
  obtain ⟨B, hBV, hB, hBrk⟩ := M.exists_isBasis V
  refine le_antisymm ?_ (csSup_le ⟨Module.finrank F (⊥ : Submodule F E),
      ⟨⊥, ⟨bot_le, M.isIndep_bot⟩, rfl⟩⟩ ?_)
  · rw [← hBrk, hB.rk_eq_finrank]
    refine le_csSup ⟨M.rk V, ?_⟩ ⟨B, ⟨hBV, hB⟩, rfl⟩
    rintro _ ⟨I, ⟨hIV, hI⟩, rfl⟩; dsimp only; rw [← hI.rk_eq_finrank]; exact M.rk_mono hIV
  · rintro _ ⟨I, ⟨hIV, hI⟩, rfl⟩; dsimp only; rw [← hI.rk_eq_finrank]; exact M.rk_mono hIV

/-- Two $q$-matroids on `E` with the same independent subspaces are equal. -/
theorem ext_of_isIndep_iff {M₁ M₂ : QMatroid F E} (h : ∀ I, M₁.IsIndep I ↔ M₂.IsIndep I) :
    M₁ = M₂ :=
  ext_rk fun V ↦ by rw [M₁.rk_eq_sSup_finrank_isIndep, M₂.rk_eq_sSup_finrank_isIndep]; simp_rw [h]

/-- A subspace `C` is a circuit of `M` if it is dependent and every proper subspace is
independent. -/
@[expose] def IsCircuit (M : QMatroid F E) (C : Submodule F E) : Prop :=
  M.IsDep C ∧ ∀ D < C, M.IsIndep D

/-- Unfolded characterization of `QMatroid.IsCircuit`. -/
theorem isCircuit_def (M : QMatroid F E) (C : Submodule F E) :
    M.IsCircuit C ↔ M.IsDep C ∧ ∀ D < C, M.IsIndep D := Iff.rfl

/-- A subspace `C` is a circuit iff it is inclusion-minimal among dependent subspaces. -/
theorem isCircuit_iff_minimal_isDep (M : QMatroid F E) (C : Submodule F E) :
    M.IsCircuit C ↔ Minimal M.IsDep C := by
  refine ⟨fun ⟨hC, hmin⟩ ↦ ⟨hC, fun D hD hDC ↦ ?_⟩, fun ⟨hC, hmin⟩ ↦ ⟨hC, fun D hDC ↦ ?_⟩⟩
  · by_contra hnot; exact hD (hmin D (lt_of_le_not_ge hDC hnot))
  · by_contra hD; exact hDC.not_ge (hmin hD hDC.le)

/-- The zero subspace is never a circuit. -/
@[simp] theorem not_isCircuit_bot (M : QMatroid F E) : ¬ M.IsCircuit ⊥ :=
  fun h ↦ M.not_isDep_bot h.1

private lemma exists_isCircuit_le_aux (M : QMatroid F E) :
    ∀ n (V : Submodule F E), Module.finrank F V = n → M.IsDep V → ∃ C ≤ V, M.IsCircuit C := by
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V hn hV
    by_cases hmin : ∀ D < V, M.IsIndep D
    · exact ⟨V, le_rfl, hV, hmin⟩
    · push Not at hmin; obtain ⟨D, hDV, hD⟩ := hmin
      obtain ⟨C, hCD, hC⟩ := ih _ (hn ▸ Submodule.finrank_lt_finrank_of_lt hDV) D rfl hD
      exact ⟨C, hCD.trans hDV.le, hC⟩

/-- Every dependent subspace contains at least one circuit. -/
theorem IsDep.exists_isCircuit_le {M : QMatroid F E} {V : Submodule F E} (hV : M.IsDep V) :
    ∃ C ≤ V, M.IsCircuit C := exists_isCircuit_le_aux M (Module.finrank F V) V rfl hV

/-- A subspace `V` is open in `M` if it is the join (`sSup`) of a collection of circuits. -/
@[expose] def IsOpen (M : QMatroid F E) (V : Submodule F E) : Prop :=
  ∃ S : Set (Submodule F E), (∀ C ∈ S, M.IsCircuit C) ∧ V = sSup S

/-- Unfolded characterization of `QMatroid.IsOpen`. -/
theorem isOpen_def (M : QMatroid F E) (V : Submodule F E) :
    M.IsOpen V ↔ ∃ S : Set (Submodule F E), (∀ C ∈ S, M.IsCircuit C) ∧ V = sSup S := Iff.rfl

/-- A subspace `V` is open iff it equals the join of all circuits contained in `V`. -/
theorem isOpen_iff_sSup_circuits (M : QMatroid F E) (V : Submodule F E) :
    M.IsOpen V ↔ V = sSup {C | M.IsCircuit C ∧ C ≤ V} := by
  refine ⟨?_, fun h ↦ ⟨{C | M.IsCircuit C ∧ C ≤ V}, fun _ hC ↦ hC.1, h⟩⟩
  rintro ⟨S, hS, rfl⟩
  exact le_antisymm (sSup_le fun C hCS ↦ le_sSup ⟨hS C hCS, le_sSup hCS⟩) (sSup_le fun _ h ↦ h.2)

/-- The zero subspace is open in every $q$-matroid. -/
@[simp] theorem isOpen_bot (M : QMatroid F E) : M.IsOpen ⊥ :=
  ⟨∅, fun _ h ↦ h.elim, sSup_empty.symm⟩

/-- An arbitrary join (`sSup`) of open subspaces is open. -/
theorem isOpen_sSup (M : QMatroid F E) {T : Set (Submodule F E)} (hT : ∀ V ∈ T, M.IsOpen V) :
    M.IsOpen (sSup T) := by
  rw [isOpen_iff_sSup_circuits]
  refine le_antisymm (sSup_le fun V hVT ↦ ?_) (sSup_le fun _ h ↦ h.2)
  rw [(M.isOpen_iff_sSup_circuits V).mp (hT V hVT)]
  exact sSup_le fun C ⟨hC, hCV⟩ ↦ le_sSup ⟨hC, hCV.trans (le_sSup hVT)⟩

/-- The binary join of two open subspaces is open. -/
theorem IsOpen.sup {M : QMatroid F E} {V W : Submodule F E}
    (hV : M.IsOpen V) (hW : M.IsOpen W) : M.IsOpen (V ⊔ W) := by
  rw [← sSup_pair]; exact M.isOpen_sSup fun U hU ↦ by rcases hU with rfl | rfl <;> assumption

end Spaces

/-! ### 3. Flats, Closure Operator, and Hyperplanes -/

section ClosureFlats

variable {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- A subspace `U` is a flat of `M` if adjoining any vector outside `U` strictly increases rank. -/
@[expose] def IsFlat (M : QMatroid F E) (U : Submodule F E) : Prop :=
  ∀ x : E, x ∉ U → M.rk U < M.rk (U ⊔ F ∙ x)

/-- Unfolded characterization of `QMatroid.IsFlat`. -/
theorem isFlat_def (M : QMatroid F E) (U : Submodule F E) :
    M.IsFlat U ↔ ∀ x : E, x ∉ U → M.rk U < M.rk (U ⊔ F ∙ x) := Iff.rfl

/-- A subspace `U` is a flat iff adjoining any vector outside `U` increases rank by `1`. -/
theorem isFlat_iff_rk_sup_span_singleton_eq_add_one (M : QMatroid F E) (U : Submodule F E) :
    M.IsFlat U ↔ ∀ x : E, x ∉ U → M.rk (U ⊔ F ∙ x) = M.rk U + 1 := by
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ by rw [h x hx]; exact Nat.lt_succ_self _⟩
  have hlt := h x hx
  rcases M.rk_sup_span_singleton_eq_or U x with heq | heq <;> [omega; exact heq]

/-- The ambient ground space `⊤` is always a flat. -/
@[simp] theorem isFlat_top (M : QMatroid F E) : M.IsFlat ⊤ :=
  fun _ hx ↦ absurd Submodule.mem_top hx

/-- Arbitrary intersections (`sInf`) of flats are flats. -/
theorem isFlat_sInf (M : QMatroid F E) {S : Set (Submodule F E)} (hS : ∀ U ∈ S, M.IsFlat U) :
    M.IsFlat (sInf S) := by
  intro x hx
  have hmem : ∃ U ∈ S, x ∉ U := by by_contra hall; push Not at hall; exact hx (mem_sInf.mpr hall)
  obtain ⟨U, hUS, hxU⟩ := hmem
  have hlt := hS U hUS x hxU
  have hle := M.rk_mono (le_sup_left : sInf S ≤ sInf S ⊔ F ∙ x)
  have hne : M.rk (sInf S ⊔ F ∙ x) ≠ M.rk (sInf S) := fun heq ↦ by
    have := M.rk_sup_span_singleton_of_le (sInf_le hUS) heq; omega
  omega

/-- The binary meet (intersection) of two flats is a flat. -/
theorem IsFlat.inf {M : QMatroid F E} {U V : Submodule F E}
    (hU : M.IsFlat U) (hV : M.IsFlat V) : M.IsFlat (U ⊓ V) := by
  rw [← sInf_pair]; exact M.isFlat_sInf fun W hW ↦ by rcases hW with rfl | rfl <;> assumption

/-- The closure of a subspace `V` in `M`: all `x` with `M.rk (V ⊔ F ∙ x) = M.rk V`. -/
@[expose] def closure (M : QMatroid F E) (V : Submodule F E) : Submodule F E where
  carrier := {x : E | M.rk (V ⊔ F ∙ x) = M.rk V}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    have hx' : M.rk (V ⊔ F ∙ x) = M.rk V := hx
    have hy' : M.rk (V ⊔ F ∙ y) = M.rk V := hy
    have hsub := M.rk_submodular (V ⊔ F ∙ x) (V ⊔ F ∙ y)
    rw [hx', hy'] at hsub
    have hmeet := M.rk_mono (le_inf le_sup_left le_sup_left : V ≤ (V ⊔ F ∙ x) ⊓ (V ⊔ F ∙ y))
    have hle_sum : V ⊔ F ∙ (x + y) ≤ (V ⊔ F ∙ x) ⊔ (V ⊔ F ∙ y) :=
      sup_le (le_sup_left.trans le_sup_left) (span_le.mpr (Set.singleton_subset_iff.mpr
        (add_mem (mem_sup_left (mem_sup_right (mem_span_singleton_self x)))
          (mem_sup_right (mem_sup_right (mem_span_singleton_self y))))))
    have h1 := M.rk_mono hle_sum
    have h2 := M.rk_mono (le_sup_left : V ≤ V ⊔ F ∙ (x + y))
    have hle : M.rk (V ⊔ F ∙ (x + y)) ≤ M.rk V := by omega
    exact le_antisymm hle h2
  smul_mem' c {x} hx := by
    have hx' : M.rk (V ⊔ F ∙ x) = M.rk V := hx
    have hle : V ⊔ F ∙ (c • x) ≤ V ⊔ F ∙ x := sup_le le_sup_left (span_le.mpr
      (Set.singleton_subset_iff.mpr (mem_sup_right (smul_mem _ c (mem_span_singleton_self x)))))
    have h1 := M.rk_mono hle
    have h2 := M.rk_mono (le_sup_left : V ≤ V ⊔ F ∙ (c • x))
    rw [hx'] at h1
    exact le_antisymm h1 h2

/-- Membership in `M.closure V` characterizes vectors whose adjunction preserves rank. -/
@[simp, grind =] theorem mem_closure_iff (M : QMatroid F E) (V : Submodule F E) (x : E) :
    x ∈ M.closure V ↔ M.rk (V ⊔ F ∙ x) = M.rk V := Iff.rfl

/-- Every subspace is contained in its closure. -/
theorem le_closure (M : QMatroid F E) (V : Submodule F E) : V ≤ M.closure V := fun _ hx ↦ by
  rw [mem_closure_iff, sup_eq_left.mpr (span_le.mpr (Set.singleton_subset_iff.mpr hx))]

/-- The closure operator `M.closure` is monotone. -/
theorem closure_mono (M : QMatroid F E) : Monotone M.closure :=
  fun _ _ hVW _ hx ↦ M.rk_sup_span_singleton_of_le hVW hx

/-- Taking closure preserves rank. -/
@[simp] theorem rk_closure (M : QMatroid F E) (V : Submodule F E) :
    M.rk (M.closure V) = M.rk V := by
  have h := M.rk_sup_eq_of_forall_mem (V := V) (W := M.closure V) fun _ hw ↦ hw
  rwa [sup_eq_right.mpr (M.le_closure V)] at h

/-- The closure operator is idempotent. -/
@[simp] theorem closure_idem (M : QMatroid F E) (V : Submodule F E) :
    M.closure (M.closure V) = M.closure V := by
  refine le_antisymm (fun x hx ↦ ?_) (M.le_closure _)
  rw [mem_closure_iff, M.rk_closure] at hx
  have h1 := M.rk_mono (sup_le_sup_right (M.le_closure V) (F ∙ x))
  have h2 := M.rk_mono (le_sup_left : V ≤ V ⊔ F ∙ x)
  rw [mem_closure_iff]; omega

/-- A subspace is a flat iff it equals its own closure. -/
theorem isFlat_iff_closure_eq (M : QMatroid F E) (U : Submodule F E) :
    M.IsFlat U ↔ M.closure U = U := by
  refine ⟨fun h ↦ le_antisymm (fun x hx ↦ ?_) (M.le_closure U), fun h x hx ↦ ?_⟩
  · by_contra hxU; have hlt := h x hxU; rw [mem_closure_iff] at hx; omega
  · have hxcl : x ∉ M.closure U := by rwa [h]
    rw [mem_closure_iff] at hxcl; have hlo := M.rk_mono (le_sup_left : U ≤ U ⊔ F ∙ x); omega

/-- Every closure `M.closure V` is a flat of `M`. -/
@[simp] theorem isFlat_closure (M : QMatroid F E) (V : Submodule F E) : M.IsFlat (M.closure V) :=
  (M.isFlat_iff_closure_eq _).mpr (M.closure_idem V)

/-- Adjunction property for flats: if `U` is a flat, then `M.closure V ≤ U ↔ V ≤ U`. -/
theorem closure_le_iff {M : QMatroid F E} {V U : Submodule F E} (hU : M.IsFlat U) :
    M.closure V ≤ U ↔ V ≤ U :=
  ⟨(M.le_closure V).trans,
    fun hVU ↦ (M.closure_mono hVU).trans ((M.isFlat_iff_closure_eq U).mp hU).le⟩

/-- `M.closure V ≤ M.closure W ↔ V ≤ M.closure W`. -/
theorem closure_le_closure_iff (M : QMatroid F E) (V W : Submodule F E) :
    M.closure V ≤ M.closure W ↔ V ≤ M.closure W := M.closure_le_iff (M.isFlat_closure W)

/-- The closure of `⊥` is the intersection of all flats of `M`. -/
theorem closure_bot (M : QMatroid F E) : M.closure ⊥ = sInf {U | M.IsFlat U} :=
  le_antisymm (le_sInf fun _ hU ↦ (M.closure_le_iff hU).mpr bot_le) (sInf_le (M.isFlat_closure ⊥))

/-- Membership in `M.closure ⊥` characterizes rank-`0` vectors. -/
@[grind =] theorem mem_closure_bot_iff (M : QMatroid F E) (x : E) :
    x ∈ M.closure ⊥ ↔ M.rk (F ∙ x) = 0 := by simp [mem_closure_iff]

/-- The loop space `M.closure ⊥` has rank `0`. -/
theorem rk_closure_bot (M : QMatroid F E) : M.rk (M.closure ⊥) = 0 := by simp

/-- The closure of `⊤` is `⊤`. -/
@[simp] theorem closure_top (M : QMatroid F E) : M.closure ⊤ = ⊤ := top_unique (M.le_closure ⊤)

/-- `M.closure (M.closure V ⊔ W) = M.closure (V ⊔ W)`. -/
theorem closure_sup_closure_left (M : QMatroid F E) (V W : Submodule F E) :
    M.closure (M.closure V ⊔ W) = M.closure (V ⊔ W) := by
  refine le_antisymm ?_ (M.closure_mono (sup_le_sup_right (M.le_closure V) W))
  rw [M.closure_le_closure_iff]
  exact sup_le ((M.closure_mono le_sup_left).trans le_rfl) (le_sup_right.trans (M.le_closure _))

/-- `M.closure (V ⊔ M.closure W) = M.closure (V ⊔ W)`. -/
theorem closure_sup_closure_right (M : QMatroid F E) (V W : Submodule F E) :
    M.closure (V ⊔ M.closure W) = M.closure (V ⊔ W) := by
  rw [sup_comm V (M.closure W), M.closure_sup_closure_left, sup_comm]

/-- Steinitz–Mac Lane vector closure exchange: if `y ∈ M.closure (V ⊔ F ∙ x)` and
`y ∉ M.closure V`, then `x ∈ M.closure (V ⊔ F ∙ y)`. -/
theorem closure_exchange (M : QMatroid F E) {V : Submodule F E} {x y : E}
    (hyx : y ∈ M.closure (V ⊔ F ∙ x)) (hy : y ∉ M.closure V) : x ∈ M.closure (V ⊔ F ∙ y) := by
  rw [mem_closure_iff] at hyx hy ⊢
  have hy1 : M.rk (V ⊔ F ∙ y) = M.rk V + 1 := by
    rcases M.rk_sup_span_singleton_eq_or V y with h | h <;> [exact absurd h hy; exact h]
  have hle1 := M.rk_mono (sup_le (le_sup_left.trans le_sup_left) le_sup_right :
    V ⊔ F ∙ y ≤ (V ⊔ F ∙ x) ⊔ F ∙ y)
  have hle2 := M.rk_sup_span_singleton_le V x
  have hcomm : (V ⊔ F ∙ y) ⊔ F ∙ x = (V ⊔ F ∙ x) ⊔ F ∙ y := by
    rw [sup_assoc, sup_comm (F ∙ y) (F ∙ x), ← sup_assoc]
  rw [hcomm]; omega

/-- Bundled `ClosureOperator` structure on `Submodule F E` induced by `M.closure`. -/
@[expose] def closureOperator (M : QMatroid F E) : ClosureOperator (Submodule F E) :=
  ClosureOperator.mk' M.closure M.closure_mono M.le_closure fun V ↦ (M.closure_idem V).le

/-- A subspace `H` is a hyperplane of `M` if it is a maximal proper flat of `M`. -/
@[expose] def IsHyperplane (M : QMatroid F E) (H : Submodule F E) : Prop :=
  M.IsFlat H ∧ H ≠ ⊤ ∧ ∀ U : Submodule F E, M.IsFlat U → H ≤ U → U = H ∨ U = ⊤

/-- Unfolded characterization of `QMatroid.IsHyperplane`. -/
theorem isHyperplane_def (M : QMatroid F E) (H : Submodule F E) :
    M.IsHyperplane H ↔
      M.IsFlat H ∧ H ≠ ⊤ ∧ ∀ U : Submodule F E, M.IsFlat U → H ≤ U → U = H ∨ U = ⊤ := Iff.rfl

/-- `H` is a hyperplane iff it is maximal among proper flats of `M`. -/
theorem isHyperplane_iff_maximal (M : QMatroid F E) (H : Submodule F E) :
    M.IsHyperplane H ↔ Maximal (fun U ↦ M.IsFlat U ∧ U ≠ ⊤) H := by
  refine ⟨fun ⟨hH, hne, hmax⟩ ↦ ⟨⟨hH, hne⟩, fun U ⟨hU, hUne⟩ hHU ↦ ?_⟩,
    fun ⟨⟨hH, hne⟩, hmax⟩ ↦ ⟨hH, hne, fun U hU hHU ↦ ?_⟩⟩
  · rcases hmax U hU hHU with rfl | rfl <;> [exact le_rfl; exact absurd rfl hUne]
  · by_cases htop : U = ⊤
    · exact Or.inr htop
    · exact Or.inl (le_antisymm (hmax ⟨hU, htop⟩ hHU) hHU)

/-- A subspace `H` is a hyperplane iff it is a flat with `M.rk H + 1 = M.rank`. -/
theorem isHyperplane_iff_rk_add_one_eq_rank (M : QMatroid F E) (H : Submodule F E) :
    M.IsHyperplane H ↔ M.IsFlat H ∧ M.rk H + 1 = M.rank := by
  refine ⟨fun ⟨hH, hne, hmax⟩ ↦ ⟨hH, ?_⟩, fun ⟨hH, hrk⟩ ↦ ⟨hH, ?_, fun U hU hHU ↦ ?_⟩⟩
  · obtain ⟨x, -, hxH⟩ := not_le_iff_exists_mem_notMem.mp fun htop : ⊤ ≤ H ↦ hne (top_unique htop)
    have hcl_ne : M.closure (H ⊔ F ∙ x) ≠ H := fun heq ↦
      hxH (heq ▸ M.le_closure (H ⊔ F ∙ x) (mem_sup_right (mem_span_singleton_self x)))
    have hcl_top : M.closure (H ⊔ F ∙ x) = ⊤ := by
      rcases hmax (M.closure (H ⊔ F ∙ x)) (M.isFlat_closure _)
        (le_sup_left.trans (M.le_closure _)) with h | h <;> [exact absurd h hcl_ne; exact h]
    have hrk_cl : M.rk (H ⊔ F ∙ x) = M.rank := by rw [← M.rk_closure, hcl_top, M.rk_top]
    have hrk_x := (M.isFlat_iff_rk_sup_span_singleton_eq_add_one H).mp hH x hxH
    omega
  · intro htop; subst htop; rw [M.rk_top] at hrk; omega
  · by_cases heq : U = H
    · exact Or.inl heq
    · right
      obtain ⟨x, hxU, hxH⟩ := not_le_iff_exists_mem_notMem.mp fun hUH ↦ heq (le_antisymm hUH hHU)
      have hrk_x := (M.isFlat_iff_rk_sup_span_singleton_eq_add_one H).mp hH x hxH
      have h1 := M.rk_mono (sup_le hHU (span_le.mpr (Set.singleton_subset_iff.mpr hxU)))
      have h2 := M.rk_le_rank U
      refine eq_top_iff.mpr fun y _ ↦ ?_
      have hy : y ∈ M.closure U := by
        rw [mem_closure_iff]
        have hlo := M.rk_mono (le_sup_left : U ≤ U ⊔ F ∙ y)
        have hhi := M.rk_le_rank (U ⊔ F ∙ y)
        omega
      rwa [(M.isFlat_iff_closure_eq U).mp hU] at hy

private lemma exists_hyperplane_ge_notMem_aux (M : QMatroid F E) :
    ∀ d (H : Submodule F E) {x : E}, M.rank - M.rk H = d → M.IsFlat H → x ∉ H →
      ∃ G, M.IsHyperplane G ∧ H ≤ G ∧ x ∉ G := by
  intro d; induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro H x hd hH hxH
    have hrk_x := (M.isFlat_iff_rk_sup_span_singleton_eq_add_one H).mp hH x hxH
    have hrk_le := M.rk_le_rank (H ⊔ F ∙ x)
    by_cases htop : M.rk H + 1 = M.rank
    · exact ⟨H, (M.isHyperplane_iff_rk_add_one_eq_rank H).mpr ⟨hH, htop⟩, le_rfl, hxH⟩
    · have hex : ∃ y : E, M.rk ((H ⊔ F ∙ x) ⊔ F ∙ y) ≠ M.rk (H ⊔ F ∙ x) := by
        by_contra hnone; push Not at hnone
        have hsup := M.rk_sup_eq_of_forall_mem (V := H ⊔ F ∙ x) (W := ⊤) fun y _ ↦ hnone y
        rw [sup_top_eq, M.rk_top] at hsup; omega
      obtain ⟨y, hy⟩ := hex
      have hrk_xy : M.rk ((H ⊔ F ∙ x) ⊔ F ∙ y) = M.rk H + 2 := by
        rcases M.rk_sup_span_singleton_eq_or (H ⊔ F ∙ x) y with h | h <;>
          [exact absurd h hy; omega]
      have hcomm : (H ⊔ F ∙ y) ⊔ F ∙ x = (H ⊔ F ∙ x) ⊔ F ∙ y := by
        rw [sup_assoc, sup_comm (F ∙ y) (F ∙ x), ← sup_assoc]
      have hrk_y : M.rk (H ⊔ F ∙ y) = M.rk H + 1 := by
        rcases M.rk_sup_span_singleton_eq_or H y with h | h
        · have hle := M.rk_sup_span_singleton_le (H ⊔ F ∙ y) x
          rw [hcomm, h, hrk_xy] at hle; omega
        · exact h
      let H' := M.closure (H ⊔ F ∙ y)
      have hxH' : x ∉ H' := fun hxmem ↦ by
        rw [mem_closure_iff, hcomm, hrk_y, hrk_xy] at hxmem; omega
      have hrk_H' : M.rk H' = M.rk H + 1 := by rw [M.rk_closure, hrk_y]
      obtain ⟨G, hG, hH'G, hxG⟩ :=
        ih _ (by omega : M.rank - M.rk H' < d) H' rfl (M.isFlat_closure _) hxH'
      exact ⟨G, hG, (le_sup_left.trans (M.le_closure _)).trans hH'G, hxG⟩

/-- Every flat of `M` is the intersection of all hyperplanes containing it. -/
theorem isFlat_eq_sInf_isHyperplane {M : QMatroid F E} {U : Submodule F E} (hU : M.IsFlat U) :
    U = sInf {H | M.IsHyperplane H ∧ U ≤ H} := by
  refine le_antisymm (le_sInf fun _ h ↦ h.2) fun x hx ↦ ?_
  by_contra hxU
  obtain ⟨H, hH, hUH, hxH⟩ :=
    exists_hyperplane_ge_notMem_aux M (M.rank - M.rk U) U rfl hU hxU
  have hle : sInf {H | M.IsHyperplane H ∧ U ≤ H} ≤ H :=
    sInf_le (⟨hH, hUH⟩ : M.IsHyperplane H ∧ U ≤ H)
  exact hxH (hle hx)

end ClosureFlats

/-! ### 4. Bundled Flats `QMatroid.Flat` -/

/-- A bundled flat of a $q$-matroid `M`: a subspace `carrier` satisfying `M.IsFlat carrier`. -/
structure Flat {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] (M : QMatroid F E) where
  /-- The underlying `F`-subspace of `E`. -/
  carrier : Submodule F E
  /-- Proof that `carrier` is a flat of `M`. -/
  isFlat : M.IsFlat carrier

namespace Flat

variable {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]
  {M : QMatroid F E}

/-- `SetLike` instance on `M.Flat`. -/
instance instSetLike : SetLike M.Flat E where
  coe U := U.carrier
  coe_injective U₁ U₂ h := by cases U₁; cases U₂; congr; exact SetLike.coe_injective h

/-- Partial order on `M.Flat` induced by vector inclusion. -/
instance instPartialOrder : PartialOrder M.Flat := .ofSetLike M.Flat

/-- Extensionality for bundled flats of `M`. -/
@[ext] theorem ext {U₁ U₂ : M.Flat} (h : ∀ x, x ∈ U₁ ↔ x ∈ U₂) : U₁ = U₂ := SetLike.ext h

/-- Injectivity of `Flat.carrier : M.Flat → Submodule F E`. -/
theorem carrier_injective : Function.Injective (Flat.carrier : M.Flat → Submodule F E) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl

/-- Membership in `U.carrier` agrees with `SetLike` membership in `U`. -/
@[simp, grind =] theorem mem_carrier {U : M.Flat} {x : E} : x ∈ U.carrier ↔ x ∈ U := Iff.rfl

/-- Membership in `⟨U, hU⟩ : M.Flat` reduces to membership in `U`. -/
@[simp, grind =] theorem mem_mk {U : Submodule F E} {hU : M.IsFlat U} {x : E} :
    x ∈ (⟨U, hU⟩ : M.Flat) ↔ x ∈ U := Iff.rfl

/-- The bundled flat `M.closure V` generated by a subspace `V`. -/
@[expose] def ofClosure (M : QMatroid F E) (V : Submodule F E) : M.Flat :=
  ⟨M.closure V, M.isFlat_closure V⟩

/-- Unfolded definition of `QMatroid.Flat.ofClosure`. -/
theorem ofClosure_def (M : QMatroid F E) (V : Submodule F E) :
    ofClosure M V = ⟨M.closure V, M.isFlat_closure V⟩ := rfl

/-- The underlying submodule of `ofClosure M V` is `M.closure V`. -/
@[simp] theorem ofClosure_carrier (M : QMatroid F E) (V : Submodule F E) :
    (ofClosure M V).carrier = M.closure V := rfl

/-- Universal property of `ofClosure M V`: `ofClosure M V ≤ U ↔ V ≤ U.carrier`. -/
@[simp] theorem ofClosure_le_iff {V : Submodule F E} {U : M.Flat} :
    ofClosure M V ≤ U ↔ V ≤ U.carrier := M.closure_le_iff U.isFlat

/-- Complete lattice instance on `M.Flat`. -/
instance instCompleteLattice : CompleteLattice M.Flat where
  sup U₁ U₂ := ofClosure M (U₁.carrier ⊔ U₂.carrier)
  le_sup_left _ _ := le_sup_left.trans (M.le_closure _)
  le_sup_right _ _ := le_sup_right.trans (M.le_closure _)
  sup_le _ _ _ h₁ h₂ := ofClosure_le_iff.mpr (sup_le h₁ h₂)
  inf U₁ U₂ := ⟨U₁.carrier ⊓ U₂.carrier, U₁.isFlat.inf U₂.isFlat⟩
  inf_le_left U₁ U₂ := show U₁.carrier ⊓ U₂.carrier ≤ U₁.carrier from inf_le_left
  inf_le_right U₁ U₂ := show U₁.carrier ⊓ U₂.carrier ≤ U₂.carrier from inf_le_right
  le_inf W U₁ U₂ h₁ h₂ := show W.carrier ≤ U₁.carrier ⊓ U₂.carrier from le_inf h₁ h₂
  sSup S := ofClosure M (sSup (Flat.carrier '' S))
  isLUB_sSup S :=
    ⟨fun _ hU ↦ (le_sSup (Set.mem_image_of_mem Flat.carrier hU)).trans (M.le_closure _),
      fun W hW ↦ ofClosure_le_iff.mpr
        (show sSup (Flat.carrier '' S) ≤ W.carrier from
          sSup_le fun _ ⟨_, hU, heq⟩ ↦ heq ▸ hW hU)⟩
  sInf S := ⟨sInf (Flat.carrier '' S), M.isFlat_sInf fun _ ⟨U, _, heq⟩ ↦ heq ▸ U.isFlat⟩
  isGLB_sInf S :=
    ⟨fun _ hU ↦ sInf_le (Set.mem_image_of_mem Flat.carrier hU),
      fun W hW ↦ show W.carrier ≤ sInf (Flat.carrier '' S) from
        le_sInf fun _ ⟨_, hU, heq⟩ ↦ heq ▸ hW hU⟩
  top := ⟨⊤, M.isFlat_top⟩
  le_top U := show U.carrier ≤ ⊤ from le_top
  bot := ofClosure M ⊥
  bot_le _ := ofClosure_le_iff.mpr bot_le

/-- Inhabited instance on `M.Flat` with default element `⊥`. -/
instance instInhabited : Inhabited M.Flat := ⟨⊥⟩

/-- The underlying submodule of `⊥ : M.Flat` is `M.closure ⊥`. -/
@[simp] theorem carrier_bot : (⊥ : M.Flat).carrier = M.closure ⊥ := rfl

/-- The underlying submodule of `⊤ : M.Flat` is `⊤`. -/
@[simp] theorem carrier_top : (⊤ : M.Flat).carrier = ⊤ := rfl

/-- The underlying submodule of `U₁ ⊓ U₂` is `U₁.carrier ⊓ U₂.carrier`. -/
@[simp] theorem carrier_inf (U₁ U₂ : M.Flat) : (U₁ ⊓ U₂).carrier = U₁.carrier ⊓ U₂.carrier := rfl

/-- The underlying submodule of `U₁ ⊔ U₂` is `M.closure (U₁.carrier ⊔ U₂.carrier)`. -/
@[simp] theorem carrier_sup (U₁ U₂ : M.Flat) :
    (U₁ ⊔ U₂).carrier = M.closure (U₁.carrier ⊔ U₂.carrier) := rfl

/-- The underlying submodule of `sInf S` is `sInf (Flat.carrier '' S)`. -/
@[simp] theorem carrier_sInf (S : Set M.Flat) : (sInf S).carrier = sInf (Flat.carrier '' S) := rfl

/-- The underlying submodule of `sSup S` is `M.closure (sSup (Flat.carrier '' S))`. -/
@[simp] theorem carrier_sSup (S : Set M.Flat) :
    (sSup S).carrier = M.closure (sSup (Flat.carrier '' S)) := rfl

/-- Every vector in `E` belongs to `⊤ : M.Flat`. -/
@[simp] theorem mem_top (x : E) : x ∈ (⊤ : M.Flat) := by
  change x ∈ (⊤ : M.Flat).carrier; rw [carrier_top]; exact Submodule.mem_top

/-- Membership in `U₁ ⊓ U₂` reduces to membership in both `U₁` and `U₂`. -/
@[simp] theorem mem_inf {U₁ U₂ : M.Flat} {x : E} : x ∈ U₁ ⊓ U₂ ↔ x ∈ U₁ ∧ x ∈ U₂ := Iff.rfl

/-- `ofClosure M ⊥ = ⊥` in `M.Flat`. -/
@[simp] theorem ofClosure_bot (M : QMatroid F E) : ofClosure M ⊥ = ⊥ := rfl

/-- `ofClosure M ⊤ = ⊤` in `M.Flat`. -/
@[simp] theorem ofClosure_top (M : QMatroid F E) : ofClosure M ⊤ = ⊤ :=
  carrier_injective (by simp [M.closure_top])

/-- `ofClosure M (V ⊔ W) = ofClosure M V ⊔ ofClosure M W` in `M.Flat`. -/
@[simp] theorem ofClosure_sup (M : QMatroid F E) (V W : Submodule F E) :
    ofClosure M (V ⊔ W) = ofClosure M V ⊔ ofClosure M W :=
  carrier_injective (by
    rw [ofClosure_carrier, carrier_sup, ofClosure_carrier, ofClosure_carrier,
      M.closure_sup_closure_left, M.closure_sup_closure_right])

end Flat

/-! ### 5. Uniform, Trivial, and Free Q-Matroids -/

section Uniform

variable (F E : Type*) [DivisionRing F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- The uniform $q$-matroid of rank parameter `k` on `E`, with rank `min k (finrank F V)`. -/
@[expose] noncomputable def uniform (k : ℕ) : QMatroid F E where
  rk V := min k (Module.finrank F V)
  rk_le_finrank _ := min_le_right _ _
  rk_mono _ _ h := min_le_min le_rfl (Submodule.finrank_mono h)
  rk_submodular V W := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq V W
    have h1 := Submodule.finrank_mono (inf_le_left : V ⊓ W ≤ V)
    have h2 := Submodule.finrank_mono (inf_le_right : V ⊓ W ≤ W)
    have h3 := Submodule.finrank_mono (le_sup_left : V ≤ V ⊔ W)
    have h4 := Submodule.finrank_mono (le_sup_right : W ≤ V ⊔ W)
    omega

/-- The trivial (rank-`0`) $q$-matroid on `E`. -/
@[expose] noncomputable def trivial : QMatroid F E := uniform F E 0

/-- The free $q$-matroid on `E`, where every subspace is independent. -/
@[expose] noncomputable def free : QMatroid F E := uniform F E (Module.finrank F E)

variable {F E}

/-- Unfolded definition of `QMatroid.uniform`. -/
theorem uniform_def (k : ℕ) (V : Submodule F E) :
    (uniform F E k).rk V = min k (Module.finrank F V) := rfl

/-- Evaluation of the rank function of `uniform F E k`. -/
@[simp] theorem uniform_rk_apply (k : ℕ) (V : Submodule F E) :
    (uniform F E k).rk V = min k (Module.finrank F V) := rfl

/-- Ambient rank of `uniform F E k` equals `min k (Module.finrank F E)`. -/
@[simp] theorem uniform_rank (k : ℕ) : (uniform F E k).rank = min k (Module.finrank F E) := by
  simp [rank_def]

/-- Unfolded definition of `QMatroid.trivial`. -/
theorem trivial_def : trivial F E = uniform F E 0 := rfl

/-- Every subspace has rank `0` in `trivial F E`. -/
@[simp] theorem trivial_rk_apply (V : Submodule F E) : (trivial F E).rk V = 0 := by simp [trivial]

/-- The ambient rank of `trivial F E` is `0`. -/
@[simp] theorem trivial_rank : (trivial F E).rank = 0 := by simp [trivial]

/-- Unfolded definition of `QMatroid.free`. -/
theorem free_def : free F E = uniform F E (Module.finrank F E) := rfl

/-- Every subspace has rank equal to its dimension in `free F E`. -/
@[simp] theorem free_rk_apply (V : Submodule F E) : (free F E).rk V = Module.finrank F V := by
  simp [free, Submodule.finrank_le]

/-- The ambient rank of `free F E` equals `Module.finrank F E`. -/
@[simp] theorem free_rank : (free F E).rank = Module.finrank F E := by simp [free]

/-- Independent subspaces of `uniform F E k` are those of dimension at most `k`. -/
theorem uniform_isIndep_iff (k : ℕ) (I : Submodule F E) :
    (uniform F E k).IsIndep I ↔ Module.finrank F I ≤ k := by
  rw [isIndep_def, uniform_rk_apply]; omega

/-- Only `⊥` is independent in `trivial F E`. -/
theorem trivial_isIndep_iff (I : Submodule F E) : (trivial F E).IsIndep I ↔ I = ⊥ := by
  rw [trivial, uniform_isIndep_iff, Nat.le_zero, finrank_eq_zero]

/-- Every subspace is independent in `free F E`. -/
@[simp] theorem free_isIndep (I : Submodule F E) : (free F E).IsIndep I := by
  rw [free, uniform_isIndep_iff]; exact Submodule.finrank_le I

/-- Circuits of `uniform F E k` are the `(k + 1)`-dimensional subspaces. -/
theorem uniform_isCircuit_iff (k : ℕ) (C : Submodule F E) :
    (uniform F E k).IsCircuit C ↔ Module.finrank F C = k + 1 := by
  rw [isCircuit_def, isDep_def, uniform_isIndep_iff]
  refine ⟨fun ⟨hdep, hmin⟩ ↦ ?_, fun hdim ↦ ⟨by omega, fun D hDC ↦ ?_⟩⟩
  · have hge : k + 1 ≤ Module.finrank F C := by omega
    by_contra hne
    obtain ⟨D, hDC, hdimD⟩ := Submodule.exists_le_and_finrank_eq C hge
    have hDlt : D < C := lt_of_le_of_ne hDC fun heq ↦ by subst heq; omega
    have hDindep := (uniform_isIndep_iff k D).mp (hmin D hDlt); omega
  · rw [uniform_isIndep_iff]; have := Submodule.finrank_lt_finrank_of_lt hDC; omega

/-- Circuits of `trivial F E` are the `1`-dimensional subspaces. -/
theorem trivial_isCircuit_iff (C : Submodule F E) :
    (trivial F E).IsCircuit C ↔ Module.finrank F C = 1 := by rw [trivial, uniform_isCircuit_iff]

/-- The free $q$-matroid has no circuits. -/
@[simp] theorem free_not_isCircuit (C : Submodule F E) : ¬ (free F E).IsCircuit C := by
  rw [free, uniform_isCircuit_iff]; have := Submodule.finrank_le C; omega

/-- Open subspaces of `uniform F E k` are `⊥` and subspaces of dimension at least `k + 1`. -/
theorem uniform_isOpen_iff (k : ℕ) (V : Submodule F E) :
    (uniform F E k).IsOpen V ↔ V = ⊥ ∨ k + 1 ≤ Module.finrank F V := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_cases hbot : V = ⊥
    · exact Or.inl hbot
    · right; rcases h with ⟨S, hS, rfl⟩
      have hne : S.Nonempty := Set.ne_empty_iff_nonempty.mp fun h0 ↦ hbot (h0 ▸ sSup_empty)
      obtain ⟨C, hCS⟩ := hne
      exact (uniform_isCircuit_iff k C).mp (hS C hCS) ▸ Submodule.finrank_mono (le_sSup hCS)
  · rcases h with rfl | hk
    · exact isOpen_bot _
    · rw [isOpen_iff_sSup_circuits]
      refine le_antisymm (fun x hxV ↦ ?_) (sSup_le fun _ hC ↦ hC.2)
      by_cases hx0 : x = 0
      · subst hx0; exact Submodule.zero_mem _
      · obtain ⟨W, hWV, hinf, hsup⟩ :=
          exists_isCompl_within (span_le.mpr (Set.singleton_subset_iff.mpr hxV))
        have hdim_sup := Submodule.finrank_sup_add_finrank_inf_eq (F ∙ x) W
        rw [hsup, hinf, finrank_bot, add_zero, finrank_span_singleton hx0] at hdim_sup
        obtain ⟨W₀, hW₀W, hdimW₀⟩ :=
          Submodule.exists_le_and_finrank_eq W (by omega : k ≤ Module.finrank F W)
        let C : Submodule F E := (F ∙ x) ⊔ W₀
        have hCV : C ≤ V := sup_le (span_le.mpr (Set.singleton_subset_iff.mpr hxV)) (hW₀W.trans hWV)
        have hCinf : (F ∙ x) ⊓ W₀ = ⊥ :=
          eq_bot_iff.mpr fun _ hz ↦ hinf ▸ (⟨hz.1, hW₀W hz.2⟩ : _ ∈ (F ∙ x) ⊓ W)
        have hdimC : Module.finrank F C = k + 1 := by
          have hd := Submodule.finrank_sup_add_finrank_inf_eq (F ∙ x) W₀
          change Module.finrank F ↥((F ∙ x) ⊔ W₀) + Module.finrank F ↥((F ∙ x) ⊓ W₀) = _ at hd
          rw [hCinf, finrank_bot, add_zero, finrank_span_singleton hx0, hdimW₀] at hd
          change Module.finrank F ↥((F ∙ x) ⊔ W₀) = k + 1
          omega
        have hmem : C ≤ sSup {C | (uniform F E k).IsCircuit C ∧ C ≤ V} :=
          le_sSup (⟨(uniform_isCircuit_iff k C).mpr hdimC, hCV⟩ :
            C ∈ {C | (uniform F E k).IsCircuit C ∧ C ≤ V})
        exact hmem (mem_sup_left (mem_span_singleton_self x))

/-- Every subspace is open in `trivial F E`. -/
@[simp] theorem trivial_isOpen (V : Submodule F E) : (trivial F E).IsOpen V := by
  rw [trivial, uniform_isOpen_iff]
  by_cases hV : V = ⊥
  · exact Or.inl hV
  · right; have hpos := Nat.pos_of_ne_zero fun h0 ↦ hV (finrank_eq_zero.mp h0); omega

/-- Only `⊥` is open in `free F E`. -/
theorem free_isOpen_iff (V : Submodule F E) : (free F E).IsOpen V ↔ V = ⊥ := by
  rw [free, uniform_isOpen_iff]; have := Submodule.finrank_le V
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl h⟩
  cases h with
  | inl h => exact h
  | inr h => omega

/-- Flats of `uniform F E k` are `⊤` and subspaces of dimension strictly less than `k`. -/
theorem uniform_isFlat_iff (k : ℕ) (U : Submodule F E) :
    (uniform F E k).IsFlat U ↔ U = ⊤ ∨ Module.finrank F U < k := by
  rw [isFlat_def]
  refine ⟨fun h ↦ ?_, fun h x hxU ↦ ?_⟩
  · by_cases htop : U = ⊤
    · exact Or.inl htop
    · right
      obtain ⟨x, -, hxU⟩ :=
        not_le_iff_exists_mem_notMem.mp fun hle : ⊤ ≤ U ↦ htop (top_unique hle)
      have hlt := h x hxU
      rw [uniform_rk_apply, uniform_rk_apply, Submodule.finrank_sup_span_singleton hxU] at hlt
      omega
  · rcases h with rfl | hk
    · exact absurd Submodule.mem_top hxU
    · rw [uniform_rk_apply, uniform_rk_apply, Submodule.finrank_sup_span_singleton hxU]; omega

/-- Only `⊤` is a flat in `trivial F E`. -/
theorem trivial_isFlat_iff (U : Submodule F E) : (trivial F E).IsFlat U ↔ U = ⊤ := by
  simp [trivial, uniform_isFlat_iff]

/-- Every subspace is a flat in `free F E`. -/
@[simp] theorem free_isFlat (U : Submodule F E) : (free F E).IsFlat U := by
  rw [free, uniform_isFlat_iff]
  by_cases htop : U = ⊤
  · exact Or.inl htop
  · right; rw [← finrank_top F E]
    exact Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr htop)

end Uniform

/-! ### 6. Restriction and Contraction Minors -/

section Minors

variable {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- Restriction `M.restrict X` of a $q$-matroid `M` to a subspace `X`. -/
@[expose] def restrict (M : QMatroid F E) (X : Submodule F E) : QMatroid F X where
  rk V := M.rk (V.map X.subtype)
  rk_le_finrank V := by
    have h := M.rk_le_finrank (V.map X.subtype)
    rwa [← (Submodule.equivMapOfInjective X.subtype X.injective_subtype V).finrank_eq] at h
  rk_mono _ _ h := M.rk_mono (Submodule.map_mono h)
  rk_submodular V W := by
    rw [Submodule.map_sup, Submodule.map_inf _ X.injective_subtype]; exact M.rk_submodular _ _

/-- Unfolded definition of `QMatroid.restrict`. -/
theorem restrict_def (M : QMatroid F E) (X : Submodule F E) (V : Submodule F X) :
    (M.restrict X).rk V = M.rk (V.map X.subtype) := rfl

/-- Rank evaluation on `M.restrict X`. -/
@[simp, grind =] theorem restrict_rk_apply (M : QMatroid F E) (X : Submodule F E)
    (V : Submodule F X) : (M.restrict X).rk V = M.rk (V.map X.subtype) := rfl

/-- The ambient rank of `M.restrict X` equals `M.rk X`. -/
@[simp] theorem restrict_rank (M : QMatroid F E) (X : Submodule F E) :
    (M.restrict X).rank = M.rk X := by
  rw [rank_def, restrict_rk_apply, Submodule.map_top, Submodule.range_subtype]

/-- Independence in `M.restrict X` agrees with independence of the embedded subspace in `E`. -/
@[simp, grind =] theorem restrict_isIndep_iff (M : QMatroid F E) (X : Submodule F E)
    (I : Submodule F X) : (M.restrict X).IsIndep I ↔ M.IsIndep (I.map X.subtype) := by
  rw [isIndep_def, isIndep_def, restrict_rk_apply,
    (Submodule.equivMapOfInjective X.subtype X.injective_subtype I).finrank_eq]

/-- Closure in `M.restrict X` is the preimage along `X.subtype` of the ambient closure. -/
theorem restrict_closure (M : QMatroid F E) (X : Submodule F E) (V : Submodule F X) :
    (M.restrict X).closure V = (M.closure (V.map X.subtype)).comap X.subtype := by
  ext ⟨x, hxX⟩
  simp only [mem_closure_iff, restrict_rk_apply, Submodule.mem_comap, Submodule.coe_subtype,
    Submodule.map_sup, Submodule.map_span, Set.image_singleton]

/-- A subspace `U ≤ X` is a flat of `M.restrict X` iff `M.closure (U.map X.subtype) ⊓ X` equals
`U.map X.subtype`. -/
theorem restrict_isFlat_iff (M : QMatroid F E) (X : Submodule F E) (U : Submodule F X) :
    (M.restrict X).IsFlat U ↔ M.closure (U.map X.subtype) ⊓ X = U.map X.subtype := by
  rw [isFlat_iff_closure_eq, restrict_closure]
  refine ⟨fun h ↦ ?_, fun h ↦ Submodule.map_injective_of_injective X.injective_subtype ?_⟩
  · have hmap := congrArg (Submodule.map X.subtype) h
    rwa [Submodule.map_comap_subtype, inf_comm] at hmap
  · rwa [Submodule.map_comap_subtype, inf_comm]

/-- A subspace `U ≤ X` is a flat of `M.restrict X` iff it is `G ⊓ X` for some flat `G` of `M`. -/
theorem restrict_isFlat_iff_exists (M : QMatroid F E) (X : Submodule F E) (U : Submodule F X) :
    (M.restrict X).IsFlat U ↔ ∃ G : Submodule F E, M.IsFlat G ∧ U.map X.subtype = G ⊓ X := by
  rw [restrict_isFlat_iff]
  refine ⟨fun h ↦ ⟨M.closure (U.map X.subtype), M.isFlat_closure _, h.symm⟩, ?_⟩
  rintro ⟨G, hG, hEq⟩
  exact le_antisymm (inf_le_inf_right X ((M.closure_le_iff hG).mpr (hEq ▸ inf_le_left)) |>.trans
    (hEq ▸ le_rfl)) (le_inf (M.le_closure _) (Submodule.map_subtype_le X U))

/-- Circuits of `M.restrict X` are precisely the circuits of `M` lying inside `X`. -/
@[simp] theorem restrict_isCircuit_iff (M : QMatroid F E) (X : Submodule F E)
    (C : Submodule F X) : (M.restrict X).IsCircuit C ↔ M.IsCircuit (C.map X.subtype) := by
  rw [isCircuit_def, isCircuit_def, isDep_def, isDep_def, restrict_isIndep_iff]
  refine and_congr_right fun _ ↦ ⟨fun h D' hD' ↦ ?_, fun h D hDC ↦ ?_⟩
  · let D : Submodule F X := D'.comap X.subtype
    have hmap : D.map X.subtype = D' := by
      rw [Submodule.map_comap_subtype,
        inf_eq_right.mpr (hD'.le.trans (Submodule.map_subtype_le X C))]
    have hDC : D < C := by
      rw [← Submodule.map_lt_map_iff_of_injective X.injective_subtype, hmap]; exact hD'
    exact hmap ▸ (M.restrict_isIndep_iff X D).mp (h D hDC)
  · exact (M.restrict_isIndep_iff X D).mpr
      (h (D.map X.subtype) ((Submodule.map_lt_map_iff_of_injective X.injective_subtype).mpr hDC))

omit [FiniteDimensional F E] in
private lemma le_comap_mkQ (X : Submodule F E) (U : Submodule F (E ⧸ X)) : X ≤ U.comap X.mkQ :=
  fun x hx ↦ by
    have hker : X ≤ LinearMap.ker X.mkQ := by rw [Submodule.ker_mkQ]
    have h0 : X.mkQ x = 0 := LinearMap.mem_ker.mp (hker hx)
    rw [Submodule.mem_comap, h0]; exact U.zero_mem

/-- Rank guard for quotient contraction: `M.rk X ≤ M.rk (U.comap X.mkQ)`. -/
theorem rk_le_rk_comap_mkQ (M : QMatroid F E) (X : Submodule F E) (U : Submodule F (E ⧸ X)) :
    M.rk X ≤ M.rk (U.comap X.mkQ) := M.rk_mono (le_comap_mkQ X U)

omit [FiniteDimensional F E] in
private lemma comap_mkQ_sup (X : Submodule F E) (U V : Submodule F (E ⧸ X)) :
    (U ⊔ V).comap X.mkQ = U.comap X.mkQ ⊔ V.comap X.mkQ := by
  refine le_antisymm (fun x hx ↦ ?_) (sup_le (comap_mono le_sup_left) (comap_mono le_sup_right))
  rw [Submodule.mem_comap, Submodule.mem_sup] at hx
  obtain ⟨u, hu, v, hv, hsum⟩ := hx
  obtain ⟨y, rfl⟩ := X.mkQ_surjective u
  have hxy : X.mkQ (x - y) ∈ V := by rw [map_sub, ← hsum, add_sub_cancel_left]; exact hv
  rw [← add_sub_cancel y x]
  exact Submodule.add_mem_sup hu hxy

private lemma finrank_comap_mkQ (X : Submodule F E) (U : Submodule F (E ⧸ X)) :
    Module.finrank F (U.comap X.mkQ) = Module.finrank F U + Module.finrank F X := by
  let f : U.comap X.mkQ →ₗ[F] U :=
    LinearMap.codRestrict U (X.mkQ.comp (U.comap X.mkQ).subtype) fun x ↦ x.property
  have hrange : LinearMap.range f = ⊤ := eq_top_iff.mpr fun ⟨q, hq⟩ _ ↦ by
    obtain ⟨x, rfl⟩ := X.mkQ_surjective q; exact ⟨⟨x, hq⟩, rfl⟩
  have hker : (LinearMap.ker f).map (U.comap X.mkQ).subtype = X := by
    have hker_eq : LinearMap.ker X.mkQ = X := Submodule.ker_mkQ X
    ext x
    constructor
    · rintro ⟨⟨y, _⟩, hy, rfl⟩
      have hy0 : X.mkQ y = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hy)
      change y ∈ X; rw [← hker_eq]; exact hy0
    · intro hx
      refine ⟨⟨x, le_comap_mkQ X U hx⟩, ?_, rfl⟩
      rw [← hker_eq] at hx
      exact LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp hx))
  have hker_dim : Module.finrank F (LinearMap.ker f) = Module.finrank F X :=
    (Submodule.equivMapOfInjective _ (U.comap X.mkQ).injective_subtype _).finrank_eq.trans
      (congrArg (fun S : Submodule F E ↦ Module.finrank F S) hker)
  have hdim := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, finrank_top, hker_dim] at hdim; exact hdim.symm

/-- Contraction `M.contract X` of a subspace `X` from a $q$-matroid `M` on `E ⧸ X`. -/
@[expose] def contract (M : QMatroid F E) (X : Submodule F E) : QMatroid F (E ⧸ X) where
  rk U := M.rk (U.comap X.mkQ) - M.rk X
  rk_le_finrank U := by
    have hnull := M.rk_sub_le_rk_sup_add_finrank (le_comap_mkQ X U)
    rw [finrank_comap_mkQ] at hnull; omega
  rk_mono _ _ h := Nat.sub_le_sub_right (M.rk_mono (Submodule.comap_mono h)) _
  rk_submodular U V := by
    rw [comap_mkQ_sup, Submodule.comap_inf]
    have hsub := M.rk_submodular (U.comap X.mkQ) (V.comap X.mkQ)
    have h1 := M.rk_le_rk_comap_mkQ X U; have h2 := M.rk_le_rk_comap_mkQ X V
    have h3 : M.rk X ≤ M.rk (U.comap X.mkQ ⊔ V.comap X.mkQ) :=
      M.rk_mono ((le_comap_mkQ X U).trans le_sup_left)
    have h4 : M.rk X ≤ M.rk (U.comap X.mkQ ⊓ V.comap X.mkQ) := by
      rw [← Submodule.comap_inf]; exact M.rk_le_rk_comap_mkQ X (U ⊓ V)
    omega

/-- Unfolded definition of `QMatroid.contract`. -/
theorem contract_def (M : QMatroid F E) (X : Submodule F E) (U : Submodule F (E ⧸ X)) :
    (M.contract X).rk U = M.rk (U.comap X.mkQ) - M.rk X := rfl

/-- Rank evaluation on `M.contract X`. -/
@[simp, grind =] theorem contract_rk_apply (M : QMatroid F E) (X : Submodule F E)
    (U : Submodule F (E ⧸ X)) : (M.contract X).rk U = M.rk (U.comap X.mkQ) - M.rk X := rfl

/-- Truncation-free contraction rank: `(M.contract X).rk U + M.rk X = M.rk (U.comap X.mkQ)`. -/
theorem contract_rk_add_rk (M : QMatroid F E) (X : Submodule F E) (U : Submodule F (E ⧸ X)) :
    (M.contract X).rk U + M.rk X = M.rk (U.comap X.mkQ) :=
  Nat.sub_add_cancel (M.rk_le_rk_comap_mkQ X U)

/-- Contraction rank on the quotient image `V.map X.mkQ`:
`(M.contract X).rk (V.map X.mkQ) + M.rk X = M.rk (V ⊔ X)`. -/
theorem contract_rk_map_mkQ (M : QMatroid F E) (X V : Submodule F E) :
    (M.contract X).rk (V.map X.mkQ) + M.rk X = M.rk (V ⊔ X) := by
  rw [M.contract_rk_add_rk X (V.map X.mkQ), Submodule.comap_map_eq, Submodule.ker_mkQ]

/-- Ambient rank identity for contraction: `(M.contract X).rank + M.rk X = M.rank`. -/
@[simp] theorem contract_rank_add_rk (M : QMatroid F E) (X : Submodule F E) :
    (M.contract X).rank + M.rk X = M.rank := by
  rw [rank_def, M.contract_rk_add_rk X ⊤, Submodule.comap_top, M.rk_top]

/-- Ambient rank formula for contraction: `(M.contract X).rank = M.rank - M.rk X`. -/
theorem contract_rank (M : QMatroid F E) (X : Submodule F E) :
    (M.contract X).rank = M.rank - M.rk X := by have := M.contract_rank_add_rk X; omega

end Minors

/-! ### 7. Pullback, Pushforward, Linear Equivalence, and Lattice Equivalence -/

section Equivalences

variable {F E E' E₁ E₂ E₃ : Type*} [DivisionRing F]
  [AddCommGroup E] [Module F E] [FiniteDimensional F E]
  [AddCommGroup E'] [Module F E'] [FiniteDimensional F E']
  [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
  [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]
  [AddCommGroup E₃] [Module F E₃] [FiniteDimensional F E₃]

omit [FiniteDimensional F E₁] [FiniteDimensional F E₂] in
private lemma map_symm_map (e : E₁ ≃ₗ[F] E₂) (V : Submodule F E₁) :
    (V.map e.toLinearMap).map e.symm.toLinearMap = V := by
  rw [← Submodule.map_comp]; ext x; simp

omit [FiniteDimensional F E₁] [FiniteDimensional F E₂] in
private lemma map_map_symm (e : E₁ ≃ₗ[F] E₂) (W : Submodule F E₂) :
    (W.map e.symm.toLinearMap).map e.toLinearMap = W := by
  rw [← Submodule.map_comp]; ext x; simp

/-- Pullback `M.comap e` of a $q$-matroid `M` along a linear equivalence `e : E' ≃ₗ[F] E`. -/
@[expose] def comap (M : QMatroid F E) (e : E' ≃ₗ[F] E) : QMatroid F E' where
  rk V := M.rk (V.map e.toLinearMap)
  rk_le_finrank V := by
    have h := M.rk_le_finrank (V.map e.toLinearMap)
    rwa [← (Submodule.equivMapOfInjective e.toLinearMap e.injective V).finrank_eq] at h
  rk_mono _ _ h := M.rk_mono (Submodule.map_mono h)
  rk_submodular V W := by
    rw [Submodule.map_sup, Submodule.map_inf _ e.injective]; exact M.rk_submodular _ _

/-- Rank evaluation on `M.comap e`. -/
@[simp, grind =] theorem comap_rk_apply (M : QMatroid F E) (e : E' ≃ₗ[F] E) (V : Submodule F E') :
    (M.comap e).rk V = M.rk (V.map e.toLinearMap) := rfl

/-- Ambient rank of `M.comap e` equals `M.rank`. -/
@[simp] theorem comap_rank (M : QMatroid F E) (e : E' ≃ₗ[F] E) : (M.comap e).rank = M.rank := by
  rw [rank_def, comap_rk_apply, Submodule.map_top, LinearEquiv.range, M.rk_top]

/-- Pulling back along the identity equivalence fixes `M`. -/
@[simp] theorem comap_refl (M : QMatroid F E) : M.comap (LinearEquiv.refl F E) = M :=
  ext_rk fun V ↦ by rw [comap_rk_apply, LinearEquiv.refl_toLinearMap, Submodule.map_id]

/-- Pullback is contravariantly functorial under composition of linear equivalences. -/
theorem comap_trans (M : QMatroid F E₃) (e₁ : E₁ ≃ₗ[F] E₂) (e₂ : E₂ ≃ₗ[F] E₃) :
    M.comap (e₁.trans e₂) = (M.comap e₂).comap e₁ :=
  ext_rk fun V ↦ by
    have hcomp : (e₁.trans e₂).toLinearMap = e₂.toLinearMap.comp e₁.toLinearMap := rfl
    rw [comap_rk_apply, comap_rk_apply, comap_rk_apply, hcomp, Submodule.map_comp]

/-- Pushforward `M.mapEquiv e` of a $q$-matroid `M` along `e : E ≃ₗ[F] E'`. -/
@[expose] def mapEquiv (M : QMatroid F E) (e : E ≃ₗ[F] E') : QMatroid F E' := M.comap e.symm

/-- Rank evaluation on `M.mapEquiv e`. -/
@[simp, grind =] theorem mapEquiv_rk_apply (M : QMatroid F E) (e : E ≃ₗ[F] E')
    (V : Submodule F E') : (M.mapEquiv e).rk V = M.rk (V.map e.symm.toLinearMap) := rfl

/-- Evaluating `(M.mapEquiv e).rk` on `W.map e.toLinearMap` recovers `M.rk W`. -/
theorem mapEquiv_rk_map (M : QMatroid F E) (e : E ≃ₗ[F] E') (W : Submodule F E) :
    (M.mapEquiv e).rk (W.map e.toLinearMap) = M.rk W := by
  rw [mapEquiv_rk_apply, map_symm_map]

/-- Ambient rank of `M.mapEquiv e` equals `M.rank`. -/
@[simp] theorem mapEquiv_rank (M : QMatroid F E) (e : E ≃ₗ[F] E') :
    (M.mapEquiv e).rank = M.rank := comap_rank M e.symm

/-- Pushing forward along the identity equivalence fixes `M`. -/
@[simp] theorem mapEquiv_refl (M : QMatroid F E) : M.mapEquiv (LinearEquiv.refl F E) = M :=
  comap_refl M

/-- Pushing forward along `e` and then `e.symm` recovers `M`. -/
@[simp] theorem mapEquiv_symm_mapEquiv (M : QMatroid F E) (e : E ≃ₗ[F] E') :
    (M.mapEquiv e).mapEquiv e.symm = M :=
  ext_rk fun V ↦ by rw [mapEquiv_rk_apply, LinearEquiv.symm_symm, mapEquiv_rk_map]

/-- Pulling back `M.mapEquiv e` along `e` recovers `M`. -/
@[simp] theorem comap_mapEquiv (M : QMatroid F E) (e : E ≃ₗ[F] E') : (M.mapEquiv e).comap e = M :=
  ext_rk fun V ↦ by rw [comap_rk_apply, mapEquiv_rk_map]

/-- Pushing forward `M.comap e` along `e` recovers `M`. -/
@[simp] theorem mapEquiv_comap (M : QMatroid F E) (e : E' ≃ₗ[F] E) : (M.comap e).mapEquiv e = M :=
  ext_rk fun V ↦ by rw [mapEquiv_rk_apply, comap_rk_apply, map_map_symm]

/-- Bundled linear equivalence between two $q$-matroids `M₁` and `M₂` over `F`. -/
@[ext]
structure Equiv (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) where
  /-- The underlying `F`-linear equivalence `E₁ ≃ₗ[F] E₂`. -/
  toLinearEquiv : E₁ ≃ₗ[F] E₂
  /-- Preservation of subspace rank under `Submodule.map toLinearEquiv`. -/
  map_rk' : ∀ V : Submodule F E₁, M₂.rk (V.map toLinearEquiv.toLinearMap) = M₁.rk V

namespace Equiv

/-- Rank preservation along a bundled $q$-matroid equivalence. -/
@[simp] theorem map_rk {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂}
    (e : M₁.Equiv M₂) (V : Submodule F E₁) :
    M₂.rk (V.map e.toLinearEquiv.toLinearMap) = M₁.rk V := e.map_rk' V

/-- Reflexive $q$-matroid equivalence on `M`. -/
@[expose] def refl (M : QMatroid F E) : M.Equiv M where
  toLinearEquiv := LinearEquiv.refl F E
  map_rk' V := by simp

/-- Symmetric $q$-matroid equivalence. -/
@[expose] def symm {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂} (e : M₁.Equiv M₂) : M₂.Equiv M₁ where
  toLinearEquiv := e.toLinearEquiv.symm
  map_rk' W := by
    have h := e.map_rk (W.map e.toLinearEquiv.symm.toLinearMap)
    rw [map_map_symm] at h
    exact h.symm

/-- Transitive composition of $q$-matroid equivalences. -/
@[expose] def trans {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂} {M₃ : QMatroid F E₃}
    (e₁ : M₁.Equiv M₂) (e₂ : M₂.Equiv M₃) : M₁.Equiv M₃ where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_rk' V := by
    have hcomp : (e₁.toLinearEquiv.trans e₂.toLinearEquiv).toLinearMap =
        e₂.toLinearEquiv.toLinearMap.comp e₁.toLinearEquiv.toLinearMap := rfl
    rw [hcomp, Submodule.map_comp, e₂.map_rk, e₁.map_rk]

/-- A bundled equivalence `M₁.Equiv M₂` realizes `M₂` as `M₁.mapEquiv e.toLinearEquiv`. -/
theorem mapEquiv_eq {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂} (e : M₁.Equiv M₂) :
    M₁.mapEquiv e.toLinearEquiv = M₂ :=
  ext_rk fun W ↦ by rw [mapEquiv_rk_apply, ← e.symm.map_rk]; rfl

/-- A bundled equivalence `M₁.Equiv M₂` realizes `M₁` as `M₂.comap e.toLinearEquiv`. -/
theorem comap_eq {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂} (e : M₁.Equiv M₂) :
    M₂.comap e.toLinearEquiv = M₁ := ext_rk fun V ↦ by rw [comap_rk_apply, e.map_rk]

/-- Equivalent $q$-matroids have the same ambient rank. -/
theorem rank_eq {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂} (e : M₁.Equiv M₂) :
    M₁.rank = M₂.rank := by rw [← e.mapEquiv_eq, mapEquiv_rank]

/-- Equivalence preserves independence. -/
theorem map_isIndep_iff {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂}
    (e : M₁.Equiv M₂) (I : Submodule F E₁) :
    M₂.IsIndep (I.map e.toLinearEquiv.toLinearMap) ↔ M₁.IsIndep I := by
  have heq := (Submodule.equivMapOfInjective
    e.toLinearEquiv.toLinearMap e.toLinearEquiv.injective I).finrank_eq
  rw [isIndep_def, isIndep_def, e.map_rk, heq]

/-- Equivalence preserves flats. -/
theorem map_isFlat_iff {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂}
    (e : M₁.Equiv M₂) (U : Submodule F E₁) :
    M₂.IsFlat (U.map e.toLinearEquiv.toLinearMap) ↔ M₁.IsFlat U := by
  rw [isFlat_def, isFlat_def]
  refine ⟨fun h x hxU ↦ ?_, fun h y hy ↦ ?_⟩
  · have hxmap : e.toLinearEquiv x ∉ U.map e.toLinearEquiv.toLinearMap := by
      rintro ⟨y, hyU, hyx⟩; exact hxU (e.toLinearEquiv.injective hyx ▸ hyU)
    have hsup : U.map e.toLinearEquiv.toLinearMap ⊔ F ∙ e.toLinearEquiv x =
        (U ⊔ F ∙ x).map e.toLinearEquiv.toLinearMap := by
      rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton]; rfl
    have hlt := h (e.toLinearEquiv x) hxmap; rwa [hsup, e.map_rk, e.map_rk] at hlt
  · have hypre : e.toLinearEquiv.symm y ∉ U := fun hm ↦ hy ⟨e.toLinearEquiv.symm y, hm, by simp⟩
    have hsup : U.map e.toLinearEquiv.toLinearMap ⊔ F ∙ y =
        (U ⊔ F ∙ e.toLinearEquiv.symm y).map e.toLinearEquiv.toLinearMap := by
      rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton]; simp
    have hlt := h (e.toLinearEquiv.symm y) hypre; rwa [hsup, e.map_rk, e.map_rk]

/-- Equivalence preserves circuits. -/
theorem map_isCircuit_iff {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂}
    (e : M₁.Equiv M₂) (C : Submodule F E₁) :
    M₂.IsCircuit (C.map e.toLinearEquiv.toLinearMap) ↔ M₁.IsCircuit C := by
  rw [isCircuit_def, isCircuit_def, isDep_def, isDep_def, e.map_isIndep_iff]
  refine and_congr_right fun _ ↦ ⟨fun h D hDC ↦ ?_, fun h D' hD' ↦ ?_⟩
  · exact (e.map_isIndep_iff D).mp
      (h _ ((Submodule.map_lt_map_iff_of_injective e.toLinearEquiv.injective).mpr hDC))
  · let D := D'.map e.toLinearEquiv.symm.toLinearMap
    have hmap : D.map e.toLinearEquiv.toLinearMap = D' := map_map_symm e.toLinearEquiv D'
    have hDC : D < C := by
      rw [← Submodule.map_lt_map_iff_of_injective e.toLinearEquiv.injective, hmap]; exact hD'
    exact hmap ▸ (e.map_isIndep_iff D).mpr (h D hDC)

omit [FiniteDimensional F E₁] [FiniteDimensional F E₂] in
private lemma map_sSup_linearEquiv (e : E₁ ≃ₗ[F] E₂) (S : Set (Submodule F E₁)) :
    (sSup S).map e.toLinearMap = sSup ((fun C ↦ C.map e.toLinearMap) '' S) := by
  refine le_antisymm ?_ (sSup_le fun _ ⟨C, hC, hEq⟩ ↦ hEq ▸ Submodule.map_mono (le_sSup hC))
  rw [Submodule.map_le_iff_le_comap]
  refine sSup_le fun C hC ↦ ?_
  rw [← Submodule.map_le_iff_le_comap]
  exact le_sSup ⟨C, hC, rfl⟩

/-- Equivalence preserves open subspaces. -/
theorem map_isOpen_iff {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂}
    (e : M₁.Equiv M₂) (V : Submodule F E₁) :
    M₂.IsOpen (V.map e.toLinearEquiv.toLinearMap) ↔ M₁.IsOpen V := by
  constructor
  · rintro ⟨S, hS, hEq⟩
    refine ⟨(fun C ↦ C.map e.toLinearEquiv.symm.toLinearMap) '' S, ?_, ?_⟩
    · rintro _ ⟨C, hCS, rfl⟩
      exact (e.map_isCircuit_iff _).mp ((map_map_symm e.toLinearEquiv C).symm ▸ hS C hCS)
    · have hV := congrArg (Submodule.map e.toLinearEquiv.symm.toLinearMap) hEq
      rwa [map_symm_map, map_sSup_linearEquiv] at hV
  · rintro ⟨S, hS, rfl⟩
    refine ⟨(fun C ↦ C.map e.toLinearEquiv.toLinearMap) '' S, ?_, map_sSup_linearEquiv _ _⟩
    rintro _ ⟨C, hCS, rfl⟩
    exact (e.map_isCircuit_iff C).mpr (hS C hCS)

end Equiv

/-- Bundled equivalence `M.Equiv (M.mapEquiv e)`. -/
@[expose] def mapEquivEquiv (M : QMatroid F E) (e : E ≃ₗ[F] E') : M.Equiv (M.mapEquiv e) where
  toLinearEquiv := e; map_rk' V := mapEquiv_rk_map M e V

/-- Bundled equivalence `(M.comap e).Equiv M`. -/
@[expose] def comapEquiv (M : QMatroid F E) (e : E' ≃ₗ[F] E) : (M.comap e).Equiv M where
  toLinearEquiv := e; map_rk' V := (comap_rk_apply M e V).symm

/-- Two $q$-matroids `M₁` and `M₂` over `F` are linearly equivalent (`IsEquiv`). -/
@[expose] def IsEquiv (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) : Prop := Nonempty (M₁.Equiv M₂)

/-- Unfolded characterization of `QMatroid.IsEquiv`. -/
theorem isEquiv_def (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) :
    M₁.IsEquiv M₂ ↔ Nonempty (M₁.Equiv M₂) := Iff.rfl

/-- Linear equivalence of $q$-matroids is reflexive. -/
@[simp] theorem isEquiv_refl (M : QMatroid F E) : M.IsEquiv M := ⟨Equiv.refl M⟩

/-- Linear equivalence of $q$-matroids is symmetric. -/
theorem IsEquiv.symm {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂} (h : M₁.IsEquiv M₂) :
    M₂.IsEquiv M₁ := let ⟨e⟩ := h; ⟨e.symm⟩

/-- Linear equivalence of $q$-matroids is transitive. -/
theorem IsEquiv.trans {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂} {M₃ : QMatroid F E₃}
    (h₁ : M₁.IsEquiv M₂) (h₂ : M₂.IsEquiv M₃) : M₁.IsEquiv M₃ :=
  let ⟨e₁⟩ := h₁; let ⟨e₂⟩ := h₂; ⟨e₁.trans e₂⟩

/-- `M₁.IsEquiv M₂` holds iff `M₂ = M₁.mapEquiv e` for some linear equivalence `e`. -/
theorem isEquiv_iff_exists_mapEquiv (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) :
    M₁.IsEquiv M₂ ↔ ∃ e : E₁ ≃ₗ[F] E₂, M₁.mapEquiv e = M₂ :=
  ⟨fun ⟨e⟩ ↦ ⟨e.toLinearEquiv, e.mapEquiv_eq⟩, fun ⟨e, h⟩ ↦ ⟨h ▸ mapEquivEquiv M₁ e⟩⟩

/-- Linearly equivalent $q$-matroids have equal ambient rank. -/
theorem IsEquiv.rank_eq {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂} (h : M₁.IsEquiv M₂) :
    M₁.rank = M₂.rank := let ⟨e⟩ := h; e.rank_eq

/-- Linearly equivalent $q$-matroids have ground spaces of equal dimension over `F`. -/
theorem IsEquiv.finrank_eq {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂} (h : M₁.IsEquiv M₂) :
    Module.finrank F E₁ = Module.finrank F E₂ := let ⟨e⟩ := h; e.toLinearEquiv.finrank_eq

/-- Lattice equivalence between `M₁` and `M₂`: a rank-preserving poset isomorphism on
`Submodule F E₁ ≃o Submodule F E₂`. -/
@[ext]
structure LatticeEquiv (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) where
  /-- The underlying order isomorphism `Submodule F E₁ ≃o Submodule F E₂`. -/
  toOrderIso : Submodule F E₁ ≃o Submodule F E₂
  /-- Preservation of subspace rank under `toOrderIso`. -/
  map_rk' : ∀ V : Submodule F E₁, M₂.rk (toOrderIso V) = M₁.rk V

namespace LatticeEquiv

/-- Rank preservation along a lattice equivalence. -/
@[simp] theorem map_rk {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂}
    (φ : M₁.LatticeEquiv M₂) (V : Submodule F E₁) : M₂.rk (φ.toOrderIso V) = M₁.rk V :=
  φ.map_rk' V

/-- Reflexive lattice equivalence on `M`. -/
@[expose] def refl (M : QMatroid F E) : M.LatticeEquiv M where
  toOrderIso := OrderIso.refl _; map_rk' _ := rfl

/-- Symmetric lattice equivalence. -/
@[expose] def symm {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂} (φ : M₁.LatticeEquiv M₂) :
    M₂.LatticeEquiv M₁ where
  toOrderIso := φ.toOrderIso.symm
  map_rk' W := by have h := φ.map_rk (φ.toOrderIso.symm W); simpa using h.symm

/-- Transitive composition of lattice equivalences. -/
@[expose] def trans {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂} {M₃ : QMatroid F E₃}
    (φ₁ : M₁.LatticeEquiv M₂) (φ₂ : M₂.LatticeEquiv M₃) : M₁.LatticeEquiv M₃ where
  toOrderIso := φ₁.toOrderIso.trans φ₂.toOrderIso
  map_rk' V := by simp [φ₂.map_rk, φ₁.map_rk]

/-- Lattice-equivalent $q$-matroids have the same ambient rank. -/
theorem rank_eq {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂} (φ : M₁.LatticeEquiv M₂) :
    M₁.rank = M₂.rank := by rw [rank_def, rank_def, ← φ.map_rk ⊤, TopHomClass.map_top]

end LatticeEquiv

/-- Every linear equivalence `M₁.Equiv M₂` induces a lattice equivalence `M₁.LatticeEquiv M₂`. -/
@[expose] def Equiv.toLatticeEquiv {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂} (e : M₁.Equiv M₂) :
    M₁.LatticeEquiv M₂ where
  toOrderIso :=
    { toFun := fun V ↦ V.map e.toLinearEquiv.toLinearMap
      invFun := fun W ↦ W.map e.toLinearEquiv.symm.toLinearMap
      left_inv := fun V ↦ by dsimp only; rw [← Submodule.map_comp]; ext x; simp
      right_inv := fun W ↦ by dsimp only; rw [← Submodule.map_comp]; ext x; simp
      map_rel_iff' := fun {V₁ V₂} ↦
        Submodule.map_le_map_iff_of_injective e.toLinearEquiv.injective V₁ V₂ }
  map_rk' V := e.map_rk V

end Equivalences

/-! ### 8. Concrete Non-Vacuity and Negative Witnesses over `ZMod 2` -/

section Witnesses

private lemma zmod_two_line_ne_zero : (![1, 0, 0] : Fin 3 → ZMod 2) ≠ 0 := by
  intro h; have h0 := congrFun h 0; simp at h0

private lemma zmod_two_second_notMem_line :
    (![0, 1, 0] : Fin 3 → ZMod 2) ∉ (ZMod 2) ∙ (![1, 0, 0] : Fin 3 → ZMod 2) := by
  intro h; rcases Submodule.mem_span_singleton.mp h with ⟨c, hc⟩
  have h1 := congrFun hc 1; simp at h1

private lemma zmod_two_line_finrank :
    Module.finrank (ZMod 2) ((ZMod 2) ∙ (![1, 0, 0] : Fin 3 → ZMod 2)) = 1 :=
  finrank_span_singleton zmod_two_line_ne_zero

private lemma zmod_two_plane_finrank :
    Module.finrank (ZMod 2) ↥(((ZMod 2) ∙ (![1, 0, 0] : Fin 3 → ZMod 2)) ⊔
      ((ZMod 2) ∙ (![0, 1, 0] : Fin 3 → ZMod 2))) = 2 := by
  rw [Submodule.finrank_sup_span_singleton zmod_two_second_notMem_line, zmod_two_line_finrank]

/-- Non-vacuity witness: a line in `Fin 3 → ZMod 2` is independent in `uniform ... 1`. -/
theorem uniform_one_zmod_two_isIndep_line :
    (uniform (ZMod 2) (Fin 3 → ZMod 2) 1).IsIndep ((ZMod 2) ∙ (![1, 0, 0] : Fin 3 → ZMod 2)) := by
  rw [uniform_isIndep_iff, zmod_two_line_finrank]

/-- Non-tautology witness: a line in `Fin 3 → ZMod 2` is not a flat of `uniform ... 1`. -/
theorem uniform_one_zmod_two_not_isFlat_line :
    ¬ (uniform (ZMod 2) (Fin 3 → ZMod 2) 1).IsFlat ((ZMod 2) ∙ (![1, 0, 0] : Fin 3 → ZMod 2)) := by
  rw [uniform_isFlat_iff, zmod_two_line_finrank]
  refine not_or.mpr ⟨fun htop ↦ ?_, by decide⟩
  have hdim := congrArg (fun S : Submodule (ZMod 2) (Fin 3 → ZMod 2) ↦ Module.finrank (ZMod 2) S)
    htop
  rw [zmod_two_line_finrank, finrank_top, Module.finrank_fin_fun] at hdim; omega

/-- Positive hyperplane witness: a line in `Fin 3 → ZMod 2` is a hyperplane of `uniform ... 2`. -/
theorem uniform_two_zmod_two_isHyperplane_line :
    (uniform (ZMod 2) (Fin 3 → ZMod 2) 2).IsHyperplane
      ((ZMod 2) ∙ (![1, 0, 0] : Fin 3 → ZMod 2)) := by
  rw [isHyperplane_iff_rk_add_one_eq_rank, uniform_isFlat_iff, uniform_rk_apply, uniform_rank,
    zmod_two_line_finrank, Module.finrank_fin_fun]
  exact ⟨Or.inr (by decide), by decide⟩

/-- Positive circuit witness: a plane in `Fin 3 → ZMod 2` is a circuit of `uniform ... 1`. -/
theorem uniform_one_zmod_two_isCircuit_plane :
    (uniform (ZMod 2) (Fin 3 → ZMod 2) 1).IsCircuit
      (((ZMod 2) ∙ (![1, 0, 0] : Fin 3 → ZMod 2)) ⊔
        ((ZMod 2) ∙ (![0, 1, 0] : Fin 3 → ZMod 2))) := by
  rw [uniform_isCircuit_iff, zmod_two_plane_finrank]

/-- Open-space witness: a plane in `Fin 3 → ZMod 2` is open in `uniform ... 1`. -/
theorem uniform_one_zmod_two_isOpen_plane :
    (uniform (ZMod 2) (Fin 3 → ZMod 2) 1).IsOpen
      (((ZMod 2) ∙ (![1, 0, 0] : Fin 3 → ZMod 2)) ⊔
        ((ZMod 2) ∙ (![0, 1, 0] : Fin 3 → ZMod 2))) := by
  rw [uniform_isOpen_iff, zmod_two_plane_finrank]; exact Or.inr (by decide)

/-- Negative circuit witness: a plane in `Fin 3 → ZMod 2` is not a circuit of `uniform ... 2`. -/
theorem uniform_two_zmod_two_not_isCircuit_plane :
    ¬ (uniform (ZMod 2) (Fin 3 → ZMod 2) 2).IsCircuit
      (((ZMod 2) ∙ (![1, 0, 0] : Fin 3 → ZMod 2)) ⊔
        ((ZMod 2) ∙ (![0, 1, 0] : Fin 3 → ZMod 2))) := by
  rw [uniform_isCircuit_iff, zmod_two_plane_finrank]; decide

/-- Non-equivalence witness: `uniform ... 1` and `uniform ... 2` are not equivalent. -/
theorem uniform_one_not_isEquiv_uniform_two_zmod_two :
    ¬ (uniform (ZMod 2) (Fin 3 → ZMod 2) 1).IsEquiv (uniform (ZMod 2) (Fin 3 → ZMod 2) 2) := by
  intro h; have hrk := h.rank_eq; rw [uniform_rank, uniform_rank, Module.finrank_fin_fun] at hrk
  omega

end Witnesses

end QMatroid

