module

public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

import Mathlib.FieldTheory.Finiteness

/-!
# Affine Flats, Point–Flat Variance, and Incidence Bounds

This module develops the theory and enumeration of affine $k$-flats in vector spaces over division
rings, exact first and second central moments of point–flat incidences over finite division rings,
Haemers' point–flat incidence upper bounds, finite Cantelli lower-tail inequalities, and Lund–Saraf
upper bounds on poor flats and hyperplanes.

## Main declarations

- `AffineSubspace.IsFlatOfDim`, `AffineSubspace.isFlatOfDim_def`,
  `AffineSubspace.isFlatOfDim_iff`, `AffineSubspace.isFlatOfDim_mk'`,
  `AffineSubspace.isFlatOfDim_iff_exists_mk'`,
  `AffineSubspace.eq_or_disjoint_of_direction_eq`, `AffineSubspace.IsFlatOfDim.le_finrank`,
  `AffineSubspace.not_isFlatOfDim_of_finrank_lt`, `AffineSubspace.IsFlatOfDim.le_of_le`,
  `AffineSubspace.IsFlatOfDim.eq_of_le`: affine $k$-flats over a division ring, translate
  characterizations, parallel-flat dichotomy, and dimension bounds.
- `AffineSubspace.flatWithDirectionEquivQuotient`, `AffineSubspace.flatThroughPointEquivSubmodule`:
  canonical bijections between parallel flats and quotient spaces $V \mathbin{/} W$, and between
  $k$-flats through $p$ and $k$-dimensional subspaces.
- `AffineSubspace.flatFinset`, `AffineSubspace.flatPointCount`, `AffineSubspace.card_flatFinset`,
  `AffineSubspace.natCard_isFlatOfDim`, `AffineSubspace.card_filter_mem_flatFinset`,
  `AffineSubspace.natCard_isFlatOfDim_and_mem`,
  `AffineSubspace.card_filter_mem_and_mem_flatFinset`,
  `AffineSubspace.card_filter_mem_and_mem_flatFinset_zero`,
  `AffineSubspace.natCard_isFlatOfDim_and_mem_and_mem`,
  `AffineSubspace.natCard_isFlatOfDim_zero_and_mem_and_mem`: enumeration of $k$-flats, point
  counts, point-degrees, and distinct-pair codegrees over finite division rings.
- `AffineSubspace.pointFlatIncidences`, `AffineSubspace.IsRichFlat`, `AffineSubspace.IsPoorFlat`,
  `AffineSubspace.richFlatFinset`, `AffineSubspace.poorFlatFinset`,
  `AffineSubspace.sum_flatFinset_flatPointCount_sub_sq`,
  `AffineSubspace.pointFlatIncidences_le_haemers_sharp`,
  `AffineSubspace.pointFlatIncidences_le_haemers`: point–flat incidences, exact second central
  moment, and Haemers' incidence bounds.
- `Finset.card_filter_mul_le_cantelli`, `Finset.card_filter_le_cantelli`,
  `AffineSubspace.card_poorFlatFinset_le`,
  `AffineSubspace.card_poorFlatFinset_hyperplane_lt`: finite Cantelli lower-tail inequality and
  Lund–Saraf poor-flat and hyperplane upper bounds.
- `AffineSubspace.card_flatFinset_zmod_two_fin_three_one`,
  `AffineSubspace.card_flatFinset_zmod_two_fin_three_two`,
  `AffineSubspace.card_poorFlatFinset_shift_gt_zmod_two_fin_three`: concrete evaluation and
  threshold-shift sharpness witnesses in $\mathbb{F}_2^3$.

## References

* Manik Dhar, Zeev Dvir, Ben Lund, *Simple proofs for Furstenberg sets over finite fields*,
  arXiv:1909.03180 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

section AffineFlatDivisionRing

namespace AffineSubspace

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

/-- An affine subspace $\Lambda \subseteq V$ of a left vector space $V$ over a division ring $F$ is
an affine $k$-flat (`IsFlatOfDim k Λ`) if $\Lambda$ is nonempty and its direction submodule
`Λ.direction` has `Module.finrank` equal to $k$. -/
def IsFlatOfDim (k : ℕ) (Λ : AffineSubspace F V) : Prop :=
  (Λ : Set V).Nonempty ∧ Module.finrank F Λ.direction = k

/-- Definitional unfolding of `AffineSubspace.IsFlatOfDim`. -/
theorem isFlatOfDim_def (k : ℕ) (Λ : AffineSubspace F V) :
    Λ.IsFlatOfDim k = ((Λ : Set V).Nonempty ∧ Module.finrank F Λ.direction = k) := rfl

@[simp, grind =]
theorem isFlatOfDim_iff {k : ℕ} {Λ : AffineSubspace F V} :
    Λ.IsFlatOfDim k ↔ (Λ : Set V).Nonempty ∧ Module.finrank F Λ.direction = k := Iff.rfl

/-- Every affine $k$-flat is nonempty as a subset of $V$. -/
theorem IsFlatOfDim.nonempty {k : ℕ} {Λ : AffineSubspace F V} (h : Λ.IsFlatOfDim k) :
    (Λ : Set V).Nonempty := h.1

/-- Every affine $k$-flat is distinct from the empty affine subspace $\bot$. -/
theorem IsFlatOfDim.ne_bot {k : ℕ} {Λ : AffineSubspace F V} (h : Λ.IsFlatOfDim k) : Λ ≠ ⊥ :=
  (nonempty_iff_ne_bot Λ).mp h.1

/-- The direction submodule of an affine $k$-flat has `Module.finrank` equal to $k$. -/
theorem IsFlatOfDim.finrank_direction {k : ℕ} {Λ : AffineSubspace F V} (h : Λ.IsFlatOfDim k) :
    Module.finrank F Λ.direction = k := h.2

/-- The empty affine subspace $\bot$ is never an affine $k$-flat. -/
theorem not_isFlatOfDim_bot (k : ℕ) : ¬ (⊥ : AffineSubspace F V).IsFlatOfDim k := by
  simp [isFlatOfDim_iff]

/-- The affine subspace `AffineSubspace.mk' v W` with basepoint $v \in V$ and direction $W \le V$ is
an affine $k$-flat if and only if $\mathrm{finrank}_F\, W = k$. -/
@[grind =]
theorem isFlatOfDim_mk' (v : V) (W : Submodule F V) (k : ℕ) :
    (mk' v W).IsFlatOfDim k ↔ Module.finrank F W = k := by
  rw [isFlatOfDim_iff, direction_mk']
  exact and_iff_right (mk'_nonempty v W)

/-- A linear subspace $W \le V$ viewed as an affine subspace is an affine $k$-flat if and only if
$\mathrm{finrank}_F\, W = k$. -/
@[grind =]
theorem isFlatOfDim_toAffineSubspace (W : Submodule F V) (k : ℕ) :
    (W : AffineSubspace F V).IsFlatOfDim k ↔ Module.finrank F W = k := by
  rw [isFlatOfDim_iff, Submodule.toAffineSubspace_direction]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨0, W.zero_mem⟩, h⟩⟩

/-- Basepoint-translate characterization of affine $k$-flats: $\Lambda \subseteq V$ satisfies
`Λ.IsFlatOfDim k` if and only if $\Lambda = \mathrm{mk}'\, v\, W$ for some submodule $W \le V$ with
$\mathrm{finrank}_F\, W = k$ and some vector $v \in V$. -/
theorem isFlatOfDim_iff_exists_mk' {k : ℕ} {Λ : AffineSubspace F V} :
    Λ.IsFlatOfDim k ↔
      ∃ (W : Submodule F V) (v : V), Module.finrank F W = k ∧ Λ = mk' v W := by
  refine ⟨fun ⟨⟨v, hv⟩, hdim⟩ ↦ ⟨Λ.direction, v, hdim, (mk'_eq hv).symm⟩, ?_⟩
  rintro ⟨W, v, hW, rfl⟩
  exact (isFlatOfDim_mk' v W k).mpr hW

/-- Parallel-flat dichotomy: any two affine subspaces $\Lambda_1, \Lambda_2 \subseteq V$ with the
same direction submodule are either equal or disjoint as subsets of $V$. -/
theorem eq_or_disjoint_of_direction_eq {Λ₁ Λ₂ : AffineSubspace F V}
    (hd : Λ₁.direction = Λ₂.direction) :
    Λ₁ = Λ₂ ∨ Disjoint (Λ₁ : Set V) (Λ₂ : Set V) := by
  by_cases h : ((Λ₁ : Set V) ∩ Λ₂).Nonempty
  · exact Or.inl (ext_of_direction_eq hd h)
  · exact Or.inr (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp h))

/-- Canonical coset-to-flat equivalence: for any submodule $W \le V$, nonempty affine subspaces
$\Lambda \subseteq V$ with direction $W$ correspond bijectively to cosets in the quotient space
$V \mathbin{/} W$, sending $\Lambda$ with $v \in \Lambda$ to $\mathrm{mk}(v) \in V \mathbin{/} W$
and $q \in V \mathbin{/} W$ to $\mathrm{mk}'\, q.\mathrm{out}\, W$. -/
noncomputable def flatWithDirectionEquivQuotient (W : Submodule F V) :
    {Λ : AffineSubspace F V // (Λ : Set V).Nonempty ∧ Λ.direction = W} ≃ (V ⧸ W) where
  toFun Λ := Submodule.Quotient.mk Λ.property.1.some
  invFun q :=
    Quotient.liftOn' q (fun v ↦ ⟨mk' v W, mk'_nonempty v W, direction_mk' v W⟩) fun a b hab ↦ by
      apply Subtype.ext
      have hmk : (Submodule.Quotient.mk a : V ⧸ W) = Submodule.Quotient.mk b := Quotient.sound hab
      rw [Submodule.Quotient.eq] at hmk
      exact mk'_eq_mk'_iff.mpr hmk
  left_inv := by
    rintro ⟨Λ, hne, rfl⟩
    exact Subtype.ext (mk'_eq hne.some_mem)
  right_inv q := by
    refine Submodule.Quotient.induction_on W q fun v ↦ ?_
    change Submodule.Quotient.mk (mk'_nonempty v W).some = Submodule.Quotient.mk v
    rw [Submodule.Quotient.eq]
    exact (mk'_nonempty v W).some_mem

/-- Characterization of `flatWithDirectionEquivQuotient` on any chosen point $v \in \Lambda$. -/
theorem flatWithDirectionEquivQuotient_apply_of_mem {W : Submodule F V}
    (Λ : {Λ : AffineSubspace F V // (Λ : Set V).Nonempty ∧ Λ.direction = W}) {v : V}
    (hv : v ∈ Λ.val) :
    flatWithDirectionEquivQuotient W Λ = Submodule.Quotient.mk v := by
  rcases Λ with ⟨Λ, hne, rfl⟩
  change Submodule.Quotient.mk hne.some = Submodule.Quotient.mk v
  rw [Submodule.Quotient.eq]
  exact vsub_mem_direction hne.some_mem hv

@[simp, grind =]
theorem coe_flatWithDirectionEquivQuotient_symm_apply_mk (W : Submodule F V) (v : V) :
    ((flatWithDirectionEquivQuotient W).symm (Submodule.Quotient.mk v)).val = mk' v W := rfl

/-- Evaluating the inverse of `flatWithDirectionEquivQuotient W` at $q \in V \mathbin{/} W$ yields
`AffineSubspace.mk' q.out W`. -/
theorem coe_flatWithDirectionEquivQuotient_symm_apply (W : Submodule F V) (q : V ⧸ W) :
    ((flatWithDirectionEquivQuotient W).symm q).val = mk' (Quotient.out q) W := by
  refine Submodule.Quotient.induction_on W q fun v ↦ ?_
  rw [coe_flatWithDirectionEquivQuotient_symm_apply_mk, mk'_eq_mk'_iff]
  have hout : (Submodule.Quotient.mk (Quotient.out (Submodule.Quotient.mk (p := W) v)) : V ⧸ W) =
      Submodule.Quotient.mk v := Quotient.out_eq _
  rw [Submodule.Quotient.eq] at hout
  simpa [vsub_eq_sub] using W.neg_mem hout

/-- Canonical bijection between affine $k$-flats containing a fixed point $p \in V$ and submodules
$W \le V$ with $\mathrm{finrank}_F\, W = k$, sending $\Lambda$ to $\Lambda.\mathrm{direction}$ and
$W$ to $\mathrm{mk}'\, p\, W$. -/
def flatThroughPointEquivSubmodule (p : V) (k : ℕ) :
    {Λ : AffineSubspace F V // Λ.IsFlatOfDim k ∧ p ∈ Λ} ≃
      {W : Submodule F V // Module.finrank F W = k} where
  toFun Λ := ⟨Λ.val.direction, Λ.property.1.2⟩
  invFun W := ⟨mk' p W.val, (isFlatOfDim_mk' p W.val k).mpr W.property, self_mem_mk' p W.val⟩
  left_inv Λ := Subtype.ext (mk'_eq Λ.property.2)
  right_inv W := Subtype.ext (direction_mk' p W.val)

@[simp, grind =]
theorem coe_flatThroughPointEquivSubmodule_apply (p : V) (k : ℕ)
    (Λ : {Λ : AffineSubspace F V // Λ.IsFlatOfDim k ∧ p ∈ Λ}) :
    (flatThroughPointEquivSubmodule p k Λ).val = Λ.val.direction := rfl

@[simp, grind =]
theorem coe_flatThroughPointEquivSubmodule_symm_apply (p : V) (k : ℕ)
    (W : {W : Submodule F V // Module.finrank F W = k}) :
    ((flatThroughPointEquivSubmodule p k).symm W).val = mk' p W.val := rfl

end AffineSubspace

end AffineFlatDivisionRing

section AffineFlatFiniteDimensional

namespace AffineSubspace

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- In a finite-dimensional left vector space $V$ over a division ring $F$, the dimension $k$ of any
affine $k$-flat $\Lambda \subseteq V$ satisfies $k \le \dim_F V$. -/
theorem IsFlatOfDim.le_finrank {k : ℕ} {Λ : AffineSubspace F V} (h : Λ.IsFlatOfDim k) :
    k ≤ Module.finrank F V :=
  h.2 ▸ Submodule.finrank_le Λ.direction

/-- No affine subspace of a finite-dimensional vector space $V$ is a $k$-flat when
$\dim_F V < k$. -/
theorem not_isFlatOfDim_of_finrank_lt {k : ℕ} (hk : Module.finrank F V < k)
    (Λ : AffineSubspace F V) : ¬ Λ.IsFlatOfDim k :=
  fun h ↦ hk.not_ge h.le_finrank

/-- Monotonicity of flat dimension under inclusion in a finite-dimensional vector space $V$: if
$\Lambda_1$ is a $k_1$-flat, $\Lambda_2$ is a $k_2$-flat, and $\Lambda_1 \le \Lambda_2$, then
$k_1 \le k_2$. -/
theorem IsFlatOfDim.le_of_le {k₁ k₂ : ℕ} {Λ₁ Λ₂ : AffineSubspace F V}
    (h₁ : Λ₁.IsFlatOfDim k₁) (h₂ : Λ₂.IsFlatOfDim k₂) (hle : Λ₁ ≤ Λ₂) : k₁ ≤ k₂ := by
  rw [← h₁.2, ← h₂.2]
  exact Submodule.finrank_mono (direction_le hle)

/-- In a finite-dimensional vector space $V$, if two affine $k$-flats satisfy
$\Lambda_1 \le \Lambda_2$, then $\Lambda_1 = \Lambda_2$. -/
theorem IsFlatOfDim.eq_of_le {k : ℕ} {Λ₁ Λ₂ : AffineSubspace F V}
    (h₁ : Λ₁.IsFlatOfDim k) (h₂ : Λ₂.IsFlatOfDim k) (hle : Λ₁ ≤ Λ₂) : Λ₁ = Λ₂ :=
  eq_of_direction_eq_of_nonempty_of_le
    (Submodule.eq_of_le_of_finrank_eq (direction_le hle) (h₁.2.trans h₂.2.symm)) h₁.1 hle

/-- In a finite-dimensional vector space $V$, the affine $0$-flats are precisely the singleton
affine subspaces $\{v\}$ ($v \in V$). -/
theorem isFlatOfDim_zero_iff_exists_singleton {Λ : AffineSubspace F V} :
    Λ.IsFlatOfDim 0 ↔ ∃ v : V, Λ = {v} := by
  refine ⟨fun ⟨⟨v, hv⟩, hdim⟩ ↦ ⟨v, ?_⟩, ?_⟩
  · rw [← mk'_eq hv, Submodule.finrank_eq_zero.mp hdim]
    ext x
    simp [mem_mk', vsub_eq_sub, sub_eq_zero]
  · rintro ⟨v, rfl⟩
    exact ⟨⟨v, mem_singleton v⟩, by simp⟩

end AffineSubspace

end AffineFlatFiniteDimensional

section PointCountsAndIncidences

namespace AffineSubspace

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

/-- The number of points of a finite subset $S \subseteq V$ lying on an affine subspace
$\Lambda \subseteq V$. -/
noncomputable def flatPointCount (S : Finset V) (Λ : AffineSubspace F V) : ℕ := by
  classical exact (S.filter (· ∈ Λ)).card

/-- Unfolding of `AffineSubspace.flatPointCount` as a filtered `Finset` cardinality. -/
theorem flatPointCount_def (S : Finset V) (Λ : AffineSubspace F V) [DecidablePred (· ∈ Λ)] :
    flatPointCount S Λ = (S.filter (· ∈ Λ)).card := by
  unfold flatPointCount
  congr 1
  apply Finset.filter_congr_decidable

/-- `flatPointCount S Λ` coincides with the set-theoretic cardinality `Set.ncard` of
$(S : \mathrm{Set}\, V) \cap (\Lambda : \mathrm{Set}\, V)$. -/
theorem flatPointCount_eq_ncard_inter (S : Finset V) (Λ : AffineSubspace F V) :
    flatPointCount S Λ = ((S : Set V) ∩ (Λ : Set V)).ncard := by
  classical
  rw [flatPointCount_def, ← Set.ncard_coe_finset, Finset.coe_filter]
  rfl

@[simp, grind =]
theorem flatPointCount_empty (Λ : AffineSubspace F V) :
    flatPointCount (∅ : Finset V) Λ = 0 := by
  classical simp [flatPointCount_def]

@[simp, grind =]
theorem flatPointCount_bot (S : Finset V) : flatPointCount S (⊥ : AffineSubspace F V) = 0 := by
  classical
  rw [flatPointCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun x _ ↦ notMem_bot F V x

@[simp, grind =]
theorem flatPointCount_top (S : Finset V) : flatPointCount S (⊤ : AffineSubspace F V) = S.card := by
  classical simp [flatPointCount_def]

theorem flatPointCount_le_card (S : Finset V) (Λ : AffineSubspace F V) :
    flatPointCount S Λ ≤ S.card := by
  classical
  rw [flatPointCount_def]
  exact Finset.card_filter_le S _

theorem flatPointCount_mono_left {S₁ S₂ : Finset V} (hS : S₁ ⊆ S₂) (Λ : AffineSubspace F V) :
    flatPointCount S₁ Λ ≤ flatPointCount S₂ Λ := by
  classical
  rw [flatPointCount_def, flatPointCount_def]
  exact Finset.card_le_card (Finset.filter_subset_filter _ hS)

theorem flatPointCount_mono_right (S : Finset V) {Λ₁ Λ₂ : AffineSubspace F V} (hΛ : Λ₁ ≤ Λ₂) :
    flatPointCount S Λ₁ ≤ flatPointCount S Λ₂ := by
  classical
  rw [flatPointCount_def, flatPointCount_def]
  refine Finset.card_le_card fun x hx ↦ ?_
  simp only [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, hΛ hx.2⟩

/-- Joint monotonicity of `flatPointCount` in both the finite point set $S$ and the affine subspace
$\Lambda$. -/
theorem flatPointCount_mono {S₁ S₂ : Finset V} {Λ₁ Λ₂ : AffineSubspace F V}
    (hS : S₁ ⊆ S₂) (hΛ : Λ₁ ≤ Λ₂) :
    flatPointCount S₁ Λ₁ ≤ flatPointCount S₂ Λ₂ :=
  (flatPointCount_mono_left hS Λ₁).trans (flatPointCount_mono_right S₂ hΛ)

/-- Total number of incidences between a finite point set $S \subseteq V$ and a finite family
$L$ of affine subspaces of $V$, defined as
$\sum_{\Lambda \in L} \mathrm{flatPointCount}\, S\, \Lambda$. -/
noncomputable def pointFlatIncidences (S : Finset V) (L : Finset (AffineSubspace F V)) : ℕ :=
  ∑ Λ ∈ L, flatPointCount S Λ

/-- Definitional unfolding of `AffineSubspace.pointFlatIncidences`. -/
theorem pointFlatIncidences_def (S : Finset V) (L : Finset (AffineSubspace F V)) :
    pointFlatIncidences S L = ∑ Λ ∈ L, flatPointCount S Λ := rfl

@[simp, grind =]
theorem pointFlatIncidences_empty_left (L : Finset (AffineSubspace F V)) :
    pointFlatIncidences (∅ : Finset V) L = 0 := by
  simp [pointFlatIncidences_def]

@[simp, grind =]
theorem pointFlatIncidences_empty_right (S : Finset V) :
    pointFlatIncidences S (∅ : Finset (AffineSubspace F V)) = 0 := by
  simp [pointFlatIncidences_def]

/-- Characterization of `pointFlatIncidences S L` as the cardinality of the incident pair set
$\{(x, \Lambda) \in S \times L \mid x \in \Lambda\}$. -/
theorem pointFlatIncidences_eq_card_filter_product (S : Finset V)
    (L : Finset (AffineSubspace F V))
    [DecidablePred fun p : V × AffineSubspace F V ↦ p.1 ∈ p.2] :
    pointFlatIncidences S L = ((S ×ˢ L).filter (fun p ↦ p.1 ∈ p.2)).card := by
  classical
  rw [Finset.filter_congr_decidable, Finset.card_filter, Finset.sum_product_right,
    pointFlatIncidences_def]
  refine Finset.sum_congr rfl fun Λ _ ↦ ?_
  rw [flatPointCount_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ Λ <;> simp [hx]

/-- Point-sum double-counting characterization of `pointFlatIncidences S L`. -/
theorem pointFlatIncidences_eq_sum_points (S : Finset V) (L : Finset (AffineSubspace F V))
    [∀ x : V, DecidablePred fun Λ : AffineSubspace F V ↦ x ∈ Λ] :
    pointFlatIncidences S L = ∑ x ∈ S, (L.filter (fun Λ ↦ x ∈ Λ)).card := by
  classical
  rw [pointFlatIncidences_def]
  calc ∑ Λ ∈ L, flatPointCount S Λ
      = ∑ Λ ∈ L, ∑ x ∈ S, if x ∈ Λ then 1 else 0 :=
          Finset.sum_congr rfl fun Λ _ ↦ by rw [flatPointCount_def, Finset.card_filter]
    _ = ∑ x ∈ S, ∑ Λ ∈ L, if x ∈ Λ then 1 else 0 := Finset.sum_comm
    _ = ∑ x ∈ S, (L.filter (fun Λ ↦ x ∈ Λ)).card :=
          Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.card_filter, Finset.filter_congr_decidable]

theorem pointFlatIncidences_mono_left {S₁ S₂ : Finset V} (hS : S₁ ⊆ S₂)
    (L : Finset (AffineSubspace F V)) :
    pointFlatIncidences S₁ L ≤ pointFlatIncidences S₂ L :=
  Finset.sum_le_sum fun Λ _ ↦ flatPointCount_mono_left hS Λ

theorem pointFlatIncidences_mono_right (S : Finset V) {L₁ L₂ : Finset (AffineSubspace F V)}
    (hL : L₁ ⊆ L₂) :
    pointFlatIncidences S L₁ ≤ pointFlatIncidences S L₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg hL fun _ _ _ ↦ Nat.zero_le _

/-- Joint monotonicity of `pointFlatIncidences S L` under subset inclusion of both $S$ and $L$. -/
theorem pointFlatIncidences_mono {S₁ S₂ : Finset V} {L₁ L₂ : Finset (AffineSubspace F V)}
    (hS : S₁ ⊆ S₂) (hL : L₁ ⊆ L₂) :
    pointFlatIncidences S₁ L₁ ≤ pointFlatIncidences S₂ L₂ :=
  (pointFlatIncidences_mono_left hS L₁).trans (pointFlatIncidences_mono_right S₂ hL)

/-- An affine subspace $\Lambda \subseteq V$ is $t$-rich with respect to $S \subseteq V$ if it
contains at least $t$ points of $S$. -/
def IsRichFlat (S : Finset V) (t : ℝ) (Λ : AffineSubspace F V) : Prop :=
  t ≤ (flatPointCount S Λ : ℝ)

/-- Definitional unfolding of `AffineSubspace.IsRichFlat`. -/
theorem isRichFlat_def (S : Finset V) (t : ℝ) (Λ : AffineSubspace F V) :
    Λ.IsRichFlat S t = (t ≤ (flatPointCount S Λ : ℝ)) := rfl

@[simp, grind =]
theorem isRichFlat_iff {S : Finset V} {t : ℝ} {Λ : AffineSubspace F V} :
    Λ.IsRichFlat S t ↔ t ≤ (flatPointCount S Λ : ℝ) := Iff.rfl

/-- An affine subspace $\Lambda \subseteq V$ is $t$-poor with respect to $S \subseteq V$ if it
contains strictly fewer than $t$ points of $S$. -/
def IsPoorFlat (S : Finset V) (t : ℝ) (Λ : AffineSubspace F V) : Prop :=
  (flatPointCount S Λ : ℝ) < t

/-- Definitional unfolding of `AffineSubspace.IsPoorFlat`. -/
theorem isPoorFlat_def (S : Finset V) (t : ℝ) (Λ : AffineSubspace F V) :
    Λ.IsPoorFlat S t = ((flatPointCount S Λ : ℝ) < t) := rfl

@[simp, grind =]
theorem isPoorFlat_iff {S : Finset V} {t : ℝ} {Λ : AffineSubspace F V} :
    Λ.IsPoorFlat S t ↔ (flatPointCount S Λ : ℝ) < t := Iff.rfl

/-- Negating $t$-richness of an affine flat is equivalent to $t$-poorness. -/
theorem not_isRichFlat_iff_isPoorFlat {S : Finset V} {t : ℝ} {Λ : AffineSubspace F V} :
    ¬ Λ.IsRichFlat S t ↔ Λ.IsPoorFlat S t := by
  rw [isRichFlat_iff, isPoorFlat_iff, not_le]

/-- Negating $t$-poorness of an affine flat is equivalent to $t$-richness. -/
theorem not_isPoorFlat_iff_isRichFlat {S : Finset V} {t : ℝ} {Λ : AffineSubspace F V} :
    ¬ Λ.IsPoorFlat S t ↔ Λ.IsRichFlat S t := by
  rw [isPoorFlat_iff, isRichFlat_iff, not_lt]

end AffineSubspace

end PointCountsAndIncidences

section FlatFinsetDefs

namespace AffineSubspace

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V] [Fintype V]

variable (F V) in
/-- The finite set of all affine $k$-flats in a finite left vector space $V$ over a division ring
$F$. -/
noncomputable def flatFinset (k : ℕ) : Finset (AffineSubspace F V) := by
  classical exact Finset.univ.filter (fun Λ : AffineSubspace F V ↦ Λ.IsFlatOfDim k)

variable (F V) in
/-- Characterization of `AffineSubspace.flatFinset` as `Finset.univ.filter`. -/
theorem flatFinset_def (k : ℕ) [DecidablePred fun Λ : AffineSubspace F V ↦ Λ.IsFlatOfDim k] :
    flatFinset F V k = Finset.univ.filter (fun Λ : AffineSubspace F V ↦ Λ.IsFlatOfDim k) := by
  unfold flatFinset
  apply Finset.filter_congr_decidable

@[simp, grind =]
theorem mem_flatFinset {k : ℕ} {Λ : AffineSubspace F V} :
    Λ ∈ flatFinset F V k ↔ Λ.IsFlatOfDim k := by
  classical simp [flatFinset_def, isFlatOfDim_iff]

variable (F V) in
/-- The finite set of all $t$-rich affine $\ell$-flats in $V$ with respect to $S \subseteq V$. -/
noncomputable def richFlatFinset (ℓ : ℕ) (S : Finset V) (t : ℝ) : Finset (AffineSubspace F V) := by
  classical exact (flatFinset F V ℓ).filter (·.IsRichFlat S t)

variable (F V) in
/-- Characterization of `AffineSubspace.richFlatFinset` as a filtered subset of `flatFinset`. -/
theorem richFlatFinset_def (ℓ : ℕ) (S : Finset V) (t : ℝ)
    [DecidablePred fun Λ : AffineSubspace F V ↦ Λ.IsRichFlat S t] :
    richFlatFinset F V ℓ S t = (flatFinset F V ℓ).filter (·.IsRichFlat S t) := by
  unfold richFlatFinset
  apply Finset.filter_congr_decidable

@[simp, grind =]
theorem mem_richFlatFinset {ℓ : ℕ} {S : Finset V} {t : ℝ} {Λ : AffineSubspace F V} :
    Λ ∈ richFlatFinset F V ℓ S t ↔ Λ.IsFlatOfDim ℓ ∧ Λ.IsRichFlat S t := by
  classical rw [richFlatFinset_def, Finset.mem_filter, mem_flatFinset]

variable (F V) in
/-- The finite set of all $t$-poor affine $\ell$-flats in $V$ with respect to $S \subseteq V$. -/
noncomputable def poorFlatFinset (ℓ : ℕ) (S : Finset V) (t : ℝ) : Finset (AffineSubspace F V) := by
  classical exact (flatFinset F V ℓ).filter (·.IsPoorFlat S t)

variable (F V) in
/-- Characterization of `AffineSubspace.poorFlatFinset` as a filtered subset of `flatFinset`. -/
theorem poorFlatFinset_def (ℓ : ℕ) (S : Finset V) (t : ℝ)
    [DecidablePred fun Λ : AffineSubspace F V ↦ Λ.IsPoorFlat S t] :
    poorFlatFinset F V ℓ S t = (flatFinset F V ℓ).filter (·.IsPoorFlat S t) := by
  unfold poorFlatFinset
  apply Finset.filter_congr_decidable

@[simp, grind =]
theorem mem_poorFlatFinset {ℓ : ℕ} {S : Finset V} {t : ℝ} {Λ : AffineSubspace F V} :
    Λ ∈ poorFlatFinset F V ℓ S t ↔ Λ.IsFlatOfDim ℓ ∧ Λ.IsPoorFlat S t := by
  classical rw [poorFlatFinset_def, Finset.mem_filter, mem_flatFinset]

theorem richFlatFinset_subset_flatFinset (ℓ : ℕ) (S : Finset V) (t : ℝ) :
    richFlatFinset F V ℓ S t ⊆ flatFinset F V ℓ :=
  fun _ hΛ ↦ mem_flatFinset.mpr (mem_richFlatFinset.mp hΛ).1

theorem poorFlatFinset_subset_flatFinset (ℓ : ℕ) (S : Finset V) (t : ℝ) :
    poorFlatFinset F V ℓ S t ⊆ flatFinset F V ℓ :=
  fun _ hΛ ↦ mem_flatFinset.mpr (mem_poorFlatFinset.mp hΛ).1

theorem card_richFlatFinset_add_card_poorFlatFinset (ℓ : ℕ) (S : Finset V) (t : ℝ) :
    (richFlatFinset F V ℓ S t).card + (poorFlatFinset F V ℓ S t).card =
      (flatFinset F V ℓ).card := by
  classical
  rw [richFlatFinset_def, poorFlatFinset_def]
  have heq :
      (flatFinset F V ℓ).filter (·.IsPoorFlat S t) =
        (flatFinset F V ℓ).filter (fun Λ ↦ ¬ Λ.IsRichFlat S t) := by
    ext Λ
    simp only [Finset.mem_filter, not_isRichFlat_iff_isPoorFlat]
  rw [heq]
  exact Finset.card_filter_add_card_filter_not _

/-- Distinct-pair codegree at $k = 0$: no affine $0$-flat contains two distinct points
$p_1 \ne p_2$. -/
theorem card_filter_mem_and_mem_flatFinset_zero {p₁ p₂ : V} (hp : p₁ ≠ p₂)
    [DecidablePred fun Λ : AffineSubspace F V ↦ p₁ ∈ Λ ∧ p₂ ∈ Λ] :
    ((flatFinset F V 0).filter (fun Λ ↦ p₁ ∈ Λ ∧ p₂ ∈ Λ)).card = 0 := by
  classical
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro Λ hΛ ⟨hp₁, hp₂⟩
  rw [mem_flatFinset, isFlatOfDim_zero_iff_exists_singleton] at hΛ
  obtain ⟨v, rfl⟩ := hΛ
  exact hp ((eq_of_mem_singleton hp₁).trans (eq_of_mem_singleton hp₂).symm)

end AffineSubspace

end FlatFinsetDefs

section FlatEnumerationFintype

namespace AffineSubspace

variable {F V : Type*} [DivisionRing F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]

/-- Every affine $k$-flat $\Lambda$ in a finite vector space $V$ over a finite division ring $F$
contains exactly $|F|^k$ points. -/
theorem flatPointCount_univ {k : ℕ} {Λ : AffineSubspace F V} (hΛ : Λ.IsFlatOfDim k) :
    flatPointCount Finset.univ Λ = Fintype.card F ^ k := by
  classical
  obtain ⟨⟨p, hp⟩, hdim⟩ := hΛ
  rw [flatPointCount_def]
  have hbij :
      (Finset.univ.filter (· ∈ Λ)).card = (Finset.univ.filter (· ∈ Λ.direction)).card := by
    refine Finset.card_bij' (fun x _ ↦ x - p) (fun w _ ↦ w + p) ?_ ?_
      (fun x _ ↦ sub_add_cancel x p) (fun w _ ↦ add_sub_cancel_right w p)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact vsub_mem_direction hx hp
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      simpa [vadd_eq_add] using vadd_mem_of_mem_direction hw hp
  rw [hbij, ← Fintype.card_subtype, Module.card_eq_pow_finrank (K := F) (V := Λ.direction), hdim]

/-- For any submodule $W \le V$, the number of nonempty affine subspaces $\Lambda \subseteq V$
whose direction equals $W$ is $|F|^{\dim_F V - \dim_F W}$. -/
theorem card_filter_nonempty_and_direction_eq (W : Submodule F V)
    [DecidablePred fun Λ : AffineSubspace F V ↦ (Λ : Set V).Nonempty ∧ Λ.direction = W] :
    (Finset.univ.filter
      (fun Λ : AffineSubspace F V ↦ (Λ : Set V).Nonempty ∧ Λ.direction = W)).card =
      Fintype.card F ^ (Module.finrank F V - Module.finrank F W) := by
  classical
  rw [Finset.filter_congr_decidable, ← Fintype.card_subtype,
    Fintype.card_congr (flatWithDirectionEquivQuotient W),
    Module.card_eq_pow_finrank (K := F) (V := V ⧸ W)]
  have hq := Submodule.finrank_quotient_add_finrank W
  congr 1
  omega

variable (F V) in
/-- Total count of affine $k$-flats in a finite left vector space $V$ over a finite division ring
$F$: $|\mathcal{F}_k(V)| = |F|^{\dim_F V - k} \binom{\dim_F V}{k}_{|F|}$. -/
theorem card_flatFinset (k : ℕ) :
    (flatFinset F V k).card =
      Fintype.card F ^ (Module.finrank F V - k) *
        qBinom (Fintype.card F) (Module.finrank F V) k := by
  classical
  set G := Finset.univ.filter (fun W : Submodule F V ↦ Module.finrank F W = k)
  set fib := fun W : Submodule F V ↦
    Finset.univ.filter (fun Λ : AffineSubspace F V ↦ (Λ : Set V).Nonempty ∧ Λ.direction = W)
  have hpart : flatFinset F V k = G.biUnion fib := by
    ext Λ
    simp only [mem_flatFinset, isFlatOfDim_iff, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, G, fib]
    exact ⟨fun ⟨hne, hdim⟩ ↦ ⟨Λ.direction, hdim, hne, rfl⟩,
      fun ⟨W, hdim, hne, hdir⟩ ↦ ⟨hne, hdir.symm ▸ hdim⟩⟩
  have hdisj : (G : Set (Submodule F V)).PairwiseDisjoint fib := by
    intro W₁ _ W₂ _ hne
    refine Finset.disjoint_left.mpr fun Λ h₁ h₂ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, fib] at h₁ h₂
    exact hne (h₁.2.symm.trans h₂.2)
  have hsum : ∑ W ∈ G, (fib W).card = ∑ _W ∈ G, Fintype.card F ^ (Module.finrank F V - k) := by
    refine Finset.sum_congr rfl fun W hW ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, G] at hW
    rw [card_filter_nonempty_and_direction_eq W, hW]
  rw [hpart, Finset.card_biUnion hdisj, hsum, Finset.sum_const, smul_eq_mul,
    Submodule.card_finrank_eq k, mul_comm]

/-- Point-degree of the affine $k$-flat family: for any point $p \in V$ and any $k \in \mathbb{N}$,
the number of affine $k$-flats containing $p$ is $\binom{\dim_F V}{k}_{|F|}$. -/
theorem card_filter_mem_flatFinset (p : V) (k : ℕ)
    [DecidablePred fun Λ : AffineSubspace F V ↦ p ∈ Λ] :
    ((flatFinset F V k).filter (fun Λ ↦ p ∈ Λ)).card =
      qBinom (Fintype.card F) (Module.finrank F V) k := by
  classical
  rw [Finset.filter_congr_decidable, ← Submodule.card_finrank_eq (F := F) (V := V) k]
  refine Finset.card_bij' (fun Λ _ ↦ Λ.direction) (fun W _ ↦ mk' p W) ?_ ?_
    (fun Λ hΛ ↦ mk'_eq (Finset.mem_filter.mp hΛ).2) (fun W _ ↦ direction_mk' p W)
  · intro Λ hΛ
    simp only [Finset.mem_filter, mem_flatFinset, isFlatOfDim_iff, Finset.mem_univ,
      true_and] at hΛ ⊢
    exact hΛ.1.2
  · intro W hW
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_flatFinset,
      isFlatOfDim_mk'] at hW ⊢
    exact ⟨hW, self_mem_mk' p W⟩

/-- Total incidences between any finite point set $S \subseteq V$ and the full family
`flatFinset F V k` of affine $k$-flats equals $|S| \binom{\dim_F V}{k}_{|F|}$. -/
theorem pointFlatIncidences_flatFinset (S : Finset V) (k : ℕ) :
    pointFlatIncidences S (flatFinset F V k) =
      S.card * qBinom (Fintype.card F) (Module.finrank F V) k := by
  classical
  rw [pointFlatIncidences_eq_sum_points]
  simp [card_filter_mem_flatFinset]

/-- Distinct-pair codegree for $k \ge 1$: for any two distinct points $p_1 \ne p_2$ in $V$, the
number of affine $k$-flats containing both $p_1$ and $p_2$ is
$\binom{\dim_F V - 1}{k - 1}_{|F|}$. -/
theorem card_filter_mem_and_mem_flatFinset {p₁ p₂ : V} (hp : p₁ ≠ p₂) {k : ℕ} (hk : 1 ≤ k)
    [DecidablePred fun Λ : AffineSubspace F V ↦ p₁ ∈ Λ ∧ p₂ ∈ Λ] :
    ((flatFinset F V k).filter (fun Λ ↦ p₁ ∈ Λ ∧ p₂ ∈ Λ)).card =
      qBinom (Fintype.card F) (Module.finrank F V - 1) (k - 1) := by
  classical
  rw [Finset.filter_congr_decidable]
  set L : Submodule F V := F ∙ (p₂ - p₁)
  have hdimL : Module.finrank F L = 1 := finrank_span_singleton (sub_ne_zero.mpr hp.symm)
  have hbij :
      ((flatFinset F V k).filter (fun Λ ↦ p₁ ∈ Λ ∧ p₂ ∈ Λ)).card =
        (Finset.univ.filter (fun W : Submodule F V ↦
          L ≤ W ∧ W ≤ (⊤ : Submodule F V) ∧
            Module.finrank F W = Module.finrank F L + (k - 1))).card := by
    refine Finset.card_bij' (fun Λ _ ↦ Λ.direction) (fun W _ ↦ mk' p₁ W) ?_ ?_
      (fun Λ hΛ ↦ mk'_eq (Finset.mem_filter.mp hΛ).2.1) (fun W _ ↦ direction_mk' p₁ W)
    · intro Λ hΛ
      simp only [Finset.mem_filter, mem_flatFinset, isFlatOfDim_iff, Finset.mem_univ,
        true_and] at hΛ ⊢
      exact ⟨(Submodule.span_singleton_le_iff_mem (p₂ - p₁) Λ.direction).mpr
        (vsub_mem_direction hΛ.2.2 hΛ.2.1), le_top, by rw [hdimL, hΛ.1.2]; omega⟩
    · intro W hW
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_flatFinset,
        isFlatOfDim_mk'] at hW ⊢
      exact ⟨by rw [hW.2.2, hdimL]; omega, self_mem_mk' p₁ W,
        mem_mk'.mpr ((Submodule.span_singleton_le_iff_mem (p₂ - p₁) W).mp hW.1)⟩
  rw [hbij, Submodule.card_le_and_le_and_finrank_eq (u := L) (a := ⊤) le_top (k - 1),
    finrank_top, hdimL]

end AffineSubspace

end FlatEnumerationFintype

section FlatEnumerationNatCard

namespace AffineSubspace

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- `Nat.card` of nonempty affine subspaces $\Lambda \subseteq V$ with direction $W \le V$ over a
finite division ring $F$. -/
theorem natCard_nonempty_and_direction_eq (W : Submodule F V) :
    Nat.card {Λ : AffineSubspace F V // (Λ : Set V).Nonempty ∧ Λ.direction = W} =
      Nat.card F ^ (Module.finrank F V - Module.finrank F W) := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype F
  cases nonempty_fintype V
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter_nonempty_and_direction_eq W,
    Nat.card_eq_fintype_card]

variable (F V) in
/-- `Nat.card` of affine $k$-flats in a finite-dimensional left vector space $V$ over a finite
division ring $F$. -/
theorem natCard_isFlatOfDim (k : ℕ) :
    Nat.card {Λ : AffineSubspace F V // Λ.IsFlatOfDim k} =
      Nat.card F ^ (Module.finrank F V - k) *
        qBinom (Nat.card F) (Module.finrank F V) k := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype F
  cases nonempty_fintype V
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← flatFinset_def, card_flatFinset,
    Nat.card_eq_fintype_card]

/-- `Nat.card` of affine $k$-flats containing a fixed point $p \in V$ over a finite division ring
$F$. -/
theorem natCard_isFlatOfDim_and_mem (p : V) (k : ℕ) :
    Nat.card {Λ : AffineSubspace F V // Λ.IsFlatOfDim k ∧ p ∈ Λ} =
      qBinom (Nat.card F) (Module.finrank F V) k := by
  rw [Nat.card_congr (flatThroughPointEquivSubmodule p k), Submodule.natCard_finrank_eq k]

/-- `Nat.card` of affine $0$-flats containing two distinct points $p_1 \ne p_2$ vanishes. -/
theorem natCard_isFlatOfDim_zero_and_mem_and_mem {p₁ p₂ : V} (hp : p₁ ≠ p₂) :
    Nat.card {Λ : AffineSubspace F V // Λ.IsFlatOfDim 0 ∧ p₁ ∈ Λ ∧ p₂ ∈ Λ} = 0 := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  classical
  have hsub :
      Fintype.card {Λ : AffineSubspace F V // Λ.IsFlatOfDim 0 ∧ p₁ ∈ Λ ∧ p₂ ∈ Λ} =
        ((flatFinset F V 0).filter (fun Λ ↦ p₁ ∈ Λ ∧ p₂ ∈ Λ)).card := by
    rw [flatFinset_def, Finset.filter_filter, Fintype.card_subtype]
  rw [Nat.card_eq_fintype_card, hsub, card_filter_mem_and_mem_flatFinset_zero hp]

/-- `Nat.card` of affine $k$-flats ($k \ge 1$) containing two distinct points $p_1 \ne p_2$ in
$V$. -/
theorem natCard_isFlatOfDim_and_mem_and_mem {p₁ p₂ : V} (hp : p₁ ≠ p₂) {k : ℕ} (hk : 1 ≤ k) :
    Nat.card {Λ : AffineSubspace F V // Λ.IsFlatOfDim k ∧ p₁ ∈ Λ ∧ p₂ ∈ Λ} =
      qBinom (Nat.card F) (Module.finrank F V - 1) (k - 1) := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype F
  cases nonempty_fintype V
  classical
  have hsub :
      Fintype.card {Λ : AffineSubspace F V // Λ.IsFlatOfDim k ∧ p₁ ∈ Λ ∧ p₂ ∈ Λ} =
        ((flatFinset F V k).filter (fun Λ ↦ p₁ ∈ Λ ∧ p₂ ∈ Λ)).card := by
    rw [flatFinset_def, Finset.filter_filter, Fintype.card_subtype]
  rw [Nat.card_eq_fintype_card, hsub, card_filter_mem_and_mem_flatFinset hp hk,
    Nat.card_eq_fintype_card]

end AffineSubspace

end FlatEnumerationNatCard

section FiniteCantelli

namespace Finset

private lemma sum_sub_mean_eq_zero {α : Type*} (A : Finset α) (hA : A.Nonempty) (x : α → ℝ) :
    ∑ a ∈ A, (x a - (∑ b ∈ A, x b) / (A.card : ℝ)) = 0 := by
  have hcard : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard, sub_self]

private lemma sum_sq_ge_sq_sum_div_card {α : Type*} (C : Finset α) (y : α → ℝ) :
    (∑ a ∈ C, y a) ^ 2 ≤ (C.card : ℝ) * ∑ a ∈ C, y a ^ 2 := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simp
  · have hpos : (0 : ℝ) < C.card := Nat.cast_pos.mpr hC.card_pos
    set c := (∑ a ∈ C, y a) / (C.card : ℝ)
    have hnonneg : 0 ≤ ∑ a ∈ C, (y a - c) ^ 2 := Finset.sum_nonneg fun a _ ↦ sq_nonneg (y a - c)
    have hexp :
        ∑ a ∈ C, (y a - c) ^ 2 = (∑ a ∈ C, y a ^ 2) - (∑ a ∈ C, y a) ^ 2 / (C.card : ℝ) := by
      have h1 : ∀ a, (y a - c) ^ 2 = y a ^ 2 - 2 * c * y a + c ^ 2 := fun a ↦ by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul]
      dsimp [c]
      field_simp [hpos.ne']
      ring
    rw [hexp, sub_nonneg, div_le_iff₀ hpos] at hnonneg
    linarith

/-- **Finite Cantelli Lower-Tail Inequality (Product Form)**: for any nonempty finite set $A$,
real-valued function $x : \alpha \to \mathbb{R}$ with mean $\mu = (\sum_{a \in A} x(a)) / |A|$ and
second central moment $M_2 = \sum_{a \in A} (x(a) - \mu)^2$, and real deviation $t \ge 0$,
$|\{a \in A \mid x(a) \le \mu - t\}| \cdot (M_2 / |A| + t^2) \le M_2$. -/
theorem card_filter_mul_le_cantelli {α : Type*} (A : Finset α) (hA : A.Nonempty) (x : α → ℝ)
    {t : ℝ} (ht : 0 ≤ t)
    [DecidablePred fun a : α ↦ x a ≤ (∑ b ∈ A, x b) / (A.card : ℝ) - t] :
    ((A.filter (fun a ↦ x a ≤ (∑ b ∈ A, x b) / (A.card : ℝ) - t)).card : ℝ) *
      (((∑ a ∈ A, (x a - (∑ b ∈ A, x b) / (A.card : ℝ)) ^ 2) / (A.card : ℝ)) + t ^ 2) ≤
      ∑ a ∈ A, (x a - (∑ b ∈ A, x b) / (A.card : ℝ)) ^ 2 := by
  set B₀ := A.filter (fun a ↦ x a ≤ (∑ b ∈ A, x b) / (A.card : ℝ) - t)
  set μ := (∑ b ∈ A, x b) / (A.card : ℝ)
  set M₂ := ∑ a ∈ A, (x a - μ) ^ 2
  classical
  set B := A.filter (fun a ↦ x a ≤ μ - t)
  set C := A.filter (fun a ↦ ¬ x a ≤ μ - t)
  have hB₀ : B₀ = B := by
    ext a
    simp [B₀, B, μ]
  rw [hB₀]
  have hApos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
  have hcard : (B.card : ℝ) + (C.card : ℝ) = (A.card : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := A) (p := fun a ↦ x a ≤ μ - t)
  have hsum_split : (∑ a ∈ B, (x a - μ)) + (∑ a ∈ C, (x a - μ)) = 0 := by
    rw [Finset.sum_filter_add_sum_filter_not]
    exact sum_sub_mean_eq_zero A hA x
  have hM₂_split : (∑ a ∈ B, (x a - μ) ^ 2) + (∑ a ∈ C, (x a - μ) ^ 2) = M₂ :=
    Finset.sum_filter_add_sum_filter_not A (fun a ↦ x a ≤ μ - t) (fun a ↦ (x a - μ) ^ 2)
  have hB_lin : (B.card : ℝ) * t ≤ ∑ a ∈ B, (μ - x a) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun a ha ↦ by linarith [(Finset.mem_filter.mp ha).2]
  have hB_sq : (B.card : ℝ) * t ^ 2 ≤ ∑ a ∈ B, (x a - μ) ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    have hdiff : t ≤ μ - x a := by linarith [(Finset.mem_filter.mp ha).2]
    calc t ^ 2 ≤ (μ - x a) ^ 2 := pow_le_pow_left₀ ht hdiff 2
      _ = (x a - μ) ^ 2 := by ring
  have hC_sum : (B.card : ℝ) * t ≤ ∑ a ∈ C, (x a - μ) := by
    have hneg : ∑ a ∈ B, (μ - x a) = -∑ a ∈ B, (x a - μ) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    linarith
  have hC_cs : ((B.card : ℝ) * t) ^ 2 ≤ (C.card : ℝ) * ∑ a ∈ C, (x a - μ) ^ 2 :=
    (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) ht) hC_sum 2).trans
      (sum_sq_ge_sq_sum_div_card C (fun a ↦ x a - μ))
  have hcomb : (B.card : ℝ) * (A.card : ℝ) * t ^ 2 ≤ (C.card : ℝ) * M₂ := by
    calc (B.card : ℝ) * (A.card : ℝ) * t ^ 2
        = ((B.card : ℝ) * t) ^ 2 + (C.card : ℝ) * ((B.card : ℝ) * t ^ 2) := by
          rw [← hcard]; ring
      _ ≤ (C.card : ℝ) * (∑ a ∈ C, (x a - μ) ^ 2) + (C.card : ℝ) * (∑ a ∈ B, (x a - μ) ^ 2) :=
          add_le_add hC_cs (mul_le_mul_of_nonneg_left hB_sq (Nat.cast_nonneg _))
      _ = (C.card : ℝ) * M₂ := by rw [← mul_add, add_comm, hM₂_split]
  have hmulA :
      ((B.card : ℝ) * (M₂ / (A.card : ℝ) + t ^ 2)) * (A.card : ℝ) ≤ M₂ * (A.card : ℝ) := by
    have hident :
        ((B.card : ℝ) * (M₂ / (A.card : ℝ) + t ^ 2)) * (A.card : ℝ) =
          (B.card : ℝ) * M₂ + (B.card : ℝ) * (A.card : ℝ) * t ^ 2 := by field_simp [hApos.ne']
    rw [hident]
    calc (B.card : ℝ) * M₂ + (B.card : ℝ) * (A.card : ℝ) * t ^ 2
        ≤ (B.card : ℝ) * M₂ + (C.card : ℝ) * M₂ := add_le_add_right hcomb _
      _ = M₂ * (A.card : ℝ) := by rw [← add_mul, hcard, mul_comm]
  exact le_of_mul_le_mul_right hmulA hApos

/-- **Finite Cantelli Lower-Tail Inequality (Ratio Form)**: for any nonempty finite set $A$,
real-valued function $x : \alpha \to \mathbb{R}$ with mean $\mu = (\sum_{a \in A} x(a)) / |A|$ and
second central moment $M_2 = \sum_{a \in A} (x(a) - \mu)^2$, and strictly positive deviation
$t > 0$,
$|\{a \in A \mid x(a) \le \mu - t\}| \le |A| \cdot \frac{M_2 / |A|}{M_2 / |A| + t^2}$. -/
theorem card_filter_le_cantelli {α : Type*} (A : Finset α) (hA : A.Nonempty) (x : α → ℝ)
    {t : ℝ} (ht : 0 < t)
    [DecidablePred fun a : α ↦ x a ≤ (∑ b ∈ A, x b) / (A.card : ℝ) - t] :
    ((A.filter (fun a ↦ x a ≤ (∑ b ∈ A, x b) / (A.card : ℝ) - t)).card : ℝ) ≤
      (A.card : ℝ) *
        (((∑ a ∈ A, (x a - (∑ b ∈ A, x b) / (A.card : ℝ)) ^ 2) / (A.card : ℝ)) /
          (((∑ a ∈ A, (x a - (∑ b ∈ A, x b) / (A.card : ℝ)) ^ 2) / (A.card : ℝ)) + t ^ 2)) := by
  have hApos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
  have hM₂_nn : 0 ≤ ∑ a ∈ A, (x a - (∑ b ∈ A, x b) / (A.card : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hden_pos :
      0 < (∑ a ∈ A, (x a - (∑ b ∈ A, x b) / (A.card : ℝ)) ^ 2) / (A.card : ℝ) + t ^ 2 :=
    add_pos_of_nonneg_of_pos (div_nonneg hM₂_nn hApos.le) (sq_pos_of_pos ht)
  rw [← mul_div_assoc, mul_div_cancel₀ _ hApos.ne', le_div_iff₀ hden_pos]
  exact card_filter_mul_le_cantelli A hA x ht.le

end Finset

end FiniteCantelli

section VarianceAndPoorFlatBounds

namespace AffineSubspace

private lemma natCast_qBinom (q n k : ℕ) :
    ((qBinom q n k : ℕ) : ℝ) = qBinom (q : ℝ) n k :=
  RingHom.map_qBinom (Nat.castRingHom ℝ) q n k

private lemma qBinom_natCast_nonneg (q n k : ℕ) : 0 ≤ qBinom (q : ℝ) n k := by
  rw [← natCast_qBinom]
  exact Nat.cast_nonneg _

private lemma zpow_sub_mul_pow_cancel {q : ℝ} (hq : q ≠ 0) {k n : ℕ} (hk : k ≤ n) :
    q ^ ((k : ℤ) - (n : ℤ)) * q ^ (n - k) = 1 := by
  rw [← zpow_natCast, ← zpow_add₀ hq, show (k : ℤ) - (n : ℤ) + ((n - k : ℕ) : ℤ) = 0 by omega,
    zpow_zero]

private lemma zpow_neg_mul_pow_eq_zpow_sub {q : ℝ} (hq : q ≠ 0) (k n : ℕ) :
    q ^ (-(n : ℤ)) * q ^ k = q ^ ((k : ℤ) - (n : ℤ)) := by
  rw [← zpow_natCast, ← zpow_add₀ hq]
  congr 1
  omega

section FintypeAmbient

variable {F V : Type*} [DivisionRing F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]

private lemma card_F_pos : (0 : ℝ) < (Fintype.card F : ℝ) :=
  Nat.cast_pos.mpr Fintype.card_pos

private lemma sum_flatFinset_flatPointCount_sq (S : Finset V) (k : ℕ) :
    ∑ Λ ∈ flatFinset F V k, (flatPointCount S Λ : ℝ) ^ 2 =
      (S.card : ℝ) * qBinom (Fintype.card F : ℝ) (Module.finrank F V) k +
        (S.card : ℝ) * ((S.card : ℝ) - 1) *
          (if k = 0 then 0 else qBinom (Fintype.card F : ℝ) (Module.finrank F V - 1) (k - 1)) := by
  classical
  have hsq : ∀ Λ : AffineSubspace F V,
      (flatPointCount S Λ : ℝ) ^ 2 =
        ∑ p₁ ∈ S, ∑ p₂ ∈ S, (if p₁ ∈ Λ ∧ p₂ ∈ Λ then (1 : ℝ) else 0) := fun Λ ↦ by
    have hc : (flatPointCount S Λ : ℝ) = ∑ p ∈ S, (if p ∈ Λ then (1 : ℝ) else 0) := by
      rw [flatPointCount_def, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs <;> simp
    rw [hc, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
    by_cases h1 : p₁ ∈ Λ <;> by_cases h2 : p₂ ∈ Λ <;> simp [h1, h2]
  simp_rw [hsq]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext p₁; rw [Finset.sum_comm]
  have hinner : ∀ p₁ ∈ S,
      ∑ p₂ ∈ S, ∑ Λ ∈ flatFinset F V k, (if p₁ ∈ Λ ∧ p₂ ∈ Λ then (1 : ℝ) else 0) =
        qBinom (Fintype.card F : ℝ) (Module.finrank F V) k +
          ((S.card : ℝ) - 1) *
            (if k = 0 then 0
              else qBinom (Fintype.card F : ℝ) (Module.finrank F V - 1) (k - 1)) := by
    intro p₁ hp₁
    rw [← Finset.add_sum_erase S _ hp₁]
    have hdiag :
        ∑ Λ ∈ flatFinset F V k, (if p₁ ∈ Λ ∧ p₁ ∈ Λ then (1 : ℝ) else 0) =
          qBinom (Fintype.card F : ℝ) (Module.finrank F V) k := by
      have heq : (∑ Λ ∈ flatFinset F V k, (if p₁ ∈ Λ ∧ p₁ ∈ Λ then (1 : ℝ) else 0)) =
          (((flatFinset F V k).filter (fun Λ ↦ p₁ ∈ Λ)).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun Λ _ ↦ by by_cases h : p₁ ∈ Λ <;> simp [h]
      rw [heq, card_filter_mem_flatFinset, natCast_qBinom]
    have hoff :
        ∑ p₂ ∈ S.erase p₁, ∑ Λ ∈ flatFinset F V k, (if p₁ ∈ Λ ∧ p₂ ∈ Λ then (1 : ℝ) else 0) =
          ((S.card : ℝ) - 1) *
            (if k = 0 then 0
              else qBinom (Fintype.card F : ℝ) (Module.finrank F V - 1) (k - 1)) := by
      have hterm : ∀ p₂ ∈ S.erase p₁,
          ∑ Λ ∈ flatFinset F V k, (if p₁ ∈ Λ ∧ p₂ ∈ Λ then (1 : ℝ) else 0) =
            if k = 0 then 0
            else qBinom (Fintype.card F : ℝ) (Module.finrank F V - 1) (k - 1) := by
        intro p₂ hp₂
        have hne : p₁ ≠ p₂ := (Finset.ne_of_mem_erase hp₂).symm
        have heq : (∑ Λ ∈ flatFinset F V k, (if p₁ ∈ Λ ∧ p₂ ∈ Λ then (1 : ℝ) else 0)) =
            (((flatFinset F V k).filter (fun Λ ↦ p₁ ∈ Λ ∧ p₂ ∈ Λ)).card : ℝ) := by
          rw [Finset.card_filter, Nat.cast_sum]
          exact Finset.sum_congr rfl fun Λ _ ↦ by by_cases h : p₁ ∈ Λ ∧ p₂ ∈ Λ <;> simp [h]
        rw [heq]
        rcases eq_or_ne k 0 with rfl | hk0
        · simp [card_filter_mem_and_mem_flatFinset_zero hne]
        · simp [hk0, card_filter_mem_and_mem_flatFinset hne (Nat.one_le_iff_ne_zero.mpr hk0),
            natCast_qBinom]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem hp₁, Nat.cast_sub (Finset.card_pos.mpr ⟨p₁, hp₁⟩), Nat.cast_one]
    rw [hdiag, hoff]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  ring

/-- **Exact Point–Flat Variance Identity**: in a finite left vector space $V$ of dimension
$n = \dim_F V$ over a finite division ring $F$ of cardinality $q = |F|$, for every $k \le n$ and
every finite subset $S \subseteq V$,
$\sum_{\Lambda \in \mathcal{F}_k(V)} (|S \cap \Lambda| - q^{k - n} |S|)^2 =
q^k \binom{n - 1}{k}_q |S| (1 - q^{-n} |S|)$. -/
theorem sum_flatFinset_flatPointCount_sub_sq (S : Finset V) {k : ℕ}
    (hk : k ≤ Module.finrank F V) :
    ∑ Λ ∈ flatFinset F V k,
      ((flatPointCount S Λ : ℝ) -
        (Fintype.card F : ℝ) ^ ((k : ℤ) - (Module.finrank F V : ℤ)) * (S.card : ℝ)) ^ 2 =
      (Fintype.card F : ℝ) ^ k *
        qBinom (Fintype.card F : ℝ) (Module.finrank F V - 1) k * (S.card : ℝ) *
        (1 - (Fintype.card F : ℝ) ^ (-(Module.finrank F V : ℤ)) * (S.card : ℝ)) := by
  set qn := Fintype.card F
  set q : ℝ := (qn : ℝ)
  set n := Module.finrank F V
  set m : ℝ := (S.card : ℝ)
  set μ : ℝ := q ^ ((k : ℤ) - (n : ℤ)) * m
  have hq : 0 < q := card_F_pos
  have hsum1 : ∑ Λ ∈ flatFinset F V k, (flatPointCount S Λ : ℝ) = m * qBinom q n k := by
    rw [← Nat.cast_sum, ← pointFlatIncidences_def, pointFlatIncidences_flatFinset,
      Nat.cast_mul, natCast_qBinom]
  have hNμ : ((flatFinset F V k).card : ℝ) * μ = m * qBinom q n k := by
    rw [card_flatFinset, Nat.cast_mul, Nat.cast_pow, natCast_qBinom]
    dsimp [μ]
    calc (q ^ (n - k) * qBinom q n k) * (q ^ ((k : ℤ) - (n : ℤ)) * m)
        = (q ^ ((k : ℤ) - (n : ℤ)) * q ^ (n - k)) * (m * qBinom q n k) := by ring
      _ = m * qBinom q n k := by rw [zpow_sub_mul_pow_cancel hq.ne' hk, one_mul]
  have hvar_expand :
      ∑ Λ ∈ flatFinset F V k, ((flatPointCount S Λ : ℝ) - μ) ^ 2 =
        (∑ Λ ∈ flatFinset F V k, (flatPointCount S Λ : ℝ) ^ 2) -
          m ^ 2 * q ^ ((k : ℤ) - (n : ℤ)) * qBinom q n k := by
    have h1 : ∀ Λ : AffineSubspace F V,
        ((flatPointCount S Λ : ℝ) - μ) ^ 2 =
          (flatPointCount S Λ : ℝ) ^ 2 - 2 * μ * (flatPointCount S Λ : ℝ) + μ ^ 2 :=
      fun _ ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, hsum1]
    have hNμ2 : ((flatFinset F V k).card : ℝ) * μ ^ 2 =
        m ^ 2 * q ^ ((k : ℤ) - (n : ℤ)) * qBinom q n k := by
      calc ((flatFinset F V k).card : ℝ) * μ ^ 2
          = (((flatFinset F V k).card : ℝ) * μ) * μ := by ring
        _ = (m * qBinom q n k) * (q ^ ((k : ℤ) - (n : ℤ)) * m) := by rw [hNμ]
        _ = m ^ 2 * q ^ ((k : ℤ) - (n : ℤ)) * qBinom q n k := by ring
    have hmid : 2 * μ * (m * qBinom q n k) =
        2 * (m ^ 2 * q ^ ((k : ℤ) - (n : ℤ)) * qBinom q n k) := by dsimp [μ]; ring
    rw [hNμ2, hmid]
    ring
  rw [hvar_expand, sum_flatFinset_flatPointCount_sq]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [↓reduceIte, mul_zero, add_zero, qBinom_zero_right, mul_one, pow_zero, one_mul,
      Nat.cast_zero, zero_sub]
    ring
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hn1 : 1 ≤ n := hk1.trans hk
    simp only [hk0, ↓reduceIte]
    have hpascal_nat := qBinom_succ_succ qn (n - 1) (k - 1)
    have hdual_nat := qBinom_succ_succ_dual qn (n - 1) (k - 1)
    rw [Nat.sub_add_cancel hn1, Nat.sub_add_cancel hk1] at hpascal_nat hdual_nat
    rw [(by omega : n - 1 - (k - 1) = n - k)] at hdual_nat
    have hpascal : qBinom q n k = q ^ k * qBinom q (n - 1) k + qBinom q (n - 1) (k - 1) := by
      dsimp only [q]
      rw [← natCast_qBinom, ← natCast_qBinom, ← natCast_qBinom]
      exact_mod_cast hpascal_nat
    have hdual : qBinom q n k = q ^ (n - k) * qBinom q (n - 1) (k - 1) + qBinom q (n - 1) k := by
      dsimp only [q]
      rw [← natCast_qBinom, ← natCast_qBinom, ← natCast_qBinom]
      exact_mod_cast hdual_nat
    have hquad_coeff :
        q ^ ((k : ℤ) - (n : ℤ)) * qBinom q n k =
          qBinom q (n - 1) (k - 1) + q ^ (-(n : ℤ)) * q ^ k * qBinom q (n - 1) k := by
      rw [hdual, mul_add, ← mul_assoc, zpow_sub_mul_pow_cancel hq.ne' hk, one_mul,
        zpow_neg_mul_pow_eq_zpow_sub hq.ne' k n]
    have hlhs :
        m * qBinom q n k + m * (m - 1) * qBinom q (n - 1) (k - 1) -
          m ^ 2 * q ^ ((k : ℤ) - (n : ℤ)) * qBinom q n k =
          m * (qBinom q n k - qBinom q (n - 1) (k - 1)) +
            m ^ 2 * (qBinom q (n - 1) (k - 1) - q ^ ((k : ℤ) - (n : ℤ)) * qBinom q n k) := by ring
    rw [hlhs, hquad_coeff, hpascal]
    ring

/-- **Lund–Saraf General Poor-Flat Upper Bound**: in a finite left vector space $V$ of dimension
$k = \dim_F V$ over a finite division ring $F$ of cardinality $q = |F|$, for any finite point set
$S \subseteq V$, real parameter $\delta < 1$, and integer $1 \le \ell \le k - 1$, the number of
$(\delta |S| q^{\ell - k})$-poor affine $\ell$-flats is at most
$(1 + |S| q^{\ell - k} (1 - \delta)^2)^{-1} q^{k - \ell} \binom{k}{\ell}_q$. -/
theorem card_poorFlatFinset_le (S : Finset V) {δ : ℝ} (hδ : δ < 1) {ℓ : ℕ}
    (hℓ₁ : 1 ≤ ℓ) (hℓ₂ : ℓ ≤ Module.finrank F V - 1) :
    ((poorFlatFinset F V ℓ S
        (δ * (S.card : ℝ) *
          (Fintype.card F : ℝ) ^ ((ℓ : ℤ) - (Module.finrank F V : ℤ)))).card : ℝ) ≤
      (1 + (S.card : ℝ) *
        (Fintype.card F : ℝ) ^ ((ℓ : ℤ) - (Module.finrank F V : ℤ)) * (1 - δ) ^ 2)⁻¹ *
        (Fintype.card F : ℝ) ^ (Module.finrank F V - ℓ) *
        qBinom (Fintype.card F : ℝ) (Module.finrank F V) ℓ := by
  classical
  set qn := Fintype.card F
  set q : ℝ := (qn : ℝ)
  set k := Module.finrank F V
  set m : ℝ := (S.card : ℝ)
  have hk1 : 1 ≤ k := by omega
  have hℓk : ℓ ≤ k := by omega
  have hq : 0 < q := card_F_pos
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have hemp :
        poorFlatFinset F V ℓ (∅ : Finset V)
          (δ * ((∅ : Finset V).card : ℝ) * q ^ ((ℓ : ℤ) - (k : ℤ))) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro Λ hΛ
      rw [mem_poorFlatFinset, isPoorFlat_iff, flatPointCount_empty] at hΛ
      norm_num at hΛ
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    have hqb : 0 ≤ qBinom q k ℓ := qBinom_natCast_nonneg qn k ℓ
    have hden_nn :
        0 ≤ (1 + ((∅ : Finset V).card : ℝ) * q ^ ((ℓ : ℤ) - (k : ℤ)) * (1 - δ) ^ 2)⁻¹ := by
      simp
    exact mul_nonneg (mul_nonneg hden_nn (pow_nonneg hq.le _)) hqb
  · set A := flatFinset F V ℓ
    have hA_card_nat : A.card = qn ^ (k - ℓ) * qBinom qn k ℓ := card_flatFinset F V ℓ
    have hA_pos_nat : 0 < A.card :=
      hA_card_nat ▸ Nat.mul_pos (Nat.pow_pos Fintype.card_pos) (Nat.qBinom_pos qn hℓk)
    have hA : A.Nonempty := Finset.card_pos.mp hA_pos_nat
    have hA_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA_pos_nat
    have hA_card : (A.card : ℝ) = q ^ (k - ℓ) * qBinom q k ℓ := by
      rw [hA_card_nat, Nat.cast_mul, Nat.cast_pow, natCast_qBinom]
    set x : AffineSubspace F V → ℝ := fun Λ ↦ (flatPointCount S Λ : ℝ)
    set μ : ℝ := m * q ^ ((ℓ : ℤ) - (k : ℤ))
    have hm_pos : 0 < m := Nat.cast_pos.mpr hS.card_pos
    have hμ_pos : 0 < μ := mul_pos hm_pos (zpow_pos hq _)
    have hmean : (∑ Λ ∈ A, x Λ) / (A.card : ℝ) = μ := by
      have hsum : ∑ Λ ∈ A, x Λ = m * qBinom q k ℓ := by
        rw [← Nat.cast_sum, ← pointFlatIncidences_def, pointFlatIncidences_flatFinset,
          Nat.cast_mul, natCast_qBinom]
      rw [hsum, div_eq_iff hA_pos.ne', hA_card]
      dsimp [μ]
      calc m * qBinom q k ℓ
          = m * qBinom q k ℓ * (q ^ ((ℓ : ℤ) - (k : ℤ)) * q ^ (k - ℓ)) := by
            rw [zpow_sub_mul_pow_cancel hq.ne' hℓk, mul_one]
        _ = m * q ^ ((ℓ : ℤ) - (k : ℤ)) * (q ^ (k - ℓ) * qBinom q k ℓ) := by ring
    set t : ℝ := (1 - δ) * μ
    have ht_pos : 0 < t := mul_pos (sub_pos.mpr hδ) hμ_pos
    have hsub_filter :
        poorFlatFinset F V ℓ S (δ * m * q ^ ((ℓ : ℤ) - (k : ℤ))) ⊆
          A.filter (fun Λ ↦ x Λ ≤ (∑ Λ' ∈ A, x Λ') / (A.card : ℝ) - t) := by
      intro Λ hΛ
      rw [mem_poorFlatFinset, isPoorFlat_iff] at hΛ
      refine Finset.mem_filter.mpr ⟨mem_flatFinset.mpr hΛ.1, ?_⟩
      rw [hmean]
      have hpoor : x Λ < δ * μ := by dsimp [x, μ] at hΛ ⊢; linarith [hΛ.2]
      dsimp [t]
      linarith
    have hcard_le_filter :
        ((poorFlatFinset F V ℓ S (δ * m * q ^ ((ℓ : ℤ) - (k : ℤ)))).card : ℝ) ≤
          ((A.filter (fun Λ ↦ x Λ ≤ (∑ Λ' ∈ A, x Λ') / (A.card : ℝ) - t)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub_filter
    have hcantelli := Finset.card_filter_le_cantelli A hA x ht_pos
    set M₂ := ∑ Λ ∈ A, (x Λ - (∑ Λ' ∈ A, x Λ') / (A.card : ℝ)) ^ 2
    have hM₂_eq : M₂ = q ^ ℓ * qBinom q (k - 1) ℓ * m * (1 - q ^ (-(k : ℤ)) * m) := by
      have hμ' : (∑ Λ' ∈ A, x Λ') / (A.card : ℝ) = q ^ ((ℓ : ℤ) - (k : ℤ)) * m := by
        rw [hmean]; dsimp [μ]; ring
      have hcongr : M₂ = ∑ Λ ∈ A, ((flatPointCount S Λ : ℝ) - q ^ ((ℓ : ℤ) - (k : ℤ)) * m) ^ 2 :=
        Finset.sum_congr rfl fun Λ _ ↦ by dsimp only [x]; rw [hμ']
      rw [hcongr]
      exact sum_flatFinset_flatPointCount_sub_sq S hℓk
    have hqbinom_step : q ^ ℓ * qBinom q (k - 1) ℓ ≤ qBinom q k ℓ := by
      have hnat := qBinom_succ_succ qn (k - 1) (ℓ - 1)
      rw [Nat.sub_add_cancel hk1, Nat.sub_add_cancel hℓ₁] at hnat
      have hle_nat : qn ^ ℓ * qBinom qn (k - 1) ℓ ≤ qBinom qn k ℓ := by omega
      dsimp only [q]
      rw [← natCast_qBinom, ← natCast_qBinom]
      exact_mod_cast hle_nat
    have hvar_le_μ : M₂ / (A.card : ℝ) ≤ μ := by
      rw [div_le_iff₀ hA_pos]
      have h1_le : 1 - q ^ (-(k : ℤ)) * m ≤ 1 := by
        linarith [mul_nonneg (zpow_nonneg hq.le (-(k : ℤ))) hm_pos.le]
      have hqb_nn : 0 ≤ qBinom q (k - 1) ℓ := qBinom_natCast_nonneg qn (k - 1) ℓ
      have hM₂_le1 : M₂ ≤ q ^ ℓ * qBinom q (k - 1) ℓ * m := by
        rw [hM₂_eq]
        exact mul_le_of_le_one_right (by positivity) h1_le
      have hM₂_le2 : q ^ ℓ * qBinom q (k - 1) ℓ * m ≤ qBinom q k ℓ * m :=
        mul_le_mul_of_nonneg_right hqbinom_step hm_pos.le
      have hμA : μ * (A.card : ℝ) = qBinom q k ℓ * m := by
        rw [hA_card]
        dsimp [μ]
        calc m * q ^ ((ℓ : ℤ) - (k : ℤ)) * (q ^ (k - ℓ) * qBinom q k ℓ)
            = qBinom q k ℓ * m * (q ^ ((ℓ : ℤ) - (k : ℤ)) * q ^ (k - ℓ)) := by ring
          _ = qBinom q k ℓ * m := by rw [zpow_sub_mul_pow_cancel hq.ne' hℓk, mul_one]
      linarith
    have hM₂_nn : 0 ≤ M₂ / (A.card : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hA_pos.le
    have hden1 : 0 < M₂ / (A.card : ℝ) + t ^ 2 :=
      add_pos_of_nonneg_of_pos hM₂_nn (sq_pos_of_pos ht_pos)
    have hden2 : 0 < μ + t ^ 2 := add_pos hμ_pos (sq_pos_of_pos ht_pos)
    have hratio_mono : (M₂ / (A.card : ℝ)) / (M₂ / (A.card : ℝ) + t ^ 2) ≤ μ / (μ + t ^ 2) := by
      rw [div_le_div_iff₀ hden1 hden2]
      nlinarith [sq_pos_of_pos ht_pos]
    have hμ_ratio : μ / (μ + t ^ 2) = (1 + m * q ^ ((ℓ : ℤ) - (k : ℤ)) * (1 - δ) ^ 2)⁻¹ := by
      have hden_factor : μ + t ^ 2 = μ * (1 + m * q ^ ((ℓ : ℤ) - (k : ℤ)) * (1 - δ) ^ 2) := by
        dsimp [t, μ]; ring
      rw [hden_factor, div_mul_eq_div_div, div_self hμ_pos.ne', one_div]
    calc ((poorFlatFinset F V ℓ S (δ * m * q ^ ((ℓ : ℤ) - (k : ℤ)))).card : ℝ)
        ≤ (A.card : ℝ) * ((M₂ / (A.card : ℝ)) / (M₂ / (A.card : ℝ) + t ^ 2)) :=
          hcard_le_filter.trans hcantelli
      _ ≤ (A.card : ℝ) * (μ / (μ + t ^ 2)) := mul_le_mul_of_nonneg_left hratio_mono hA_pos.le
      _ = (1 + m * q ^ ((ℓ : ℤ) - (k : ℤ)) * (1 - δ) ^ 2)⁻¹ * q ^ (k - ℓ) * qBinom q k ℓ := by
          rw [hμ_ratio, hA_card]; ring

/-- **Exact-Variance Hyperplane Poor-Flat Bound**: when $\dim_F V \ge 2$, $S \subseteq V$ is
nonempty, and $\delta < 1$, letting $k = \dim_F V$, $q = |F|$, and $m = |S|$, the number of
$(\delta m q^{-1})$-poor affine hyperplanes ($\ell = k - 1$) satisfies the strict inequality
$|\mathcal{F}_{k - 1}^{< \delta m q^{-1}}(V, S)| < \frac{q^k}{m q^{-1} (1 - \delta)^2}$. -/
theorem card_poorFlatFinset_hyperplane_lt {S : Finset V} (hk : 2 ≤ Module.finrank F V)
    (hS : S.Nonempty) {δ : ℝ} (hδ : δ < 1) :
    ((poorFlatFinset F V (Module.finrank F V - 1) S
        (δ * (S.card : ℝ) * (Fintype.card F : ℝ)⁻¹)).card : ℝ) <
      (Fintype.card F : ℝ) ^ Module.finrank F V /
        ((S.card : ℝ) * (Fintype.card F : ℝ)⁻¹ * (1 - δ) ^ 2) := by
  classical
  set q : ℝ := (Fintype.card F : ℝ)
  set k := Module.finrank F V
  set m : ℝ := (S.card : ℝ)
  have hk1 : 1 ≤ k := by omega
  have hkm1 : k - 1 ≤ k := Nat.sub_le k 1
  have hq : 0 < q := card_F_pos
  have hm : 0 < m := Nat.cast_pos.mpr hS.card_pos
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ
  set μ : ℝ := q ^ (((k - 1 : ℕ) : ℤ) - (k : ℤ)) * m
  have hμ_eq : μ = m * q⁻¹ := by
    dsimp [μ]
    rw [show ((k - 1 : ℕ) : ℤ) - (k : ℤ) = -1 by omega, zpow_neg_one, mul_comm]
  set t : ℝ := (1 - δ) * m * q⁻¹
  have ht_pos : 0 < t := by positivity
  set P := poorFlatFinset F V (k - 1) S (δ * m * q⁻¹)
  have hP_sub : P ⊆ flatFinset F V (k - 1) := poorFlatFinset_subset_flatFinset (k - 1) S _
  have hP_sq : (P.card : ℝ) * t ^ 2 ≤ ∑ Λ ∈ P, ((flatPointCount S Λ : ℝ) - μ) ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun Λ hΛ ↦ ?_
    rw [mem_poorFlatFinset, isPoorFlat_iff] at hΛ
    have hdiff : t ≤ μ - (flatPointCount S Λ : ℝ) := by rw [hμ_eq]; dsimp [t]; linarith [hΛ.2]
    calc t ^ 2 ≤ (μ - (flatPointCount S Λ : ℝ)) ^ 2 := pow_le_pow_left₀ ht_pos.le hdiff 2
      _ = ((flatPointCount S Λ : ℝ) - μ) ^ 2 := by ring
  have hsum_le :
      ∑ Λ ∈ P, ((flatPointCount S Λ : ℝ) - μ) ^ 2 ≤
        ∑ Λ ∈ flatFinset F V (k - 1), ((flatPointCount S Λ : ℝ) - μ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun _ _ _ ↦ sq_nonneg _
  have hM₂_eq :
      ∑ Λ ∈ flatFinset F V (k - 1), ((flatPointCount S Λ : ℝ) - μ) ^ 2 =
        q ^ (k - 1) * m * (1 - q ^ (-(k : ℤ)) * m) := by
    rw [sum_flatFinset_flatPointCount_sub_sq S hkm1, qBinom_self, mul_one]
  have hM₂_lt : q ^ (k - 1) * m * (1 - q ^ (-(k : ℤ)) * m) < q ^ (k - 1) * m := by
    nlinarith [show 0 < q ^ (k - 1) * m by positivity, mul_pos (zpow_pos hq (-(k : ℤ))) hm]
  have hPt_lt : (P.card : ℝ) * t ^ 2 < q ^ (k - 1) * m :=
    (hP_sq.trans hsum_le).trans_lt (hM₂_eq.trans_lt hM₂_lt)
  rw [lt_div_iff₀ (by positivity : 0 < m * q⁻¹ * (1 - δ) ^ 2)]
  have hpow_k : q ^ k = q ^ (k - 1) * q := by conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ]
  have hrhs : (P.card : ℝ) * (m * q⁻¹ * (1 - δ) ^ 2) * q = ((P.card : ℝ) * t ^ 2) * (q ^ 2 * m⁻¹) :=
    by dsimp [t]; field_simp [hq.ne', hm.ne']
  have hstep := mul_lt_mul_of_pos_right hPt_lt (by positivity : 0 < q ^ 2 * m⁻¹)
  have hsimp : (q ^ (k - 1) * m) * (q ^ 2 * m⁻¹) = q ^ k * q := by
    rw [hpow_k]; field_simp [hm.ne']
  rw [← hrhs, hsimp] at hstep
  exact lt_of_mul_lt_mul_right hstep hq.le

end FintypeAmbient

section HaemersBounds

variable {F V : Type*} [DivisionRing F] [Fintype F] [AddCommGroup V] [Module F V] [Finite V]

/-- **Sharp Haemers Point–Flat Incidence Bound**: for any $k \in \mathbb{N}$, finite point set
$S \subseteq V$, and finite family $L$ of affine $k$-flats in $V$,
$I(S, L) \le q^{k - n} |S| |L| + \sqrt{q^k \binom{n - 1}{k}_q |S| |L| (1 - q^{-n} |S|)}$. -/
theorem pointFlatIncidences_le_haemers_sharp {k : ℕ} (S : Finset V)
    (L : Finset (AffineSubspace F V)) (hL : ∀ Λ ∈ L, Λ.IsFlatOfDim k) :
    (pointFlatIncidences S L : ℝ) ≤
      (Fintype.card F : ℝ) ^ ((k : ℤ) - (Module.finrank F V : ℤ)) * (S.card : ℝ) * (L.card : ℝ) +
        Real.sqrt ((Fintype.card F : ℝ) ^ k *
          qBinom (Fintype.card F : ℝ) (Module.finrank F V - 1) k *
          (S.card : ℝ) * (L.card : ℝ) *
          (1 - (Fintype.card F : ℝ) ^ (-(Module.finrank F V : ℤ)) * (S.card : ℝ))) := by
  cases nonempty_fintype V
  rcases le_or_gt k (Module.finrank F V) with hk | hgt
  · set q : ℝ := (Fintype.card F : ℝ)
    set n := Module.finrank F V
    set μ : ℝ := q ^ ((k : ℤ) - (n : ℤ)) * (S.card : ℝ)
    have hsub : L ⊆ flatFinset F V k := fun Λ hΛ ↦ mem_flatFinset.mpr (hL Λ hΛ)
    have hshift :
        (pointFlatIncidences S L : ℝ) - μ * (L.card : ℝ) =
          ∑ Λ ∈ L, ((flatPointCount S Λ : ℝ) - μ) := by
      rw [pointFlatIncidences_def, Nat.cast_sum, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, mul_comm (L.card : ℝ) μ]
    have hcs :
        (∑ Λ ∈ L, ((flatPointCount S Λ : ℝ) - μ)) ^ 2 ≤
          (L.card : ℝ) * ∑ Λ ∈ L, ((flatPointCount S Λ : ℝ) - μ) ^ 2 :=
      Finset.sum_sq_ge_sq_sum_div_card L (fun Λ ↦ (flatPointCount S Λ : ℝ) - μ)
    have hle_all :
        ∑ Λ ∈ L, ((flatPointCount S Λ : ℝ) - μ) ^ 2 ≤
          ∑ Λ ∈ flatFinset F V k, ((flatPointCount S Λ : ℝ) - μ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
    have hsq_le :
        (∑ Λ ∈ L, ((flatPointCount S Λ : ℝ) - μ)) ^ 2 ≤
          q ^ k * qBinom q (n - 1) k * (S.card : ℝ) * (L.card : ℝ) *
            (1 - q ^ (-(n : ℤ)) * (S.card : ℝ)) := by
      calc (∑ Λ ∈ L, ((flatPointCount S Λ : ℝ) - μ)) ^ 2
          ≤ (L.card : ℝ) * ∑ Λ ∈ L, ((flatPointCount S Λ : ℝ) - μ) ^ 2 := hcs
        _ ≤ (L.card : ℝ) * ∑ Λ ∈ flatFinset F V k, ((flatPointCount S Λ : ℝ) - μ) ^ 2 :=
            mul_le_mul_of_nonneg_left hle_all (Nat.cast_nonneg _)
        _ = q ^ k * qBinom q (n - 1) k * (S.card : ℝ) * (L.card : ℝ) *
              (1 - q ^ (-(n : ℤ)) * (S.card : ℝ)) := by
            rw [sum_flatFinset_flatPointCount_sub_sq S hk]; ring
    have hdev_le :
        ∑ Λ ∈ L, ((flatPointCount S Λ : ℝ) - μ) ≤
          Real.sqrt (q ^ k * qBinom q (n - 1) k *
            (S.card : ℝ) * (L.card : ℝ) * (1 - q ^ (-(n : ℤ)) * (S.card : ℝ))) := by
      calc ∑ Λ ∈ L, ((flatPointCount S Λ : ℝ) - μ)
          ≤ |∑ Λ ∈ L, ((flatPointCount S Λ : ℝ) - μ)| := le_abs_self _
        _ = Real.sqrt ((∑ Λ ∈ L, ((flatPointCount S Λ : ℝ) - μ)) ^ 2) :=
            (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (q ^ k * qBinom q (n - 1) k *
              (S.card : ℝ) * (L.card : ℝ) * (1 - q ^ (-(n : ℤ)) * (S.card : ℝ))) :=
            Real.sqrt_le_sqrt hsq_le
    linarith
  · have hL_empty : L = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun Λ hΛ ↦
        not_isFlatOfDim_of_finrank_lt hgt Λ (hL Λ hΛ)
    subst hL_empty
    simp

/-- **Standard Haemers Point–Flat Incidence Bound**: for any $k \in \mathbb{N}$, finite point set
$S \subseteq V$, and finite family $L$ of affine $k$-flats in $V$,
$I(S, L) \le q^{k - n} |S| |L| + \sqrt{q^k \binom{n - 1}{k}_q |S| |L|}$. -/
theorem pointFlatIncidences_le_haemers {k : ℕ} (S : Finset V)
    (L : Finset (AffineSubspace F V)) (hL : ∀ Λ ∈ L, Λ.IsFlatOfDim k) :
    (pointFlatIncidences S L : ℝ) ≤
      (Fintype.card F : ℝ) ^ ((k : ℤ) - (Module.finrank F V : ℤ)) * (S.card : ℝ) * (L.card : ℝ) +
        Real.sqrt ((Fintype.card F : ℝ) ^ k *
          qBinom (Fintype.card F : ℝ) (Module.finrank F V - 1) k *
          (S.card : ℝ) * (L.card : ℝ)) := by
  refine (pointFlatIncidences_le_haemers_sharp S L hL).trans (add_le_add_right ?_ _)
  apply Real.sqrt_le_sqrt
  have hqb : 0 ≤ qBinom (Fintype.card F : ℝ) (Module.finrank F V - 1) k :=
    qBinom_natCast_nonneg (Fintype.card F) (Module.finrank F V - 1) k
  have hq : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpre :
      0 ≤ (Fintype.card F : ℝ) ^ k *
        qBinom (Fintype.card F : ℝ) (Module.finrank F V - 1) k *
        (S.card : ℝ) * (L.card : ℝ) := by positivity
  have hsub :
      1 - (Fintype.card F : ℝ) ^ (-(Module.finrank F V : ℤ)) * (S.card : ℝ) ≤ 1 := by
    linarith [mul_nonneg (zpow_nonneg hq.le (-(Module.finrank F V : ℤ))) (Nat.cast_nonneg S.card)]
  exact mul_le_of_le_one_right hpre hsub

end HaemersBounds

end AffineSubspace

end VarianceAndPoorFlatBounds

section ConcreteWitnesses

namespace AffineSubspace

private instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- Concrete `[Nontrivial]` witness over $\mathbb{F}_2$: the $3$-dimensional space $\mathbb{F}_2^3$
contains exactly $28$ affine $1$-flats (lines). -/
theorem card_flatFinset_zmod_two_fin_three_one :
    (flatFinset (ZMod 2) (Fin 3 → ZMod 2) 1).card = 28 := by
  rw [card_flatFinset, ZMod.card, Module.finrank_fin_fun, qBinom_two_three_one]
  decide

/-- Concrete `[Nontrivial]` witness over $\mathbb{F}_2$: the $3$-dimensional space $\mathbb{F}_2^3$
contains exactly $14$ affine $2$-flats (affine planes). -/
theorem card_flatFinset_zmod_two_fin_three_two :
    (flatFinset (ZMod 2) (Fin 3 → ZMod 2) 2).card = 14 := by
  have hq : qBinom 2 3 2 = 7 :=
    (qBinom_symm (2 : ℕ) (by decide : 1 ≤ 3)).trans qBinom_two_three_one
  rw [card_flatFinset, ZMod.card, Module.finrank_fin_fun, hq]
  decide

/-- Sharpness witness for `card_poorFlatFinset_le` on $\mathbb{F}_2^3$ with
$S = \mathbb{F}_2^3 \setminus \{0\}$ ($|S| = 7$), $\ell = 2$, and $\delta = 13/14 < 1$: shifting
the poor-flat threshold upward by $+1$ yields cardinality $14$, strictly exceeding the Lund–Saraf
upper bound $784 / 57$. -/
theorem card_poorFlatFinset_shift_gt_zmod_two_fin_three :
    let t := (13 / 14 : ℝ) * 7 * (2 : ℝ) ^ (-1 : ℤ) + 1
    (poorFlatFinset (ZMod 2) (Fin 3 → ZMod 2) 2
        (Finset.univ.erase (0 : Fin 3 → ZMod 2)) t).card = 14 ∧
      (1 + 7 * (2 : ℝ) ^ (-1 : ℤ) * (1 - 13 / 14 : ℝ) ^ 2)⁻¹ * 2 * qBinom (2 : ℝ) 3 2 <
        ((poorFlatFinset (ZMod 2) (Fin 3 → ZMod 2) 2
          (Finset.univ.erase (0 : Fin 3 → ZMod 2)) t).card : ℝ) := by
  intro t
  have hall :
      poorFlatFinset (ZMod 2) (Fin 3 → ZMod 2) 2
          (Finset.univ.erase (0 : Fin 3 → ZMod 2)) t =
        flatFinset (ZMod 2) (Fin 3 → ZMod 2) 2 := by
    ext Λ
    simp only [mem_poorFlatFinset, mem_flatFinset, and_iff_left_iff_imp, isPoorFlat_iff]
    intro hΛ
    have hle_nat : flatPointCount (Finset.univ.erase (0 : Fin 3 → ZMod 2)) Λ ≤ 4 := by
      calc flatPointCount (Finset.univ.erase (0 : Fin 3 → ZMod 2)) Λ
          ≤ flatPointCount Finset.univ Λ := flatPointCount_mono_left (Finset.erase_subset _ _) Λ
        _ = Fintype.card (ZMod 2) ^ 2 := flatPointCount_univ hΛ
        _ = 4 := by rw [ZMod.card]; decide
    have hle : (flatPointCount (Finset.univ.erase (0 : Fin 3 → ZMod 2)) Λ : ℝ) ≤ 4 := by
      exact_mod_cast hle_nat
    exact hle.trans_lt (by dsimp [t]; norm_num)
  have hcard :
      (poorFlatFinset (ZMod 2) (Fin 3 → ZMod 2) 2
        (Finset.univ.erase (0 : Fin 3 → ZMod 2)) t).card = 14 := by
    rw [hall, card_flatFinset_zmod_two_fin_three_two]
  refine ⟨hcard, ?_⟩
  have hq_nat : qBinom (2 : ℕ) 3 2 = 7 :=
    (qBinom_symm (2 : ℕ) (by decide : 1 ≤ 3)).trans qBinom_two_three_one
  have hq : qBinom (2 : ℝ) 3 2 = 7 := by
    have hcast := (natCast_qBinom 2 3 2).symm
    rw [hq_nat] at hcast
    simpa using hcast
  rw [hcard, hq]
  norm_num

end AffineSubspace

end ConcreteWitnesses
