module

public import PaperLib.LinearAlgebra.LinearIndependent.GeneralPosition
public import PaperLib.LinearAlgebra.PiTensorProduct.SegreCone
public import PaperLib.LinearAlgebra.PiTensorProduct.Symmetric

import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Data.Nat.Factorial.NatCast
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import TauCeti.LinearAlgebra.Multilinear.Polarization

/-!
# Kruskal Rank, Tensor-Rank Identifiability, Flattening Rank, and Symmetric Waring Rank

Algebraic infrastructure for Kruskal rank (`Module.kruskalRank`), product-tensor rank
identifiability and mode-`j` flattening rank (`PiTensorProduct`), and symmetric tensor-power
Waring rank and identifiability (`TensorPower`).

## Main declarations

- `Module.kruskalRank`, `Module.kruskalRank_def`, `Module.le_kruskalRank_iff`,
  `Module.le_kruskalRank_iff_finrank`, `Module.linearIndepOn_of_card_le_kruskalRank`,
  `Module.kruskalRank_le_card`, `Module.kruskalRank_le_finrank_span`,
  `Module.kruskalRank_eq_card_iff_linearIndependent`, `Module.one_le_kruskalRank_iff`,
  `Module.two_le_kruskalRank_iff`, `Module.min_kruskalRank_card_le_finrank_span`,
  `Module.min_kruskalRank_card_le_kruskalRank_subtype`,
  `Module.finrank_span_range_le_add_card_compl`, `Module.kruskalRank_comp_le`,
  `Module.kruskalRank_comp_of_injective`, `Module.kruskalRank_comp_equiv`,
  `Module.kruskalRank_smul_units`, `Module.kruskalRank_le_fin_dim`,
  `Module.le_kruskalRank_iff_inGeneralPosition`, `Module.kruskalRank_eq_iff_inGeneralPosition`,
  `Module.kruskalRank_eq_min_of_inGeneralPosition`, `Module.kruskalRank_vandermondeVec`,
  `Module.kruskalRank_le_of_extend_lt`, `Module.exists_extend_snoc_kruskalRank`,
  `Module.exists_extend_kruskalRank`.
- `PiTensorProduct.hasTensorRankAtMost_iff_puncturedSegreCone`,
  `PiTensorProduct.mem_puncturedSegreCone_of_tensorRank_eq`,
  `PiTensorProduct.mem_nonzeroFactors_of_tensorRank_eq`,
  `PiTensorProduct.multiset_map_eq_iff_exists_equiv`,
  `PiTensorProduct.IsUniqueTensorRankDecomp`, `PiTensorProduct.isUniqueTensorRankDecomp_iff`,
  `PiTensorProduct.isUniqueTensorRankDecomp_iff_multiset`,
  `PiTensorProduct.IsUniqueTensorRankDecomp.comp_equiv_iff`,
  `PiTensorProduct.IsUniqueTensorRankDecomp.tensorRank_eq_card`,
  `PiTensorProduct.IsUniqueInSubsystem`, `PiTensorProduct.isUniqueInSubsystem_iff`,
  `PiTensorProduct.IsUniqueTensorRankDecomp.isUniqueInSubsystem`.
- `PiTensorProduct.modeFlattening`, `PiTensorProduct.modeFlattening_def`,
  `PiTensorProduct.modeFlattening_tprod`, `PiTensorProduct.modeFlattening_zero`,
  `PiTensorProduct.modeFlattening_add`, `PiTensorProduct.modeFlattening_smul`,
  `PiTensorProduct.modeFlattening_sum`, `PiTensorProduct.finiteDimensional_range_modeFlattening`,
  `PiTensorProduct.flatteningRank`, `PiTensorProduct.flatteningRank_def`,
  `PiTensorProduct.flatteningRank_le_tensorRank`,
  `PiTensorProduct.tensorRank_fin_two_eq_flatteningRank`.
- `TensorPower.HasWaringRankAtMost`, `TensorPower.hasWaringRankAtMost_iff`,
  `TensorPower.hasWaringRankAtMost_zero_iff`, `TensorPower.HasWaringRankAtMost.mono`,
  `TensorPower.HasWaringRankAtMost.smul`, `TensorPower.HasWaringRankAtMost.add`,
  `TensorPower.waringRank`, `TensorPower.waringRank_def`,
  `TensorPower.natCast_factorial_ne_zero_iff_ringChar`,
  `TensorPower.exists_hasWaringRankAtMost_of_mem_symmetricSubspace`,
  `TensorPower.waringRank_le_iff_of_mem_symmetricSubspace`,
  `TensorPower.waringRank_eq_zero_iff_of_mem_symmetricSubspace`,
  `TensorPower.tensorRank_le_waringRank_of_mem_symmetricSubspace`,
  `TensorPower.IsUniqueSymDecompAtMost`, `TensorPower.isUniqueSymDecompAtMost_iff`,
  `TensorPower.IsUniqueWaringRankDecomp`, `TensorPower.isUniqueWaringRankDecomp_iff`,
  `TensorPower.IsUniqueWaringRankDecomp.waringRank_eq_card`,
  `TensorPower.isUniqueWaringRankDecomp_iff_isUniqueSymDecompAtMost`.
- `Module.exists_kruskalRank_witnesses`,
  `PiTensorProduct.exists_isUniqueTensorRankDecomp_witnesses`,
  `TensorPower.exists_isUniqueWaringRankDecomp_witnesses`.

## References

* Benjamin Lovitz, Fedor Petrov, *A generalization of Kruskal's theorem on tensor
  decomposition*, arXiv:2103.15633 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped TensorProduct

/-! ### Kruskal rank of a finite family of vectors -/

namespace Module

section KruskalRank

/-- The Kruskal rank (k-rank) of a finite family of vectors `u : α → V` over a division ring `K`:
the largest `k ≤ Fintype.card α` such that every `k`-element subfamily of `u` is `K`-linearly
independent. -/
noncomputable def kruskalRank (K : Type*) [DivisionRing K] {V α : Type*}
    [AddCommGroup V] [Module K V] [Fintype α] (u : α → V) : ℕ :=
  sSup {k : ℕ | k ≤ Fintype.card α ∧ ∀ S : Finset α, S.card = k → LinearIndepOn K u (S : Set α)}

variable {K V W α β : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- Unfolding definition of `Module.kruskalRank`. -/
theorem kruskalRank_def [Fintype α] (u : α → V) :
    kruskalRank K u =
      sSup {k : ℕ | k ≤ Fintype.card α ∧
        ∀ S : Finset α, S.card = k → LinearIndepOn K u (S : Set α)} := rfl

private theorem kruskalRankSet_bddAbove [Fintype α] (u : α → V) :
    BddAbove {k : ℕ | k ≤ Fintype.card α ∧
      ∀ S : Finset α, S.card = k → LinearIndepOn K u (S : Set α)} :=
  ⟨Fintype.card α, fun _ hk ↦ hk.1⟩

private theorem kruskalRank_mem_set [Fintype α] (u : α → V) :
    kruskalRank K u ≤ Fintype.card α ∧
      ∀ S : Finset α, S.card = kruskalRank K u → LinearIndepOn K u (S : Set α) :=
  Nat.sSup_mem
    (s := {k : ℕ | k ≤ Fintype.card α ∧ ∀ S : Finset α, S.card = k → LinearIndepOn K u (S : Set α)})
    ⟨0, Nat.zero_le _, fun _ hS ↦ by
      rw [Finset.card_eq_zero.mp hS, Finset.coe_empty]; exact linearIndepOn_empty K u⟩
    (kruskalRankSet_bddAbove (K := K) u)

/-- The Kruskal rank of `u : α → V` is at most `Fintype.card α`. -/
theorem kruskalRank_le_card [Fintype α] (u : α → V) : kruskalRank K u ≤ Fintype.card α :=
  (kruskalRank_mem_set (K := K) u).1

/-- Every finset subfamily of `u` of cardinality at most `kruskalRank K u` is `K`-linearly
independent. -/
theorem linearIndepOn_of_card_le_kruskalRank [Fintype α] {u : α → V} {S : Finset α}
    (hS : S.card ≤ kruskalRank K u) : LinearIndepOn K u (S : Set α) := by
  classical
  have hmem := kruskalRank_mem_set (K := K) u
  obtain ⟨T, hST, _, hTcard⟩ :=
    Finset.exists_subsuperset_card_eq (Finset.subset_univ S) hS (by simpa using hmem.1)
  exact (hmem.2 T hTcard).mono (Finset.coe_subset.mpr hST)

/-- Characterization of `k ≤ kruskalRank K u`: `k ≤ Fintype.card α` and every `k`-element finset
subfamily of `u` is `K`-linearly independent. -/
theorem le_kruskalRank_iff [Fintype α] {u : α → V} {k : ℕ} :
    k ≤ kruskalRank K u ↔
      k ≤ Fintype.card α ∧ ∀ S : Finset α, S.card = k → LinearIndepOn K u (S : Set α) :=
  ⟨fun hk ↦ ⟨hk.trans (kruskalRank_le_card u),
    fun _ hS ↦ linearIndepOn_of_card_le_kruskalRank (hS ▸ hk)⟩,
   fun hk ↦ le_csSup (kruskalRankSet_bddAbove (K := K) u) hk⟩

/-- On a finset `S`, `LinearIndepOn K u (S : Set α)` holds iff `Module.finrank K` of the span of
`u '' (S : Set α)` equals `S.card`. -/
private theorem linearIndepOn_finset_iff_finrank_span (u : α → V) (S : Finset α) :
    LinearIndepOn K u (S : Set α) ↔
      Module.finrank K (Submodule.span K (u '' (S : Set α))) = S.card := by
  rw [Set.image_eq_range, LinearIndepOn, linearIndependent_iff_card_eq_finrank_span]
  simp [Set.finrank, eq_comm]

/-- Dimension characterization of `k ≤ kruskalRank K u`: `k ≤ Fintype.card α` and every `k`-element
subfamily spans a `k`-dimensional subspace. -/
theorem le_kruskalRank_iff_finrank [Fintype α] {u : α → V} {k : ℕ} :
    k ≤ kruskalRank K u ↔
      k ≤ Fintype.card α ∧
        ∀ S : Finset α, S.card = k →
          Module.finrank K (Submodule.span K (u '' (S : Set α))) = k := by
  rw [le_kruskalRank_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun S ↦ imp_congr_right fun hS ↦ ?_
  rw [linearIndepOn_finset_iff_finrank_span, hS]

/-- The Kruskal rank of `u` is bounded above by the dimension of
`Submodule.span K (Set.range u)`. -/
theorem kruskalRank_le_finrank_span [Fintype α] (u : α → V) :
    kruskalRank K u ≤ Module.finrank K (Submodule.span K (Set.range u)) := by
  classical
  have hmem := kruskalRank_mem_set (K := K) u
  obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq
    (by simpa using hmem.1 : kruskalRank K u ≤ (Finset.univ : Finset α).card)
  have hdim := (linearIndepOn_finset_iff_finrank_span (K := K) u S).mp (hmem.2 S hScard)
  rw [hScard] at hdim; rw [← hdim]
  have : FiniteDimensional K (Submodule.span K (Set.range u)) :=
    FiniteDimensional.span_of_finite K (Set.finite_range u)
  exact Submodule.finrank_mono (Submodule.span_mono (Set.image_subset_range u (S : Set α)))

/-- `kruskalRank K u = Fintype.card α` holds if and only if `u` is `K`-linearly independent. -/
theorem kruskalRank_eq_card_iff_linearIndependent [Fintype α] {u : α → V} :
    kruskalRank K u = Fintype.card α ↔ LinearIndependent K u :=
  ⟨fun h ↦ by
    simpa only [Finset.coe_univ, linearIndepOn_univ_iff] using
      linearIndepOn_of_card_le_kruskalRank (u := u) (S := Finset.univ)
        (by rw [Finset.card_univ, h]),
   fun h ↦ le_antisymm (kruskalRank_le_card u) (le_kruskalRank_iff.mpr ⟨le_rfl, fun _ _ ↦
    (linearIndepOn_univ_iff.mpr h).mono (Set.subset_univ _)⟩)⟩

/-- Over a nonempty finite index type `α`, `1 ≤ kruskalRank K u` holds iff every `u a` is
nonzero. -/
theorem one_le_kruskalRank_iff [Fintype α] [Nonempty α] {u : α → V} :
    1 ≤ kruskalRank K u ↔ ∀ a : α, u a ≠ 0 := by
  classical
  rw [le_kruskalRank_iff]
  simp only [Fintype.card_pos, Nat.succ_le_iff, true_and]
  exact ⟨fun h a ↦ by simpa using h {a} (Finset.card_singleton a),
    fun h S hS ↦ by obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hS; simpa using h a⟩

/-- When `2 ≤ Fintype.card α`, `2 ≤ kruskalRank K u` holds iff every vector is nonzero and no two
distinct indices are collinear (`u a ∉ Submodule.span K {u b}`). -/
theorem two_le_kruskalRank_iff [Fintype α] (hα : 2 ≤ Fintype.card α) {u : α → V} :
    2 ≤ kruskalRank K u ↔
      (∀ a : α, u a ≠ 0) ∧ ∀ a b : α, a ≠ b → u a ∉ Submodule.span K {u b} := by
  classical
  rw [le_kruskalRank_iff]; simp only [hα, true_and]
  constructor
  · intro h
    refine ⟨fun a ↦ ?_, fun a b hab hmem ↦ ?_⟩
    · have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
      exact one_le_kruskalRank_iff.mp
        ((by omega : 1 ≤ 2).trans (le_kruskalRank_iff.mpr ⟨hα, h⟩)) a
    · rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
      have hli := h {a, b} (Finset.card_pair hab)
      rw [Finset.coe_pair] at hli
      exact one_ne_zero ((LinearIndepOn.pair_iff u hab).mp hli 1 (-c)
        (by rw [one_smul, neg_smul, hc, add_neg_cancel])).1
  · rintro ⟨hne, hncol⟩ S hS
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS
    rw [Finset.coe_pair, LinearIndepOn.pair_iff u hab]
    intro c d hcd
    by_cases hc : c = 0
    · subst hc; rw [zero_smul, zero_add] at hcd
      exact ⟨rfl, (smul_eq_zero.mp hcd).resolve_right (hne b)⟩
    · exfalso; apply hncol a b hab; rw [Submodule.mem_span_singleton]
      refine ⟨-(c⁻¹ * d), ?_⟩
      have h2 := congrArg (c⁻¹ • ·) (eq_neg_of_add_eq_zero_left hcd)
      rw [inv_smul_smul₀ hc, smul_neg, smul_smul, ← neg_smul] at h2; exact h2.symm

/-- For any finset `S`, `min (kruskalRank K u) S.card` lower-bounds the dimension of the span of
`u '' (S : Set α)`. -/
theorem min_kruskalRank_card_le_finrank_span [Fintype α] (u : α → V) (S : Finset α) :
    min (kruskalRank K u) S.card ≤ Module.finrank K (Submodule.span K (u '' (S : Set α))) := by
  classical
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (min_le_right (kruskalRank K u) S.card)
  have hdim := (linearIndepOn_finset_iff_finrank_span (K := K) u T).mp
    (linearIndepOn_of_card_le_kruskalRank (u := u) (hTcard.le.trans (min_le_left _ _)))
  rw [hTcard] at hdim; rw [← hdim]
  have : FiniteDimensional K (Submodule.span K (u '' (S : Set α))) :=
    FiniteDimensional.span_of_finite K ((Finset.finite_toSet S).image u)
  exact Submodule.finrank_mono (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hTS)))

/-- Restricting `u` to a finset `S` has Kruskal rank at least `min (kruskalRank K u) S.card`. -/
theorem min_kruskalRank_card_le_kruskalRank_subtype [Fintype α] (u : α → V) (S : Finset α) :
    min (kruskalRank K u) S.card ≤ kruskalRank K (fun a : S ↦ u a) := by
  classical
  rw [le_kruskalRank_iff]
  refine ⟨(min_le_right _ _).trans (by simp), fun T hT ↦ ?_⟩
  let T' : Finset α := T.map ⟨Subtype.val, Subtype.val_injective⟩
  have hli := linearIndepOn_of_card_le_kruskalRank (u := u)
    ((by rw [Finset.card_map, hT] : T'.card = min (kruskalRank K u) S.card).le.trans
      (min_le_left _ _))
  exact hli.comp (fun x : ↥(T : Set S) ↦ (⟨x.val.val, by simp [T']⟩ : ↥(T' : Set α)))
    fun _ _ hxy ↦ Subtype.ext (Subtype.ext (congrArg (fun z : ↥(T' : Set α) ↦ z.val) hxy))

/-- Adding the remaining `Fintype.card α - S.card` vectors increases the span dimension by at most
`Fintype.card α - S.card`. -/
theorem finrank_span_range_le_add_card_compl [Fintype α] (u : α → V) (S : Finset α) :
    Module.finrank K (Submodule.span K (Set.range u)) ≤
      Module.finrank K (Submodule.span K (u '' (S : Set α))) + (Fintype.card α - S.card) := by
  classical
  have hcompl : (Finset.univ \ S).card = Fintype.card α - S.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  rw [← hcompl]
  have hrange : Set.range u = u '' (S : Set α) ∪ u '' ((Finset.univ \ S : Finset α) : Set α) := by
    rw [← Set.image_union, ← Finset.coe_union, Finset.union_sdiff_of_subset (Finset.subset_univ S),
      Finset.coe_univ, Set.image_univ]
  rw [hrange, Submodule.span_union]
  have : FiniteDimensional K (Submodule.span K (u '' (S : Set α))) :=
    FiniteDimensional.span_of_finite K ((Finset.finite_toSet S).image u)
  have : FiniteDimensional K (Submodule.span K (u '' ((Finset.univ \ S : Finset α) : Set α))) :=
    FiniteDimensional.span_of_finite K ((Finset.finite_toSet _).image u)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span K (u '' (S : Set α)))
    (Submodule.span K (u '' ((Finset.univ \ S : Finset α) : Set α)))
  have hle₂ : Module.finrank K (Submodule.span K (u '' ((Finset.univ \ S : Finset α) : Set α))) ≤
      (Finset.univ \ S).card := by
    rw [Set.image_eq_range]
    simpa only [Set.finrank, Finset.coe_sort_coe, Fintype.card_coe] using
      finrank_range_le_card (R := K) (fun a : ↥((Finset.univ \ S : Finset α) : Set α) ↦ u a)
  omega

/-- Applying a `K`-linear map cannot increase the Kruskal rank. -/
theorem kruskalRank_comp_le [AddCommGroup W] [Module K W] [Fintype α]
    (f : V →ₗ[K] W) (u : α → V) :
    kruskalRank K (f ∘ u) ≤ kruskalRank K u :=
  le_kruskalRank_iff.mpr ⟨kruskalRank_le_card (f ∘ u), fun _ hS ↦
    LinearIndependent.of_comp f (linearIndepOn_of_card_le_kruskalRank hS.le)⟩

/-- Applying an injective `K`-linear map preserves the Kruskal rank. -/
theorem kruskalRank_comp_of_injective [AddCommGroup W] [Module K W] [Fintype α]
    {f : V →ₗ[K] W} (hf : Function.Injective f) (u : α → V) :
    kruskalRank K (f ∘ u) = kruskalRank K u :=
  le_antisymm (kruskalRank_comp_le f u) (le_kruskalRank_iff.mpr ⟨kruskalRank_le_card u, fun _ hS ↦
    (linearIndepOn_of_card_le_kruskalRank hS.le).map' f (LinearMap.ker_eq_bot.mpr hf)⟩)

private theorem kruskalRank_comp_equiv_le [Fintype α] [Fintype β] (e : β ≃ α) (u : α → V) :
    kruskalRank K (u ∘ e) ≤ kruskalRank K u := by
  rw [le_kruskalRank_iff]
  refine ⟨(kruskalRank_le_card (u ∘ e)).trans_eq (Fintype.card_congr e), fun S hS ↦ ?_⟩
  classical
  let T : Finset β := S.map e.symm.toEmbedding
  have hli := linearIndepOn_of_card_le_kruskalRank (u := u ∘ e)
    ((by rw [Finset.card_map, hS] : T.card = kruskalRank K (u ∘ e)).le)
  let ψ : ↥(S : Set α) → ↥(T : Set β) := fun x ↦ ⟨e.symm x.val, by simp [T, x.property]⟩
  have hψ : Function.Injective ψ :=
    fun _ _ h ↦ Subtype.ext (e.symm.injective (congrArg Subtype.val h))
  rw [LinearIndepOn]; convert hli.comp ψ hψ using 1; ext x; simp [ψ]

/-- Reindexing a family along an equivalence preserves its Kruskal rank. -/
theorem kruskalRank_comp_equiv [Fintype α] [Fintype β] (e : β ≃ α) (u : α → V) :
    kruskalRank K (u ∘ e) = kruskalRank K u :=
  le_antisymm (kruskalRank_comp_equiv_le e u) <| by
    simpa [Function.comp_assoc] using kruskalRank_comp_equiv_le (K := K) e.symm (u ∘ e)

/-- Rescaling each vector of `u` by a unit of `K` preserves its Kruskal rank. -/
theorem kruskalRank_smul_units [Fintype α] (c : α → Kˣ) (u : α → V) :
    kruskalRank K (fun a ↦ (c a : K) • u a) = kruskalRank K u := by
  have hle : ∀ (d : α → Kˣ) (v : α → V),
      kruskalRank K (fun a ↦ (d a : K) • v a) ≤ kruskalRank K v := fun d v ↦
    le_kruskalRank_iff.mpr ⟨kruskalRank_le_card _, fun S hS ↦ by
      have hli :=
        (linearIndepOn_of_card_le_kruskalRank (u := fun a ↦ (d a : K) • v a) hS.le).units_smul
          (fun a : ↥(S : Set α) ↦ (d a.val)⁻¹)
      rw [LinearIndepOn]; convert hli using 1; ext a; simp [Units.smul_def, smul_smul]⟩
  refine le_antisymm (hle c u) ?_
  convert hle (fun a ↦ (c a)⁻¹) (fun a ↦ (c a : K) • u a) using 1
  congr 1; ext a; rw [smul_smul, Units.inv_mul, one_smul]

end KruskalRank

section GeneralPositionBridge

variable {K α : Type*} [Field K] [Fintype α]

/-- Over a field `K`, the Kruskal rank of `L : α → Fin d → K` is at most `d`. -/
theorem kruskalRank_le_fin_dim {d : ℕ} (L : α → Fin d → K) :
    kruskalRank K L ≤ d := by
  simpa only [Module.finrank_fin_fun] using
    (kruskalRank_le_finrank_span (K := K) L).trans (Submodule.finrank_le _)

/-- Bridge to `TauCeti.InGeneralPosition`: when `d ≤ Fintype.card α`, `L : α → Fin d → K` is in
general position if and only if `d ≤ kruskalRank K L`. -/
theorem le_kruskalRank_iff_inGeneralPosition {d : ℕ} {L : α → Fin d → K}
    (hd : d ≤ Fintype.card α) :
    d ≤ kruskalRank K L ↔ TauCeti.InGeneralPosition L := by
  rw [le_kruskalRank_iff, TauCeti.inGeneralPosition_iff_forall_finset_card_eq]
  simp only [hd, true_and]; rfl

/-- When `d ≤ Fintype.card α`, `L : α → Fin d → K` is in general position if and only if
`kruskalRank K L = d`. -/
theorem kruskalRank_eq_iff_inGeneralPosition {d : ℕ} {L : α → Fin d → K}
    (hd : d ≤ Fintype.card α) :
    kruskalRank K L = d ↔ TauCeti.InGeneralPosition L :=
  ⟨fun h ↦ (le_kruskalRank_iff_inGeneralPosition hd).mp h.ge,
   fun h ↦ le_antisymm (kruskalRank_le_fin_dim L) ((le_kruskalRank_iff_inGeneralPosition hd).mpr h)⟩

/-- When `d ≤ Fintype.card α` and `L : α → Fin d → K` is in general position,
`kruskalRank K L = min d (Fintype.card α)`. -/
theorem kruskalRank_eq_min_of_inGeneralPosition {d : ℕ} {L : α → Fin d → K}
    (hd : d ≤ Fintype.card α) (hL : TauCeti.InGeneralPosition L) :
    kruskalRank K L = min d (Fintype.card α) := by
  rw [min_eq_left hd, (kruskalRank_eq_iff_inGeneralPosition hd).mpr hL]

/-- For an injective evaluation family `t : α → K`, the Vandermonde vectors
`a ↦ TauCeti.vandermondeVec d (t a)` have maximal Kruskal rank `min d (Fintype.card α)` for every
`d : ℕ` (whether `d ≤ Fintype.card α` or `Fintype.card α < d`). -/
theorem kruskalRank_vandermondeVec {d : ℕ} {t : α → K} (ht : Function.Injective t) :
    kruskalRank K (fun a ↦ TauCeti.vandermondeVec d (t a)) = min d (Fintype.card α) := by
  by_cases hd : d ≤ Fintype.card α
  · exact kruskalRank_eq_min_of_inGeneralPosition hd (TauCeti.inGeneralPosition_vandermondeVec ht)
  · push Not at hd
    rw [min_eq_right hd.le, kruskalRank_eq_card_iff_linearIndependent]
    let π : (Fin d → K) →ₗ[K] (Fin (Fintype.card α) → K) :=
      ⟨⟨fun v j ↦ v (Fin.castLE hd.le j), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    have hcomp : π ∘ (fun a ↦ TauCeti.vandermondeVec d (t a)) =
        fun a ↦ TauCeti.vandermondeVec (Fintype.card α) (t a) := by
      ext a j; simp [π, TauCeti.vandermondeVec_apply]
    have hli_proj :
        LinearIndependent K (fun a ↦ TauCeti.vandermondeVec (Fintype.card α) (t a)) :=
      kruskalRank_eq_card_iff_linearIndependent.mp <|
        (kruskalRank_eq_iff_inGeneralPosition le_rfl).mpr
          (TauCeti.inGeneralPosition_vandermondeVec ht)
    exact LinearIndependent.of_comp π (hcomp.symm ▸ hli_proj)

end GeneralPositionBridge

section ExtendKruskalRank

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private theorem le_kruskalRank_snoc {m k : ℕ} {u₀ : Fin m → V} {w : V}
    (hu₀ : k ≤ kruskalRank K u₀)
    (hw : ∀ S : Finset (Fin m), S.card = k - 1 → w ∉ Submodule.span K (u₀ '' (S : Set (Fin m)))) :
    k ≤ kruskalRank K (Fin.snoc u₀ w) := by
  classical
  have hkm : k ≤ m := by simpa using (le_kruskalRank_iff.mp hu₀).1
  rw [le_kruskalRank_iff]
  refine ⟨by simpa using hkm.trans (Nat.le_succ m), fun T hT ↦ ?_⟩
  have hpre : ∀ (R : Finset (Fin (m + 1))), Fin.last m ∉ R →
      ∃ R' : Finset (Fin m), R'.map (Fin.castSuccEmb (n := m)) = R := fun R hR ↦
    ⟨R.preimage Fin.castSucc (Fin.castSucc_injective m).injOn, by
      ext x; simp only [Finset.mem_map, Finset.mem_preimage, Fin.castSuccEmb_apply]
      exact ⟨fun ⟨_, ha, h⟩ ↦ h ▸ ha, fun hx ↦
        have hne : x ≠ Fin.last m := fun h ↦ hR (h ▸ hx)
        ⟨x.castPred hne, by simpa using hx, Fin.castSucc_castPred x hne⟩⟩⟩
  have hli_pre : ∀ (R : Finset (Fin (m + 1))), Fin.last m ∉ R → R.card ≤ k →
      LinearIndepOn K (Fin.snoc u₀ w) (R : Set (Fin (m + 1))) := fun R hR hRcard ↦ by
    obtain ⟨R', hR'_img⟩ := hpre R hR
    have hR'_card : R'.card = R.card := by
      have := congrArg Finset.card hR'_img; rwa [Finset.card_map] at this
    have hli_u₀ := linearIndepOn_of_card_le_kruskalRank (hR'_card.le.trans (hRcard.trans hu₀))
    let f : ↥(R : Set (Fin (m + 1))) → ↥(R' : Set (Fin m)) := fun x ↦
      ⟨x.val.castPred (fun h ↦ hR (h ▸ x.property)), by
        have hx : x.val ∈ R'.map (Fin.castSuccEmb (n := m)) := hR'_img.symm ▸ x.property
        rcases Finset.mem_map.mp hx with ⟨a, ha, hax⟩
        have : x.val.castPred (fun h ↦ hR (h ▸ x.property)) = a := by
          apply Fin.castSucc_injective m; simp [← hax]
        simpa [this] using ha⟩
    have hf : Function.Injective f := fun x y hxy ↦ Subtype.ext <| by
      have := congrArg (fun z : ↥(R' : Set (Fin m)) ↦ Fin.castSucc z.val) hxy
      simpa only [f, Fin.castSucc_castPred] using this
    rw [LinearIndepOn]; convert hli_u₀.comp f hf using 1
    ext x; change Fin.snoc (α := fun _ ↦ V) u₀ w x.val = u₀ (f x).val
    rw [← Fin.castSucc_castPred x.val (fun h ↦ hR (h ▸ x.property)), Fin.snoc_castSucc]
  by_cases hlast : Fin.last m ∈ T
  · obtain ⟨T', hT'_img⟩ := hpre (T.erase (Fin.last m)) (Finset.notMem_erase _ _)
    have hT'_card : T'.card = k - 1 := by
      have := congrArg Finset.card hT'_img
      rwa [Finset.card_map, Finset.card_erase_of_mem hlast, hT] at this
    have hli_erase := hli_pre (T.erase (Fin.last m)) (Finset.notMem_erase _ _)
      (by rw [Finset.card_erase_of_mem hlast, hT]; exact Nat.sub_le k 1)
    have himg : Fin.snoc u₀ w '' ((T.erase (Fin.last m) : Finset _) : Set (Fin (m + 1))) =
        u₀ '' (T' : Set (Fin m)) := by
      rw [← hT'_img]; ext y
      simp only [Finset.coe_map, Set.mem_image, Fin.coe_castSuccEmb, Finset.mem_coe]
      exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨a, ha, by simpa using h⟩,
        fun ⟨a, ha, h⟩ ↦ ⟨Fin.castSucc a, ⟨a, ha, rfl⟩, by simpa using h⟩⟩
    have hT_eq : (T : Set (Fin (m + 1))) =
        insert (Fin.last m) ((T.erase (Fin.last m) : Finset _) : Set (Fin (m + 1))) := by
      rw [← Finset.coe_insert, Finset.insert_erase hlast]
    rw [hT_eq]; refine hli_erase.insert ?_; rw [Fin.snoc_last, himg]; exact hw T' hT'_card
  · exact hli_pre T hlast hT.le

/-- If `u : Fin (m + q) → V` extends `u₀ : Fin m → V` along `Fin.castAdd q` and
`kruskalRank K u₀ < m`, then `kruskalRank K u ≤ kruskalRank K u₀`; in particular, if also
`kruskalRank K u₀ ≤ kruskalRank K u`, then `kruskalRank K u = kruskalRank K u₀`. -/
theorem kruskalRank_le_of_extend_lt {m q : ℕ} {u₀ : Fin m → V} {u : Fin (m + q) → V}
    (hext : ∀ i : Fin m, u (Fin.castAdd q i) = u₀ i) (hlt : kruskalRank K u₀ < m) :
    kruskalRank K u ≤ kruskalRank K u₀ := by
  classical
  by_contra! hgt
  have hcontra : kruskalRank K u₀ + 1 ≤ kruskalRank K u₀ := by
    rw [le_kruskalRank_iff]
    refine ⟨by simpa using hlt, fun S hS ↦ ?_⟩
    let S' : Finset (Fin (m + q)) := S.map (Fin.castAddEmb q)
    have hli := linearIndepOn_of_card_le_kruskalRank
      ((by rw [Finset.card_map, hS] : S'.card = kruskalRank K u₀ + 1).le.trans hgt)
    have hcomp : (fun x : ↥(S : Set (Fin m)) ↦ u₀ x.val) =
        (fun y : ↥(S' : Set (Fin (m + q))) ↦ u y.val) ∘
          (fun x : ↥(S : Set (Fin m)) ↦ ⟨Fin.castAdd q x.val, by simp [S']⟩) := by
      ext x; simp [hext]
    rw [LinearIndepOn, hcomp]
    exact hli.comp _ fun x y hxy ↦
      Subtype.ext (Fin.castAdd_injective m q (congrArg Subtype.val hxy))
  omega

/-- Single-step general-position vector extension over an infinite field: given `u₀ : Fin m → V`
in a `d`-dimensional `K`-vector space `V` with `1 ≤ k ≤ d` and `k ≤ kruskalRank K u₀`, there exists
`w ∈ V` with `w ≠ 0` such that appending `w` via `Fin.snoc u₀ w` preserves `k ≤ kruskalRank` and
raises `Module.finrank K (Submodule.span K (Set.range _))` to
`min d (Module.finrank K (Submodule.span K (Set.range u₀)) + 1)`. -/
theorem exists_extend_snoc_kruskalRank [Infinite K] {m d k : ℕ} [FiniteDimensional K V]
    (hV : Module.finrank K V = d) (hk1 : 1 ≤ k) (hkd : k ≤ d) {u₀ : Fin m → V}
    (hu₀ : k ≤ kruskalRank K u₀) :
    ∃ w : V, w ≠ 0 ∧ k ≤ kruskalRank K (Fin.snoc u₀ w) ∧
      Module.finrank K (Submodule.span K (Set.range (Fin.snoc u₀ w))) =
        min d (Module.finrank K (Submodule.span K (Set.range u₀)) + 1) := by
  classical
  let A : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard (k - 1)
  let U₀ : Submodule K V := Submodule.span K (Set.range u₀)
  have hsub_ne_top : ∀ S ∈ A, Submodule.span K (u₀ '' (S : Set (Fin m))) ≠ ⊤ := fun S hS htop ↦ by
    have hdim_le : Module.finrank K (Submodule.span K (u₀ '' (S : Set (Fin m)))) ≤ k - 1 := by
      rw [Set.image_eq_range]
      simpa only [Set.finrank, Finset.coe_sort_coe, Fintype.card_coe,
        (Finset.mem_powersetCard.mp hS).2] using
        finrank_range_le_card (R := K) (fun a : ↥(S : Set (Fin m)) ↦ u₀ a)
    have hdim_top : Module.finrank K (Submodule.span K (u₀ '' (S : Set (Fin m)))) = d := by
      rw [htop, finrank_top, hV]
    omega
  have hbot_ne_top : (⊥ : Submodule K V) ≠ ⊤ := fun h ↦ by
    have h0 := congrArg (fun S : Submodule K V ↦ Module.finrank K S) h
    rw [finrank_bot, finrank_top, hV] at h0; omega
  let p : Option {S : Finset (Fin m) // S ∈ A} → Submodule K V
    | none => if U₀ = ⊤ then ⊥ else U₀
    | some S => Submodule.span K (u₀ '' (S.val : Set (Fin m)))
  have hp : ∀ o, p o ≠ ⊤ := fun o ↦ match o with
    | none => by dsimp only [p]; split_ifs with h <;> assumption
    | some S => hsub_ne_top S.val S.property
  obtain ⟨w, hw⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  have hw0 : w ≠ 0 := fun h ↦ by
    have := hw none; dsimp only [p] at this; split_ifs at this <;> simp [h] at this
  refine ⟨w, hw0, le_kruskalRank_snoc hu₀ fun S hS ↦
    hw (some ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩⟩), ?_⟩
  by_cases hU₀ : U₀ = ⊤
  · have hspan_top : Submodule.span K (Set.range (Fin.snoc u₀ w)) = ⊤ :=
      eq_top_iff.mpr <| hU₀ ▸ Submodule.span_mono fun _ ⟨a, ha⟩ ↦ ⟨Fin.castSucc a, by simp [ha]⟩
    have hdim0 : Module.finrank K (Submodule.span K (Set.range u₀)) = d := by
      change Module.finrank K U₀ = d; rw [hU₀, finrank_top, hV]
    rw [hspan_top, finrank_top, hV, hdim0]; omega
  · have hw_not_U₀ : w ∉ U₀ := by simpa [p, hU₀] using hw none
    have hrange : Set.range (Fin.snoc u₀ w) = insert w (Set.range u₀) := by
      ext x; simp only [Set.mem_range, Set.mem_insert_iff]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ Fin.lastCases (Or.inl (by simp)) (fun j ↦ Or.inr ⟨j, by simp⟩) i,
        fun h ↦ h.elim (fun hx ↦ ⟨Fin.last m, by simp [hx]⟩)
          fun ⟨j, hj⟩ ↦ ⟨Fin.castSucc j, by simp [hj]⟩⟩
    have hinf : U₀ ⊓ Submodule.span K {w} = ⊥ := eq_bot_iff.mpr fun x ⟨hxU, hxw⟩ ↦ by
      rcases Submodule.mem_span_singleton.mp hxw with ⟨c, rfl⟩
      by_cases hc : c = 0
      · simp [hc]
      · exact False.elim (hw_not_U₀ ((U₀.smul_mem_iff hc).mp hxU))
    have hdim_sup := Submodule.finrank_sup_add_finrank_inf_eq U₀ (Submodule.span K {w})
    rw [hinf, finrank_bot, add_zero, finrank_span_singleton hw0] at hdim_sup
    have hlt : Module.finrank K U₀ < d := hV ▸ Submodule.finrank_lt hU₀
    rw [hrange, Submodule.span_insert, sup_comm, hdim_sup]
    change Module.finrank K U₀ + 1 = min d (Module.finrank K U₀ + 1); omega

/-- Multi-step general-position vector extension over an infinite field: given `u₀ : Fin m → V`
in a `d`-dimensional `K`-vector space `V` with `1 ≤ k ≤ d` and `k ≤ kruskalRank K u₀`, for every
`q : ℕ` there exists `u : Fin (m + q) → V` extending `u₀` on `Fin.castAdd q` with
`k ≤ kruskalRank K u` and
`Module.finrank K (Submodule.span K (Set.range u)) = min d (dim span u₀ + q)`. -/
theorem exists_extend_kruskalRank [Infinite K] {m d k : ℕ} [FiniteDimensional K V]
    (hV : Module.finrank K V = d) (hk1 : 1 ≤ k) (hkd : k ≤ d) {u₀ : Fin m → V}
    (hu₀ : k ≤ kruskalRank K u₀) (q : ℕ) :
    ∃ u : Fin (m + q) → V,
      (∀ i : Fin m, u (Fin.castAdd q i) = u₀ i) ∧
      k ≤ kruskalRank K u ∧
      Module.finrank K (Submodule.span K (Set.range u)) =
        min d (Module.finrank K (Submodule.span K (Set.range u₀)) + q) := by
  induction q with
  | zero =>
    have hle : Module.finrank K (Submodule.span K (Set.range u₀)) ≤ d :=
      (Submodule.finrank_le _).trans_eq hV
    exact ⟨u₀, fun _ ↦ rfl, hu₀, by omega⟩
  | succ q ih =>
    obtain ⟨u₁, hext₁, hkr₁, hdim₁⟩ := ih
    obtain ⟨w, _, hkr₂, hdim₂⟩ := exists_extend_snoc_kruskalRank hV hk1 hkd hkr₁
    refine ⟨Fin.snoc u₁ w, fun i ↦ ?_, hkr₂, by rw [hdim₂, hdim₁]; omega⟩
    rw [show Fin.castAdd (q + 1) i = Fin.castSucc (Fin.castAdd q i) from Fin.ext rfl,
      Fin.snoc_castSucc, hext₁]

end ExtendKruskalRank

end Module

/-! ### Product-tensor decompositions, identifiability, and mode flattening rank -/

namespace PiTensorProduct

section ProductTensorRank

variable {K ι : Type*} [Field K]

/-- Over a field `K` and a nonempty finite index type `ι`, `T` has tensor rank at most `r` iff it
is a sum of `r' ≤ r` elements of `puncturedSegreCone K V`. -/
theorem hasTensorRankAtMost_iff_puncturedSegreCone [Finite ι] [Nonempty ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    {r : ℕ} {T : ⨂[K] i, V i} :
    HasTensorRankAtMost K V r T ↔
      ∃ (r' : ℕ) (_ : r' ≤ r) (y : Fin r' → ⨂[K] i, V i),
        (∀ b, y b ∈ puncturedSegreCone K V) ∧ ∑ b, y b = T := by
  classical
  constructor
  · rintro ⟨f, rfl⟩
    let S : Finset (Fin r) := Finset.univ.filter fun a ↦ (⨂ₜ[K] i, f a i) ≠ 0
    let e' : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    refine ⟨S.card, by simpa using Finset.card_le_univ S, fun b ↦ ⨂ₜ[K] i, f (e' b).val i,
      fun b ↦ ?_, ?_⟩
    · rw [puncturedSegreCone_eq_diff_zero]
      exact ⟨⟨f (e' b).val, rfl⟩, (Finset.mem_filter.mp (e' b).property).2⟩
    · rw [e'.sum_comp (fun a : S ↦ ⨂ₜ[K] i, f a.val i),
        Finset.sum_coe_sort S (fun a : Fin r ↦ ⨂ₜ[K] i, f a i)]
      exact Finset.sum_subset (Finset.subset_univ S) fun a _ ha ↦ by
        simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] using ha
  · rintro ⟨r', hr', y, hy, rfl⟩
    choose f _ hf_eq using fun b ↦ (mem_puncturedSegreCone_iff.mp (hy b))
    exact HasTensorRankAtMost.mono hr' ⟨f, Finset.sum_congr rfl fun b _ ↦ hf_eq b⟩

/-- Every summand of a minimal tensor-rank decomposition belongs to `puncturedSegreCone K V`. -/
theorem mem_puncturedSegreCone_of_tensorRank_eq [Finite ι] [Nonempty ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    {r : ℕ} {T : ⨂[K] i, V i} (hr : tensorRank K V T = r)
    {f : Fin r → ∀ i, V i} (hf : ∑ a : Fin r, (⨂ₜ[K] i, f a i) = T) (a : Fin r) :
    (⨂ₜ[K] i, f a i) ∈ puncturedSegreCone K V := by
  classical
  rw [puncturedSegreCone_eq_diff_zero]
  refine ⟨⟨f a, rfl⟩, fun hzero ↦ ?_⟩
  let S : Finset (Fin r) := Finset.univ.erase a
  let e : Fin (r - 1) ≃ S := (Fintype.equivFinOfCardEq (by simp [S])).symm
  have hsum : ∑ b : Fin (r - 1), (⨂ₜ[K] i, f (e b).val i) = T := by
    rw [e.sum_comp (fun c : S ↦ ⨂ₜ[K] i, f c.val i),
      Finset.sum_coe_sort S (fun c : Fin r ↦ ⨂ₜ[K] i, f c i), ← hf]
    have hadd :=
      Finset.add_sum_erase Finset.univ (fun c : Fin r ↦ ⨂ₜ[K] i, f c i) (Finset.mem_univ a)
    rwa [Set.mem_singleton_iff.mp hzero, zero_add] at hadd
  have hle : tensorRank K V T ≤ r - 1 := tensorRank_le_iff.mpr ⟨fun b ↦ f (e b).val, hsum⟩
  have hrpos : 0 < r := Fin.pos a
  omega

/-- Every factor tuple in a minimal tensor-rank decomposition belongs to `NonzeroFactors V`. -/
theorem mem_nonzeroFactors_of_tensorRank_eq [Finite ι] [Nonempty ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    {r : ℕ} {T : ⨂[K] i, V i} (hr : tensorRank K V T = r)
    {f : Fin r → ∀ i, V i} (hf : ∑ a : Fin r, (⨂ₜ[K] i, f a i) = T) (a : Fin r) :
    f a ∈ NonzeroFactors V := by
  classical
  have hmem := mem_puncturedSegreCone_of_tensorRank_eq hr hf a
  rw [puncturedSegreCone_eq_diff_zero] at hmem
  intro i hi; apply hmem.2
  have hupd : f a = Function.update (f a) i 0 := funext fun j ↦ by
    by_cases hj : j = i
    · subst hj; simpa using hi
    · simp [hj]
  exact hupd ▸ (tprod K).map_update_zero (f a) i

end ProductTensorRank

section Identifiability

private theorem multiset_map_equiv_univ {α β : Type*} [Fintype α] [Fintype β] (e : β ≃ α) :
    Multiset.map e Finset.univ.val = (Finset.univ : Finset α).val := by
  change Multiset.map e.toEmbedding Finset.univ.val = (Finset.univ : Finset α).val
  rw [← Finset.map_val]; congr 1; ext a
  simp only [Finset.mem_map, Finset.mem_univ, Equiv.coe_toEmbedding, true_and, iff_true]
  exact ⟨e.symm a, e.apply_symm_apply a⟩

private theorem multiset_map_fin_eq_iff_exists_equiv {X : Type*} :
    ∀ {r : ℕ} (y x : Fin r → X),
      Multiset.map y Finset.univ.val = Multiset.map x Finset.univ.val ↔
        ∃ σ : Fin r ≃ Fin r, ∀ b, y b = x (σ b)
  | 0, _, _ => ⟨fun _ ↦ ⟨Equiv.refl _, fun b ↦ b.elim0⟩, fun _ ↦ by simp⟩
  | r + 1, y, x => by
    classical
    refine ⟨fun hm ↦ ?_, fun ⟨σ, hσ⟩ ↦ by
      rw [show y = x ∘ σ from funext hσ, ← Multiset.map_map, multiset_map_equiv_univ σ]⟩
    have hmem : y (Fin.last r) ∈ Multiset.map x Finset.univ.val :=
      hm ▸ Multiset.mem_map_of_mem y (Finset.mem_val.mpr (Finset.mem_univ _))
    rcases Multiset.mem_map.mp hmem with ⟨a₀, _, ha₀⟩
    let τ : Equiv.Perm (Fin (r + 1)) := Equiv.swap a₀ (Fin.last r)
    have hτ_last : x (τ (Fin.last r)) = y (Fin.last r) := by simp [τ, ha₀]
    have hsplit : ∀ z : Fin (r + 1) → X, Multiset.map z Finset.univ.val =
        z (Fin.last r) ::ₘ Multiset.map (fun i : Fin r ↦ z i.castSucc) Finset.univ.val := fun z ↦ by
      have huniv : (Finset.univ : Finset (Fin (r + 1))) =
          insert (Fin.last r) (Finset.univ.map Fin.castSuccEmb) := by
        ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map,
          Fin.castSuccEmb_apply, true_and, true_iff]
        exact Fin.lastCases (Or.inl rfl) (fun j ↦ Or.inr ⟨j, rfl⟩) i
      rw [huniv, Finset.insert_val_of_notMem (by simp [Fin.castSucc_ne_last]), Multiset.map_cons,
        Finset.map_val, Multiset.map_map]; rfl
    have hmτ : Multiset.map (x ∘ τ) Finset.univ.val = Multiset.map x Finset.univ.val := by
      rw [← Multiset.map_map, multiset_map_equiv_univ τ]
    rw [← hmτ, hsplit y, hsplit (x ∘ τ), Function.comp_apply, hτ_last] at hm
    obtain ⟨σ₀, hσ₀⟩ := (multiset_map_fin_eq_iff_exists_equiv
      (fun i : Fin r ↦ y i.castSucc) (fun i : Fin r ↦ x (τ i.castSucc))).mp
      ((Multiset.cons_inj_right _).mp hm)
    let σ₁ : Fin (r + 1) ≃ Fin (r + 1) :=
      ⟨Fin.lastCases (Fin.last r) (fun i ↦ (σ₀ i).castSucc),
        Fin.lastCases (Fin.last r) (fun i ↦ (σ₀.symm i).castSucc),
        fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i,
        fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i⟩
    exact ⟨σ₁.trans τ, fun b ↦
      Fin.lastCases (by simp [σ₁, hτ_last]) (fun j ↦ by simpa [σ₁] using hσ₀ j) b⟩

/-- Equality of multisets of values of `y : β → X` and `x : α → X` on finite index types holds if
and only if `y` and `x` agree up to an index bijection `σ : β ≃ α`. -/
theorem multiset_map_eq_iff_exists_equiv {α β X : Type*} [Fintype α] [Fintype β]
    (y : β → X) (x : α → X) :
    Multiset.map y Finset.univ.val = Multiset.map x Finset.univ.val ↔
      ∃ σ : β ≃ α, ∀ b, y b = x (σ b) := by
  refine ⟨fun hm ↦ ?_, fun ⟨σ, hσ⟩ ↦ by
    rw [show y = x ∘ σ from funext hσ, ← Multiset.map_map, multiset_map_equiv_univ σ]⟩
  have hcard : Fintype.card β = Fintype.card α := by simpa using congrArg Multiset.card hm
  let eβ : Fin (Fintype.card β) ≃ β := (Fintype.equivFin β).symm
  let eα : Fin (Fintype.card β) ≃ α := (Fintype.equivFinOfCardEq hcard.symm).symm
  have hm' : Multiset.map (y ∘ eβ) Finset.univ.val = Multiset.map (x ∘ eα) Finset.univ.val := by
    rw [← Multiset.map_map, ← Multiset.map_map, multiset_map_equiv_univ eβ,
      multiset_map_equiv_univ eα, hm]
  obtain ⟨σ, hσ⟩ := (multiset_map_fin_eq_iff_exists_equiv (y ∘ eβ) (x ∘ eα)).mp hm'
  exact ⟨eβ.symm.trans (σ.trans eα), fun b ↦ by simpa using hσ (eβ.symm b)⟩

variable {K ι α β : Type*} [Field K]

variable (K) in
/-- Predicate asserting that `∑ a, x a` is the unique tensor rank decomposition of its sum: every
`x a` lies in `puncturedSegreCone K V`, and any decomposition of `∑ a, x a` into `r ≤ |α|`
punctured Segre cone tensors agrees with `x` up to an index bijection `σ : Fin r ≃ α`. -/
def IsUniqueTensorRankDecomp [Fintype α] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] (x : α → ⨂[K] i, V i) : Prop :=
  (∀ a, x a ∈ puncturedSegreCone K V) ∧
    ∀ (r : ℕ) (y : Fin r → ⨂[K] i, V i),
      r ≤ Fintype.card α → (∀ b, y b ∈ puncturedSegreCone K V) →
      ∑ b, y b = ∑ a, x a → ∃ σ : Fin r ≃ α, ∀ b, y b = x (σ b)

/-- Logical characterization of `PiTensorProduct.IsUniqueTensorRankDecomp`. -/
@[grind =]
theorem isUniqueTensorRankDecomp_iff [Fintype α] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] {x : α → ⨂[K] i, V i} :
    IsUniqueTensorRankDecomp K x ↔
      (∀ a, x a ∈ puncturedSegreCone K V) ∧
        ∀ (r : ℕ) (y : Fin r → ⨂[K] i, V i),
          r ≤ Fintype.card α → (∀ b, y b ∈ puncturedSegreCone K V) →
          ∑ b, y b = ∑ a, x a → ∃ σ : Fin r ≃ α, ∀ b, y b = x (σ b) := Iff.rfl

/-- Multiset characterization of `PiTensorProduct.IsUniqueTensorRankDecomp`. -/
theorem isUniqueTensorRankDecomp_iff_multiset [Fintype α] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] {x : α → ⨂[K] i, V i} :
    IsUniqueTensorRankDecomp K x ↔
      (∀ a, x a ∈ puncturedSegreCone K V) ∧
        ∀ (r : ℕ) (y : Fin r → ⨂[K] i, V i),
          r ≤ Fintype.card α → (∀ b, y b ∈ puncturedSegreCone K V) →
          ∑ b, y b = ∑ a, x a →
            r = Fintype.card α ∧
              Multiset.map y Finset.univ.val = Multiset.map x Finset.univ.val := by
  rw [isUniqueTensorRankDecomp_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  rw [multiset_map_eq_iff_exists_equiv]
  exact ⟨fun ⟨σ, hσ⟩ ↦ ⟨by simpa using Fintype.card_congr σ, ⟨σ, hσ⟩⟩, fun ⟨_, h⟩ ↦ h⟩

/-- Reindexing along an equivalence preserves `PiTensorProduct.IsUniqueTensorRankDecomp`. -/
@[simp, grind =]
theorem IsUniqueTensorRankDecomp.comp_equiv_iff [Fintype α] [Fintype β]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (e : β ≃ α) {x : α → ⨂[K] i, V i} :
    IsUniqueTensorRankDecomp K (x ∘ e) ↔ IsUniqueTensorRankDecomp K x := by
  simp only [isUniqueTensorRankDecomp_iff, Function.comp_apply, Fintype.card_congr e, e.sum_comp x]
  refine and_congr ⟨fun h a ↦ by simpa using h (e.symm a), fun h b ↦ h (e b)⟩ ?_
  refine forall_congr' fun _ ↦ forall_congr' fun _ ↦
    imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  exact ⟨fun ⟨σ, hσ⟩ ↦ ⟨σ.trans e, hσ⟩,
    fun ⟨σ, hσ⟩ ↦ ⟨σ.trans e.symm, fun b ↦ by simpa using hσ b⟩⟩

/-- If `x : α → ⨂[K] i, V i` is a unique tensor rank decomposition, then the tensor rank of
`∑ a, x a` equals `Fintype.card α`. -/
theorem IsUniqueTensorRankDecomp.tensorRank_eq_card [Finite ι] [Nonempty ι] [Fintype α]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    {x : α → ⨂[K] i, V i} (hx : IsUniqueTensorRankDecomp K x) :
    tensorRank K V (∑ a, x a) = Fintype.card α := by
  have hle : tensorRank K V (∑ a, x a) ≤ Fintype.card α := by
    rw [tensorRank_le_iff, hasTensorRankAtMost_iff_puncturedSegreCone]
    let e := (Fintype.equivFin α).symm
    exact ⟨Fintype.card α, le_rfl, x ∘ e, fun b ↦ hx.1 (e b), e.sum_comp x⟩
  refine le_antisymm hle ?_
  rcases hasTensorRankAtMost_iff_puncturedSegreCone.mp
      (tensorRank_le_iff.mp (le_refl (tensorRank K V (∑ a, x a)))) with ⟨r', hr', y, hy, hysum⟩
  obtain ⟨σ, _⟩ := hx.2 r' y (hr'.trans hle) hy hysum
  have hcard : r' = Fintype.card α := by simpa using Fintype.card_congr σ
  omega

variable (K) in
/-- Predicate asserting that the product-tensor decomposition `∑ a, ⨂ₜ[K] i, x a i` is unique in
subsystem `j : ι`: every `x a ∈ NonzeroFactors V`, and for any decomposition into `r ≤ |α|`
nonzero pure tensors with the same sum, there is an index bijection `σ : Fin r ≃ α` such that
`x (σ b) j ∈ Submodule.span K {y b j}` for every `b : Fin r`. -/
def IsUniqueInSubsystem [Fintype α] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] (j : ι) (x : α → ∀ i, V i) : Prop :=
  (∀ a, x a ∈ NonzeroFactors V) ∧
    ∀ (r : ℕ) (y : Fin r → ∀ i, V i),
      r ≤ Fintype.card α → (∀ b, y b ∈ NonzeroFactors V) →
      ∑ b, (⨂ₜ[K] i, y b i) = ∑ a, (⨂ₜ[K] i, x a i) →
      ∃ σ : Fin r ≃ α, ∀ b, x (σ b) j ∈ Submodule.span K {y b j}

/-- Logical characterization of `PiTensorProduct.IsUniqueInSubsystem`. -/
@[grind =]
theorem isUniqueInSubsystem_iff [Fintype α] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] {j : ι} {x : α → ∀ i, V i} :
    IsUniqueInSubsystem K j x ↔
      (∀ a, x a ∈ NonzeroFactors V) ∧
        ∀ (r : ℕ) (y : Fin r → ∀ i, V i),
          r ≤ Fintype.card α → (∀ b, y b ∈ NonzeroFactors V) →
          ∑ b, (⨂ₜ[K] i, y b i) = ∑ a, (⨂ₜ[K] i, x a i) →
          ∃ σ : Fin r ≃ α, ∀ b, x (σ b) j ∈ Submodule.span K {y b j} := Iff.rfl

/-- A unique tensor rank decomposition is unique in every subsystem `j : ι`. -/
theorem IsUniqueTensorRankDecomp.isUniqueInSubsystem [Finite ι] [Fintype α] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] {x : α → ∀ i, V i}
    (hx_nz : ∀ a, x a ∈ NonzeroFactors V)
    (hx : IsUniqueTensorRankDecomp K (fun a ↦ ⨂ₜ[K] i, x a i)) (j : ι) :
    IsUniqueInSubsystem K j x := by
  cases nonempty_fintype ι
  refine ⟨hx_nz, fun r y hr hy hsum ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := hx.2 r (fun b ↦ ⨂ₜ[K] i, y b i) hr (fun b ↦ ⟨y b, hy b, rfl⟩) hsum
  refine ⟨σ, fun b ↦ ?_⟩
  rcases (tprod_eq_tprod_iff_segreScaleEquiv (hx_nz (σ b))).mp (hσ b).symm with ⟨μ, _, hμ⟩
  exact Submodule.mem_span_singleton.mpr ⟨μ j, (hμ j).symm⟩

end Identifiability

section FlatteningRank

variable {R K ι : Type*}

/-- Mode-`j` flattening linear map associated to a tensor `T : ⨂[R] i, V i`, sending a dual
functional `f : Module.Dual R (V j)` to its contraction against the `j`-th slot of `T` in
`⨂[R] i : ({j}ᶜ : Set ι), V i`. -/
noncomputable def modeFlattening (R : Type*) [CommSemiring R] {ι : Type*} [DecidableEq ι]
    (V : ι → Type*) [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)] (j : ι)
    (T : ⨂[R] i, V i) :
    Module.Dual R (V j) →ₗ[R] ⨂[R] i : ({j}ᶜ : Set ι), V i where
  toFun f :=
    TensorProduct.lid R (⨂[R] i : ({j}ᶜ : Set ι), V i)
      (TensorProduct.map f LinearMap.id ((singleSlotInsertEquiv R V j).symm T))
  map_add' f g := by
    induction ((singleSlotInsertEquiv R V j).symm T) using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [TensorProduct.map_tmul, LinearMap.add_apply, LinearMap.id_apply,
        TensorProduct.lid_tmul, add_smul]
    | add _ _ ih₁ ih₂ => simp only [map_add]; rw [ih₁, ih₂, add_add_add_comm]
  map_smul' c f := by
    induction ((singleSlotInsertEquiv R V j).symm T) using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [TensorProduct.map_tmul, LinearMap.smul_apply, LinearMap.id_apply,
        TensorProduct.lid_tmul, smul_eq_mul, mul_smul, RingHom.id_apply]
    | add _ _ ih₁ ih₂ => simp only [map_add, RingHom.id_apply, smul_add]; rw [ih₁, ih₂]; rfl

/-- Unfolding formula for `PiTensorProduct.modeFlattening`. -/
theorem modeFlattening_def [CommSemiring R] [DecidableEq ι] (V : ι → Type*)
    [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)] (j : ι) (T : ⨂[R] i, V i)
    (f : Module.Dual R (V j)) :
    modeFlattening R V j T f =
      TensorProduct.lid R (⨂[R] i : ({j}ᶜ : Set ι), V i)
        (TensorProduct.map f LinearMap.id ((singleSlotInsertEquiv R V j).symm T)) := rfl

/-- Evaluation of `PiTensorProduct.modeFlattening` on a pure tensor `⨂ₜ[R] i, m i`. -/
@[simp, grind =]
theorem modeFlattening_tprod [CommSemiring R] [DecidableEq ι] {V : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)] (j : ι) (m : ∀ i, V i)
    (f : Module.Dual R (V j)) :
    modeFlattening R V j (⨂ₜ[R] i, m i) f = f (m j) • ⨂ₜ[R] i : ({j}ᶜ : Set ι), m i := by
  simp [modeFlattening]

/-- `PiTensorProduct.modeFlattening` maps `0` to `0`. -/
@[simp]
theorem modeFlattening_zero [CommSemiring R] [DecidableEq ι] (V : ι → Type*)
    [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)] (j : ι) :
    modeFlattening R V j (0 : ⨂[R] i, V i) = 0 := by ext f; simp [modeFlattening]

/-- `PiTensorProduct.modeFlattening` is additive in the tensor argument `T`. -/
@[simp]
theorem modeFlattening_add [CommSemiring R] [DecidableEq ι] {V : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)] (j : ι) (T₁ T₂ : ⨂[R] i, V i) :
    modeFlattening R V j (T₁ + T₂) = modeFlattening R V j T₁ + modeFlattening R V j T₂ := by
  ext f; simp [modeFlattening]

/-- `PiTensorProduct.modeFlattening` is `R`-linear in the tensor argument `T`. -/
@[simp]
theorem modeFlattening_smul [CommSemiring R] [DecidableEq ι] {V : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)] (j : ι) (c : R) (T : ⨂[R] i, V i) :
    modeFlattening R V j (c • T) = c • modeFlattening R V j T := by ext f; simp [modeFlattening]

/-- `PiTensorProduct.modeFlattening` distributes over finite sums of tensors. -/
theorem modeFlattening_sum [CommSemiring R] [DecidableEq ι] {V : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)] {α : Type*} (s : Finset α)
    (j : ι) (g : α → ⨂[R] i, V i) :
    modeFlattening R V j (∑ a ∈ s, g a) = ∑ a ∈ s, modeFlattening R V j (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Unconditional finite-dimensionality of `LinearMap.range (modeFlattening K V j T)` over any
field `K`, without assuming `FiniteDimensional K (V i)`. -/
theorem finiteDimensional_range_modeFlattening [Field K] [DecidableEq ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] (j : ι) (T : ⨂[K] i, V i) :
    FiniteDimensional K (LinearMap.range (modeFlattening K V j T)) := by
  induction T using PiTensorProduct.induction_on with
  | smul_tprod r m =>
    have : FiniteDimensional K (Submodule.span K {⨂ₜ[K] i : ({j}ᶜ : Set ι), m i}) :=
      FiniteDimensional.span_of_finite K (Set.finite_singleton _)
    refine Submodule.finiteDimensional_of_le
      (S₂ := Submodule.span K {⨂ₜ[K] i : ({j}ᶜ : Set ι), m i}) ?_
    rintro _ ⟨f, rfl⟩
    rw [modeFlattening_smul, LinearMap.smul_apply, modeFlattening_tprod, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  | add T₁ T₂ _ _ =>
    refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (modeFlattening K V j T₁) ⊔
      LinearMap.range (modeFlattening K V j T₂)) ?_
    rintro _ ⟨f, rfl⟩
    rw [modeFlattening_add, LinearMap.add_apply]; exact Submodule.add_mem_sup ⟨f, rfl⟩ ⟨f, rfl⟩

/-- The mode-`j` flattening rank of a tensor `T : ⨂[K] i, V i`: the `K`-dimension of the range of
`modeFlattening K V j T`. -/
noncomputable def flatteningRank (K : Type*) [Field K] {ι : Type*} [DecidableEq ι]
    (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] (j : ι)
    (T : ⨂[K] i, V i) : ℕ :=
  Module.finrank K (LinearMap.range (modeFlattening K V j T))

/-- Unfolding definition of `PiTensorProduct.flatteningRank`. -/
theorem flatteningRank_def [Field K] [DecidableEq ι] (V : ι → Type*)
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] (j : ι) (T : ⨂[K] i, V i) :
    flatteningRank K V j T = Module.finrank K (LinearMap.range (modeFlattening K V j T)) := rfl

/-- The mode-`j` flattening rank of any tensor `T` is bounded above by its CP tensor rank. -/
theorem flatteningRank_le_tensorRank [Field K] [DecidableEq ι] [Nonempty ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] (j : ι) (T : ⨂[K] i, V i) :
    flatteningRank K V j T ≤ tensorRank K V T := by
  obtain ⟨f, hf⟩ := tensorRank_le_iff.mp (le_refl (tensorRank K V T))
  let W : Submodule K (⨂[K] i : ({j}ᶜ : Set ι), V i) :=
    Submodule.span K (Set.range fun a : Fin (tensorRank K V T) ↦ ⨂ₜ[K] i : ({j}ᶜ : Set ι), f a i)
  have hle : LinearMap.range (modeFlattening K V j T) ≤ W := by
    rintro _ ⟨φ, rfl⟩
    rw [← hf, modeFlattening_sum, LinearMap.sum_apply]
    refine Submodule.sum_mem W fun a _ ↦ ?_
    rw [modeFlattening_tprod]
    exact Submodule.smul_mem W _ (Submodule.subset_span ⟨a, rfl⟩)
  have hfin : FiniteDimensional K W := FiniteDimensional.span_of_finite K (Set.finite_range _)
  have h1 : flatteningRank K V j T ≤ Module.finrank K W := Submodule.finrank_mono hle
  have h2 : Module.finrank K W ≤ tensorRank K V T := by
    simpa only [W, Set.finrank, Fintype.card_fin] using finrank_range_le_card (R := K)
      (fun a : Fin (tensorRank K V T) ↦ ⨂ₜ[K] i : ({j}ᶜ : Set ι), f a i)
  exact h1.trans h2

/-- For a binary tensor product (`ι = Fin 2`) over any field `K` (without finite-dimensionality
assumptions on `V 0` or `V 1`), the CP tensor rank of `T` equals its mode-`0` flattening rank. -/
theorem tensorRank_fin_two_eq_flatteningRank [Field K] {V : Fin 2 → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] (T : ⨂[K] i : Fin 2, V i) :
    tensorRank K V T = flatteningRank K V 0 T := by
  classical
  refine le_antisymm ?_ (flatteningRank_le_tensorRank 0 T)
  let Y := ⨂[K] i : ({(0 : Fin 2)}ᶜ : Set (Fin 2)), V i
  let z : V 0 ⊗[K] Y := (singleSlotInsertEquiv K V 0).symm T
  have hz_sum : ∃ (n : ℕ) (u : Fin n → V 0) (y : Fin n → Y), z = ∑ k : Fin n, u k ⊗ₜ[K] y k := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => exact ⟨1, fun _ ↦ a, fun _ ↦ b, by simp⟩
    | add z₁ z₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨n₁, u₁, y₁, hz₁⟩; rcases ih₂ with ⟨n₂, u₂, y₂, hz₂⟩
      refine ⟨n₁ + n₂, Fin.addCases u₁ u₂, Fin.addCases y₁ y₂, ?_⟩
      rw [hz₁, hz₂, Fin.sum_univ_add]; simp
  rcases hz_sum with ⟨n, u, y, hz⟩
  let U : Submodule K (V 0) := Submodule.span K (Set.range u)
  have hfinU : FiniteDimensional K U := FiniteDimensional.span_of_finite K (Set.finite_range u)
  let c : Module.Basis (Fin (Module.finrank K U)) K U := Module.finBasis K U
  let s := Module.finrank K U
  let y' : Fin s → Y := fun t ↦ ∑ k : Fin n, c.repr ⟨u k, Submodule.subset_span ⟨k, rfl⟩⟩ t • y k
  have hz' : z = ∑ t : Fin s, (c t : V 0) ⊗ₜ[K] y' t := by
    rw [hz]
    have hu : ∀ k : Fin n, u k = ∑ t : Fin s,
        c.repr ⟨u k, Submodule.subset_span ⟨k, rfl⟩⟩ t • (c t : V 0) := fun k ↦ by
      have h := congrArg Subtype.val (c.sum_repr ⟨u k, Submodule.subset_span ⟨k, rfl⟩⟩)
      rw [Submodule.coe_sum] at h; simpa only [Submodule.coe_smul] using h.symm
    calc ∑ k : Fin n, u k ⊗ₜ[K] y k
        = ∑ k : Fin n, ∑ t : Fin s,
            (c t : V 0) ⊗ₜ[K] (c.repr ⟨u k, Submodule.subset_span ⟨k, rfl⟩⟩ t • y k) :=
          Finset.sum_congr rfl fun k _ ↦ by
            refine (congrArg (· ⊗ₜ[K] y k) (hu k)).trans ?_
            rw [TensorProduct.sum_tmul]
            exact Finset.sum_congr rfl fun t _ ↦ TensorProduct.smul_tmul _ _ _
      _ = ∑ t : Fin s, (c t : V 0) ⊗ₜ[K] y' t := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun t _ ↦ by rw [TensorProduct.tmul_sum]
  have hy'_mem : ∀ t : Fin s, y' t ∈ LinearMap.range (modeFlattening K V 0 T) := fun t ↦ by
    obtain ⟨U', hU'⟩ := Submodule.exists_isCompl U
    let projU : V 0 →ₗ[K] U := Submodule.projectionOnto U U' hU'
    let φ : Module.Dual K (V 0) := (c.dualBasis t).comp projU
    refine ⟨φ, ?_⟩
    change TensorProduct.lid K Y (TensorProduct.map φ LinearMap.id z) = y' t
    rw [hz', map_sum, map_sum]
    have hterm : ∀ t' : Fin s,
        TensorProduct.lid K Y (TensorProduct.map φ LinearMap.id ((c t' : V 0) ⊗ₜ[K] y' t')) =
          if t' = t then y' t else 0 := fun t' ↦ by
      have hproj : projU (c t' : V 0) = c t' := Submodule.projectionOnto_apply_left hU' (c t')
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul, φ,
        LinearMap.comp_apply, hproj, Module.Basis.dualBasis_apply_self]
      by_cases htt : t = t'
      · subst htt; simp
      · simp [Ne.symm htt]
    rw [Finset.sum_congr rfl fun t' _ ↦ hterm t']; simp
  have hfinW := finiteDimensional_range_modeFlattening (K := K) (V := V) 0 T
  let r := flatteningRank K V 0 T
  let b : Module.Basis (Fin r) K (LinearMap.range (modeFlattening K V 0 T)) := Module.finBasis K _
  let e₁ : Y ≃ₗ[K] V 1 :=
    subsingletonEquiv (s := fun i : ({(0 : Fin 2)}ᶜ : Set (Fin 2)) ↦ V i) ⟨1, by decide⟩
  let f : Fin r → ∀ i : Fin 2, V i := fun a ↦
    Fin.cases (∑ t : Fin s, b.repr ⟨y' t, hy'_mem t⟩ a • (c t : V 0))
      (Fin.cases (e₁ (b a).val) finZeroElim)
  rw [tensorRank_le_iff]; refine ⟨f, ?_⟩
  apply (singleSlotInsertEquiv K V 0).symm.injective; rw [map_sum]
  change ∑ a : Fin r, (singleSlotInsertEquiv K V 0).symm (⨂ₜ[K] i, f a i) = z
  have hba : ∀ a : Fin r, (⨂ₜ[K] i : ({(0 : Fin 2)}ᶜ : Set (Fin 2)), f a i) = (b a).val :=
      fun a ↦ by
    apply e₁.injective; rw [subsingletonEquiv_apply_tprod]; rfl
  calc ∑ a : Fin r, (singleSlotInsertEquiv K V 0).symm (⨂ₜ[K] i, f a i)
      = ∑ a : Fin r, ∑ t : Fin s, (c t : V 0) ⊗ₜ[K] (b.repr ⟨y' t, hy'_mem t⟩ a • (b a).val) :=
        Finset.sum_congr rfl fun a _ ↦ by
          rw [singleSlotInsertEquiv_symm_tprod, hba a]
          change (∑ t : Fin s, b.repr ⟨y' t, hy'_mem t⟩ a • (c t : V 0)) ⊗ₜ[K] (b a).val = _
          rw [TensorProduct.sum_tmul]
          exact Finset.sum_congr rfl fun t _ ↦ TensorProduct.smul_tmul _ _ _
    _ = ∑ t : Fin s, (c t : V 0) ⊗ₜ[K] (∑ a : Fin r, b.repr ⟨y' t, hy'_mem t⟩ a • (b a).val) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t _ ↦ by rw [TensorProduct.tmul_sum]
    _ = ∑ t : Fin s, (c t : V 0) ⊗ₜ[K] y' t := Finset.sum_congr rfl fun t _ ↦ by
        have hrepr := congrArg Subtype.val (b.sum_repr ⟨y' t, hy'_mem t⟩)
        rw [Submodule.coe_sum] at hrepr
        exact congrArg ((c t : V 0) ⊗ₜ[K] ·) (by simpa only [Submodule.coe_smul] using hrepr)
    _ = z := hz'.symm

end FlatteningRank

end PiTensorProduct

/-! ### Symmetric tensor-power Waring rank and identifiability -/

namespace TensorPower

section WaringRank

/-- A homogeneous tensor `T : ⨂[R]^m W` has Waring rank at most `r` if it is a linear combination
of `r` diagonal pure tensor powers `tprodPow R m (u a)`. -/
def HasWaringRankAtMost (R : Type*) [CommSemiring R] (m r : ℕ) {W : Type*}
    [AddCommMonoid W] [Module R W] (T : ⨂[R]^m W) : Prop :=
  ∃ (c : Fin r → R) (u : Fin r → W), ∑ a : Fin r, c a • tprodPow R m (u a) = T

/-- Unfolding characterization of `TensorPower.HasWaringRankAtMost`. -/
theorem hasWaringRankAtMost_iff {R W : Type*} [CommSemiring R] [AddCommMonoid W] [Module R W]
    {m r : ℕ} {T : ⨂[R]^m W} :
    HasWaringRankAtMost R m r T ↔
      ∃ (c : Fin r → R) (u : Fin r → W), ∑ a : Fin r, c a • tprodPow R m (u a) = T := Iff.rfl

/-- A tensor has Waring rank at most `0` iff it equals `0`. -/
@[simp]
theorem hasWaringRankAtMost_zero_iff {R W : Type*} [CommSemiring R] [AddCommMonoid W] [Module R W]
    {m : ℕ} {T : ⨂[R]^m W} :
    HasWaringRankAtMost R m 0 T ↔ T = 0 :=
  ⟨fun ⟨_, _, h⟩ ↦ by simpa using h.symm, fun h ↦ ⟨Fin.elim0, Fin.elim0, by simp [h]⟩⟩

/-- `TensorPower.HasWaringRankAtMost` is monotone in the rank bound `r`. -/
theorem HasWaringRankAtMost.mono {R W : Type*} [CommSemiring R] [AddCommMonoid W] [Module R W]
    {m r₁ r₂ : ℕ} {T : ⨂[R]^m W} (h : HasWaringRankAtMost R m r₁ T) (hr : r₁ ≤ r₂) :
    HasWaringRankAtMost R m r₂ T := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  rcases h with ⟨c, u, rfl⟩
  exact ⟨Fin.addCases c (fun _ ↦ 0), Fin.addCases u (fun _ ↦ 0), by rw [Fin.sum_univ_add]; simp⟩

/-- `TensorPower.HasWaringRankAtMost` is preserved by scalar multiplication. -/
theorem HasWaringRankAtMost.smul {R W : Type*} [CommSemiring R] [AddCommMonoid W] [Module R W]
    {m r : ℕ} {T : ⨂[R]^m W} (h : HasWaringRankAtMost R m r T) (s : R) :
    HasWaringRankAtMost R m r (s • T) := by
  rcases h with ⟨c, u, rfl⟩
  refine ⟨fun a ↦ s * c a, u, ?_⟩
  rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun a _ ↦ mul_smul _ _ _

/-- `TensorPower.HasWaringRankAtMost` is subadditive under tensor addition. -/
theorem HasWaringRankAtMost.add {R W : Type*} [CommSemiring R] [AddCommMonoid W] [Module R W]
    {m r₁ r₂ : ℕ} {T₁ T₂ : ⨂[R]^m W} (h₁ : HasWaringRankAtMost R m r₁ T₁)
    (h₂ : HasWaringRankAtMost R m r₂ T₂) :
    HasWaringRankAtMost R m (r₁ + r₂) (T₁ + T₂) := by
  rcases h₁ with ⟨c₁, u₁, rfl⟩; rcases h₂ with ⟨c₂, u₂, rfl⟩
  exact ⟨Fin.addCases c₁ c₂, Fin.addCases u₁ u₂, by rw [Fin.sum_univ_add]; simp⟩

/-- The Waring rank of `T : ⨂[R]^m W`: the least `r : ℕ` for which `T` is a linear combination
of `r` diagonal pure tensor powers `tprodPow R m (u a)`. Note: returns `0` if no finite
symmetric decomposition exists; over a field `K` with `ringChar K = 0 ∨ m < ringChar K`, every
tensor in `PiTensorProduct.symmetricSubspace K (Fin m) W` admits a finite decomposition. -/
noncomputable def waringRank (R : Type*) [CommSemiring R] (m : ℕ) {W : Type*}
    [AddCommMonoid W] [Module R W] (T : ⨂[R]^m W) : ℕ :=
  sInf {r : ℕ | HasWaringRankAtMost R m r T}

/-- Unfolding definition of `TensorPower.waringRank`. -/
theorem waringRank_def {R W : Type*} [CommSemiring R] [AddCommMonoid W] [Module R W]
    (m : ℕ) (T : ⨂[R]^m W) :
    waringRank R m T = sInf {r : ℕ | HasWaringRankAtMost R m r T} := rfl

/-- Over a field `K`, `(m.factorial : K) ≠ 0` iff `ringChar K = 0` or `m < ringChar K`. -/
theorem natCast_factorial_ne_zero_iff_ringChar (K : Type*) [Field K] (m : ℕ) :
    (m.factorial : K) ≠ 0 ↔ ringChar K = 0 ∨ m < ringChar K := by
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | h0
  · have : Fact (ringChar K).Prime := ⟨hp⟩
    rw [← isUnit_iff_ne_zero, IsUnit.natCast_factorial_iff_of_charP (ringChar K)]
    exact ⟨Or.inr, fun h ↦ h.resolve_left hp.ne_zero⟩
  · have : CharP K 0 := ringChar.of_eq h0
    have : CharZero K := CharP.charP_to_charZero K
    simp [Nat.factorial_ne_zero]

/-- Over a field `K` with `ringChar K = 0 ∨ m < ringChar K`, every symmetric tensor in
`PiTensorProduct.symmetricSubspace K (Fin m) W` admits a finite Waring decomposition (via
polarization). -/
theorem exists_hasWaringRankAtMost_of_mem_symmetricSubspace {K W : Type*} [Field K]
    [AddCommGroup W] [Module K W] {m : ℕ} (hchar : ringChar K = 0 ∨ m < ringChar K)
    {T : ⨂[K]^m W} (hT : T ∈ PiTensorProduct.symmetricSubspace K (Fin m) W) :
    ∃ r : ℕ, HasWaringRankAtMost K m r T := by
  have hsym : ∀ z : ⨂[K]^m W, ∃ r : ℕ, HasWaringRankAtMost K m r
      (∑ σ : Equiv.Perm (Fin m), PiTensorProduct.reindex K (fun _ : Fin m ↦ W) σ z) := fun z ↦ by
    induction z using PiTensorProduct.induction_on with
    | smul_tprod c f =>
      have hpol : ∑ σ : Equiv.Perm (Fin m),
          PiTensorProduct.reindex K (fun _ : Fin m ↦ W) σ (c • ⨂ₜ[K] i, f i) =
          c • ∑ S : Finset (Fin m), (-1 : K) ^ S.card • tprodPow K m (∑ i ∈ Sᶜ, f i) := by
        simp_rw [map_smul, PiTensorProduct.reindex_tprod, ← Finset.smul_sum, tprodPow_def]
        congr 1
        rw [PiTensorProduct.sum_neg_one_pow_card_smul_tprod_sum_compl]
        exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin m))) (fun σ ↦ ⨂ₜ[K] i, f (σ i))
      rw [hpol]
      let e := (Fintype.equivFin (Finset (Fin m))).symm
      exact ⟨Fintype.card (Finset (Fin m)), HasWaringRankAtMost.smul
        ⟨fun a ↦ (-1 : K) ^ (e a).card, fun a ↦ ∑ i ∈ (e a)ᶜ, f i,
          e.sum_comp fun S : Finset (Fin m) ↦ (-1 : K) ^ S.card • tprodPow K m (∑ i ∈ Sᶜ, f i)⟩ c⟩
    | add z₁ z₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨r₁, h₁⟩; rcases ih₂ with ⟨r₂, h₂⟩
      exact ⟨r₁ + r₂, by simpa only [map_add, Finset.sum_add_distrib] using h₁.add h₂⟩
  rcases hsym T with ⟨r, hr⟩
  have hTsum : ∑ σ : Equiv.Perm (Fin m),
      PiTensorProduct.reindex K (fun _ : Fin m ↦ W) σ T = (m.factorial : K) • T := by
    simp_rw [PiTensorProduct.mem_symmetricSubspace_iff.mp hT, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, Nat.cast_smul_eq_nsmul K]
  rw [hTsum] at hr
  have hfac := (natCast_factorial_ne_zero_iff_ringChar K m).mpr hchar
  exact ⟨r, by simpa [smul_smul, inv_mul_cancel₀ hfac] using hr.smul (m.factorial : K)⁻¹⟩

/-- For a symmetric tensor `T` over a field with `ringChar K = 0 ∨ m < ringChar K`,
`waringRank K m T ≤ r` iff `HasWaringRankAtMost K m r T`. -/
theorem waringRank_le_iff_of_mem_symmetricSubspace {K W : Type*} [Field K]
    [AddCommGroup W] [Module K W] {m r : ℕ} (hchar : ringChar K = 0 ∨ m < ringChar K)
    {T : ⨂[K]^m W} (hT : T ∈ PiTensorProduct.symmetricSubspace K (Fin m) W) :
    waringRank K m T ≤ r ↔ HasWaringRankAtMost K m r T :=
  ⟨fun hle ↦ (Nat.sInf_mem (s := {r' | HasWaringRankAtMost K m r' T})
    (exists_hasWaringRankAtMost_of_mem_symmetricSubspace hchar hT)).mono hle,
    fun hr ↦ Nat.sInf_le hr⟩

/-- For a symmetric tensor `T` over a field with `ringChar K = 0 ∨ m < ringChar K`,
`waringRank K m T = 0` iff `T = 0`. -/
theorem waringRank_eq_zero_iff_of_mem_symmetricSubspace {K W : Type*} [Field K]
    [AddCommGroup W] [Module K W] {m : ℕ} (hchar : ringChar K = 0 ∨ m < ringChar K)
    {T : ⨂[K]^m W} (hT : T ∈ PiTensorProduct.symmetricSubspace K (Fin m) W) :
    waringRank K m T = 0 ↔ T = 0 := by
  rw [← Nat.le_zero, waringRank_le_iff_of_mem_symmetricSubspace hchar hT,
    hasWaringRankAtMost_zero_iff]

/-- For `m ≥ 1` (`[NeZero m]`), the tensor rank of a symmetric tensor `T : ⨂[K]^m W` is bounded
above by its Waring rank (under `ringChar K = 0 ∨ m < ringChar K`). -/
theorem tensorRank_le_waringRank_of_mem_symmetricSubspace {K W : Type*} [Field K]
    [AddCommGroup W] [Module K W] {m : ℕ} [NeZero m]
    (hchar : ringChar K = 0 ∨ m < ringChar K) {T : ⨂[K]^m W}
    (hT : T ∈ PiTensorProduct.symmetricSubspace K (Fin m) W) :
    PiTensorProduct.tensorRank K (fun _ : Fin m ↦ W) T ≤ waringRank K m T := by
  rcases (waringRank_le_iff_of_mem_symmetricSubspace hchar hT).mp le_rfl with ⟨c, u, hT_eq⟩
  rw [PiTensorProduct.tensorRank_le_iff]
  refine ⟨fun a i ↦ if i = 0 then c a • u a else u a,
    (Finset.sum_congr rfl fun a _ ↦ ?_).trans hT_eq⟩
  have hupd : (fun i : Fin m ↦ if i = 0 then c a • u a else u a) =
      Function.update (fun _ : Fin m ↦ u a) 0 (c a • u a) := by
    ext i; by_cases hi : i = 0 <;> simp [hi]
  rw [hupd, MultilinearMap.map_update_smul, Function.update_eq_self]; rfl

/-- A symmetric decomposition `∑ a, c a • tprodPow K m (v a)` with nonzero scalars and vectors is
the unique symmetric decomposition into at most `k` terms if every competing decomposition of
length `r ≤ k` with nonzero scalars/vectors and Kruskal rank `≥ min 2 r` (i.e. pairwise
non-collinear) agrees with it up to permutation. -/
def IsUniqueSymDecompAtMost (K : Type*) [Field K] (m k : ℕ) {W α : Type*}
    [AddCommGroup W] [Module K W] [Fintype α] (c : α → K) (v : α → W) : Prop :=
  (∀ a, c a ≠ 0) ∧ (∀ a, v a ≠ 0) ∧
    ∀ (r : ℕ) (d : Fin r → K) (u : Fin r → W),
      r ≤ k → (∀ b, d b ≠ 0) → (∀ b, u b ≠ 0) →
      ∑ b, d b • tprodPow K m (u b) = ∑ a, c a • tprodPow K m (v a) →
      min 2 r ≤ Module.kruskalRank K u →
      ∃ σ : Fin r ≃ α, ∀ b, d b • tprodPow K m (u b) = c (σ b) • tprodPow K m (v (σ b))

/-- Unfolding characterization of `TensorPower.IsUniqueSymDecompAtMost`. -/
theorem isUniqueSymDecompAtMost_iff {K W α : Type*} [Field K] [AddCommGroup W] [Module K W]
    [Fintype α] {m k : ℕ} {c : α → K} {v : α → W} :
    IsUniqueSymDecompAtMost K m k c v ↔
      (∀ a, c a ≠ 0) ∧ (∀ a, v a ≠ 0) ∧
        ∀ (r : ℕ) (d : Fin r → K) (u : Fin r → W),
          r ≤ k → (∀ b, d b ≠ 0) → (∀ b, u b ≠ 0) →
          ∑ b, d b • tprodPow K m (u b) = ∑ a, c a • tprodPow K m (v a) →
          min 2 r ≤ Module.kruskalRank K u →
          ∃ σ : Fin r ≃ α, ∀ b, d b • tprodPow K m (u b) = c (σ b) • tprodPow K m (v (σ b)) :=
  Iff.rfl

/-- A symmetric decomposition `∑ a, c a • tprodPow K m (v a)` with nonzero scalars and vectors is
the unique Waring rank decomposition of its sum if every competing decomposition of length
`r ≤ Fintype.card α` with nonzero scalars and vectors agrees with it up to permutation. -/
def IsUniqueWaringRankDecomp (K : Type*) [Field K] (m : ℕ) {W α : Type*}
    [AddCommGroup W] [Module K W] [Fintype α] (c : α → K) (v : α → W) : Prop :=
  (∀ a, c a ≠ 0) ∧ (∀ a, v a ≠ 0) ∧
    ∀ (r : ℕ) (d : Fin r → K) (u : Fin r → W),
      r ≤ Fintype.card α → (∀ b, d b ≠ 0) → (∀ b, u b ≠ 0) →
      ∑ b, d b • tprodPow K m (u b) = ∑ a, c a • tprodPow K m (v a) →
      ∃ σ : Fin r ≃ α, ∀ b, d b • tprodPow K m (u b) = c (σ b) • tprodPow K m (v (σ b))

/-- Unfolding characterization of `TensorPower.IsUniqueWaringRankDecomp`. -/
theorem isUniqueWaringRankDecomp_iff {K W α : Type*} [Field K] [AddCommGroup W] [Module K W]
    [Fintype α] {m : ℕ} {c : α → K} {v : α → W} :
    IsUniqueWaringRankDecomp K m c v ↔
      (∀ a, c a ≠ 0) ∧ (∀ a, v a ≠ 0) ∧
        ∀ (r : ℕ) (d : Fin r → K) (u : Fin r → W),
          r ≤ Fintype.card α → (∀ b, d b ≠ 0) → (∀ b, u b ≠ 0) →
          ∑ b, d b • tprodPow K m (u b) = ∑ a, c a • tprodPow K m (v a) →
          ∃ σ : Fin r ≃ α, ∀ b, d b • tprodPow K m (u b) = c (σ b) • tprodPow K m (v (σ b)) :=
  Iff.rfl

/-- For `m ≥ 1` (`[NeZero m]`), a unique Waring rank decomposition has Waring rank equal to its
length `Fintype.card α`. -/
theorem IsUniqueWaringRankDecomp.waringRank_eq_card {K W α : Type*} [Field K]
    [AddCommGroup W] [Module K W] [Fintype α] {m : ℕ} [NeZero m] {c : α → K} {v : α → W}
    (h : IsUniqueWaringRankDecomp K m c v) :
    waringRank K m (∑ a, c a • tprodPow K m (v a)) = Fintype.card α := by
  classical
  have hhas : HasWaringRankAtMost K m (Fintype.card α) (∑ a, c a • tprodPow K m (v a)) :=
    let e := (Fintype.equivFin α).symm
    ⟨c ∘ e, v ∘ e, e.sum_comp fun a ↦ c a • tprodPow K m (v a)⟩
  have hle : waringRank K m (∑ a, c a • tprodPow K m (v a)) ≤ Fintype.card α := Nat.sInf_le hhas
  refine le_antisymm hle ?_
  rcases Nat.sInf_mem (s := {r | HasWaringRankAtMost K m r (∑ a, c a • tprodPow K m (v a))})
    ⟨Fintype.card α, hhas⟩ with ⟨d, u, hsum⟩
  let S : Finset (Fin (waringRank K m (∑ a, c a • tprodPow K m (v a)))) :=
    Finset.univ.filter fun b ↦ d b ≠ 0 ∧ u b ≠ 0
  let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  have hS_le : S.card ≤ waringRank K m (∑ a, c a • tprodPow K m (v a)) := by
    simpa using Finset.card_le_univ S
  have hsumS : ∑ b : Fin S.card, d (eS b).val • tprodPow K m (u (eS b).val) =
      ∑ a, c a • tprodPow K m (v a) := by
    rw [eS.sum_comp (fun b : S ↦ d b.val • tprodPow K m (u b.val)),
      Finset.sum_coe_sort S (fun b ↦ d b • tprodPow K m (u b))]
    refine (Finset.sum_subset (Finset.subset_univ S) fun b _ hb ↦ ?_).trans hsum
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hb
    rcases hb with hdb | hub
    · simp [hdb]
    · simp [hub]
  obtain ⟨σ, _⟩ := h.2.2 S.card (fun b ↦ d (eS b).val) (fun b ↦ u (eS b).val) (hS_le.trans hle)
    (fun b ↦ (Finset.mem_filter.mp (eS b).property).2.1)
    (fun b ↦ (Finset.mem_filter.mp (eS b).property).2.2) hsumS
  have hcard : Fintype.card α = S.card := by simpa using (Fintype.card_congr σ).symm
  omega

/-- Merging collinear summands reduces any nonzero symmetric decomposition failing
`min 2 r ≤ Module.kruskalRank K u` to a strictly shorter nonzero symmetric decomposition of the
same tensor satisfying `min 2 r' ≤ Module.kruskalRank K u'`. -/
private theorem exists_lt_min_two_le_kruskalRank_of_not {K W : Type*} [Field K]
    [AddCommGroup W] [Module K W] {m : ℕ} :
    ∀ (r : ℕ) (d : Fin r → K) (u : Fin r → W),
      (∀ b, d b ≠ 0) → (∀ b, u b ≠ 0) → ¬ (min 2 r ≤ Module.kruskalRank K u) →
      ∃ (r' : ℕ) (_ : r' < r) (d' : Fin r' → K) (u' : Fin r' → W),
        (∀ b, d' b ≠ 0) ∧ (∀ b, u' b ≠ 0) ∧
        ∑ b, d' b • tprodPow K m (u' b) = ∑ b, d b • tprodPow K m (u b) ∧
        min 2 r' ≤ Module.kruskalRank K u' := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro d u hd hu hnot; classical
    have hr2 : 2 ≤ r := by
      by_contra hlt; push Not at hlt; apply hnot
      interval_cases r
      · simp
      · have : Nonempty (Fin 1) := ⟨0⟩
        simpa using (Module.one_le_kruskalRank_iff (K := K)).mpr hu
    have hnot2 : ¬ (2 ≤ Module.kruskalRank K u) := fun h2 ↦ hnot ((min_le_left 2 r).trans h2)
    rw [Module.two_le_kruskalRank_iff (by simpa using hr2)] at hnot2
    have hcoll : ∃ i j : Fin r, i ≠ j ∧ u j ∈ Submodule.span K {u i} := by
      by_contra hno; push Not at hno; exact hnot2 ⟨hu, fun i j hij ↦ hno j i hij.symm⟩
    obtain ⟨i, j, hij, hmem⟩ := hcoll
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
    let d₁ : Fin r → K := Function.update d i (d i + d j * t ^ m)
    let S : Finset (Fin r) := (Finset.univ.erase j).filter fun b ↦ d₁ b ≠ 0
    have hS_lt : S.card < r := (Finset.card_le_card (Finset.filter_subset _ _)).trans_lt
      (by simp [Finset.card_erase_of_mem]; omega)
    let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let d₂ : Fin S.card → K := fun b ↦ d₁ (eS b).val
    let u₂ : Fin S.card → W := fun b ↦ u (eS b).val
    have hd₂ : ∀ b, d₂ b ≠ 0 := fun b ↦ (Finset.mem_filter.mp (eS b).property).2
    have hu₂ : ∀ b, u₂ b ≠ 0 := fun b ↦ hu (eS b).val
    have hsum₂ : ∑ b, d₂ b • tprodPow K m (u₂ b) = ∑ b, d b • tprodPow K m (u b) := by
      rw [eS.sum_comp (fun b : S ↦ d₁ b.val • tprodPow K m (u b.val)),
        Finset.sum_coe_sort S (fun b ↦ d₁ b • tprodPow K m (u b)),
        Finset.sum_subset (Finset.filter_subset _ _) fun b hb hbn ↦ by
          simp only [Finset.mem_filter, not_and, not_not] at hbn; simp [hbn hb]]
      have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
      have hrest : ∑ b ∈ (Finset.univ.erase j).erase i, d₁ b • tprodPow K m (u b) =
          ∑ b ∈ (Finset.univ.erase j).erase i, d b • tprodPow K m (u b) :=
        Finset.sum_congr rfl fun b hb ↦ by
          simp [d₁, Function.update_of_ne (Finset.mem_erase.mp hb).1]
      rw [← Finset.add_sum_erase _ _ hi_mem,
        ← Finset.add_sum_erase Finset.univ (fun b ↦ d b • tprodPow K m (u b)) (Finset.mem_univ j),
        ← Finset.add_sum_erase (Finset.univ.erase j) (fun b ↦ d b • tprodPow K m (u b)) hi_mem,
        hrest]
      simp only [d₁, Function.update_self, ← ht, tprodPow_smul, add_smul, mul_smul]; abel
    by_cases hkr : min 2 S.card ≤ Module.kruskalRank K u₂
    · exact ⟨S.card, hS_lt, d₂, u₂, hd₂, hu₂, hsum₂, hkr⟩
    · obtain ⟨r', hr', d', u', hd', hu', hsum', hkr'⟩ := ih S.card hS_lt d₂ u₂ hd₂ hu₂ hkr
      exact ⟨r', hr'.trans hS_lt, d', u', hd', hu', hsum'.trans hsum₂, hkr'⟩

/-- A symmetric decomposition of length `n = Fintype.card α` is the unique Waring rank
decomposition iff it is the unique symmetric decomposition into at most `n` terms. -/
theorem isUniqueWaringRankDecomp_iff_isUniqueSymDecompAtMost {K W α : Type*} [Field K]
    [AddCommGroup W] [Module K W] [Fintype α] {m : ℕ} {c : α → K} {v : α → W} :
    IsUniqueWaringRankDecomp K m c v ↔ IsUniqueSymDecompAtMost K m (Fintype.card α) c v := by
  refine ⟨fun ⟨hc, hv, h⟩ ↦ ⟨hc, hv, fun r d u hr hd hu hsum _ ↦ h r d u hr hd hu hsum⟩,
    fun ⟨hc, hv, h⟩ ↦ ⟨hc, hv, fun r d u hr hd hu hsum ↦ ?_⟩⟩
  by_cases hkr : min 2 r ≤ Module.kruskalRank K u
  · exact h r d u hr hd hu hsum hkr
  · obtain ⟨r', hr', d', u', hd', hu', hsum', hkr'⟩ :=
      exists_lt_min_two_le_kruskalRank_of_not (m := m) r d u hd hu hkr
    obtain ⟨σ, _⟩ := h r' d' u' (hr'.le.trans hr) hd' hu' (hsum'.trans hsum) hkr'
    have hcard : r' = Fintype.card α := by simpa using Fintype.card_congr σ
    omega

end WaringRank

end TensorPower

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity and sharpness witnesses for `Module.kruskalRank` on `Fin 2 → ℚ`: the standard
basis has Kruskal rank `2`, a repeated nonzero vector has Kruskal rank `1`, and the zero pair has
Kruskal rank `0`. -/
theorem Module.exists_kruskalRank_witnesses :
    ∃ (u₂ u₁ u₀ : Fin 2 → Fin 2 → ℚ),
      Module.kruskalRank ℚ u₂ = 2 ∧
      Module.kruskalRank ℚ u₁ = 1 ∧
      Module.kruskalRank ℚ u₀ = 0 := by
  let e : Fin 2 → Fin 2 → ℚ := fun i ↦ Pi.single i (1 : ℚ)
  refine ⟨e, fun _ ↦ e 0, fun _ ↦ 0, ?_, ?_, ?_⟩
  · have hli : LinearIndependent ℚ e := by
      convert (Pi.basisFun ℚ (Fin 2)).linearIndependent using 1
      ext i j; simp [e, Pi.basisFun_apply]
    simpa using (Module.kruskalRank_eq_card_iff_linearIndependent (K := ℚ) (u := e)).mpr hli
  · refine le_antisymm (Nat.le_of_not_lt fun hgt ↦ ?_)
      ((Module.one_le_kruskalRank_iff (K := ℚ)).mpr fun _ h ↦
        (one_ne_zero : (1 : ℚ) ≠ 0) (by simpa [e] using congrFun h 0))
    exact ((Module.two_le_kruskalRank_iff (K := ℚ) (by simp)).mp hgt).2 (0 : Fin 2) 1
      (by decide) (Submodule.subset_span rfl)
  · exact Nat.eq_zero_of_not_pos fun hpos ↦
      (Module.one_le_kruskalRank_iff (K := ℚ)).mp hpos 0 rfl

private instance : Subsingleton ({(0 : Fin 2)}ᶜ : Set (Fin 2)) :=
  ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext <| by
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd rfl ha | exact absurd rfl hb⟩

private noncomputable def finTwoTensorEquiv (K V : Type*) [CommSemiring K] [AddCommMonoid V]
    [Module K V] : (⨂[K] _ : Fin 2, V) ≃ₗ[K] V ⊗[K] V :=
  (PiTensorProduct.singleSlotInsertEquiv K (fun _ : Fin 2 ↦ V) 0).symm.trans
    (TensorProduct.congr (LinearEquiv.refl K V)
      (PiTensorProduct.subsingletonEquiv (s := fun _ : ({(0 : Fin 2)}ᶜ : Set (Fin 2)) ↦ V)
        ⟨1, by decide⟩))

private theorem finTwoTensorEquiv_tprod {K V : Type*} [CommSemiring K] [AddCommMonoid V]
    [Module K V] (f : Fin 2 → V) :
    finTwoTensorEquiv K V (⨂ₜ[K] i, f i) = f 0 ⊗ₜ[K] f 1 := by simp [finTwoTensorEquiv]

/-- Non-vacuity and non-uniqueness witnesses for `PiTensorProduct.IsUniqueTensorRankDecomp` on
`⨂[ℚ] _ : Fin 2, (Fin 2 → ℚ)`: a single nonzero pure tensor is uniquely decomposable, whereas
`e₀ ⊗ e₀ + e₁ ⊗ e₁` admits a distinct rank-`2` decomposition `(e₀ + e₁) ⊗ e₀ + e₁ ⊗ (e₁ - e₀)`. -/
theorem PiTensorProduct.exists_isUniqueTensorRankDecomp_witnesses :
    ∃ (x₁ : Fin 1 → ⨂[ℚ] _ : Fin 2, (Fin 2 → ℚ))
      (x₂ : Fin 2 → ⨂[ℚ] _ : Fin 2, (Fin 2 → ℚ)),
      PiTensorProduct.IsUniqueTensorRankDecomp ℚ x₁ ∧
      ¬ PiTensorProduct.IsUniqueTensorRankDecomp ℚ x₂ := by
  let e : Fin 2 → Fin 2 → ℚ := fun i ↦ Pi.single i (1 : ℚ)
  have he : ∀ i : Fin 2, e i ≠ 0 :=
    fun i h ↦ (one_ne_zero : (1 : ℚ) ≠ 0) (by simpa [e] using congrFun h i)
  let x₁ : Fin 1 → ⨂[ℚ] _ : Fin 2, (Fin 2 → ℚ) := fun _ ↦ ⨂ₜ[ℚ] _ : Fin 2, e 0
  let x₂ : Fin 2 → ⨂[ℚ] _ : Fin 2, (Fin 2 → ℚ) := fun a ↦ ⨂ₜ[ℚ] _ : Fin 2, e a
  refine ⟨x₁, x₂, ?_, ?_⟩
  · refine ⟨fun _ ↦ ⟨fun _ ↦ e 0, fun _ ↦ he 0, rfl⟩, fun r y hr _ hsum ↦ ?_⟩
    have hr1 : r = 1 := by
      have hr0 : r ≠ 0 := by
        rintro rfl
        have hmem : x₁ 0 ∈ PiTensorProduct.puncturedSegreCone ℚ (fun _ : Fin 2 ↦ Fin 2 → ℚ) :=
          ⟨fun _ ↦ e 0, fun _ ↦ he 0, rfl⟩
        rw [PiTensorProduct.puncturedSegreCone_eq_diff_zero] at hmem
        exact hmem.2 (by simpa [x₁] using hsum.symm)
      simp at hr; omega
    subst hr1; exact ⟨Equiv.refl _, fun b ↦ by fin_cases b; simpa using hsum⟩
  · intro huniq
    let f₀ : Fin 2 → Fin 2 → ℚ := ![e 0 + e 1, e 0]
    let f₁ : Fin 2 → Fin 2 → ℚ := ![e 1, e 1 - e 0]
    let y : Fin 2 → ⨂[ℚ] _ : Fin 2, (Fin 2 → ℚ) := ![⨂ₜ[ℚ] i, f₀ i, ⨂ₜ[ℚ] i, f₁ i]
    have hy : ∀ b, y b ∈ PiTensorProduct.puncturedSegreCone ℚ (fun _ : Fin 2 ↦ Fin 2 → ℚ) := by
      intro b; fin_cases b
      · refine ⟨f₀, fun i ↦ ?_, rfl⟩
        fin_cases i
        · exact fun h ↦ (one_ne_zero : (1 : ℚ) ≠ 0) (by simpa [f₀, e] using congrFun h 0)
        · exact he 0
      · refine ⟨f₁, fun i ↦ ?_, rfl⟩
        fin_cases i
        · exact he 1
        · exact fun h ↦ (one_ne_zero : (1 : ℚ) ≠ 0) (by simpa [f₁, e] using congrFun h 1)
    have hsum : ∑ b, y b = ∑ a, x₂ a := by
      apply (finTwoTensorEquiv ℚ (Fin 2 → ℚ)).injective
      simp only [Fin.sum_univ_two, map_add, y, x₂, Matrix.cons_val_zero, Matrix.cons_val_one,
        finTwoTensorEquiv_tprod, f₀, f₁, TensorProduct.add_tmul, TensorProduct.tmul_sub]
      abel
    obtain ⟨σ, hσ⟩ := huniq.2 2 y (by simp) hy hsum
    let φ : Fin 2 → Module.Dual ℚ (Fin 2 → ℚ) := ![LinearMap.proj 1, LinearMap.proj 0]
    have hval := congrArg (fun T ↦ PiTensorProduct.algebraicDualEval T φ) (hσ 0)
    simp only [y, x₂, Matrix.cons_val_zero, PiTensorProduct.algebraicDualEval_tprod,
      Fin.prod_univ_two, φ, Matrix.cons_val_one, f₀, LinearMap.proj_apply, Pi.add_apply, e] at hval
    have hcase : σ 0 = 0 ∨ σ 0 = 1 := by omega
    rcases hcase with h | h <;> norm_num [h, Pi.single_apply] at hval

/-- Non-vacuity and non-uniqueness witnesses for `TensorPower.IsUniqueWaringRankDecomp` on
`⨂[ℚ]^2 (Fin 2 → ℚ)`: `e₀^⊗2` is uniquely decomposable, whereas `e₀^⊗2 + e₁^⊗2` admits the
distinct decomposition `(1/2)(e₀ + e₁)^⊗2 + (1/2)(e₀ - e₁)^⊗2`. -/
theorem TensorPower.exists_isUniqueWaringRankDecomp_witnesses :
    ∃ (c₁ : Fin 1 → ℚ) (v₁ : Fin 1 → Fin 2 → ℚ)
      (c₂ : Fin 2 → ℚ) (v₂ : Fin 2 → Fin 2 → ℚ),
      TensorPower.IsUniqueWaringRankDecomp ℚ 2 c₁ v₁ ∧
      ¬ TensorPower.IsUniqueWaringRankDecomp ℚ 2 c₂ v₂ := by
  let e : Fin 2 → Fin 2 → ℚ := fun i ↦ Pi.single i (1 : ℚ)
  have he : ∀ i : Fin 2, e i ≠ 0 :=
    fun i h ↦ (one_ne_zero : (1 : ℚ) ≠ 0) (by simpa [e] using congrFun h i)
  refine ⟨fun _ ↦ 1, fun _ ↦ e 0, fun _ ↦ 1, e, ?_, ?_⟩
  · refine ⟨fun _ ↦ one_ne_zero, fun _ ↦ he 0, fun r d u hr _ _ hsum ↦ ?_⟩
    have hr1 : r = 1 := by
      have hr0 : r ≠ 0 := by
        rintro rfl
        exact TensorPower.tprodPow_ne_zero (K := ℚ) 2 (he 0) (by simpa using hsum.symm)
      simp at hr; omega
    subst hr1; exact ⟨Equiv.refl _, fun b ↦ by fin_cases b; simpa using hsum⟩
  · intro huniq
    let d : Fin 2 → ℚ := fun _ ↦ (1 / 2 : ℚ)
    let u : Fin 2 → Fin 2 → ℚ := ![e 0 + e 1, e 0 - e 1]
    have hu : ∀ b, u b ≠ 0 := fun b h ↦ by
      fin_cases b <;> exact (one_ne_zero : (1 : ℚ) ≠ 0) (by simpa [u, e] using congrFun h 0)
    have hsum : ∑ b, d b • TensorPower.tprodPow ℚ 2 (u b) =
        ∑ a, (1 : ℚ) • TensorPower.tprodPow ℚ 2 (e a) := by
      apply (finTwoTensorEquiv ℚ (Fin 2 → ℚ)).injective
      simp only [Fin.sum_univ_two, map_add, map_smul, d, u, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_smul, TensorPower.tprodPow_def, finTwoTensorEquiv_tprod,
        TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.sub_tmul,
        TensorProduct.tmul_sub]
      module
    obtain ⟨σ, hσ⟩ := huniq.2.2 2 d u (by simp) (fun _ ↦ by norm_num [d]) hu hsum
    let φ : Fin 2 → Module.Dual ℚ (Fin 2 → ℚ) := ![LinearMap.proj 0, LinearMap.proj 1]
    have hval := congrArg (fun T ↦ PiTensorProduct.algebraicDualEval T φ) (hσ 0)
    simp only [d, u, Matrix.cons_val_zero, map_smul, smul_apply,
      PiTensorProduct.algebraicDualEval_tprodPow, Fin.prod_univ_two, φ, Matrix.cons_val_one,
      LinearMap.proj_apply, Pi.add_apply, e, smul_eq_mul] at hval
    have hcase : σ 0 = 0 ∨ σ 0 = 1 := by omega
    rcases hcase with h | h <;> norm_num [h, Pi.single_apply] at hval

end Witnesses
