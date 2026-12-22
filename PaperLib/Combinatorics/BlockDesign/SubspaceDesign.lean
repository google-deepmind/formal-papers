module

public import PaperLib.Combinatorics.BlockDesign.TDesign
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.SetLike.Fintype
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.Projectivization.Cardinality

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.FieldTheory.Finiteness

/-!
# Subspace Designs and Projective Reduction to Block Designs

This module develops combinatorial subspace designs (`q`-analogs of block designs) in
finite-dimensional modules over division rings and finite fields under standard Lean axioms:
- A `t`-`(v, k, l)` subspace design (`Submodule.IsSubspaceDesign`) on a finite family
  `B : Finset (Submodule F W)` requires `Module.finrank F W = v`, `Module.finrank F K = k` for
  every block `K ∈ B`, and exact containment count `l` of blocks containing each `t`-dimensional
  subspace `T ≤ W`. A symmetric subspace design (`Submodule.IsSymmetricSubspaceDesign`) further
  satisfies `#B = qBinom (Fintype.card F) v 1`.
- When `0 < l` and `t ≤ v`, any `t`-`(v, k, l)` subspace design is nonempty and satisfies the
  parameter inequalities `t ≤ k` and `k ≤ v` (`Submodule.IsSubspaceDesign.nonempty_and_le`).
- Subspace designs and symmetric subspace designs transport across `F`-linear equivalences
  `W ≃ₗ[F] W'` (`Submodule.IsSubspaceDesign.map_linearEquiv`,
  `Submodule.isSubspaceDesign_map_linearEquiv_iff`,
  `Submodule.IsSymmetricSubspaceDesign.map_linearEquiv`), and the complete Grassmannian of all
  `k`-dimensional subspaces of `W` forms a `t`-`(v, k, qBinom q (v - t) (k - t))` subspace design
  (`Submodule.isSubspaceDesign_filter_finrank_eq`), specializing at `k = v - 1` to a symmetric
  hyperplane subspace design (`Submodule.isSymmetricSubspaceDesign_filter_finrank_sub_one`).
- Passing from a subspace `K ≤ W` to its projective point set `K.projectiveBlock : Finset (ℙ F W)`
  defines an order-reflecting injection `Submodule.projectiveBlock` of exact block size
  `qBinom (Fintype.card F) (Module.finrank F K) 1` (`Submodule.card_projectiveBlock`,
  `Submodule.projectiveBlock_injective`). Consequently, `Submodule.projectiveBlockFamily` sends
  every `2`-`(v, k, l)` subspace design with `0 < l` to a classical
  `2`-`([v]_q, [k]_q, l)` block design and BIBD on `ℙ F W`
  (`Submodule.IsSubspaceDesign.isTDesign_projectiveBlockFamily`,
  `Submodule.IsSubspaceDesign.isBIBD_projectiveBlockFamily`), and every symmetric `2`-`(v, k, l)`
  subspace design with `0 < l` to a symmetric `([v]_q, [k]_q, l)`-BIBD
  (`Submodule.IsSymmetricSubspaceDesign.isSymmetricBIBD_projectiveBlockFamily`).
- Concrete positive and negative benchmarks on `Fin 3 → ZMod 2` verify that the `7` planes of
  `Fin 3 → ZMod 2` form both a symmetric `2`-`(3, 2, 1)` subspace design and a symmetric
  `1`-`(3, 2, 3)` subspace design whose projective blocks realize a symmetric `(7, 3, 1)`-BIBD,
  while the empty family is not a `2`-`(3, 2, 1)` subspace design.

## Main declarations

- `Submodule.IsSubspaceDesign`, `Submodule.isSubspaceDesign_def`,
  `Submodule.isSubspaceDesign_iff`, `Submodule.IsSubspaceDesign.finrank_eq`,
  `Submodule.IsSubspaceDesign.finrank_block`, `Submodule.IsSubspaceDesign.card_filter_le_eq`,
  `Submodule.IsSubspaceDesign.nonempty_and_le`: `t`-`(v, k, l)` subspace design predicate,
  projections, and parameter inequalities.
- `Submodule.IsSymmetricSubspaceDesign`, `Submodule.isSymmetricSubspaceDesign_def`,
  `Submodule.isSymmetricSubspaceDesign_iff`,
  `Submodule.IsSymmetricSubspaceDesign.isSubspaceDesign`,
  `Submodule.IsSymmetricSubspaceDesign.card_blocks`: symmetric subspace design predicate and
  projections.
- `Submodule.IsSubspaceDesign.map_linearEquiv`, `Submodule.isSubspaceDesign_map_linearEquiv_iff`,
  `Submodule.IsSubspaceDesign.image_linearEquiv`,
  `Submodule.IsSymmetricSubspaceDesign.map_linearEquiv`,
  `Submodule.isSubspaceDesign_filter_finrank_eq`,
  `Submodule.isSymmetricSubspaceDesign_filter_finrank_sub_one`: linear equivalence transport and
  complete Grassmannian subspace designs.
- `Submodule.projectiveBlock`, `Submodule.projectiveBlock_def`,
  `Submodule.mem_projectiveBlock_iff`, `Submodule.projectiveBlock_subset_projectiveBlock_iff`,
  `Submodule.projectiveBlock_injective`, `Submodule.card_projectiveBlock`,
  `Submodule.projectiveBlockFamily`, `Submodule.projectiveBlockFamily_def`,
  `Submodule.mem_projectiveBlockFamily_iff`, `Submodule.card_projectiveBlockFamily`: projective
  point blocks in `ℙ F W`, injectivity on all submodules, and Gaussian binomial cardinality.
- `Submodule.IsSubspaceDesign.isTDesign_one_projectiveBlockFamily`,
  `Submodule.IsSubspaceDesign.isTDesign_projectiveBlockFamily`,
  `Submodule.IsSubspaceDesign.isBIBD_projectiveBlockFamily`,
  `Submodule.IsSymmetricSubspaceDesign.isSymmetricBIBD_projectiveBlockFamily`: reduction of
  `1`- and `2`-subspace designs to classical block designs, BIBDs, and symmetric BIBDs on `ℙ F W`.
- `Submodule.isSymmetricSubspaceDesign_two_fin_three_zmod_two`,
  `Submodule.isSubspaceDesign_one_fin_three_zmod_two`,
  `Submodule.exists_isSymmetricBIBD_projectiveBlockFamily_fin_three_zmod_two`,
  `Submodule.not_isSubspaceDesign_empty_fin_three_zmod_two`: concrete positive and negative
  benchmarks over `ZMod 2` on `Fin 3 → ZMod 2`.

## References

* Michael Braun, Dean Crnković, Maarten De Boeck, Vedrana Mikulić Crnković, Andrea Švob,
  *$q$-Analogs of strongly regular graphs*, arXiv:2105.14525 (2021) (source licensed under CC BY
  4.0).
-/

public section

universe u v w

open Finset
open scoped LinearAlgebra.Projectivization

namespace Submodule

section DefsAndBasic

variable {F : Type u} {W : Type v} [DivisionRing F] [AddCommGroup W] [Module F W]

/-- A finite family `B : Finset (Submodule F W)` of subspaces of `W` is a `t`-`(v, k, l)`
*subspace design* (`Submodule.IsSubspaceDesign`) if `Module.finrank F W = v`, every block `K ∈ B`
has dimension `Module.finrank F K = k`, and every `t`-dimensional subspace `T : Submodule F W` is
contained in `l` blocks of `B`. -/
def IsSubspaceDesign (t v k l : ℕ) (B : Finset (Submodule F W)) : Prop :=
  Module.finrank F W = v ∧ (∀ K ∈ B, Module.finrank F K = k) ∧
    ∀ T : Submodule F W, Module.finrank F T = t →
      (by classical exact #(B.filter (T ≤ ·))) = l

/-- Definitional unfolding of `Submodule.IsSubspaceDesign` without requiring decidable subspace
inclusion. -/
lemma isSubspaceDesign_def (t v k l : ℕ) (B : Finset (Submodule F W)) :
    IsSubspaceDesign t v k l B ↔
      Module.finrank F W = v ∧ (∀ K ∈ B, Module.finrank F K = k) ∧
        ∀ T : Submodule F W, Module.finrank F T = t →
          (by classical exact #(B.filter (T ≤ ·))) = l := Iff.rfl

/-- Characterization of `Submodule.IsSubspaceDesign` under `[DecidableLE (Submodule F W)]`. -/
@[simp, grind =]
lemma isSubspaceDesign_iff [DecidableLE (Submodule F W)] {t v k l : ℕ}
    {B : Finset (Submodule F W)} :
    IsSubspaceDesign t v k l B ↔
      Module.finrank F W = v ∧ (∀ K ∈ B, Module.finrank F K = k) ∧
        ∀ T : Submodule F W, Module.finrank F T = t → #(B.filter (T ≤ ·)) = l := by
  rw [isSubspaceDesign_def]
  congr! 3 with T
  congr! 2
  exact congrArg Finset.card (Finset.filter_congr_decidable B (T ≤ ·) _)

/-- In a `t`-`(v, k, l)` subspace design on `W`, the ambient space satisfies
`Module.finrank F W = v`. -/
lemma IsSubspaceDesign.finrank_eq {t v k l : ℕ} {B : Finset (Submodule F W)}
    (hB : IsSubspaceDesign t v k l B) : Module.finrank F W = v := hB.1

/-- Every block `K ∈ B` of a `t`-`(v, k, l)` subspace design has dimension `k`. -/
lemma IsSubspaceDesign.finrank_block {t v k l : ℕ} {B : Finset (Submodule F W)}
    (hB : IsSubspaceDesign t v k l B) {K : Submodule F W} (hK : K ∈ B) :
    Module.finrank F K = k := hB.2.1 K hK

/-- Every `t`-dimensional subspace `T ≤ W` is contained in `l` blocks of a `t`-`(v, k, l)`
subspace design. -/
lemma IsSubspaceDesign.card_filter_le_eq {t v k l : ℕ} {B : Finset (Submodule F W)}
    (hB : IsSubspaceDesign t v k l B) {T : Submodule F W} [inst : DecidablePred (T ≤ ·)]
    (hT : Module.finrank F T = t) : #(B.filter (T ≤ ·)) = l :=
  (congrArg Finset.card
    (@Finset.filter_congr_decidable _ B (T ≤ ·) inst (Classical.decPred _))).trans (hB.2.2 T hT)

/-- Over a finite-dimensional module `W`, any `t`-`(v, k, l)` subspace design with `0 < l` and
`t ≤ v` has a nonempty block family and satisfies `t ≤ k` and `k ≤ v`. -/
theorem IsSubspaceDesign.nonempty_and_le [FiniteDimensional F W] {t v k l : ℕ}
    {B : Finset (Submodule F W)} (hB : IsSubspaceDesign t v k l B) (hl : 0 < l) (htv : t ≤ v) :
    B.Nonempty ∧ t ≤ k ∧ k ≤ v := by
  classical
  have htop : t ≤ Module.finrank F (⊤ : Submodule F W) := by
    rw [finrank_top, hB.finrank_eq]
    exact htv
  obtain ⟨T, -, hT⟩ := exists_le_and_finrank_eq (⊤ : Submodule F W) htop
  obtain ⟨K, hK⟩ := Finset.card_pos.mp (hB.card_filter_le_eq hT ▸ hl)
  rw [Finset.mem_filter] at hK
  refine ⟨⟨K, hK.1⟩, ?_, ?_⟩
  · rw [← hT, ← hB.finrank_block hK.1]
    exact Submodule.finrank_mono hK.2
  · rw [← hB.finrank_block hK.1, ← hB.finrank_eq]
    exact Submodule.finrank_le K

/-- Over a finite-dimensional module `W`, any `t`-`(v, k, l)` subspace design with `0 < l` and
`t ≤ v` is nonempty. -/
lemma IsSubspaceDesign.nonempty [FiniteDimensional F W] {t v k l : ℕ}
    {B : Finset (Submodule F W)} (hB : IsSubspaceDesign t v k l B) (hl : 0 < l) (htv : t ≤ v) :
    B.Nonempty :=
  (hB.nonempty_and_le hl htv).1

/-- Over a finite-dimensional module `W`, any `t`-`(v, k, l)` subspace design with `0 < l` and
`t ≤ v` satisfies `t ≤ k ∧ k ≤ v`. -/
lemma IsSubspaceDesign.le_of_isSubspaceDesign [FiniteDimensional F W] {t v k l : ℕ}
    {B : Finset (Submodule F W)} (hB : IsSubspaceDesign t v k l B) (hl : 0 < l) (htv : t ≤ v) :
    t ≤ k ∧ k ≤ v :=
  (hB.nonempty_and_le hl htv).2

/-- A *symmetric subspace design* (`Submodule.IsSymmetricSubspaceDesign`) with parameters
`(t, v, k, l)` over a finite division ring `F` is a `t`-`(v, k, l)` subspace design `B` whose
block count equals the projective point count `qBinom (Fintype.card F) v 1`. -/
def IsSymmetricSubspaceDesign [Fintype F] (t v k l : ℕ) (B : Finset (Submodule F W)) : Prop :=
  IsSubspaceDesign t v k l B ∧ #B = qBinom (Fintype.card F) v 1

/-- Definitional unfolding of `Submodule.IsSymmetricSubspaceDesign`. -/
lemma isSymmetricSubspaceDesign_def [Fintype F] (t v k l : ℕ) (B : Finset (Submodule F W)) :
    IsSymmetricSubspaceDesign t v k l B ↔
      IsSubspaceDesign t v k l B ∧ #B = qBinom (Fintype.card F) v 1 := Iff.rfl

/-- Characterization of `Submodule.IsSymmetricSubspaceDesign` as a subspace design of cardinality
`qBinom (Fintype.card F) v 1`. -/
@[simp, grind =]
lemma isSymmetricSubspaceDesign_iff [Fintype F] {t v k l : ℕ} {B : Finset (Submodule F W)} :
    IsSymmetricSubspaceDesign t v k l B ↔
      IsSubspaceDesign t v k l B ∧ #B = qBinom (Fintype.card F) v 1 := Iff.rfl

/-- Every symmetric `t`-`(v, k, l)` subspace design is a `t`-`(v, k, l)` subspace design. -/
lemma IsSymmetricSubspaceDesign.isSubspaceDesign [Fintype F] {t v k l : ℕ}
    {B : Finset (Submodule F W)} (hB : IsSymmetricSubspaceDesign t v k l B) :
    IsSubspaceDesign t v k l B := hB.1

/-- A symmetric `t`-`(v, k, l)` subspace design has `qBinom (Fintype.card F) v 1` blocks. -/
lemma IsSymmetricSubspaceDesign.card_blocks [Fintype F] {t v k l : ℕ}
    {B : Finset (Submodule F W)} (hB : IsSymmetricSubspaceDesign t v k l B) :
    #B = qBinom (Fintype.card F) v 1 := hB.2

end DefsAndBasic

section TransportAndGrassmannian

variable {F : Type u} {W : Type v} {W' : Type w}
variable [DivisionRing F] [AddCommGroup W] [Module F W] [AddCommGroup W'] [Module F W']

/-- Transport of a `t`-`(v, k, l)` subspace design along an `F`-linear equivalence `e : W ≃ₗ[F] W'`
via the order isomorphism `Submodule.orderIsoMapComap e`. -/
theorem IsSubspaceDesign.map_linearEquiv {t v k l : ℕ} {B : Finset (Submodule F W)}
    (hB : IsSubspaceDesign t v k l B) (e : W ≃ₗ[F] W') :
    IsSubspaceDesign t v k l (B.map (orderIsoMapComap e).toEquiv.toEmbedding) := by
  classical
  rw [isSubspaceDesign_iff] at hB ⊢
  refine ⟨e.finrank_eq.symm.trans hB.1, ?_, ?_⟩
  · intro K' hK'
    rcases Finset.mem_map.mp hK' with ⟨K, hK, rfl⟩
    simp only [Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
    exact (e.finrank_map_eq K).trans (hB.2.1 K hK)
  · intro T' hT'
    have hT : Module.finrank F ((orderIsoMapComap e).symm T') = t := by
      rw [orderIsoMapComap_symm_apply]
      have heq : T'.comap (e : W →ₗ[F] W') = T'.map (e.symm : W' →ₗ[F] W) :=
        (Submodule.map_equiv_eq_comap_symm e.symm T').symm
      rw [heq, e.symm.finrank_map_eq]
      exact hT'
    rw [← hB.2.2 ((orderIsoMapComap e).symm T') hT]
    refine Finset.card_bij' (fun K' _ ↦ (orderIsoMapComap e).symm K')
      (fun K _ ↦ orderIsoMapComap e K) ?_ ?_ ?_ ?_
    · intro K' hK'
      simp only [Finset.mem_filter, Finset.mem_map, Equiv.toEmbedding_apply,
        RelIso.coe_fn_toEquiv] at hK' ⊢
      rcases hK'.1 with ⟨K, hK, rfl⟩
      have hmem : (orderIsoMapComap e).symm (orderIsoMapComap e K) ∈ B := by
        rwa [(orderIsoMapComap e).symm_apply_apply]
      have hle : (orderIsoMapComap e).symm T' ≤ (orderIsoMapComap e).symm (orderIsoMapComap e K) :=
        (orderIsoMapComap e).symm.monotone hK'.2
      exact ⟨hmem, hle⟩
    · intro K hK
      simp only [Finset.mem_filter, Finset.mem_map, Equiv.toEmbedding_apply,
        RelIso.coe_fn_toEquiv] at hK ⊢
      refine ⟨⟨K, hK.1, rfl⟩, ?_⟩
      simpa only [(orderIsoMapComap e).apply_symm_apply] using
        (orderIsoMapComap e).monotone hK.2
    · intro K' _
      exact (orderIsoMapComap e).apply_symm_apply K'
    · intro K _
      exact (orderIsoMapComap e).symm_apply_apply K

/-- Mapping a block family along `e : W ≃ₗ[F] W'` preserves `Submodule.IsSubspaceDesign` in both
directions. -/
@[simp, grind =]
theorem isSubspaceDesign_map_linearEquiv_iff (e : W ≃ₗ[F] W') {t v k l : ℕ}
    {B : Finset (Submodule F W)} :
    IsSubspaceDesign t v k l (B.map (orderIsoMapComap e).toEquiv.toEmbedding) ↔
      IsSubspaceDesign t v k l B := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_linearEquiv e⟩
  have h' := h.map_linearEquiv e.symm
  have hmap :
      (B.map (orderIsoMapComap e).toEquiv.toEmbedding).map
        (orderIsoMapComap e.symm).toEquiv.toEmbedding = B := by
    ext K
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv,
      orderIsoMapComap_apply]
    refine ⟨?_, fun hK ↦ ⟨K.map (e : W →ₗ[F] W'), ⟨K, hK, rfl⟩, ?_⟩⟩
    · rintro ⟨_, ⟨K₀, hK₀, rfl⟩, rfl⟩
      rwa [← Submodule.comap_equiv_eq_map_symm, Submodule.comap_map_eq_of_injective e.injective]
    · rw [← Submodule.comap_equiv_eq_map_symm, Submodule.comap_map_eq_of_injective e.injective]
  rwa [hmap] at h'

/-- Transport of a `t`-`(v, k, l)` subspace design along `Finset.image (Submodule.map e)`. -/
theorem IsSubspaceDesign.image_linearEquiv [DecidableEq (Submodule F W')] {t v k l : ℕ}
    {B : Finset (Submodule F W)} (hB : IsSubspaceDesign t v k l B) (e : W ≃ₗ[F] W') :
    IsSubspaceDesign t v k l (B.image (Submodule.map (e : W →ₗ[F] W'))) := by
  have himg :
      B.image (Submodule.map (e : W →ₗ[F] W')) =
        B.map (orderIsoMapComap e).toEquiv.toEmbedding :=
    (Finset.map_eq_image (orderIsoMapComap e).toEquiv.toEmbedding B).symm
  rw [himg]
  exact hB.map_linearEquiv e

/-- Transport of a symmetric `t`-`(v, k, l)` subspace design along `e : W ≃ₗ[F] W'`. -/
theorem IsSymmetricSubspaceDesign.map_linearEquiv [Fintype F] {t v k l : ℕ}
    {B : Finset (Submodule F W)} (hB : IsSymmetricSubspaceDesign t v k l B) (e : W ≃ₗ[F] W') :
    IsSymmetricSubspaceDesign t v k l (B.map (orderIsoMapComap e).toEquiv.toEmbedding) :=
  ⟨hB.isSubspaceDesign.map_linearEquiv e, (Finset.card_map _).trans hB.card_blocks⟩

/-- Mapping a block family along `e : W ≃ₗ[F] W'` preserves `Submodule.IsSymmetricSubspaceDesign`
in both directions. -/
theorem isSymmetricSubspaceDesign_map_linearEquiv_iff [Fintype F] (e : W ≃ₗ[F] W') {t v k l : ℕ}
    {B : Finset (Submodule F W)} :
    IsSymmetricSubspaceDesign t v k l (B.map (orderIsoMapComap e).toEquiv.toEmbedding) ↔
      IsSymmetricSubspaceDesign t v k l B := by
  simp [isSymmetricSubspaceDesign_iff]

/-- Transport of a symmetric `t`-`(v, k, l)` subspace design along
`Finset.image (Submodule.map e)`. -/
theorem IsSymmetricSubspaceDesign.image_linearEquiv [Fintype F] [DecidableEq (Submodule F W')]
    {t v k l : ℕ} {B : Finset (Submodule F W)} (hB : IsSymmetricSubspaceDesign t v k l B)
    (e : W ≃ₗ[F] W') :
    IsSymmetricSubspaceDesign t v k l (B.image (Submodule.map (e : W →ₗ[F] W'))) := by
  have himg :
      B.image (Submodule.map (e : W →ₗ[F] W')) =
        B.map (orderIsoMapComap e).toEquiv.toEmbedding :=
    (Finset.map_eq_image (orderIsoMapComap e).toEquiv.toEmbedding B).symm
  rw [himg]
  exact hB.map_linearEquiv e

/-- **Complete Grassmannian Subspace Design**: in a finite-dimensional module `W` over a finite
division ring `F`, for any `t ≤ k`, the family of all `k`-dimensional subspaces of `W` forms a
`t`-`(v, k, qBinom (Fintype.card F) (v - t) (k - t))` subspace design where
`v = Module.finrank F W`. -/
theorem isSubspaceDesign_filter_finrank_eq [Fintype F] [FiniteDimensional F W]
    [Fintype (Submodule F W)] {t k : ℕ}
    [DecidablePred fun K : Submodule F W ↦ Module.finrank F K = k] (htk : t ≤ k) :
    IsSubspaceDesign t (Module.finrank F W) k
      (qBinom (Fintype.card F) (Module.finrank F W - t) (k - t))
      (Finset.univ.filter (fun K : Submodule F W ↦ Module.finrank F K = k)) := by
  classical
  rw [isSubspaceDesign_iff]
  refine ⟨rfl, fun K hK ↦ (Finset.mem_filter.mp hK).2, fun T hT ↦ ?_⟩
  have hfilter :
      (Finset.univ.filter (fun K : Submodule F W ↦ Module.finrank F K = k)).filter (T ≤ ·) =
        Finset.univ.filter
          (fun K : Submodule F W ↦
            T ≤ K ∧ K ≤ (⊤ : Submodule F W) ∧
              Module.finrank F K = Module.finrank F T + (k - t)) := by
    ext K
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, le_top, hT, Nat.add_sub_of_le htk,
      and_comm]
  rw [hfilter, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card (α := F),
    natCard_le_and_le_and_finrank_eq (le_top : T ≤ (⊤ : Submodule F W)) (k - t),
    finrank_top, hT]

/-- **Symmetric Hyperplane Grassmannian Design**: in a finite-dimensional module `W` of positive
dimension `v = Module.finrank F W ≥ 1` over a finite division ring `F`, for any `t ≤ v - 1`, the
family of all hyperplanes (`(v - 1)`-dimensional subspaces) of `W` forms a symmetric
`t`-`(v, v - 1, qBinom (Fintype.card F) (v - t) (v - 1 - t))` subspace design. -/
theorem isSymmetricSubspaceDesign_filter_finrank_sub_one [Fintype F] [FiniteDimensional F W]
    [Fintype (Submodule F W)] {t : ℕ}
    [DecidablePred fun K : Submodule F W ↦ Module.finrank F K = Module.finrank F W - 1]
    (hv : 1 ≤ Module.finrank F W) (ht : t ≤ Module.finrank F W - 1) :
    IsSymmetricSubspaceDesign t (Module.finrank F W) (Module.finrank F W - 1)
      (qBinom (Fintype.card F) (Module.finrank F W - t) (Module.finrank F W - 1 - t))
      (Finset.univ.filter
        (fun K : Submodule F W ↦ Module.finrank F K = Module.finrank F W - 1)) := by
  refine ⟨isSubspaceDesign_filter_finrank_eq ht, ?_⟩
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card (α := F),
    natCard_finrank_eq (Module.finrank F W - 1),
    ← qBinom_symm (Nat.card F) (by omega : 1 ≤ Module.finrank F W)]

end TransportAndGrassmannian

section ProjectiveReduction

variable {F : Type u} {W : Type v} [DivisionRing F] [AddCommGroup W] [Module F W]

private lemma finrank_sup_submodule_of_ne [Module.Finite F W] {p₁ p₂ : ℙ F W} (hne : p₁ ≠ p₂) :
    Module.finrank F ↥(p₁.submodule ⊔ p₂.submodule) = 2 := by
  have hnotMem : p₂.rep ∉ p₁.submodule := by
    rw [Projectivization.submodule_eq, mem_span_singleton]
    rintro ⟨c, hc⟩
    apply hne.symm
    rw [← Projectivization.mk_rep p₂, ← Projectivization.mk_rep p₁,
      Projectivization.mk_eq_mk_iff']
    exact ⟨c, hc⟩
  rw [Projectivization.submodule_eq p₂, finrank_sup_span_singleton hnotMem,
    Projectivization.finrank_submodule]

section ProjectiveBlocks

variable [Finite F] [FiniteDimensional F W]

/-- The projective block `K.projectiveBlock : Finset (ℙ F W)` associated to a submodule
`K : Submodule F W`, consisting of all projective points `p : ℙ F W` whose `1`-dimensional subspace
`p.submodule` lies in `K`. -/
noncomputable def projectiveBlock (K : Submodule F W) : Finset (ℙ F W) :=
  (@Set.toFinite (ℙ F W) {p : ℙ F W | p.submodule ≤ K}
    (@Subtype.finite _
      (@Projectivization.finite_of_finite F W _ _ _ (Module.finite_of_finite F)) _)).toFinset

/-- Definitional unfolding of `Submodule.projectiveBlock`. -/
lemma projectiveBlock_def (K : Submodule F W) :
    K.projectiveBlock =
      (@Set.toFinite (ℙ F W) {p : ℙ F W | p.submodule ≤ K}
        (@Subtype.finite _
          (@Projectivization.finite_of_finite F W _ _ _ (Module.finite_of_finite F))
          _)).toFinset := by
  rfl

/-- A projective point `p : ℙ F W` belongs to `K.projectiveBlock` iff `p.submodule ≤ K`. -/
@[simp, grind =]
lemma mem_projectiveBlock_iff {K : Submodule F W} {p : ℙ F W} :
    p ∈ K.projectiveBlock ↔ p.submodule ≤ K := by
  simp [projectiveBlock_def]

/-- Inclusion of projective blocks reflects and preserves submodule inclusion on all submodules. -/
@[simp, grind =]
theorem projectiveBlock_subset_projectiveBlock_iff {K₁ K₂ : Submodule F W} :
    K₁.projectiveBlock ⊆ K₂.projectiveBlock ↔ K₁ ≤ K₂ := by
  refine ⟨fun h x hx ↦ ?_, fun h p hp ↦ mem_projectiveBlock_iff.mpr
    ((mem_projectiveBlock_iff.mp hp).trans h)⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · exact K₂.zero_mem
  · have hp : Projectivization.mk F x hx0 ∈ K₁.projectiveBlock := by
      rw [mem_projectiveBlock_iff, Projectivization.submodule_mk, span_singleton_le_iff_mem]
      exact hx
    have hp₂ := mem_projectiveBlock_iff.mp (h hp)
    rwa [Projectivization.submodule_mk, span_singleton_le_iff_mem] at hp₂

/-- Assigning `K ↦ K.projectiveBlock` is injective on all submodules `K : Submodule F W`. -/
theorem projectiveBlock_injective :
    Function.Injective (projectiveBlock (F := F) (W := W)) := by
  intro K₁ K₂ h
  exact le_antisymm
    (projectiveBlock_subset_projectiveBlock_iff.mp h.le)
    (projectiveBlock_subset_projectiveBlock_iff.mp h.ge)

/-- The family of projective blocks `projectiveBlockFamily B : Finset (Finset (ℙ F W))` attached to
a finite family `B : Finset (Submodule F W)` of subspaces. -/
noncomputable def projectiveBlockFamily (B : Finset (Submodule F W)) : Finset (Finset (ℙ F W)) :=
  by classical exact B.image projectiveBlock

/-- Definitional unfolding of `Submodule.projectiveBlockFamily`. -/
lemma projectiveBlockFamily_def (B : Finset (Submodule F W)) :
    projectiveBlockFamily B = by classical exact B.image projectiveBlock := by rfl

/-- Membership in `Submodule.projectiveBlockFamily B`. -/
@[simp, grind =]
lemma mem_projectiveBlockFamily_iff {B : Finset (Submodule F W)} {β : Finset (ℙ F W)} :
    β ∈ projectiveBlockFamily B ↔ ∃ K ∈ B, K.projectiveBlock = β := by
  classical
  simp [projectiveBlockFamily_def]

/-- Because `Submodule.projectiveBlock` is injective, `projectiveBlockFamily B` has the same
cardinality as `B`. -/
@[simp, grind =]
theorem card_projectiveBlockFamily (B : Finset (Submodule F W)) :
    #(projectiveBlockFamily B) = #B := by
  classical
  rw [projectiveBlockFamily_def, Finset.card_image_of_injective B projectiveBlock_injective]

end ProjectiveBlocks

private lemma card_projectivization_eq_qBinom [Fintype F] [FiniteDimensional F W]
    [Fintype (ℙ F W)] :
    Fintype.card (ℙ F W) = qBinom (Fintype.card F) (Module.finrank F W) 1 := by
  have : Finite W := Module.finite_of_finite F
  cases nonempty_fintype W
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card (α := F),
    Nat.card_congr (Projectivization.equivSubmodule F W), natCard_finrank_eq 1]

/-- The projective block `K.projectiveBlock` of a submodule `K : Submodule F W` has cardinality
`qBinom (Fintype.card F) (Module.finrank F K) 1`. -/
@[simp, grind =]
theorem card_projectiveBlock [Fintype F] [FiniteDimensional F W] (K : Submodule F W) :
    #(K.projectiveBlock) = qBinom (Fintype.card F) (Module.finrank F K) 1 := by
  have : Finite W := Module.finite_of_finite F
  cases nonempty_fintype W
  let e : ↥(K.projectiveBlock) ≃ { H : Submodule F W // H ≤ K ∧ Module.finrank F H = 1 } :=
    { toFun := fun p ↦ ⟨p.val.submodule, mem_projectiveBlock_iff.mp p.property,
        p.val.finrank_submodule⟩
      invFun := fun H ↦
        ⟨Projectivization.mk'' H.val H.property.2,
          mem_projectiveBlock_iff.mpr
              (by simpa [Projectivization.submodule_mk''] using H.property.1)⟩
      left_inv := fun p ↦ Subtype.ext (Projectivization.mk''_submodule p.val)
      right_inv := fun H ↦ Subtype.ext (Projectivization.submodule_mk'' H.val H.property.2) }
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card (α := F),
    Nat.card_congr e, natCard_le_and_finrank_eq K 1]

/-- Any `1`-`(v, k, l)` subspace design `B` with `0 < l` induces a classical
`1`-`([v]_q, [k]_q, l)` block design on `ℙ F W`. -/
theorem IsSubspaceDesign.isTDesign_one_projectiveBlockFamily [Fintype F] [FiniteDimensional F W]
    {v k l : ℕ} {B : Finset (Submodule F W)} (hB : IsSubspaceDesign 1 v k l B)
    [Fintype (ℙ F W)] (hl : 0 < l) :
    (projectiveBlockFamily B).IsTDesign 1
      (qBinom (Fintype.card F) v 1) (qBinom (Fintype.card F) k 1) l := by
  classical
  rw [Finset.isTDesign_iff]
  refine ⟨by rw [card_projectivization_eq_qBinom, hB.finrank_eq], hl, ?_, ?_⟩
  · intro β hβ
    rcases mem_projectiveBlockFamily_iff.mp hβ with ⟨K, hK, rfl⟩
    rw [card_projectiveBlock, hB.finrank_block hK]
  · intro S hS
    rcases Finset.card_eq_one.mp hS with ⟨p, rfl⟩
    have hfilt :
        (projectiveBlockFamily B).filter ({p} ⊆ ·) =
          (B.filter (p.submodule ≤ ·)).image projectiveBlock := by
      rw [projectiveBlockFamily_def, Finset.filter_image]
      congr 1
      ext K
      simp [Finset.singleton_subset_iff]
    rw [hfilt, Finset.card_image_of_injective _ projectiveBlock_injective]
    exact hB.card_filter_le_eq p.finrank_submodule

/-- **Projective Reduction of `2`-Subspace Designs**: any `2`-`(v, k, l)` subspace design `B` with
`0 < l` induces a classical `2`-`([v]_q, [k]_q, l)` block design on `ℙ F W`. -/
theorem IsSubspaceDesign.isTDesign_projectiveBlockFamily [Fintype F] [FiniteDimensional F W]
    {v k l : ℕ} {B : Finset (Submodule F W)} (hB : IsSubspaceDesign 2 v k l B)
    [Fintype (ℙ F W)] (hl : 0 < l) :
    (projectiveBlockFamily B).IsTDesign 2
      (qBinom (Fintype.card F) v 1) (qBinom (Fintype.card F) k 1) l := by
  classical
  rw [Finset.isTDesign_iff]
  refine ⟨by rw [card_projectivization_eq_qBinom, hB.finrank_eq], hl, ?_, ?_⟩
  · intro β hβ
    rcases mem_projectiveBlockFamily_iff.mp hβ with ⟨K, hK, rfl⟩
    rw [card_projectiveBlock, hB.finrank_block hK]
  · intro S hS
    rcases Finset.card_eq_two.mp hS with ⟨p₁, p₂, hp, rfl⟩
    let T : Submodule F W := p₁.submodule ⊔ p₂.submodule
    have hT : Module.finrank F T = 2 := finrank_sup_submodule_of_ne hp
    have hfilt :
        (projectiveBlockFamily B).filter ({p₁, p₂} ⊆ ·) =
          (B.filter (T ≤ ·)).image projectiveBlock := by
      rw [projectiveBlockFamily_def, Finset.filter_image]
      congr 1
      ext K
      simp [T, Finset.insert_subset_iff, Finset.singleton_subset_iff, sup_le_iff]
    rw [hfilt, Finset.card_image_of_injective _ projectiveBlock_injective]
    exact hB.card_filter_le_eq hT

/-- Any `2`-`(v, k, l)` subspace design `B` with `0 < l` induces a balanced incomplete block design
with parameters `([v]_q, [k]_q, l)` on `ℙ F W`. -/
theorem IsSubspaceDesign.isBIBD_projectiveBlockFamily [Fintype F] [FiniteDimensional F W]
    {v k l : ℕ} {B : Finset (Submodule F W)} (hB : IsSubspaceDesign 2 v k l B)
    [Fintype (ℙ F W)] (hl : 0 < l) :
    (projectiveBlockFamily B).IsBIBD
      (qBinom (Fintype.card F) v 1) (qBinom (Fintype.card F) k 1) l :=
  (Finset.isBIBD_def _ _ _ _).mpr (hB.isTDesign_projectiveBlockFamily hl)

/-- **Projective Reduction of Symmetric `2`-Subspace Designs**: any symmetric `2`-`(v, k, l)`
subspace design `B` with `0 < l` induces a symmetric `([v]_q, [k]_q, l)`-BIBD on `ℙ F W`. -/
theorem IsSymmetricSubspaceDesign.isSymmetricBIBD_projectiveBlockFamily [Fintype F]
    [FiniteDimensional F W] {v k l : ℕ} {B : Finset (Submodule F W)}
    (hB : IsSymmetricSubspaceDesign 2 v k l B) [Fintype (ℙ F W)] (hl : 0 < l) :
    (projectiveBlockFamily B).IsSymmetricBIBD
      (qBinom (Fintype.card F) v 1) (qBinom (Fintype.card F) k 1) l :=
  ⟨hB.isSubspaceDesign.isBIBD_projectiveBlockFamily hl,
    (card_projectiveBlockFamily B).trans hB.card_blocks⟩

end ProjectiveReduction

section Benchmarks

/-- The family of all `2`-dimensional subspaces of `Fin 3 → ZMod 2` contains `7` blocks. -/
theorem card_filter_finrank_two_fin_three_zmod_two :
    #(Finset.univ.filter
        (fun K : Submodule (ZMod 2) (Fin 3 → ZMod 2) ↦ Module.finrank (ZMod 2) K = 2)) = 7 := by
  rw [card_finrank_eq 2, ZMod.card, Module.finrank_fin_fun]
  exact (qBinom_symm (2 : ℕ) (by decide : 1 ≤ 3)).trans qBinom_two_three_one

/-- All `2`-dimensional subspaces of `Fin 3 → ZMod 2` form a `2`-`(3, 2, 1)` subspace design over
`ZMod 2`. -/
theorem isSubspaceDesign_two_fin_three_zmod_two :
    IsSubspaceDesign 2 3 2 1
      (Finset.univ.filter
        (fun K : Submodule (ZMod 2) (Fin 3 → ZMod 2) ↦ Module.finrank (ZMod 2) K = 2)) := by
  have h := isSubspaceDesign_filter_finrank_eq
    (F := ZMod 2) (W := Fin 3 → ZMod 2) (t := 2) (k := 2) le_rfl
  rw [Module.finrank_fin_fun, ZMod.card] at h
  have hq : qBinom 2 (3 - 2) (2 - 2) = 1 := qBinom_zero_right 2 1
  rwa [hq] at h

/-- All `2`-dimensional subspaces of `Fin 3 → ZMod 2` form a symmetric `2`-`(3, 2, 1)` subspace
design of `7` blocks over `ZMod 2`. -/
theorem isSymmetricSubspaceDesign_two_fin_three_zmod_two :
    IsSymmetricSubspaceDesign 2 3 2 1
      (Finset.univ.filter
        (fun K : Submodule (ZMod 2) (Fin 3 → ZMod 2) ↦ Module.finrank (ZMod 2) K = 2)) := by
  refine ⟨isSubspaceDesign_two_fin_three_zmod_two, ?_⟩
  rw [card_filter_finrank_two_fin_three_zmod_two, ZMod.card, qBinom_two_three_one]

/-- All `2`-dimensional subspaces of `Fin 3 → ZMod 2` form a `1`-`(3, 2, 3)` subspace design over
`ZMod 2`. -/
theorem isSubspaceDesign_one_fin_three_zmod_two :
    IsSubspaceDesign 1 3 2 3
      (Finset.univ.filter
        (fun K : Submodule (ZMod 2) (Fin 3 → ZMod 2) ↦ Module.finrank (ZMod 2) K = 2)) := by
  have h := isSubspaceDesign_filter_finrank_eq
    (F := ZMod 2) (W := Fin 3 → ZMod 2) (t := 1) (k := 2) (by decide : 1 ≤ 2)
  rw [Module.finrank_fin_fun, ZMod.card] at h
  have hq : qBinom 2 (3 - 1) (2 - 1) = 3 := by
    rw [show 3 - 1 = 2 from rfl, show 2 - 1 = 1 from rfl, qBinom_one_right]
    decide
  rwa [hq] at h

/-- All `2`-dimensional subspaces of `Fin 3 → ZMod 2` form a symmetric `1`-`(3, 2, 3)` subspace
design over `ZMod 2`. -/
theorem isSymmetricSubspaceDesign_one_fin_three_zmod_two :
    IsSymmetricSubspaceDesign 1 3 2 3
      (Finset.univ.filter
        (fun K : Submodule (ZMod 2) (Fin 3 → ZMod 2) ↦ Module.finrank (ZMod 2) K = 2)) := by
  refine ⟨isSubspaceDesign_one_fin_three_zmod_two, ?_⟩
  rw [card_filter_finrank_two_fin_three_zmod_two, ZMod.card, qBinom_two_three_one]

/-- Projective reduction of the symmetric `2`-`(3, 2, 1)` subspace design on `Fin 3 → ZMod 2`
yields a concrete symmetric `(7, 3, 1)`-BIBD (the Fano plane) on `ℙ (ZMod 2) (Fin 3 → ZMod 2)`. -/
theorem exists_isSymmetricBIBD_projectiveBlockFamily_fin_three_zmod_two :
    ∃ inst : Fintype (ℙ (ZMod 2) (Fin 3 → ZMod 2)),
      @Finset.IsSymmetricBIBD (ℙ (ZMod 2) (Fin 3 → ZMod 2)) inst 7 3 1
        (projectiveBlockFamily
          (Finset.univ.filter
            (fun K : Submodule (ZMod 2) (Fin 3 → ZMod 2) ↦
              Module.finrank (ZMod 2) K = 2))) := by
  let inst : Fintype (ℙ (ZMod 2) (Fin 3 → ZMod 2)) := Fintype.ofFinite _
  refine ⟨inst, ?_⟩
  have h := isSymmetricSubspaceDesign_two_fin_three_zmod_two.isSymmetricBIBD_projectiveBlockFamily
    Nat.one_pos
  have hq2 : qBinom 2 2 1 = 3 := by
    rw [qBinom_one_right]
    decide
  rwa [ZMod.card, qBinom_two_three_one, hq2] at h

/-- Over a finite-dimensional module `W`, the empty family is never a `t`-`(v, k, l)` subspace
design when `0 < l` and `t ≤ Module.finrank F W`. -/
theorem not_isSubspaceDesign_empty {F : Type u} {W : Type v} [DivisionRing F] [AddCommGroup W]
    [Module F W] [FiniteDimensional F W] {t v k l : ℕ} (hl : 0 < l)
    (ht : t ≤ Module.finrank F W) :
    ¬ IsSubspaceDesign t v k l (∅ : Finset (Submodule F W)) := by
  intro h
  have hne := h.nonempty hl (h.finrank_eq ▸ ht)
  exact Finset.not_nonempty_empty hne

/-- Negative benchmark: the empty family of subspaces of `Fin 3 → ZMod 2` is not a `2`-`(3, 2, 1)`
subspace design. -/
theorem not_isSubspaceDesign_empty_fin_three_zmod_two :
    ¬ IsSubspaceDesign 2 3 2 1 (∅ : Finset (Submodule (ZMod 2) (Fin 3 → ZMod 2))) :=
  not_isSubspaceDesign_empty Nat.one_pos (by rw [Module.finrank_fin_fun]; decide)

end Benchmarks

end Submodule
