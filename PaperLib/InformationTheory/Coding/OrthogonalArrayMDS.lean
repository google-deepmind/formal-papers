module

public import PaperLib.Combinatorics.BlockDesign.OrthogonalArray
public import PaperLib.Combinatorics.OrthogonalArray.Basic
public import PaperLib.InformationTheory.Coding.SingletonBound
public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finiteness
import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

/-!
# Word-Space Orthogonal Arrays, Bridges to Canonical Arrays, and Nonlinear MDS Codes

This module extends the canonical orthogonal-array theory of
`PaperLib.Combinatorics.OrthogonalArray.Basic` (`OrthogonalArray.IsOrthogonalArray`) and
`PaperLib.Combinatorics.BlockDesign.OrthogonalArray` (`Matrix.IsOrthogonalArray`) to arbitrary
word sets (`Set.IsOrthogonalArray`) and finite word sets (`Finset.IsOrthogonalArray`) in coding
spaces `ι → α`, following A. S. Hedayat, N. J. A. Sloane, and J. Stufken, *Orthogonal Arrays:
Theory and Applications*, Springer (1999), Chapters 1–2 and Theorem 4.21.

We establish:
1. Finite-fiber-guarded word-space orthogonal arrays `Set.IsOrthogonalArray` (preventing infinite
   fibers from masquerading as index `0` via `Set.ncard = 0`), finite-code counterparts
   `Finset.IsOrthogonalArray`, and bidirectional bridges with `OrthogonalArray.IsOrthogonalArray`
   and `Matrix.IsOrthogonalArray`.
2. Word-space strength reduction, total word counts, cylinder pattern counts over arbitrary
   sub-strength coordinate sets, and `1`- and `2`-coordinate uniformity via direct delegation to
   `OrthogonalArray.IsOrthogonalArray.of_le` and `OrthogonalArray.IsOrthogonalArray.card_rows_eq`.
3. Hedayat–Sloane–Stufken Theorem 4.21 equating index-`1` orthogonal arrays of strength `t` with
   nonlinear Maximum Distance Separable codes attaining the Singleton bound (`|S| = |α|^t` and
   `d_min(S) = |ι| - t + 1`) across `Set`, `Finset`, `OrthogonalArray`, and `Matrix`, together with
   the linear `TauCeti.IsMDS` characterization.
4. Ambient full-array instances, finite `LatinSquare.IsOrthogonalArray3` / `tripleSet` bridges, and
   positive and negative sharpness witnesses on `Fin 3 → ZMod 3` and `Fin 3 → ℕ`.

## Main declarations

* `Set.IsOrthogonalArray`, `Set.isOrthogonalArray_def`, `Set.isOrthogonalArray_iff`,
  `Set.isOrthogonalArray_iff_ncard_of_finite`, `Set.isOrthogonalArray_iff_ncard_of_pos`,
  `Set.isOrthogonalArray_iff_embedding`, `Set.isOrthogonalArray_iff_orthogonalArray_subtype`,
  `Finset.IsOrthogonalArray`, `Finset.isOrthogonalArray_def`, `Finset.isOrthogonalArray_coe`,
  `Finset.isOrthogonalArray_iff_card_filter`, `Finset.isOrthogonalArray_iff_orthogonalArray`,
  `Matrix.isOrthogonalArray_iff_orthogonalArray`,
  `OrthogonalArray.isOrthogonalArray_iff_range_of_injective`,
  `Matrix.isOrthogonalArray_iff_range_of_injective`: word-space orthogonal array predicates and
  bidirectional bridges with canonical matrix and indexed array formulations.
* `Set.IsOrthogonalArray.mono_strength`, `Set.IsOrthogonalArray.ncard_eq`,
  `Finset.IsOrthogonalArray.mono_strength`, `Finset.IsOrthogonalArray.card_eq`,
  `Finset.IsOrthogonalArray.card_filter_restrict_mem`,
  `Finset.IsOrthogonalArray.card_filter_eval_eq`,
  `Finset.IsOrthogonalArray.card_filter_eval_pair_eq`: strength reduction to `u ≤ t` with index
  `μ * |α|^(t - u)`, total word counts, cylinder pattern counts, and `1`- and `2`-coordinate
  uniformity.
* `Set.isOrthogonalArray_one_iff_ncard_and_hammingMinDist`,
  `Finset.isOrthogonalArray_one_iff_card_and_hammingMinDist`,
  `OrthogonalArray.isOrthogonalArray_one_iff_injective_and_hammingMinDist`,
  `Matrix.isOrthogonalArray_one_iff_injective_and_hammingMinDist`,
  `Set.isOrthogonalArray_of_isMDS`, `Set.isOrthogonalArray_finrank_one_iff_isMDS`:
  Hedayat–Sloane–Stufken Theorem 4.21 across `Set`, `Finset`, `OrthogonalArray`, and `Matrix`,
  together with the linear `TauCeti.IsMDS` characterization.
* `Set.isOrthogonalArray_univ`, `Finset.isOrthogonalArray_univ`,
  `Set.isOrthogonalArray_two_one_iff_isOrthogonalArray3`,
  `Finset.isOrthogonalArray_two_one_iff_isOrthogonalArray3`,
  `LatinSquare.isSetOrthogonalArray_tripleSet`,
  `Set.exists_isOrthogonalArray_and_not_fin_three_zmod_three`,
  `Finset.exists_isOrthogonalArray_and_not_fin_three_zmod_three`,
  `Set.not_isOrthogonalArray_univ_nat_zero`: ambient full-array instances, bridges to
  `LatinSquare.IsOrthogonalArray3`, and concrete positive and negative sharpness witnesses.

## Formalization notes

None.

## References

* Mwawi M. Nyirenda, Siaw-Lynn Ng, Keith M. Martin, *A Combinatorial Model of Interference in
  Frequency Hopping Schemes*, arXiv:1508.02570 (2015) (source licensed under CC BY 4.0).
-/

public section

/-! ### Word-space orthogonal arrays and bridges to canonical array carriers -/

namespace Set

/-- A subset `S ⊆ ι → α` of words (runs) of length `ι` over an alphabet `α` is an **orthogonal
array** of strength `t` and index `μ` if for every `t`-element coordinate subset `T : Finset ι` and
every tuple `u : T → α`, the fiber `{x ∈ S | ∀ i : T, x i = u i}` is finite and has cardinality
`μ`. The explicit `.Finite` guard prevents infinite fibers from collapsing to `ncard = 0` when
`μ = 0`. -/
def IsOrthogonalArray {ι α : Type*} (S : Set (ι → α)) (t μ : ℕ) : Prop :=
  ∀ ⦃T : Finset ι⦄, T.card = t → ∀ u : T → α,
    {x ∈ S | ∀ i : T, x i = u i}.Finite ∧ {x ∈ S | ∀ i : T, x i = u i}.ncard = μ

/-- Definitional unfolding of `Set.IsOrthogonalArray`. -/
theorem isOrthogonalArray_def {ι α : Type*} (S : Set (ι → α)) (t μ : ℕ) :
    S.IsOrthogonalArray t μ =
      (∀ ⦃T : Finset ι⦄, T.card = t → ∀ u : T → α,
        {x ∈ S | ∀ i : T, x i = u i}.Finite ∧ {x ∈ S | ∀ i : T, x i = u i}.ncard = μ) := by
  rfl

/-- Subset-restriction characterization of `Set.IsOrthogonalArray`. -/
@[simp, grind =]
theorem isOrthogonalArray_iff {ι α : Type*} {S : Set (ι → α)} {t μ : ℕ} :
    S.IsOrthogonalArray t μ ↔
      ∀ ⦃T : Finset ι⦄, T.card = t → ∀ u : T → α,
        {x ∈ S | ∀ i : T, x i = u i}.Finite ∧ {x ∈ S | ∀ i : T, x i = u i}.ncard = μ := by
  rfl

/-- For a finite subset `S : Set (ι → α)`, fiber finiteness is automatic, so
`S.IsOrthogonalArray t μ` simplifies to `ncard = μ` on every `t`-coordinate fiber. -/
theorem isOrthogonalArray_iff_ncard_of_finite {ι α : Type*} {S : Set (ι → α)} (hS : S.Finite)
    {t μ : ℕ} :
    S.IsOrthogonalArray t μ ↔
      ∀ ⦃T : Finset ι⦄, T.card = t → ∀ u : T → α, {x ∈ S | ∀ i : T, x i = u i}.ncard = μ := by
  rw [isOrthogonalArray_iff]
  exact forall₂_congr fun T _ ↦ forall_congr' fun u ↦
    and_iff_right (hS.subset fun _ hx ↦ hx.1)

/-- For strictly positive index `0 < μ`, `ncard = μ` already guarantees fiber finiteness, so
`S.IsOrthogonalArray t μ` reduces to `ncard = μ` on every `t`-coordinate fiber. -/
theorem isOrthogonalArray_iff_ncard_of_pos {ι α : Type*} {S : Set (ι → α)} {t μ : ℕ}
    (hμ : 0 < μ) :
    S.IsOrthogonalArray t μ ↔
      ∀ ⦃T : Finset ι⦄, T.card = t → ∀ u : T → α, {x ∈ S | ∀ i : T, x i = u i}.ncard = μ := by
  rw [isOrthogonalArray_iff]
  exact forall₂_congr fun T _ ↦ forall_congr' fun u ↦
    ⟨And.right, fun h ↦ ⟨Set.finite_of_ncard_ne_zero (h ▸ hμ.ne'), h⟩⟩

/-- Coordinate-embedding characterization of `Set.IsOrthogonalArray`: `S` is an orthogonal array
of strength `t` and index `μ` if and only if for every coordinate embedding `f : Fin t ↪ ι` and
ordered tuple `u : Fin t → α`, the matching fiber in `S` is finite and has cardinality `μ`. -/
theorem isOrthogonalArray_iff_embedding {ι α : Type*} {S : Set (ι → α)} {t μ : ℕ} :
    S.IsOrthogonalArray t μ ↔
      ∀ f : Fin t ↪ ι, ∀ u : Fin t → α,
        {x ∈ S | ∀ s : Fin t, x (f s) = u s}.Finite ∧
          {x ∈ S | ∀ s : Fin t, x (f s) = u s}.ncard = μ := by
  rw [isOrthogonalArray_iff]
  constructor
  · intro hS f u
    let T : Finset ι := Finset.univ.map f
    have hT : T.card = t := by simp [T]
    let g : Fin t → T := fun s ↦ ⟨f s, Finset.mem_map_of_mem f (Finset.mem_univ s)⟩
    have hg_bij : Function.Bijective g := by
      refine ⟨fun s₁ s₂ hs ↦ f.injective (congrArg Subtype.val hs), fun i ↦ ?_⟩
      obtain ⟨s, -, hs⟩ := Finset.mem_map.mp i.property
      exact ⟨s, Subtype.ext hs⟩
    let e : Fin t ≃ T := Equiv.ofBijective g hg_bij
    have he_val : ∀ s : Fin t, (e s : ι) = f s := fun _ ↦ rfl
    have hset : {x ∈ S | ∀ s : Fin t, x (f s) = u s} =
        {x ∈ S | ∀ i : T, x i = u (e.symm i)} := by
      ext x
      simp only [Set.mem_ofPred]
      refine and_congr_right fun _ ↦ ⟨fun hx i ↦ ?_, fun hx s ↦ ?_⟩
      · have hi : f (e.symm i) = (i : ι) := by
          rw [← he_val (e.symm i), e.apply_symm_apply]
        rw [← hi]
        exact hx (e.symm i)
      · have hs := hx (e s)
        rwa [he_val s, e.symm_apply_apply] at hs
    rw [hset]
    exact hS hT (u ∘ e.symm)
  · intro hf T hT u
    have hcard : Fintype.card T = t := by rw [Fintype.card_coe, hT]
    let e : T ≃ Fin t := Fintype.equivFinOfCardEq hcard
    let f : Fin t ↪ ι := e.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ T))
    have hset : {x ∈ S | ∀ i : T, x i = u i} =
        {x ∈ S | ∀ s : Fin t, x (f s) = u (e.symm s)} := by
      ext x
      simp only [Set.mem_ofPred]
      refine and_congr_right fun _ ↦ ⟨fun hx s ↦ hx (e.symm s), fun hx i ↦ ?_⟩
      simpa [f] using hx (e i)
    rw [hset]
    exact hf f (u ∘ e.symm)

/-- Bridge between word-set orthogonal arrays `S.IsOrthogonalArray t μ` (for `S` finite) and the
canonical indexed-array predicate `OrthogonalArray.IsOrthogonalArray` on the subtype `(x : S) ↦
x.1`. -/
theorem isOrthogonalArray_iff_orthogonalArray_subtype {ι α : Type*} [DecidableEq α]
    {S : Set (ι → α)} [Fintype S] {t μ : ℕ} :
    S.IsOrthogonalArray t μ ↔
      OrthogonalArray.IsOrthogonalArray (fun (x : S) (i : ι) ↦ x.val i) t μ := by
  rw [isOrthogonalArray_iff_ncard_of_finite (Set.toFinite S), OrthogonalArray.isOrthogonalArray_iff]
  refine forall₂_congr fun T _ ↦ forall_congr' fun u ↦ ?_
  have himg : Subtype.val '' ((Finset.univ.filter fun x : S ↦ (fun i : T ↦ x.val i) = u) : Set S) =
      {x ∈ S | ∀ i : T, x i = u i} := by
    ext x
    rw [Set.mem_image]
    constructor
    · rintro ⟨⟨y, hyS⟩, hy, hyx⟩
      rw [Finset.mem_coe, Finset.mem_filter] at hy
      exact ⟨hyx ▸ hyS, fun i ↦ hyx ▸ congrFun hy.2 i⟩
    · rintro ⟨hxS, hx⟩
      exact ⟨⟨x, hxS⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext hx⟩),
        rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]

end Set

namespace Finset

/-- A finite set of words `S : Finset (ι → α)` is an **orthogonal array** of strength `t` and index
`μ` if its underlying set `(S : Set (ι → α))` is an orthogonal array of strength `t` and index
`μ`. -/
def IsOrthogonalArray {ι α : Type*} (S : Finset (ι → α)) (t μ : ℕ) : Prop :=
  (S : Set (ι → α)).IsOrthogonalArray t μ

/-- Definitional unfolding of `Finset.IsOrthogonalArray`. -/
theorem isOrthogonalArray_def {ι α : Type*} (S : Finset (ι → α)) (t μ : ℕ) :
    S.IsOrthogonalArray t μ = (S : Set (ι → α)).IsOrthogonalArray t μ := by
  rfl

/-- Coercion bridge between `Finset.IsOrthogonalArray` and `Set.IsOrthogonalArray`. -/
@[simp, grind =]
theorem isOrthogonalArray_coe {ι α : Type*} {S : Finset (ι → α)} {t μ : ℕ} :
    S.IsOrthogonalArray t μ ↔ (S : Set (ι → α)).IsOrthogonalArray t μ := by
  rfl

/-- Over a decidable alphabet `α`, `S.IsOrthogonalArray t μ` holds if and only if for every
`t`-element coordinate subset `T : Finset ι` and tuple `u : T → α`, filtering `S` by agreement with
`u` on `T` produces a finite set of cardinality `μ`. -/
theorem isOrthogonalArray_iff_card_filter {ι α : Type*} [DecidableEq α]
    {S : Finset (ι → α)} {t μ : ℕ} :
    S.IsOrthogonalArray t μ ↔
      ∀ T : Finset ι, T.card = t → ∀ u : T → α,
        (S.filter fun x ↦ ∀ i : T, x i = u i).card = μ := by
  rw [isOrthogonalArray_def, Set.isOrthogonalArray_iff_ncard_of_finite S.finite_toSet]
  refine forall₂_congr fun T _ ↦ forall_congr' fun u ↦ ?_
  have hset : ({x ∈ (S : Set (ι → α)) | ∀ i : T, x i = u i} : Set (ι → α)) =
      ((S.filter fun x ↦ ∀ i : T, x i = u i) : Set (ι → α)) := by
    ext x
    simp
  rw [hset, Set.ncard_coe_finset]

/-- Bridge between `Finset.IsOrthogonalArray` and `OrthogonalArray.IsOrthogonalArray` on the
canonical subtype `(x : S) ↦ x.1`. -/
theorem isOrthogonalArray_iff_orthogonalArray {ι α : Type*} [DecidableEq α]
    {S : Finset (ι → α)} {t μ : ℕ} :
    S.IsOrthogonalArray t μ ↔
      OrthogonalArray.IsOrthogonalArray (fun (x : S) (i : ι) ↦ x.val i) t μ :=
  (Set.isOrthogonalArray_iff_orthogonalArray_subtype (S := (S : Set (ι → α))))

end Finset

namespace Matrix

/-- Bridge between canonical block-design `Matrix.IsOrthogonalArray` and
`OrthogonalArray.IsOrthogonalArray`. -/
theorem isOrthogonalArray_iff_orthogonalArray
    {ρ col α : Type*} [Fintype ρ] [Fintype col] [Fintype α] [DecidableEq α]
    {lam m q s : ℕ} {A : Matrix ρ col α} :
    A.IsOrthogonalArray lam m q s ↔
      Fintype.card col = m ∧ Fintype.card α = q ∧ 0 < lam ∧ 2 ≤ q ∧ s ≤ m ∧
        OrthogonalArray.IsOrthogonalArray (fun r c ↦ A r c) s lam := by
  rw [Matrix.isOrthogonalArray_iff, OrthogonalArray.isOrthogonalArray_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine forall₂_congr fun S _ ↦ forall_congr' fun w ↦ ?_
  have hflt : (Finset.univ.filter fun r : ρ ↦ ∀ c : S, A r c.val = w c) =
      (Finset.univ.filter fun r : ρ ↦ (fun c : S ↦ A r c.val) = w) := by
    ext r
    simp [funext_iff]
  rw [hflt]

end Matrix

namespace OrthogonalArray

/-- When `F : ρ → ι → α` has pairwise distinct rows (`Function.Injective F`),
`OrthogonalArray.IsOrthogonalArray F t lam` holds if and only if its row set `Set.range F`
satisfies `Set.IsOrthogonalArray (Set.range F) t lam`. -/
theorem isOrthogonalArray_iff_range_of_injective
    {ρ ι α : Type*} [Fintype ρ] [DecidableEq α] {F : ρ → ι → α} (hF : Function.Injective F)
    {t lam : ℕ} :
    IsOrthogonalArray F t lam ↔ (Set.range F).IsOrthogonalArray t lam := by
  rw [isOrthogonalArray_iff, Set.isOrthogonalArray_iff_ncard_of_finite (Set.finite_range F)]
  refine forall₂_congr fun T _ ↦ forall_congr' fun u ↦ ?_
  have himg : F '' ((Finset.univ.filter fun r : ρ ↦ (fun i : T ↦ F r i) = u) : Set ρ) =
      {x ∈ Set.range F | ∀ i : T, x i = u i} := by
    ext x
    rw [Set.mem_image]
    constructor
    · rintro ⟨r, hr, hrx⟩
      rw [Finset.mem_coe, Finset.mem_filter] at hr
      exact ⟨⟨r, hrx⟩, fun i ↦ hrx ▸ congrFun hr.2 i⟩
    · rintro ⟨⟨r, rfl⟩, hr⟩
      exact ⟨r, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext hr⟩), rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ hF, Set.ncard_coe_finset]

end OrthogonalArray

namespace Matrix

/-- When `A : Matrix ρ col α` has pairwise distinct rows (`Function.Injective A`),
`A.IsOrthogonalArray lam m q s` holds if and only if `Fintype.card col = m`, `Fintype.card α = q`,
`0 < lam`, `2 ≤ q`, `s ≤ m`, and `(Set.range A).IsOrthogonalArray s lam`. -/
theorem isOrthogonalArray_iff_range_of_injective
    {ρ col α : Type*} [Fintype ρ] [Fintype col] [Fintype α]
    {A : Matrix ρ col α} (hA : Function.Injective A) {lam m q s : ℕ} :
    A.IsOrthogonalArray lam m q s ↔
      Fintype.card col = m ∧ Fintype.card α = q ∧ 0 < lam ∧ 2 ≤ q ∧ s ≤ m ∧
        (Set.range A).IsOrthogonalArray s lam := by
  classical
  rw [isOrthogonalArray_iff_orthogonalArray]
  have hinj : Function.Injective (fun (r : ρ) (c : col) ↦ A r c) := hA
  rw [OrthogonalArray.isOrthogonalArray_iff_range_of_injective hinj]

end Matrix

/-! ### Strength reduction, word cardinality, and cylinder pattern counting -/

namespace Set

/-- **Strength reduction for `Set` orthogonal arrays**: if `S ⊆ ι → α` is an orthogonal array of
strength `t` and index `μ` with `t ≤ Fintype.card ι`, then for every `u ≤ t`, `S` is also an
orthogonal array of strength `u` and index `μ * Fintype.card α ^ (t - u)`. -/
theorem IsOrthogonalArray.mono_strength {ι α : Type*} [Fintype ι] [Fintype α]
    {S : Set (ι → α)} {t u μ : ℕ} (hS : S.IsOrthogonalArray t μ)
    (hu : u ≤ t) (ht : t ≤ Fintype.card ι) :
    S.IsOrthogonalArray u (μ * Fintype.card α ^ (t - u)) := by
  classical
  let _ := Fintype.ofFinite S
  exact isOrthogonalArray_iff_orthogonalArray_subtype.mpr
    ((isOrthogonalArray_iff_orthogonalArray_subtype.mp hS).of_le hu ht)

/-- **Total word count of a `Set` orthogonal array**: every `S : Set (ι → α)` satisfying
`S.IsOrthogonalArray t μ` with `t ≤ Fintype.card ι` has cardinality
`S.ncard = μ * Fintype.card α ^ t`. -/
theorem IsOrthogonalArray.ncard_eq {ι α : Type*} [Fintype ι] [Fintype α]
    {S : Set (ι → α)} {t μ : ℕ} (hS : S.IsOrthogonalArray t μ) (ht : t ≤ Fintype.card ι) :
    S.ncard = μ * Fintype.card α ^ t := by
  classical
  let _ := Fintype.ofFinite S
  have hcard := (isOrthogonalArray_iff_orthogonalArray_subtype.mp hS).card_rows_eq ht
  rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hcard

end Set

namespace Finset

/-- **Strength reduction for `Finset` orthogonal arrays**: if `S : Finset (ι → α)` is an orthogonal
array of strength `t` and index `μ` with `t ≤ Fintype.card ι`, then for every `u ≤ t`, `S` is also
an orthogonal array of strength `u` and index `μ * Fintype.card α ^ (t - u)`. -/
theorem IsOrthogonalArray.mono_strength {ι α : Type*} [Fintype ι] [Fintype α]
    {S : Finset (ι → α)} {t u μ : ℕ} (hS : S.IsOrthogonalArray t μ)
    (hu : u ≤ t) (ht : t ≤ Fintype.card ι) :
    S.IsOrthogonalArray u (μ * Fintype.card α ^ (t - u)) :=
  Set.IsOrthogonalArray.mono_strength hS hu ht

/-- **Total word count of a `Finset` orthogonal array**: every `S : Finset (ι → α)` satisfying
`S.IsOrthogonalArray t μ` with `t ≤ Fintype.card ι` has cardinality
`S.card = μ * Fintype.card α ^ t`. -/
theorem IsOrthogonalArray.card_eq {ι α : Type*} [Fintype ι] [Fintype α]
    {S : Finset (ι → α)} {t μ : ℕ} (hS : S.IsOrthogonalArray t μ) (ht : t ≤ Fintype.card ι) :
    S.card = μ * Fintype.card α ^ t := by
  rw [← Set.ncard_coe_finset]
  exact Set.IsOrthogonalArray.ncard_eq hS ht

/-- **Cylinder pattern counting**: for an orthogonal array `S : Finset (ι → α)` of strength `t` and
index `μ`, any coordinate subset `P : Finset ι` with `P.card ≤ t ≤ Fintype.card ι`, and any pattern
set `E : Finset (P → α)`, the number of words in `S` whose restriction to `P` lies in `E` equals
`μ * E.card * Fintype.card α ^ (t - P.card)`. -/
theorem IsOrthogonalArray.card_filter_restrict_mem
    {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {S : Finset (ι → α)} {t μ : ℕ} (hS : S.IsOrthogonalArray t μ)
    (P : Finset ι) (hP : P.card ≤ t) (ht : t ≤ Fintype.card ι) (E : Finset (P → α)) :
    (S.filter fun x ↦ (fun i : P ↦ x i) ∈ E).card =
      μ * E.card * Fintype.card α ^ (t - P.card) := by
  have hSP : S.IsOrthogonalArray P.card (μ * Fintype.card α ^ (t - P.card)) :=
    hS.mono_strength hP ht
  have hfiber : ∀ u : P → α,
      (S.filter fun x ↦ (fun i : P ↦ x i) = u).card = μ * Fintype.card α ^ (t - P.card) := by
    intro u
    have hu := isOrthogonalArray_iff_card_filter.mp hSP P rfl u
    have hflt : (S.filter fun x ↦ (fun i : P ↦ x i) = u) =
        S.filter (fun x ↦ ∀ i : P, x i = u i) := by
      ext x
      simp [funext_iff]
    rw [hflt, hu]
  have hbi : (S.filter fun x ↦ (fun i : P ↦ x i) ∈ E) =
      E.biUnion (fun u ↦ S.filter fun x ↦ (fun i : P ↦ x i) = u) := by
    ext x
    simp [and_comm]
  have hdisj : (E : Set (P → α)).PairwiseDisjoint
      (fun u ↦ S.filter fun x ↦ (fun i : P ↦ x i) = u) := by
    intro u₁ _ u₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_filter] at hx₁ hx₂
    exact hne (hx₁.2.symm.trans hx₂.2)
  rw [hbi, Finset.card_biUnion hdisj]
  simp only [hfiber, Finset.sum_const, smul_eq_mul]
  ring

/-- **Single-coordinate uniformity**: in an orthogonal array `S : Finset (ι → α)` of strength
`1 ≤ t ≤ Fintype.card ι` and index `μ`, each symbol `a : α` appears at each coordinate `i : ι` in
exactly `μ * Fintype.card α ^ (t - 1)` words of `S`. -/
theorem IsOrthogonalArray.card_filter_eval_eq
    {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {S : Finset (ι → α)} {t μ : ℕ} (hS : S.IsOrthogonalArray t μ)
    (ht1 : 1 ≤ t) (ht : t ≤ Fintype.card ι) (i : ι) (a : α) :
    (S.filter fun x ↦ x i = a).card = μ * Fintype.card α ^ (t - 1) := by
  have hS1 : S.IsOrthogonalArray 1 (μ * Fintype.card α ^ (t - 1)) := hS.mono_strength ht1 ht
  have hcard :=
    isOrthogonalArray_iff_card_filter.mp hS1 {i} (Finset.card_singleton i) (fun _ ↦ a)
  have hflt : (S.filter fun x ↦ x i = a) =
      S.filter (fun x ↦ ∀ j : ({i} : Finset ι), x j = a) := by
    ext x
    simp
  rw [hflt, hcard]

/-- **Pair-coordinate uniformity**: in an orthogonal array `S : Finset (ι → α)` of strength
`2 ≤ t ≤ Fintype.card ι` and index `μ`, every ordered pair of symbols `(a, b)` appears at any two
distinct coordinates `i ≠ j` in exactly `μ * Fintype.card α ^ (t - 2)` words of `S`. -/
theorem IsOrthogonalArray.card_filter_eval_pair_eq
    {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {S : Finset (ι → α)} {t μ : ℕ} (hS : S.IsOrthogonalArray t μ)
    (ht2 : 2 ≤ t) (ht : t ≤ Fintype.card ι) {i j : ι} (hij : i ≠ j) (a b : α) :
    (S.filter fun x ↦ x i = a ∧ x j = b).card = μ * Fintype.card α ^ (t - 2) := by
  classical
  have hS2 : S.IsOrthogonalArray 2 (μ * Fintype.card α ^ (t - 2)) := hS.mono_strength ht2 ht
  let P : Finset ι := {i, j}
  let u : P → α := fun k ↦ if (k : ι) = i then a else b
  have hcard := isOrthogonalArray_iff_card_filter.mp hS2 P (Finset.card_pair hij) u
  have hflt : (S.filter fun x ↦ x i = a ∧ x j = b) =
      S.filter (fun x ↦ ∀ k : P, x k = u k) := by
    ext x
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    constructor
    · rintro ⟨hi, hj⟩ ⟨k, hk⟩
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · simpa [u] using hi
      · cases Finset.mem_singleton.mp hk'
        simpa [u, hij.symm] using hj
    · intro hx
      have hi : x i = a := by simpa [u] using hx ⟨i, Finset.mem_insert_self i {j}⟩
      have hj : x j = b := by
        simpa [u, hij.symm] using
          hx ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩
      exact ⟨hi, hj⟩
  rw [hflt, hcard]

end Finset

/-! ### Equivalence between index-`1` orthogonal arrays and nonlinear MDS codes -/

namespace Set

/-- **Equivalence between index-`1` orthogonal arrays and nonlinear MDS codes (`Set` form)**: over
an alphabet `α` with `2 ≤ Fintype.card α` and strength `1 ≤ t ≤ Fintype.card ι`, a code
`S ⊆ ι → α` is an orthogonal array of strength `t` and index `1` if and only if `S` has
cardinality `Fintype.card α ^ t` and minimum Hamming distance `Fintype.card ι - t + 1` (attaining
equality in the nonlinear Singleton bound). -/
theorem isOrthogonalArray_one_iff_ncard_and_hammingMinDist
    {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {S : Set (ι → α)} {t : ℕ}
    (hα : 2 ≤ Fintype.card α) (ht1 : 1 ≤ t) (ht : t ≤ Fintype.card ι) :
    S.IsOrthogonalArray t 1 ↔
      S.ncard = Fintype.card α ^ t ∧ S.hammingMinDist = Fintype.card ι - t + 1 := by
  classical
  constructor
  · intro hS
    have hcard : S.ncard = Fintype.card α ^ t := by simpa using hS.ncard_eq ht
    have h2 : 2 ≤ S.ncard := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ Fintype.card α ^ 1 := Nat.pow_le_pow_left hα 1
        _ ≤ Fintype.card α ^ t := Nat.pow_le_pow_right (by omega) ht1
        _ = S.ncard := hcard.symm
    have hnt : S.Nontrivial :=
      (Set.one_lt_ncard_iff_nontrivial_and_finite.mp (by omega)).1
    obtain ⟨x, hxS, y, hyS, hxy, hd_eq⟩ := Set.exists_hammingDist_eq_hammingMinDist hnt
    have hd_lower : Fintype.card ι - t + 1 ≤ S.hammingMinDist := by
      rw [← hd_eq]
      by_contra hlt
      let Aeq : Finset ι := Finset.univ.filter fun i ↦ x i = y i
      have hsum_card : hammingDist x y + Aeq.card = Fintype.card ι := by
        simpa [hammingDist, Aeq] using
          Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
            (fun i ↦ x i ≠ y i)
      have ht_le_A : t ≤ Aeq.card := by omega
      obtain ⟨T, hTA, hT⟩ := Finset.exists_subset_card_eq ht_le_A
      let F : Set (ι → α) := {z ∈ S | ∀ i : T, z i = x i}
      have hxF : x ∈ F := ⟨hxS, fun _ ↦ rfl⟩
      have hyF : y ∈ F := ⟨hyS, fun i ↦ ((Finset.mem_filter.mp (hTA i.property)).2).symm⟩
      have hpair : ({x, y} : Set (ι → α)) ⊆ F := by
        intro z hz
        rcases Set.mem_insert_iff.mp hz with rfl | hz'
        · exact hxF
        · exact (Set.mem_singleton_iff.mp hz') ▸ hyF
      have h2F : 2 ≤ F.ncard := by
        calc 2 = ({x, y} : Set (ι → α)).ncard := (Set.ncard_pair hxy).symm
          _ ≤ F.ncard := Set.ncard_le_ncard hpair (Set.toFinite F)
      have h1F : F.ncard = 1 := (hS hT (fun i ↦ x i)).2
      omega
    have hsing := Set.natCard_le_pow_card_sub_hammingMinDist_add_one hnt
    rw [Nat.card_coe_set_eq, hcard] at hsing
    have ht_le : t ≤ Fintype.card ι - S.hammingMinDist + 1 :=
      (Nat.pow_le_pow_iff_right (by omega : 1 < Fintype.card α)).mp hsing
    have hd_le_n : S.hammingMinDist ≤ Fintype.card ι := Set.hammingMinDist_le_card
    exact ⟨hcard, by omega⟩
  · rintro ⟨hcard, hd⟩
    rw [isOrthogonalArray_iff_ncard_of_finite (Set.toFinite S)]
    intro T hT u
    let s : Set ι := (T : Set ι)
    have hsc : sᶜ.ncard < S.hammingMinDist := by
      have hsum := Set.ncard_add_ncard_compl s
      rw [Nat.card_eq_fintype_card, Set.ncard_coe_finset, hT] at hsum
      omega
    let r : S → (s → α) := fun x i ↦ x.val i
    have hinj : Function.Injective r :=
      Set.injective_restrict_of_ncard_compl_lt_hammingMinDist hsc
    let _ := Fintype.ofFinite S
    have hcard_eq : Fintype.card S = Fintype.card (s → α) := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hcard, Fintype.card_fun,
        Set.fintypeCard_eq_ncard, Set.ncard_coe_finset, hT]
    have hbij : Function.Bijective r :=
      (Fintype.bijective_iff_injective_and_card r).mpr ⟨hinj, hcard_eq⟩
    obtain ⟨x₀, hx₀⟩ := hbij.2 u
    have hsingleton : {x ∈ S | ∀ i : T, x i = u i} = {x₀.val} := by
      ext x
      simp only [Set.mem_ofPred, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hxS, hx⟩
        have hrx : r ⟨x, hxS⟩ = u := funext hx
        exact congrArg Subtype.val (hinj (hrx.trans hx₀.symm))
      · rintro rfl
        exact ⟨x₀.property, fun i ↦ congrFun hx₀ i⟩
    rw [hsingleton, Set.ncard_singleton]

/-- Every Maximum Distance Separable linear code `C : TauCeti.LinearCode F ι` over a finite field
`F` is an orthogonal array of strength `Module.finrank F C` and index `1`. -/
theorem isOrthogonalArray_of_isMDS
    {F ι : Type*} [Field F] [Finite F] [DecidableEq F] [Fintype ι]
    {C : TauCeti.LinearCode F ι} (hC : TauCeti.IsMDS C) :
    (C : Set (ι → F)).IsOrthogonalArray (Module.finrank F C) 1 := by
  let _ := Fintype.ofFinite F
  have hα : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hnt : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hC.ne_bot
  have ht1 : 1 ≤ Module.finrank F C := Module.finrank_pos
  have ht : Module.finrank F C ≤ Fintype.card ι := by
    simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  rw [isOrthogonalArray_one_iff_ncard_and_hammingMinDist hα ht1 ht]
  refine ⟨?_, hC.hammingMinDist_eq⟩
  rw [← Nat.card_coe_set_eq]
  change Nat.card C = Fintype.card F ^ Module.finrank F C
  rw [Module.natCard_eq_pow_finrank (K := F) (V := C), Nat.card_eq_fintype_card]

/-- Equivalence between `TauCeti.IsMDS C` and the index-`1` orthogonal array property of strength
`Module.finrank F C` for any nonzero linear code `C` over a finite field `F`. -/
theorem isOrthogonalArray_finrank_one_iff_isMDS
    {F ι : Type*} [Field F] [Finite F] [DecidableEq F] [Fintype ι]
    {C : TauCeti.LinearCode F ι} (hC : C ≠ ⊥) :
    (C : Set (ι → F)).IsOrthogonalArray (Module.finrank F C) 1 ↔ TauCeti.IsMDS C := by
  refine ⟨fun hOA ↦ ?_, isOrthogonalArray_of_isMDS⟩
  let _ := Fintype.ofFinite F
  have hα : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hnt : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hC
  have ht1 : 1 ≤ Module.finrank F C := Module.finrank_pos
  have ht : Module.finrank F C ≤ Fintype.card ι := by
    simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  have hd := ((isOrthogonalArray_one_iff_ncard_and_hammingMinDist hα ht1 ht).mp hOA).2
  exact (TauCeti.isMDS_def C).mpr ⟨hC, by omega⟩

end Set

namespace Finset

/-- **Equivalence between index-`1` orthogonal arrays and nonlinear MDS codes (`Finset` form)**:
for `2 ≤ Fintype.card α` and `1 ≤ t ≤ Fintype.card ι`, a finite word set `S : Finset (ι → α)`
satisfies `S.IsOrthogonalArray t 1` if and only if `S.card = Fintype.card α ^ t` and
`(S : Set (ι → α)).hammingMinDist = Fintype.card ι - t + 1`. -/
theorem isOrthogonalArray_one_iff_card_and_hammingMinDist
    {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {S : Finset (ι → α)} {t : ℕ}
    (hα : 2 ≤ Fintype.card α) (ht1 : 1 ≤ t) (ht : t ≤ Fintype.card ι) :
    S.IsOrthogonalArray t 1 ↔
      S.card = Fintype.card α ^ t ∧
        (S : Set (ι → α)).hammingMinDist = Fintype.card ι - t + 1 := by
  rw [isOrthogonalArray_def, Set.isOrthogonalArray_one_iff_ncard_and_hammingMinDist hα ht1 ht,
    Set.ncard_coe_finset]

end Finset

namespace OrthogonalArray

/-- **Equivalence between index-`1` orthogonal arrays and nonlinear MDS codes (`OrthogonalArray`
form)**: for `2 ≤ Fintype.card α` and `1 ≤ t ≤ Fintype.card ι`, an indexed array
`F : ρ → ι → α` satisfies `OrthogonalArray.IsOrthogonalArray F t 1` if and only if
`Fintype.card ρ = Fintype.card α ^ t`, `Function.Injective F`, and
`(Set.range F).hammingMinDist = Fintype.card ι - t + 1`. -/
theorem isOrthogonalArray_one_iff_injective_and_hammingMinDist
    {ρ ι α : Type*} [Fintype ρ] [Fintype ι] [Fintype α] [DecidableEq α]
    {F : ρ → ι → α} {t : ℕ}
    (hα : 2 ≤ Fintype.card α) (ht1 : 1 ≤ t) (ht : t ≤ Fintype.card ι) :
    IsOrthogonalArray F t 1 ↔
      Fintype.card ρ = Fintype.card α ^ t ∧
        Function.Injective F ∧
        (Set.range F).hammingMinDist = Fintype.card ι - t + 1 := by
  constructor
  · intro hF
    have hρ : Fintype.card ρ = Fintype.card α ^ t := by simpa using hF.card_rows_eq ht
    have hinj : Function.Injective F := hF.injective_of_index_one ht1 ht
    have hrange : (Set.range F).IsOrthogonalArray t 1 :=
      (isOrthogonalArray_iff_range_of_injective hinj).mp hF
    have hd := ((Set.isOrthogonalArray_one_iff_ncard_and_hammingMinDist hα ht1 ht).mp hrange).2
    exact ⟨hρ, hinj, hd⟩
  · rintro ⟨hρ, hinj, hd⟩
    rw [isOrthogonalArray_iff_range_of_injective hinj,
      Set.isOrthogonalArray_one_iff_ncard_and_hammingMinDist hα ht1 ht]
    refine ⟨?_, hd⟩
    have hrange_eq : Set.range F = F '' Set.univ := (Set.image_univ).symm
    rw [hrange_eq, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
      Nat.card_eq_fintype_card, hρ]

end OrthogonalArray

namespace Matrix

/-- **Equivalence between index-`1` orthogonal arrays and nonlinear MDS codes (canonical `Matrix`
form)**: for `1 ≤ t`, a matrix `A : Matrix ρ col α` satisfies `A.IsOrthogonalArray 1 m q t`
if and only if `Fintype.card col = m`, `Fintype.card α = q`, `2 ≤ q`, `t ≤ m`,
`Fintype.card ρ = q ^ t`, `Function.Injective A`, and `(Set.range A).hammingMinDist = m - t + 1`. -/
theorem isOrthogonalArray_one_iff_injective_and_hammingMinDist
    {ρ col α : Type*} [Fintype ρ] [Fintype col] [Fintype α] [DecidableEq α]
    {A : Matrix ρ col α} {m q t : ℕ} (ht1 : 1 ≤ t) :
    A.IsOrthogonalArray 1 m q t ↔
      Fintype.card col = m ∧ Fintype.card α = q ∧ 2 ≤ q ∧ t ≤ m ∧
        Fintype.card ρ = q ^ t ∧ Function.Injective A ∧
        (Set.range A).hammingMinDist = m - t + 1 := by
  rw [isOrthogonalArray_iff_orthogonalArray]
  constructor
  · rintro ⟨rfl, rfl, _, hq, ht, hOA⟩
    have hmds :=
      (OrthogonalArray.isOrthogonalArray_one_iff_injective_and_hammingMinDist
        (F := A) hq ht1 ht).mp hOA
    exact ⟨rfl, rfl, hq, ht, hmds⟩
  · rintro ⟨rfl, rfl, hq, ht, hmds⟩
    refine ⟨rfl, rfl, Nat.one_pos, hq, ht, ?_⟩
    exact (OrthogonalArray.isOrthogonalArray_one_iff_injective_and_hammingMinDist
      (F := A) hq ht1 ht).mpr hmds

end Matrix

/-! ### Ambient word space, `LatinSquare` bridges, and concrete sharpness witnesses -/

namespace Set

/-- For every `t ≤ Fintype.card ι`, the ambient full array `Set.univ : Set (ι → α)` is an
orthogonal array of strength `t` and index `Fintype.card α ^ (Fintype.card ι - t)`. -/
theorem isOrthogonalArray_univ {ι α : Type*} [Fintype ι] [Fintype α] {t : ℕ}
    (ht : t ≤ Fintype.card ι) :
    (Set.univ : Set (ι → α)).IsOrthogonalArray t (Fintype.card α ^ (Fintype.card ι - t)) := by
  have huniv_top : (Set.univ : Set (ι → α)).IsOrthogonalArray (Fintype.card ι) 1 := by
    rw [isOrthogonalArray_iff_ncard_of_finite (Set.toFinite _)]
    intro T hT u
    have hT_eq : T = Finset.univ := Finset.eq_univ_of_card T hT
    have hsing : {x ∈ (Set.univ : Set (ι → α)) | ∀ i : T, x i = u i} =
        {fun i : ι ↦ u ⟨i, hT_eq ▸ Finset.mem_univ i⟩} := by
      ext x
      simp only [Set.mem_ofPred, Set.mem_univ, true_and, Set.mem_singleton_iff, funext_iff]
      exact ⟨fun hx i ↦ hx ⟨i, hT_eq ▸ Finset.mem_univ i⟩, fun hx ⟨i, _⟩ ↦ hx i⟩
    rw [hsing, Set.ncard_singleton]
  simpa using huniv_top.mono_strength ht le_rfl

/-- Bridge between `Set.IsOrthogonalArray T 2 1` over a finite alphabet `α` and
`LatinSquare.IsOrthogonalArray3 T`, delegated to
`OrthogonalArray.isOrthogonalArray_subtype_two_one_iff_isOrthogonalArray3`. -/
theorem isOrthogonalArray_two_one_iff_isOrthogonalArray3 {α : Type*} [Finite α]
    {T : Set (Fin 3 → α)} :
    T.IsOrthogonalArray 2 1 ↔ LatinSquare.IsOrthogonalArray3 T := by
  classical
  let _ := Fintype.ofFinite T
  exact isOrthogonalArray_iff_orthogonalArray_subtype.trans
    (OrthogonalArray.isOrthogonalArray_subtype_two_one_iff_isOrthogonalArray3 T)

end Set

namespace Finset

/-- For every `t ≤ Fintype.card ι`, `Finset.univ : Finset (ι → α)` is an orthogonal array of
strength `t` and index `Fintype.card α ^ (Fintype.card ι - t)`. -/
theorem isOrthogonalArray_univ {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] {t : ℕ}
    (ht : t ≤ Fintype.card ι) :
    (Finset.univ : Finset (ι → α)).IsOrthogonalArray t (Fintype.card α ^ (Fintype.card ι - t)) := by
  simpa [isOrthogonalArray_def] using Set.isOrthogonalArray_univ ht

/-- Bridge between `Finset.IsOrthogonalArray T 2 1` and
`LatinSquare.IsOrthogonalArray3 (T : Set _)`, delegated to
`OrthogonalArray.isOrthogonalArray_subtype_two_one_iff_isOrthogonalArray3`. -/
theorem isOrthogonalArray_two_one_iff_isOrthogonalArray3 {α : Type*}
    {T : Finset (Fin 3 → α)} :
    T.IsOrthogonalArray 2 1 ↔ LatinSquare.IsOrthogonalArray3 (T : Set (Fin 3 → α)) := by
  classical
  refine isOrthogonalArray_iff_orthogonalArray.trans ?_
  convert OrthogonalArray.isOrthogonalArray_subtype_two_one_iff_isOrthogonalArray3
    (T : Set (Fin 3 → α))

end Finset

namespace LatinSquare

/-- The `(row, column, symbol)` triple set `L.tripleSet : Set (Fin 3 → α)` of any finite
`LatinSquare α` is an orthogonal array of strength `2` and index `1`, delegated directly to
`LatinSquare.isOrthogonalArray_tripleSet`. -/
theorem isSetOrthogonalArray_tripleSet {α : Type*} [Finite α] (L : LatinSquare α) :
    L.tripleSet.IsOrthogonalArray 2 1 := by
  classical
  let _ := Fintype.ofFinite α
  exact Set.isOrthogonalArray_iff_orthogonalArray_subtype.mpr L.isOrthogonalArray_tripleSet

end LatinSquare

namespace Set

/-- Concrete positive and negative sharpness witnesses on `Fin 3 → ZMod 3`:
1. The addition triple set `{x : Fin 3 → ZMod 3 | x 0 + x 1 = x 2}` is an orthogonal array of
   strength `2` and index `1`, with cardinality `9` and minimum Hamming distance `2`.
2. The hyperplane `{x : Fin 3 → ZMod 3 | x 0 = 0}` also has cardinality `9 = 3 ^ 2`, yet fails
   `IsOrthogonalArray 2 1` (showing cardinality `|α|^t` alone is insufficient without the
   minimum-distance condition). -/
theorem exists_isOrthogonalArray_and_not_fin_three_zmod_three :
    (∃ S : Set (Fin 3 → ZMod 3),
      S.IsOrthogonalArray 2 1 ∧ S.ncard = 9 ∧ S.hammingMinDist = 2) ∧
    (∃ S : Set (Fin 3 → ZMod 3), S.ncard = 9 ∧ ¬ S.IsOrthogonalArray 2 1) := by
  refine ⟨⟨(LatinSquare.add (ZMod 3)).tripleSet, ?_⟩, ⟨{x : Fin 3 → ZMod 3 | x 0 = 0}, ?_⟩⟩
  · have hOA : (LatinSquare.add (ZMod 3)).tripleSet.IsOrthogonalArray 2 1 :=
      (LatinSquare.add (ZMod 3)).isSetOrthogonalArray_tripleSet
    have hmds := (isOrthogonalArray_one_iff_ncard_and_hammingMinDist
      (ι := Fin 3) (α := ZMod 3) (t := 2) (by decide) (by omega) (by decide)).mp hOA
    refine ⟨hOA, ?_, ?_⟩
    · simpa using hmds.1
    · simpa using hmds.2
  · have hcard : ({x : Fin 3 → ZMod 3 | x 0 = 0} : Set (Fin 3 → ZMod 3)).ncard = 9 := by
      have heq : ({x : Fin 3 → ZMod 3 | x 0 = 0} : Set (Fin 3 → ZMod 3)) =
          ((Finset.univ.filter fun x : Fin 3 → ZMod 3 ↦ x 0 = 0) : Set (Fin 3 → ZMod 3)) := by
        ext x
        simp
      rw [heq, Set.ncard_coe_finset]
      decide
    refine ⟨hcard, fun hOA ↦ ?_⟩
    have h01 := isOrthogonalArray_two_one_iff_isOrthogonalArray3.mp hOA 0 1 (by decide) 1 0
    obtain ⟨t, ⟨htS, ht0, -⟩, -⟩ := h01
    have ht0' : t 0 = 0 := htS
    rw [ht0] at ht0'
    exact one_ne_zero ht0'

/-- Negative zero-index sharpness witness on `Fin 3 → ℕ`: the infinite space `Set.univ` is not an
orthogonal array of strength `2` and index `0`, because every `2`-coordinate fiber is infinite
rather than empty (which would falsely appear to have `ncard = 0` without the explicit `.Finite`
guard in `Set.IsOrthogonalArray`). -/
theorem not_isOrthogonalArray_univ_nat_zero :
    ¬ (Set.univ : Set (Fin 3 → ℕ)).IsOrthogonalArray 2 0 := by
  intro h
  have hfin : ({x : Fin 3 → ℕ | x ∈ (Set.univ : Set (Fin 3 → ℕ)) ∧
      ∀ i : ({(0 : Fin 3), 1} : Finset (Fin 3)), x i = 0} : Set (Fin 3 → ℕ)).Finite :=
    (h (by decide : ({(0 : Fin 3), 1} : Finset (Fin 3)).card = 2) (fun _ ↦ 0)).1
  let f : ℕ → Fin 3 → ℕ := fun n i ↦ if i = 2 then n else 0
  have hinj : Function.Injective f := fun a b hab ↦ by
    have h2 := congrFun hab 2
    simpa [f] using h2
  have hsub : Set.range f ⊆ {x : Fin 3 → ℕ | x ∈ (Set.univ : Set (Fin 3 → ℕ)) ∧
      ∀ i : ({(0 : Fin 3), 1} : Finset (Fin 3)), x i = 0} := by
    rintro _ ⟨n, rfl⟩
    refine ⟨trivial, fun ⟨i, hi⟩ ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp [f]
  exact (Set.infinite_range_of_injective hinj) (hfin.subset hsub)

end Set

namespace Finset

/-- Finite-set counterpart of `Set.exists_isOrthogonalArray_and_not_fin_three_zmod_three` on
`Fin 3 → ZMod 3`. -/
theorem exists_isOrthogonalArray_and_not_fin_three_zmod_three :
    (∃ S : Finset (Fin 3 → ZMod 3),
      S.IsOrthogonalArray 2 1 ∧ S.card = 9 ∧ (S : Set (Fin 3 → ZMod 3)).hammingMinDist = 2) ∧
    (∃ S : Finset (Fin 3 → ZMod 3), S.card = 9 ∧ ¬ S.IsOrthogonalArray 2 1) := by
  classical
  obtain ⟨⟨S₁, hOA₁, hc₁, hd₁⟩, ⟨S₂, hc₂, hnOA₂⟩⟩ :=
    Set.exists_isOrthogonalArray_and_not_fin_three_zmod_three
  refine ⟨⟨S₁.toFinset, ?_, ?_, ?_⟩, ⟨S₂.toFinset, ?_, ?_⟩⟩
  · simpa [isOrthogonalArray_def] using hOA₁
  · rwa [← Set.ncard_eq_toFinset_card']
  · simpa using hd₁
  · rwa [← Set.ncard_eq_toFinset_card']
  · simpa [isOrthogonalArray_def] using hnOA₂

end Finset
