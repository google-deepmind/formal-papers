module

public import PaperLib.SetTheory.Descriptive.BernsteinSet
public import Mathlib.Topology.GDelta.Basic

import Mathlib.Analysis.Real.Cardinality
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.Topology.Algebra.Module.PerfectSpace
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Topology.Baire.Mycielski

/-!
# Disjoint Partitions into Bernstein Sets and Baire Category Properties

This module extends `PaperLib.SetTheory.Descriptive.BernsteinSet` with the Sierpiński–Lusin
existence theorem for continuum-many pairwise disjoint Bernstein sets in Polish spaces and
Kuratowski's Baire-category theorem showing that Bernstein sets are nonmeager in every nonempty
open set of a perfect completely metrizable space (and in every nontrivial interval of `ℝ`):

1. **Sierpiński–Lusin disjoint Bernstein families**:
   `Descriptive.exists_continuum_pairwiseDisjoint_isBernsteinSet` constructs a family
   `B : (ℕ → Bool) → Set X` of `2 ^ ℵ₀` pairwise disjoint Bernstein sets in any Polish space `X`
   by transfinite recursion of length `𝔠` along `Cardinal.continuum.ord.ToType`, together with
   finite partitions `Descriptive.exists_fin_succ_partition_isBernsteinSet` into `n + 2` pairwise
   disjoint Bernstein sets covering `X`, and specializations to `ℝ`.
2. **Kuratowski second-category theorem**:
   `Descriptive.IsBernsteinSet.not_isMeagre_inter_isOpen` proves that for any Bernstein set `B` in
   a perfect completely metrizable space `X` and any nonempty open set `U ⊆ X`, the intersection
   `B ∩ U` is nonmeager in `X`, deduced via `TauCeti.mycielski` on the open subspace `U`, with
   specializations to nontrivial intervals (`Set.Ioo`, `Set.Icc`, `Set.Ico`, `Set.Ioc`, and
   arbitrary sets with nonempty interior) in `ℝ`.
3. **Sharpness witnesses**:
   concrete witnesses showing that complementing `n + 1` arbitrary disjoint Bernstein sets when
   `n ≥ 1` need not yield a Bernstein set, and that being nonmeager in every nonempty open
   interval of `ℝ` does not imply being a Bernstein set (witnessed by `Set.univ`).

## Main declarations

- `Descriptive.exists_continuum_pairwiseDisjoint_isBernsteinSet`,
  `Descriptive.exists_fin_pairwiseDisjoint_isBernsteinSet`,
  `Descriptive.exists_fin_succ_partition_isBernsteinSet`,
  `Descriptive.exists_continuum_pairwiseDisjoint_isBernsteinSet_real`,
  `Descriptive.exists_fin_succ_partition_isBernsteinSet_real`:
  Sierpiński–Lusin disjoint Bernstein families and finite Bernstein partitions.
- `Descriptive.IsBernsteinSet.not_isMeagre_inter_isOpen`,
  `Descriptive.IsBernsteinSet.not_isMeagre_of_isCompletelyMetrizableSpace`,
  `Descriptive.IsBernsteinSet.not_isMeagre_inter_of_nonempty_interior`,
  `Descriptive.IsBernsteinSet.not_isMeagre_inter_Ioo`,
  `Descriptive.IsBernsteinSet.not_isMeagre_inter_Icc`,
  `Descriptive.IsBernsteinSet.not_isMeagre_inter_Ico`,
  `Descriptive.IsBernsteinSet.not_isMeagre_inter_Ioc`:
  Kuratowski's second-category theorem for Bernstein sets on nonempty open sets and real intervals.
- `Descriptive.exists_two_disjoint_isBernsteinSet_sdiff_not_isBernsteinSet`,
  `Descriptive.exists_not_isMeagre_inter_Ioo_not_isBernsteinSet`:
  sharpness witnesses on `ℝ`.

## References

* Ol'ga Sipacheva, *The Covering Dimension of the Sorgenfrey Plane*, arXiv:2110.08867 (2021)
  (source licensed under CC BY 4.0).
-/

public section

namespace Descriptive

open Cardinal Function Set TopologicalSpace Topology

section SierpinskiLusin

universe u

private lemma exists_surjective_cantor_prod_uncountableClosed {X : Type u} [TopologicalSpace X]
    [SecondCountableTopology X] (hne : Nonempty {F : Set X // IsClosed F ∧ ¬ F.Countable}) :
    ∃ φ : Cardinal.continuum.{u}.ord.ToType →
        (ℕ → Bool) × {F : Set X // IsClosed F ∧ ¬ F.Countable},
      Function.Surjective φ := by
  let UC := {F : Set X // IsClosed F ∧ ¬ F.Countable}
  let Γ := Cardinal.continuum.{u}.ord.ToType
  have hUC_le : #UC ≤ 𝔠 := by
    let g : UC → {F : Set X | IsClosed F} := fun F ↦ ⟨F.val, F.property.1⟩
    have hg : Function.Injective g :=
      fun _ _ h ↦ Subtype.ext (congrArg (fun p : {F : Set X | IsClosed F} ↦ p.val) h)
    exact (Cardinal.mk_le_of_injective hg).trans (card_isClosed_le_continuum X)
  have hCantor : #(ULift.{u} (ℕ → Bool)) = 𝔠 := by
    rw [Cardinal.mk_uLift, Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat]
    simp [Cardinal.two_power_aleph0]
  have hprod_le : #(ULift.{u} (ℕ → Bool) × UC) ≤ #Γ := by
    rw [Cardinal.mk_ord_toType 𝔠, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, hCantor]
    calc
      𝔠 * #UC ≤ 𝔠 * 𝔠 := mul_le_mul_right hUC_le 𝔠
      _ = 𝔠 := Cardinal.continuum_mul_self
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp hprod_le
  let _ : Nonempty (ULift.{u} (ℕ → Bool) × UC) := ⟨⟨ULift.up (fun _ ↦ false), hne.some⟩⟩
  let g := Function.invFun f
  have hg : Function.Surjective g := Function.invFun_surjective f.injective
  refine ⟨fun γ ↦ ((g γ).1.down, (g γ).2), fun ⟨ω, F⟩ ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := hg ⟨ULift.up ω, F⟩
  exact ⟨γ, by dsimp only; rw [hγ]⟩

private lemma bernsteinPartitionStep_exists {X : Type u} [TopologicalSpace X] [PolishSpace X]
    (φ : Cardinal.continuum.{u}.ord.ToType →
      (ℕ → Bool) × {F : Set X // IsClosed F ∧ ¬ F.Countable})
    (γ : Cardinal.continuum.{u}.ord.ToType)
    (prev : ∀ δ : Cardinal.continuum.{u}.ord.ToType, δ < γ → X) :
    ∃ x, x ∈ (φ γ).2.val \
        range (fun δ : {δ : Cardinal.continuum.{u}.ord.ToType // δ < γ} ↦
          prev δ.val δ.property) := by
  let F : Set X := (φ γ).2.val
  have hF : #F = 𝔠 :=
      card_eq_continuum_of_isClosed_not_countable (φ γ).2.property.1 (φ γ).2.property.2
  let ι := {δ : Cardinal.continuum.{u}.ord.ToType // δ < γ}
  have hι : #ι < 𝔠 :=
    (Cardinal.mk_Iio_lt γ (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])).trans_eq
      (Cardinal.mk_ord_toType _)
  let U : Set X := range (fun δ : ι ↦ prev δ.val δ.property)
  have hU : #U < 𝔠 := Cardinal.mk_range_le.trans_lt hι
  by_contra hnone
  have hsub : F ⊆ U := fun x hxF ↦ by_contra fun hxU ↦ hnone ⟨x, hxF, hxU⟩
  have hle : #F ≤ #U := Cardinal.mk_le_mk_of_subset hsub
  exact hle.not_gt (hF ▸ hU)

/-- **Sierpiński–Lusin theorem**: in any Polish space `X`, there exist `2 ^ ℵ₀` (indexed by Cantor
space `ℕ → Bool`) pairwise disjoint Bernstein subsets of `X`. -/
theorem exists_continuum_pairwiseDisjoint_isBernsteinSet (X : Type u) [TopologicalSpace X]
    [PolishSpace X] :
    ∃ B : (ℕ → Bool) → Set X, Pairwise (Disjoint on B) ∧ ∀ ω, IsBernsteinSet (B ω) := by
  by_cases hne : Nonempty {F : Set X // IsClosed F ∧ ¬ F.Countable}
  · obtain ⟨φ, hφ⟩ := exists_surjective_cantor_prod_uncountableClosed hne
    let step : ∀ γ : Cardinal.continuum.{u}.ord.ToType,
        (∀ δ : Cardinal.continuum.{u}.ord.ToType, δ < γ → X) → X :=
      fun γ prev ↦ (bernsteinPartitionStep_exists φ γ prev).choose
    let seq : Cardinal.continuum.{u}.ord.ToType → X := WellFoundedLT.fix step
    have hseq_eq (γ : Cardinal.continuum.{u}.ord.ToType) :
        seq γ = step γ (fun δ _ ↦ seq δ) :=
      WellFoundedLT.fix_eq step γ
    have hseq_mem (γ : Cardinal.continuum.{u}.ord.ToType) : seq γ ∈ (φ γ).2.val := by
      rw [hseq_eq]
      exact (bernsteinPartitionStep_exists φ γ (fun δ _ ↦ seq δ)).choose_spec.1
    have hseq_not_prev (γ : Cardinal.continuum.{u}.ord.ToType) :
        seq γ ∉ range (fun δ : {δ : Cardinal.continuum.{u}.ord.ToType // δ < γ} ↦ seq δ.val) := by
      rw [hseq_eq]
      exact (bernsteinPartitionStep_exists φ γ (fun δ _ ↦ seq δ)).choose_spec.2
    have hseq_inj : Function.Injective seq := by
      intro δ γ h
      rcases lt_trichotomy δ γ with hlt | rfl | hgt
      · exact False.elim (hseq_not_prev γ ⟨⟨δ, hlt⟩, h⟩)
      · rfl
      · exact False.elim (hseq_not_prev δ ⟨⟨γ, hgt⟩, h.symm⟩)
    let B : (ℕ → Bool) → Set X := fun ω ↦ {x | ∃ γ, (φ γ).1 = ω ∧ seq γ = x}
    have hdisj : Pairwise (Disjoint on B) := by
      intro ω₁ ω₂ hne_ω
      refine Set.disjoint_left.mpr fun x ⟨γ₁, h1, hx1⟩ ⟨γ₂, h2, hx2⟩ ↦ ?_
      have hγ : γ₁ = γ₂ := hseq_inj (hx1.trans hx2.symm)
      exact hne_ω (h1.symm.trans (hγ ▸ h2))
    refine ⟨B, hdisj, fun ω F hF hnc ↦ ⟨?_, ?_⟩⟩
    · obtain ⟨γ, hγ⟩ := hφ (ω, ⟨F, hF, hnc⟩)
      have hω : (φ γ).1 = ω := congrArg Prod.fst hγ
      have hFγ : (φ γ).2.val = F := congrArg Subtype.val (congrArg Prod.snd hγ)
      exact ⟨seq γ, hFγ ▸ hseq_mem γ, γ, hω, rfl⟩
    · obtain ⟨ω', hω'⟩ := exists_ne ω
      obtain ⟨γ, hγ⟩ := hφ (ω', ⟨F, hF, hnc⟩)
      have hω : (φ γ).1 = ω' := congrArg Prod.fst hγ
      have hFγ : (φ γ).2.val = F := congrArg Subtype.val (congrArg Prod.snd hγ)
      have hnot : seq γ ∉ B ω :=
        Set.disjoint_left.mp (hdisj hω') ⟨γ, hω, rfl⟩
      exact ⟨seq γ, hFγ ▸ hseq_mem γ, hnot⟩
  · rw [not_nonempty_iff] at hne
    refine ⟨fun _ ↦ ∅, fun _ _ _ ↦ disjoint_empty _, fun _ F hF hnc ↦ ?_⟩
    exact False.elim (hne.false ⟨F, hF, hnc⟩)

/-- In any Polish space `X` and for any `n : ℕ`, there exist `n` pairwise disjoint Bernstein sets
in `X`. -/
theorem exists_fin_pairwiseDisjoint_isBernsteinSet (X : Type u) [TopologicalSpace X] [PolishSpace X]
    (n : ℕ) :
    ∃ B : Fin n → Set X, Pairwise (Disjoint on B) ∧ ∀ i, IsBernsteinSet (B i) := by
  obtain ⟨A, hA_disj, hA_bern⟩ := exists_continuum_pairwiseDisjoint_isBernsteinSet X
  let emb : Fin n → (ℕ → Bool) := fun i k ↦ decide (k = i.val)
  have hemb : Function.Injective emb := by
    intro i j hij
    by_contra hne
    have h := congrFun hij i.val
    simp [emb, Fin.val_eq_val, hne] at h
  exact ⟨fun i ↦ A (emb i), fun i j hij ↦ hA_disj (hemb.ne hij), fun i ↦ hA_bern (emb i)⟩

/-- In any Polish space `X` and for any `n : ℕ`, there exists a partition of `X` into `n + 2`
pairwise disjoint Bernstein sets `B : Fin (n + 2) → Set X`. -/
theorem exists_fin_succ_partition_isBernsteinSet (X : Type u) [TopologicalSpace X] [PolishSpace X]
    (n : ℕ) :
    ∃ B : Fin (n + 2) → Set X,
      Pairwise (Disjoint on B) ∧ (⋃ i, B i) = Set.univ ∧ ∀ i, IsBernsteinSet (B i) := by
  obtain ⟨A, hA_disj, hA_bern⟩ := exists_fin_pairwiseDisjoint_isBernsteinSet X (n + 2)
  let B : Fin (n + 2) → Set X :=
    Fin.snoc (fun i : Fin (n + 1) ↦ A i.castSucc) (⋃ i : Fin (n + 1), A i.castSucc)ᶜ
  have hB_last : B (Fin.last (n + 1)) = (⋃ i : Fin (n + 1), A i.castSucc)ᶜ :=
    Fin.snoc_last _ _
  have hB_cast (i : Fin (n + 1)) : B i.castSucc = A i.castSucc :=
    Fin.snoc_castSucc _ _ i
  have hA_last_sub : A (Fin.last (n + 1)) ⊆ B (Fin.last (n + 1)) := by
    rw [hB_last, subset_compl_iff_disjoint_left]
    refine disjoint_iUnion_left.mpr fun i ↦ hA_disj ?_
    exact Fin.ne_of_lt (Fin.castSucc_lt_last i)
  refine ⟨B, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp only [Function.onFun]
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
      · rw [hB_cast, hB_cast]
        exact hA_disj hij
      · rw [hB_cast, hB_last]
        exact disjoint_compl_right.mono_left (subset_iUnion (fun k : Fin (n + 1) ↦ A k.castSucc) i')
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
      · rw [hB_last, hB_cast]
        exact disjoint_compl_left.mono_right (subset_iUnion (fun k : Fin (n + 1) ↦ A k.castSucc) j')
      · exact False.elim (hij rfl)
  · rw [eq_univ_iff_forall]
    intro x
    by_cases hx : ∃ i : Fin (n + 1), x ∈ A i.castSucc
    · obtain ⟨i, hi⟩ := hx
      exact mem_iUnion.mpr ⟨i.castSucc, (hB_cast i).symm ▸ hi⟩
    · push Not at hx
      refine mem_iUnion.mpr ⟨Fin.last (n + 1), hB_last.symm ▸ ?_⟩
      simpa [mem_iUnion] using hx
  · intro i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
    · rw [hB_cast]
      exact hA_bern i'.castSucc
    · intro F hF hnc
      refine ⟨?_, ?_⟩
      · obtain ⟨x, hxF, hxA⟩ := (hA_bern (Fin.last (n + 1))).inter_nonempty hF hnc
        exact ⟨x, hxF, hA_last_sub hxA⟩
      · obtain ⟨x, hxF, hxA0⟩ := (hA_bern 0).inter_nonempty hF hnc
        have hdisj0 : Disjoint (B 0) (B (Fin.last (n + 1))) := by
          rw [show (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc from rfl, hB_cast, hB_last]
          exact disjoint_compl_right.mono_left
            (subset_iUnion (fun k : Fin (n + 1) ↦ A k.castSucc) 0)
        exact ⟨x, hxF, Set.disjoint_left.mp hdisj0 hxA0⟩

/-- **Sierpiński–Lusin theorem on `ℝ`**: there exist `2 ^ ℵ₀` pairwise disjoint Bernstein subsets
of `ℝ`. -/
theorem exists_continuum_pairwiseDisjoint_isBernsteinSet_real :
    ∃ B : (ℕ → Bool) → Set ℝ, Pairwise (Disjoint on B) ∧ ∀ ω, IsBernsteinSet (B ω) :=
  exists_continuum_pairwiseDisjoint_isBernsteinSet ℝ

/-- For every `n : ℕ`, there exists a partition of `ℝ` into `n + 2` pairwise disjoint Bernstein
sets. -/
theorem exists_fin_succ_partition_isBernsteinSet_real (n : ℕ) :
    ∃ B : Fin (n + 2) → Set ℝ,
      Pairwise (Disjoint on B) ∧ (⋃ i, B i) = Set.univ ∧ ∀ i, IsBernsteinSet (B i) :=
  exists_fin_succ_partition_isBernsteinSet ℝ n

end SierpinskiLusin

section KuratowskiCategory

open scoped Filter

universe u

private lemma perfectSpace_of_isOpen {X : Type u} [TopologicalSpace X] [PerfectSpace X]
    {U : Set X} (hU : IsOpen U) : PerfectSpace U := by
  refine ⟨preperfect_iff_nhds.mpr fun x _ W hW ↦ ?_⟩
  rcases mem_nhds_iff.mp hW with ⟨V, hVW, hVo, hxV⟩
  rcases isOpen_induced_iff.mp hVo with ⟨V', hV'o, rfl⟩
  have hacc : AccPt x.val (𝓟 U) := hU.preperfect x.val x.property
  rw [accPt_iff_nhds] at hacc
  obtain ⟨y, ⟨hyV', hyU⟩, hyx⟩ := hacc (V' ∩ U) ((hV'o.inter hU).mem_nhds ⟨hxV, x.property⟩)
  refine ⟨⟨y, hyU⟩, ⟨hVW hyV'.1, trivial⟩, fun h ↦ hyx (congrArg Subtype.val h)⟩

/-- **Kuratowski's category theorem for Bernstein sets**: in any perfect completely metrizable
space `X`, the intersection of any Bernstein set `B` with any nonempty open set `U` is nonmeager in
`X`. -/
theorem IsBernsteinSet.not_isMeagre_inter_isOpen {X : Type u} [TopologicalSpace X]
    [IsCompletelyMetrizableSpace X] [PerfectSpace X] {B U : Set X} (hB : IsBernsteinSet B)
    (hU : IsOpen U) (hne : U.Nonempty) : ¬ IsMeagre (B ∩ U) := by
  intro hmeagre
  let _ : IsCompletelyMetrizableSpace U := hU.isCompletelyMetrizableSpace
  let _ : PerfectSpace U := perfectSpace_of_isOpen hU
  let _ : Nonempty U := hne.to_subtype
  have hmeagreU : IsMeagre ((Subtype.val : U → X) ⁻¹' (B ∩ U)) :=
    IsMeagre.preimage_of_isOpenMap continuous_subtypeVal hU.isOpenMap_subtypeVal hmeagre
  let R : ℕ → Set (Fin 1 → U) :=
    fun _ ↦ Function.eval (0 : Fin 1) ⁻¹' ((Subtype.val : U → X) ⁻¹' (B ∩ U))
  have hR_meagre : ∀ n, IsMeagre (R n) := fun _ ↦
    IsMeagre.preimage_of_isOpenMap (continuous_apply (0 : Fin 1)) (isOpenMap_eval (0 : Fin 1))
      hmeagreU
  obtain ⟨f, hf_cont, hf_inj, hf_avoid⟩ := TauCeti.mycielski (fun _ ↦ 1) R hR_meagre
  let g : (ℕ → Bool) → X := fun ω ↦ (f ω).val
  have hg_cont : Continuous g := continuous_subtypeVal.comp hf_cont
  have hg_inj : Injective g := fun ω₁ ω₂ h ↦ hf_inj (Subtype.ext h)
  have hK_compact : IsCompact (range g) := isCompact_range hg_cont
  have hK_closed : IsClosed (range g) := hK_compact.isClosed
  have hK_nc : ¬ (range g).Countable := by
    intro hcnt
    have : Countable (range g) := hcnt.to_subtype
    let q : (ℕ → Bool) → range g := fun ω ↦ ⟨g ω, ω, rfl⟩
    have hq : Injective q := fun _ _ h ↦ hg_inj (congrArg (Subtype.val : range g → X) h)
    have hcnt_cantor : Countable (ℕ → Bool) := hq.countable
    have hle : #(ℕ → Bool) ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr hcnt_cantor
    simp only [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.lift_ofNat,
      Cardinal.lift_aleph0, Cardinal.two_power_aleph0] at hle
    exact hle.not_gt Cardinal.aleph0_lt_continuum
  obtain ⟨x, ⟨ω, rfl⟩, hxB⟩ := hB.inter_nonempty hK_closed hK_nc
  exact hf_avoid 0 (fun _ ↦ ω) (fun _ _ _ ↦ Subsingleton.elim _ _) ⟨hxB, (f ω).property⟩

/-- In any nonempty perfect completely metrizable space `X`, every Bernstein set is nonmeager. -/
theorem IsBernsteinSet.not_isMeagre_of_isCompletelyMetrizableSpace {X : Type u} [TopologicalSpace X]
    [IsCompletelyMetrizableSpace X] [PerfectSpace X] [Nonempty X] {B : Set X}
    (hB : IsBernsteinSet B) : ¬ IsMeagre B := by
  simpa using hB.not_isMeagre_inter_isOpen isOpen_univ Set.univ_nonempty

/-- For any Bernstein set `B ⊆ X` in a perfect completely metrizable space `X` and any subset
`S ⊆ X` with nonempty interior, `B ∩ S` is nonmeager in `X`. -/
theorem IsBernsteinSet.not_isMeagre_inter_of_nonempty_interior {X : Type u} [TopologicalSpace X]
    [IsCompletelyMetrizableSpace X] [PerfectSpace X] {B S : Set X} (hB : IsBernsteinSet B)
    (hint : (interior S).Nonempty) : ¬ IsMeagre (B ∩ S) :=
  fun hm ↦ hB.not_isMeagre_inter_isOpen isOpen_interior hint
    (hm.mono (inter_subset_inter_right B interior_subset))

/-- For any Bernstein set `B ⊆ ℝ` and any `a < b`, the intersection `B ∩ Set.Ioo a b` is
nonmeager in `ℝ`. -/
theorem IsBernsteinSet.not_isMeagre_inter_Ioo {B : Set ℝ} (hB : IsBernsteinSet B) {a b : ℝ}
    (hab : a < b) : ¬ IsMeagre (B ∩ Set.Ioo a b) :=
  hB.not_isMeagre_inter_isOpen isOpen_Ioo (Set.nonempty_Ioo.mpr hab)

/-- For any Bernstein set `B ⊆ ℝ` and any `a < b`, the intersection `B ∩ Set.Icc a b` is
nonmeager in `ℝ`. -/
theorem IsBernsteinSet.not_isMeagre_inter_Icc {B : Set ℝ} (hB : IsBernsteinSet B) {a b : ℝ}
    (hab : a < b) : ¬ IsMeagre (B ∩ Set.Icc a b) :=
  fun hm ↦ hB.not_isMeagre_inter_Ioo hab
    (hm.mono (inter_subset_inter_right B Set.Ioo_subset_Icc_self))

/-- For any Bernstein set `B ⊆ ℝ` and any `a < b`, the intersection `B ∩ Set.Ico a b` is
nonmeager in `ℝ`. -/
theorem IsBernsteinSet.not_isMeagre_inter_Ico {B : Set ℝ} (hB : IsBernsteinSet B) {a b : ℝ}
    (hab : a < b) : ¬ IsMeagre (B ∩ Set.Ico a b) :=
  fun hm ↦ hB.not_isMeagre_inter_Ioo hab
    (hm.mono (inter_subset_inter_right B Set.Ioo_subset_Ico_self))

/-- For any Bernstein set `B ⊆ ℝ` and any `a < b`, the intersection `B ∩ Set.Ioc a b` is
nonmeager in `ℝ`. -/
theorem IsBernsteinSet.not_isMeagre_inter_Ioc {B : Set ℝ} (hB : IsBernsteinSet B) {a b : ℝ}
    (hab : a < b) : ¬ IsMeagre (B ∩ Set.Ioc a b) :=
  fun hm ↦ hB.not_isMeagre_inter_Ioo hab
    (hm.mono (inter_subset_inter_right B Set.Ioo_subset_Ioc_self))

end KuratowskiCategory

section Witnesses

/-- Taking `n + 1` arbitrary disjoint Bernstein sets without reserving an extra disjoint Bernstein
set need not leave a Bernstein complement: for `n = 1`, `B₁ = bernsteinSetReal` and
`B₂ = bernsteinSetRealᶜ` are disjoint Bernstein sets whose complement in `ℝ` is empty and not a
Bernstein set. -/
theorem exists_two_disjoint_isBernsteinSet_sdiff_not_isBernsteinSet :
    ∃ B₁ B₂ : Set ℝ, IsBernsteinSet B₁ ∧ IsBernsteinSet B₂ ∧ Disjoint B₁ B₂ ∧
      ¬ IsBernsteinSet (Set.univ \ (B₁ ∪ B₂)) := by
  refine ⟨bernsteinSetReal, bernsteinSetRealᶜ, isBernsteinSet_bernsteinSetReal,
    isBernsteinSet_compl_bernsteinSetReal, disjoint_compl_right, ?_⟩
  rw [Set.union_compl_self, Set.sdiff_self]
  exact not_isBernsteinSet_empty_real

/-- Being nonmeager in every nonempty open interval is not sufficient to be a Bernstein set:
`Set.univ : Set ℝ` meets every nonempty open interval `(a, b)` in a nonmeager set, yet is not a
Bernstein set. -/
theorem exists_not_isMeagre_inter_Ioo_not_isBernsteinSet :
    ∃ S : Set ℝ, (∀ a b : ℝ, a < b → ¬ IsMeagre (S ∩ Set.Ioo a b)) ∧ ¬ IsBernsteinSet S := by
  refine ⟨Set.univ, fun a b hab hm ↦ ?_, not_isBernsteinSet_univ_real⟩
  rw [Set.univ_inter] at hm
  exact not_isMeagre_of_isOpen isOpen_Ioo (Set.nonempty_Ioo.mpr hab) hm

end Witnesses

end Descriptive
