module

public import Mathlib.Topology.Category.TopCat.Limits.Basic
public import TauCeti.Topology.CWComplex.Classical.CWType
public import TauCeti.Topology.Homotopy.Extension.Basic

import PaperLib.Topology.CWComplex.MappingTelescope
import all PaperLib.AlgebraicTopology.Homotopy.MappingTelescope
import Mathlib.CategoryTheory.Functor.OfSequence
import TauCeti.Topology.CWComplex.Classical.CellularApproximation
import TauCeti.Topology.CWComplex.Classical.Map
import TauCeti.Topology.CWComplex.Comparison
import TauCeti.Topology.Homotopy.Extension.NDRPair
import TauCeti.Topology.Homotopy.Extension.Tower

/-!
# CW Type of Sequential Colimits of Cofibration Towers

Any sequential colimit in `TopCat.{u}` of spaces having `TauCeti.CWType`, bonded along closed
embeddings with the homotopy extension property (closed cofibrations), again has `TauCeti.CWType`.

## Proof strategy

1. Replace each stage `F.obj k` by a homotopy-equivalent classical CW complex `W k` on `Set.univ`
   via `TauCeti.cwComplexUniv`, and replace the bonding maps by cellular maps
   `g k : C(W k, W (k + 1))` using `TauCeti.exists_isCellular_homotopic`.
2. Extend `(g k)` by identities on negative indices `ℤ` to obtain a double mapping telescope
   `DoubleMappingTelescope gZ`, which carries a classical CW structure by
   `Topology.CWComplex.cwType_doubleMappingTelescope`. Its tail
   `Y_tail := DoubleMappingTelescope.tail gZ (-1)` has `CWType` via
   `DoubleMappingTelescope.nonempty_tailHomotopyEquiv`.
3. Exhaust `Y_tail` by the sublevel stages `A k := { z | doubleTelescopeHeight gZ z.1 ≤ k }`.
   Show `Monotone A`, `⋃ k, A k = Set.univ`, `Topology.IsCoherentWith (Set.range A)`, and that
   each inclusion `A k ↪ A (k + 1)` has the homotopy extension property via
   `TauCeti.NDRPair.ofHomotopyRel`.
4. Build strictly commuting stage maps `Φ k : C(A k, F.obj k)`, show each `Φ k` is a homotopy
   equivalence using a forward slide deformation of `A k` onto the top slice `W k`, and apply
   `TauCeti.cofibrationTowerHomotopyEquiv` against `TauCeti.TopCat.isColimitOfIsCoherentWith`.

## Main results

- `PaperLib.Topology.CWComplex.cwType_of_isColimit_cofibrationTower`: sequential colimits of
  closed cofibration towers of `CWType` spaces again have `CWType`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.F and Appendix.
* T. tom Dieck, *Algebraic Topology*, European Mathematical Society, 2008.
* Ahmad Reza Haj Saeedi Sadegh, Jody Trout, *Fredholm $Δ$-Filtrations of Fredholm Groups*,
  arXiv:2608.15823 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Metric Set Topology _root_.Topology.CWComplex
  Topology.RelCWComplex TauCeti unitInterval
open scoped ContinuousMap

namespace PaperLib.Topology.CWComplex

universe u

section ZStage

private abbrev zStage (W : ℕ → Type u) : ℤ → Type u
  | Int.ofNat n => W n
  | Int.negSucc _ => W 0

@[instance_reducible]
private def instTopologicalSpaceZStage (W : ℕ → Type u) [∀ n, TopologicalSpace (W n)] :
    ∀ k : ℤ, TopologicalSpace (zStage W k)
  | Int.ofNat n => (inferInstance : TopologicalSpace (W n))
  | Int.negSucc _ => (inferInstance : TopologicalSpace (W 0))

attribute [local instance] instTopologicalSpaceZStage

private theorem instT2SpaceZStage (W : ℕ → Type u) [∀ n, TopologicalSpace (W n)]
    [∀ n, T2Space (W n)] : ∀ k : ℤ, T2Space (zStage W k)
  | Int.ofNat n => (inferInstance : T2Space (W n))
  | Int.negSucc _ => (inferInstance : T2Space (W 0))

attribute [local instance] instT2SpaceZStage

@[instance_reducible]
private def instCWComplexZStage (W : ℕ → Type u) [∀ n, TopologicalSpace (W n)]
    [∀ n, CWComplex (univ : Set (W n))] : ∀ k : ℤ, CWComplex (univ : Set (zStage W k))
  | Int.ofNat n => (inferInstance : CWComplex (univ : Set (W n)))
  | Int.negSucc _ => (inferInstance : CWComplex (univ : Set (W 0)))

attribute [local instance] instCWComplexZStage

private def zMap (W : ℕ → Type u) [∀ n, TopologicalSpace (W n)]
    (g : ∀ n : ℕ, C(W n, W (n + 1))) : ∀ k : ℤ, C(zStage W k, zStage W (k + 1))
  | Int.ofNat n => g n
  | Int.negSucc 0 => ContinuousMap.id (W 0)
  | Int.negSucc (_ + 1) => ContinuousMap.id (W 0)

private lemma isCellular_zMap (W : ℕ → Type u) [∀ n, TopologicalSpace (W n)]
    [∀ n, T2Space (W n)] [∀ n, CWComplex (univ : Set (W n))]
    (g : ∀ n : ℕ, C(W n, W (n + 1)))
    (hg : ∀ n : ℕ, IsCellular (univ : Set (W n)) (univ : Set (W (n + 1)))
      (TopCat.ofHom ((g n).restrictPreimage univ))) :
    ∀ k : ℤ, IsCellular (univ : Set (zStage W k)) (univ : Set (zStage W (k + 1)))
      (TopCat.ofHom ((zMap W g k).restrictPreimage univ))
  | Int.ofNat n => hg n
  | Int.negSucc 0 => isCellular_univ_iff.mpr fun _ _ hx ↦ hx
  | Int.negSucc (_ + 1) => isCellular_univ_iff.mpr fun _ _ hx ↦ hx

end ZStage

section TelescopeStage

variable {X : ℤ → Type u} [∀ k, TopologicalSpace (X k)]

private lemma mem_tail_neg_one_iff_nonneg_height (f : ∀ k : ℤ, C(X k, X (k + 1)))
    (z : DoubleMappingTelescope f) :
    z ∈ DoubleMappingTelescope.tail f (-1) ↔ 0 ≤ doubleTelescopeHeight f z := by
  rw [DoubleMappingTelescope.mem_tail_iff]
  constructor
  · rintro ⟨i, hi, x, t, rfl⟩
    rw [doubleTelescopeHeight_mk]
    have hi0 : (0 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ i)
    linarith [t.property.1]
  · intro hz
    obtain ⟨⟨i, x, t⟩, rfl⟩ := DoubleMappingTelescope.mk_surjective f z
    rw [doubleTelescopeHeight_mk] at hz
    have hi : (-1 : ℤ) ≤ i := by
      have : (-1 : ℝ) ≤ (i : ℝ) := by linarith [t.property.2]
      exact_mod_cast this
    rcases lt_or_eq_of_le hi with hi_gt | rfl
    · exact ⟨i, hi_gt, x, t, rfl⟩
    · have ht1 : t = 1 := by
        apply Subtype.ext
        rw [Icc.coe_one]
        rw [show ((-1 : ℤ) : ℝ) = -1 by norm_num] at hz
        exact le_antisymm t.property.2 (by linarith)
      subst ht1
      exact ⟨0, by omega, f (-1) x, 0, DoubleMappingTelescope.mk_glue f (-1) x⟩

private def telescopeStage (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℕ) :
    Set (DoubleMappingTelescope.tail f (-1)) :=
  {z | doubleTelescopeHeight f z.val ≤ (k : ℝ)}

private lemma mem_telescopeStage_iff (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℕ)
    (z : DoubleMappingTelescope.tail f (-1)) :
    z ∈ telescopeStage f k ↔ doubleTelescopeHeight f z.val ≤ (k : ℝ) :=
  Iff.rfl

private lemma monotone_telescopeStage (f : ∀ k : ℤ, C(X k, X (k + 1))) :
    Monotone (telescopeStage f) := fun _ _ hij z hz ↦ by
  rw [mem_telescopeStage_iff] at hz ⊢
  exact le_trans hz (Nat.cast_le.mpr hij)

private lemma iUnion_telescopeStage (f : ∀ k : ℤ, C(X k, X (k + 1))) :
    ⋃ k : ℕ, telescopeStage f k = univ := by
  refine eq_univ_of_forall fun z ↦ mem_iUnion.mpr ?_
  obtain ⟨k, hk⟩ := exists_nat_ge (doubleTelescopeHeight f z.val)
  exact ⟨k, hk⟩

private lemma isCoherentWith_telescopeStage (f : ∀ k : ℤ, C(X k, X (k + 1))) :
    IsCoherentWith (range (telescopeStage f)) := by
  refine IsCoherentWith.mk fun U hU ↦ isOpen_iff_forall_mem_open.mpr fun z hz ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_ge (doubleTelescopeHeight f z.val)
  let V : Set (DoubleMappingTelescope.tail f (-1)) :=
    {w | doubleTelescopeHeight f w.val < (k : ℝ) + 1 / 2}
  have hV_open : IsOpen V :=
    isOpen_Iio.preimage ((doubleTelescopeHeight f).continuous.comp continuous_subtypeVal)
  have hV_sub : V ⊆ telescopeStage f (k + 1) := fun w hw ↦ by
    rw [mem_telescopeStage_iff]
    push_cast
    linarith [show doubleTelescopeHeight f w.val < (k : ℝ) + 1 / 2 from hw]
  have hU_sub : IsOpen (((↑) : telescopeStage f (k + 1) →
      DoubleMappingTelescope.tail f (-1)) ⁻¹' U) :=
    hU _ ⟨k + 1, rfl⟩
  rw [isOpen_induced_iff] at hU_sub
  obtain ⟨W, hW_open, hWU⟩ := hU_sub
  have hWV : W ∩ V = U ∩ V := by
    ext w
    constructor
    · rintro ⟨hwW, hwV⟩
      have hwA : w ∈ telescopeStage f (k + 1) := hV_sub hwV
      have hpre : (⟨w, hwA⟩ : telescopeStage f (k + 1)) ∈ Subtype.val ⁻¹' W := hwW
      rw [hWU] at hpre
      exact ⟨hpre, hwV⟩
    · rintro ⟨hwU, hwV⟩
      have hwA : w ∈ telescopeStage f (k + 1) := hV_sub hwV
      have hpre : (⟨w, hwA⟩ : telescopeStage f (k + 1)) ∈ Subtype.val ⁻¹' U := hwU
      rw [← hWU] at hpre
      exact ⟨hpre, hwV⟩
  refine ⟨U ∩ V, inter_subset_left, ?_, hz, ?_⟩
  · rw [← hWV]
    exact hW_open.inter hV_open
  · change doubleTelescopeHeight f z.val < (k : ℝ) + 1 / 2
    linarith

end TelescopeStage

section StageCofibration

variable {X : ℤ → Type u} [∀ k, TopologicalSpace (X k)]

private def lowerOpenBand (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℕ) :
    Set (DoubleMappingTelescope f) :=
  {z | doubleTelescopeHeight f z < (k : ℝ) + 1}

private lemma isOpen_lowerOpenBand (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℕ) :
    IsOpen (lowerOpenBand f k) :=
  isOpen_Iio.preimage (doubleTelescopeHeight f).continuous

private lemma int_le_of_mem_preimage_lowerOpenBand (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℕ)
    {p : DoubleTelescopePre X} (hp : p ∈ DoubleMappingTelescope.mk f ⁻¹' lowerOpenBand f k) :
    p.1 ≤ (k : ℤ) := by
  change doubleTelescopeHeight f (DoubleMappingTelescope.mk f ⟨p.1, p.2⟩) < (k : ℝ) + 1 at hp
  rw [doubleTelescopeHeight_mk] at hp
  have hk : p.1 < (k : ℤ) + 1 := by
      exact_mod_cast (by linarith [p.2.2.property.1] : (p.1 : ℝ) < k + 1)
  omega

private def scaleDownInterval (s t : I) : I :=
  ⟨(1 - (s : ℝ)) * (t : ℝ),
    mul_nonneg (sub_nonneg.mpr s.property.2) t.property.1,
    by nlinarith [s.property.1, s.property.2, t.property.1, t.property.2]⟩

private lemma continuous_scaleDownInterval :
    Continuous (fun st : I × I ↦ scaleDownInterval st.1 st.2) :=
  ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul
    (continuous_subtypeVal.comp continuous_snd)).subtype_mk _

private def preStageRetractCurried (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℕ)
    (p : DoubleMappingTelescope.mk f ⁻¹' lowerOpenBand f k) :
    C(I, DoubleMappingTelescope f) :=
  if hlt : p.val.1 < (k : ℤ) then
    ContinuousMap.const I (DoubleMappingTelescope.mk f p.val)
  else if heq : p.val.1 = (k : ℤ) then
    ⟨fun s ↦ DoubleMappingTelescope.mk f
      ⟨(k : ℤ), (heq ▸ p.val.2.1, scaleDownInterval s p.val.2.2)⟩,
      (DoubleMappingTelescope.mk f).continuous.comp (continuous_sigmaMk.comp
        (continuous_const.prodMk (continuous_scaleDownInterval.comp
          (continuous_id.prodMk continuous_const))))⟩
  else
    False.elim ((lt_or_eq_of_le (int_le_of_mem_preimage_lowerOpenBand f k p.property)).elim hlt heq)

private lemma preStageRetractCurried_lt (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℕ)
    {i : ℤ} (hi : i < (k : ℤ)) (q : X i × I)
    (hq : ⟨i, q⟩ ∈ DoubleMappingTelescope.mk f ⁻¹' lowerOpenBand f k) (s : I) :
    preStageRetractCurried f k ⟨⟨i, q⟩, hq⟩ s = DoubleMappingTelescope.mk f ⟨i, q⟩ := by
  simp [preStageRetractCurried, hi]

private lemma preStageRetractCurried_eq (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℕ)
    (q : X (k : ℤ) × I)
    (hq : ⟨(k : ℤ), q⟩ ∈ DoubleMappingTelescope.mk f ⁻¹' lowerOpenBand f k) (s : I) :
    preStageRetractCurried f k ⟨⟨(k : ℤ), q⟩, hq⟩ s =
      DoubleMappingTelescope.mk f ⟨(k : ℤ), (q.1, scaleDownInterval s q.2)⟩ := by
  simp [preStageRetractCurried]

private lemma preStageRetractCurried_eq_of_eq (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℕ)
    {i : ℤ} (hi : i = (k : ℤ)) (q : X i × I)
    (hq : ⟨i, q⟩ ∈ DoubleMappingTelescope.mk f ⁻¹' lowerOpenBand f k) (s : I) :
    preStageRetractCurried f k ⟨⟨i, q⟩, hq⟩ s =
      DoubleMappingTelescope.mk f ⟨i, (q.1, scaleDownInterval s q.2)⟩ := by
  subst hi
  exact preStageRetractCurried_eq f k q hq s

private lemma continuous_preStageRetractCurried (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℕ) :
    Continuous (preStageRetractCurried f k) := by
  have hOpenPre : IsOpen (DoubleMappingTelescope.mk f ⁻¹' lowerOpenBand f k) :=
    (isOpen_lowerOpenBand f k).preimage (DoubleMappingTelescope.mk f).continuous
  refine continuous_def.mpr fun V hV ↦ ?_
  rw [← Subtype.coe_injective.preimage_image (preStageRetractCurried f k ⁻¹' V)]
  refine (isOpen_sigma_iff.mpr fun m ↦ ?_).preimage continuous_subtypeVal
  by_cases hm : m < (k : ℤ)
  · let F : X m × I → C(I, DoubleMappingTelescope f) :=
      fun q ↦ ContinuousMap.const I (DoubleMappingTelescope.mk f ⟨m, q⟩)
    have hF : Continuous F :=
      ContinuousMap.continuous_const'.comp ((DoubleMappingTelescope.mk f).continuous.comp
        continuous_sigmaMk)
    have heq : Sigma.mk m ⁻¹' (Subtype.val '' (preStageRetractCurried f k ⁻¹' V)) =
        (Sigma.mk m ⁻¹' (DoubleMappingTelescope.mk f ⁻¹' lowerOpenBand f k)) ∩ F ⁻¹' V := by
      ext q
      refine ⟨?_, fun ⟨hq, hqV⟩ ↦ ⟨⟨⟨m, q⟩, hq⟩, ?_, rfl⟩⟩
      · rintro ⟨⟨p, hp⟩, hpV, hpq⟩
        cases hpq
        refine ⟨hp, ?_⟩
        have hpt : preStageRetractCurried f k ⟨⟨m, q⟩, hp⟩ = F q := by
          ext s
          exact preStageRetractCurried_lt f k hm q hp s
        exact show F q ∈ V from hpt ▸ hpV
      · have hpt : preStageRetractCurried f k ⟨⟨m, q⟩, hq⟩ = F q := by
          ext s
          exact preStageRetractCurried_lt f k hm q hq s
        exact show preStageRetractCurried f k ⟨⟨m, q⟩, hq⟩ ∈ V from hpt.symm ▸ hqV
    rw [heq]
    exact (hOpenPre.preimage continuous_sigmaMk).inter (hV.preimage hF)
  · by_cases hmeq : m = (k : ℤ)
    · subst hmeq
      let G : X (k : ℤ) × I → C(I, DoubleMappingTelescope f) := fun q ↦
        ⟨fun s ↦ DoubleMappingTelescope.mk f ⟨(k : ℤ), (q.1, scaleDownInterval s q.2)⟩,
          (DoubleMappingTelescope.mk f).continuous.comp (continuous_sigmaMk.comp
            (continuous_const.prodMk (continuous_scaleDownInterval.comp
              (continuous_id.prodMk continuous_const))))⟩
      have hG : Continuous G := by
        refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
        exact (DoubleMappingTelescope.mk f).continuous.comp (continuous_sigmaMk.comp
          ((continuous_fst.comp continuous_fst).prodMk
            (continuous_scaleDownInterval.comp
              (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))))
      have heq : Sigma.mk (k : ℤ) ⁻¹' (Subtype.val '' (preStageRetractCurried f k ⁻¹' V)) =
          (Sigma.mk (k : ℤ) ⁻¹' (DoubleMappingTelescope.mk f ⁻¹' lowerOpenBand f k)) ∩
            G ⁻¹' V := by
        ext q
        refine ⟨?_, fun ⟨hq, hqV⟩ ↦ ⟨⟨⟨(k : ℤ), q⟩, hq⟩, ?_, rfl⟩⟩
        · rintro ⟨⟨p, hp⟩, hpV, hpq⟩
          cases hpq
          refine ⟨hp, ?_⟩
          have hpt : preStageRetractCurried f k ⟨⟨(k : ℤ), q⟩, hp⟩ = G q := by
            ext s
            exact preStageRetractCurried_eq f k q hp s
          exact show G q ∈ V from hpt ▸ hpV
        · have hpt : preStageRetractCurried f k ⟨⟨(k : ℤ), q⟩, hq⟩ = G q := by
            ext s
            exact preStageRetractCurried_eq f k q hq s
          exact show preStageRetractCurried f k ⟨⟨(k : ℤ), q⟩, hq⟩ ∈ V from hpt.symm ▸ hqV
      rw [heq]
      exact (hOpenPre.preimage continuous_sigmaMk).inter (hV.preimage hG)
    · have heq : Sigma.mk m ⁻¹' (Subtype.val '' (preStageRetractCurried f k ⁻¹' V)) = ∅ := by
        ext q
        exact ⟨fun ⟨⟨p, hp⟩, _, hpq⟩ ↦ by
          cases hpq
          exact (lt_or_eq_of_le (int_le_of_mem_preimage_lowerOpenBand f k hp)).elim hm hmeq,
          False.elim⟩
      rw [heq]
      exact isOpen_empty

private lemma preStageRetractCurried_respects_rel (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℕ)
    {a b : DoubleTelescopePre X} (hab : (DoubleTelescopeSetoid f).r a b)
    (ha : a ∈ DoubleMappingTelescope.mk f ⁻¹' lowerOpenBand f k)
    (hb : b ∈ DoubleMappingTelescope.mk f ⁻¹' lowerOpenBand f k) :
    preStageRetractCurried f k ⟨a, ha⟩ = preStageRetractCurried f k ⟨b, hb⟩ := by
  induction hab with
  | rel _ _ h =>
    rcases h with ⟨i, x, rfl, rfl⟩
    have hi : i < (k : ℤ) := by
      change doubleTelescopeHeight f (DoubleMappingTelescope.mk f ⟨i, (x, 1)⟩) < (k : ℝ) + 1 at ha
      rw [doubleTelescopeHeight_mk, Icc.coe_one] at ha
      exact_mod_cast (by linarith : (i : ℝ) < k)
    ext s
    rw [preStageRetractCurried_lt f k hi (x, 1) ha s]
    rcases lt_or_eq_of_le (by omega : i + 1 ≤ (k : ℤ)) with hi1 | hi1
    · rw [preStageRetractCurried_lt f k hi1 (f i x, 0) hb s]
      exact DoubleMappingTelescope.mk_glue f i x
    · have hzero : scaleDownInterval s 0 = 0 := Subtype.ext (by simp [scaleDownInterval])
      rw [preStageRetractCurried_eq_of_eq f k hi1 (f i x, 0) hb s, hzero]
      exact DoubleMappingTelescope.mk_glue f i x
  | refl _ => rfl
  | symm _ _ _ ih => exact (ih hb ha).symm
  | trans a' b' _ hab' _ ih1 ih2 =>
    have hb' : b' ∈ DoubleMappingTelescope.mk f ⁻¹' lowerOpenBand f k := by
      change doubleTelescopeHeight f (DoubleMappingTelescope.mk f b') < (k : ℝ) + 1
      have hmk : DoubleMappingTelescope.mk f a' = DoubleMappingTelescope.mk f b' :=
        Quotient.sound hab'
      rw [← hmk]
      exact ha
    exact (ih1 ha hb').trans (ih2 hb' hb)

private def stageRetractCurried (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℕ) :
    C(lowerOpenBand f k, C(I, DoubleMappingTelescope f)) where
  toFun z := preStageRetractCurried f k ⟨Quotient.out z.val, by
    change DoubleMappingTelescope.mk f (Quotient.out z.val) ∈ lowerOpenBand f k
    have hout : DoubleMappingTelescope.mk f (Quotient.out z.val) = z.val := Quotient.out_eq z.val
    exact hout.symm ▸ z.property⟩
  continuous_toFun :=
    ((DoubleMappingTelescope.isQuotientMap_mk f).restrictPreimage_isOpen
      (isOpen_lowerOpenBand f k)).continuous_iff.mpr
        ((continuous_preStageRetractCurried f k).congr fun p ↦
          (preStageRetractCurried_respects_rel f k
            (Quotient.exact (Quotient.out_eq
                (DoubleMappingTelescope.mk f p.val))) _ p.property).symm)

private def stageRetractHomotopyOnBand (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℕ) :
    C(I × lowerOpenBand f k, DoubleMappingTelescope f) where
  toFun p := stageRetractCurried f k p.2 p.1
  continuous_toFun :=
    continuous_eval.comp (((stageRetractCurried f k).continuous.comp continuous_snd).prodMk
      continuous_fst)

private lemma stageRetractHomotopyOnBand_mk_lt (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℕ)
    {i : ℤ} (hi : i < (k : ℤ)) (x : X i) (t s : I)
    (hz : DoubleMappingTelescope.mk f ⟨i, (x, t)⟩ ∈ lowerOpenBand f k) :
    stageRetractHomotopyOnBand f k (s, ⟨DoubleMappingTelescope.mk f ⟨i, (x, t)⟩, hz⟩) =
      DoubleMappingTelescope.mk f ⟨i, (x, t)⟩ := by
  change (preStageRetractCurried f k ⟨Quotient.out _, _⟩) s = _
  rw [preStageRetractCurried_respects_rel f k
    (Quotient.exact (Quotient.out_eq (DoubleMappingTelescope.mk f ⟨i, (x, t)⟩))) _ hz]
  exact preStageRetractCurried_lt f k hi (x, t) hz s

private lemma stageRetractHomotopyOnBand_mk_eq (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℕ)
    (x : X (k : ℤ)) (t s : I)
    (hz : DoubleMappingTelescope.mk f ⟨(k : ℤ), (x, t)⟩ ∈ lowerOpenBand f k) :
    stageRetractHomotopyOnBand f k (s, ⟨DoubleMappingTelescope.mk f ⟨(k : ℤ), (x, t)⟩, hz⟩) =
      DoubleMappingTelescope.mk f ⟨(k : ℤ), (x, scaleDownInterval s t)⟩ := by
  change (preStageRetractCurried f k ⟨Quotient.out _, _⟩) s = _
  rw [preStageRetractCurried_respects_rel f k
    (Quotient.exact (Quotient.out_eq (DoubleMappingTelescope.mk f ⟨(k : ℤ), (x, t)⟩))) _ hz]
  exact preStageRetractCurried_eq f k (x, t) hz s

private lemma stageRetractHomotopyOnBand_zero (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℕ)
    (z : lowerOpenBand f k) : stageRetractHomotopyOnBand f k (0, z) = z.val := by
  obtain ⟨⟨i, x, t⟩, hmk⟩ := DoubleMappingTelescope.mk_surjective f z.val
  have hz' : DoubleMappingTelescope.mk f ⟨i, (x, t)⟩ ∈ lowerOpenBand f k := by
    simp [hmk]
  have hz_eq : z = ⟨DoubleMappingTelescope.mk f ⟨i, (x, t)⟩, hz'⟩ := Subtype.ext hmk.symm
  rw [hz_eq]
  rcases lt_or_eq_of_le (int_le_of_mem_preimage_lowerOpenBand f k hz') with hi | rfl
  · exact stageRetractHomotopyOnBand_mk_lt f k hi x t 0 hz'
  · rw [stageRetractHomotopyOnBand_mk_eq f k x t 0 hz']
    have h0 : scaleDownInterval 0 t = t := Subtype.ext (by simp [scaleDownInterval])
    rw [h0]

private lemma stageRetractHomotopyOnBand_of_le (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℕ)
    (s : I) (z : lowerOpenBand f k) (hz : doubleTelescopeHeight f z.val ≤ (k : ℝ)) :
    stageRetractHomotopyOnBand f k (s, z) = z.val := by
  obtain ⟨⟨i, x, t⟩, hmk⟩ := DoubleMappingTelescope.mk_surjective f z.val
  have hz' : DoubleMappingTelescope.mk f ⟨i, (x, t)⟩ ∈ lowerOpenBand f k := by
    simp [hmk]
  have hz_eq : z = ⟨DoubleMappingTelescope.mk f ⟨i, (x, t)⟩, hz'⟩ := Subtype.ext hmk.symm
  rw [hz_eq]
  rcases lt_or_eq_of_le (int_le_of_mem_preimage_lowerOpenBand f k hz') with hi | rfl
  · exact stageRetractHomotopyOnBand_mk_lt f k hi x t s hz'
  · have ht0 : t = 0 := by
      have hle : ((k : ℤ) : ℝ) + (t : ℝ) ≤ (k : ℝ) := by
        rw [← doubleTelescopeHeight_mk f (k : ℤ) x t, hmk]
        exact hz
      push_cast at hle
      apply Subtype.ext
      rw [Icc.coe_zero]
      exact le_antisymm (by linarith) t.property.1
    subst ht0
    rw [stageRetractHomotopyOnBand_mk_eq f k x 0 s hz']
    have h0 : scaleDownInterval s 0 = 0 := Subtype.ext (by simp [scaleDownInterval])
    rw [h0]

private lemma doubleTelescopeHeight_stageRetractHomotopyOnBand (f : ∀ k : ℤ, C(X k, X (k + 1)))
    (k : ℕ) (s : I) (z : lowerOpenBand f k) (hz0 : 0 ≤ doubleTelescopeHeight f z.val) :
    0 ≤ doubleTelescopeHeight f (stageRetractHomotopyOnBand f k (s, z)) ∧
      doubleTelescopeHeight f (stageRetractHomotopyOnBand f k (s, z)) ≤
        doubleTelescopeHeight f z.val := by
  obtain ⟨⟨i, x, t⟩, hmk⟩ := DoubleMappingTelescope.mk_surjective f z.val
  have hz' : DoubleMappingTelescope.mk f ⟨i, (x, t)⟩ ∈ lowerOpenBand f k := by
    simp [hmk]
  have hz_eq : z = ⟨DoubleMappingTelescope.mk f ⟨i, (x, t)⟩, hz'⟩ := Subtype.ext hmk.symm
  have hz_h : doubleTelescopeHeight f z.val = (i : ℝ) + (t : ℝ) := by
    rw [← hmk, doubleTelescopeHeight_mk]
  rcases lt_or_eq_of_le (int_le_of_mem_preimage_lowerOpenBand f k hz') with hi | rfl
  · have hfix : stageRetractHomotopyOnBand f k (s, z) = z.val :=
      (congrArg (fun w ↦ stageRetractHomotopyOnBand f k (s, w)) hz_eq).trans
        ((stageRetractHomotopyOnBand_mk_lt f k hi x t s hz').trans hmk)
    rw [hfix]
    exact ⟨hz0, le_rfl⟩
  · have hht : doubleTelescopeHeight f (stageRetractHomotopyOnBand f k (s, z)) =
        ((k : ℤ) : ℝ) + (scaleDownInterval s t : ℝ) := by
      rw [hz_eq, stageRetractHomotopyOnBand_mk_eq f k x t s hz', doubleTelescopeHeight_mk]
    rw [hht, hz_h]
    push_cast
    have hsd_le : (scaleDownInterval s t : ℝ) ≤ (t : ℝ) := by
      change (1 - (s : ℝ)) * (t : ℝ) ≤ (t : ℝ)
      nlinarith [s.property.1, t.property.1]
    exact ⟨by linarith [(scaleDownInterval s t).property.1, show (0 : ℝ) ≤
        (k : ℝ) from Nat.cast_nonneg k],
      by linarith⟩

private lemma doubleTelescopeHeight_stageRetractHomotopyOnBand_one (f : ∀ k : ℤ, C(X k, X (k + 1)))
    (k : ℕ) (z : lowerOpenBand f k) :
    doubleTelescopeHeight f (stageRetractHomotopyOnBand f k (1, z)) ≤ (k : ℝ) := by
  obtain ⟨⟨i, x, t⟩, hmk⟩ := DoubleMappingTelescope.mk_surjective f z.val
  have hz' : DoubleMappingTelescope.mk f ⟨i, (x, t)⟩ ∈ lowerOpenBand f k := by
    simp [hmk]
  have hz_eq : z = ⟨DoubleMappingTelescope.mk f ⟨i, (x, t)⟩, hz'⟩ := Subtype.ext hmk.symm
  have hi_le : i ≤ (k : ℤ) := int_le_of_mem_preimage_lowerOpenBand f k hz'
  rw [hz_eq]
  rcases lt_or_eq_of_le hi_le with hi | rfl
  · rw [stageRetractHomotopyOnBand_mk_lt f k hi x t 1 hz', doubleTelescopeHeight_mk]
    have hi' : (i : ℝ) ≤ (k : ℝ) - 1 := by exact_mod_cast (by omega : i ≤ (k : ℤ) - 1)
    linarith [t.property.2]
  · rw [stageRetractHomotopyOnBand_mk_eq f k x t 1 hz', doubleTelescopeHeight_mk]
    have h0 : (scaleDownInterval 1 t : ℝ) = 0 := by simp [scaleDownInterval]
    simp [h0]

private lemma hasHomotopyExtensionProperty_telescopeStage (f : ∀ k : ℤ, C(X k, X (k + 1)))
    (k : ℕ) :
    HasHomotopyExtensionProperty
      ((↑) ⁻¹' telescopeStage f k : Set (telescopeStage f (k + 1))) := by
  let S : Set (telescopeStage f (k + 1)) := (↑) ⁻¹' telescopeStage f k
  let U : Set (telescopeStage f (k + 1)) :=
      {z | doubleTelescopeHeight f z.val.val < (k : ℝ) + 1 / 2}
  have hSU : S ⊆ U := fun z hz ↦ by
    change doubleTelescopeHeight f z.val.val < (k : ℝ) + 1 / 2
    have hzk : doubleTelescopeHeight f z.val.val ≤ (k : ℝ) := hz
    linarith
  have hU_band (u : U) : u.val.val.val ∈ lowerOpenBand f k := by
    change doubleTelescopeHeight f u.val.val.val < (k : ℝ) + 1
    linarith [show doubleTelescopeHeight f u.val.val.val < (k : ℝ) + 1 / 2 from u.property]
  let liftBand : C(U, lowerOpenBand f k) :=
    ⟨fun u ↦ ⟨u.val.val.val, hU_band u⟩,
      (continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk
        _⟩
  have h_mem_tail (s : I) (u : U) :
      stageRetractHomotopyOnBand f k (s, liftBand u) ∈ DoubleMappingTelescope.tail f (-1) := by
    rw [mem_tail_neg_one_iff_nonneg_height]
    exact (doubleTelescopeHeight_stageRetractHomotopyOnBand f k s (liftBand u)
      ((mem_tail_neg_one_iff_nonneg_height f u.val.val.val).mp u.val.val.property)).1
  have h_mem_Ak1 (s : I) (u : U) :
      (⟨stageRetractHomotopyOnBand f k (s, liftBand u), h_mem_tail s u⟩ :
          DoubleMappingTelescope.tail f (-1)) ∈ telescopeStage f (k + 1) := by
    rw [mem_telescopeStage_iff]
    have hle := (doubleTelescopeHeight_stageRetractHomotopyOnBand f k s (liftBand u)
      ((mem_tail_neg_one_iff_nonneg_height f u.val.val.val).mp u.val.val.property)).2
    have hu_le : doubleTelescopeHeight f u.val.val.val ≤ ((k + 1 : ℕ) : ℝ) := u.val.property
    exact le_trans hle hu_le
  have h_mem_U (s : I) (u : U) :
      (⟨⟨stageRetractHomotopyOnBand f k (s, liftBand u), h_mem_tail s u⟩, h_mem_Ak1 s u⟩ :
          telescopeStage f (k + 1)) ∈ U := by
    change doubleTelescopeHeight f (stageRetractHomotopyOnBand f k (s, liftBand u)) <
      (k : ℝ) + 1 / 2
    have hle := (doubleTelescopeHeight_stageRetractHomotopyOnBand f k s (liftBand u)
      ((mem_tail_neg_one_iff_nonneg_height f u.val.val.val).mp u.val.val.property)).2
    exact lt_of_le_of_lt hle u.property
  have h_mem_S (u : U) :
      (⟨⟨stageRetractHomotopyOnBand f k (1, liftBand u), h_mem_tail 1 u⟩, h_mem_Ak1 1 u⟩ :
          telescopeStage f (k + 1)) ∈ S := by
    change doubleTelescopeHeight f (stageRetractHomotopyOnBand f k (1, liftBand u)) ≤ (k : ℝ)
    exact doubleTelescopeHeight_stageRetractHomotopyOnBand_one f k (liftBand u)
  let r : C(U, S) :=
    ⟨fun u ↦ ⟨⟨⟨stageRetractHomotopyOnBand f k (1, liftBand u), h_mem_tail 1 u⟩, h_mem_Ak1 1 u⟩,
        h_mem_S u⟩,
      ((stageRetractHomotopyOnBand f k).continuous.comp
        (continuous_const.prodMk liftBand.continuous)).subtype_mk _ |>.subtype_mk _ |>.subtype_mk _⟩
  let D : (ContinuousMap.id U).HomotopyRel ((ContinuousMap.inclusion hSU).comp r) {x | ↑x ∈ S} :=
    { toFun := fun p ↦
        ⟨⟨⟨stageRetractHomotopyOnBand f k (p.1, liftBand p.2), h_mem_tail p.1 p.2⟩,
            h_mem_Ak1 p.1 p.2⟩, h_mem_U p.1 p.2⟩
      continuous_toFun :=
        ((stageRetractHomotopyOnBand f k).continuous.comp
          (continuous_fst.prodMk (liftBand.continuous.comp continuous_snd))).subtype_mk _
          |>.subtype_mk _ |>.subtype_mk _
      map_zero_left := fun u ↦ Subtype.ext <| Subtype.ext <| Subtype.ext <|
        stageRetractHomotopyOnBand_zero f k (liftBand u)
      map_one_left := fun _ ↦ rfl
      prop' := fun s u hu ↦ Subtype.ext <| Subtype.ext <| Subtype.ext <|
        stageRetractHomotopyOnBand_of_le f k s (liftBand u) hu }
  let ctrl : C(telescopeStage f (k + 1), I) :=
    ⟨fun z ↦ projIcc 0 1 zero_le_one (2 * (doubleTelescopeHeight f z.val.val -
        (k : ℝ))), by fun_prop⟩
  have hctrl : ∀ z, ctrl z = 0 ↔ z ∈ S := fun z ↦ by
    change projIcc 0 1 zero_le_one (2 * (doubleTelescopeHeight f z.val.val - (k : ℝ))) = 0 ↔
      doubleTelescopeHeight f z.val.val ≤ (k : ℝ)
    rw [← Subtype.coe_inj, Set.coe_projIcc, Icc.coe_zero]
    constructor <;> intro h
    · have hmin : min (1 : ℝ) (2 * (doubleTelescopeHeight f z.val.val - (k : ℝ))) ≤ 0 :=
        (le_max_right 0 _).trans_eq h
      rcases min_le_iff.mp hmin with h1 | h2
      · linarith
      · linarith
    · exact max_eq_left (min_le_of_right_le (by linarith))
  have hctrlU : ∀ z, ctrl z < 1 → z ∈ U := fun z hz ↦ by
    have hz' : (ctrl z : ℝ) < 1 := Subtype.coe_lt_coe.2 hz
    change (projIcc 0 1 zero_le_one (2 * (doubleTelescopeHeight f z.val.val -
        (k : ℝ))) : ℝ) < 1 at hz'
    rw [Set.coe_projIcc] at hz'
    have hlt : min (1 : ℝ) (2 * (doubleTelescopeHeight f z.val.val - (k : ℝ))) < 1 :=
      (le_max_right 0 _).trans_lt hz'
    have h2 : 2 * (doubleTelescopeHeight f z.val.val - (k : ℝ)) < 1 :=
      min_lt_iff.mp hlt |>.resolve_left (lt_irrefl 1)
    change doubleTelescopeHeight f z.val.val < (k : ℝ) + 1 / 2
    linarith
  exact (NDRPair.ofHomotopyRel hSU D ctrl hctrl hctrlU).hasHomotopyExtensionProperty

end StageCofibration

section StageDeformation

variable {X : ℤ → Type u} [∀ k, TopologicalSpace (X k)]

private def slideTimeParam (K : ℕ) (t s : I) : ℝ :=
  (1 - (s : ℝ)) * (t : ℝ) + (s : ℝ) * ((K : ℝ) + 1)

private lemma continuous_slideTimeParam (K : ℕ) {α : Type*} [TopologicalSpace α]
    {ft fs : α → I} (hft : Continuous ft) (hfs : Continuous fs) :
    Continuous (fun a ↦ slideTimeParam K (ft a) (fs a)) :=
  ((continuous_const.sub (continuous_subtypeVal.comp hfs)).mul
    (continuous_subtypeVal.comp hft)).add
    ((continuous_subtypeVal.comp hfs).mul continuous_const)

private def forwardSlidePath (f : ∀ k : ℤ, C(X k, X (k + 1))) :
    ℕ → ∀ i : ℤ, X i → ℝ → DoubleMappingTelescope f
  | 0, i, x, r => DoubleMappingTelescope.mk f ⟨i, (x, projIcc 0 1 zero_le_one r)⟩
  | K + 1, i, x, r =>
      if r ≤ 1 then DoubleMappingTelescope.mk f ⟨i, (x, projIcc 0 1 zero_le_one r)⟩
      else forwardSlidePath f K (i + 1) (f i x) (r - 1)

private lemma forwardSlidePath_nonpos (f : ∀ k : ℤ, C(X k, X (k + 1))) (K : ℕ) (i : ℤ)
    (x : X i) {r : ℝ} (hr : r ≤ 0) :
    forwardSlidePath f K i x r = DoubleMappingTelescope.mk f ⟨i, (x, 0)⟩ := by
  cases K with
  | zero =>
    simp only [forwardSlidePath, projIcc_of_le_left zero_le_one hr]
    rfl
  | succ K =>
    simp only [forwardSlidePath, ite_eq_left_of_eq_true _ _ (eq_true (by linarith : r ≤ 1)),
      projIcc_of_le_left zero_le_one hr]
    rfl

private lemma forwardSlidePath_coe_unitInterval (f : ∀ k : ℤ, C(X k, X (k + 1))) (K : ℕ)
    (i : ℤ) (x : X i) (t : I) :
    forwardSlidePath f K i x (t : ℝ) = DoubleMappingTelescope.mk f ⟨i, (x, t)⟩ := by
  cases K with
  | zero => simp only [forwardSlidePath, projIcc_val]
  | succ K =>
    simp only [forwardSlidePath, ite_eq_left_of_eq_true _ _ (eq_true t.property.2), projIcc_val]

private lemma continuous_forwardSlidePath (f : ∀ k : ℤ, C(X k, X (k + 1))) (K : ℕ) (i : ℤ) :
    Continuous (fun p : X i × ℝ ↦ forwardSlidePath f K i p.1 p.2) := by
  induction K generalizing i with
  | zero =>
    exact (DoubleMappingTelescope.mk f).continuous.comp
      (continuous_sigmaMk.comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd)))
  | succ K ih =>
    simp only [forwardSlidePath]
    refine Continuous.if_le ?_ ?_ continuous_snd continuous_const ?_
    · exact (DoubleMappingTelescope.mk f).continuous.comp
        (continuous_sigmaMk.comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd)))
    · exact (ih (i + 1)).comp
        (((f i).continuous.comp continuous_fst).prodMk (continuous_snd.sub continuous_const))
    · intro p hp
      rw [hp, sub_self, forwardSlidePath_nonpos f K (i + 1) (f i p.1) le_rfl]
      have h1 : projIcc 0 1 zero_le_one (1 : ℝ) = 1 := projIcc_of_right_le zero_le_one le_rfl
      rw [h1]
      exact DoubleMappingTelescope.mk_glue f i p.1

private lemma forwardSlidePath_succ_add_one (f : ∀ k : ℤ, C(X k, X (k + 1))) (K : ℕ) (i : ℤ)
    (x : X i) {r : ℝ} (hr : 0 ≤ r) :
    forwardSlidePath f (K + 1) i x (r + 1) = forwardSlidePath f K (i + 1) (f i x) r := by
  simp only [forwardSlidePath]
  split_ifs with h
  · have hr0 : r = 0 := by linarith
    subst hr0
    rw [zero_add, forwardSlidePath_nonpos f K (i + 1) (f i x) le_rfl]
    have h1 : projIcc 0 1 zero_le_one (1 : ℝ) = 1 := projIcc_of_right_le zero_le_one le_rfl
    rw [h1]
    exact DoubleMappingTelescope.mk_glue f i x
  · rw [add_sub_cancel_right]

private lemma doubleTelescopeHeight_forwardSlidePath (f : ∀ k : ℤ, C(X k, X (k + 1)))
    (K : ℕ) : ∀ (i : ℤ) (x : X i) (r : ℝ), 0 ≤ r → r ≤ (K : ℝ) + 1 →
      doubleTelescopeHeight f (forwardSlidePath f K i x r) = (i : ℝ) + r := by
  induction K with
  | zero =>
    intro i x r hr0 hr1
    simp only [Nat.cast_zero, zero_add] at hr1
    rw [forwardSlidePath, doubleTelescopeHeight_mk, Set.coe_projIcc]
    have hmin : min (1 : ℝ) r = r := min_eq_right hr1
    rw [hmin, max_eq_right hr0]
  | succ K ih =>
    intro i x r hr0 hr1
    simp only [forwardSlidePath]
    split_ifs with hr
    · rw [doubleTelescopeHeight_mk, Set.coe_projIcc, min_eq_right hr, max_eq_right hr0]
    · have hrgt : 1 < r := lt_of_not_ge hr
      have h1 : 0 ≤ r - 1 := by linarith
      have h2 : r - 1 ≤ (K : ℝ) + 1 := by push_cast at hr1; linarith
      rw [ih (i + 1) (f i x) (r - 1) h1 h2]
      push_cast
      ring

private def slideCylinderHomotopy (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℕ) (i : ℤ) :
    C((X i × I) × I, DoubleMappingTelescope f) :=
  if _ : i < (k : ℤ) then
    let K := ((k : ℤ) - 1 - i).toNat
    ⟨fun p ↦ forwardSlidePath f K i p.1.1 (slideTimeParam K p.1.2 p.2),
      (continuous_forwardSlidePath f K i).comp
        ((continuous_fst.comp continuous_fst).prodMk
          (continuous_slideTimeParam K (continuous_snd.comp continuous_fst) continuous_snd))⟩
  else
    ⟨fun p ↦ DoubleMappingTelescope.mk f ⟨i, p.1⟩,
      (DoubleMappingTelescope.mk f).continuous.comp (continuous_sigmaMk.comp continuous_fst)⟩

private def preSlideCurried (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℕ) :
    C(DoubleTelescopePre X, C(I, DoubleMappingTelescope f)) where
  toFun p := (slideCylinderHomotopy f k p.1).curry p.2
  continuous_toFun := continuous_sigma fun i ↦ (slideCylinderHomotopy f k i).curry.continuous

private lemma preSlideCurried_respects_rel (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℕ)
    (a b : DoubleTelescopePre X) (hab : (DoubleTelescopeSetoid f).r a b) :
    preSlideCurried f k a = preSlideCurried f k b := by
  induction hab with
  | rel _ _ hxy =>
    rcases hxy with ⟨i, pt, rfl, rfl⟩
    ext s
    change slideCylinderHomotopy f k i ((pt, 1), s) =
      slideCylinderHomotopy f k (i + 1) ((f i pt, 0), s)
    simp only [slideCylinderHomotopy]
    by_cases hi1 : i + 1 < (k : ℤ)
    · have hi : i < (k : ℤ) := by omega
      rw [dite_eq_left_of_eq_true (eq_true hi), dite_eq_left_of_eq_true (eq_true hi1)]
      simp only [ContinuousMap.coe_mk, slideTimeParam, Icc.coe_one, mul_one,
        Icc.coe_zero, mul_zero, zero_add]
      set K1 := ((k : ℤ) - 1 - (i + 1)).toNat
      have hK : ((k : ℤ) - 1 - i).toNat = K1 + 1 := by omega
      rw [hK]
      have h_arith :
          (1 - (s : ℝ)) + (s : ℝ) * (((K1 + 1 : ℕ) : ℝ) + 1) = (s : ℝ) * ((K1 : ℝ) + 1) + 1 := by
        push_cast; ring
      rw [h_arith]
      exact forwardSlidePath_succ_add_one f K1 i pt (mul_nonneg s.property.1 (by positivity))
    · by_cases hi : i < (k : ℤ)
      · have heq : i + 1 = (k : ℤ) := by omega
        rw [dite_eq_left_of_eq_true (eq_true hi), dite_eq_right_of_eq_false (eq_false hi1)]
        simp only [show ((k : ℤ) - 1 - i).toNat = 0 by omega, ContinuousMap.coe_mk,
          slideTimeParam, Icc.coe_one, mul_one, Nat.cast_zero, zero_add]
        have h1 : (1 - (s : ℝ)) + (s : ℝ) = ((1 : I) : ℝ) := by
          simp only [sub_add_cancel, Icc.coe_one]
        rw [h1, forwardSlidePath_coe_unitInterval f 0 i pt 1]
        exact DoubleMappingTelescope.mk_glue f i pt
      · rw [dite_eq_right_of_eq_false (eq_false hi), dite_eq_right_of_eq_false (eq_false hi1)]
        exact DoubleMappingTelescope.mk_glue f i pt
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private def slideCurried (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℕ) :
    C(DoubleMappingTelescope f, C(I, DoubleMappingTelescope f)) where
  toFun := Quotient.lift (preSlideCurried f k) (preSlideCurried_respects_rel f k)
  continuous_toFun :=
    (preSlideCurried f k).continuous.quotient_lift (preSlideCurried_respects_rel f k)

private def slideToStage (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℕ) :
    C(I × DoubleMappingTelescope f, DoubleMappingTelescope f) where
  toFun p := slideCurried f k p.2 p.1
  continuous_toFun :=
    continuous_eval.comp (((slideCurried f k).continuous.comp continuous_snd).prodMk
      continuous_fst)

private lemma slideToStage_zero (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℕ)
    (z : DoubleMappingTelescope f) : slideToStage f k (0, z) = z := by
  obtain ⟨⟨i, x, t⟩, rfl⟩ := DoubleMappingTelescope.mk_surjective f z
  change slideCylinderHomotopy f k i ((x, t), 0) = DoubleMappingTelescope.mk f ⟨i, (x, t)⟩
  simp only [slideCylinderHomotopy]
  split_ifs with hi
  · simp only [ContinuousMap.coe_mk, slideTimeParam, Icc.coe_zero, sub_zero, one_mul,
      zero_mul, add_zero]
    exact forwardSlidePath_coe_unitInterval f ((k : ℤ) - 1 - i).toNat i x t
  · rfl

private lemma slideToStage_height_formula (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℕ)
    (s : I) {z : DoubleMappingTelescope f} (hz_le : doubleTelescopeHeight f z ≤ (k : ℝ)) :
    doubleTelescopeHeight f (slideToStage f k (s, z)) =
      (1 - (s : ℝ)) * doubleTelescopeHeight f z + (s : ℝ) * (k : ℝ) := by
  obtain ⟨⟨i, x, t⟩, rfl⟩ := DoubleMappingTelescope.mk_surjective f z
  change doubleTelescopeHeight f (slideCylinderHomotopy f k i ((x, t), s)) =
    (1 - (s : ℝ)) * doubleTelescopeHeight f (DoubleMappingTelescope.mk f ⟨i, (x, t)⟩) +
      (s : ℝ) * (k : ℝ)
  rw [doubleTelescopeHeight_mk]
  simp only [slideCylinderHomotopy]
  split_ifs with hi
  · let K := ((k : ℤ) - 1 - i).toNat
    have hK_eq : (i : ℝ) + (K : ℝ) + 1 = (k : ℝ) := by
      have : i + (K : ℤ) + 1 = (k : ℤ) := by omega
      exact_mod_cast this
    have hK0 : (0 : ℝ) ≤ (K : ℝ) + 1 := by positivity
    have h0 : 0 ≤ slideTimeParam K t s :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr s.property.2) t.property.1)
          (mul_nonneg s.property.1 hK0)
    have h1 : slideTimeParam K t s ≤ (K : ℝ) + 1 := by
      have ht1 : (t : ℝ) ≤ (K : ℝ) + 1 := le_trans t.property.2 (by linarith)
      calc slideTimeParam K t s
          = (1 - (s : ℝ)) * (t : ℝ) + (s : ℝ) * ((K : ℝ) + 1) := rfl
        _ ≤ (1 - (s : ℝ)) * ((K : ℝ) + 1) + (s : ℝ) * ((K : ℝ) + 1) := by
            gcongr; exact sub_nonneg.mpr s.property.2
        _ = (K : ℝ) + 1 := by ring
    dsimp only [ContinuousMap.coe_mk]
    rw [doubleTelescopeHeight_forwardSlidePath f K i x _ h0 h1]
    change (i : ℝ) + ((1 - (s : ℝ)) * (t : ℝ) + (s : ℝ) * ((K : ℝ) + 1)) =
      (1 - (s : ℝ)) * ((i : ℝ) + (t : ℝ)) + (s : ℝ) * (k : ℝ)
    linear_combination (s : ℝ) * hK_eq
  · have hik : (k : ℤ) ≤ i := by omega
    have hki : (k : ℝ) ≤ (i : ℝ) := by exact_mod_cast hik
    rw [doubleTelescopeHeight_mk] at hz_le
    have hzeq : (i : ℝ) + (t : ℝ) = (k : ℝ) := le_antisymm hz_le (by linarith [t.property.1])
    dsimp only [ContinuousMap.coe_mk]
    rw [doubleTelescopeHeight_mk]
    change (i : ℝ) + (t : ℝ) = (1 - (s : ℝ)) * ((i : ℝ) + (t : ℝ)) + (s : ℝ) * (k : ℝ)
    linear_combination (s : ℝ) * hzeq

private lemma slideToStage_of_height_eq (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℕ)
    (s : I) {z : DoubleMappingTelescope f} (hz : doubleTelescopeHeight f z = (k : ℝ)) :
    slideToStage f k (s, z) = z := by
  obtain ⟨⟨i, x, t⟩, rfl⟩ := DoubleMappingTelescope.mk_surjective f z
  rw [doubleTelescopeHeight_mk] at hz
  change slideCylinderHomotopy f k i ((x, t), s) = DoubleMappingTelescope.mk f ⟨i, (x, t)⟩
  simp only [slideCylinderHomotopy]
  split_ifs with hi
  · have hk_le : (k : ℝ) ≤ (i : ℝ) + 1 := by linarith [t.property.2]
    have hik : i = (k : ℤ) - 1 := by
      have : (k : ℤ) ≤ i + 1 := by exact_mod_cast hk_le
      omega
    subst hik
    have ht1 : t = 1 := Subtype.ext (le_antisymm t.property.2 (by
      rw [Icc.coe_one]
      push_cast at hz
      linarith))
    subst ht1
    simp only [show ((k : ℤ) - 1 - ((k : ℤ) - 1)).toNat = 0 by omega,
      ContinuousMap.coe_mk, slideTimeParam, Icc.coe_one, mul_one, Nat.cast_zero, zero_add,
      sub_add_cancel]
    rw [forwardSlidePath, projIcc_of_right_le zero_le_one le_rfl]
    rfl
  · rfl

private lemma doubleTelescopeIncl_mem_tail (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℕ)
    (x : X (Int.ofNat k)) :
    doubleTelescopeIncl f (Int.ofNat k) x ∈ DoubleMappingTelescope.tail f (-1) := by
  rw [mem_tail_neg_one_iff_nonneg_height, doubleTelescopeHeight_incl,
    Int.ofNat_eq_natCast, Int.cast_natCast]
  exact Nat.cast_nonneg k

private lemma doubleTelescopeIncl_mem_stage (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℕ)
    (x : X (Int.ofNat k)) :
    (⟨doubleTelescopeIncl f (Int.ofNat k) x,
        doubleTelescopeIncl_mem_tail f k x⟩ : DoubleMappingTelescope.tail f (-1)) ∈
      telescopeStage f k := by
  rw [mem_telescopeStage_iff, doubleTelescopeHeight_incl]
  simp

private def stageIncl (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℕ) :
    C(X (Int.ofNat k), telescopeStage f k) :=
  ⟨fun x ↦ ⟨⟨doubleTelescopeIncl f (Int.ofNat k) x, doubleTelescopeIncl_mem_tail f k x⟩,
      doubleTelescopeIncl_mem_stage f k x⟩,
    (doubleTelescopeIncl f (Int.ofNat k)).continuous.subtype_mk _ |>.subtype_mk _⟩

private lemma stageIncl_isEmbedding (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℕ) :
    IsEmbedding (stageIncl f k) :=
  IsEmbedding.of_comp (stageIncl f k).continuous
    (continuous_subtypeVal.comp continuous_subtypeVal)
    (by
      change IsEmbedding (doubleTelescopeIncl f (Int.ofNat k))
      exact (isClosedEmbedding_doubleTelescopeIncl f (Int.ofNat k)).isEmbedding)

private lemma slideToStage_mem_tail (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℕ)
    (s : I) (z : telescopeStage f k) :
    slideToStage f k (s, z.val.val) ∈ DoubleMappingTelescope.tail f (-1) := by
  rw [mem_tail_neg_one_iff_nonneg_height, slideToStage_height_formula f k s z.property]
  have hz0 : 0 ≤ doubleTelescopeHeight f z.val.val :=
    (mem_tail_neg_one_iff_nonneg_height f z.val.val).mp z.val.property
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr s.property.2) hz0)
    (mul_nonneg s.property.1 (Nat.cast_nonneg k))

private lemma slideToStage_mem_stage (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℕ)
    (s : I) (z : telescopeStage f k) :
    (⟨slideToStage f k (s, z.val.val), slideToStage_mem_tail f k s z⟩ :
        DoubleMappingTelescope.tail f (-1)) ∈ telescopeStage f k := by
  rw [mem_telescopeStage_iff, slideToStage_height_formula f k s z.property]
  have hzle : doubleTelescopeHeight f z.val.val ≤ (k : ℝ) := z.property
  calc (1 - (s : ℝ)) * doubleTelescopeHeight f z.val.val + (s : ℝ) * (k : ℝ)
      ≤ (1 - (s : ℝ)) * (k : ℝ) + (s : ℝ) * (k : ℝ) := by
        gcongr; exact sub_nonneg.mpr s.property.2
    _ = (k : ℝ) := by ring

private lemma slideToStage_one_mem_range (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℕ)
    (z : telescopeStage f k) :
    (⟨⟨slideToStage f k (1, z.val.val), slideToStage_mem_tail f k 1 z⟩,
        slideToStage_mem_stage f k 1 z⟩ : telescopeStage f k) ∈ range (stageIncl f k) := by
  have hh : doubleTelescopeHeight f (slideToStage f k (1, z.val.val)) =
      ((Int.ofNat k : ℤ) : ℝ) := by
    rw [slideToStage_height_formula f k 1 z.property]
    simp
  have hmem : slideToStage f k (1, z.val.val) ∈ range (doubleTelescopeIncl f (Int.ofNat k)) := by
    rw [range_doubleTelescopeIncl]
    exact hh
  obtain ⟨w, hw⟩ := hmem
  exact ⟨w, Subtype.ext (Subtype.ext hw)⟩

private def stageRetractToRange (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℕ) :
    C(telescopeStage f k, range (stageIncl f k)) :=
  ⟨fun z ↦ ⟨⟨⟨slideToStage f k (1, z.val.val), slideToStage_mem_tail f k 1 z⟩,
      slideToStage_mem_stage f k 1 z⟩, slideToStage_one_mem_range f k z⟩,
    ((slideToStage f k).continuous.comp
      (continuous_const.prodMk
        (continuous_subtypeVal.comp continuous_subtypeVal))).subtype_mk _
      |>.subtype_mk _ |>.subtype_mk _⟩

private def stageRangeEquiv (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℕ) :
    range (stageIncl f k) ≃ₕ telescopeStage f k where
  toFun := ContinuousMap.subtypeVal (range (stageIncl f k))
  invFun := stageRetractToRange f k
  left_inv := by
    have hcomp_id :
        (stageRetractToRange f k).comp (ContinuousMap.subtypeVal (range (stageIncl f k))) =
          ContinuousMap.id (range (stageIncl f k)) := by
      ext ⟨_, w, rfl⟩
      dsimp only [stageRetractToRange, stageIncl, ContinuousMap.comp_apply,
        ContinuousMap.subtypeVal_apply, ContinuousMap.coe_mk, ContinuousMap.id_apply]
      exact slideToStage_of_height_eq f k 1 (doubleTelescopeHeight_incl f (Int.ofNat k) w)
    rw [hcomp_id]
  right_inv := ⟨ContinuousMap.Homotopy.symm
    { toFun := fun p ↦ ⟨⟨slideToStage f k (p.1, p.2.val.val), slideToStage_mem_tail f k p.1 p.2⟩,
        slideToStage_mem_stage f k p.1 p.2⟩
      continuous_toFun :=
        ((slideToStage f k).continuous.comp
          (continuous_fst.prodMk
            (continuous_subtypeVal.comp
              (continuous_subtypeVal.comp continuous_snd)))).subtype_mk _ |>.subtype_mk _
      map_zero_left := fun z ↦ Subtype.ext (Subtype.ext (slideToStage_zero f k z.val.val))
      map_one_left := fun _ ↦ rfl }⟩

private def stageInclusionEquiv (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℕ) :
    X (Int.ofNat k) ≃ₕ telescopeStage f k :=
  (stageIncl_isEmbedding f k).toHomeomorph.toHomotopyEquiv.trans (stageRangeEquiv f k)

private lemma stageInclusionEquiv_apply (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℕ)
    (x : X (Int.ofNat k)) :
    (stageInclusionEquiv f k).toFun x = stageIncl f k x := rfl

end StageDeformation

section MainTheorem

attribute [local instance] instTopologicalSpaceZStage
attribute [local instance] instT2SpaceZStage
attribute [local instance] instCWComplexZStage

private def bandU {X : ℤ → Type u} [∀ k, TopologicalSpace (X k)]
    (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℕ) : Set (DoubleMappingTelescope f) :=
  {z | (-1 / 2 : ℝ) < doubleTelescopeHeight f z ∧ doubleTelescopeHeight f z < (k : ℝ) + 1 / 2}

private lemma isOpen_bandU {X : ℤ → Type u} [∀ k, TopologicalSpace (X k)]
    (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℕ) : IsOpen (bandU f k) :=
  (isOpen_Ioo (a := (-1 / 2 : ℝ)) (b := (k : ℝ) + 1 / 2)).preimage
    (doubleTelescopeHeight f).continuous

private lemma int_bounds_of_mem_preimage_bandU
    {W : ℕ → Type u} [∀ n, TopologicalSpace (W n)]
    (g : ∀ n : ℕ, C(W n, W (n + 1))) (k : ℕ) {p : DoubleTelescopePre (zStage W)}
    (hp : p ∈ DoubleMappingTelescope.mk (zMap W g) ⁻¹' bandU (zMap W g) k) :
    (-1 : ℤ) ≤ p.1 ∧ p.1 ≤ (k : ℤ) := by
  change (-1 / 2 : ℝ) < doubleTelescopeHeight (zMap W g)
      (DoubleMappingTelescope.mk (zMap W g) ⟨p.1, p.2⟩) ∧
    doubleTelescopeHeight (zMap W g) (DoubleMappingTelescope.mk (zMap W g) ⟨p.1, p.2⟩) <
      (k : ℝ) + 1 / 2 at hp
  rw [doubleTelescopeHeight_mk] at hp
  have h1 : (-1 : ℤ) < p.1 + 1 := by exact_mod_cast (by linarith [hp.1, p.2.2.property.2] :
    (-1 : ℝ) < (p.1 : ℝ) + 1)
  have h2 : p.1 < (k : ℤ) + 1 := by exact_mod_cast (by linarith [hp.2, p.2.2.property.1] :
    (p.1 : ℝ) < (k : ℝ) + 1)
  omega

private def preStageMapAux {F : ℕ ⥤ TopCat.{u}} {W : ℕ → Type u} [∀ n, TopologicalSpace (W n)]
    (e : ∀ k : ℕ, W k ≃ₕ F.obj k) (K : ∀ k : ℕ, C(I × W k, F.obj (k + 1)))
    (g : ∀ n : ℕ, C(W n, W (n + 1)))
    (k : ℕ) : ∀ (j : ℤ) (w : zStage W j) (t : I),
      ⟨j, (w, t)⟩ ∈ DoubleMappingTelescope.mk (zMap W g) ⁻¹' bandU (zMap W g) k → F.obj k
  | Int.negSucc _, w, _, _ => F.map (homOfLE k.zero_le) (e 0 w)
  | Int.ofNat i, w, t, hp =>
    if hi : i < k then
      F.map (homOfLE (Nat.succ_le_of_lt hi)) (K i (t, w))
    else if hik : i = k then
      F.map (homOfLE (le_of_eq hik)) (e i w)
    else
      False.elim (by
        have hb : Int.ofNat i ≤ (k : ℤ) := (int_bounds_of_mem_preimage_bandU g k hp).2
        have hle : i ≤ k := Int.ofNat_le.mp (by simpa [Int.ofNat_eq_natCast] using hb)
        exact (lt_or_eq_of_le hle).elim hi hik)

private lemma preStageMapAux_negSucc {F : ℕ ⥤ TopCat.{u}} {W : ℕ → Type u}
    [∀ n, TopologicalSpace (W n)]
    (e : ∀ k : ℕ, W k ≃ₕ F.obj k) (K : ∀ k : ℕ, C(I × W k, F.obj (k + 1)))
    (g : ∀ n : ℕ, C(W n, W (n + 1))) (k m : ℕ) (w : W 0) (t : I)
    (hp : ⟨Int.negSucc m, (w, t)⟩ ∈ DoubleMappingTelescope.mk (zMap W g) ⁻¹' bandU (zMap W g) k) :
    preStageMapAux e K g k (Int.negSucc m) w t hp = F.map (homOfLE k.zero_le) (e 0 w) := rfl

private lemma preStageMapAux_lt {F : ℕ ⥤ TopCat.{u}} {W : ℕ → Type u}
    [∀ n, TopologicalSpace (W n)]
    (e : ∀ k : ℕ, W k ≃ₕ F.obj k) (K : ∀ k : ℕ, C(I × W k, F.obj (k + 1)))
    (g : ∀ n : ℕ, C(W n, W (n + 1))) (k i : ℕ) (hi : i < k) (w : W i) (t : I)
    (hp : ⟨Int.ofNat i, (w, t)⟩ ∈ DoubleMappingTelescope.mk (zMap W g) ⁻¹' bandU (zMap W g) k) :
    preStageMapAux e K g k (Int.ofNat i) w t hp =
      F.map (homOfLE (Nat.succ_le_of_lt hi)) (K i (t, w)) := by
  simp [preStageMapAux, hi]

private lemma preStageMapAux_eq {F : ℕ ⥤ TopCat.{u}} {W : ℕ → Type u}
    [∀ n, TopologicalSpace (W n)]
    (e : ∀ k : ℕ, W k ≃ₕ F.obj k) (K : ∀ k : ℕ, C(I × W k, F.obj (k + 1)))
    (g : ∀ n : ℕ, C(W n, W (n + 1))) (k : ℕ) (w : W k) (t : I)
    (hp : ⟨Int.ofNat k, (w, t)⟩ ∈ DoubleMappingTelescope.mk (zMap W g) ⁻¹' bandU (zMap W g) k) :
    preStageMapAux e K g k (Int.ofNat k) w t hp = e k w := by
  simp [preStageMapAux]

private lemma continuous_preStageMap {F : ℕ ⥤ TopCat.{u}} {W : ℕ → Type u}
    [∀ n, TopologicalSpace (W n)]
    (e : ∀ k : ℕ, W k ≃ₕ F.obj k) (K : ∀ k : ℕ, C(I × W k, F.obj (k + 1)))
    (g : ∀ n : ℕ, C(W n, W (n + 1))) (k : ℕ) :
    Continuous (fun p : DoubleMappingTelescope.mk (zMap W g) ⁻¹' bandU (zMap W g) k ↦
      preStageMapAux e K g k p.val.1 p.val.2.1 p.val.2.2 p.property) := by
  have hOpenPre : IsOpen (DoubleMappingTelescope.mk (zMap W g) ⁻¹' bandU (zMap W g) k) :=
    (isOpen_bandU (zMap W g) k).preimage (DoubleMappingTelescope.mk (zMap W g)).continuous
  refine continuous_def.mpr fun V hV ↦ ?_
  let φ : DoubleMappingTelescope.mk (zMap W g) ⁻¹' bandU (zMap W g) k → F.obj k :=
    fun p ↦ preStageMapAux e K g k p.val.1 p.val.2.1 p.val.2.2 p.property
  rw [← Subtype.coe_injective.preimage_image (φ ⁻¹' V)]
  refine (isOpen_sigma_iff.mpr fun j ↦ ?_).preimage continuous_subtypeVal
  cases j with
  | negSucc m =>
    let G : W 0 × I → F.obj k := fun q ↦ F.map (homOfLE k.zero_le) (e 0 q.1)
    have hG : Continuous G :=
      (F.map (homOfLE k.zero_le)).hom.continuous.comp
        ((e 0).continuous.comp continuous_fst)
    have heq : Sigma.mk (Int.negSucc m) ⁻¹' (Subtype.val '' (φ ⁻¹' V)) =
        (Sigma.mk (Int.negSucc m) ⁻¹'
          (DoubleMappingTelescope.mk (zMap W g) ⁻¹' bandU (zMap W g) k)) ∩ G ⁻¹' V := by
      ext q
      refine ⟨?_, fun ⟨hq, hqV⟩ ↦ ⟨⟨⟨Int.negSucc m, q⟩, hq⟩, ?_, rfl⟩⟩
      · rintro ⟨⟨p, hp⟩, hpV, hpq⟩
        cases hpq
        exact ⟨hp, hpV⟩
      · exact hqV
    rw [heq]
    exact (hOpenPre.preimage continuous_sigmaMk).inter (hV.preimage hG)
  | ofNat i =>
    by_cases hi : i < k
    · let G : W i × I → F.obj k := fun q ↦ F.map (homOfLE (Nat.succ_le_of_lt hi)) (K i (q.2, q.1))
      have hG : Continuous G :=
        (F.map (homOfLE (Nat.succ_le_of_lt hi))).hom.continuous.comp
          ((K i).continuous.comp (continuous_snd.prodMk continuous_fst))
      have heq : Sigma.mk (Int.ofNat i) ⁻¹' (Subtype.val '' (φ ⁻¹' V)) =
          (Sigma.mk (Int.ofNat i) ⁻¹'
            (DoubleMappingTelescope.mk (zMap W g) ⁻¹' bandU (zMap W g) k)) ∩ G ⁻¹' V := by
        ext q
        refine ⟨?_, fun ⟨hq, hqV⟩ ↦ ⟨⟨⟨Int.ofNat i, q⟩, hq⟩, ?_, rfl⟩⟩
        · rintro ⟨⟨p, hp⟩, hpV, hpq⟩
          cases hpq
          refine ⟨hp, ?_⟩
          have hpt : φ ⟨⟨Int.ofNat i, q⟩, hp⟩ = G q := preStageMapAux_lt e K g k i hi q.1 q.2 hp
          exact show G q ∈ V from hpt ▸ hpV
        · have hpt : φ ⟨⟨Int.ofNat i, q⟩, hq⟩ = G q := preStageMapAux_lt e K g k i hi q.1 q.2 hq
          exact show φ ⟨⟨Int.ofNat i, q⟩, hq⟩ ∈ V from hpt.symm ▸ hqV
      rw [heq]
      exact (hOpenPre.preimage continuous_sigmaMk).inter (hV.preimage hG)
    · by_cases hik : i = k
      · subst hik
        let G : W i × I → F.obj i := fun q ↦ e i q.1
        have hG : Continuous G := (e i).continuous.comp continuous_fst
        have heq : Sigma.mk (Int.ofNat i) ⁻¹' (Subtype.val '' (φ ⁻¹' V)) =
            (Sigma.mk (Int.ofNat i) ⁻¹'
              (DoubleMappingTelescope.mk (zMap W g) ⁻¹' bandU (zMap W g) i)) ∩ G ⁻¹' V := by
          ext q
          refine ⟨?_, fun ⟨hq, hqV⟩ ↦ ⟨⟨⟨Int.ofNat i, q⟩, hq⟩, ?_, rfl⟩⟩
          · rintro ⟨⟨p, hp⟩, hpV, hpq⟩
            cases hpq
            refine ⟨hp, ?_⟩
            have hpt : φ ⟨⟨Int.ofNat i, q⟩, hp⟩ = G q := preStageMapAux_eq e K g i q.1 q.2 hp
            exact show G q ∈ V from hpt ▸ hpV
          · have hpt : φ ⟨⟨Int.ofNat i, q⟩, hq⟩ = G q := preStageMapAux_eq e K g i q.1 q.2 hq
            exact show φ ⟨⟨Int.ofNat i, q⟩, hq⟩ ∈ V from hpt.symm ▸ hqV
        rw [heq]
        exact (hOpenPre.preimage continuous_sigmaMk).inter (hV.preimage hG)
      · have heq : Sigma.mk (Int.ofNat i) ⁻¹' (Subtype.val '' (φ ⁻¹' V)) = ∅ := by
          ext q
          exact ⟨fun ⟨⟨p, hp⟩, _, hpq⟩ ↦ by
            cases hpq
            have hb : Int.ofNat i ≤ (k : ℤ) := (int_bounds_of_mem_preimage_bandU g k hp).2
            have hle : i ≤ k := Int.ofNat_le.mp (by simpa [Int.ofNat_eq_natCast] using hb)
            exact (lt_or_eq_of_le hle).elim hi hik,
            False.elim⟩
        rw [heq]
        exact isOpen_empty

private lemma preStageMap_respects_rel {F : ℕ ⥤ TopCat.{u}} {W : ℕ → Type u}
    [∀ n, TopologicalSpace (W n)]
    (e : ∀ k : ℕ, W k ≃ₕ F.obj k) (K : ∀ k : ℕ, C(I × W k, F.obj (k + 1)))
    (g : ∀ n : ℕ, C(W n, W (n + 1)))
    (hK0 : ∀ (k : ℕ) (w : W k), K k (0, w) = F.map (homOfLE k.le_succ) (e k w))
    (hK1 : ∀ (k : ℕ) (w : W k), K k (1, w) = e (k + 1) (g k w))
    (k : ℕ) {a b : DoubleTelescopePre (zStage W)} (hab : (DoubleTelescopeSetoid (zMap W g)).r a b)
    (ha : a ∈ DoubleMappingTelescope.mk (zMap W g) ⁻¹' bandU (zMap W g) k)
    (hb : b ∈ DoubleMappingTelescope.mk (zMap W g) ⁻¹' bandU (zMap W g) k) :
    preStageMapAux e K g k a.1 a.2.1 a.2.2 ha =
      preStageMapAux e K g k b.1 b.2.1 b.2.2 hb := by
  induction hab with
  | rel _ _ h =>
    rcases h with ⟨j, w, rfl, rfl⟩
    have hbd := int_bounds_of_mem_preimage_bandU g k ha
    have hlt : (j : ℝ) + ((1 : I) : ℝ) < (k : ℝ) + 1 / 2 := by
      have ha2 : doubleTelescopeHeight (zMap W g)
          (DoubleMappingTelescope.mk (zMap W g) ⟨j, (w, 1)⟩) < (k : ℝ) + 1 / 2 := ha.2
      rwa [doubleTelescopeHeight_mk] at ha2
    rw [Icc.coe_one] at hlt
    have hj_lt : j < (k : ℤ) := by exact_mod_cast (by linarith : (j : ℝ) < (k : ℝ))
    cases j with
    | negSucc m =>
      cases m with
      | zero =>
        change preStageMapAux e K g k (Int.negSucc 0) w 1 ha =
          preStageMapAux e K g k (Int.ofNat 0) w 0 hb
        rw [preStageMapAux_negSucc]
        by_cases hk0 : 0 < k
        · rw [preStageMapAux_lt e K g k 0 hk0 w 0 hb, hK0 0 w]
          rw [← ConcreteCategory.comp_apply, ← F.map_comp]
          rfl
        · have hk : k = 0 := by omega
          subst hk
          rw [preStageMapAux_eq e K g 0 w 0 hb]
          simp
      | succ m =>
        exact absurd hbd.1 (by simp [Int.negSucc_eq]; omega)
    | ofNat i =>
      have hi : i < k := Int.ofNat_lt.mp (by simpa [Int.ofNat_eq_natCast] using hj_lt)
      change preStageMapAux e K g k (Int.ofNat i) w 1 ha =
        preStageMapAux e K g k (Int.ofNat (i + 1)) (g i w) 0 hb
      rw [preStageMapAux_lt e K g k i hi w 1 ha, hK1 i w]
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hi) with hi1 | hi1
      · rw [preStageMapAux_lt e K g k (i + 1) hi1 (g i w) 0 hb, hK0 (i + 1) (g i w)]
        rw [← ConcreteCategory.comp_apply, ← F.map_comp]
        rfl
      · subst hi1
        rw [preStageMapAux_eq e K g (i + 1) (g i w) 0 hb]
        simp
  | refl _ => rfl
  | symm _ _ _ ih => exact (ih hb ha).symm
  | trans a' b' _ hab' _ ih1 ih2 =>
    have hb' : b' ∈ DoubleMappingTelescope.mk (zMap W g) ⁻¹' bandU (zMap W g) k := by
      change doubleTelescopeHeight (zMap W g) (DoubleMappingTelescope.mk (zMap W g) b') ∈
        Ioo (-1 / 2 : ℝ) ((k : ℝ) + 1 / 2)
      have hmk : DoubleMappingTelescope.mk (zMap W g) a' =
        DoubleMappingTelescope.mk (zMap W g) b' :=
        Quotient.sound hab'
      rw [← hmk]
      exact ha
    exact (ih1 ha hb').trans (ih2 hb' hb)

private def stageMapOnBand {F : ℕ ⥤ TopCat.{u}} {W : ℕ → Type u}
    [∀ n, TopologicalSpace (W n)]
    (e : ∀ k : ℕ, W k ≃ₕ F.obj k) (K : ∀ k : ℕ, C(I × W k, F.obj (k + 1)))
    (g : ∀ n : ℕ, C(W n, W (n + 1)))
    (hK0 : ∀ (k : ℕ) (w : W k), K k (0, w) = F.map (homOfLE k.le_succ) (e k w))
    (hK1 : ∀ (k : ℕ) (w : W k), K k (1, w) = e (k + 1) (g k w))
    (k : ℕ) : C(bandU (zMap W g) k, F.obj k) where
  toFun z := preStageMapAux e K g k (Quotient.out z.val).1 (Quotient.out z.val).2.1
    (Quotient.out z.val).2.2 (by
      change DoubleMappingTelescope.mk (zMap W g) (Quotient.out z.val) ∈ bandU (zMap W g) k
      have hout : DoubleMappingTelescope.mk (zMap W g) (Quotient.out z.val) = z.val :=
        Quotient.out_eq z.val
      exact hout.symm ▸ z.property)
  continuous_toFun :=
    ((DoubleMappingTelescope.isQuotientMap_mk (zMap W g)).restrictPreimage_isOpen
      (isOpen_bandU (zMap W g) k)).continuous_iff.mpr
        ((continuous_preStageMap e K g k).congr fun p ↦
          (preStageMap_respects_rel e K g hK0 hK1 k
            (Quotient.exact (Quotient.out_eq (DoubleMappingTelescope.mk (zMap W g) p.val)))
            _ p.property).symm)

private lemma stageMapOnBand_mk {F : ℕ ⥤ TopCat.{u}} {W : ℕ → Type u}
    [∀ n, TopologicalSpace (W n)]
    (e : ∀ k : ℕ, W k ≃ₕ F.obj k) (K : ∀ k : ℕ, C(I × W k, F.obj (k + 1)))
    (g : ∀ n : ℕ, C(W n, W (n + 1)))
    (hK0 : ∀ (k : ℕ) (w : W k), K k (0, w) = F.map (homOfLE k.le_succ) (e k w))
    (hK1 : ∀ (k : ℕ) (w : W k), K k (1, w) = e (k + 1) (g k w))
    (k : ℕ) (j : ℤ) (w : zStage W j) (t : I)
    (hz : DoubleMappingTelescope.mk (zMap W g) ⟨j, (w, t)⟩ ∈ bandU (zMap W g) k) :
    stageMapOnBand e K g hK0 hK1 k ⟨DoubleMappingTelescope.mk (zMap W g) ⟨j, (w, t)⟩, hz⟩ =
      preStageMapAux e K g k j w t hz := by
  exact preStageMap_respects_rel e K g hK0 hK1 k
    (Quotient.exact (Quotient.out_eq (DoubleMappingTelescope.mk (zMap W g) ⟨j, (w, t)⟩))) _ hz

private lemma mem_bandU_of_mem_telescopeStage {X : ℤ → Type u} [∀ k, TopologicalSpace (X k)]
    (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℕ) (z : telescopeStage f k) :
    z.val.val ∈ bandU f k := by
  have hz0 : 0 ≤ doubleTelescopeHeight f z.val.val :=
    (mem_tail_neg_one_iff_nonneg_height f z.val.val).mp z.val.property
  have hzk : doubleTelescopeHeight f z.val.val ≤ (k : ℝ) := z.property
  exact ⟨by linarith, by linarith⟩

private def stagePhi {F : ℕ ⥤ TopCat.{u}} {W : ℕ → Type u} [∀ n, TopologicalSpace (W n)]
    (e : ∀ k : ℕ, W k ≃ₕ F.obj k) (K : ∀ k : ℕ, C(I × W k, F.obj (k + 1)))
    (g : ∀ n : ℕ, C(W n, W (n + 1)))
    (hK0 : ∀ (k : ℕ) (w : W k), K k (0, w) = F.map (homOfLE k.le_succ) (e k w))
    (hK1 : ∀ (k : ℕ) (w : W k), K k (1, w) = e (k + 1) (g k w))
    (k : ℕ) : C(telescopeStage (zMap W g) k, F.obj k) :=
  (stageMapOnBand e K g hK0 hK1 k).comp
    ⟨fun z ↦ ⟨z.val.val, mem_bandU_of_mem_telescopeStage (zMap W g) k z⟩,
      (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _⟩

private lemma stagePhi_naturality {F : ℕ ⥤ TopCat.{u}} {W : ℕ → Type u}
    [∀ n, TopologicalSpace (W n)]
    (e : ∀ k : ℕ, W k ≃ₕ F.obj k) (K : ∀ k : ℕ, C(I × W k, F.obj (k + 1)))
    (g : ∀ n : ℕ, C(W n, W (n + 1)))
    (hK0 : ∀ (k : ℕ) (w : W k), K k (0, w) = F.map (homOfLE k.le_succ) (e k w))
    (hK1 : ∀ (k : ℕ) (w : W k), K k (1, w) = e (k + 1) (g k w))
    (k : ℕ) (z : telescopeStage (zMap W g) k) :
    stagePhi e K g hK0 hK1 (k + 1)
        (Set.inclusion (monotone_telescopeStage (zMap W g) k.le_succ) z) =
      F.map (homOfLE k.le_succ) (stagePhi e K g hK0 hK1 k z) := by
  let gZ := zMap W g
  obtain ⟨⟨j, w, t⟩, hmk⟩ := DoubleMappingTelescope.mk_surjective gZ z.val.val
  have hzk : doubleTelescopeHeight gZ z.val.val ≤ (k : ℝ) := z.property
  have h_band_k : DoubleMappingTelescope.mk gZ ⟨j, (w, t)⟩ ∈ bandU gZ k := by
    simpa [hmk] using mem_bandU_of_mem_telescopeStage gZ k z
  have h_band_k1 : DoubleMappingTelescope.mk gZ ⟨j, (w, t)⟩ ∈ bandU gZ (k + 1) := by
    simpa [hmk] using mem_bandU_of_mem_telescopeStage gZ (k + 1)
      (Set.inclusion (monotone_telescopeStage gZ k.le_succ) z)
  have hL : stagePhi e K g hK0 hK1 (k + 1)
      (Set.inclusion (monotone_telescopeStage gZ k.le_succ) z) =
      preStageMapAux e K g (k + 1) j w t h_band_k1 := by
    have hz_eq : (⟨z.val.val, mem_bandU_of_mem_telescopeStage gZ (k + 1)
        (Set.inclusion (monotone_telescopeStage gZ k.le_succ) z)⟩ : bandU gZ (k + 1)) =
        ⟨DoubleMappingTelescope.mk gZ ⟨j, (w, t)⟩, h_band_k1⟩ :=
      Subtype.ext hmk.symm
    change stageMapOnBand e K g hK0 hK1 (k + 1)
        ⟨z.val.val, mem_bandU_of_mem_telescopeStage gZ (k + 1)
          (Set.inclusion (monotone_telescopeStage gZ k.le_succ) z)⟩ = _
    rw [hz_eq, stageMapOnBand_mk]
  have hR : stagePhi e K g hK0 hK1 k z = preStageMapAux e K g k j w t h_band_k := by
    have hz_eq : (⟨z.val.val, mem_bandU_of_mem_telescopeStage gZ k z⟩ : bandU gZ k) =
        ⟨DoubleMappingTelescope.mk gZ ⟨j, (w, t)⟩, h_band_k⟩ := Subtype.ext hmk.symm
    change stageMapOnBand e K g hK0 hK1 k
        ⟨z.val.val, mem_bandU_of_mem_telescopeStage gZ k z⟩ = _
    rw [hz_eq, stageMapOnBand_mk]
  rw [hL, hR]
  have hbd := int_bounds_of_mem_preimage_bandU g k h_band_k
  cases j with
  | negSucc m =>
    rw [preStageMapAux_negSucc, preStageMapAux_negSucc, ← ConcreteCategory.comp_apply,
      ← F.map_comp]
    rfl
  | ofNat i =>
    have hi_le : i ≤ k := Int.ofNat_le.mp (by simpa [Int.ofNat_eq_natCast] using hbd.2)
    rcases lt_or_eq_of_le hi_le with hi | rfl
    · have hi1 : i < k + 1 := Nat.lt_succ_of_lt hi
      rw [preStageMapAux_lt e K g (k + 1) i hi1 w t h_band_k1,
        preStageMapAux_lt e K g k i hi w t h_band_k, ← ConcreteCategory.comp_apply, ← F.map_comp]
      rfl
    · have ht0 : t = 0 := by
        have hle : ((i : ℤ) : ℝ) + (t : ℝ) ≤ (i : ℝ) := by
          rw [← Int.ofNat_eq_natCast, ← doubleTelescopeHeight_mk gZ (Int.ofNat i) w t, hmk]
          exact hzk
        push_cast at hle
        apply Subtype.ext
        rw [Icc.coe_zero]
        exact le_antisymm (by linarith) t.property.1
      subst ht0
      rw [preStageMapAux_lt e K g (i + 1) i (Nat.lt_succ_self i) w 0 h_band_k1,
        preStageMapAux_eq e K g i w 0 h_band_k, hK0 i w]
      simp

private def stagePhiHomotopyEquiv {F : ℕ ⥤ TopCat.{u}} {W : ℕ → Type u}
    [∀ n, TopologicalSpace (W n)]
    (e : ∀ k : ℕ, W k ≃ₕ F.obj k) (K : ∀ k : ℕ, C(I × W k, F.obj (k + 1)))
    (g : ∀ n : ℕ, C(W n, W (n + 1)))
    (hK0 : ∀ (k : ℕ) (w : W k), K k (0, w) = F.map (homOfLE k.le_succ) (e k w))
    (hK1 : ∀ (k : ℕ) (w : W k), K k (1, w) = e (k + 1) (g k w))
    (k : ℕ) : ↥(telescopeStage (zMap W g) k) ≃ₕ F.obj k :=
  let gZ := zMap W g
  let phi_k := stagePhi e K g hK0 hK1 k
  let ψ := stageInclusionEquiv gZ k
  have h_comp_eq : phi_k.comp ψ.toFun = (e k).toFun := by
    ext w
    rw [ContinuousMap.comp_apply, stageInclusionEquiv_apply]
    simp only [phi_k, stagePhi, stageIncl, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      doubleTelescopeIncl_apply]
    rw [stageMapOnBand_mk, preStageMapAux_eq]
  let inv_k : C(F.obj k, telescopeStage gZ k) := ψ.toFun.comp (e k).invFun
  have h_left : (inv_k.comp phi_k).Homotopic (ContinuousMap.id (telescopeStage gZ k)) := by
    have h1 : ((inv_k.comp phi_k).comp ψ.toFun).Homotopic ψ.toFun := by
      have h_assoc : (inv_k.comp phi_k).comp ψ.toFun =
          ψ.toFun.comp ((e k).invFun.comp (phi_k.comp ψ.toFun)) := rfl
      rw [h_assoc, h_comp_eq]
      obtain ⟨H⟩ := (e k).left_inv
      exact ⟨{ toFun := fun p ↦ ψ.toFun (H p)
               continuous_toFun := ψ.toFun.continuous.comp H.continuous
               map_zero_left := fun w ↦ by simp
               map_one_left := fun w ↦ by simp }⟩
    have h2 : (((inv_k.comp phi_k).comp ψ.toFun).comp ψ.invFun).Homotopic
        (ψ.toFun.comp ψ.invFun) :=
      ⟨h1.some.compContinuousMap ψ.invFun⟩
    have h3 : (inv_k.comp phi_k).Homotopic
        ((inv_k.comp phi_k).comp (ψ.toFun.comp ψ.invFun)) := by
      obtain ⟨H⟩ := ψ.right_inv.symm
      exact ⟨{ toFun := fun p ↦ (inv_k.comp phi_k) (H p)
               continuous_toFun := (inv_k.comp phi_k).continuous.comp H.continuous
               map_zero_left := fun z ↦ by simp
               map_one_left := fun z ↦ by simp }⟩
    exact (h3.trans h2).trans ψ.right_inv
  have h_right : (phi_k.comp inv_k).Homotopic (ContinuousMap.id (F.obj k)) := by
    have h_assoc : phi_k.comp inv_k = (phi_k.comp ψ.toFun).comp (e k).invFun := rfl
    rw [h_assoc, h_comp_eq]
    exact (e k).right_inv
  { toFun := phi_k
    invFun := inv_k
    left_inv := h_left
    right_inv := h_right }

/-- A sequential colimit in `TopCat.{u}` of spaces of `CWType` along closed embeddings having the
homotopy extension property again has `CWType`. -/
theorem cwType_of_isColimit_cofibrationTower
    {F : ℕ ⥤ TopCat.{u}}
    (hF : ∀ k : ℕ, Topology.IsClosedEmbedding (F.map (CategoryTheory.homOfLE k.le_succ)))
    (hFh : ∀ k : ℕ, TauCeti.HasHomotopyExtensionProperty
      (Set.range (F.map (CategoryTheory.homOfLE k.le_succ))))
    (hCW : ∀ k : ℕ, TauCeti.CWType (F.obj k))
    {c : CategoryTheory.Limits.Cocone F} (hc : CategoryTheory.Limits.IsColimit c) :
    TauCeti.CWType c.pt := by
  classical
  have hExtract (k : ℕ) : ∃ (W : Type u) (_ : TopologicalSpace W) (_ : T2Space W)
      (_ : CWComplex (univ : Set W)), Nonempty (W ≃ₕ F.obj k) := by
    obtain ⟨Y, _, _, C, _, ⟨e⟩⟩ := (hCW k).exists_homotopyEquiv
    exact ⟨C, _, inferInstance, TauCeti.cwComplexUniv C, ⟨e.symm⟩⟩
  choose W _ _ _ heW using hExtract
  let e (k : ℕ) : W k ≃ₕ F.obj k := (heW k).some
  let f' (k : ℕ) : C(W k, W (k + 1)) :=
    (e (k + 1)).invFun.comp (((F.map (homOfLE k.le_succ)).hom).comp (e k).toFun)
  have hCell (k : ℕ) : ∃ (g : C(W k, W (k + 1))),
      IsCellular (univ : Set (W k)) (univ : Set (W (k + 1)))
        (TopCat.ofHom (g.restrictPreimage univ)) ∧ g.Homotopic (f' k) := by
    let f'_mor : TopCat.of (univ : Set (W k)) ⟶ TopCat.of (univ : Set (W (k + 1))) :=
      TopCat.ofHom ⟨fun x ↦ ⟨f' k x.val, mem_univ _⟩,
        ((f' k).continuous.comp continuous_subtypeVal).subtype_mk _⟩
    obtain ⟨g_mor, hg_cell, hg_hom⟩ := TauCeti.exists_isCellular_homotopic f'_mor
    let u0s : C(W k, (univ : Set (W k))) := ⟨fun x ↦ ⟨x, mem_univ _⟩, continuous_id.subtype_mk _⟩
    let u1 : C((univ : Set (W (k + 1))), W (k + 1)) := ContinuousMap.subtypeVal univ
    let g : C(W k, W (k + 1)) := u1.comp (g_mor.hom.comp u0s)
    have hg_cell' : IsCellular (univ : Set (W k)) (univ : Set (W (k + 1)))
        (TopCat.ofHom (g.restrictPreimage univ)) :=
      isCellular_univ_iff.mpr fun n x hx ↦ hg_cell n (show (u0s x).val ∈ skeletonLT univ n from hx)
    have hg_hom' : g.Homotopic (f' k) := by
      obtain ⟨H⟩ := hg_hom.symm
      exact ⟨{ toFun := fun p ↦ (H (p.1, u0s p.2)).val
               continuous_toFun := continuous_subtypeVal.comp
                 (H.continuous.comp (continuous_fst.prodMk (u0s.continuous.comp continuous_snd)))
               map_zero_left := fun x ↦ by
                 dsimp only
                 exact congrArg Subtype.val (H.map_zero_left (u0s x))
               map_one_left := fun x ↦ by
                 dsimp only
                 exact congrArg Subtype.val (H.map_one_left (u0s x)) }⟩
    exact ⟨g, hg_cell', hg_hom'⟩
  choose g hg_cell hg_hom using hCell
  have hCW_tele : CWType (DoubleMappingTelescope (zMap W g)) :=
    cwType_doubleMappingTelescope (zMap W g) (isCellular_zMap W g hg_cell)
  let e_tail : DoubleMappingTelescope.tail (zMap W g) (-1) ≃ₕ
      DoubleMappingTelescope (zMap W g) :=
    (DoubleMappingTelescope.nonempty_tailHomotopyEquiv (zMap W g) (-1)).some
  have hCW_tail : CWType (DoubleMappingTelescope.tail (zMap W g) (-1)) := e_tail.cwType
  have hK_exists (k : ℕ) : ∃ K : C(I × W k, F.obj (k + 1)),
      (∀ w, K (0, w) = F.map (homOfLE k.le_succ) (e k w)) ∧
      (∀ w, K (1, w) = e (k + 1) (g k w)) := by
    obtain ⟨H1⟩ := hg_hom k
    have H1' : ((e (k + 1)).toFun.comp (f' k)).Homotopy ((e (k + 1)).toFun.comp (g k)) :=
      { toFun := fun p ↦ (e (k + 1)).toFun (H1.symm p)
        continuous_toFun := (e (k + 1)).continuous.comp H1.symm.continuous
        map_zero_left := fun w ↦ by simp
        map_one_left := fun w ↦ by simp }
    obtain ⟨H2⟩ := (e (k + 1)).right_inv
    let b : C(W k, F.obj (k + 1)) := ((F.map (homOfLE k.le_succ)).hom).comp (e k).toFun
    let H2' : b.Homotopy ((e (k + 1)).toFun.comp (f' k)) := H2.symm.compContinuousMap b
    let H := H2'.trans H1'
    exact ⟨H.toContinuousMap, fun w ↦ H.map_zero_left w, fun w ↦ H.map_one_left w⟩
  choose K hK0 hK1 using hK_exists
  let Φ : TauCeti.TopCat.subspaceDiagram (monotone_telescopeStage (zMap W g)) ⟶ F :=
    NatTrans.ofSequence (fun k ↦ TopCat.ofHom (stagePhi e K g hK0 hK1 k)) fun k ↦ by
      ext z
      exact stagePhi_naturality e K g hK0 hK1 k z
  let hcA := TauCeti.TopCat.isColimitOfIsCoherentWith (monotone_telescopeStage (zMap W g))
    (iUnion_telescopeStage (zMap W g)) (isCoherentWith_telescopeStage (zMap W g))
  let H_colim : TopCat.of (DoubleMappingTelescope.tail (zMap W g) (-1)) ≃ₕ c.pt :=
    TauCeti.cofibrationTowerHomotopyEquiv
      (fun k ↦ IsEmbedding.inclusion ((monotone_telescopeStage (zMap W g)) k.le_succ))
      (fun k ↦ by
        rw [TauCeti.TopCat.range_subspaceDiagram_map]
        exact hasHomotopyExtensionProperty_telescopeStage (zMap W g) k)
      (fun k ↦ (hF k).isEmbedding)
      hFh
      Φ
      (fun k ↦ ⟨stagePhiHomotopyEquiv e K g hK0 hK1 k, rfl⟩)
      hcA
      hc
  exact H_colim.symm.cwType

end MainTheorem

section Witness

/-- Non-degenerate witness: the sequential colimit in `TopCat.{0}` of the constant cofibration
tower on `Circle` is nontrivial and has `TauCeti.CWType`. -/
private theorem cwType_colimit_const_circle_witness :
    let F : ℕ ⥤ TopCat.{0} := (CategoryTheory.Functor.const ℕ).obj (TopCat.of Circle)
    Nontrivial ↥(CategoryTheory.Limits.colimit F) ∧
      TauCeti.CWType ↥(CategoryTheory.Limits.colimit F) := by
  intro F
  let _ := cwComplexCircle
  have hF : ∀ k : ℕ, Topology.IsClosedEmbedding (F.map (homOfLE k.le_succ)) :=
    fun _ ↦ (Homeomorph.refl Circle).isClosedEmbedding
  have hFh : ∀ k : ℕ, TauCeti.HasHomotopyExtensionProperty
      (Set.range (F.map (homOfLE k.le_succ))) := fun _ ↦ by
    change HasHomotopyExtensionProperty (range (id : Circle → Circle))
    rw [range_id]
    exact isClopen_univ.hasHomotopyExtensionProperty
  have hCW : ∀ k : ℕ, TauCeti.CWType (F.obj k) :=
    fun _ ↦ CWType.of_cwComplex_univ Circle
  have h_inj := TauCeti.TopCat.injective_ι_of_isColimit
    (fun _ _ _ ↦ Function.injective_id) (colimit.isColimit F) 0
  have : Nontrivial ↥(F.obj 0) :=
    ⟨⟨(1 : Circle), (-1 : Circle), fun h ↦ by
      have h' := congrArg Subtype.val h
      norm_num at h'⟩⟩
  exact ⟨h_inj.nontrivial,
    cwType_of_isColimit_cofibrationTower hF hFh hCW (colimit.isColimit F)⟩

end Witness

end PaperLib.Topology.CWComplex
