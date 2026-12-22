module

public import PaperLib.AlgebraicTopology.Homotopy.MappingTelescope
public import PaperLib.Topology.CWComplex.Connectedness
public import TauCeti.Topology.CWComplex.Classical.CWType
public import TauCeti.Topology.CWComplex.Classical.Map

import all PaperLib.AlgebraicTopology.Homotopy.MappingTelescope
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.MetricSpace.Isometry
import TauCeti.Topology.CWComplex.Classical.CompactSupport
import TauCeti.Topology.CWComplex.Classical.Image

/-!
# CW Structure, Separation, Compact Stage Factorization, and Base Rays of Double Mapping Telescopes

Given topological spaces `X : ℤ → Type u` and continuous maps `f : ∀ k : ℤ, C(X k, X (k + 1))`,
this module develops the point-set, homotopy, and CW geometry of `TauCeti.DoubleMappingTelescope f`:

1. **Height map, closed stage embeddings, Hausdorffness, and path-connectedness**:
   `(k, t) ↦ k + t` descends to `doubleTelescopeHeight f : C(DoubleMappingTelescope f, ℝ)`. Local
   retractions on the open bands `doubleTelescopeHeight f ⁻¹' Ioo (k - 1) (k + 1)` show that each
   `doubleTelescopeIncl f k` is a closed embedding onto `doubleTelescopeHeight f ⁻¹' {k}`, homotopic
   to `(doubleTelescopeIncl f (k + 1)).comp (f k)`, and transfer `T2Space` and `PathConnectedSpace`.
2. **Compact-image stage factorization**:
   Any `h : C(L, DoubleMappingTelescope f)` from compact `L` is homotopic to
   `(doubleTelescopeIncl f N).comp g` for some `N ≥ n₀` and `g : C(L, X N)`.
3. **Coherent base rays**:
   Coherent basepoints `f k (x₀ k) = x₀ (k + 1)` yield a section `doubleTelescopeRay f x₀ hx₀` of
   `doubleTelescopeHeight f`, `ℝ ≃ₜ range (doubleTelescopeRay f x₀ hx₀)`, and contractibility.
4. **Classical CW complex structure and cellular dimension bounds**:
   For Hausdorff CW stages and cellular `f k`, `cwComplexDoubleMappingTelescope f hf` equips the
   telescope with slice and prism cells via `(Fin (d + 1) → ℝ) ≃ᵢ (Fin d → ℝ) × (Fin 1 → ℝ)`,
   proving `cellDim ≤ (⨆ k, cellDim (X k)) + 1` and sharpness at dimension `2` on `Circle`.

## Main declarations

- `doubleTelescopeHeight`, `doubleTelescopeIncl`, `doubleTelescopeIncl_homotopic_succ_comp`,
  `range_doubleTelescopeIncl`, `isClosedEmbedding_doubleTelescopeIncl`,
  `instT2SpaceDoubleMappingTelescope`, `instPathConnectedSpaceDoubleMappingTelescope`.
- `exists_homotopic_doubleTelescopeIncl_comp_of_le`, `exists_homotopic_doubleTelescopeIncl_comp`,
  `doubleTelescopeRay`, `doubleTelescopeRayHomeomorph`, `isClosed_range_doubleTelescopeRay`,
  `contractibleSpace_range_doubleTelescopeRay`.
- `cwComplexDoubleMappingTelescope`, `cellDoubleMappingTelescopeZeroEquiv`,
  `cellDoubleMappingTelescopeSuccEquiv`, `cwType_doubleMappingTelescope`,
  `isEmpty_cell_doubleMappingTelescope_zero`, `isEmpty_cell_doubleMappingTelescope`,
  `cellDim_doubleMappingTelescope_le_iSup_add_one`, `cellDim_doubleMappingTelescope_le`,
  `finiteDimensional_doubleMappingTelescope`, `cwComplexCircle`, `cellDim_circle`,
  `doubleMappingTelescope_circle_id_witness`.

## References

* Jerzy Dydak, *Splitting of homotopy idempotents revisited*, arXiv:2408.02785 (2024) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Function Metric Set Topology Topology.RelCWComplex TauCeti unitInterval
open scoped ContinuousMap

namespace Topology.CWComplex

universe u v

/-! ### Part 1: Height map, stage inclusions, local band projections, separation, and paths -/

section PointSet

variable {X : ℤ → Type u} [∀ k, TopologicalSpace (X k)]

private def doubleTelescopePreHeight : DoubleTelescopePre X → ℝ := fun p ↦ (p.1 : ℝ) + (p.2.2 : ℝ)

private lemma continuous_doubleTelescopePreHeight :
    Continuous (doubleTelescopePreHeight (X := X)) :=
  continuous_sigma fun k ↦
    (continuous_const (y := (k : ℝ))).add (continuous_subtypeVal.comp continuous_snd)

private lemma doubleTelescopePreHeight_respects_rel (f : ∀ k : ℤ, C(X k, X (k + 1)))
    (a b : DoubleTelescopePre X) (hab : (DoubleTelescopeSetoid f).r a b) :
    doubleTelescopePreHeight a = doubleTelescopePreHeight b := by
  induction hab with
  | rel _ _ h =>
    rcases h with ⟨k, x, rfl, rfl⟩
    simp only [doubleTelescopePreHeight, Icc.coe_one, Icc.coe_zero, Int.cast_add, Int.cast_one,
      add_zero]
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- Continuous height map `DoubleMappingTelescope f → ℝ` sending `mk f ⟨k, (x, t)⟩` to
`(k : ℝ) + (t : ℝ)`. -/
def doubleTelescopeHeight (f : ∀ k : ℤ, C(X k, X (k + 1))) : C(DoubleMappingTelescope f, ℝ) where
  toFun := Quotient.lift doubleTelescopePreHeight (doubleTelescopePreHeight_respects_rel f)
  continuous_toFun :=
    (DoubleMappingTelescope.isQuotientMap_mk f).continuous_iff.mpr
      continuous_doubleTelescopePreHeight

@[simp, grind =]
theorem doubleTelescopeHeight_mk (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℤ) (x : X k) (t : I) :
    doubleTelescopeHeight f (DoubleMappingTelescope.mk f ⟨k, (x, t)⟩) = (k : ℝ) + (t : ℝ) := (rfl)

/-- Canonical continuous stage inclusion `X k → DoubleMappingTelescope f` sending `x` to
`mk f ⟨k, (x, 0)⟩`. -/
def doubleTelescopeIncl (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℤ) :
    C(X k, DoubleMappingTelescope f) where
  toFun x := DoubleMappingTelescope.mk f ⟨k, (x, 0)⟩
  continuous_toFun := (DoubleMappingTelescope.mk f).continuous.comp
    (continuous_sigmaMk.comp (continuous_id.prodMk continuous_const))

/-- Defining formula for `doubleTelescopeIncl`. -/
theorem doubleTelescopeIncl_def (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℤ) :
    ⇑(doubleTelescopeIncl f k) = fun x ↦ DoubleMappingTelescope.mk f ⟨k, (x, 0)⟩ := (rfl)

@[simp, grind =]
theorem doubleTelescopeIncl_apply (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℤ) (x : X k) :
    doubleTelescopeIncl f k x = DoubleMappingTelescope.mk f ⟨k, (x, 0)⟩ := (rfl)

theorem doubleTelescopeHeight_incl (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℤ) (x : X k) :
    doubleTelescopeHeight f (doubleTelescopeIncl f k x) = (k : ℝ) := by simp

/-- Each stage inclusion `doubleTelescopeIncl f k` is homotopic to
`(doubleTelescopeIncl f (k + 1)).comp (f k)` along the `k`-th mapping cylinder. -/
theorem doubleTelescopeIncl_homotopic_succ_comp (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℤ) :
    (doubleTelescopeIncl f k).Homotopic ((doubleTelescopeIncl f (k + 1)).comp (f k)) :=
  ⟨{ toFun p := DoubleMappingTelescope.mk f ⟨k, (p.2, p.1)⟩
     continuous_toFun := (DoubleMappingTelescope.mk f).continuous.comp
       (continuous_sigmaMk.comp (continuous_snd.prodMk continuous_fst))
     map_zero_left _ := rfl
     map_one_left x := DoubleMappingTelescope.mk_glue f k x }⟩

private def telescopeBand (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℤ) :
    Set (DoubleMappingTelescope f) :=
  doubleTelescopeHeight f ⁻¹' Ioo ((k : ℝ) - 1) ((k : ℝ) + 1)

private lemma isOpen_telescopeBand (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℤ) :
    IsOpen (telescopeBand f k) := isOpen_Ioo.preimage (doubleTelescopeHeight f).continuous

private lemma eq_or_succ_eq_of_mem_preimage_band (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℤ)
    {p : DoubleTelescopePre X} (hp : p ∈ DoubleMappingTelescope.mk f ⁻¹' telescopeBand f k) :
    p.1 = k ∨ p.1 + 1 = k := by
  have hgt : (k : ℝ) - 1 < (p.1 : ℝ) + (p.2.2 : ℝ) := hp.1
  have hlt : (p.1 : ℝ) + (p.2.2 : ℝ) < (k : ℝ) + 1 := hp.2
  have hk1 : k - 1 < p.1 + 1 := by
      exact_mod_cast (by linarith [p.2.2.property.2] : (k : ℝ) - 1 < p.1 + 1)
  have hk2 : p.1 < k + 1 := by exact_mod_cast (by linarith [p.2.2.property.1] : (p.1 : ℝ) < k + 1)
  omega

private def preBandProj (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℤ)
    (p : DoubleMappingTelescope.mk f ⁻¹' telescopeBand f k) : X k :=
  if hm : p.val.1 = k then hm ▸ p.val.2.1
  else if hm' : p.val.1 + 1 = k then hm' ▸ f p.val.1 p.val.2.1
  else False.elim ((eq_or_succ_eq_of_mem_preimage_band f k p.property).elim hm hm')

private lemma preBandProj_mk_self (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℤ) (q : X k × I)
    (hq : ⟨k, q⟩ ∈ DoubleMappingTelescope.mk f ⁻¹' telescopeBand f k) :
    preBandProj f k ⟨⟨k, q⟩, hq⟩ = q.1 := by simp [preBandProj]

private lemma preBandProj_mk_succ (f : ∀ k : ℤ, C(X k, X (k + 1))) (m : ℤ) (q : X m × I)
    (hq : ⟨m, q⟩ ∈ DoubleMappingTelescope.mk f ⁻¹' telescopeBand f (m + 1)) :
    preBandProj f (m + 1) ⟨⟨m, q⟩, hq⟩ = f m q.1 := by
  have hne : m ≠ m + 1 := by omega
  simp [preBandProj, hne]

private lemma continuous_preBandProj (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℤ) :
    Continuous (preBandProj f k) := by
  have hOpenPre : IsOpen (DoubleMappingTelescope.mk f ⁻¹' telescopeBand f k) :=
    (isOpen_telescopeBand f k).preimage (DoubleMappingTelescope.mk f).continuous
  refine continuous_def.mpr fun V hV ↦ ?_
  rw [← Subtype.coe_injective.preimage_image (preBandProj f k ⁻¹' V)]
  refine (isOpen_sigma_iff.mpr fun m ↦ ?_).preimage continuous_subtypeVal
  by_cases hm : m = k
  · subst hm
    have heq : Sigma.mk m ⁻¹' (Subtype.val '' (preBandProj f m ⁻¹' V)) =
        (Sigma.mk m ⁻¹' (DoubleMappingTelescope.mk f ⁻¹' telescopeBand f m)) ∩ Prod.fst ⁻¹' V := by
      ext q; refine ⟨?_, fun ⟨hq, hqV⟩ ↦ ⟨⟨⟨m, q⟩, hq⟩, ?_, rfl⟩⟩
      · rintro ⟨⟨p, hp⟩, hpV, hpq⟩; cases hpq
        exact ⟨hp, show q.1 ∈ V by rw [← preBandProj_mk_self f m q hp]; exact hpV⟩
      · change preBandProj f m ⟨⟨m, q⟩, hq⟩ ∈ V; rwa [preBandProj_mk_self f m q hq]
    rw [heq]; exact (hOpenPre.preimage continuous_sigmaMk).inter (hV.preimage continuous_fst)
  · by_cases hm' : m + 1 = k
    · subst hm'
      have heq : Sigma.mk m ⁻¹' (Subtype.val '' (preBandProj f (m + 1) ⁻¹' V)) =
          (Sigma.mk m ⁻¹' (DoubleMappingTelescope.mk f ⁻¹' telescopeBand f (m + 1))) ∩
            (f m ∘ Prod.fst) ⁻¹' V := by
        ext q; refine ⟨?_, fun ⟨hq, hqV⟩ ↦ ⟨⟨⟨m, q⟩, hq⟩, ?_, rfl⟩⟩
        · rintro ⟨⟨p, hp⟩, hpV, hpq⟩; cases hpq
          exact ⟨hp, show f m q.1 ∈ V by rw [← preBandProj_mk_succ f m q hp]; exact hpV⟩
        · change preBandProj f (m + 1) ⟨⟨m, q⟩, hq⟩ ∈ V; rwa [preBandProj_mk_succ f m q hq]
      rw [heq]; exact (hOpenPre.preimage continuous_sigmaMk).inter
        (hV.preimage ((f m).continuous.comp continuous_fst))
    · have heq : Sigma.mk m ⁻¹' (Subtype.val '' (preBandProj f k ⁻¹' V)) = ∅ := by
        ext q; exact ⟨fun ⟨⟨p, hp⟩, _, hpq⟩ ↦ by
          cases hpq; exact (eq_or_succ_eq_of_mem_preimage_band f k hp).elim hm hm', False.elim⟩
      rw [heq]; exact isOpen_empty

private lemma preBandProj_respects_rel (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℤ)
    {a b : DoubleTelescopePre X} (hab : (DoubleTelescopeSetoid f).r a b)
    (ha : a ∈ DoubleMappingTelescope.mk f ⁻¹' telescopeBand f k)
    (hb : b ∈ DoubleMappingTelescope.mk f ⁻¹' telescopeBand f k) :
    preBandProj f k ⟨a, ha⟩ = preBandProj f k ⟨b, hb⟩ := by
  induction hab with
  | rel _ _ h =>
    rcases h with ⟨i, x, rfl, rfl⟩
    have hi : i + 1 = k := (eq_or_succ_eq_of_mem_preimage_band f k ha).resolve_left
      (by rintro rfl; simp [telescopeBand] at ha)
    subst hi
    exact (preBandProj_mk_succ f i (x, 1) ha).trans
      (preBandProj_mk_self f (i + 1) (f i x, 0) hb).symm
  | refl _ => rfl
  | symm _ _ _ ih => exact (ih hb ha).symm
  | trans a' b' _ hab' _ ih1 ih2 =>
    have hb' : b' ∈ DoubleMappingTelescope.mk f ⁻¹' telescopeBand f k := by
      change doubleTelescopePreHeight b' ∈ Ioo ((k : ℝ) - 1) ((k : ℝ) + 1)
      rw [← doubleTelescopePreHeight_respects_rel f a' b' hab']; exact ha
    exact (ih1 ha hb').trans (ih2 hb' hb)

private lemma out_mem_preimage_band (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℤ)
    (z : telescopeBand f k) :
    Quotient.out z.val ∈ DoubleMappingTelescope.mk f ⁻¹' telescopeBand f k := by
  change DoubleMappingTelescope.mk f (Quotient.out z.val) ∈ telescopeBand f k
  have hout : DoubleMappingTelescope.mk f (Quotient.out z.val) = z.val := Quotient.out_eq z.val
  exact hout.symm ▸ z.property

private def bandProj (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℤ) : C(telescopeBand f k, X k) where
  toFun z := preBandProj f k ⟨Quotient.out z.val, out_mem_preimage_band f k z⟩
  continuous_toFun :=
    ((DoubleMappingTelescope.isQuotientMap_mk f).restrictPreimage_isOpen
      (isOpen_telescopeBand f k)).continuous_iff.mpr ((continuous_preBandProj f k).congr fun p ↦
        (preBandProj_respects_rel f k
          (Quotient.exact (Quotient.out_eq (DoubleMappingTelescope.mk f p.val))) _ p.property).symm)

private lemma bandProj_mk_self (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℤ) (x : X k) (t : I)
    (hz : DoubleMappingTelescope.mk f ⟨k, (x, t)⟩ ∈ telescopeBand f k) :
    bandProj f k ⟨DoubleMappingTelescope.mk f ⟨k, (x, t)⟩, hz⟩ = x :=
  (preBandProj_respects_rel f k
    (Quotient.exact (Quotient.out_eq (DoubleMappingTelescope.mk f ⟨k, (x, t)⟩))) _ hz).trans
    (preBandProj_mk_self f k (x, t) hz)

private lemma bandProj_mk_pred (f : ∀ k : ℤ, C(X k, X (k + 1))) (m k : ℤ) (hm : m + 1 = k)
    (y : X m) (t : I) (hz : DoubleMappingTelescope.mk f ⟨m, (y, t)⟩ ∈ telescopeBand f k) :
    bandProj f k ⟨DoubleMappingTelescope.mk f ⟨m, (y, t)⟩, hz⟩ = hm ▸ f m y := by
  subst hm
  exact (preBandProj_respects_rel f (m + 1)
    (Quotient.exact (Quotient.out_eq (DoubleMappingTelescope.mk f ⟨m, (y, t)⟩))) _ hz).trans
    (preBandProj_mk_succ f m (y, t) hz)

private lemma mk_bandProj_eq (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℤ)
    (z : DoubleMappingTelescope f) (hlo : (k : ℝ) ≤ doubleTelescopeHeight f z)
    (hhi : doubleTelescopeHeight f z < (k : ℝ) + 1) :
    DoubleMappingTelescope.mk f
      ⟨k, (bandProj f k ⟨z, show z ∈ telescopeBand f k from ⟨by linarith, hhi⟩⟩,
        ⟨doubleTelescopeHeight f z - (k : ℝ), sub_nonneg.mpr hlo,
          (sub_lt_iff_lt_add'.mpr hhi).le⟩)⟩ = z := by
  obtain ⟨⟨m, y, t⟩, rfl⟩ := DoubleMappingTelescope.mk_surjective f z
  have hlo' : (k : ℝ) ≤ (m : ℝ) + (t : ℝ) := hlo
  have hhi' : (m : ℝ) + (t : ℝ) < (k : ℝ) + 1 := hhi
  rcases lt_or_eq_of_le t.property.2 with ht1 | ht1
  · have hmk : m = k := by
      have : m < k + 1 := by exact_mod_cast (by linarith [t.property.1] : (m : ℝ) < k + 1)
      have : k < m + 1 := by exact_mod_cast (by linarith : (k : ℝ) < m + 1)
      omega
    subst hmk; rw [bandProj_mk_self f m y t _]
    exact congrArg (fun s : I ↦ DoubleMappingTelescope.mk f ⟨m, (y, s)⟩) (by ext; simp)
  · obtain rfl : t = 1 := Subtype.ext ht1
    have hlo1 : (k : ℝ) ≤ (m : ℝ) + 1 := by simpa using hlo'
    have hhi1 : (m : ℝ) + 1 < (k : ℝ) + 1 := by simpa using hhi'
    have hmk : m + 1 = k := by
      have : k ≤ m + 1 := by exact_mod_cast hlo1
      have : m + 1 < k + 1 := by exact_mod_cast hhi1
      omega
    subst hmk; rw [bandProj_mk_pred f m (m + 1) rfl y 1 _]
    exact (congrArg (fun s : I ↦ DoubleMappingTelescope.mk f ⟨m + 1, (f m y, s)⟩)
      (by ext; simp)).trans (DoubleMappingTelescope.mk_glue f m y).symm

/-- The image of the `k`-th stage inclusion in `DoubleMappingTelescope f` is the integer height
fiber `doubleTelescopeHeight f ⁻¹' {(k : ℝ)}`. -/
theorem range_doubleTelescopeIncl (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℤ) :
    range (doubleTelescopeIncl f k) = doubleTelescopeHeight f ⁻¹' {(k : ℝ)} := by
  ext z
  simp only [mem_range, mem_preimage, mem_singleton_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ doubleTelescopeHeight_incl f k x, fun hz ↦ ?_⟩
  have hzW : z ∈ telescopeBand f k := ⟨by rw [hz]; linarith, by rw [hz]; linarith⟩
  refine ⟨bandProj f k ⟨z, hzW⟩, ?_⟩
  have hrep := mk_bandProj_eq f k z (by linarith) (by linarith)
  have hzero : (⟨doubleTelescopeHeight f z - (k : ℝ),
      sub_nonneg.mpr (by linarith : (k : ℝ) ≤ doubleTelescopeHeight f z),
      (sub_lt_iff_lt_add'.mpr (by linarith : doubleTelescopeHeight f z < k + 1)).le⟩ : I) = 0 := by
    ext; simp [hz]
  rwa [hzero] at hrep

/-- Every stage inclusion `doubleTelescopeIncl f k : X k → DoubleMappingTelescope f` is a closed
embedding. -/
theorem isClosedEmbedding_doubleTelescopeIncl (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℤ) :
    IsClosedEmbedding (doubleTelescopeIncl f k) := by
  have hmem (x : X k) : doubleTelescopeIncl f k x ∈ telescopeBand f k := by simp [telescopeBand]
  let ιBand : X k → telescopeBand f k := fun x ↦ ⟨doubleTelescopeIncl f k x, hmem x⟩
  have hLeft : LeftInverse (bandProj f k) ιBand := fun x ↦ bandProj_mk_self f k x 0 (hmem x)
  have hEmbBand : IsEmbedding ιBand := hLeft.isEmbedding (bandProj f k).continuous
    ((doubleTelescopeIncl f k).continuous.subtype_mk hmem)
  refine ⟨(isOpen_telescopeBand f k).isOpenEmbedding_subtypeVal.isEmbedding.comp hEmbBand, ?_⟩
  rw [range_doubleTelescopeIncl f k]
  exact isClosed_singleton.preimage (doubleTelescopeHeight f).continuous

/-- If every stage `X k` is Hausdorff, then `DoubleMappingTelescope f` is Hausdorff. -/
scoped instance instT2SpaceDoubleMappingTelescope [∀ k, T2Space (X k)]
    (f : ∀ k : ℤ, C(X k, X (k + 1))) : T2Space (DoubleMappingTelescope f) where
  t2 z₁ z₂ hne := by
    by_cases hh : doubleTelescopeHeight f z₁ = doubleTelescopeHeight f z₂
    · let k := ⌊doubleTelescopeHeight f z₁⌋
      have hlo₁ : (k : ℝ) ≤ doubleTelescopeHeight f z₁ := Int.floor_le _
      have hhi₁ : doubleTelescopeHeight f z₁ < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have hz₁ : z₁ ∈ telescopeBand f k := ⟨by linarith, hhi₁⟩
      have hz₂ : z₂ ∈ telescopeBand f k := ⟨by linarith [hh ▸ hlo₁], hh ▸ hhi₁⟩
      have hxne : bandProj f k ⟨z₁, hz₁⟩ ≠ bandProj f k ⟨z₂, hz₂⟩ := fun hxeq ↦ hne (by
        rw [← mk_bandProj_eq f k z₁ hlo₁ hhi₁, ← mk_bandProj_eq f k z₂ (hh ▸ hlo₁) (hh ▸ hhi₁)]
        exact congrArg (fun p : X k × I ↦ DoubleMappingTelescope.mk f ⟨k, p⟩)
          (Prod.ext hxeq (Subtype.ext (by simp [hh]))))
      obtain ⟨U₁, U₂, hU₁, hU₂, hx₁, hx₂, hdisj⟩ := t2_separation hxne
      exact ⟨Subtype.val '' (bandProj f k ⁻¹' U₁), Subtype.val '' (bandProj f k ⁻¹' U₂),
        (isOpen_telescopeBand f k).isOpenMap_subtypeVal _ (hU₁.preimage (bandProj f k).continuous),
        (isOpen_telescopeBand f k).isOpenMap_subtypeVal _ (hU₂.preimage (bandProj f k).continuous),
        ⟨⟨z₁, hz₁⟩, hx₁, rfl⟩, ⟨⟨z₂, hz₂⟩, hx₂, rfl⟩,
        (disjoint_image_iff Subtype.coe_injective).mpr (hdisj.preimage (bandProj f k))⟩
    · obtain ⟨U₁, U₂, hU₁, hU₂, hz₁, hz₂, hdisj⟩ := t2_separation hh
      exact ⟨doubleTelescopeHeight f ⁻¹' U₁, doubleTelescopeHeight f ⁻¹' U₂,
        hU₁.preimage (doubleTelescopeHeight f).continuous,
        hU₂.preimage (doubleTelescopeHeight f).continuous,
        hz₁, hz₂, hdisj.preimage (doubleTelescopeHeight f)⟩

private lemma joined_same_cylinder [∀ k, PathConnectedSpace (X k)]
    (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℤ) (r s : X k × I) :
    Joined (DoubleMappingTelescope.mk f ⟨k, r⟩) (DoubleMappingTelescope.mk f ⟨k, s⟩) := by
  have h0 : ∀ p : X k × I,
      Joined (DoubleMappingTelescope.mk f ⟨k, (p.1, 0)⟩) (DoubleMappingTelescope.mk f ⟨k, p⟩) :=
    fun p ↦ ⟨{
      toFun u := DoubleMappingTelescope.mk f ⟨k, (p.1, ⟨(u : ℝ) * (p.2 : ℝ),
        mul_nonneg u.property.1 p.2.property.1, by nlinarith [u.property.1, u.property.2,
            p.2.property.1, p.2.property.2]⟩)⟩
      continuous_toFun := (DoubleMappingTelescope.mk f).continuous.comp (continuous_sigmaMk.comp
        (continuous_const.prodMk ((continuous_subtypeVal.mul continuous_const).subtype_mk _)))
      source' := by simp
      target' := congrArg (fun t : I ↦ DoubleMappingTelescope.mk f ⟨k, (p.1, t)⟩)
        (Subtype.ext (by simp)) }⟩
  exact (h0 r).symm.trans (((PathConnectedSpace.joined r.1 s.1).map
    (doubleTelescopeIncl f k).continuous).trans (h0 s))

private lemma joined_mk_add_nat [∀ k, PathConnectedSpace (X k)]
    (f : ∀ k : ℤ, C(X k, X (k + 1))) (d : ℕ) : ∀ (k : ℤ) (p : X k × I) (q : X (k + d) × I),
      Joined (DoubleMappingTelescope.mk f ⟨k, p⟩) (DoubleMappingTelescope.mk f ⟨k + d, q⟩) := by
  induction d with
  | zero =>
    intro k p q; have hk : k + (0 : ℕ) = k := by omega
    revert q; rw [hk]; exact joined_same_cylinder f k p
  | succ d ih =>
    intro k p q
    have hstep : Joined (DoubleMappingTelescope.mk f ⟨k, p⟩)
        (DoubleMappingTelescope.mk f ⟨k + 1, (f k p.1, 0)⟩) := by
      rw [← DoubleMappingTelescope.mk_glue f k p.1]; exact joined_same_cylinder f k p (p.1, 1)
    have hcast : k + 1 + (d : ℤ) = k + ((d + 1 : ℕ) : ℤ) := by omega
    refine hstep.trans ?_; revert q; rw [← hcast]; exact ih (k + 1) (f k p.1, 0)

/-- If every stage `X k` is path-connected, then `DoubleMappingTelescope f` is path-connected. -/
scoped instance instPathConnectedSpaceDoubleMappingTelescope [∀ k, PathConnectedSpace (X k)]
    (f : ∀ k : ℤ, C(X k, X (k + 1))) : PathConnectedSpace (DoubleMappingTelescope f) where
  nonempty := ⟨doubleTelescopeIncl f 0 (Classical.arbitrary (X 0))⟩
  joined z₁ z₂ := by
    obtain ⟨⟨k₁, p₁⟩, rfl⟩ := DoubleMappingTelescope.mk_surjective f z₁
    obtain ⟨⟨k₂, p₂⟩, rfl⟩ := DoubleMappingTelescope.mk_surjective f z₂
    rcases le_total k₁ k₂ with hle | hle
    · have hk : k₁ + ((k₂ - k₁).toNat : ℤ) = k₂ := by omega
      revert p₂; rw [← hk]; exact joined_mk_add_nat f (k₂ - k₁).toNat k₁ p₁
    · have hk : k₂ + ((k₁ - k₂).toNat : ℤ) = k₁ := by omega
      symm; revert p₁; rw [← hk]; exact joined_mk_add_nat f (k₁ - k₂).toNat k₂ p₂

end PointSet

/-! ### Part 2: Compact-image stage factorization -/

section CompactStagePush

variable {X : ℤ → Type u} [∀ k, TopologicalSpace (X k)]

private def stepPredParam (t s : I) : ℝ := (t : ℝ) + (s : ℝ) * max 0 (2 * (t : ℝ) - 1)

private lemma continuous_stepPredParam : Continuous (fun ts : I × I ↦ stepPredParam ts.1 ts.2) :=
  (continuous_subtypeVal.comp continuous_fst).add
    ((continuous_subtypeVal.comp continuous_snd).mul
      (continuous_const.max
        ((continuous_const.mul (continuous_subtypeVal.comp continuous_fst)).sub continuous_const)))

private def stepCurrInterval (t s : I) : I :=
  ⟨(t : ℝ) + (s : ℝ) * (1 - (t : ℝ)),
   add_nonneg t.property.1 (mul_nonneg s.property.1 (sub_nonneg.mpr t.property.2)),
   by nlinarith [t.property.1, t.property.2, s.property.1, s.property.2]⟩

private lemma continuous_stepCurrInterval :
    Continuous (fun ts : I × I ↦ stepCurrInterval ts.1 ts.2) :=
  ((continuous_subtypeVal.comp continuous_fst).add
    ((continuous_subtypeVal.comp continuous_snd).mul
      (continuous_const.sub (continuous_subtypeVal.comp continuous_fst)))).subtype_mk _

private def stepPredCylinder (f : ∀ k : ℤ, C(X k, X (k + 1))) (m : ℤ) :
    C(I × (X m × I), DoubleMappingTelescope f) where
  toFun p :=
    @ite _ (stepPredParam p.2.2 p.1 ≤ 1) (Classical.propDecidable _)
      (DoubleMappingTelescope.mk f
        ⟨m, (p.2.1, projIcc 0 1 zero_le_one (stepPredParam p.2.2 p.1))⟩)
      (DoubleMappingTelescope.mk f
        ⟨m + 1, (f m p.2.1, projIcc 0 1 zero_le_one (stepPredParam p.2.2 p.1 - 1))⟩)
  continuous_toFun := by
    classical
    have hu : Continuous (fun p : I × (X m × I) ↦ stepPredParam p.2.2 p.1) :=
      continuous_stepPredParam.comp ((continuous_snd.comp continuous_snd).prodMk continuous_fst)
    refine Continuous.if_le
      ((DoubleMappingTelescope.mk f).continuous.comp (continuous_sigmaMk.comp
        ((continuous_fst.comp continuous_snd).prodMk (continuous_projIcc.comp hu))))
      ((DoubleMappingTelescope.mk f).continuous.comp (continuous_sigmaMk.comp
        (((f m).continuous.comp (continuous_fst.comp continuous_snd)).prodMk
          (continuous_projIcc.comp (hu.sub continuous_const)))))
      hu continuous_const fun p hp ↦ ?_
    change stepPredParam p.2.2 p.1 = 1 at hp
    have h1 : projIcc 0 1 zero_le_one (1 : ℝ) = (1 : I) :=
      projIcc_of_right_le zero_le_one le_rfl
    have h0 : projIcc 0 1 zero_le_one (0 : ℝ) = (0 : I) :=
      projIcc_of_le_left zero_le_one le_rfl
    rw [hp, sub_self, h1, h0]; exact DoubleMappingTelescope.mk_glue f m p.2.1

private def preStepCylinder (f : ∀ k : ℤ, C(X k, X (k + 1))) (a m : ℤ) :
    C(I × (X m × I), DoubleMappingTelescope f) :=
  if _ : m = a then
    ⟨fun p ↦ DoubleMappingTelescope.mk f ⟨m, (p.2.1, stepCurrInterval p.2.2 p.1)⟩,
     (DoubleMappingTelescope.mk f).continuous.comp (continuous_sigmaMk.comp
       ((continuous_fst.comp continuous_snd).prodMk (continuous_stepCurrInterval.comp
         ((continuous_snd.comp continuous_snd).prodMk continuous_fst))))⟩
  else if _ : m + 1 = a then stepPredCylinder f m
  else ⟨fun p ↦ DoubleMappingTelescope.mk f ⟨m, p.2⟩,
    (DoubleMappingTelescope.mk f).continuous.comp (continuous_sigmaMk.comp continuous_snd)⟩

private lemma preStepCylinder_respects_rel (f : ∀ k : ℤ, C(X k, X (k + 1))) (a : ℤ) (s : I)
    {p q : DoubleTelescopePre X} (hpq : (DoubleTelescopeSetoid f).r p q) :
    preStepCylinder f a p.1 (s, p.2) = preStepCylinder f a q.1 (s, q.2) := by
  classical
  have h1 : projIcc 0 1 zero_le_one (1 : ℝ) = (1 : I) := projIcc_of_right_le zero_le_one le_rfl
  have h0 : projIcc 0 1 zero_le_one (0 : ℝ) = (0 : I) := projIcc_of_le_left zero_le_one le_rfl
  induction hpq with
  | rel _ _ h =>
    rcases h with ⟨i, x, rfl, rfl⟩
    by_cases hi1 : i = a
    · subst hi1
      have hne1 : i + 1 ≠ i := by omega
      have hne2 : i + 1 + 1 ≠ i := by omega
      simp only [preStepCylinder, ↓reduceDIte, hne1, hne2, ContinuousMap.coe_mk]
      rw [show stepCurrInterval 1 s = 1 by ext; simp [stepCurrInterval]]
      exact DoubleMappingTelescope.mk_glue f i x
    · by_cases hi2 : i + 1 = a
      · simp only [preStepCylinder, stepPredCylinder, hi1, hi2, ↓reduceDIte, ContinuousMap.coe_mk]
        have hr : stepPredParam 1 s = 1 + (s : ℝ) := by simp [stepPredParam]; ring
        have hcurr0 : stepCurrInterval 0 s = s := by ext; simp [stepCurrInterval]
        rw [hr, hcurr0]
        split_ifs with hle
        · obtain rfl : s = 0 := Subtype.ext (by linarith [s.property.1] : (s : ℝ) = 0)
          simp only [Icc.coe_zero, add_zero, h1]; exact DoubleMappingTelescope.mk_glue f i x
        · rw [show 1 + (s : ℝ) - 1 = (s : ℝ) by ring, projIcc_val]
      · by_cases hi3 : i + 1 + 1 = a
        · simp only [preStepCylinder, stepPredCylinder, hi1, hi2, hi3, ↓reduceDIte,
            ContinuousMap.coe_mk]
          have hr0 : stepPredParam 0 s = 0 := by simp [stepPredParam]
          rw [hr0, ite_eq_left_iff.mpr fun h ↦ absurd zero_le_one h, h0]
          exact DoubleMappingTelescope.mk_glue f i x
        · simp only [preStepCylinder, hi1, hi2, hi3, ↓reduceDIte, ContinuousMap.coe_mk]
          exact DoubleMappingTelescope.mk_glue f i x
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private def stepHomotopy (f : ∀ k : ℤ, C(X k, X (k + 1))) (a : ℤ) :
    C(I × DoubleMappingTelescope f, DoubleMappingTelescope f) where
  toFun sz := Quotient.liftOn sz.2 (fun p ↦ preStepCylinder f a p.1 (sz.1, p.2))
    (fun _ _ hpq ↦ preStepCylinder_respects_rel f a sz.1 hpq)
  continuous_toFun := by
    refine (DoubleMappingTelescope.isQuotientMap_mk f).continuous_lift_prod_right ?_
    have hG : Continuous (fun p : (Σ m : ℤ, (X m × I) × I) ↦
        preStepCylinder f a p.1 (p.2.2, p.2.1)) :=
      continuous_sigma fun m ↦ (preStepCylinder f a m).continuous.comp continuous_swap
    exact (hG.comp Homeomorph.sigmaProdDistrib.continuous).comp continuous_swap

private lemma stepHomotopy_zero (f : ∀ k : ℤ, C(X k, X (k + 1))) (a : ℤ)
    (z : DoubleMappingTelescope f) : stepHomotopy f a (0, z) = z := by
  classical
  obtain ⟨⟨m, x, t⟩, rfl⟩ := DoubleMappingTelescope.mk_surjective f z
  change preStepCylinder f a m (0, (x, t)) = DoubleMappingTelescope.mk f ⟨m, (x, t)⟩
  by_cases hm : m = a
  · subst hm; simp [preStepCylinder, show stepCurrInterval t 0 = t by ext; simp [stepCurrInterval]]
  · by_cases hm' : m + 1 = a
    · simp [preStepCylinder, stepPredCylinder, hm, hm',
        show stepPredParam t 0 = (t : ℝ) by simp [stepPredParam], t.property.2]
    · simp [preStepCylinder, hm, hm']

private lemma stepHomotopy_one_height_bounds (f : ∀ k : ℤ, C(X k, X (k + 1))) (a : ℤ) {B : ℝ}
    (hB : (a : ℝ) + 1 ≤ B) {z : DoubleMappingTelescope f}
    (hlo : (a : ℝ) ≤ doubleTelescopeHeight f z) (hhi : doubleTelescopeHeight f z ≤ B) :
    (a : ℝ) + 1 ≤ doubleTelescopeHeight f (stepHomotopy f a (1, z)) ∧
      doubleTelescopeHeight f (stepHomotopy f a (1, z)) ≤ B := by
  classical
  obtain ⟨⟨m, x, t⟩, rfl⟩ := DoubleMappingTelescope.mk_surjective f z
  simp only [doubleTelescopeHeight_mk] at hlo hhi
  change (a : ℝ) + 1 ≤ doubleTelescopeHeight f (preStepCylinder f a m (1, (x, t))) ∧
    doubleTelescopeHeight f (preStepCylinder f a m (1, (x, t))) ≤ B
  by_cases hm : m = a
  · subst hm
    simp only [preStepCylinder, ↓reduceDIte, ContinuousMap.coe_mk,
      show stepCurrInterval t 1 = 1 by ext; simp [stepCurrInterval],
      doubleTelescopeHeight_mk, Icc.coe_one]
    exact ⟨le_rfl, hB⟩
  · by_cases hm' : m + 1 = a
    · obtain rfl : t = 1 := Subtype.ext (show (t : ℝ) = 1 from le_antisymm t.property.2 (by
        have : (m : ℝ) + 1 = (a : ℝ) := by exact_mod_cast hm'
        linarith))
      have hr : stepPredParam 1 1 = 2 := by norm_num [stepPredParam]
      have h1 : projIcc 0 1 zero_le_one (1 : ℝ) = (1 : I) := projIcc_of_right_le zero_le_one le_rfl
      simp only [preStepCylinder, stepPredCylinder, hm, hm', ↓reduceDIte, ContinuousMap.coe_mk, hr]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num), show (2 : ℝ) - 1 = 1 by ring,
        h1, doubleTelescopeHeight_mk, hm', Icc.coe_one]
      exact ⟨le_rfl, hB⟩
    · have hma : a + 1 ≤ m := by
        have : a ≤ m + 1 := by exact_mod_cast (by linarith [t.property.2] : (a : ℝ) ≤ (m : ℝ) + 1)
        omega
      simp only [preStepCylinder, hm, hm', ↓reduceDIte, ContinuousMap.coe_mk,
        doubleTelescopeHeight_mk]
      exact ⟨by linarith [t.property.1, (show (a : ℝ) + 1 ≤ (m : ℝ) by exact_mod_cast hma)], hhi⟩

private lemma exists_homotopic_incl_of_height_interval {L : Type v} [TopologicalSpace L]
    (f : ∀ k : ℤ, C(X k, X (k + 1))) (d : ℕ) :
    ∀ (a : ℤ) (h : C(L, DoubleMappingTelescope f)),
      (∀ l : L, (a : ℝ) ≤ doubleTelescopeHeight f (h l) ∧
        doubleTelescopeHeight f (h l) ≤ (a : ℝ) + (d : ℝ)) →
      ∃ g : C(L, X (a + d)), h.Homotopic ((doubleTelescopeIncl f (a + d)).comp g) := by
  induction d with
  | zero =>
    intro a h hh; have ha0 : a + (0 : ℕ) = a := by omega
    rw [ha0]
    have hrange : ∀ l : L, h l ∈ range (doubleTelescopeIncl f a) := fun l ↦ by
      rw [range_doubleTelescopeIncl f a, mem_preimage, mem_singleton_iff]
      linarith [(hh l).1, (hh l).2, show ((0 : ℕ) : ℝ) = 0 from Nat.cast_zero]
    choose g₀ hg₀ using hrange
    have hg_cont : Continuous g₀ :=
      (isClosedEmbedding_doubleTelescopeIncl f a).isEmbedding.continuous_iff.mpr
        (h.continuous.congr fun l ↦ (hg₀ l).symm)
    have heq : (doubleTelescopeIncl f a).comp ⟨g₀, hg_cont⟩ = h := by ext l; exact hg₀ l
    exact ⟨⟨g₀, hg_cont⟩, by rw [heq]⟩
  | succ d ih =>
    intro a h hh
    let h' : C(L, DoubleMappingTelescope f) :=
      (stepHomotopy f a).comp ((ContinuousMap.const L (1 : I)).prodMk h)
    let H : h.Homotopy h' :=
      { toFun p := stepHomotopy f a (p.1, h p.2)
        continuous_toFun := (stepHomotopy f a).continuous.comp
          (continuous_fst.prodMk (h.continuous.comp continuous_snd))
        map_zero_left l := stepHomotopy_zero f a (h l)
        map_one_left _ := rfl }
    have hh' : ∀ l : L, ((a + 1 : ℤ) : ℝ) ≤ doubleTelescopeHeight f (h' l) ∧
        doubleTelescopeHeight f (h' l) ≤ ((a + 1 : ℤ) : ℝ) + (d : ℝ) := fun l ↦ by
      have ⟨h1, h2⟩ := hh l
      have hB : (a : ℝ) + 1 ≤ ((a + 1 : ℤ) : ℝ) + (d : ℝ) := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) d]
      have h2' : doubleTelescopeHeight f (h l) ≤ ((a + 1 : ℤ) : ℝ) + (d : ℝ) := by
        push_cast at h2 ⊢; linarith
      have ⟨hb1, hb2⟩ := stepHomotopy_one_height_bounds f a hB h1 h2'
      exact ⟨by push_cast; exact hb1, hb2⟩
    obtain ⟨g, hhom⟩ := ih (a + 1) h' hh'
    have hidx : a + 1 + (d : ℤ) = a + ((d + 1 : ℕ) : ℤ) := by omega
    revert g hhom; rw [hidx]; exact fun g hhom ↦ ⟨g, ContinuousMap.Homotopic.trans ⟨H⟩ hhom⟩

/-- **Compact-image stage factorization (with prescribed lower bound)**: for compact `L`,
`h : C(L, DoubleMappingTelescope f)`, and `n₀ : ℤ`, there exist `N ≥ n₀` and `g : C(L, X N)` with
`h.Homotopic ((doubleTelescopeIncl f N).comp g)`. -/
theorem exists_homotopic_doubleTelescopeIncl_comp_of_le
    {L : Type v} [TopologicalSpace L] [CompactSpace L]
    (f : ∀ k : ℤ, C(X k, X (k + 1))) (h : C(L, DoubleMappingTelescope f)) (n₀ : ℤ) :
    ∃ N : ℤ, n₀ ≤ N ∧ ∃ g : C(L, X N), h.Homotopic ((doubleTelescopeIncl f N).comp g) := by
  by_cases hL : Nonempty L
  · have hcomp : IsCompact (range (fun l : L ↦ doubleTelescopeHeight f (h l))) :=
      isCompact_range ((doubleTelescopeHeight f).continuous.comp h.continuous)
    obtain ⟨lo, hlo⟩ := hcomp.bddBelow; obtain ⟨hi, hhi⟩ := hcomp.bddAbove
    let a : ℤ := ⌊lo⌋; let N : ℤ := max n₀ (max a ⌈hi⌉)
    have hhiN : hi ≤ (N : ℝ) :=
      (Int.le_ceil hi).trans (by exact_mod_cast (le_max_right _ _).trans (le_max_right _ _))
    let d : ℕ := (N - a).toNat
    have had : a + (d : ℤ) = N := by
      have : a ≤ N := (le_max_left _ _).trans (le_max_right _ _); omega
    have hbounds : ∀ l : L, (a : ℝ) ≤ doubleTelescopeHeight f (h l) ∧
        doubleTelescopeHeight f (h l) ≤ (a : ℝ) + (d : ℝ) := fun l ↦
      ⟨(Int.floor_le lo).trans (hlo (mem_range_self l)), by
        have hle : doubleTelescopeHeight f (h l) ≤ (N : ℝ) := (hhi (mem_range_self l)).trans hhiN
        have hcast : (a : ℝ) + (d : ℝ) = (N : ℝ) := by exact_mod_cast had
        linarith⟩
    have hn₀ : n₀ ≤ N := le_max_left _ _
    exact ⟨a + d, by omega, exists_homotopic_incl_of_height_interval f d a h hbounds⟩
  · have hempty : IsEmpty L := not_nonempty_iff.mp hL
    exact ⟨n₀, le_rfl, ⟨fun l ↦ hempty.elim l, continuous_of_discreteTopology⟩,
      ⟨{ toFun := fun p ↦ hempty.elim p.2, continuous_toFun := continuous_of_discreteTopology,
         map_zero_left := fun l ↦ hempty.elim l, map_one_left := fun l ↦ hempty.elim l }⟩⟩

/-- **Compact-image stage factorization**: every continuous map from compact `L` into
`DoubleMappingTelescope f` is homotopic to a map factoring through some stage `X N`. -/
theorem exists_homotopic_doubleTelescopeIncl_comp
    {L : Type v} [TopologicalSpace L] [CompactSpace L]
    (f : ∀ k : ℤ, C(X k, X (k + 1))) (h : C(L, DoubleMappingTelescope f)) :
    ∃ (N : ℤ) (g : C(L, X N)), h.Homotopic ((doubleTelescopeIncl f N).comp g) := by
  obtain ⟨N, _, g, hhom⟩ := exists_homotopic_doubleTelescopeIncl_comp_of_le f h 0
  exact ⟨N, g, hhom⟩

end CompactStagePush

/-! ### Part 3: Coherent base rays and homeomorphism to `ℝ` -/

section BaseRay

variable {X : ℤ → Type u} [∀ k, TopologicalSpace (X k)]

private def rawTelescopeRay (f : ∀ k : ℤ, C(X k, X (k + 1))) (x₀ : ∀ k, X k) (r : ℝ) :
    DoubleMappingTelescope f :=
  DoubleMappingTelescope.mk f ⟨⌊r⌋, (x₀ ⌊r⌋, ⟨r - (⌊r⌋ : ℝ), sub_nonneg.mpr (Int.floor_le r),
    (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one r)).le⟩)⟩

private lemma mk_ray_congr (f : ∀ k : ℤ, C(X k, X (k + 1))) (x₀ : ∀ k, X k)
    {m₁ m₂ : ℤ} (hm : m₁ = m₂) {t₁ t₂ : I} (ht : (t₁ : ℝ) = (t₂ : ℝ)) :
    DoubleMappingTelescope.mk f ⟨m₁, (x₀ m₁, t₁)⟩ =
      DoubleMappingTelescope.mk f ⟨m₂, (x₀ m₂, t₂)⟩ := by subst hm; rw [Subtype.ext ht]

private lemma continuous_rayPiece (f : ∀ k : ℤ, C(X k, X (k + 1))) (x₀ : ∀ k, X k) (m : ℤ) :
    Continuous (fun r : ℝ ↦
      DoubleMappingTelescope.mk f ⟨m, (x₀ m, projIcc 0 1 zero_le_one (r - (m : ℝ)))⟩) :=
  (DoubleMappingTelescope.mk f).continuous.comp (continuous_sigmaMk.comp
    (continuous_const.prodMk (continuous_projIcc.comp (continuous_id.sub continuous_const))))

private lemma rawTelescopeRay_eq_of_floor (f : ∀ k : ℤ, C(X k, X (k + 1))) (x₀ : ∀ k, X k)
    {r : ℝ} {m : ℤ} (hm : ⌊r⌋ = m) :
    DoubleMappingTelescope.mk f ⟨m, (x₀ m, projIcc 0 1 zero_le_one (r - (m : ℝ)))⟩ =
      rawTelescopeRay f x₀ r := by
  dsimp only [rawTelescopeRay]
  have hr0 : 0 ≤ r - (m : ℝ) := by rw [← hm]; exact sub_nonneg.mpr (Int.floor_le r)
  have hr1 : r - (m : ℝ) ≤ 1 := by
    rw [← hm]; exact (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one r)).le
  have hval : (projIcc 0 1 zero_le_one (r - (m : ℝ)) : ℝ) = r - (⌊r⌋ : ℝ) := by
    rw [congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨hr0, hr1⟩), hm]
  exact mk_ray_congr f x₀ hm.symm hval

private lemma continuous_rawTelescopeRay (f : ∀ k : ℤ, C(X k, X (k + 1))) (x₀ : ∀ k, X k)
    (hx₀ : ∀ k : ℤ, f k (x₀ k) = x₀ (k + 1)) : Continuous (rawTelescopeRay f x₀) := by
  classical
  refine continuous_iff_continuousAt.mpr fun r₀ ↦ ?_
  let k := ⌊r₀⌋
  rcases lt_or_eq_of_le (Int.floor_le r₀ : (k : ℝ) ≤ r₀) with hlt | heq
  · refine (continuous_rayPiece f x₀ k).continuousAt.congr (Filter.eventually_of_mem
      (Ioo_mem_nhds hlt (Int.lt_floor_add_one r₀)) fun r hr ↦
        rawTelescopeRay_eq_of_floor f x₀ (Int.floor_eq_iff.mpr ⟨hr.1.le, hr.2⟩))
  · let ψ : ℝ → DoubleMappingTelescope f := fun r ↦
      if r ≤ (k : ℝ) then
        DoubleMappingTelescope.mk f
          ⟨k - 1, (x₀ (k - 1), projIcc 0 1 zero_le_one (r - ((k - 1 : ℤ) : ℝ)))⟩
      else DoubleMappingTelescope.mk f ⟨k, (x₀ k, projIcc 0 1 zero_le_one (r - (k : ℝ)))⟩
    have hglue : DoubleMappingTelescope.mk f
        ⟨k - 1, (x₀ (k - 1), projIcc 0 1 zero_le_one ((k : ℝ) - ((k - 1 : ℤ) : ℝ)))⟩ =
      DoubleMappingTelescope.mk f ⟨k, (x₀ k, projIcc 0 1 zero_le_one ((k : ℝ) - (k : ℝ)))⟩ := by
      have h1 : projIcc 0 1 zero_le_one (1 : ℝ) = (1 : I) := projIcc_of_right_le zero_le_one le_rfl
      have h0 : projIcc 0 1 zero_le_one (0 : ℝ) = (0 : I) := projIcc_of_le_left zero_le_one le_rfl
      rw [show (k : ℝ) - ((k - 1 : ℤ) : ℝ) = 1 by push_cast; ring, sub_self, h1, h0,
        DoubleMappingTelescope.mk_glue f (k - 1) (x₀ (k - 1)), hx₀ (k - 1)]
      exact mk_ray_congr f x₀ (by omega) rfl
    have hψ : Continuous ψ :=
      Continuous.if_le (continuous_rayPiece f x₀ (k - 1)) (continuous_rayPiece f x₀ k)
        continuous_id continuous_const fun r hr ↦ by rw [hr]; exact hglue
    have hnhds : Ioo ((k : ℝ) - 1) ((k : ℝ) + 1) ∈ 𝓝 r₀ :=
      Ioo_mem_nhds (by linarith) (by linarith)
    refine hψ.continuousAt.congr (Filter.eventually_of_mem hnhds fun r hr ↦ ?_)
    dsimp only [ψ]
    rcases lt_or_ge r (k : ℝ) with hlt_k | hge_k
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt_k.le h]
      exact rawTelescopeRay_eq_of_floor f x₀
        (Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hr.1], by push_cast; linarith⟩)
    · rcases eq_or_lt_of_le hge_k with rfl | hgt_k
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, hglue]
        exact rawTelescopeRay_eq_of_floor f x₀ (Int.floor_intCast k)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt_k.not_ge]
        exact rawTelescopeRay_eq_of_floor f x₀ (Int.floor_eq_iff.mpr ⟨hgt_k.le, hr.2⟩)

/-- Continuous base ray `ℝ → DoubleMappingTelescope f` associated to coherent basepoints
`x₀ : ∀ k, X k` satisfying `f k (x₀ k) = x₀ (k + 1)`. -/
def doubleTelescopeRay (f : ∀ k : ℤ, C(X k, X (k + 1))) (x₀ : ∀ k, X k)
    (hx₀ : ∀ k : ℤ, f k (x₀ k) = x₀ (k + 1)) : C(ℝ, DoubleMappingTelescope f) :=
  ⟨rawTelescopeRay f x₀, continuous_rawTelescopeRay f x₀ hx₀⟩

theorem doubleTelescopeRay_apply (f : ∀ k : ℤ, C(X k, X (k + 1))) (x₀ : ∀ k, X k)
    (hx₀ : ∀ k : ℤ, f k (x₀ k) = x₀ (k + 1)) (r : ℝ) :
    doubleTelescopeRay f x₀ hx₀ r = DoubleMappingTelescope.mk f
      ⟨⌊r⌋, (x₀ ⌊r⌋, ⟨r - (⌊r⌋ : ℝ), sub_nonneg.mpr (Int.floor_le r),
        (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one r)).le⟩)⟩ := (rfl)

@[simp, grind =]
theorem doubleTelescopeHeight_ray (f : ∀ k : ℤ, C(X k, X (k + 1))) (x₀ : ∀ k, X k)
    (hx₀ : ∀ k : ℤ, f k (x₀ k) = x₀ (k + 1)) (r : ℝ) :
    doubleTelescopeHeight f (doubleTelescopeRay f x₀ hx₀ r) = r := by
  simp [doubleTelescopeRay_apply]

/-- Canonical homeomorphism `ℝ ≃ₜ range (doubleTelescopeRay f x₀ hx₀)` with inverse induced by
`doubleTelescopeHeight f`. -/
def doubleTelescopeRayHomeomorph (f : ∀ k : ℤ, C(X k, X (k + 1))) (x₀ : ∀ k, X k)
    (hx₀ : ∀ k : ℤ, f k (x₀ k) = x₀ (k + 1)) :
    ℝ ≃ₜ range (doubleTelescopeRay f x₀ hx₀) where
  toFun r := ⟨doubleTelescopeRay f x₀ hx₀ r, mem_range_self r⟩
  invFun z := doubleTelescopeHeight f z.val
  left_inv r := doubleTelescopeHeight_ray f x₀ hx₀ r
  right_inv := fun ⟨_, ⟨r, rfl⟩⟩ ↦ Subtype.ext (congrArg (doubleTelescopeRay f x₀ hx₀)
    (doubleTelescopeHeight_ray f x₀ hx₀ r))
  continuous_toFun := (doubleTelescopeRay f x₀ hx₀).continuous.subtype_mk _
  continuous_invFun := (doubleTelescopeHeight f).continuous.comp continuous_subtypeVal

@[simp]
theorem doubleTelescopeRayHomeomorph_apply_coe (f : ∀ k : ℤ, C(X k, X (k + 1))) (x₀ : ∀ k, X k)
    (hx₀ : ∀ k : ℤ, f k (x₀ k) = x₀ (k + 1)) (r : ℝ) :
    (doubleTelescopeRayHomeomorph f x₀ hx₀ r : DoubleMappingTelescope f) =
      doubleTelescopeRay f x₀ hx₀ r := (rfl)

@[simp]
theorem doubleTelescopeRayHomeomorph_symm_apply (f : ∀ k : ℤ, C(X k, X (k + 1))) (x₀ : ∀ k, X k)
    (hx₀ : ∀ k : ℤ, f k (x₀ k) = x₀ (k + 1)) (z : range (doubleTelescopeRay f x₀ hx₀)) :
    (doubleTelescopeRayHomeomorph f x₀ hx₀).symm z = doubleTelescopeHeight f z.val := (rfl)

/-- When every `X k` is Hausdorff, `range (doubleTelescopeRay f x₀ hx₀)` is closed. -/
theorem isClosed_range_doubleTelescopeRay [∀ k, T2Space (X k)]
    (f : ∀ k : ℤ, C(X k, X (k + 1))) (x₀ : ∀ k, X k)
    (hx₀ : ∀ k : ℤ, f k (x₀ k) = x₀ (k + 1)) :
    IsClosed (range (doubleTelescopeRay f x₀ hx₀)) := by
  have heq : range (doubleTelescopeRay f x₀ hx₀) =
      {z | doubleTelescopeRay f x₀ hx₀ (doubleTelescopeHeight f z) = z} := by
    ext z; exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ congrArg (doubleTelescopeRay f x₀ hx₀)
      (doubleTelescopeHeight_ray f x₀ hx₀ r), fun hz ↦ ⟨doubleTelescopeHeight f z, hz⟩⟩
  rw [heq]; exact isClosed_eq
    ((doubleTelescopeRay f x₀ hx₀).continuous.comp (doubleTelescopeHeight f).continuous)
    continuous_id

/-- The image `range (doubleTelescopeRay f x₀ hx₀)` of any coherent base ray is contractible. -/
theorem contractibleSpace_range_doubleTelescopeRay (f : ∀ k : ℤ, C(X k, X (k + 1)))
    (x₀ : ∀ k, X k) (hx₀ : ∀ k : ℤ, f k (x₀ k) = x₀ (k + 1)) :
    ContractibleSpace (range (doubleTelescopeRay f x₀ hx₀)) :=
  (doubleTelescopeRayHomeomorph f x₀ hx₀).symm.contractibleSpace

end BaseRay

/-! ### Part 4: Classical CW complex structure and cellular dimension bounds -/

section CWStructure

private def prismSplitIsometry (d : ℕ) : (Fin (d + 1) → ℝ) ≃ᵢ (Fin d → ℝ) × (Fin 1 → ℝ) :=
  (Fin.appendIsometryOfEq (rfl : d + 1 = d + 1)).symm

private lemma prismSplitIsometry_zero (d : ℕ) : prismSplitIsometry d 0 = 0 := by
  ext <;> simp [prismSplitIsometry]

private lemma prismSplitIsometry_mem_ball {d : ℕ} {w : Fin (d + 1) → ℝ} (hw : w ∈ ball 0 1) :
    prismSplitIsometry d w ∈ (ball (0 : Fin d → ℝ) 1) ×ˢ (ball (0 : Fin 1 → ℝ) 1) := by
  rwa [ball_prod_same, ← Prod.zero_eq_mk, ← prismSplitIsometry_zero d, mem_ball,
    IsometryEquiv.dist_eq]

private lemma prismSplitIsometry_symm_mem_ball {d : ℕ} {p : (Fin d → ℝ) × (Fin 1 → ℝ)}
    (hu : p.1 ∈ ball 0 1) (hv : p.2 ∈ ball 0 1) :
    (prismSplitIsometry d).symm p ∈ ball 0 1 := by
  have hp : p ∈ ball (prismSplitIsometry d 0) 1 := by
    rw [prismSplitIsometry_zero d, Prod.zero_eq_mk, ← ball_prod_same]; exact ⟨hu, hv⟩
  rwa [mem_ball, ← (prismSplitIsometry d).symm_apply_apply 0, IsometryEquiv.dist_eq]

private lemma prismSplitIsometry_symm_mem_closedBall {d : ℕ} {p : (Fin d → ℝ) × (Fin 1 → ℝ)}
    (hu : p.1 ∈ closedBall 0 1) (hv : p.2 ∈ closedBall 0 1) :
    (prismSplitIsometry d).symm p ∈ closedBall 0 1 := by
  have hp : p ∈ closedBall (prismSplitIsometry d 0) 1 := by
    rw [prismSplitIsometry_zero d, Prod.zero_eq_mk, ← closedBall_prod_same]; exact ⟨hu, hv⟩
  rwa [mem_closedBall, ← (prismSplitIsometry d).symm_apply_apply 0, IsometryEquiv.dist_eq]

private def finOneToUnitInterval (v : Fin 1 → ℝ) : I := projIcc 0 1 zero_le_one ((v 0 + 1) / 2)

private lemma continuous_finOneToUnitInterval : Continuous finOneToUnitInterval :=
  continuous_projIcc.comp (((continuous_apply 0).add continuous_const).div_const 2)

private def realToFinOne (r : ℝ) : Fin 1 → ℝ := fun _ ↦ 2 * r - 1

private lemma continuous_realToFinOne : Continuous realToFinOne :=
  continuous_pi fun _ ↦ (continuous_const.mul continuous_id).sub continuous_const

private lemma finOneToUnitInterval_coe_of_mem_closedBall {v : Fin 1 → ℝ}
    (hv : v ∈ closedBall (0 : Fin 1 → ℝ) 1) : (finOneToUnitInterval v : ℝ) = (v 0 + 1) / 2 := by
  have hv' : |v 0| ≤ 1 := by
    simpa [mem_closedBall, dist_zero_right, Pi.norm_def, Finset.univ_unique,
      Real.norm_eq_abs] using hv
  rw [abs_le] at hv'
  exact congrArg Subtype.val
    (projIcc_of_mem zero_le_one ⟨by linarith [hv'.1], by linarith [hv'.2]⟩)

private lemma finOneToUnitInterval_mem_Ioo_of_mem_ball {v : Fin 1 → ℝ}
    (hv : v ∈ ball (0 : Fin 1 → ℝ) 1) : (finOneToUnitInterval v : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  rw [finOneToUnitInterval_coe_of_mem_closedBall (ball_subset_closedBall hv)]
  have hv' : |v 0| < 1 := by
    simpa [mem_ball, dist_zero_right, Pi.norm_def, Finset.univ_unique, Real.norm_eq_abs] using hv
  rw [abs_lt] at hv'; exact ⟨by linarith [hv'.1], by linarith [hv'.2]⟩

private lemma realToFinOne_mem_ball {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    realToFinOne r ∈ ball (0 : Fin 1 → ℝ) 1 := by
  simp only [mem_ball, dist_zero_right, Pi.norm_def, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sup_singleton, coe_nnNorm, Real.norm_eq_abs, realToFinOne]
  rw [abs_lt]; exact ⟨by linarith [hr.1], by linarith [hr.2]⟩

private lemma realToFinOne_mem_closedBall (t : I) :
    realToFinOne (t : ℝ) ∈ closedBall (0 : Fin 1 → ℝ) 1 := by
  simp only [mem_closedBall, dist_zero_right, Pi.norm_def, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sup_singleton, coe_nnNorm, Real.norm_eq_abs, realToFinOne]
  rw [abs_le]; exact ⟨by linarith [t.property.1], by linarith [t.property.2]⟩

private lemma finOneToUnitInterval_realToFinOne (t : I) :
    finOneToUnitInterval (realToFinOne (t : ℝ)) = t := by
  ext; rw [finOneToUnitInterval_coe_of_mem_closedBall (realToFinOne_mem_closedBall t)]
  simp only [realToFinOne]; ring

private lemma realToFinOne_finOneToUnitInterval {v : Fin 1 → ℝ}
    (hv : v ∈ ball (0 : Fin 1 → ℝ) 1) : realToFinOne (finOneToUnitInterval v : ℝ) = v := by
  ext j; rw [Fin.eq_zero j, finOneToUnitInterval_coe_of_mem_closedBall (ball_subset_closedBall hv)]
  simp only [realToFinOne]; ring

private lemma finOne_mem_sphere_iff (v : Fin 1 → ℝ) :
    v ∈ sphere (0 : Fin 1 → ℝ) 1 ↔ v 0 = -1 ∨ v 0 = 1 := by
  simp only [mem_sphere_iff_norm, sub_zero, Pi.norm_def, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sup_singleton, coe_nnNorm, Real.norm_eq_abs, abs_eq (zero_le_one' ℝ), or_comm]

private abbrev TelescopeCell (X : ℤ → Type u) [∀ k, TopologicalSpace (X k)]
    [∀ k, CWComplex (univ : Set (X k))] : ℕ → Type u
  | 0 => Σ k : ℤ, cell (univ : Set (X k)) 0
  | d + 1 => (Σ k : ℤ, cell (univ : Set (X k)) (d + 1)) ⊕ (Σ k : ℤ, cell (univ : Set (X k)) d)

variable {X : ℤ → Type u} [∀ k, TopologicalSpace (X k)] [∀ k, CWComplex (univ : Set (X k))]

private abbrev sliceRelCW (f : ∀ k : ℤ, C(X k, X (k + 1))) (k : ℤ) :
    RelCWComplex (range (doubleTelescopeIncl f k)) ∅ :=
  (isClosedEmbedding_doubleTelescopeIncl f k).relCWComplex image_univ (image_empty _)

private def sliceCellMap (f : ∀ k : ℤ, C(X k, X (k + 1))) (n : ℕ) (k : ℤ)
    (i : cell (univ : Set (X k)) n) : PartialEquiv (Fin n → ℝ) (DoubleMappingTelescope f) :=
  @RelCWComplex.map _ _ _ _ (sliceRelCW f k) n
    (((isClosedEmbedding_doubleTelescopeIncl f k).relCWComplexCellEquiv
      image_univ (image_empty _) n).symm i)

private lemma sliceCellMap_apply (f : ∀ k : ℤ, C(X k, X (k + 1))) (n : ℕ) (k : ℤ)
    (i : cell (univ : Set (X k)) n) (u : Fin n → ℝ) : sliceCellMap f n k i u =
      doubleTelescopeIncl f k (RelCWComplex.map (C := (univ : Set (X k))) n i u) := by
  unfold sliceCellMap; rw [IsClosedEmbedding.coe_map_relCWComplex, Equiv.apply_symm_apply]; rfl

private lemma sliceCellMap_image (f : ∀ k : ℤ, C(X k, X (k + 1))) (n : ℕ) (k : ℤ)
    (i : cell (univ : Set (X k)) n) (S : Set (Fin n → ℝ)) : sliceCellMap f n k i '' S =
      doubleTelescopeIncl f k '' (RelCWComplex.map (C := (univ : Set (X k))) n i '' S) := by
  simp only [← image_comp, Function.comp_def, sliceCellMap_apply]

private def prismTarget (f : ∀ k : ℤ, C(X k, X (k + 1))) (d : ℕ) (k : ℤ)
    (i : cell (univ : Set (X k)) d) : Set (DoubleMappingTelescope f) :=
  {z | doubleTelescopeHeight f z ∈ Ioo (k : ℝ) ((k : ℝ) + 1) ∧ ∀ hz : z ∈ telescopeBand f k,
    bandProj f k ⟨z, hz⟩ ∈ (RelCWComplex.map (C := (univ : Set (X k))) d i).target}

private lemma mem_band_of_mem_prismTarget (f : ∀ k : ℤ, C(X k, X (k + 1))) {d : ℕ} {k : ℤ}
    {i : cell (univ : Set (X k)) d} {z : DoubleMappingTelescope f}
    (hz : z ∈ prismTarget f d k i) : z ∈ telescopeBand f k := ⟨by linarith [hz.1.1], hz.1.2⟩

private def prismCellMap (f : ∀ k : ℤ, C(X k, X (k + 1))) (d : ℕ) (k : ℤ)
    (i : cell (univ : Set (X k)) d) :
    PartialEquiv (Fin (d + 1) → ℝ) (DoubleMappingTelescope f) where
  toFun w := let uv := prismSplitIsometry d w
    DoubleMappingTelescope.mk f
      ⟨k, (RelCWComplex.map (C := (univ : Set (X k))) d i uv.1, finOneToUnitInterval uv.2)⟩
  invFun z := @dite _ (z ∈ telescopeBand f k) (Classical.propDecidable _)
    (fun hz ↦ (prismSplitIsometry d).symm
      ((RelCWComplex.map (C := (univ : Set (X k))) d i).symm (bandProj f k ⟨z, hz⟩),
        realToFinOne (doubleTelescopeHeight f z - (k : ℝ)))) (fun _ ↦ 0)
  source := ball 0 1
  target := prismTarget f d k i
  map_source' w hw := by
    have huv := prismSplitIsometry_mem_ball hw
    have ht := finOneToUnitInterval_mem_Ioo_of_mem_ball huv.2
    refine ⟨⟨by rw [doubleTelescopeHeight_mk]; linarith [ht.1],
      by rw [doubleTelescopeHeight_mk]; linarith [ht.2]⟩, fun hz ↦ ?_⟩
    rw [bandProj_mk_self f k _ _ hz]
    exact (RelCWComplex.map (C := (univ : Set (X k))) d i).map_source
      (by rw [RelCWComplex.source_eq (C := (univ : Set (X k))) d i]; exact huv.1)
  map_target' z hz := by
    have hzW := mem_band_of_mem_prismTarget f hz
    simp only [hzW, ↓reduceDIte]
    refine prismSplitIsometry_symm_mem_ball ?_
      (realToFinOne_mem_ball ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩)
    rw [← RelCWComplex.source_eq (C := (univ : Set (X k))) d i]
    exact (RelCWComplex.map (C := (univ : Set (X k))) d i).map_target (hz.2 hzW)
  left_inv' w hw := by
    have huv := prismSplitIsometry_mem_ball hw
    have ht := finOneToUnitInterval_mem_Ioo_of_mem_ball huv.2
    have hzW : DoubleMappingTelescope.mk f
        ⟨k, (RelCWComplex.map (C := (univ : Set (X k))) d i (prismSplitIsometry d w).1,
          finOneToUnitInterval (prismSplitIsometry d w).2)⟩ ∈ telescopeBand f k :=
      ⟨by rw [doubleTelescopeHeight_mk]; linarith [ht.1],
       by rw [doubleTelescopeHeight_mk]; linarith [ht.2]⟩
    simp only [hzW, ↓reduceDIte, doubleTelescopeHeight_mk, add_sub_cancel_left]
    rw [bandProj_mk_self f k _ _ hzW,
      (RelCWComplex.map (C := (univ : Set (X k))) d i).left_inv
        (by rw [RelCWComplex.source_eq (C := (univ : Set (X k))) d i]; exact huv.1),
      realToFinOne_finOneToUnitInterval huv.2, Prod.mk.eta, IsometryEquiv.symm_apply_apply]
  right_inv' z hz := by
    have hzW := mem_band_of_mem_prismTarget f hz
    simp only [hzW, ↓reduceDIte, IsometryEquiv.apply_symm_apply]
    rw [(RelCWComplex.map (C := (univ : Set (X k))) d i).right_inv (hz.2 hzW)]
    let t₀ : I := ⟨doubleTelescopeHeight f z - (k : ℝ),
      sub_nonneg.mpr hz.1.1.le, (sub_lt_iff_lt_add'.mpr hz.1.2).le⟩
    rw [finOneToUnitInterval_realToFinOne t₀]
    exact mk_bandProj_eq f k z hz.1.1.le hz.1.2

private lemma continuousOn_prismCellMap (f : ∀ k : ℤ, C(X k, X (k + 1))) (d : ℕ) (k : ℤ)
    (i : cell (univ : Set (X k)) d) :
    ContinuousOn (prismCellMap f d k i) (closedBall 0 1) := by
  have hu_maps : MapsTo (fun w ↦ (prismSplitIsometry d w).1)
      (closedBall (0 : Fin (d + 1) → ℝ) 1) (closedBall (0 : Fin d → ℝ) 1) := fun w hw ↦ by
    have huv : prismSplitIsometry d w ∈
        (closedBall (0 : Fin d → ℝ) 1) ×ˢ (closedBall (0 : Fin 1 → ℝ) 1) := by
      rwa [closedBall_prod_same, ← Prod.zero_eq_mk, ← prismSplitIsometry_zero d, mem_closedBall,
        IsometryEquiv.dist_eq]
    exact huv.1
  have hu_cont : ContinuousOn
      (fun w ↦ RelCWComplex.map (C := (univ : Set (X k))) d i (prismSplitIsometry d w).1)
      (closedBall 0 1) :=
    (RelCWComplex.continuousOn d i).comp
      (continuous_fst.comp (prismSplitIsometry d).continuous).continuousOn hu_maps
  have hv_cont : ContinuousOn
      (fun w ↦ finOneToUnitInterval (prismSplitIsometry d w).2) (closedBall 0 1) :=
    (continuous_finOneToUnitInterval.comp
      (continuous_snd.comp (prismSplitIsometry d).continuous)).continuousOn
  exact ((DoubleMappingTelescope.mk f).continuous.comp continuous_sigmaMk).comp_continuousOn
    (hu_cont.prodMk hv_cont)

private lemma continuousOn_prismCellMap_symm (f : ∀ k : ℤ, C(X k, X (k + 1))) (d : ℕ) (k : ℤ)
    (i : cell (univ : Set (X k)) d) :
    ContinuousOn (prismCellMap f d k i).symm (prismCellMap f d k i).target := by
  rw [continuousOn_iff_continuous_domRestrict]
  let toBand : (prismCellMap f d k i).target → telescopeBand f k :=
    fun z ↦ ⟨z.val, mem_band_of_mem_prismTarget f z.property⟩
  have htoBand : Continuous toBand := continuous_subtypeVal.subtype_mk _
  let projMap : (prismCellMap f d k i).target →
      (RelCWComplex.map (C := (univ : Set (X k))) d i).target :=
    fun z ↦ ⟨bandProj f k (toBand z), z.property.2 (mem_band_of_mem_prismTarget f z.property)⟩
  have hprojMap : Continuous projMap := ((bandProj f k).continuous.comp htoBand).subtype_mk _
  have hsymm_d := continuousOn_iff_continuous_domRestrict.mp
    (RelCWComplex.continuousOn_symm (C := (univ : Set (X k))) d i)
  have h1 : Continuous (fun z : (prismCellMap f d k i).target ↦
      (RelCWComplex.map (C := (univ : Set (X k))) d i).symm (bandProj f k (toBand z))) :=
    hsymm_d.comp hprojMap
  have h2 : Continuous (fun z : (prismCellMap f d k i).target ↦
      realToFinOne (doubleTelescopeHeight f z.val - (k : ℝ))) :=
    continuous_realToFinOne.comp
      (((doubleTelescopeHeight f).continuous.comp continuous_subtypeVal).sub continuous_const)
  refine ((prismSplitIsometry d).symm.continuous.comp (h1.prodMk h2)).congr fun z ↦ ?_
  have hzW : z.val ∈ telescopeBand f k := mem_band_of_mem_prismTarget f z.property
  change (prismSplitIsometry d).symm ((RelCWComplex.map d i).symm (bandProj f k ⟨z.val, hzW⟩),
      realToFinOne (doubleTelescopeHeight f z.val - (k : ℝ))) =
    @dite _ (z.val ∈ telescopeBand f k) (Classical.propDecidable _) (fun hz ↦
      (prismSplitIsometry d).symm ((RelCWComplex.map d i).symm (bandProj f k ⟨z.val, hz⟩),
        realToFinOne (doubleTelescopeHeight f z.val - (k : ℝ)))) (fun _ ↦ 0)
  simp only [hzW, ↓reduceDIte]

private lemma image_ball_prismCellMap (f : ∀ k : ℤ, C(X k, X (k + 1))) (d : ℕ) (k : ℤ)
    (i : cell (univ : Set (X k)) d) : prismCellMap f d k i '' ball 0 1 = prismTarget f d k i := by
  have hsrc : (prismCellMap f d k i).source = ball 0 1 := rfl
  rw [← hsrc, PartialEquiv.image_source_eq_target]; rfl

private lemma mem_image_closedBall_prismCellMap (f : ∀ k : ℤ, C(X k, X (k + 1))) (d : ℕ) (k : ℤ)
    (i : cell (univ : Set (X k)) d) {x : X k}
    (hx : x ∈ closedCell (C := (univ : Set (X k))) d i) (t : I) :
    DoubleMappingTelescope.mk f ⟨k, (x, t)⟩ ∈ prismCellMap f d k i '' closedBall 0 1 := by
  obtain ⟨u, hu, rfl⟩ := hx
  refine ⟨(prismSplitIsometry d).symm (u, realToFinOne (t : ℝ)),
    prismSplitIsometry_symm_mem_closedBall hu (realToFinOne_mem_closedBall t), ?_⟩
  simp [prismCellMap, finOneToUnitInterval_realToFinOne]

private def telescopeCellMap (f : ∀ k : ℤ, C(X k, X (k + 1))) :
    ∀ (n : ℕ), TelescopeCell X n → PartialEquiv (Fin n → ℝ) (DoubleMappingTelescope f)
  | 0, c => sliceCellMap f 0 c.1 c.2
  | d + 1, Sum.inl c => sliceCellMap f (d + 1) c.1 c.2
  | d + 1, Sum.inr c => prismCellMap f d c.1 c.2

private def sliceCellIndex : ∀ (m : ℕ) (k : ℤ), cell (univ : Set (X k)) m ↪ TelescopeCell X m
  | 0, k => ⟨fun j ↦ (⟨k, j⟩ : Σ k : ℤ, cell (univ : Set (X k)) 0),
      fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
  | d + 1, k => ⟨fun j ↦ (Sum.inl ⟨k, j⟩ : TelescopeCell X (d + 1)),
      fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).2⟩

private lemma telescopeCellMap_sliceCellIndex (f : ∀ k : ℤ, C(X k, X (k + 1))) (m : ℕ) (k : ℤ)
    (j : cell (univ : Set (X k)) m) :
    telescopeCellMap f m (sliceCellIndex m k j) = sliceCellMap f m k j := by cases m <;> rfl

private lemma openCell_slice_subset_height (f : ∀ k : ℤ, C(X k, X (k + 1))) (n : ℕ) (k : ℤ)
    (i : cell (univ : Set (X k)) n) {z : DoubleMappingTelescope f}
    (hz : z ∈ sliceCellMap f n k i '' ball 0 1) :
    doubleTelescopeHeight f z = (k : ℝ) ∧ ∀ hW : z ∈ telescopeBand f k,
      bandProj f k ⟨z, hW⟩ ∈ openCell (C := (univ : Set (X k))) n i := by
  rw [sliceCellMap_image] at hz; obtain ⟨x, hx, rfl⟩ := hz
  exact ⟨doubleTelescopeHeight_incl f k x, fun hW ↦ (bandProj_mk_self f k x 0 hW).symm ▸ hx⟩

private lemma pairwiseDisjoint_telescopeCellMap (f : ∀ k : ℤ, C(X k, X (k + 1))) :
    (univ : Set (Σ n, TelescopeCell X n)).PairwiseDisjoint
      (fun nc ↦ telescopeCellMap f nc.1 nc.2 '' ball 0 1) := by
  have hSliceSlice : ∀ (n₁ n₂ : ℕ) (k₁ k₂ : ℤ)
      (i₁ : cell (univ : Set (X k₁)) n₁) (i₂ : cell (univ : Set (X k₂)) n₂)
      {z : DoubleMappingTelescope f},
      z ∈ sliceCellMap f n₁ k₁ i₁ '' ball 0 1 → z ∈ sliceCellMap f n₂ k₂ i₂ '' ball 0 1 →
      (⟨n₁, k₁, i₁⟩ : Σ n, Σ k : ℤ, cell (univ : Set (X k)) n) = ⟨n₂, k₂, i₂⟩ := by
    intro n₁ n₂ k₁ k₂ i₁ i₂ z hz₁ hz₂
    obtain ⟨hh₁, hp₁⟩ := openCell_slice_subset_height f n₁ k₁ i₁ hz₁
    obtain ⟨hh₂, hp₂⟩ := openCell_slice_subset_height f n₂ k₂ i₂ hz₂
    obtain rfl : k₁ = k₂ := by exact_mod_cast hh₁.symm.trans hh₂
    have hW : z ∈ telescopeBand f k₁ := ⟨by linarith, by linarith⟩
    obtain ⟨rfl, hi⟩ := Sigma.mk.inj_iff.mp (not_not.mp (mt RelCWComplex.disjoint_openCell_of_ne
      (not_disjoint_iff.mpr ⟨bandProj f k₁ ⟨z, hW⟩, hp₁ hW, hp₂ hW⟩)))
    obtain rfl := eq_of_heq hi; rfl
  have hSlicePrism : ∀ (n d : ℕ) (k₁ k₂ : ℤ)
      (i₁ : cell (univ : Set (X k₁)) n) (i₂ : cell (univ : Set (X k₂)) d),
      Disjoint (sliceCellMap f n k₁ i₁ '' ball 0 1) (prismCellMap f d k₂ i₂ '' ball 0 1) := by
    intro n d k₁ k₂ i₁ i₂; rw [image_ball_prismCellMap]
    refine disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    obtain ⟨hh₁, _⟩ := openCell_slice_subset_height f n k₁ i₁ hz₁
    have : k₂ < k₁ := by exact_mod_cast hh₁ ▸ hz₂.1.1
    have : k₁ < k₂ + 1 := by exact_mod_cast hh₁ ▸ hz₂.1.2
    omega
  rintro ⟨n₁, c₁⟩ - ⟨n₂, c₂⟩ - hne
  match n₁, c₁, n₂, c₂ with
  | 0, ⟨k₁, i₁⟩, 0, ⟨k₂, i₂⟩ =>
    exact disjoint_left.mpr fun z hz₁ hz₂ ↦ hne (congrArg (Sigma.mk 0) (eq_of_heq
      (Sigma.mk.inj_iff.mp (hSliceSlice 0 0 k₁ k₂ i₁ i₂ hz₁ hz₂)).2))
  | 0, ⟨k₁, i₁⟩, d₂ + 1, Sum.inl ⟨k₂, i₂⟩ =>
    exact disjoint_left.mpr fun z hz₁ hz₂ ↦
      Nat.zero_ne_add_one d₂ (congrArg Sigma.fst (hSliceSlice 0 (d₂ + 1) k₁ k₂ i₁ i₂ hz₁ hz₂))
  | 0, ⟨k₁, i₁⟩, d₂ + 1, Sum.inr ⟨k₂, i₂⟩ => exact hSlicePrism 0 d₂ k₁ k₂ i₁ i₂
  | d₁ + 1, Sum.inl ⟨k₁, i₁⟩, 0, ⟨k₂, i₂⟩ =>
    exact disjoint_left.mpr fun z hz₁ hz₂ ↦ (Nat.zero_ne_add_one d₁).symm
      (congrArg Sigma.fst (hSliceSlice (d₁ + 1) 0 k₁ k₂ i₁ i₂ hz₁ hz₂))
  | d₁ + 1, Sum.inl ⟨k₁, i₁⟩, d₂ + 1, Sum.inl ⟨k₂, i₂⟩ =>
    exact disjoint_left.mpr fun z hz₁ hz₂ ↦ hne (by
      obtain ⟨hdim, hrest⟩ := Sigma.mk.inj_iff.mp
        (hSliceSlice (d₁ + 1) (d₂ + 1) k₁ k₂ i₁ i₂ hz₁ hz₂)
      obtain rfl : d₁ = d₂ := Nat.succ.inj hdim
      rw [(eq_of_heq hrest : (⟨k₁, i₁⟩ : Σ k : ℤ, cell (univ : Set (X k)) (d₁ + 1)) = ⟨k₂, i₂⟩)])
  | d₁ + 1, Sum.inl ⟨k₁, i₁⟩, d₂ + 1, Sum.inr ⟨k₂, i₂⟩ =>
    exact hSlicePrism (d₁ + 1) d₂ k₁ k₂ i₁ i₂
  | d₁ + 1, Sum.inr ⟨k₁, i₁⟩, 0, ⟨k₂, i₂⟩ => exact (hSlicePrism 0 d₁ k₂ k₁ i₂ i₁).symm
  | d₁ + 1, Sum.inr ⟨k₁, i₁⟩, d₂ + 1, Sum.inl ⟨k₂, i₂⟩ =>
    exact (hSlicePrism (d₂ + 1) d₁ k₂ k₁ i₂ i₁).symm
  | d₁ + 1, Sum.inr ⟨k₁, i₁⟩, d₂ + 1, Sum.inr ⟨k₂, i₂⟩ =>
    simp only [Function.onFun, telescopeCellMap, image_ball_prismCellMap]
    refine disjoint_left.mpr fun z hz₁ hz₂ ↦ hne ?_
    obtain rfl : k₁ = k₂ := (Int.floor_eq_iff.mpr ⟨hz₁.1.1.le, hz₁.1.2⟩).symm.trans
      (Int.floor_eq_iff.mpr ⟨hz₂.1.1.le, hz₂.1.2⟩)
    have hW := mem_band_of_mem_prismTarget f hz₁
    have ho₁ : bandProj f k₁ ⟨z, hW⟩ ∈ openCell (C := (univ : Set (X k₁))) d₁ i₁ := by
      rw [openCell, ← RelCWComplex.source_eq (C := (univ : Set (X k₁))) d₁ i₁,
        PartialEquiv.image_source_eq_target]; exact hz₁.2 hW
    have ho₂ : bandProj f k₁ ⟨z, hW⟩ ∈ openCell (C := (univ : Set (X k₁))) d₂ i₂ := by
      rw [openCell, ← RelCWComplex.source_eq (C := (univ : Set (X k₁))) d₂ i₂,
        PartialEquiv.image_source_eq_target]; exact hz₂.2 hW
    obtain ⟨rfl, hi⟩ := Sigma.mk.inj_iff.mp (not_not.mp (mt RelCWComplex.disjoint_openCell_of_ne
      (not_disjoint_iff.mpr ⟨bandProj f k₁ ⟨z, hW⟩, ho₁, ho₂⟩)))
    obtain rfl := eq_of_heq hi; rfl

private lemma union_telescopeCellMap (f : ∀ k : ℤ, C(X k, X (k + 1))) :
    ⋃ (n : ℕ) (c : TelescopeCell X n), telescopeCellMap f n c '' closedBall 0 1 =
      (univ : Set (DoubleMappingTelescope f)) := by
  refine eq_univ_of_forall fun z ↦ ?_
  let k := ⌊doubleTelescopeHeight f z⌋
  have hlo : (k : ℝ) ≤ doubleTelescopeHeight f z := Int.floor_le _
  have hhi : doubleTelescopeHeight f z < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hx : bandProj f k ⟨z, show z ∈ telescopeBand f k from ⟨by linarith, hhi⟩⟩ ∈
      ⋃ (m : ℕ) (j : cell (univ : Set (X k)) m), closedCell m j := by
    rw [CWComplex.union (C := (univ : Set (X k)))]; exact mem_univ _
  obtain ⟨m, j, hxj⟩ := mem_iUnion₂.mp hx
  refine mem_iUnion₂.mpr ⟨m + 1, Sum.inr ⟨k, j⟩, ?_⟩
  rw [← mk_bandProj_eq f k z hlo hhi]; exact mem_image_closedBall_prismCellMap f m k j hxj _

variable [∀ k, T2Space (X k)]

private lemma mapsTo_telescopeCellMap (f : ∀ k : ℤ, C(X k, X (k + 1)))
    (hf : ∀ k : ℤ, IsCellular (univ : Set (X k)) (univ : Set (X (k + 1)))
      (TopCat.ofHom ((f k).restrictPreimage univ))) :
    ∀ (n : ℕ) (c : TelescopeCell X n), ∃ J : ∀ m, Finset (TelescopeCell X m),
      MapsTo (telescopeCellMap f n c) (sphere 0 1)
        (⋃ (m < n) (c' ∈ J m), telescopeCellMap f m c' '' closedBall 0 1)
  | 0, _ => by
    refine ⟨fun _ ↦ ∅, fun w hw ↦ ?_⟩
    rw [sphere_eq_empty_of_subsingleton one_ne_zero] at hw; exact hw.elim
  | d + 1, Sum.inl ⟨k, i⟩ => by
    obtain ⟨I₀, hI₀⟩ := CWComplex.mapsTo (C := (univ : Set (X k))) (d + 1) i
    refine ⟨fun m ↦ (I₀ m).map (sliceCellIndex m k), fun w hw ↦ ?_⟩
    change sliceCellMap f (d + 1) k i w ∈ _; rw [sliceCellMap_apply]
    have hmem := hI₀ hw; simp only [mem_iUnion, exists_prop] at hmem ⊢
    obtain ⟨m, hm, j, hj, huj⟩ := hmem
    refine ⟨m, hm, sliceCellIndex m k j, Finset.mem_map.mpr ⟨j, hj, rfl⟩, ?_⟩
    rw [telescopeCellMap_sliceCellIndex, sliceCellMap_image]; exact mem_image_of_mem _ huj
  | d + 1, Sum.inr ⟨k, i⟩ => by
    obtain ⟨I_side, hI_side⟩ := CWComplex.mapsTo (C := (univ : Set (X k))) d i
    let K : Set (X (k + 1)) := f k '' closedCell (C := (univ : Set (X k))) d i
    have hF_fin := TauCeti.finite_setOf_nonempty_inter_openCell_of_isCompact
      (C := (univ : Set (X (k + 1)))) (isCompact_closedCell.image (f k).continuous : IsCompact K)
    let I_top : ∀ m : ℕ, Finset (cell (univ : Set (X (k + 1))) m) := fun m ↦
      (hF_fin.preimage (sigma_mk_injective (i := m)).injOn).toFinset
    let prismEmb (m' : ℕ) : cell (univ : Set (X k)) m' ↪ TelescopeCell X (m' + 1) :=
      ⟨fun j ↦ Sum.inr ⟨k, j⟩, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2⟩
    let J_prism : ∀ m : ℕ, Finset (TelescopeCell X m) := fun
      | 0 => ∅
      | m' + 1 => (I_side m').map (prismEmb m')
    let J_top : ∀ m : ℕ, Finset (TelescopeCell X m) := fun m ↦
      (I_top m).map (sliceCellIndex m (k + 1))
    let J_base : ∀ m : ℕ, Finset (TelescopeCell X m) := fun m ↦
      if hm : m = d then {hm ▸ sliceCellIndex d k i} else ∅
    have hd1 (m : ℕ) : Disjoint (J_top m) (J_base m) := by
      refine Finset.disjoint_left.mpr fun c hc1 hc2 ↦ ?_
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hc1
      dsimp only [J_base] at hc2; split_ifs at hc2 with hm
      · subst hm; have heq := Finset.mem_singleton.mp hc2
        cases m with
        | zero =>
          change (⟨k + 1, j⟩ : Σ k : ℤ, cell (univ : Set (X k)) 0) = ⟨k, i⟩ at heq
          have hk : k + 1 = k := congrArg Sigma.fst heq; omega
        | succ d' =>
          change (Sum.inl ⟨k + 1, j⟩ : TelescopeCell X (d' + 1)) = Sum.inl ⟨k, i⟩ at heq
          have hk : k + 1 = k := congrArg Sigma.fst (Sum.inl.inj heq); omega
      · exact (Finset.notMem_empty _ hc2).elim
    have hd2 (m : ℕ) : Disjoint ((J_top m).disjUnion (J_base m) (hd1 m)) (J_prism m) := by
      cases m with
      | zero => exact Finset.disjoint_empty_right _
      | succ m' =>
        refine Finset.disjoint_left.mpr fun c hc1 hc2 ↦ ?_
        obtain ⟨j₂, _, rfl⟩ := Finset.mem_map.mp hc2
        rcases Finset.mem_disjUnion.mp hc1 with hc_top | hc_base
        · obtain ⟨j₁, _, heq⟩ := Finset.mem_map.mp hc_top
          change (Sum.inl ⟨k + 1, j₁⟩ : TelescopeCell X (m' + 1)) = Sum.inr ⟨k, j₂⟩ at heq
          nomatch heq
        · dsimp only [J_base] at hc_base; split_ifs at hc_base with hm
          · subst hm; have heq := Finset.mem_singleton.mp hc_base
            change (Sum.inr ⟨k, j₂⟩ : TelescopeCell X (m' + 1)) = Sum.inl ⟨k, i⟩ at heq
            nomatch heq
          · exact (Finset.notMem_empty _ hc_base).elim
    refine ⟨fun m ↦ ((J_top m).disjUnion (J_base m) (hd1 m)).disjUnion (J_prism m) (hd2 m),
      fun w hw ↦ ?_⟩
    have hw' : prismSplitIsometry d w ∈ sphere 0 1 := by
      rwa [mem_sphere, ← prismSplitIsometry_zero d, IsometryEquiv.dist_eq]
    set uv := prismSplitIsometry d w
    simp only [sphere_prod, Prod.fst_zero, Prod.snd_zero, mem_union, mem_prod] at hw'
    change DoubleMappingTelescope.mk f
      ⟨k, (RelCWComplex.map (C := (univ : Set (X k))) d i uv.1, finOneToUnitInterval uv.2)⟩ ∈ _
    simp only [mem_iUnion, exists_prop]
    rcases hw' with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have hmem := hI_side hu; simp only [mem_iUnion, exists_prop] at hmem
      obtain ⟨m', hm', j, hj, huj⟩ := hmem
      have hj_prism : (Sum.inr ⟨k, j⟩ : TelescopeCell X (m' + 1)) ∈ J_prism (m' + 1) :=
        Finset.mem_map.mpr ⟨j, hj, rfl⟩
      exact ⟨m' + 1, Nat.add_lt_add_right hm' 1, Sum.inr ⟨k, j⟩,
        Finset.mem_disjUnion.mpr (Or.inr hj_prism),
        mem_image_closedBall_prismCellMap f m' k j huj (finOneToUnitInterval uv.2)⟩
    · rcases (finOne_mem_sphere_iff uv.2).mp hv with hv0 | hv0
      · have ht0 : finOneToUnitInterval uv.2 = 0 := by
          ext; rw [finOneToUnitInterval_coe_of_mem_closedBall (sphere_subset_closedBall hv), hv0]
          norm_num
        have hi_base : sliceCellIndex d k i ∈ J_base d :=
          show sliceCellIndex d k i ∈ (if hm : d = d then {hm ▸ sliceCellIndex d k i} else ∅) by
            simp
        rw [ht0]
        refine ⟨d, Nat.lt_succ_self d, sliceCellIndex d k i,
          Finset.mem_disjUnion.mpr (Or.inl (Finset.mem_disjUnion.mpr (Or.inr hi_base))), ?_⟩
        rw [telescopeCellMap_sliceCellIndex, sliceCellMap_image]
        exact ⟨RelCWComplex.map d i uv.1, ⟨uv.1, hu, rfl⟩, rfl⟩
      · have ht1 : finOneToUnitInterval uv.2 = 1 := by
          ext; rw [finOneToUnitInterval_coe_of_mem_closedBall (sphere_subset_closedBall hv), hv0]
          norm_num
        rw [ht1, DoubleMappingTelescope.mk_glue f k (RelCWComplex.map d i uv.1)]
        have hy_sk : f k (RelCWComplex.map (C := (univ : Set (X k))) d i uv.1) ∈
            (skeletonLT (univ : Set (X (k + 1))) ((d + 1 : ℕ) : ℕ∞) : Set (X (k + 1))) :=
          hf k (d + 1) (x := ⟨RelCWComplex.map d i uv.1, mem_univ _⟩)
            (closedCell_subset_skeletonLT d i ⟨uv.1, hu, rfl⟩)
        obtain ⟨m, hm, j, hyj⟩ := CWComplex.mem_skeletonLT_iff.mp hy_sk
        have hm_lt : m < d + 1 := by exact_mod_cast hm
        have hj_mem : j ∈ I_top m :=
          (hF_fin.preimage (sigma_mk_injective (i := m)).injOn).mem_toFinset.mpr
            ⟨_, ⟨RelCWComplex.map d i uv.1, ⟨uv.1, hu, rfl⟩, rfl⟩, hyj⟩
        refine ⟨m, hm_lt, sliceCellIndex m (k + 1) j, Finset.mem_disjUnion.mpr
          (Or.inl (Finset.mem_disjUnion.mpr (Or.inl (Finset.mem_map.mpr ⟨j, hj_mem, rfl⟩)))), ?_⟩
        rw [telescopeCellMap_sliceCellIndex, sliceCellMap_image]
        exact ⟨_, openCell_subset_closedCell m j hyj, rfl⟩

private lemma isQuotientMap_prodMap_id {X₀ Y Z : Type*} [TopologicalSpace X₀]
    [TopologicalSpace Y] [TopologicalSpace Z] [LocallyCompactSpace Z] {q : X₀ → Y}
    (hq : IsQuotientMap q) : IsQuotientMap (Prod.map q (id : Z → Z)) := by
  refine ⟨⟨TopologicalSpace.ext_iff.mpr fun U ↦ ⟨fun hU ↦ ?_, fun hU ↦ ?_⟩⟩,
    hq.surjective.prodMap surjective_id⟩
  · rw [isOpen_coinduced]; exact hU.preimage (hq.continuous.prodMap continuous_id)
  · let τ₀ : TopologicalSpace (Y × Z) := inferInstance
    let τ₁ : TopologicalSpace (Y × Z) :=
      TopologicalSpace.coinduced (Prod.map q (id : Z → Z)) inferInstance
    have hid : @Continuous (Y × Z) (Y × Z) τ₀ τ₁ id :=
      @Topology.IsQuotientMap.continuous_lift_prod_left X₀ Y Z (Y × Z) _ _ _ τ₁ _ q hq id
        (continuous_coinduced_rng (f := Prod.map q (id : Z → Z)))
    exact @Continuous.isOpen_preimage (Y × Z) (Y × Z) τ₀ τ₁ id hid U hU

private lemma isQuotientMap_cellBallSigma (Y : Type u) [TopologicalSpace Y] [T2Space Y]
    [CWComplex (univ : Set Y)] :
    IsQuotientMap (fun (p : Σ c : (Σ m : ℕ, cell (univ : Set Y) m),
        closedBall (0 : Fin c.1 → ℝ) 1) ↦
      RelCWComplex.map (C := (univ : Set Y)) p.1.1 p.1.2 p.2.val) := by
  let q := fun (p : Σ c : (Σ m : ℕ, cell (univ : Set Y) m), closedBall (0 : Fin c.1 → ℝ) 1) ↦
    RelCWComplex.map (C := (univ : Set Y)) p.1.1 p.1.2 p.2.val
  have hq_cont : Continuous q := continuous_sigma fun c ↦
    continuousOn_iff_continuous_domRestrict.mp (RelCWComplex.continuousOn c.1 c.2)
  have hq_surj : Surjective q := fun y ↦ by
    have hy : y ∈ ⋃ (m : ℕ) (j : cell (univ : Set Y) m), closedCell m j := by
      rw [CWComplex.union (C := (univ : Set Y))]; exact mem_univ y
    obtain ⟨m, j, u, hu, rfl⟩ := by simpa only [mem_iUnion, closedCell, mem_image] using hy
    exact ⟨⟨⟨m, j⟩, ⟨u, hu⟩⟩, rfl⟩
  refine ⟨⟨?_⟩, hq_surj⟩; ext U
  rw [← isClosed_compl_iff, isOpen_coinduced, ← isClosed_compl_iff, ← preimage_compl]
  refine ⟨fun hcl ↦ hcl.preimage hq_cont, fun hpre ↦ ?_⟩
  refine (CWComplex.closed (univ : Set Y) Uᶜ (subset_univ _)).mpr fun m j ↦ ?_
  have hmj : IsClosed {u : closedBall (0 : Fin m → ℝ) 1 |
      RelCWComplex.map (C := (univ : Set Y)) m j u.val ∈ Uᶜ} := (isClosed_sigma_iff.mp hpre) ⟨m, j⟩
  have hcomp_ball : CompactSpace (closedBall (0 : Fin m → ℝ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  have hmap_cont :=
    continuousOn_iff_continuous_domRestrict.mp (RelCWComplex.continuousOn (C := (univ : Set Y)) m j)
  have heq : ((fun u : closedBall (0 : Fin m → ℝ) 1 ↦
        RelCWComplex.map (C := (univ : Set Y)) m j u.val) ''
        {u : closedBall (0 : Fin m → ℝ) 1 |
          RelCWComplex.map (C := (univ : Set Y)) m j u.val ∈ Uᶜ}) =
      Uᶜ ∩ closedCell (C := (univ : Set Y)) m j := by
    ext y; exact ⟨by rintro ⟨⟨u, hu⟩, hyU, rfl⟩; exact ⟨hyU, u, hu, rfl⟩,
      by rintro ⟨hyU, u, hu, rfl⟩; exact ⟨⟨u, hu⟩, hyU, rfl⟩⟩
  rw [← heq]; exact (hmj.isCompact.image hmap_cont).isClosed

private lemma closed_telescopeCellMap (f : ∀ k : ℤ, C(X k, X (k + 1)))
    (A : Set (DoubleMappingTelescope f))
    (hA : ∀ n (c : TelescopeCell X n), IsClosed (A ∩ telescopeCellMap f n c '' closedBall 0 1)) :
    IsClosed A := by
  rw [← isOpen_compl_iff, (DoubleMappingTelescope.isQuotientMap_mk f).eq_coinduced,
    isOpen_coinduced, preimage_compl, isOpen_compl_iff, isClosed_sigma_iff]
  intro k
  let B : Set (X k × I) := (fun p : X k × I ↦ DoubleMappingTelescope.mk f ⟨k, p⟩) ⁻¹' A
  change IsClosed B
  let Q := Prod.map (fun (p : Σ c : (Σ m : ℕ, cell (univ : Set (X k)) m),
      closedBall (0 : Fin c.1 → ℝ) 1) ↦
    RelCWComplex.map (C := (univ : Set (X k))) p.1.1 p.1.2 p.2.val) (id : I → I)
  rw [← isOpen_compl_iff,
    (isQuotientMap_prodMap_id (isQuotientMap_cellBallSigma (X k))).eq_coinduced,
    isOpen_coinduced, preimage_compl, isOpen_compl_iff,
    ← Homeomorph.sigmaProdDistrib.symm.isClosed_preimage, isClosed_sigma_iff]
  rintro ⟨m, j⟩
  let φ : closedBall (0 : Fin m → ℝ) 1 × I → DoubleMappingTelescope f := fun ut ↦
    DoubleMappingTelescope.mk f ⟨k, (RelCWComplex.map (C := (univ : Set (X k))) m j ut.1.val, ut.2)⟩
  have hφ : Continuous φ := (DoubleMappingTelescope.mk f).continuous.comp (continuous_sigmaMk.comp
    (((continuousOn_iff_continuous_domRestrict.mp (RelCWComplex.continuousOn m j)).comp
      continuous_fst).prodMk continuous_snd))
  have heq : (Sigma.mk ⟨m, j⟩ ⁻¹' (Homeomorph.sigmaProdDistrib.symm ⁻¹' (Q ⁻¹' B))) =
      φ ⁻¹' (A ∩ telescopeCellMap f (m + 1) (Sum.inr ⟨k, j⟩) '' closedBall 0 1) := by
    ext ⟨u, t⟩
    change φ (u, t) ∈ A ↔ φ (u, t) ∈ A ∧ φ (u, t) ∈ prismCellMap f m k j '' closedBall 0 1
    exact (and_iff_left (mem_image_closedBall_prismCellMap f m k j ⟨u.val, u.property, rfl⟩ t)).symm
  rw [heq]; exact (hA (m + 1) (Sum.inr ⟨k, j⟩)).preimage hφ

/-- **Classical CW complex structure on `DoubleMappingTelescope f`** for Hausdorff CW stages `X k`
and cellular bonding maps `f k`, with slice cells at `t = 0` and prism `(d + 1)`-cells. -/
@[instance_reducible]
def cwComplexDoubleMappingTelescope (f : ∀ k : ℤ, C(X k, X (k + 1)))
    (hf : ∀ k : ℤ, IsCellular (univ : Set (X k)) (univ : Set (X (k + 1)))
      (TopCat.ofHom ((f k).restrictPreimage univ))) :
    CWComplex (univ : Set (DoubleMappingTelescope f)) where
  cell := TelescopeCell X
  map := telescopeCellMap f
  source_eq
    | 0, c => @RelCWComplex.source_eq _ _ _ _ (sliceRelCW f c.1) 0 _
    | d + 1, Sum.inl c => @RelCWComplex.source_eq _ _ _ _ (sliceRelCW f c.1) (d + 1) _
    | _ + 1, Sum.inr _ => rfl
  continuousOn
    | 0, c => @RelCWComplex.continuousOn _ _ _ _ (sliceRelCW f c.1) 0 _
    | d + 1, Sum.inl c => @RelCWComplex.continuousOn _ _ _ _ (sliceRelCW f c.1) (d + 1) _
    | d + 1, Sum.inr c => continuousOn_prismCellMap f d c.1 c.2
  continuousOn_symm
    | 0, c => @RelCWComplex.continuousOn_symm _ _ _ _ (sliceRelCW f c.1) 0 _
    | d + 1, Sum.inl c => @RelCWComplex.continuousOn_symm _ _ _ _ (sliceRelCW f c.1) (d + 1) _
    | d + 1, Sum.inr c => continuousOn_prismCellMap_symm f d c.1 c.2
  pairwiseDisjoint' := pairwiseDisjoint_telescopeCellMap f
  mapsTo' := mapsTo_telescopeCellMap f hf
  closed' A _ hA := closed_telescopeCellMap f A hA
  union' := union_telescopeCellMap f

/-- Equivalence identifying `0`-cells of `cwComplexDoubleMappingTelescope f hf` with slice
`0`-cells `Σ k : ℤ, cell (univ : Set (X k)) 0`. -/
def cellDoubleMappingTelescopeZeroEquiv (f : ∀ k : ℤ, C(X k, X (k + 1)))
    (hf : ∀ k : ℤ, IsCellular (univ : Set (X k)) (univ : Set (X (k + 1)))
      (TopCat.ofHom ((f k).restrictPreimage univ))) :
    @CWComplex.cell _ _ (univ : Set (DoubleMappingTelescope f))
      (cwComplexDoubleMappingTelescope f hf) 0 ≃ Σ k : ℤ, cell (univ : Set (X k)) 0 := Equiv.refl _

/-- Equivalence identifying `(d + 1)`-cells of `cwComplexDoubleMappingTelescope f hf` with slice
`(d + 1)`-cells plus prism `(d + 1)`-cells. -/
def cellDoubleMappingTelescopeSuccEquiv (f : ∀ k : ℤ, C(X k, X (k + 1)))
    (hf : ∀ k : ℤ, IsCellular (univ : Set (X k)) (univ : Set (X (k + 1)))
      (TopCat.ofHom ((f k).restrictPreimage univ))) (d : ℕ) :
    @CWComplex.cell _ _ (univ : Set (DoubleMappingTelescope f))
      (cwComplexDoubleMappingTelescope f hf) (d + 1) ≃
      (Σ k : ℤ, cell (univ : Set (X k)) (d + 1)) ⊕ (Σ k : ℤ, cell (univ : Set (X k)) d) :=
  Equiv.refl _

/-- When every `X k` is a Hausdorff CW complex and every `f k` is cellular,
`DoubleMappingTelescope f` has CW type (`TauCeti.CWType`). -/
theorem cwType_doubleMappingTelescope (f : ∀ k : ℤ, C(X k, X (k + 1)))
    (hf : ∀ k : ℤ, IsCellular (univ : Set (X k)) (univ : Set (X (k + 1)))
      (TopCat.ofHom ((f k).restrictPreimage univ))) : CWType (DoubleMappingTelescope f) := by
  let _ := cwComplexDoubleMappingTelescope f hf
  exact CWType.of_cwComplex_univ (DoubleMappingTelescope f)

/-- If every stage `X k` has no `0`-cells, then `DoubleMappingTelescope f` has no `0`-cells. -/
theorem isEmpty_cell_doubleMappingTelescope_zero (f : ∀ k : ℤ, C(X k, X (k + 1)))
    (hf : ∀ k : ℤ, IsCellular (univ : Set (X k)) (univ : Set (X (k + 1)))
      (TopCat.ofHom ((f k).restrictPreimage univ)))
    (h0 : ∀ k : ℤ, IsEmpty (cell (univ : Set (X k)) 0)) :
    let _ := cwComplexDoubleMappingTelescope f hf
    IsEmpty (cell (univ : Set (DoubleMappingTelescope f)) 0) := ⟨fun c ↦ (h0 c.1).false c.2⟩

/-- If every `X k` has no `n`-cells and no `(n - 1)`-cells, `DoubleMappingTelescope f` has no
`n`-cells. -/
theorem isEmpty_cell_doubleMappingTelescope (f : ∀ k : ℤ, C(X k, X (k + 1)))
    (hf : ∀ k : ℤ, IsCellular (univ : Set (X k)) (univ : Set (X (k + 1)))
      (TopCat.ofHom ((f k).restrictPreimage univ))) {n : ℕ}
    (hn : ∀ k : ℤ, IsEmpty (cell (univ : Set (X k)) n))
    (hn_pred : ∀ k : ℤ, IsEmpty (cell (univ : Set (X k)) (n - 1))) :
    let _ := cwComplexDoubleMappingTelescope f hf
    IsEmpty (cell (univ : Set (DoubleMappingTelescope f)) n) := by
  cases n with
  | zero => exact ⟨fun c ↦ (hn c.1).false c.2⟩
  | succ d => exact ⟨fun | Sum.inl c => (hn c.1).false c.2 | Sum.inr c => (hn_pred c.1).false c.2⟩

/-- **Supremum cellular dimension bound**: in `WithBot ℕ∞`, `cellDim (DoubleMappingTelescope f) ≤
(⨆ k : ℤ, cellDim (X k)) + 1` (including `⊥ + 1 = ⊥` and `⊤ + 1 = ⊤`). -/
theorem cellDim_doubleMappingTelescope_le_iSup_add_one (f : ∀ k : ℤ, C(X k, X (k + 1)))
    (hf : ∀ k : ℤ, IsCellular (univ : Set (X k)) (univ : Set (X (k + 1)))
      (TopCat.ofHom ((f k).restrictPreimage univ))) :
    let _ := cwComplexDoubleMappingTelescope f hf
    cellDim (univ : Set (DoubleMappingTelescope f)) ≤
      (⨆ k : ℤ, cellDim (univ : Set (X k))) + 1 := by
  let _ := cwComplexDoubleMappingTelescope f hf
  refine RelCWComplex.cellDim_le_iff.mpr fun n ⟨c⟩ ↦ ?_
  cases n with
  | zero =>
    have hle : ((0 : ℕ∞) : WithBot ℕ∞) ≤ ⨆ k : ℤ, cellDim (univ : Set (X k)) :=
      le_iSup_of_le c.1 (RelCWComplex.le_cellDim_of_nonempty_cell ⟨c.2⟩)
    exact (by decide : ((0 : ℕ∞) : WithBot ℕ∞) ≤ ((0 : ℕ∞) : WithBot ℕ∞) + 1).trans
      (add_le_add_left hle 1)
  | succ d =>
    rcases c with ⟨k, i⟩ | ⟨k, i⟩
    · have hle : (((d + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ ⨆ k : ℤ, cellDim (univ : Set (X k)) :=
        le_iSup_of_le k (RelCWComplex.le_cellDim_of_nonempty_cell ⟨i⟩)
      exact (WithBot.coe_le_coe.mpr le_self_add).trans (add_le_add_left hle 1)
    · have hle : ((d : ℕ∞) : WithBot ℕ∞) ≤ ⨆ k : ℤ, cellDim (univ : Set (X k)) :=
        le_iSup_of_le k (RelCWComplex.le_cellDim_of_nonempty_cell ⟨i⟩)
      rw [Nat.cast_add, Nat.cast_one, WithBot.coe_add, WithBot.coe_one]
      exact add_le_add_left hle 1

/-- **Uniform cellular dimension bound**: if every `X k` has `cellDim ≤ d`, then
`DoubleMappingTelescope f` has `cellDim ≤ d + 1`. -/
theorem cellDim_doubleMappingTelescope_le (f : ∀ k : ℤ, C(X k, X (k + 1)))
    (hf : ∀ k : ℤ, IsCellular (univ : Set (X k)) (univ : Set (X (k + 1)))
      (TopCat.ofHom ((f k).restrictPreimage univ))) {d : ℕ}
    (hd : ∀ k : ℤ, cellDim (univ : Set (X k)) ≤ (d : ℕ∞)) :
    let _ := cwComplexDoubleMappingTelescope f hf
    cellDim (univ : Set (DoubleMappingTelescope f)) ≤ ((d + 1 : ℕ) : ℕ∞) := by
  let _ := cwComplexDoubleMappingTelescope f hf
  refine (cellDim_doubleMappingTelescope_le_iSup_add_one f hf).trans ?_
  rw [Nat.cast_add, Nat.cast_one, WithBot.coe_add, WithBot.coe_one]
  exact add_le_add_left (iSup_le hd) 1

/-- If the stages `X k` have uniformly bounded cellular dimension `≤ d`, then
`DoubleMappingTelescope f` is finite-dimensional as a CW complex. -/
theorem finiteDimensional_doubleMappingTelescope (f : ∀ k : ℤ, C(X k, X (k + 1)))
    (hf : ∀ k : ℤ, IsCellular (univ : Set (X k)) (univ : Set (X (k + 1)))
      (TopCat.ofHom ((f k).restrictPreimage univ))) {d : ℕ}
    (hd : ∀ k : ℤ, cellDim (univ : Set (X k)) ≤ (d : ℕ∞)) :
    let _ := cwComplexDoubleMappingTelescope f hf
    RelCWComplex.FiniteDimensional (univ : Set (DoubleMappingTelescope f)) := by
  let _ := cwComplexDoubleMappingTelescope f hf
  exact RelCWComplex.cellDim_lt_top_iff_finiteDimensional.mp
    ((cellDim_doubleMappingTelescope_le f hf hd).trans_lt
      (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top (d + 1))))

end CWStructure

/-! ### Part 5: Domain-authentic `Circle` CW structure and `[Nontrivial]` telescope witness -/

section Witness

private def wedgeUnitHomeomorphCircle :
    (TauCeti.WedgeSum fun _ : Unit ↦ (1 : Circle)) ≃ₜ Circle where
  toFun := TauCeti.WedgeSum.proj (fun _ : Unit ↦ (1 : Circle)) ()
  invFun := TauCeti.WedgeSum.incl (fun _ : Unit ↦ (1 : Circle)) ()
  left_inv := TauCeti.WedgeSum.ind
    (by simp [TauCeti.WedgeSum.proj_base, TauCeti.WedgeSum.incl_apply_self])
    (fun u z ↦ by cases u; simp [TauCeti.WedgeSum.proj_incl_self])
  right_inv z := TauCeti.WedgeSum.proj_incl_self (x := fun _ : Unit ↦ (1 : Circle)) () z
  continuous_toFun := (TauCeti.WedgeSum.proj _ ()).continuous
  continuous_invFun := (TauCeti.WedgeSum.incl _ ()).continuous

private lemma image_univ_wedgeUnitHomeomorphCircle :
    wedgeUnitHomeomorphCircle '' (univ : Set (TauCeti.WedgeSum fun _ : Unit ↦ (1 : Circle))) =
      (univ : Set Circle) := image_univ.trans wedgeUnitHomeomorphCircle.surjective.range_eq

/-- Canonical `1`-dimensional classical CW complex structure on `Circle` transported from
`TauCeti.WedgeSum.circleCWComplex`. -/
@[instance_reducible]
def cwComplexCircle : CWComplex (univ : Set Circle) :=
  (wedgeUnitHomeomorphCircle.isClosedEmbedding.relCWComplex
    image_univ_wedgeUnitHomeomorphCircle (image_empty _)).toCWComplex

/-- The CW structure `cwComplexCircle` on `Circle` has cellular dimension `1`. -/
theorem cellDim_circle : let _ := cwComplexCircle; cellDim (univ : Set Circle) = 1 := by
  let _ := cwComplexCircle
  let e := wedgeUnitHomeomorphCircle.isClosedEmbedding.relCWComplexCellEquiv
    image_univ_wedgeUnitHomeomorphCircle (image_empty _)
  rw [← CWComplex.cellDim_wedgeCircles_of_nonempty (S := Unit)]
  exact le_antisymm
    (RelCWComplex.cellDim_le_iff.mpr fun n ⟨c⟩ ↦ RelCWComplex.le_cellDim_of_nonempty_cell ⟨e n c⟩)
    (RelCWComplex.cellDim_le_iff.mpr fun n ⟨c⟩ ↦
      RelCWComplex.le_cellDim_of_nonempty_cell ⟨(e n).symm c⟩)

/-- `[Nontrivial]` intended-domain witness: the double mapping telescope of constant identity maps
on `Circle` is nontrivial, Hausdorff, path-connected, of CW type, and has cellular dimension `2`
(attaining `d + 1` at `d = 1`). -/
theorem doubleMappingTelescope_circle_id_witness :
    let _ := cwComplexCircle
    let f : ∀ _ : ℤ, C(Circle, Circle) := fun _ ↦ ContinuousMap.id Circle
    let hf : ∀ k : ℤ, IsCellular (univ : Set Circle) (univ : Set Circle)
        (TopCat.ofHom ((f k).restrictPreimage univ)) := fun _ _ _ hx ↦ hx
    let _ := cwComplexDoubleMappingTelescope f hf
    Nontrivial (DoubleMappingTelescope f) ∧ T2Space (DoubleMappingTelescope f) ∧
      PathConnectedSpace (DoubleMappingTelescope f) ∧ CWType (DoubleMappingTelescope f) ∧
      cellDim (univ : Set (DoubleMappingTelescope f)) = 2 ∧
      cellDim (univ : Set (DoubleMappingTelescope f)) ≤ 2 := by
  let _ := cwComplexCircle
  let f : ∀ _ : ℤ, C(Circle, Circle) := fun _ ↦ ContinuousMap.id Circle
  have hf : ∀ k : ℤ, IsCellular (univ : Set Circle) (univ : Set Circle)
      (TopCat.ofHom ((f k).restrictPreimage univ)) := fun _ _ _ hx ↦ hx
  let _ := cwComplexDoubleMappingTelescope f hf
  have hnt : Nontrivial (DoubleMappingTelescope f) := ⟨doubleTelescopeIncl f 0 1,
    doubleTelescopeIncl f 1 1, fun h ↦ by
      have hh := congrArg (doubleTelescopeHeight f) h; simp at hh⟩
  have hle : cellDim (univ : Set (DoubleMappingTelescope f)) ≤ (2 : ℕ∞) :=
    cellDim_doubleMappingTelescope_le f hf (d := 1) fun _ ↦ cellDim_circle.le
  have hge : ((2 : ℕ∞) : WithBot ℕ∞) ≤ cellDim (univ : Set (DoubleMappingTelescope f)) := by
    let e1 : cell (univ : Set Circle) 1 :=
      (wedgeUnitHomeomorphCircle.isClosedEmbedding.relCWComplexCellEquiv
        image_univ_wedgeUnitHomeomorphCircle (image_empty _) 1).symm
        (TauCeti.WedgeSum.circleCellOneEquiv.symm ())
    exact RelCWComplex.le_cellDim_of_nonempty_cell (n := 2) ⟨Sum.inr ⟨0, e1⟩⟩
  exact ⟨hnt, inferInstance, inferInstance, cwType_doubleMappingTelescope f hf,
    le_antisymm hle hge, hle⟩

end Witness

end Topology.CWComplex
