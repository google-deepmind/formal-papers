module

public import Mathlib.FieldTheory.Finiteness
public import Mathlib.RingTheory.Trace.Basic
public import PaperLib.InformationTheory.Coding.MinimalCode
public import PaperLib.InformationTheory.Coding.PlotkinGriesmer
public import PaperLib.InformationTheory.GeneralizedHammingWeight.Hierarchy
public import TauCeti.InformationTheory.Coding.Reindex

import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Separable
import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance
import TauCeti.InformationTheory.Coding.MinimumDistance.Operations

/-!
# Generalized Hamming Griesmer Bounds, Griesmer Codes, and Linear System Fibers

This module develops generalized Hamming Griesmer bounds, Griesmer code characterization and
parameter rigidity under shortening, and exact cardinality counting for fibers of linearly
independent linear functionals and finite-field trace systems, built on
`TauCeti.generalizedHammingWeight`
(`PaperLib.InformationTheory.GeneralizedHammingWeight.Hierarchy`):

1. **Support bridges and Wei's generalized Griesmer bound**: bridges `TauCeti.subcodeSupport` to
   `Submodule.finsetCoordSupport` (`ncard_subcodeSupport_eq_card_finsetCoordSupport`,
   `generalizedHammingWeight_le_card_finsetCoordSupport`,
   `le_generalizedHammingWeight_iff_card_finsetCoordSupport`) and proves Wei's generalized Griesmer
   bound (`TauCeti.LinearCode.griesmerBound_le_generalizedHammingWeight`).
2. **Griesmer codes (`TauCeti.LinearCode.IsGriesmerCode`)**: a nonzero linear code attaining
   `Fintype.card ι = griesmerBound q k d`, with reindexing invariance and parameter rigidity
   (`isGriesmerCode_of_le_finrank_of_le_hammingMinDist` and
   `isGriesmerCode_shorten_of_le_finrank`): any code of dimension `≥ k` and nonzero weights `≥ d`
   whose length equals `griesmerBound q k d` (`1 ≤ k, 1 ≤ d`) must have exact dimension `k`, exact
   minimum distance `d`, and be Griesmer.
3. **Linear system and trace fiber counting**: over any field `K`, a finite family of `K`-linearly
   independent functionals `f : κ → V →ₗ[K] K` yields a surjective map `LinearMap.pi f` (without
   finite-dimensionality assumptions on `V`), giving exact fiber cardinalities
   `LinearMap.natCard_fiber_pi_eq` and `LinearMap.card_filter_pi_eq` over finite fields, plus
   nondegenerate bilinear-form (`LinearMap.BilinForm.card_filter_eq_of_separatingRight`) and
   finite-field trace specializations (`FiniteField.card_filter_trace_mul_eq` and
   `FiniteField.card_filter_units_trace_mul_eq`).
4. **Non-vacuity and sharpness witnesses**: verifies Griesmer equality, Wei's monotonicity, and
   Wei's generalized Griesmer bound on the binary `[3, 2, 2]` parity-check code, exhibits a
   non-Griesmer `[3, 1, 2]` binary code, and verifies trace fiber counting and sharpness of the
   linear-independence hypothesis on `ZMod 2` functionals and `ZMod 2 × ZMod 2`.

## Main declarations

* `TauCeti.LinearCode.ncard_subcodeSupport_eq_card_finsetCoordSupport`,
  `TauCeti.LinearCode.generalizedHammingWeight_le_card_finsetCoordSupport`,
  `TauCeti.LinearCode.le_generalizedHammingWeight_iff_card_finsetCoordSupport`,
  `TauCeti.LinearCode.griesmerBound_le_generalizedHammingWeight`.
* `TauCeti.LinearCode.IsGriesmerCode`, `TauCeti.LinearCode.isGriesmerCode_def`,
  `TauCeti.LinearCode.isGriesmerCode_iff`, `TauCeti.LinearCode.isGriesmerCode_reindex_iff`,
  `TauCeti.LinearCode.isGriesmerCode_of_le_finrank_of_le_hammingMinDist`,
  `TauCeti.LinearCode.isGriesmerCode_shorten_of_le_finrank`.
* `LinearMap.surjective_pi_of_linearIndependent`, `LinearMap.natCard_fiber_pi_eq`,
  `LinearMap.card_filter_pi_eq`,
  `LinearMap.BilinForm.linearIndependent_flip_of_separatingRight`,
  `LinearMap.BilinForm.card_filter_eq_of_separatingRight`,
  `FiniteField.card_filter_trace_mul_eq`, `FiniteField.card_filter_units_trace_mul_eq`.
* `InformationTheory.isGriesmerCode_singleParityCheckCode_zmod_two_fin_three`,
  `InformationTheory.generalizedHammingWeight_singleParityCheckCode_zmod_two_fin_three`,
  `InformationTheory.not_isGriesmerCode_span_two_coords_zmod_two_fin_three`,
  `LinearMap.card_filter_pi_zmod_two_fin_three_eq`,
  `LinearMap.card_filter_pi_dependent_ne_pow`.

## References

* Hongwei Zhu, Minjia Shi, *The b-symbol weight hierarchy of the Kasami codes*, arXiv:2112.04019
  (2021) (source licensed under CC0 1.0).
-/

public section

open Finset Set TauCeti

/-! ### Support bridges and Wei's generalized Griesmer bound -/

namespace TauCeti.LinearCode

section GenHammingWeight

variable {F ι : Type*} [Field F] [Fintype ι]

/-- `TauCeti.subcodeSupport D` has the same cardinality as `D.finsetCoordSupport`. -/
theorem ncard_subcodeSupport_eq_card_finsetCoordSupport (D : Submodule F (ι → F)) :
    (subcodeSupport D).ncard = D.finsetCoordSupport.card := by
  have hset : subcodeSupport D = (D.finsetCoordSupport : Set ι) := by
    ext i
    simp [mem_subcodeSupport]
  rw [hset, Set.ncard_coe_finset]

/-- Every `r`-dimensional subcode `D ≤ C` bounds `TauCeti.generalizedHammingWeight C r` from above
by `D.finsetCoordSupport.card`. -/
theorem generalizedHammingWeight_le_card_finsetCoordSupport {C D : LinearCode F ι} {r : ℕ}
    (hDC : D ≤ C) (hDr : Module.finrank F D = r) :
    generalizedHammingWeight C r ≤ D.finsetCoordSupport.card := by
  rw [← ncard_subcodeSupport_eq_card_finsetCoordSupport D]
  exact generalizedHammingWeight_le_ncard_subcodeSupport hDC hDr

/-- Lower bounds on `TauCeti.generalizedHammingWeight C r` (`r ≤ Module.finrank F C`) are
characterized by lower bounds on `D.finsetCoordSupport.card` over all `r`-dimensional subcodes
`D ≤ C`. -/
theorem le_generalizedHammingWeight_iff_card_finsetCoordSupport {C : LinearCode F ι} {r d : ℕ}
    (hr : r ≤ Module.finrank F C) :
    d ≤ generalizedHammingWeight C r ↔ ∀ D : Submodule F (ι → F),
      D ≤ C → Module.finrank F D = r → d ≤ D.finsetCoordSupport.card := by
  rw [le_generalizedHammingWeight_iff hr]
  refine forall₂_congr fun D _ ↦ forall_congr' fun _ ↦ ?_
  rw [ncard_subcodeSupport_eq_card_finsetCoordSupport D]

/-- **Wei's generalized Griesmer bound**: over a finite field `F`, every generalized Hamming weight
`TauCeti.generalizedHammingWeight C r` (`1 ≤ r ≤ Module.finrank F C`) is at least
`griesmerBound (Fintype.card F) r (C : Set (ι → F)).hammingMinDist`. -/
theorem griesmerBound_le_generalizedHammingWeight [Fintype F] [DecidableEq F]
    {C : LinearCode F ι} {r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ Module.finrank F C) :
    griesmerBound (Fintype.card F) r (C : Set (ι → F)).hammingMinDist ≤
      generalizedHammingWeight C r := by
  classical
  obtain ⟨D, hDC, hDr, hcard⟩ := exists_subcode_ncard_subcodeSupport_eq C hrk
  let D₀ : LinearCode F ↥(subcodeSupport D) := puncture D (subcodeSupport D)
  have hD₀dim : Module.finrank F D₀ = r := by
    rw [← hDr]
    refine finrank_puncture_eq D (subcodeSupport D) fun x hxD hx0 ↦ funext fun i ↦ ?_
    by_contra hxi
    exact hxi (hx0 ⟨i, mem_subcodeSupport.mpr ⟨x, hxD, hxi⟩⟩)
  have hD₀ne : D₀ ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hD₀dim; omega
  have hD₀add : D₀.toAddSubgroup ≠ ⊥ := fun h ↦ hD₀ne (Submodule.toAddSubgroup_injective h)
  have hd_le : (C : Set (ι → F)).hammingMinDist ≤
      (D₀ : Set (↥(subcodeSupport D) → F)).hammingMinDist := by
    rw [← Submodule.coe_toAddSubgroup C, ← Submodule.coe_toAddSubgroup D₀,
      Set.le_hammingMinDist_iff_hammingNorm hD₀add]
    intro y hyD₀ hy0
    obtain ⟨x, hxD, hxy⟩ := mem_puncture.mp hyD₀
    have hx0 : x ≠ 0 := fun h0 ↦ hy0 (funext fun j ↦ by rw [← hxy j, h0]; rfl)
    have hwt : hammingNorm x = hammingNorm y := by
      rw [hammingNorm, hammingNorm]
      refine (Finset.card_bij (fun j _ ↦ j.val)
        (fun j hj ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          rwa [hxy j])
        (fun _ _ _ _ h ↦ Subtype.ext h) fun i hi ↦ ?_).symm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨⟨i, mem_subcodeSupport.mpr ⟨x, hxD, hi⟩⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [← hxy ⟨i, mem_subcodeSupport.mpr ⟨x, hxD, hi⟩⟩]
    rw [← hwt]
    exact Set.hammingMinDist_le_hammingNorm C.zero_mem (hDC hxD) hx0
  calc
    griesmerBound (Fintype.card F) r (C : Set (ι → F)).hammingMinDist
      ≤ griesmerBound (Fintype.card F) (Module.finrank F D₀)
          (D₀ : Set (↥(subcodeSupport D) → F)).hammingMinDist := by
        rw [hD₀dim]
        exact griesmerBound_mono_right hd_le _ _
    _ ≤ Fintype.card ↥(subcodeSupport D) := griesmerBound_le_card hD₀ne
    _ = generalizedHammingWeight C r := by
      rw [← hcard, Fintype.card_eq_nat_card, Nat.card_coe_set_eq]

end GenHammingWeight

/-! ### Griesmer codes and parameter rigidity -/

section GriesmerCode

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]

/-- A linear code `C : LinearCode F ι` over a finite field is a *Griesmer code* if it is nonzero
and its block length equals `griesmerBound (Fintype.card F) (Module.finrank F C) d`, where `d` is
its minimum Hamming distance. -/
def IsGriesmerCode (C : LinearCode F ι) : Prop :=
  C ≠ ⊥ ∧ Fintype.card ι =
    griesmerBound (Fintype.card F) (Module.finrank F C) (C : Set (ι → F)).hammingMinDist

/-- Definitional expansion of `TauCeti.LinearCode.IsGriesmerCode`. -/
theorem isGriesmerCode_def (C : LinearCode F ι) :
    C.IsGriesmerCode = (C ≠ ⊥ ∧ Fintype.card ι =
      griesmerBound (Fintype.card F) (Module.finrank F C) (C : Set (ι → F)).hammingMinDist) := by
  rfl

/-- Unfolding characterization of `TauCeti.LinearCode.IsGriesmerCode`. -/
theorem isGriesmerCode_iff {C : LinearCode F ι} :
    C.IsGriesmerCode ↔ C ≠ ⊥ ∧ Fintype.card ι =
      griesmerBound (Fintype.card F) (Module.finrank F C) (C : Set (ι → F)).hammingMinDist := by
  rfl

/-- Every Griesmer code is nonzero (`C ≠ ⊥`). -/
theorem IsGriesmerCode.ne_bot {C : LinearCode F ι} (hC : C.IsGriesmerCode) : C ≠ ⊥ := by
  exact hC.1

/-- Every Griesmer code attains the Griesmer bound with exact equality. -/
theorem IsGriesmerCode.card_eq {C : LinearCode F ι} (hC : C.IsGriesmerCode) :
    Fintype.card ι =
      griesmerBound (Fintype.card F) (Module.finrank F C) (C : Set (ι → F)).hammingMinDist := by
  exact hC.2

/-- Coordinate reindexing preserves the Griesmer property. -/
@[simp]
theorem isGriesmerCode_reindex_iff {κ : Type*} [Fintype κ] (C : LinearCode F ι) (e : κ ≃ ι) :
    (reindex C e).IsGriesmerCode ↔ C.IsGriesmerCode := by
  rw [isGriesmerCode_iff, isGriesmerCode_iff, finrank_reindex, hammingMinDist_reindex,
    Fintype.card_congr e]
  refine and_congr_left fun _ ↦ ?_
  constructor
  · intro hne hbot
    rw [hbot, reindex_bot] at hne
    exact hne rfl
  · intro hne hbot
    apply hne
    calc
      C = reindex C (Equiv.refl ι) := (reindex_refl C).symm
      _ = reindex (reindex C e) e.symm := by rw [reindex_reindex, Equiv.symm_trans_self]
      _ = ⊥ := by rw [hbot, reindex_bot]

private lemma griesmerBound_lt_succ_middle {q k d : ℕ} (hq : 1 ≤ q) (hd : 1 ≤ d) :
    griesmerBound q k d < griesmerBound q (k + 1) d := by
  rw [griesmerBound_def, griesmerBound_def, Finset.sum_range_succ]
  have hpos : 0 < (d + q ^ k - 1) / q ^ k :=
    Nat.div_pos (by have : 1 ≤ q ^ k := Nat.one_le_pow k q hq; omega) (Nat.pow_pos hq)
  omega

private lemma griesmerBound_lt_of_lt_right {q k d₁ d₂ : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k)
    (hd : d₁ < d₂) :
    griesmerBound q k d₁ < griesmerBound q k d₂ := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm 1 k', griesmerBound_succ hq, griesmerBound_succ hq]
  have hmono : griesmerBound q k' ((d₁ + q - 1) / q) ≤ griesmerBound q k' ((d₂ + q - 1) / q) :=
    griesmerBound_mono_right (Nat.div_le_div_right (by omega)) q k'
  omega

/-- **Parameter rigidity for Griesmer codes**: if a linear code `S` over a finite field `F` has
dimension `≥ k ≥ 1`, all nonzero weights `≥ d ≥ 1`, and length `griesmerBound (Fintype.card F) k d`,
then necessarily `Module.finrank F S = k`, its minimum distance equals `d`, and `S` is a Griesmer
code. -/
theorem isGriesmerCode_of_le_finrank_of_le_hammingMinDist {κ : Type*} [Fintype κ]
    (S : LinearCode F κ) {k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) (hdim : k ≤ Module.finrank F S)
    (hdist : ∀ y ∈ S, y ≠ 0 → d ≤ hammingNorm y)
    (hcard : Fintype.card κ = griesmerBound (Fintype.card F) k d) :
    Module.finrank F S = k ∧ (S : Set (κ → F)).hammingMinDist = d ∧ S.IsGriesmerCode := by
  have hSne : S ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega
  have hSadd : S.toAddSubgroup ≠ ⊥ := fun h ↦ hSne (Submodule.toAddSubgroup_injective h)
  have hd_le : d ≤ (S : Set (κ → F)).hammingMinDist := by
    rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm hSadd]
    exact fun y hy hy0 ↦ hdist y hy hy0
  have hgb_S : griesmerBound (Fintype.card F) (Module.finrank F S)
      (S : Set (κ → F)).hammingMinDist ≤ Fintype.card κ := griesmerBound_le_card hSne
  have hdim_eq : Module.finrank F S = k := by
    by_contra hne
    have hlt : k < Module.finrank F S := lt_of_le_of_ne hdim (Ne.symm hne)
    have hstep : griesmerBound (Fintype.card F) k d <
        griesmerBound (Fintype.card F) (k + 1) d :=
      griesmerBound_lt_succ_middle Fintype.card_pos hd
    have hmono1 := griesmerBound_mono_middle (q := Fintype.card F) (d := d) hlt
    rw [Nat.succ_eq_add_one] at hmono1
    have hmono2 := griesmerBound_mono_right hd_le (Fintype.card F) (Module.finrank F S)
    omega
  have hd_eq : (S : Set (κ → F)).hammingMinDist = d := by
    by_contra hne
    have hlt : d < (S : Set (κ → F)).hammingMinDist := lt_of_le_of_ne hd_le (Ne.symm hne)
    have hstep := griesmerBound_lt_of_lt_right (q := Fintype.card F) Fintype.card_pos hk hlt
    rw [hdim_eq] at hgb_S
    omega
  refine ⟨hdim_eq, hd_eq, hSne, ?_⟩
  rw [hdim_eq, hd_eq, hcard]

/-- **Shortening-to-Griesmer theorem**: if `C ≠ ⊥` has `k ≤ Module.finrank F (shorten C s)` for
`1 ≤ k` and the retained coordinate set `s` has size `griesmerBound (Fintype.card F) k d_1(C)`,
then `shorten C s` has exact dimension `k`, exact minimum distance `d_1(C)`, and is a Griesmer
code. -/
theorem isGriesmerCode_shorten_of_le_finrank
    {C : LinearCode F ι} (s : Set ι) [DecidablePred (· ∈ s)] {k : ℕ} (hk : 1 ≤ k) (hC : C ≠ ⊥)
    (hdim : k ≤ Module.finrank F (shorten C s))
    (hcard : Fintype.card ↥s =
      griesmerBound (Fintype.card F) k (C : Set (ι → F)).hammingMinDist) :
    Module.finrank F (shorten C s) = k ∧
      (shorten C s : Set (↥s → F)).hammingMinDist = (C : Set (ι → F)).hammingMinDist ∧
      (shorten C s).IsGriesmerCode := by
  obtain ⟨x, hxC, hx0⟩ := C.ne_bot_iff.mp hC
  have hd1 : 1 ≤ (C : Set (ι → F)).hammingMinDist :=
    Nat.succ_le_of_lt (Set.hammingMinDist_pos_iff.mpr ⟨x, hxC, 0, C.zero_mem, hx0⟩)
  have hSne : shorten C s ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega
  have hd_shorten : (C : Set (ι → F)).hammingMinDist ≤
      (shorten C s : Set (↥s → F)).hammingMinDist :=
    hammingMinDist_le_hammingMinDist_shorten C s hSne
  have hdist : ∀ y ∈ shorten C s, y ≠ 0 →
      (C : Set (ι → F)).hammingMinDist ≤ hammingNorm y := fun y hy hy0 ↦
    hd_shorten.trans (Set.hammingMinDist_le_hammingNorm (shorten C s).zero_mem hy hy0)
  exact isGriesmerCode_of_le_finrank_of_le_hammingMinDist (shorten C s) hk hd1 hdim hdist hcard

end GriesmerCode

end TauCeti.LinearCode

/-! ### Linear systems, bilinear forms, and finite-field trace fibers -/

section LinearSystemFibers

/-- Any finite `K`-linearly independent family of linear functionals `f : κ → V →ₗ[K] K` defines
a surjective linear map `LinearMap.pi f : V →ₗ[K] (κ → K)`, with no finite-dimensionality
assumption on `V`. -/
theorem LinearMap.surjective_pi_of_linearIndependent
    {K V κ : Type*} [Field K] [AddCommGroup V] [Module K V] [Finite κ]
    {f : κ → V →ₗ[K] K} (hf : LinearIndependent K f) :
    Function.Surjective (LinearMap.pi f) := by
  classical
  let _ := Fintype.ofFinite κ
  by_contra hnot
  have hlt : LinearMap.range (LinearMap.pi f) < ⊤ :=
    lt_top_iff_ne_top.mpr (fun htop ↦ hnot (LinearMap.range_eq_top.mp htop))
  obtain ⟨φ, hφ0, hker⟩ := (LinearMap.range (LinearMap.pi f)).exists_le_ker_of_lt_top hlt
  let c : κ → K := fun i ↦ φ (Pi.single i (1 : K))
  have hc0 : c ≠ 0 := by
    intro hc
    apply hφ0
    refine LinearMap.ext fun g ↦ ?_
    have hsum : g = ∑ i : κ, g i • Pi.single i (1 : K) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hsum, map_sum, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, show φ (Pi.single i (1 : K)) = c i from rfl, hc, Pi.zero_apply, smul_zero]
  have hcomb : ∑ i : κ, c i • f i = 0 := by
    ext x
    have hmem : LinearMap.pi f x ∈ LinearMap.ker φ := hker ⟨x, rfl⟩
    have hx : LinearMap.pi f x = ∑ i : κ, (f i x) • Pi.single i (1 : K) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [LinearMap.mem_ker, hx, map_sum] at hmem
    simp only [map_smul, smul_eq_mul] at hmem
    simpa [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_comm] using hmem
  exact hc0 (funext (Fintype.linearIndependent_iff.mp hf c hcomb))

/-- Over a finite field `K`, for any finite vector space `V` and finite linearly independent family
of functionals `f : κ → V →ₗ[K] K`, we have `Nat.card κ ≤ Module.finrank K V` and every target
vector `c : κ → K` has fiber cardinality `Nat.card K ^ (Module.finrank K V - Nat.card κ)`. -/
theorem LinearMap.natCard_fiber_pi_eq
    {K V κ : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V] [Finite V] [Finite κ]
    {f : κ → V →ₗ[K] K} (hf : LinearIndependent K f) (c : κ → K) :
    Nat.card κ ≤ Module.finrank K V ∧
      Nat.card {x : V // ∀ i, f i x = c i} =
        Nat.card K ^ (Module.finrank K V - Nat.card κ) := by
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite κ
  have hsurj := LinearMap.surjective_pi_of_linearIndependent hf
  obtain ⟨x₀, hx₀⟩ := hsurj c
  let T : V →ₗ[K] (κ → K) := LinearMap.pi f
  have hrange : LinearMap.range T = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrn := T.finrank_range_add_finrank_ker
  rw [hrange, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_eq_nat_card] at hrn
  have heq : LinearMap.ker T ≃ {x : V // ∀ i, f i x = c i} :=
    { toFun := fun x ↦ ⟨x.val + x₀, fun i ↦ by
        have hker_i : f i x.val = 0 := congrFun (LinearMap.mem_ker.mp x.property) i
        have hx₀_i : f i x₀ = c i := congrFun hx₀ i
        rw [map_add, hker_i, zero_add, hx₀_i]⟩
      invFun := fun y ↦ ⟨y.val - x₀, LinearMap.mem_ker.mpr (funext fun i ↦ by
        have hx₀_i : f i x₀ = c i := congrFun hx₀ i
        simp [T, y.property i, hx₀_i])⟩
      left_inv := fun _ ↦ Subtype.ext (add_sub_cancel_right _ _)
      right_inv := fun _ ↦ Subtype.ext (sub_add_cancel _ _) }
  have hcard_ker : Nat.card (LinearMap.ker T) =
      Nat.card K ^ (Module.finrank K V - Nat.card κ) := by
    let _ := Fintype.ofFinite (LinearMap.ker T)
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := K) (V := LinearMap.ker T),
      Fintype.card_eq_nat_card]
    congr 1
    omega
  exact ⟨by omega, (Nat.card_congr heq).symm.trans hcard_ker⟩

/-- `Finset.filter` version of `LinearMap.natCard_fiber_pi_eq` over finite fields. -/
theorem LinearMap.card_filter_pi_eq
    {K V κ : Type*} [Field K] [Fintype K] [DecidableEq K] [AddCommGroup V] [Module K V]
    [Fintype V] [Fintype κ] {f : κ → V →ₗ[K] K} (hf : LinearIndependent K f) (c : κ → K) :
    Fintype.card κ ≤ Module.finrank K V ∧
      (Finset.univ.filter fun x : V ↦ ∀ i, f i x = c i).card =
        Fintype.card K ^ (Module.finrank K V - Fintype.card κ) := by
  obtain ⟨hle, hcard⟩ := LinearMap.natCard_fiber_pi_eq hf c
  rw [Fintype.card_eq_nat_card (α := κ), Fintype.card_eq_nat_card (α := K)]
  refine ⟨hle, ?_⟩
  rw [← Fintype.card_coe (Finset.univ.filter fun x : V ↦ ∀ i, f i x = c i),
    Fintype.card_eq_nat_card, ← hcard]
  refine Nat.card_congr ?_
  exact
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x, (Finset.mem_filter.mp hx).2⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Pairing with a `K`-linearly independent family `v : κ → V` via a right-separating bilinear
form `B` produces a `K`-linearly independent family of functionals `fun i ↦ B.flip (v i)`. -/
theorem LinearMap.BilinForm.linearIndependent_flip_of_separatingRight
    {K V κ : Type*} [Field K] [AddCommGroup V] [Module K V]
    {B : LinearMap.BilinForm K V} (hB : B.SeparatingRight)
    {v : κ → V} (hv : LinearIndependent K v) :
    LinearIndependent K (fun i ↦ B.flip (v i)) := by
  rw [linearIndependent_iff']
  intro s c hcomb i hi
  have hsum : B.flip (∑ j ∈ s, c j • v j) = 0 := by
    simpa only [map_sum, map_smul] using hcomb
  have hzero : ∑ j ∈ s, c j • v j = 0 :=
    hB _ fun x ↦ by simpa [LinearMap.flip_apply] using DFunLike.congr_fun hsum x
  exact linearIndependent_iff'.mp hv s c hzero i hi

/-- Fiber cardinality for a linear system `∀ i, B x (v i) = c i` given by a right-separating
bilinear form `B` paired with a `K`-linearly independent family `v : κ → V`. -/
theorem LinearMap.BilinForm.card_filter_eq_of_separatingRight
    {K V κ : Type*} [Field K] [Fintype K] [DecidableEq K] [AddCommGroup V] [Module K V]
    [Fintype V] [Fintype κ] {B : LinearMap.BilinForm K V} (hB : B.SeparatingRight)
    {v : κ → V} (hv : LinearIndependent K v) (c : κ → K) :
    Fintype.card κ ≤ Module.finrank K V ∧
      (Finset.univ.filter fun x : V ↦ ∀ i, B x (v i) = c i).card =
        Fintype.card K ^ (Module.finrank K V - Fintype.card κ) := by
  have hres := LinearMap.card_filter_pi_eq
    (LinearMap.BilinForm.linearIndependent_flip_of_separatingRight hB hv) c
  refine ⟨hres.1, ?_⟩
  rw [← hres.2]
  exact congrArg Finset.card (Finset.filter_congr fun _ _ ↦ Iff.rfl)

end LinearSystemFibers

namespace FiniteField

/-- **Finite-field trace fiber counting**: for a finite field extension `L / K`, any finite
`K`-linearly independent family `β : κ → L`, and any target tuple `c : κ → K`, the solution count
`#{x : L | ∀ i, Algebra.trace K L (β i * x) = c i}` equals
`Fintype.card K ^ (Module.finrank K L - Fintype.card κ)`, and necessarily
`Fintype.card κ ≤ Module.finrank K L`. -/
theorem card_filter_trace_mul_eq
    {K L κ : Type*} [Field K] [Fintype K] [DecidableEq K] [Field L] [Fintype L] [Algebra K L]
    [Fintype κ] {β : κ → L} (hβ : LinearIndependent K β) (c : κ → K) :
    Fintype.card κ ≤ Module.finrank K L ∧
      (Finset.univ.filter fun x : L ↦ ∀ i, Algebra.trace K L (β i * x) = c i).card =
        Fintype.card K ^ (Module.finrank K L - Fintype.card κ) := by
  have _ : PerfectField K := inferInstance
  have _ : Algebra.IsIntegral K L := Algebra.IsIntegral.of_finite K L
  have _ : Algebra.IsSeparable K L := inferInstance
  have hres := LinearMap.BilinForm.card_filter_eq_of_separatingRight
    (traceForm_nondegenerate K L).2 hβ c
  refine ⟨hres.1, ?_⟩
  rw [← hres.2]
  exact congrArg Finset.card (Finset.filter_congr fun x _ ↦
    forall_congr' fun i ↦ by rw [Algebra.traceForm_apply, mul_comm])

/-- When the target vector `c : κ → K` is nonzero (`∃ i, c i ≠ 0`), every solution `x : L` to
`∀ i, Algebra.trace K L (β i * x) = c i` is automatically a unit `x ∈ Lˣ`, so the count over
`Lˣ` agrees with `Fintype.card K ^ (Module.finrank K L - Fintype.card κ)`. -/
theorem card_filter_units_trace_mul_eq
    {K L κ : Type*} [Field K] [Fintype K] [DecidableEq K] [Field L] [Fintype L] [DecidableEq L]
    [Algebra K L] [Fintype κ] {β : κ → L} (hβ : LinearIndependent K β)
    {c : κ → K} (hc : ∃ i, c i ≠ 0) :
    Fintype.card κ ≤ Module.finrank K L ∧
      (Finset.univ.filter fun x : Lˣ ↦ ∀ i, Algebra.trace K L (β i * (x : L)) = c i).card =
        Fintype.card K ^ (Module.finrank K L - Fintype.card κ) := by
  obtain ⟨hle, hcard⟩ := card_filter_trace_mul_eq hβ c
  refine ⟨hle, ?_⟩
  rw [← hcard]
  refine Finset.card_bij (fun x _ ↦ (x : L)) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ Units.ext h)
    fun y hy ↦ ?_
  · rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ _, hx.2⟩
  · have hyf := (Finset.mem_filter.mp hy).2
    have hy0 : y ≠ 0 := by
      rintro rfl
      obtain ⟨i, hi⟩ := hc
      exact hi (by simpa using (hyf i).symm)
    exact ⟨Units.mk0 y hy0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyf⟩, rfl⟩

end FiniteField

/-! ### Non-vacuity and sharpness witnesses -/

namespace InformationTheory

section Witnesses

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma finrank_singleParityCheckCode_zmod_two_fin_three :
    Module.finrank (ZMod 2) (singleParityCheckCode (ZMod 2) (Fin 3)) = 2 := by
  let S : (Fin 3 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun v ↦ ∑ i : Fin 3, v i
      map_add' := fun u v ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun a u ↦ by simp [Finset.mul_sum] }
  have hker : singleParityCheckCode (ZMod 2) (Fin 3) = LinearMap.ker S := by
    ext v
    rw [mem_singleParityCheckCode, LinearMap.mem_ker]
    rfl
  have hsurj : LinearMap.range S = ⊤ := by
    rw [eq_top_iff]
    intro a _
    refine ⟨Pi.single 0 a, ?_⟩
    simp [S, Fin.sum_univ_three]
  have hrn := S.finrank_range_add_finrank_ker
  rw [hsurj, finrank_top, Module.finrank_self, ← hker, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at hrn
  omega

private lemma hammingMinDist_singleParityCheckCode_zmod_two_fin_three :
    (singleParityCheckCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)).hammingMinDist = 2 := by
  let C := singleParityCheckCode (ZMod 2) (Fin 3)
  let c₀ : Fin 3 → ZMod 2 := ![1, 1, 0]
  have hc₀ : c₀ ∈ C := by
    rw [mem_singleParityCheckCode]
    decide
  have hc₀ne : c₀ ≠ 0 := by decide
  have hc₀wt : hammingNorm c₀ = 2 := by decide
  refine le_antisymm ?_ ?_
  · exact le_trans (Set.hammingMinDist_le_hammingNorm C.zero_mem hc₀ hc₀ne) (le_of_eq hc₀wt)
  · have hCne : C.toAddSubgroup ≠ ⊥ := fun hbot ↦ by
      have : c₀ ∈ (⊥ : AddSubgroup (Fin 3 → ZMod 2)) := hbot ▸ hc₀
      exact hc₀ne this
    rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm hCne]
    intro x hx hx0
    have hsum : x 0 + x 1 + x 2 = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using (mem_singleParityCheckCode _ _).mp hx
    rcases zmod_two_eq_zero_or_one (x 0) with h0 | h0 <;>
      rcases zmod_two_eq_zero_or_one (x 1) with h1 | h1 <;>
      rcases zmod_two_eq_zero_or_one (x 2) with h2 | h2
    · exact absurd (funext fun i ↦ by fin_cases i <;> assumption) hx0
    · simp [h0, h1, h2] at hsum
    · simp [h0, h1, h2] at hsum
    · exact le_of_eq (by
        have h : x = ![0, 1, 1] := funext fun i ↦ by fin_cases i <;> assumption
        rw [h]; decide)
    · simp [h0, h1, h2] at hsum
    · exact le_of_eq (by
        have h : x = ![1, 0, 1] := funext fun i ↦ by fin_cases i <;> assumption
        rw [h]; decide)
    · exact le_of_eq (by
        have h : x = ![1, 1, 0] := funext fun i ↦ by fin_cases i <;> assumption
        rw [h]; decide)
    · rw [h0, h1, h2] at hsum
      exact absurd hsum (by decide)

/-- Positive Griesmer witness: the binary `[3, 2, 2]_2` single-parity-check code is a Griesmer
code (`3 = griesmerBound 2 2 2`). -/
theorem isGriesmerCode_singleParityCheckCode_zmod_two_fin_three :
    LinearCode.IsGriesmerCode (singleParityCheckCode (ZMod 2) (Fin 3)) := by
  have hCne : singleParityCheckCode (ZMod 2) (Fin 3) ≠ ⊥ := by
    intro hbot
    have hdim := finrank_singleParityCheckCode_zmod_two_fin_three
    rw [hbot, finrank_bot] at hdim
    omega
  refine ⟨hCne, ?_⟩
  rw [Fintype.card_fin, ZMod.card, finrank_singleParityCheckCode_zmod_two_fin_three,
    hammingMinDist_singleParityCheckCode_zmod_two_fin_three]
  simp [griesmerBound_def, Finset.sum_range_succ]

/-- Positive generalized Hamming weight witness: the binary `[3, 2, 2]_2` single-parity-check code
has generalized Hamming weights `d_1 = 2` and `d_2 = 3`, strictly increasing and attaining Wei's
generalized Griesmer bound. -/
theorem generalizedHammingWeight_singleParityCheckCode_zmod_two_fin_three :
    generalizedHammingWeight (singleParityCheckCode (ZMod 2) (Fin 3)) 1 = 2 ∧
      generalizedHammingWeight (singleParityCheckCode (ZMod 2) (Fin 3)) 2 = 3 := by
  let C : LinearCode (ZMod 2) (Fin 3) := singleParityCheckCode (ZMod 2) (Fin 3)
  have hCne : C ≠ ⊥ := by
    intro hbot
    have hdim := finrank_singleParityCheckCode_zmod_two_fin_three
    change singleParityCheckCode (ZMod 2) (Fin 3) = ⊥ at hbot
    rw [hbot, finrank_bot] at hdim
    omega
  have hd1 : generalizedHammingWeight C 1 = 2 := by
    rw [generalizedHammingWeight_one_eq_hammingMinDist hCne,
      hammingMinDist_singleParityCheckCode_zmod_two_fin_three]
  have hd2_lt : generalizedHammingWeight C 1 < generalizedHammingWeight C 2 := by
    apply generalizedHammingWeight_lt_succ
    rw [finrank_singleParityCheckCode_zmod_two_fin_three]
  have hd2_le : generalizedHammingWeight C 2 ≤ 3 := by
    simpa [Fintype.card_fin] using
      generalizedHammingWeight_le_card C (by rw [finrank_singleParityCheckCode_zmod_two_fin_three])
  rw [hd1] at hd2_lt
  have hd2 : generalizedHammingWeight C 2 = 3 := by omega
  exact ⟨hd1, hd2⟩

/-- Negative witness: the binary `[3, 1, 2]_2` code generated by `(0, 1, 1)` is nonzero yet fails
to be a Griesmer code (`3 ≠ griesmerBound 2 1 2 = 2`). -/
theorem not_isGriesmerCode_span_two_coords_zmod_two_fin_three :
    ∃ C : LinearCode (ZMod 2) (Fin 3), C ≠ ⊥ ∧ ¬ C.IsGriesmerCode := by
  let x₀ : Fin 3 → ZMod 2 := ![0, 1, 1]
  let C : LinearCode (ZMod 2) (Fin 3) := Submodule.span (ZMod 2) {x₀}
  have hx₀ne : x₀ ≠ 0 := by decide
  have hCne : C ≠ ⊥ := by
    intro hbot
    have hmem : x₀ ∈ (⊥ : Submodule (ZMod 2) (Fin 3 → ZMod 2)) :=
      hbot ▸ Submodule.subset_span (Set.mem_singleton x₀)
    exact hx₀ne (by simpa using hmem)
  have hdim : Module.finrank (ZMod 2) C = 1 := finrank_span_singleton hx₀ne
  have hdist : (C : Set (Fin 3 → ZMod 2)).hammingMinDist = 2 := by
    refine le_antisymm ?_ ?_
    · refine le_trans
        (Set.hammingMinDist_le_hammingNorm C.zero_mem (Submodule.subset_span rfl) hx₀ne)
        (le_of_eq (by decide))
    · have hCadd : C.toAddSubgroup ≠ ⊥ := fun h ↦ hCne (Submodule.toAddSubgroup_injective h)
      rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm hCadd]
      intro x hx hx0
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rcases zmod_two_eq_zero_or_one a with rfl | rfl
      · exact absurd (by simp) hx0
      · rw [one_smul]
        decide
  refine ⟨C, hCne, fun hgr ↦ ?_⟩
  have hcard := LinearCode.IsGriesmerCode.card_eq hgr
  rw [Fintype.card_fin, ZMod.card, hdim, hdist, griesmerBound_one_middle] at hcard
  omega

end Witnesses

end InformationTheory

section LinearFiberWitnesses

/-- Positive linear-fiber witness: on `(Fin 3 → ZMod 2)`, the two coordinate projections
`i ↦ LinearMap.proj i` are linearly independent and cut any target pair down to exact cardinality
`2 ^ (3 - 2) = 2`. -/
theorem LinearMap.card_filter_pi_zmod_two_fin_three_eq (c : Fin 2 → ZMod 2) :
    (Finset.univ.filter fun x : Fin 3 → ZMod 2 ↦ ∀ i : Fin 2, x i.castSucc = c i).card = 2 := by
  let f : Fin 2 → (Fin 3 → ZMod 2) →ₗ[ZMod 2] ZMod 2 := fun i ↦ LinearMap.proj i.castSucc
  have hf : LinearIndependent (ZMod 2) f := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have hev := DFunLike.congr_fun ha (Pi.single i.castSucc (1 : ZMod 2))
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      LinearMap.zero_apply, smul_eq_mul, f] at hev
    rw [Finset.sum_eq_single i] at hev
    · simpa using hev
    · intro j _ hji
      have hne : j.castSucc ≠ i.castSucc := fun h ↦ hji (Fin.ext (by
        have := congrArg Fin.val h
        simpa using this))
      simp [hne.symm]
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem
  have hres := (LinearMap.card_filter_pi_eq hf c).2
  rw [ZMod.card, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_fin] at hres
  simpa [f, LinearMap.proj_apply] using hres

/-- Sharpness counterexample for linear independence in `LinearMap.card_filter_pi_eq`:
for two linearly dependent functionals `(f₀, f₁) = (proj 0, proj 0)` on `Fin 3 → ZMod 2`, the
target `(0, 1)` gives `0` solutions rather than `2 ^ (3 - 2) = 2`. -/
theorem LinearMap.card_filter_pi_dependent_ne_pow :
    ∃ (f : Fin 2 → (Fin 3 → ZMod 2) →ₗ[ZMod 2] ZMod 2) (c : Fin 2 → ZMod 2),
      ¬ LinearIndependent (ZMod 2) f ∧
      (Finset.univ.filter fun x : Fin 3 → ZMod 2 ↦ ∀ i, f i x = c i).card ≠
        Fintype.card (ZMod 2) ^
          (Module.finrank (ZMod 2) (Fin 3 → ZMod 2) - Fintype.card (Fin 2)) := by
  let f : Fin 2 → (Fin 3 → ZMod 2) →ₗ[ZMod 2] ZMod 2 := fun _ ↦ LinearMap.proj 0
  let c : Fin 2 → ZMod 2 := ![0, 1]
  refine ⟨f, c, fun hli ↦ ?_, ?_⟩
  · have hsum : (1 : ZMod 2) • f 0 + (1 : ZMod 2) • f 1 = 0 := by
      ext x
      simp [f, CharTwo.add_self_eq_zero]
    have hc := Fintype.linearIndependent_iff.mp hli (fun _ ↦ 1) (by
      simpa only [Fin.sum_univ_two] using hsum) 0
    exact one_ne_zero hc
  · have hempty : (Finset.univ.filter fun x : Fin 3 → ZMod 2 ↦ ∀ i, f i x = c i) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _ hfx
      have h0 : x 0 = 0 := by simpa [f, c] using hfx 0
      have h1 : x 0 = 1 := by simpa [f, c] using hfx 1
      exact zero_ne_one (h0.symm.trans h1)
    rw [hempty, Finset.card_empty, ZMod.card, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      Fintype.card_fin]
    decide

end LinearFiberWitnesses
