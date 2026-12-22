module

public import PaperLib.LinearAlgebra.LinearSet.WeightRedeiStep

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Prime-Characteristic Line Multiplicity Under the Storme–Sziklai Direction Bound

Let `F` be a finite field of characteristic `p = ringChar F` and cardinality `q = Nat.card F`,
and let `V` be a finite-dimensional `F`-vector space of dimension `n = Module.finrank F V ≥ 2`.
For a point set `S ⊆ V` of size `S.ncard = q ^ (n - 1)` with projective direction set
`D = Projectivization.affineDirectionSet F S ⊆ ℙ F V`, Storme and Sziklai (2001, Theorem 9)
showed that whenever `D` satisfies the strict Rédei-type bound
`2 * D.ncard < (q + 3) * q ^ (n - 2) + 2 * Projectivization.qSum q (n - 2)`,
every affine line in a determined direction `R ∈ D` meets `S` in a multiple of `p` points
(`Projectivization.HasAffineLineMultiplicityDvd F (ringChar F) S`).

Building on the affine-coset, planar Rédei slice, and hyperplane-pencil infrastructure in
`LinearAlgebra.LinearSet.WeightRedeiStep`, we establish this by introducing the one-point line
carrier `lineOnePointCarrier F S R` and its `F`-period submodule
`lineOnePointPeriodSubmodule F S R`, partitioning `Projectivization.linePencil R` across one
versus at least two `D`-contained projective hyperplanes through `R`, and providing four
sharpness theorems.

## Main declarations

* `LinearAlgebra.LinearSet.WeightRedeiProj.lineOnePointCarrier`
* `LinearAlgebra.LinearSet.WeightRedeiProj.lineOnePointPeriodSubmodule`
* `LinearAlgebra.LinearSet.WeightRedeiProj.hasAffineLineMultiplicityDvd_ringChar_of_direction_bound`
* `LinearAlgebra.LinearSet.WeightRedeiProj.parabolicCylinderThree`
* `LinearAlgebra.LinearSet.WeightRedeiProj.hyperbolicParaboloidTwo`
* `LinearAlgebra.LinearSet.WeightRedeiProj.sharpness_direction_bound_fin_three_zmod_three`
* `LinearAlgebra.LinearSet.WeightRedeiProj.sharpness_direction_bound_fin_three_zmod_two`
* `LinearAlgebra.LinearSet.WeightRedeiProj.sharpness_direction_bound_planar_zmod_three`
* `LinearAlgebra.LinearSet.WeightRedeiProj.sharpness_cardinality_hyp_fin_two_zmod_three`

## References

* Olga Polverino, Paolo Santonastaso, John Sheekey, Ferdinando Zullo, *Divisible linear rank
  metric codes*, arXiv:2211.08180 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped LinearAlgebra.Projectivization LinearAlgebra.LinearSet.WeightRedeiStep

namespace LinearAlgebra.LinearSet.WeightRedeiProj

universe u v

/-! ### 1. One-Point Line Carrier, Period Submodule, and Main Theorem -/

section PeriodSubmoduleAndMain

private theorem finite_subspace {F : Type*} [Field F] [Finite F] {V : Type*} [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] : Finite (Projectivization.Subspace F V) := by
  have : Finite V := Module.finite_of_finite F
  exact Finite.of_injective (fun L : Projectivization.Subspace F V ↦ (L : Set (ℙ F V)))
    SetLike.coe_injective

private theorem card_filter_linePencil_le
    {F : Type u} {V : Type v} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {R : ℙ F V} {Pfin : Finset (Projectivization.Subspace F V)}
    (hPfin : (Pfin : Set (Projectivization.Subspace F V)) = Projectivization.linePencil R)
    {W : Projectivization.Subspace F V}
    [DecidablePred fun L : Projectivization.Subspace F V ↦ L ≤ W]
    (hRW : R ∈ W) :
    (Pfin.filter fun L ↦ L ≤ W).card =
      Projectivization.qSum (Nat.card F) (Module.finrank F W.submodule - 1) := by
  have : Finite V := Module.finite_of_finite F
  have : Finite (Projectivization.Subspace F V) := finite_subspace
  rw [← Projectivization.ncard_linePencil_le_subspace hRW, ← Set.ncard_coe_finset]
  congr 1
  ext L
  rw [Finset.mem_coe, Finset.mem_filter, ← Finset.mem_coe, hPfin]
  rfl

/-- The carrier `{v : V | (S ∩ Projectivization.affineLine F v R).ncard = 1}` of basepoints whose
affine line in direction `R` meets `S` in a single point. -/
@[expose]
def lineOnePointCarrier (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (S : Set V) (R : ℙ F V) : Set V :=
  {v : V | (S ∩ Projectivization.affineLine F v R).ncard = 1}

/-- Definitional unfolding of `lineOnePointCarrier`. -/
theorem lineOnePointCarrier_def (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (S : Set V) (R : ℙ F V) :
    lineOnePointCarrier F S R =
      {v : V | (S ∩ Projectivization.affineLine F v R).ncard = 1} := rfl

/-- Membership characterization for `lineOnePointCarrier`. -/
@[scoped simp]
theorem mem_lineOnePointCarrier_iff
    {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    {S : Set V} {R : ℙ F V} {v : V} :
    v ∈ lineOnePointCarrier F S R ↔
      (S ∩ Projectivization.affineLine F v R).ncard = 1 := Iff.rfl

/-- When `1 ≤ Module.finrank F V`, `S.ncard = Nat.card F ^ (Module.finrank F V - 1)`, and
`R ∉ Projectivization.affineDirectionSet F S`, `lineOnePointCarrier F S R` equals `Set.univ`. -/
theorem lineOnePointCarrier_eq_univ_of_notMem
    {F : Type u} {V : Type v} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (hn : 1 ≤ Module.finrank F V) {S : Set V}
    (hS : S.ncard = Nat.card F ^ (Module.finrank F V - 1))
    {R : ℙ F V} (hR : R ∉ Projectivization.affineDirectionSet F S) :
    lineOnePointCarrier F S R = Set.univ := by
  let _ := hn
  ext v
  rw [mem_lineOnePointCarrier_iff]
  simp only [Set.mem_univ, iff_true]
  exact Projectivization.ncard_inter_affineLine_eq_one_of_notMem hS hR v

/-- The `F`-period submodule of `lineOnePointCarrier F S R`: the `F`-submodule of vectors `z : V`
such that every `F`-multiple `c • z` preserves membership in `lineOnePointCarrier F S R` under
translation. -/
@[expose]
def lineOnePointPeriodSubmodule (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (S : Set V) (R : ℙ F V) : Submodule F V where
  carrier := {z : V | ∀ c : F, ∀ v : V,
    v ∈ lineOnePointCarrier F S R ↔ v + c • z ∈ lineOnePointCarrier F S R}
  zero_mem' c v := by
    rw [smul_zero, add_zero]
  add_mem' {z₁ z₂} hz₁ hz₂ c v := by
    rw [smul_add, ← add_assoc]
    exact (hz₁ c v).trans (hz₂ c (v + c • z₁))
  smul_mem' a {z} hz c v := by
    rw [smul_smul]
    exact hz (c * a) v

/-- Membership characterization for `lineOnePointPeriodSubmodule`. -/
theorem mem_lineOnePointPeriodSubmodule_iff
    {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    {S : Set V} {R : ℙ F V} {z : V} :
    z ∈ lineOnePointPeriodSubmodule F S R ↔
      ∀ c : F, ∀ v : V,
        v ∈ lineOnePointCarrier F S R ↔ v + c • z ∈ lineOnePointCarrier F S R := Iff.rfl

/-- The underlying `1`-dimensional subspace `R.submodule` is always contained in
`lineOnePointPeriodSubmodule F S R`. -/
theorem submodule_le_lineOnePointPeriodSubmodule
    (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (S : Set V) (R : ℙ F V) :
    R.submodule ≤ lineOnePointPeriodSubmodule F S R := by
  intro z hz
  rw [mem_lineOnePointPeriodSubmodule_iff]
  intro c v
  have hmem : v + c • z ∈ Projectivization.affineLine F v R := by
    rw [Projectivization.mem_affineLine_iff, add_sub_cancel_left]
    exact R.submodule.smul_mem c hz
  rw [lineOnePointCarrier_def, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    Projectivization.affineLine_eq_of_mem F hmem]

private theorem two_mul_ncard_directionSet_eq_add_sum
    {F : Type u} {V : Type v} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {D : Set (ℙ F V)} {R : ℙ F V} (hR : R ∈ D)
    (Pfin : Finset (Projectivization.Subspace F V))
    (hPfin : (Pfin : Set (Projectivization.Subspace F V)) = Projectivization.linePencil R) :
    2 * D.ncard = 2 + ∑ L ∈ Pfin, 2 * (((L : Set (ℙ F V)) ∩ D) \ {R}).ncard := by
  classical
  have : Finite V := Module.finite_of_finite F
  let f : Projectivization.Subspace F V → Finset (ℙ F V) := fun L ↦
    (Set.toFinite (((L : Set (ℙ F V)) ∩ D) \ {R})).toFinset
  have hdisj : (Pfin : Set (Projectivization.Subspace F V)).PairwiseDisjoint f := by
    intro L₁ hL₁ L₂ hL₂ hne
    change Disjoint (f L₁) (f L₂)
    rw [Finset.disjoint_left]
    intro Q hQ₁ hQ₂
    have h1 := (Set.Finite.mem_toFinset _).mp hQ₁
    have h2 := (Set.Finite.mem_toFinset _).mp hQ₂
    have hL₁p : L₁ ∈ Projectivization.linePencil R := hPfin ▸ hL₁
    have hL₂p : L₂ ∈ Projectivization.linePencil R := hPfin ▸ hL₂
    exact Set.disjoint_left.mp (Projectivization.linePencil_pairwiseDisjoint R hL₁p hL₂p hne)
      ⟨h1.1.1, h1.2⟩ ⟨h2.1.1, h2.2⟩
  have hbi : Pfin.biUnion f = (Set.toFinite (D \ {R})).toFinset := by
    ext Q
    simp only [Finset.mem_biUnion, Set.Finite.mem_toFinset, f, Set.mem_sdiff,
      Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, _, ⟨_, hQD⟩, hQR⟩
      exact ⟨hQD, hQR⟩
    · rintro ⟨hQD, hQR⟩
      have hmem : Q ∈ (Set.univ : Set (ℙ F V)) \ {R} := ⟨trivial, hQR⟩
      rw [← Projectivization.biUnion_linePencil_diff_singleton R] at hmem
      obtain ⟨L, hLp, hQL, _⟩ := Set.mem_iUnion₂.mp hmem
      have hLin : L ∈ Pfin := by
        have h1 : L ∈ (Pfin : Set _) := hPfin.symm ▸ hLp
        exact h1
      exact ⟨L, hLin, ⟨hQL, hQD⟩, hQR⟩
  have hDsdiff : (D \ {R}).ncard = ∑ L ∈ Pfin, (((L : Set (ℙ F V)) ∩ D) \ {R}).ncard := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _), ← hbi, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    exact (Set.ncard_eq_toFinset_card _ (Set.toFinite _)).symm
  have hD_add : D.ncard = 1 + (D \ {R}).ncard := by
    have hpos : 1 ≤ D.ncard := (Set.ncard_pos (Set.toFinite D)).mpr ⟨R, hR⟩
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hR), Set.ncard_singleton]
    omega
  rw [hD_add, Nat.mul_add, mul_one, hDsdiff, Finset.mul_sum]

private theorem two_mul_ncard_ge_of_hyperplane_pencil_bound
    {F : Type u} {V : Type v} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (hn : 3 ≤ Module.finrank F V)
    {D : Set (ℙ F V)} {R : ℙ F V} (hR : R ∈ D)
    {H₀ : Projectivization.Subspace F V} (hRH₀ : R ∈ H₀)
    (hH₀_dim : Module.finrank F H₀.submodule = Module.finrank F V - 1)
    (hH₀_sub : (H₀ : Set (ℙ F V)) ⊆ D)
    (houtside : ∀ L ∈ Projectivization.linePencil R, ¬ L ≤ H₀ →
      Nat.card F + 1 ≤ 2 * (((L : Set (ℙ F V)) ∩ D) \ {R}).ncard) :
    (Nat.card F + 3) * Nat.card F ^ (Module.finrank F V - 2) +
      2 * Projectivization.qSum (Nat.card F) (Module.finrank F V - 2) ≤ 2 * D.ncard := by
  classical
  have : Finite V := Module.finite_of_finite F
  have : Finite (Projectivization.Subspace F V) := finite_subspace
  let Pfin : Finset (Projectivization.Subspace F V) :=
    (Set.toFinite (Projectivization.linePencil R)).toFinset
  have hPfin_coe : (Pfin : Set (Projectivization.Subspace F V)) = Projectivization.linePencil R :=
    Set.Finite.coe_toFinset _
  have hsum := two_mul_ncard_directionSet_eq_add_sum hR Pfin hPfin_coe
  let Pin : Finset (Projectivization.Subspace F V) := Pfin.filter fun L ↦ L ≤ H₀
  let Pout : Finset (Projectivization.Subspace F V) := Pfin.filter fun L ↦ ¬ L ≤ H₀
  have hPfin_card : Pfin.card = Projectivization.qSum (Nat.card F) (Module.finrank F V - 1) := by
    rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _), Projectivization.ncard_linePencil]
  have hPin_card : Pin.card = Projectivization.qSum (Nat.card F) (Module.finrank F V - 2) := by
    have h1 := card_filter_linePencil_le hPfin_coe hRH₀
    rw [hH₀_dim, Nat.sub_sub] at h1
    exact h1
  have hPout_card : Pout.card = Nat.card F ^ (Module.finrank F V - 2) := by
    have htot := Finset.card_filter_add_card_filter_not (p := fun L ↦ L ≤ H₀) (s := Pfin)
    change Pin.card + Pout.card = Pfin.card at htot
    rw [hPin_card, hPfin_card,
      show Module.finrank F V - 1 = (Module.finrank F V - 2) + 1 by omega,
      Projectivization.qSum_succ] at htot
    omega
  have hsplit : ∑ L ∈ Pfin, 2 * (((L : Set (ℙ F V)) ∩ D) \ {R}).ncard =
      ∑ L ∈ Pin, 2 * (((L : Set (ℙ F V)) ∩ D) \ {R}).ncard +
        ∑ L ∈ Pout, 2 * (((L : Set (ℙ F V)) ∩ D) \ {R}).ncard :=
    (Finset.sum_filter_add_sum_filter_not Pfin (fun L ↦ L ≤ H₀) _).symm
  have hin_eq : ∀ L ∈ Pin, 2 * (((L : Set (ℙ F V)) ∩ D) \ {R}).ncard = 2 * Nat.card F := by
    intro L hL
    obtain ⟨hLp_mem, hLH₀⟩ := Finset.mem_filter.mp hL
    have hLp : L ∈ Projectivization.linePencil R := (Set.Finite.mem_toFinset _).mp hLp_mem
    have hsubL : (L : Set (ℙ F V)) ⊆ D := fun x hx ↦ hH₀_sub (hLH₀ hx)
    rw [WeightRedeiStep.ncard_sdiff_singleton_eq_card_of_subset hLp hsubL]
  have hout_ge : ∀ L ∈ Pout,
      Nat.card F + 1 ≤ 2 * (((L : Set (ℙ F V)) ∩ D) \ {R}).ncard := by
    intro L hL
    obtain ⟨hLp_mem, hnotLH₀⟩ := Finset.mem_filter.mp hL
    exact houtside L ((Set.Finite.mem_toFinset _).mp hLp_mem) hnotLH₀
  have hPin_sum : ∑ L ∈ Pin, 2 * (((L : Set (ℙ F V)) ∩ D) \ {R}).ncard =
      Pin.card * (2 * Nat.card F) := by
    rw [Finset.sum_congr rfl hin_eq, Finset.sum_const, smul_eq_mul]
  have hPout_sum : Pout.card * (Nat.card F + 1) ≤
      ∑ L ∈ Pout, 2 * (((L : Set (ℙ F V)) ∩ D) \ {R}).ncard := by
    calc Pout.card * (Nat.card F + 1)
        = ∑ _L ∈ Pout, (Nat.card F + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ L ∈ Pout, 2 * (((L : Set (ℙ F V)) ∩ D) \ {R}).ncard := Finset.sum_le_sum hout_ge
  rw [hsum, hsplit, hPin_sum, hPin_card]
  rw [hPout_card] at hPout_sum
  have hqSum_id : 2 + Projectivization.qSum (Nat.card F) (Module.finrank F V - 2) *
      (2 * Nat.card F) + Nat.card F ^ (Module.finrank F V - 2) * (Nat.card F + 1) =
      (Nat.card F + 3) * Nat.card F ^ (Module.finrank F V - 2) +
        2 * Projectivization.qSum (Nat.card F) (Module.finrank F V - 2) := by
    have hhorner : Nat.card F * Projectivization.qSum (Nat.card F) (Module.finrank F V - 2) + 1 =
        Projectivization.qSum (Nat.card F) (Module.finrank F V - 2) +
          Nat.card F ^ (Module.finrank F V - 2) := by
      rw [← Projectivization.qSum_succ_eq_mul_add_one, ← Projectivization.qSum_succ]
    linarith
  linarith

private theorem period_break_two_mul_ncard_sdiff_ge
    {F : Type u} {V : Type v} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (hn : 3 ≤ Module.finrank F V) {S : Set V}
    (hS : S.ncard = Nat.card F ^ (Module.finrank F V - 1))
    {R : ℙ F V} (hR : R ∈ Projectivization.affineDirectionSet F S)
    {L : Projectivization.Subspace F V} (hL : L ∈ Projectivization.linePencil R)
    (hnot_sub : ¬ ((L : Set (ℙ F V)) ⊆ Projectivization.affineDirectionSet F S))
    (hnot_per : ¬ L ≤ (lineOnePointPeriodSubmodule F S R).projectivization) :
    Nat.card F + 1 ≤
      2 * (((L : Set (ℙ F V)) ∩ Projectivization.affineDirectionSet F S) \ {R}).ncard := by
  have : Finite V := Module.finite_of_finite F
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  have hnot_le_sub : ¬ L.submodule ≤ lineOnePointPeriodSubmodule F S R := fun hle ↦
    hnot_per (by
      rw [← Projectivization.Subspace.submodule.map_rel_iff,
        Projectivization.Subspace.submodule.apply_symm_apply]
      exact hle)
  obtain ⟨z, hzL, hznot⟩ := Set.not_subset.mp hnot_le_sub
  rw [SetLike.mem_coe, mem_lineOnePointPeriodSubmodule_iff] at hznot
  push Not at hznot
  obtain ⟨c₀, v₁, hiff⟩ := hznot
  have hex_pair : ∃ p₁ p₂ : V,
      p₁ ∈ lineOnePointCarrier F S R ∧ p₂ ∉ lineOnePointCarrier F S R ∧
        p₂ - p₁ ∈ L.submodule := by
    rcases hiff with ⟨hv₁, hv₂⟩ | ⟨hv₁, hv₂⟩
    · refine ⟨v₁, v₁ + c₀ • z, hv₁, hv₂, ?_⟩
      rw [add_sub_cancel_left]
      exact L.submodule.smul_mem c₀ hzL
    · refine ⟨v₁ + c₀ • z, v₁, hv₂, hv₁, ?_⟩
      have hneg : v₁ - (v₁ + c₀ • z) = (-c₀) • z := by
        rw [neg_smul]
        abel
      rw [hneg]
      exact L.submodule.smul_mem (-c₀) hzL
  obtain ⟨p₁, p₂, hp₁, hp₂, hp₂₁⟩ := hex_pair
  have hp₁_card : (S ∩ Projectivization.affineLine F p₁ R).ncard = 1 := hp₁
  have hndvd1 : ¬ ringChar F ∣ (S ∩ Projectivization.affineLine F p₁ R).ncard := by
    rw [hp₁_card]
    exact hp.not_dvd_one
  refine WeightRedeiStep.two_mul_ncard_sdiff_ge_of_slice_secant
    (by omega) hS hR hL hnot_sub hndvd1 ?_
  let W := L.submodule
  have : Finite W := Module.finite_of_finite F
  let T : Set W := {x : W | p₁ + (x : V) ∈ S}
  have hrW : R.rep ∈ W := by
    have hmk : Projectivization.mk F R.rep R.rep_ne_zero ∈ L := by
      rw [R.mk_rep]
      exact hL.1
    exact (Projectivization.Subspace.mem_submodule_iff L R.rep_ne_zero).mpr hmk
  let R' : ℙ F W := Projectivization.mk F ⟨R.rep, hrW⟩
    (fun h ↦ R.rep_ne_zero (congrArg Subtype.val h))
  have hT_card : T.ncard = Nat.card F ^ (Module.finrank F W - 1) := by
    have hcos := WeightRedeiStep.ncard_inter_affineSubspaceCoset_eq_pow_of_not_subset
      (by omega) hS hnot_sub p₁
    rw [← hcos]
    refine Set.ncard_congr (fun x _ ↦ p₁ + (x : V))
      (fun x hx ↦ ⟨hx, by
        rw [WeightRedeiStep.mem_affineSubspaceCoset_iff, add_sub_cancel_left]
        exact x.property⟩)
      (fun x₁ x₂ _ _ h ↦ Subtype.ext (add_left_cancel h))
      (fun w ⟨hwS, hwL⟩ ↦ ⟨⟨w - p₁, hwL⟩, by
        change p₁ + (w - p₁) ∈ S
        rwa [add_sub_cancel], add_sub_cancel p₁ w⟩)
  have hR'_mem : R' ∈ Projectivization.affineDirectionSet F T := by
    by_contra hnotR'
    let x₂ : W := ⟨p₂ - p₁, hp₂₁⟩
    have hone := Projectivization.ncard_inter_affineLine_eq_one_of_notMem hT_card hnotR' x₂
    have heq_p₂ : (T ∩ Projectivization.affineLine F x₂ R').ncard =
        (S ∩ Projectivization.affineLine F p₂ R).ncard := by
      refine Set.ncard_congr (fun y _ ↦ p₁ + (y : V))
        (fun y ⟨hyT, hyL⟩ ↦ ⟨hyT, ?_⟩)
        (fun y₁ y₂ _ _ h ↦ Subtype.ext (add_left_cancel h))
        (fun w ⟨hwS, hwL⟩ ↦ ?_)
      · rw [Projectivization.mem_affineLine_iff, Projectivization.submodule_mk,
          Submodule.mem_span_singleton] at hyL
        obtain ⟨c, hc⟩ := hyL
        have hcV : (y : V) - (p₂ - p₁) = c • R.rep := (congrArg Subtype.val hc).symm
        rw [Projectivization.mem_affineLine_iff]
        have hsub : (p₁ + (y : V)) - p₂ = (y : V) - (p₂ - p₁) := by abel
        have hrep : R.rep ∈ R.submodule := by
          suffices h : R.rep ∈ (Projectivization.mk F R.rep R.rep_ne_zero).submodule by
            rwa [R.mk_rep] at h
          rw [Projectivization.submodule_mk]
          exact Submodule.mem_span_singleton_self R.rep
        rw [hsub, hcV]
        exact R.submodule.smul_mem c hrep
      · rw [Projectivization.mem_affineLine_iff] at hwL
        have hwL' : w - p₂ ∈ (Projectivization.mk F R.rep R.rep_ne_zero).submodule := by
          rwa [R.mk_rep]
        rw [Projectivization.submodule_mk, Submodule.mem_span_singleton] at hwL'
        obtain ⟨c, hc⟩ := hwL'
        let y : W := x₂ + c • ⟨R.rep, hrW⟩
        have hpy : p₁ + (y : V) = w := by
          change p₁ + ((p₂ - p₁) + c • R.rep) = w
          have h1 : p₁ + ((p₂ - p₁) + c • R.rep) = p₂ + c • R.rep := by abel
          rw [h1, hc, add_sub_cancel]
        refine ⟨y, ⟨?_, ?_⟩, hpy⟩
        · change p₁ + (y : V) ∈ S
          rwa [hpy]
        · rw [Projectivization.mem_affineLine_iff, Projectivization.submodule_mk,
            Submodule.mem_span_singleton]
          exact ⟨c, by simp [y]⟩
    rw [heq_p₂] at hone
    exact hp₂ hone
  obtain ⟨x₁, hx₁, x₂, hx₂, hne_x, hmk_x⟩ := Projectivization.mem_affineDirectionSet_iff.mp hR'_mem
  refine ⟨x₁, x₂, hx₁, hx₂, sub_ne_zero.mp hne_x, ?_⟩
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff F _ _ hne_x _).mp hmk_x
  have hcV : (c : F) • R.rep = (x₁ : V) - (x₂ : V) := by
    simpa [Units.smul_def] using congrArg Subtype.val hc
  have hrep : R.rep ∈ R.submodule := by
    suffices h : R.rep ∈ (Projectivization.mk F R.rep R.rep_ne_zero).submodule by
      rwa [R.mk_rep] at h
    rw [Projectivization.submodule_mk]
    exact Submodule.mem_span_singleton_self R.rep
  rw [← hcV]
  exact R.submodule.smul_mem (c : F) hrep

/-- **Storme–Sziklai Prime-Characteristic Line-Multiplicity Theorem** (Storme and Sziklai 2001,
*J. Algebraic Combin.* 14(3), 221–228, Theorem 9): let `F` be a finite field of characteristic
`ringChar F`, let `V` be a finite-dimensional `F`-vector space with `2 ≤ Module.finrank F V`, and
let `S ⊆ V` satisfy `S.ncard = Nat.card F ^ (Module.finrank F V - 1)`. If
`2 * (Projectivization.affineDirectionSet F S).ncard <
  (Nat.card F + 3) * Nat.card F ^ (Module.finrank F V - 2) +
    2 * Projectivization.qSum (Nat.card F) (Module.finrank F V - 2)`,
then `Projectivization.affineDirectionSet F S` is nonempty and every affine line along a
determined direction intersects `S` in a multiple of `ringChar F` points. -/
theorem hasAffineLineMultiplicityDvd_ringChar_of_direction_bound
    {F : Type u} {V : Type v} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V]
    (hn : 2 ≤ Module.finrank F V) {S : Set V}
    (hS : S.ncard = Nat.card F ^ (Module.finrank F V - 1))
    (hD : 2 * (Projectivization.affineDirectionSet F S).ncard <
      (Nat.card F + 3) * Nat.card F ^ (Module.finrank F V - 2) +
        2 * Projectivization.qSum (Nat.card F) (Module.finrank F V - 2)) :
    (Projectivization.affineDirectionSet F S).Nonempty ∧
      Projectivization.HasAffineLineMultiplicityDvd F (ringChar F) S := by
  classical
  have hfinV : Finite V := Module.finite_of_finite F
  have hfinPV : Finite (ℙ F V) := inferInstance
  have hfinSub : Finite (Projectivization.Subspace F V) := finite_subspace
  refine ⟨WeightRedeiStep.affineDirectionSet_nonempty_of_ncard_pow hn hS, ?_⟩
  rw [Projectivization.hasAffineLineMultiplicityDvd_iff]
  intro R hR v₀
  by_contra hndvd
  have hm_ne0 : (S ∩ Projectivization.affineLine F v₀ R).ncard ≠ 0 := fun h0 ↦
    hndvd (h0 ▸ dvd_zero (ringChar F))
  by_cases hn2 : Module.finrank F V = 2
  · have hD2 : 2 * (Projectivization.affineDirectionSet F S).ncard < Nat.card F + 3 := by
      rw [hn2, show 2 - 2 = 0 from rfl, pow_zero, mul_one, Projectivization.qSum_zero] at hD
      omega
    have huniv_card : (Set.univ : Set (ℙ F V)).ncard = Nat.card F + 1 := by
      rw [Projectivization.ncard_univ_eq_qSum, hn2, Projectivization.qSum_succ,
        Projectivization.qSum_one, pow_one, add_comm]
    have hq : 1 < Nat.card F := Finite.one_lt_card
    have hne_univ : Projectivization.affineDirectionSet F S ≠ Set.univ := fun huniv ↦ by
      rw [huniv, huniv_card] at hD2
      omega
    obtain ⟨P₁, hP₁⟩ : ∃ P₁ : ℙ F V, P₁ ∉ Projectivization.affineDirectionSet F S := by
      by_contra hall
      push Not at hall
      exact hne_univ (Set.eq_univ_iff_forall.mpr hall)
    have hge := WeightRedeiStep.planar_two_mul_direction_ge_of_not_dvd hn2
      (Projectivization.ncard_inter_affineLine_eq_one_of_notMem hS hP₁) hR hndvd
    omega
  · have hn3 : 3 ≤ Module.finrank F V := by omega
    set D := Projectivization.affineDirectionSet F S
    by_cases hm2 : 2 ≤ (S ∩ Projectivization.affineLine F v₀ R).ncard
    · obtain ⟨H₀, hH₀⟩ := WeightRedeiStep.directionContainedHyperplanes_nonempty hn3 hS hR
      rw [WeightRedeiStep.mem_directionContainedHyperplanes_iff] at hH₀
      have hge := two_mul_ncard_ge_of_hyperplane_pencil_bound hn3 hR hH₀.1 hH₀.2.1 hH₀.2.2
        fun L hLp _ ↦ by
          by_cases hsubL : (L : Set (ℙ F V)) ⊆ D
          · rw [WeightRedeiStep.ncard_sdiff_singleton_eq_card_of_subset hLp hsubL]
            have hq : 1 < Nat.card F := Finite.one_lt_card
            omega
          · refine WeightRedeiStep.two_mul_ncard_sdiff_ge_of_slice_secant
              (by omega) hS hR hLp hsubL hndvd ?_
            have hgt1 : 1 < (S ∩ Projectivization.affineLine F v₀ R).ncard := by omega
            obtain ⟨w₁, w₂, ⟨hw₁S, hw₁R⟩, ⟨hw₂S, hw₂R⟩, hwne⟩ :=
              (Set.one_lt_ncard_iff (Set.toFinite _)).mp hgt1
            have hRL : R.submodule ≤ L.submodule :=
              (Submodule.mem_projectivization_iff_submodule_le L.submodule R).mp
                (by simpa [Projectivization.Subspace.submodule.symm_apply_apply] using hLp.1)
            refine ⟨⟨w₁ - v₀, hRL hw₁R⟩, ⟨w₂ - v₀, hRL hw₂R⟩, ?_, ?_, ?_, ?_⟩
            · change v₀ + (w₁ - v₀) ∈ S
              rwa [add_sub_cancel]
            · change v₀ + (w₂ - v₀) ∈ S
              rwa [add_sub_cancel]
            · exact fun hx ↦ hwne (sub_left_injective (congrArg Subtype.val hx))
            · change (w₁ - v₀) - (w₂ - v₀) ∈ R.submodule
              exact R.submodule.sub_mem hw₁R hw₂R
      omega
    · have hv₀_mem : v₀ ∈ lineOnePointCarrier F S R := by
        rw [lineOnePointCarrier_def, Set.mem_ofPred_eq]
        omega
      set Wp := lineOnePointPeriodSubmodule F S R
      have hR_le_Wp : R.submodule ≤ Wp := submodule_le_lineOnePointPeriodSubmodule F S R
      have hRWp : R ∈ Wp.projectivization :=
        (Submodule.mem_projectivization_iff_submodule_le Wp R).mpr hR_le_Wp
      obtain ⟨u₁, hu₁, u₂, hu₂, hne_u, hmk_u⟩ := Projectivization.mem_affineDirectionSet_iff.mp hR
      have hu₂_not : u₂ ∉ lineOnePointCarrier F S R := by
        rw [lineOnePointCarrier_def, Set.mem_ofPred_eq]
        have hpair : ({u₁, u₂} : Set V) ⊆ S ∩ Projectivization.affineLine F u₂ R := by
          rw [Set.insert_subset_iff, Set.singleton_subset_iff]
          refine ⟨⟨hu₁, ?_⟩, ⟨hu₂, Projectivization.self_mem_affineLine F u₂ R⟩⟩
          rw [Projectivization.mem_affineLine_iff, ← hmk_u, Projectivization.submodule_mk]
          exact Submodule.mem_span_singleton_self (u₁ - u₂)
        have h2 : ({u₁, u₂} : Set V).ncard = 2 := Set.ncard_pair (sub_ne_zero.mp hne_u)
        have hle := Set.ncard_le_ncard hpair (Set.toFinite _)
        omega
      have hWp_lt_top : Wp < ⊤ := lt_of_le_of_ne le_top fun htop ↦ by
        have hz : u₂ - v₀ ∈ Wp := by
          rw [htop]
          trivial
        have hiff := (mem_lineOnePointPeriodSubmodule_iff.mp hz) 1 v₀
        rw [one_smul, add_sub_cancel] at hiff
        exact hu₂_not (hiff.mp hv₀_mem)
      have hWp_dim : Module.finrank F Wp ≤ Module.finrank F V - 1 := by
        have hlt := Submodule.finrank_lt_finrank_of_lt hWp_lt_top
        rw [finrank_top] at hlt
        omega
      let DCHfin : Finset (Projectivization.Subspace F V) :=
        (Set.toFinite (WeightRedeiStep.directionContainedHyperplanes F S R)).toFinset
      have hDCH_pos : 1 ≤ DCHfin.card := by
        rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
        exact (Set.ncard_pos (Set.toFinite _)).mpr
          (WeightRedeiStep.directionContainedHyperplanes_nonempty hn3 hS hR)
      by_cases hDCH1 : DCHfin.card = 1
      · obtain ⟨H₀, hH₀_sing⟩ := Finset.card_eq_one.mp hDCH1
        have hH₀_mem : H₀ ∈ WeightRedeiStep.directionContainedHyperplanes F S R := by
          have h1 : H₀ ∈ DCHfin := hH₀_sing ▸ Finset.mem_singleton_self H₀
          exact (Set.Finite.mem_toFinset _).mp h1
        have huniq : WeightRedeiStep.directionContainedHyperplanes F S R = {H₀} := by
          rw [← Set.Finite.coe_toFinset
            (Set.toFinite (WeightRedeiStep.directionContainedHyperplanes F S R))]
          exact Finset.coe_eq_singleton.mpr hH₀_sing
        rw [WeightRedeiStep.mem_directionContainedHyperplanes_iff] at hH₀_mem
        have hH₀_le_Wp : H₀.submodule ≤ Wp := by
          intro z hz
          rw [mem_lineOnePointPeriodSubmodule_iff]
          intro c v
          have hcz : (v + c • z) - v ∈ H₀.submodule := by
            rw [add_sub_cancel_left]
            exact H₀.submodule.smul_mem c hz
          have hinv :=
            WeightRedeiStep.ncard_affineLine_eq_of_unique_contained_hyperplane hn3 hS huniq hcz
          rw [lineOnePointCarrier_def, Set.mem_ofPred_eq, Set.mem_ofPred_eq, hinv]
        have hH₀_eq_Wp : Wp = H₀.submodule :=
          (Submodule.eq_of_le_of_finrank_eq hH₀_le_Wp (by
            have hle := Submodule.finrank_mono hH₀_le_Wp
            have hdim0 := hH₀_mem.2.1
            omega)).symm
        have hge := two_mul_ncard_ge_of_hyperplane_pencil_bound hn3 hR hH₀_mem.1 hH₀_mem.2.1
          hH₀_mem.2.2 fun L hLp hnotLH₀ ↦ by
            by_cases hsubL : (L : Set (ℙ F V)) ⊆ D
            · rw [WeightRedeiStep.ncard_sdiff_singleton_eq_card_of_subset hLp hsubL]
              have hq : 1 < Nat.card F := Finite.one_lt_card
              omega
            · refine period_break_two_mul_ncard_sdiff_ge hn3 hS hR hLp hsubL fun hLWp ↦ ?_
              apply hnotLH₀
              change L ≤ Wp.projectivization at hLWp
              rw [hH₀_eq_Wp, Projectivization.Subspace.submodule.symm_apply_apply] at hLWp
              exact hLWp
        omega
      · have hDCH2 : 1 < DCHfin.card := by omega
        obtain ⟨H₀, H₁, hH₀_fin, hH₁_fin, hH₀₁_ne⟩ := Finset.one_lt_card_iff.mp hDCH2
        have hH₀ : H₀ ∈ WeightRedeiStep.directionContainedHyperplanes F S R :=
          (Set.Finite.mem_toFinset _).mp hH₀_fin
        have hH₁ : H₁ ∈ WeightRedeiStep.directionContainedHyperplanes F S R :=
          (Set.Finite.mem_toFinset _).mp hH₁_fin
        rw [WeightRedeiStep.mem_directionContainedHyperplanes_iff] at hH₀ hH₁
        let Pfin : Finset (Projectivization.Subspace F V) :=
          (Set.toFinite (Projectivization.linePencil R)).toFinset
        have hPfin_coe : (Pfin : Set (Projectivization.Subspace F V)) =
            Projectivization.linePencil R := Set.Finite.coe_toFinset _
        have hsum := two_mul_ncard_directionSet_eq_add_sum hR Pfin hPfin_coe
        let Afin : Finset (Projectivization.Subspace F V) :=
          Pfin.filter fun L ↦ L ≤ H₀ ∨ L ≤ H₁
        let Bfin : Finset (Projectivization.Subspace F V) :=
          Pfin.filter fun L ↦ ¬ ((L : Set (ℙ F V)) ⊆ D) ∧ L ≤ Wp.projectivization
        let Cfin : Finset (Projectivization.Subspace F V) := Pfin \ (Afin ∪ Bfin)
        have hH₀₁_inf_dim : Module.finrank F (H₀ ⊓ H₁).submodule = Module.finrank F V - 2 := by
          have hgrass := Projectivization.Subspace.finrank_sup_add_finrank_inf_eq H₀ H₁
          have hlt_sup : H₀ < H₀ ⊔ H₁ := lt_of_le_of_ne le_sup_left fun heq ↦
            hH₀₁_ne (by
              have hle : H₁ ≤ H₀ := heq ▸ le_sup_right
              exact Projectivization.Subspace.submodule.injective (Submodule.eq_of_le_of_finrank_eq
                (Projectivization.Subspace.submodule.monotone hle)
                (hH₁.2.1.trans hH₀.2.1.symm)).symm)
          have hlt_dim := Submodule.finrank_lt_finrank_of_lt
            (Projectivization.Subspace.submodule.strictMono hlt_sup)
          have hle_top := Submodule.finrank_le (H₀ ⊔ H₁).submodule
          have hd0 := hH₀.2.1
          have hd1 := hH₁.2.1
          omega
        have hAfin_card : Afin.card =
            Projectivization.qSum (Nat.card F) (Module.finrank F V - 2) +
              Nat.card F ^ (Module.finrank F V - 3) := by
          let A₀ := Pfin.filter fun L ↦ L ≤ H₀
          let A₁ := Pfin.filter fun L ↦ L ≤ H₁
          have hA_un : Afin = A₀ ∪ A₁ := by
            ext L
            simp [Afin, A₀, A₁, and_or_left]
          have hA_int : A₀ ∩ A₁ = Pfin.filter fun L ↦ L ≤ H₀ ⊓ H₁ := by
            ext L
            simp only [Finset.mem_inter, Finset.mem_filter, A₀, A₁]
            exact ⟨fun h ↦ ⟨h.1.1, fun p hp ↦ ⟨h.1.2 hp, h.2.2 hp⟩⟩,
              fun h ↦ ⟨⟨h.1, fun p hp ↦ (h.2 hp).1⟩, ⟨h.1, fun p hp ↦ (h.2 hp).2⟩⟩⟩
          have hcard0 : A₀.card = Projectivization.qSum (Nat.card F) (Module.finrank F V - 2) := by
            have h1 := card_filter_linePencil_le hPfin_coe hH₀.1
            rw [hH₀.2.1, Nat.sub_sub] at h1
            exact h1
          have hcard1 : A₁.card = Projectivization.qSum (Nat.card F) (Module.finrank F V - 2) := by
            have h1 := card_filter_linePencil_le hPfin_coe hH₁.1
            rw [hH₁.2.1, Nat.sub_sub] at h1
            exact h1
          have hcard01 : (Pfin.filter fun L ↦ L ≤ H₀ ⊓ H₁).card =
              Projectivization.qSum (Nat.card F) (Module.finrank F V - 3) := by
            have hR01 : R ∈ H₀ ⊓ H₁ := ⟨hH₀.1, hH₁.1⟩
            have h1 := card_filter_linePencil_le hPfin_coe hR01
            rw [hH₀₁_inf_dim, Nat.sub_sub] at h1
            exact h1
          have hun_int := Finset.card_union_add_card_inter A₀ A₁
          rw [← hA_un, hA_int, hcard0, hcard1, hcard01] at hun_int
          have hstep : Projectivization.qSum (Nat.card F) (Module.finrank F V - 2) =
              Projectivization.qSum (Nat.card F) (Module.finrank F V - 3) +
                Nat.card F ^ (Module.finrank F V - 3) := by
            rw [show Module.finrank F V - 2 = (Module.finrank F V - 3) + 1 by omega,
              Projectivization.qSum_succ]
          omega
        have hBfin_le : Bfin.card ≤ Nat.card F ^ (Module.finrank F V - 3) := by
          by_cases hWp_le : Wp ≤ H₀.submodule
          · have hempB : Bfin = ∅ := by
              ext L
              simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, Bfin]
              intro _ hnotD hLWp
              have hLH₀ : L ≤ H₀ := by
                rw [← Projectivization.Subspace.submodule.map_rel_iff] at hLWp ⊢
                rw [Projectivization.Subspace.submodule.apply_symm_apply] at hLWp
                exact hLWp.trans hWp_le
              exact absurd (fun x hx ↦ hH₀.2.2 (hLH₀ hx)) hnotD
            rw [hempB, Finset.card_empty]
            exact Nat.zero_le _
          · let Wsub : Projectivization.Subspace F V := Wp.projectivization
            have hWsub_eq : Wsub.submodule = Wp :=
              Projectivization.Subspace.submodule.apply_symm_apply Wp
            let B_all := Pfin.filter fun L ↦ L ≤ Wsub
            let B_int := Pfin.filter fun L ↦ L ≤ Wsub ⊓ H₀
            have hB_sub : Bfin ⊆ B_all \ B_int := by
              intro L hL
              obtain ⟨hLP, hnotD, hLW⟩ := Finset.mem_filter.mp hL
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hLP, hLW⟩, fun hint ↦ ?_⟩
              have hLH₀ : L ≤ H₀ := fun p hp ↦ ((Finset.mem_filter.mp hint).2 hp).2
              exact hnotD fun x hx ↦ hH₀.2.2 (hLH₀ hx)
            have hB_int_sub : B_int ⊆ B_all := fun L hL ↦ by
              obtain ⟨hLP, hLinf⟩ := Finset.mem_filter.mp hL
              exact Finset.mem_filter.mpr ⟨hLP, fun p hp ↦ (hLinf hp).1⟩
            have hlt_sup : H₀.submodule < Wp ⊔ H₀.submodule :=
              lt_of_le_of_ne le_sup_right fun heq ↦ hWp_le (le_sup_left.trans heq.symm.le)
            have hsup_dim : Module.finrank F ↥(Wp ⊔ H₀.submodule) = Module.finrank F V := by
              have h1 := Submodule.finrank_lt_finrank_of_lt hlt_sup
              have h2 := Submodule.finrank_le (Wp ⊔ H₀.submodule)
              have hd0 := hH₀.2.1
              omega
            have hgrass := Submodule.finrank_sup_add_finrank_inf_eq Wp H₀.submodule
            rw [hsup_dim, hH₀.2.1] at hgrass
            have hWp2 : 2 ≤ Module.finrank F Wp := by
              by_contra hlt2
              have hR1 : Module.finrank F R.submodule = 1 := R.finrank_submodule
              have hleR : Module.finrank F R.submodule ≤ Module.finrank F Wp :=
                Submodule.finrank_mono hR_le_Wp
              have heqR : R.submodule = Wp :=
                Submodule.eq_of_le_of_finrank_eq hR_le_Wp (by omega)
              have hRH₀_sub : R.submodule ≤ H₀.submodule :=
                (Submodule.mem_projectivization_iff_submodule_le H₀.submodule R).mp
                  (by simpa [Projectivization.Subspace.submodule.symm_apply_apply] using hH₀.1)
              exact hWp_le (heqR ▸ hRH₀_sub)
            have hinf_dim : Module.finrank F (Wsub ⊓ H₀).submodule =
                Module.finrank F Wp - 1 := by
              rw [Projectivization.Subspace.submodule_inf, hWsub_eq]
              omega
            have hBall_card : B_all.card =
                Projectivization.qSum (Nat.card F) (Module.finrank F Wp - 1) := by
              have h1 := card_filter_linePencil_le hPfin_coe hRWp
              rwa [hWsub_eq] at h1
            have hBint_card : B_int.card =
                Projectivization.qSum (Nat.card F) (Module.finrank F Wp - 2) := by
              have hRW0 : R ∈ Wsub ⊓ H₀ := ⟨hRWp, hH₀.1⟩
              have h1 := card_filter_linePencil_le hPfin_coe hRW0
              rw [hinf_dim, Nat.sub_sub] at h1
              exact h1
            have hsdiff_card : (B_all \ B_int).card =
                Nat.card F ^ (Module.finrank F Wp - 2) := by
              rw [Finset.card_sdiff_of_subset hB_int_sub, hBall_card, hBint_card,
                show Module.finrank F Wp - 1 = (Module.finrank F Wp - 2) + 1 by omega,
                Projectivization.qSum_succ]
              omega
            calc Bfin.card ≤ (B_all \ B_int).card := Finset.card_le_card hB_sub
              _ = Nat.card F ^ (Module.finrank F Wp - 2) := hsdiff_card
              _ ≤ Nat.card F ^ (Module.finrank F V - 3) :=
                  Nat.pow_le_pow_right Nat.card_pos (by omega)
        have hdisj_AB : Disjoint Afin Bfin := by
          rw [Finset.disjoint_left]
          intro L hLA hLB
          have hnotD := (Finset.mem_filter.mp hLB).2.1
          rcases (Finset.mem_filter.mp hLA).2 with hL0 | hL1
          · exact hnotD fun x hx ↦ hH₀.2.2 (hL0 hx)
          · exact hnotD fun x hx ↦ hH₁.2.2 (hL1 hx)
        have hAB_sub : Afin ∪ Bfin ⊆ Pfin :=
          Finset.union_subset (Finset.filter_subset _ Pfin) (Finset.filter_subset _ Pfin)
        have hPfin_card : Pfin.card =
            Projectivization.qSum (Nat.card F) (Module.finrank F V - 1) := by
          rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _), Projectivization.ncard_linePencil]
        have hA_bound : ∀ L ∈ Afin,
            2 * (((L : Set (ℙ F V)) ∩ D) \ {R}).ncard = 2 * Nat.card F := by
          intro L hLA
          obtain ⟨hLP, hL01⟩ := Finset.mem_filter.mp hLA
          have hLp : L ∈ Projectivization.linePencil R := (Set.Finite.mem_toFinset _).mp hLP
          have hsubL : (L : Set (ℙ F V)) ⊆ D := by
            rcases hL01 with hL0 | hL1
            · exact fun x hx ↦ hH₀.2.2 (hL0 hx)
            · exact fun x hx ↦ hH₁.2.2 (hL1 hx)
          rw [WeightRedeiStep.ncard_sdiff_singleton_eq_card_of_subset hLp hsubL]
        have hB_bound : ∀ L ∈ Bfin,
            2 ≤ 2 * (((L : Set (ℙ F V)) ∩ D) \ {R}).ncard := by
          intro L hLB
          obtain ⟨hLP, hnotD, hLW⟩ := Finset.mem_filter.mp hLB
          have hLp : L ∈ Projectivization.linePencil R := (Set.Finite.mem_toFinset _).mp hLP
          have hLsub_le : L.submodule ≤ Wp := by
            rw [← Projectivization.Subspace.submodule.map_rel_iff] at hLW
            rwa [Projectivization.Subspace.submodule.apply_symm_apply] at hLW
          have hone_slice : ∀ x : L.submodule,
              (S ∩ Projectivization.affineLine F (v₀ + (x : V)) R).ncard = 1 := by
            intro x
            have hxWp : (x : V) ∈ Wp := hLsub_le x.property
            have hiff := (mem_lineOnePointPeriodSubmodule_iff.mp hxWp) 1 v₀
            rw [one_smul] at hiff
            exact hiff.mp hv₀_mem
          have h1 := WeightRedeiStep.one_le_ncard_sdiff_of_slice_one
            (by omega) hS hLp hnotD hone_slice
          change 1 ≤ (((L : Set (ℙ F V)) ∩ D) \ {R}).ncard at h1
          omega
        have hC_bound : ∀ L ∈ Cfin,
            Nat.card F + 1 ≤ 2 * (((L : Set (ℙ F V)) ∩ D) \ {R}).ncard := by
          intro L hLC
          obtain ⟨hLP, hnotAB⟩ := Finset.mem_sdiff.mp hLC
          have hLp : L ∈ Projectivization.linePencil R := (Set.Finite.mem_toFinset _).mp hLP
          by_cases hsubL : (L : Set (ℙ F V)) ⊆ D
          · rw [WeightRedeiStep.ncard_sdiff_singleton_eq_card_of_subset hLp hsubL]
            have hq : 1 < Nat.card F := Finite.one_lt_card
            omega
          · have hnotB : L ∉ Bfin := fun hB ↦ hnotAB (Finset.mem_union_right Afin hB)
            have hnotWp : ¬ L ≤ Wp.projectivization := fun hLW ↦
              hnotB (Finset.mem_filter.mpr ⟨hLP, hsubL, hLW⟩)
            exact period_break_two_mul_ncard_sdiff_ge hn3 hS hR hLp hsubL hnotWp
        have hsum_split : ∑ L ∈ Pfin, 2 * (((L : Set (ℙ F V)) ∩ D) \ {R}).ncard =
            ∑ L ∈ Afin, 2 * (((L : Set (ℙ F V)) ∩ D) \ {R}).ncard +
              ∑ L ∈ Bfin, 2 * (((L : Set (ℙ F V)) ∩ D) \ {R}).ncard +
              ∑ L ∈ Cfin, 2 * (((L : Set (ℙ F V)) ∩ D) \ {R}).ncard := by
          have h1 : ∑ L ∈ Cfin, 2 * (((L : Set (ℙ F V)) ∩ D) \ {R}).ncard +
              ∑ L ∈ Afin ∪ Bfin, 2 * (((L : Set (ℙ F V)) ∩ D) \ {R}).ncard =
              ∑ L ∈ Pfin, 2 * (((L : Set (ℙ F V)) ∩ D) \ {R}).ncard :=
            Finset.sum_sdiff hAB_sub
          rw [← h1, Finset.sum_union hdisj_AB]
          ring
        have hAsum : ∑ L ∈ Afin, 2 * (((L : Set (ℙ F V)) ∩ D) \ {R}).ncard =
            Afin.card * (2 * Nat.card F) := by
          rw [Finset.sum_congr rfl hA_bound, Finset.sum_const, smul_eq_mul]
        have hBsum : Bfin.card * 2 ≤
            ∑ L ∈ Bfin, 2 * (((L : Set (ℙ F V)) ∩ D) \ {R}).ncard := by
          calc Bfin.card * 2 = ∑ _L ∈ Bfin, 2 := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ L ∈ Bfin, 2 * (((L : Set (ℙ F V)) ∩ D) \ {R}).ncard :=
                Finset.sum_le_sum hB_bound
        have hCsum : Cfin.card * (Nat.card F + 1) ≤
            ∑ L ∈ Cfin, 2 * (((L : Set (ℙ F V)) ∩ D) \ {R}).ncard := by
          calc Cfin.card * (Nat.card F + 1)
              = ∑ _L ∈ Cfin, (Nat.card F + 1) := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ L ∈ Cfin, 2 * (((L : Set (ℙ F V)) ∩ D) \ {R}).ncard :=
                Finset.sum_le_sum hC_bound
        set q := Nat.card F
        have hq2 : 2 ≤ q := Finite.one_lt_card
        set P3 := q ^ (Module.finrank F V - 3)
        set Q2 := Projectivization.qSum q (Module.finrank F V - 2)
        set c := P3 - Bfin.card
        have hBc : Bfin.card + c = P3 := Nat.add_sub_of_le hBfin_le
        have hP2_eq : q ^ (Module.finrank F V - 2) = q * P3 := by
          rw [show Module.finrank F V - 2 = (Module.finrank F V - 3) + 1 by omega, pow_succ']
        have hC_card : Cfin.card = (q - 2) * P3 + c := by
          have hcard_sdiff := Finset.card_sdiff_of_subset hAB_sub
          change Cfin.card = Pfin.card - (Afin ∪ Bfin).card at hcard_sdiff
          rw [Finset.card_union_of_disjoint hdisj_AB, hPfin_card, hAfin_card,
            show Module.finrank F V - 1 = (Module.finrank F V - 2) + 1 by omega,
            Projectivization.qSum_succ, hP2_eq] at hcard_sdiff
          have hq_split : q * P3 = P3 + P3 + (q - 2) * P3 := by
            obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hq2
            rw [hk]
            simp only [Nat.add_sub_cancel_left]
            ring
          omega
        have hquad : P3 * (2 * q) + P3 * 2 + (q - 2) * P3 * (q + 1) = q * P3 * (q + 1) := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hq2
          rw [hk]
          simp only [Nat.add_sub_cancel_left]
          ring
        have hbc_ineq : P3 * 2 ≤ Bfin.card * 2 + c * (q + 1) := by
          have hc2 : c * 2 ≤ c * (q + 1) := Nat.mul_le_mul_left c (by omega)
          linarith
        have hA_exp : ∑ L ∈ Afin, 2 * (((L : Set (ℙ F V)) ∩ D) \ {R}).ncard =
            2 * (q * Q2) + P3 * (2 * q) := by
          rw [hAsum, hAfin_card]
          ring
        have hC_exp : (q - 2) * P3 * (q + 1) + c * (q + 1) ≤
            ∑ L ∈ Cfin, 2 * (((L : Set (ℙ F V)) ∩ D) \ {R}).ncard := by
          rw [hC_card] at hCsum
          have heq : ((q - 2) * P3 + c) * (q + 1) =
              (q - 2) * P3 * (q + 1) + c * (q + 1) := by ring
          rwa [heq] at hCsum
        have h2horner : 2 + 2 * (q * Q2) = 2 * Q2 + 2 * (q * P3) := by
          have hhorner : q * Q2 + 1 = Q2 + q * P3 := by
            rw [← hP2_eq]
            exact (Projectivization.qSum_succ_eq_mul_add_one q (Module.finrank F V - 2)).symm.trans
              (Projectivization.qSum_succ q (Module.finrank F V - 2))
          linarith
        have htarget : (q + 3) * (q * P3) + 2 * Q2 =
            2 * Q2 + 2 * (q * P3) + q * P3 * (q + 1) := by ring
        have htot_low : (q + 3) * q ^ (Module.finrank F V - 2) + 2 * Q2 ≤ 2 * D.ncard := by
          rw [hP2_eq, htarget, hsum, hsum_split, hA_exp]
          linarith
        omega

end PeriodSubmoduleAndMain

/-! ### 2. Sharpness Examples -/

section GroundWitnessesAndSharpness

/-- The parabolic cylinder `{v : Fin 3 → ZMod 3 | v 2 = (v 0) ^ 2}` in `Fin 3 → ZMod 3`. -/
@[expose]
def parabolicCylinderThree : Set (Fin 3 → ZMod 3) :=
  {v : Fin 3 → ZMod 3 | v 2 = (v 0) ^ 2}

/-- The hyperbolic paraboloid `{v : Fin 3 → ZMod 2 | v 2 = v 0 * v 1}` in `Fin 3 → ZMod 2`. -/
@[expose]
def hyperbolicParaboloidTwo : Set (Fin 3 → ZMod 2) :=
  {v : Fin 3 → ZMod 2 | v 2 = v 0 * v 1}

private theorem ne_zero_100_three : (![1, 0, 0] : Fin 3 → ZMod 3) ≠ 0 :=
  Function.ne_iff.mpr ⟨0, one_ne_zero⟩

private theorem ne_zero_010_three : (![0, 1, 0] : Fin 3 → ZMod 3) ≠ 0 :=
  Function.ne_iff.mpr ⟨1, one_ne_zero⟩

private theorem ne_zero_100_two : (![1, 0, 0] : Fin 3 → ZMod 2) ≠ 0 :=
  Function.ne_iff.mpr ⟨0, one_ne_zero⟩

private theorem ne_zero_001_two : (![0, 0, 1] : Fin 3 → ZMod 2) ≠ 0 :=
  Function.ne_iff.mpr ⟨2, one_ne_zero⟩

private theorem ne_zero_10_three : (![1, 0] : Fin 2 → ZMod 3) ≠ 0 :=
  Function.ne_iff.mpr ⟨0, one_ne_zero⟩

private theorem parabolicCylinderThree_ncard :
    parabolicCylinderThree.ncard = 9 := by
  let f : ZMod 3 × ZMod 3 → Fin 3 → ZMod 3 := fun ab ↦ ![ab.1, ab.2, ab.1 ^ 2]
  have hf_inj : Function.Injective f := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
    Prod.ext (congrFun h 0) (congrFun h 1)
  have hset : parabolicCylinderThree = Set.range f := by
    ext v
    rw [parabolicCylinderThree]
    simp only [Set.mem_ofPred_eq, Set.mem_range, f]
    refine ⟨fun hv ↦ ⟨(v 0, v 1), ?_⟩, fun ⟨⟨_, _⟩, hab⟩ ↦ by
      rw [← hab]
      rfl⟩
    ext i
    fin_cases i
    · rfl
    · rfl
    · exact hv.symm
  rw [hset, Set.ncard_range_of_injective hf_inj, Nat.card_prod, Nat.card_zmod]

/-- Closed ground producer for `parabolicCylinderThree`, `lineOnePointCarrier`, and
`lineOnePointPeriodSubmodule` on `Fin 3 → ZMod 3`: along the non-determined vertical direction
`[0 : 0 : 1]`, `lineOnePointCarrier` is `Set.univ` and `lineOnePointPeriodSubmodule` is `⊤`. -/
private theorem ground_witness_lineOnePointPeriod_fin_three :
    (0 : Fin 3 → ZMod 3) ∈ parabolicCylinderThree ∧
      lineOnePointCarrier (ZMod 3) parabolicCylinderThree
        (Projectivization.mk (ZMod 3) ![0, 0, 1]
          (Function.ne_iff.mpr ⟨2, one_ne_zero⟩)) = Set.univ ∧
      lineOnePointPeriodSubmodule (ZMod 3) parabolicCylinderThree
        (Projectivization.mk (ZMod 3) ![0, 0, 1]
          (Function.ne_iff.mpr ⟨2, one_ne_zero⟩)) = ⊤ := by
  have h0_mem : (0 : Fin 3 → ZMod 3) ∈ parabolicCylinderThree := rfl
  have hnotD : Projectivization.mk (ZMod 3) ![0, 0, 1]
      (Function.ne_iff.mpr ⟨2, one_ne_zero⟩) ∉
      Projectivization.affineDirectionSet (ZMod 3) parabolicCylinderThree := by
    rintro ⟨u, hu, w, hw, hne, hmk⟩
    obtain ⟨c, hc⟩ :=
      (Projectivization.mk_eq_mk_iff (ZMod 3) (u - w) _ hne _).mp hmk
    have hx0 : u 0 - w 0 = 0 := by
      have h0 := congrFun hc 0
      simpa [Units.smul_def] using h0.symm
    have hux : u 0 = w 0 := sub_eq_zero.mp hx0
    have huz : u 2 = w 2 := by
      change u 2 = (u 0) ^ 2 at hu
      change w 2 = (w 0) ^ 2 at hw
      rw [hu, hw, hux]
    have h2 := congrFun hc 2
    simp [Units.smul_def, huz] at h2
  have hcard : parabolicCylinderThree.ncard =
      Nat.card (ZMod 3) ^ (Module.finrank (ZMod 3) (Fin 3 → ZMod 3) - 1) := by
    rw [parabolicCylinderThree_ncard, Nat.card_zmod, Module.finrank_fin_fun]
    norm_num
  have hn1 : 1 ≤ Module.finrank (ZMod 3) (Fin 3 → ZMod 3) := by
    rw [Module.finrank_fin_fun]
    omega
  have huniv := lineOnePointCarrier_eq_univ_of_notMem hn1 hcard hnotD
  refine ⟨h0_mem, huniv, ?_⟩
  rw [eq_top_iff]
  intro z _
  rw [mem_lineOnePointPeriodSubmodule_iff]
  intro c v
  rw [huniv]
  simp

/-- **Sharpness 1 (`n = 3`, `q = 3` direction-bound threshold)**: `parabolicCylinderThree` in
`Fin 3 → ZMod 3` has cardinality `3 ^ (3 - 1) = 9` and sits at the exact Storme–Sziklai boundary
`2 * D.ncard = 20 = (3 + 3) * 3 ^ 1 + 2 * qSum 3 1`, while failing
`Projectivization.HasAffineLineMultiplicityDvd (ZMod 3) (ringChar (ZMod 3))`. -/
theorem sharpness_direction_bound_fin_three_zmod_three :
    parabolicCylinderThree.ncard =
        Nat.card (ZMod 3) ^ (Module.finrank (ZMod 3) (Fin 3 → ZMod 3) - 1) ∧
      2 * (Projectivization.affineDirectionSet (ZMod 3) parabolicCylinderThree).ncard =
        (Nat.card (ZMod 3) + 3) *
            Nat.card (ZMod 3) ^ (Module.finrank (ZMod 3) (Fin 3 → ZMod 3) - 2) +
          2 * Projectivization.qSum (Nat.card (ZMod 3))
            (Module.finrank (ZMod 3) (Fin 3 → ZMod 3) - 2) ∧
      ¬ Projectivization.HasAffineLineMultiplicityDvd (ZMod 3) (ringChar (ZMod 3))
          parabolicCylinderThree := by
  refine ⟨?_, ?_, ?_⟩
  · rw [parabolicCylinderThree_ncard, Nat.card_zmod, Module.finrank_fin_fun]
    norm_num
  · rw [Nat.card_zmod, Module.finrank_fin_fun, Projectivization.qSum_one]
    have h1ab_ne : ∀ ab : ZMod 3 × ZMod 3, (![1, ab.1, ab.2] : Fin 3 → ZMod 3) ≠ 0 := by
      intro ab h
      have h0 : (![1, ab.1, ab.2] : Fin 3 → ZMod 3) 0 = 0 := congrFun h 0
      norm_num at h0
    let φ : ZMod 3 × ZMod 3 → ℙ (ZMod 3) (Fin 3 → ZMod 3) := fun ab ↦
      Projectivization.mk (ZMod 3) ![1, ab.1, ab.2] (h1ab_ne ab)
    have hφ_inj : Function.Injective φ := by
      intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff (ZMod 3) _ _ _ _).mp h
      have hc1 : (c : ZMod 3) = 1 := by simpa [Units.smul_def] using congrFun hc 0
      have ha : a₁ = a₂ := by simpa [Units.smul_def, hc1] using (congrFun hc 1).symm
      have hb : b₁ = b₂ := by simpa [Units.smul_def, hc1] using (congrFun hc 2).symm
      exact Prod.ext ha hb
    let P010 := Projectivization.mk (ZMod 3) ![0, 1, 0] ne_zero_010_three
    have hnotMem : P010 ∉ Set.range φ := by
      rintro ⟨⟨a, b⟩, h⟩
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff (ZMod 3) _ _ _ _).mp h
      have h0 := congrFun hc 0
      norm_num [Units.smul_def] at h0
    have hD_eq : Projectivization.affineDirectionSet (ZMod 3) parabolicCylinderThree =
        insert P010 (Set.range φ) := by
      ext P
      induction P using Projectivization.ind with | h v hv =>
      constructor
      · rintro ⟨u, hu, w, hw, hne, hmk⟩
        change u 2 = (u 0) ^ 2 at hu
        change w 2 = (w 0) ^ 2 at hw
        by_cases hx : u 0 = w 0
        · left
          have hx0 : (u - w) 0 = 0 := sub_eq_zero.mpr hx
          have hz0 : (u - w) 2 = 0 := by
            change u 2 - w 2 = 0
            rw [hu, hw, hx, sub_self]
          have hy_ne : (u - w) 1 ≠ 0 := fun hy0 ↦ hne (by
            ext i
            fin_cases i
            · exact hx0
            · exact hy0
            · exact hz0)
          have h1 : Projectivization.mk (ZMod 3) (u - w) hne = P010 := by
            refine (Projectivization.mk_eq_mk_iff (ZMod 3) _ _ hne ne_zero_010_three).mpr
              ⟨Units.mk0 ((u - w) 1) hy_ne, ?_⟩
            ext i
            fin_cases i
            · simpa [Units.smul_def] using hx0.symm
            · simp [Units.smul_def]
            · simpa [Units.smul_def] using hz0.symm
          exact hmk.symm.trans h1
        · right
          have hx0 : u 0 - w 0 ≠ 0 := sub_ne_zero.mpr hx
          refine ⟨((u 0 - w 0)⁻¹ * (u 1 - w 1), (u 0 - w 0)⁻¹ * (u 2 - w 2)), ?_⟩
          refine (hmk.symm.trans ?_).symm
          refine (Projectivization.mk_eq_mk_iff (ZMod 3) _ _ hne _).mpr
            ⟨Units.mk0 (u 0 - w 0) hx0, ?_⟩
          ext i
          fin_cases i
          · simp [Units.smul_def]
          · simp [Units.smul_def, mul_inv_cancel_left₀ hx0]
          · simp [Units.smul_def, mul_inv_cancel_left₀ hx0]
      · rintro (hP | ⟨⟨a, b⟩, hP⟩)
        · have hne0 : (![0, 1, 0] : Fin 3 → ZMod 3) - 0 ≠ 0 := by
            rw [sub_zero]
            exact ne_zero_010_three
          refine ⟨![0, 1, 0], rfl, 0, rfl, hne0, ?_⟩
          have hmk0 : Projectivization.mk (ZMod 3)
              ((![0, 1, 0] : Fin 3 → ZMod 3) - 0) hne0 = P010 := by
            refine (Projectivization.mk_eq_mk_iff (ZMod 3) _ _ hne0 ne_zero_010_three).mpr
              ⟨1, ?_⟩
            simp
          exact hmk0.trans hP.symm
        · let x₀ : ZMod 3 := 2 * (b - 1)
          let u : Fin 3 → ZMod 3 := ![x₀ + 1, a, (x₀ + 1) ^ 2]
          let w : Fin 3 → ZMod 3 := ![x₀, 0, x₀ ^ 2]
          have hdiff : u - w = ![1, a, b] := by
            ext i
            fin_cases i
            · simp [u, w]
            · simp [u, w]
            · change (x₀ + 1) ^ 2 - x₀ ^ 2 = b
              have hring : ((2 * (b - 1)) + 1 : ZMod 3) ^ 2 - (2 * (b - 1)) ^ 2 =
                  b + (3 : ZMod 3) * (b - 1) := by ring
              have h3 : (3 : ZMod 3) = 0 := rfl
              dsimp [x₀]
              rw [hring, h3, zero_mul, add_zero]
          have hne : u - w ≠ 0 := hdiff ▸ h1ab_ne (a, b)
          refine ⟨u, rfl, w, rfl, hne, ?_⟩
          have hmk1 : Projectivization.mk (ZMod 3) (u - w) hne = φ (a, b) := by
            refine (Projectivization.mk_eq_mk_iff (ZMod 3) _ _ hne _).mpr ⟨1, ?_⟩
            rw [one_smul, hdiff]
          exact hmk1.trans hP
    rw [hD_eq, Set.ncard_insert_of_notMem hnotMem (Set.toFinite _),
      Set.ncard_range_of_injective hφ_inj, Nat.card_prod, Nat.card_zmod]
    norm_num
  · intro hmult
    rw [Projectivization.hasAffineLineMultiplicityDvd_iff] at hmult
    let R := Projectivization.mk (ZMod 3) ![1, 0, 0] ne_zero_100_three
    have hRD : R ∈ Projectivization.affineDirectionSet (ZMod 3) parabolicCylinderThree := by
      have hdiff : (![-1, 0, 1] : Fin 3 → ZMod 3) - ![1, 0, 1] = ![1, 0, 0] := by
        ext i
        fin_cases i
        · rfl
        · rfl
        · rfl
      have hne : (![-1, 0, 1] : Fin 3 → ZMod 3) - ![1, 0, 1] ≠ 0 :=
        hdiff ▸ ne_zero_100_three
      refine ⟨![-1, 0, 1], rfl, ![1, 0, 1], rfl, hne, ?_⟩
      refine (Projectivization.mk_eq_mk_iff (ZMod 3) _ _ hne ne_zero_100_three).mpr ⟨1, ?_⟩
      rw [one_smul, hdiff]
    have hdvd := hmult R hRD 0
    have hchar : ringChar (ZMod 3) = 3 := ZMod.ringChar_zmod_n 3
    have hsing : parabolicCylinderThree ∩ Projectivization.affineLine (ZMod 3) 0 R = {0} := by
      ext v
      simp only [Set.mem_inter_iff, Projectivization.mem_affineLine_iff, sub_zero, R,
        Projectivization.submodule_mk, Submodule.mem_span_singleton, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hvS, c, rfl⟩
        change (c • (![1, 0, 0] : Fin 3 → ZMod 3)) 2 =
            ((c • (![1, 0, 0] : Fin 3 → ZMod 3)) 0) ^ 2 at hvS
        have hc2 : c * c = 0 := by
          have h1 : (0 : ZMod 3) = c ^ 2 := by simpa using hvS
          rw [sq] at h1
          exact h1.symm
        have hc0 : c = 0 := mul_self_eq_zero.mp hc2
        rw [hc0, zero_smul]
      · rintro rfl
        exact ⟨rfl, 0, zero_smul _ _⟩
    rw [hchar, hsing, Set.ncard_singleton] at hdvd
    omega

/-- **Sharpness 2 (`n = 3`, `q = 2` characteristic-`2` direction-bound threshold)**:
`hyperbolicParaboloidTwo` in `Fin 3 → ZMod 2` has cardinality `2 ^ (3 - 1) = 4` and sits at the
exact Storme–Sziklai boundary `2 * D.ncard = 12 = (2 + 3) * 2 ^ 1 + 2 * qSum 2 1`, while failing
`HasAffineLineMultiplicityDvd (ZMod 2) (ringChar (ZMod 2))`. -/
theorem sharpness_direction_bound_fin_three_zmod_two :
    hyperbolicParaboloidTwo.ncard =
        Nat.card (ZMod 2) ^ (Module.finrank (ZMod 2) (Fin 3 → ZMod 2) - 1) ∧
      2 * (Projectivization.affineDirectionSet (ZMod 2) hyperbolicParaboloidTwo).ncard =
        (Nat.card (ZMod 2) + 3) *
            Nat.card (ZMod 2) ^ (Module.finrank (ZMod 2) (Fin 3 → ZMod 2) - 2) +
          2 * Projectivization.qSum (Nat.card (ZMod 2))
            (Module.finrank (ZMod 2) (Fin 3 → ZMod 2) - 2) ∧
      ¬ Projectivization.HasAffineLineMultiplicityDvd (ZMod 2) (ringChar (ZMod 2))
          hyperbolicParaboloidTwo := by
  have hS_card : hyperbolicParaboloidTwo.ncard = 4 := by
    let f : ZMod 2 × ZMod 2 → Fin 3 → ZMod 2 := fun ab ↦ ![ab.1, ab.2, ab.1 * ab.2]
    have hf_inj : Function.Injective f := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
      Prod.ext (congrFun h 0) (congrFun h 1)
    have hset : hyperbolicParaboloidTwo = Set.range f := by
      ext v
      rw [hyperbolicParaboloidTwo]
      simp only [Set.mem_ofPred_eq, Set.mem_range, f]
      refine ⟨fun hv ↦ ⟨(v 0, v 1), ?_⟩, fun ⟨⟨_, _⟩, hab⟩ ↦ by
        rw [← hab]
        rfl⟩
      ext i
      fin_cases i
      · rfl
      · rfl
      · exact hv.symm
    rw [hset, Set.ncard_range_of_injective hf_inj, Nat.card_prod, Nat.card_zmod]
  refine ⟨?_, ?_, ?_⟩
  · rw [hS_card, Nat.card_zmod, Module.finrank_fin_fun]
    norm_num
  · rw [Nat.card_zmod, Module.finrank_fin_fun, Projectivization.qSum_one]
    let P001 := Projectivization.mk (ZMod 2) ![0, 0, 1] ne_zero_001_two
    have hD_compl : Projectivization.affineDirectionSet (ZMod 2) hyperbolicParaboloidTwo =
        Set.univ \ {P001} := by
      ext P
      induction P using Projectivization.ind with | h v hv =>
      simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_singleton_iff]
      constructor
      · rintro ⟨u, hu, w, hw, hne, hmk⟩ hP001
        have hmk' := hmk.trans hP001
        obtain ⟨c, hc⟩ :=
          (Projectivization.mk_eq_mk_iff (ZMod 2) (u - w) ![0, 0, 1] hne ne_zero_001_two).mp hmk'
        have hx : u 0 = w 0 := sub_eq_zero.mp (by simpa [Units.smul_def] using (congrFun hc 0).symm)
        have hy : u 1 = w 1 := sub_eq_zero.mp (by simpa [Units.smul_def] using (congrFun hc 1).symm)
        change u 2 = u 0 * u 1 at hu
        change w 2 = w 0 * w 1 at hw
        have hz : (u - w) 2 = 0 := by
          change u 2 - w 2 = 0
          rw [hu, hw, hx, hy, sub_self]
        have hc0 : (c : ZMod 2) = 0 := by simpa [Units.smul_def, hz] using congrFun hc 2
        exact c.ne_zero hc0
      · intro hne_P001
        have hxy_ne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
          by_contra hboth
          push Not at hboth
          have hv2 : v 2 ≠ 0 := fun h2 ↦ hv (by
            ext i
            fin_cases i
            · exact hboth.1
            · exact hboth.2
            · exact h2)
          apply hne_P001
          refine (Projectivization.mk_eq_mk_iff (ZMod 2) v ![0, 0, 1] hv ne_zero_001_two).mpr
            ⟨Units.mk0 (v 2) hv2, ?_⟩
          ext i
          fin_cases i
          · simp [hboth.1]
          · simp [hboth.2]
          · simp [Units.smul_def]
        by_cases hv0 : v 0 ≠ 0
        · let t : ZMod 2 := (v 0)⁻¹ * v 2 - v 1
          let u : Fin 3 → ZMod 2 := ![v 0, v 1 + t, v 0 * (v 1 + t)]
          let w : Fin 3 → ZMod 2 := ![0, t, 0]
          have hdiff : u - w = v := by
            ext i
            fin_cases i
            · simp [u, w]
            · simp [u, w]
            · simp [u, w, t, mul_inv_cancel_left₀ hv0]
          refine ⟨u, rfl, w, by simp [hyperbolicParaboloidTwo, w], hdiff ▸ hv, ?_⟩
          refine (Projectivization.mk_eq_mk_iff (ZMod 2) (u - w) v (hdiff ▸ hv) hv).mpr ⟨1, ?_⟩
          rw [one_smul, hdiff]
        · push Not at hv0
          have hv1 : v 1 ≠ 0 := hxy_ne.resolve_left (not_not.mpr hv0)
          let s : ZMod 2 := (v 1)⁻¹ * v 2
          let u : Fin 3 → ZMod 2 := ![s, v 1, s * v 1]
          let w : Fin 3 → ZMod 2 := ![s, 0, 0]
          have hdiff : u - w = v := by
            ext i
            fin_cases i
            · simp [u, w, hv0]
            · simp [u, w]
            · change ((v 1)⁻¹ * v 2) * v 1 - 0 = v 2
              rw [sub_zero, mul_comm, mul_inv_cancel_left₀ hv1]
          refine ⟨u, rfl, w, by simp [hyperbolicParaboloidTwo, w], hdiff ▸ hv, ?_⟩
          refine (Projectivization.mk_eq_mk_iff (ZMod 2) (u - w) v (hdiff ▸ hv) hv).mpr ⟨1, ?_⟩
          rw [one_smul, hdiff]
    rw [hD_compl, Set.ncard_sdiff (Set.subset_univ _), Set.ncard_singleton,
      Projectivization.ncard_univ_eq_qSum, Module.finrank_fin_fun, Nat.card_zmod,
      Projectivization.qSum_succ, Projectivization.qSum_succ, Projectivization.qSum_one]
    norm_num
  · intro hmult
    rw [Projectivization.hasAffineLineMultiplicityDvd_iff] at hmult
    let R := Projectivization.mk (ZMod 2) ![1, 0, 0] ne_zero_100_two
    have hRD : R ∈ Projectivization.affineDirectionSet (ZMod 2) hyperbolicParaboloidTwo := by
      have hne : (![1, 0, 0] : Fin 3 → ZMod 2) - 0 ≠ 0 := by
        rw [sub_zero]
        exact ne_zero_100_two
      refine ⟨![1, 0, 0], rfl, 0, rfl, hne, ?_⟩
      refine (Projectivization.mk_eq_mk_iff (ZMod 2) _ _ hne ne_zero_100_two).mpr ⟨1, ?_⟩
      simp
    have hdvd := hmult R hRD ![0, 1, 0]
    have hchar : ringChar (ZMod 2) = 2 := ZMod.ringChar_zmod_n 2
    have hsing : hyperbolicParaboloidTwo ∩
        Projectivization.affineLine (ZMod 2) ![0, 1, 0] R = {![0, 1, 0]} := by
      ext v
      simp only [Set.mem_inter_iff, Projectivization.mem_affineLine_iff, R,
        Projectivization.submodule_mk, Submodule.mem_span_singleton, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hvS, c, hc⟩
        have hv_eq : v = ![0, 1, 0] + c • ![1, 0, 0] := by
          rw [hc, add_sub_cancel]
        change v 2 = v 0 * v 1 at hvS
        have hv0 : v 0 = c := by simp [hv_eq]
        have hv1 : v 1 = 1 := by simp [hv_eq]
        have hv2 : v 2 = 0 := by simp [hv_eq]
        have hc0 : c = 0 := by
          rw [hv0, hv1, hv2, mul_one] at hvS
          exact hvS.symm
        rw [hv_eq, hc0, zero_smul, add_zero]
      · rintro rfl
        exact ⟨rfl, 0, by simp⟩
    rw [hchar, hsing, Set.ncard_singleton] at hdvd
    omega

/-- **Sharpness 3 (`n = 2`, `q = 3` planar direction-bound threshold)**: the planar parabola
`{v : Fin 2 → ZMod 3 | v 1 = (v 0) ^ 2}` in `Fin 2 → ZMod 3` has cardinality `3 ^ (2 - 1) = 3` and
sits at the exact planar threshold `2 * D.ncard = 6 = (3 + 3) * 3 ^ 0 + 2 * qSum 3 0`, while
failing `Projectivization.HasAffineLineMultiplicityDvd (ZMod 3) (ringChar (ZMod 3))`. -/
theorem sharpness_direction_bound_planar_zmod_three :
    ({v : Fin 2 → ZMod 3 | v 1 = (v 0) ^ 2} : Set (Fin 2 → ZMod 3)).ncard =
        Nat.card (ZMod 3) ^ (Module.finrank (ZMod 3) (Fin 2 → ZMod 3) - 1) ∧
      2 * (Projectivization.affineDirectionSet (ZMod 3)
          {v : Fin 2 → ZMod 3 | v 1 = (v 0) ^ 2}).ncard =
        (Nat.card (ZMod 3) + 3) *
            Nat.card (ZMod 3) ^ (Module.finrank (ZMod 3) (Fin 2 → ZMod 3) - 2) +
          2 * Projectivization.qSum (Nat.card (ZMod 3))
            (Module.finrank (ZMod 3) (Fin 2 → ZMod 3) - 2) ∧
      ¬ Projectivization.HasAffineLineMultiplicityDvd (ZMod 3) (ringChar (ZMod 3))
          {v : Fin 2 → ZMod 3 | v 1 = (v 0) ^ 2} := by
  let S : Set (Fin 2 → ZMod 3) := {v : Fin 2 → ZMod 3 | v 1 = (v 0) ^ 2}
  have h01_ne : (![0, 1] : Fin 2 → ZMod 3) ≠ 0 := by
    intro h
    have h1 : (![0, 1] : Fin 2 → ZMod 3) 1 = 0 := congrFun h 1
    norm_num at h1
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.card_zmod, Module.finrank_fin_fun]
    let f : ZMod 3 → Fin 2 → ZMod 3 := fun a ↦ ![a, a ^ 2]
    have hf_inj : Function.Injective f := fun a₁ a₂ h ↦ congrFun h 0
    have hset : S = Set.range f := by
      ext v
      simp only [S, Set.mem_ofPred_eq, Set.mem_range, f]
      refine ⟨fun hv ↦ ⟨v 0, ?_⟩, fun ⟨a, ha⟩ ↦ by
        rw [← ha]
        rfl⟩
      ext i
      fin_cases i
      · rfl
      · exact hv.symm
    change S.ncard = 3 ^ (2 - 1)
    rw [hset, Set.ncard_range_of_injective hf_inj, Nat.card_zmod]
    norm_num
  · rw [Nat.card_zmod, Module.finrank_fin_fun, show 2 - 2 = 0 from rfl, Projectivization.qSum_zero]
    let P01 := Projectivization.mk (ZMod 3) ![0, 1] h01_ne
    have hD_compl : Projectivization.affineDirectionSet (ZMod 3) S = Set.univ \ {P01} := by
      ext P
      induction P using Projectivization.ind with | h v hv =>
      simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_singleton_iff]
      constructor
      · rintro ⟨u, hu, w, hw, hne, hmk⟩ hP01
        obtain ⟨c, hc⟩ :=
          (Projectivization.mk_eq_mk_iff (ZMod 3) (u - w) ![0, 1] hne h01_ne).mp (hmk.trans hP01)
        have hx : u 0 = w 0 := sub_eq_zero.mp (by simpa [Units.smul_def] using (congrFun hc 0).symm)
        change u 1 = (u 0) ^ 2 at hu
        change w 1 = (w 0) ^ 2 at hw
        have hy : (u - w) 1 = 0 := by
          change u 1 - w 1 = 0
          rw [hu, hw, hx, sub_self]
        have hc0 : (c : ZMod 3) = 0 := by simpa [Units.smul_def, hy] using congrFun hc 1
        exact c.ne_zero hc0
      · intro hne_P01
        have hv0 : v 0 ≠ 0 := fun h0 ↦ hne_P01 (by
          have hv1 : v 1 ≠ 0 := fun h1 ↦ hv (by
            ext i
            fin_cases i
            · exact h0
            · exact h1)
          refine (Projectivization.mk_eq_mk_iff (ZMod 3) v ![0, 1] hv h01_ne).mpr
            ⟨Units.mk0 (v 1) hv1, ?_⟩
          ext i
          fin_cases i
          · simp [h0]
          · simp [Units.smul_def])
        let b : ZMod 3 := (v 0)⁻¹ * v 1
        let x₀ : ZMod 3 := 2 * (b - 1)
        let u : Fin 2 → ZMod 3 := ![x₀ + 1, (x₀ + 1) ^ 2]
        let w : Fin 2 → ZMod 3 := ![x₀, x₀ ^ 2]
        have hdiff : u - w = ![1, b] := by
          ext i
          fin_cases i
          · simp [u, w]
          · change (x₀ + 1) ^ 2 - x₀ ^ 2 = b
            have hring : ((2 * (b - 1)) + 1 : ZMod 3) ^ 2 - (2 * (b - 1)) ^ 2 =
                b + (3 : ZMod 3) * (b - 1) := by ring
            have h3 : (3 : ZMod 3) = 0 := rfl
            dsimp [x₀]
            rw [hring, h3, zero_mul, add_zero]
        have h1b_ne : (![1, b] : Fin 2 → ZMod 3) ≠ 0 := by
          intro h
          have h0 := congrFun h 0
          norm_num at h0
        refine ⟨u, rfl, w, rfl, hdiff ▸ h1b_ne, ?_⟩
        refine (Projectivization.mk_eq_mk_iff (ZMod 3) (u - w) v (hdiff ▸ h1b_ne) hv).mpr
          ⟨Units.mk0 (v 0)⁻¹ (inv_ne_zero hv0), ?_⟩
        rw [Units.smul_def, hdiff]
        ext i
        fin_cases i
        · simp [inv_mul_cancel₀ hv0]
        · simp [b]
    change 2 * (Projectivization.affineDirectionSet (ZMod 3) S).ncard = (3 + 3) * 3 ^ 0 + 2 * 0
    rw [hD_compl, Set.ncard_sdiff (Set.subset_univ _), Set.ncard_singleton,
      Projectivization.ncard_univ_eq_qSum, Module.finrank_fin_fun, Nat.card_zmod,
      Projectivization.qSum_succ, Projectivization.qSum_one]
    norm_num
  · intro hmult
    rw [Projectivization.hasAffineLineMultiplicityDvd_iff] at hmult
    let R := Projectivization.mk (ZMod 3) ![1, 0] ne_zero_10_three
    have hRD : R ∈ Projectivization.affineDirectionSet (ZMod 3) S := by
      have hdiff : (![-1, 1] : Fin 2 → ZMod 3) - ![1, 1] = ![1, 0] := by
        ext i
        fin_cases i
        · rfl
        · rfl
      have hne : (![-1, 1] : Fin 2 → ZMod 3) - ![1, 1] ≠ 0 :=
        hdiff ▸ ne_zero_10_three
      refine ⟨![-1, 1], rfl, ![1, 1], rfl, hne, ?_⟩
      refine (Projectivization.mk_eq_mk_iff (ZMod 3) _ _ hne ne_zero_10_three).mpr ⟨1, ?_⟩
      rw [one_smul, hdiff]
    have hdvd := hmult R hRD 0
    have hchar : ringChar (ZMod 3) = 3 := ZMod.ringChar_zmod_n 3
    have hsing : S ∩ Projectivization.affineLine (ZMod 3) 0 R = {0} := by
      ext v
      simp only [Set.mem_inter_iff, Projectivization.mem_affineLine_iff, sub_zero, R,
        Projectivization.submodule_mk, Submodule.mem_span_singleton, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hvS, c, rfl⟩
        change (c • (![1, 0] : Fin 2 → ZMod 3)) 1 =
            ((c • (![1, 0] : Fin 2 → ZMod 3)) 0) ^ 2 at hvS
        have hc2 : c * c = 0 := by
          have h1 : (0 : ZMod 3) = c ^ 2 := by simpa using hvS
          rw [sq] at h1
          exact h1.symm
        have hc0 : c = 0 := mul_self_eq_zero.mp hc2
        rw [hc0, zero_smul]
      · rintro rfl
        exact ⟨rfl, 0, zero_smul _ _⟩
    rw [hchar, hsing, Set.ncard_singleton] at hdvd
    omega

/-- **Sharpness 4 (necessity of the cardinality hypothesis `S.ncard = q ^ (n - 1)`)**: the `2`-point
subset `{(0 : Fin 2 → ZMod 3), ![1, 0]}` in `Fin 2 → ZMod 3` satisfies the strict direction bound
`2 * D.ncard = 2 < 6 = (3 + 3) * 3 ^ 0 + 2 * qSum 3 0`, but has cardinality `2 ≠ 3 ^ (2 - 1)` and
fails `Projectivization.HasAffineLineMultiplicityDvd (ZMod 3) (ringChar (ZMod 3))`. -/
theorem sharpness_cardinality_hyp_fin_two_zmod_three :
    ({(0 : Fin 2 → ZMod 3), ![1, 0]} : Set (Fin 2 → ZMod 3)).ncard ≠
        Nat.card (ZMod 3) ^ (Module.finrank (ZMod 3) (Fin 2 → ZMod 3) - 1) ∧
      2 * (Projectivization.affineDirectionSet (ZMod 3)
          {(0 : Fin 2 → ZMod 3), ![1, 0]}).ncard <
        (Nat.card (ZMod 3) + 3) *
            Nat.card (ZMod 3) ^ (Module.finrank (ZMod 3) (Fin 2 → ZMod 3) - 2) +
          2 * Projectivization.qSum (Nat.card (ZMod 3))
            (Module.finrank (ZMod 3) (Fin 2 → ZMod 3) - 2) ∧
      ¬ Projectivization.HasAffineLineMultiplicityDvd (ZMod 3) (ringChar (ZMod 3))
          {(0 : Fin 2 → ZMod 3), ![1, 0]} := by
  let S : Set (Fin 2 → ZMod 3) := {(0 : Fin 2 → ZMod 3), ![1, 0]}
  let R := Projectivization.mk (ZMod 3) ![1, 0] ne_zero_10_three
  have hS2 : S.ncard = 2 := Set.ncard_pair ne_zero_10_three.symm
  have hRD : R ∈ Projectivization.affineDirectionSet (ZMod 3) S := by
    have hne : (![1, 0] : Fin 2 → ZMod 3) - 0 ≠ 0 := by
      rw [sub_zero]
      exact ne_zero_10_three
    refine ⟨![1, 0], Set.mem_insert_of_mem _ (Set.mem_singleton _),
      0, Set.mem_insert _ _, hne, ?_⟩
    refine (Projectivization.mk_eq_mk_iff (ZMod 3) _ _ hne ne_zero_10_three).mpr ⟨1, ?_⟩
    simp
  refine ⟨?_, ?_, ?_⟩
  · change S.ncard ≠ _
    rw [hS2, Nat.card_zmod, Module.finrank_fin_fun]
    norm_num
  · have hD_sub : Projectivization.affineDirectionSet (ZMod 3) S ⊆ {R} := by
      rintro P ⟨u, hu, w, hw, hne, rfl⟩
      rw [Set.mem_singleton_iff]
      rcases hu with rfl | rfl
      · rcases hw with rfl | rfl
        · exact absurd (sub_self _) hne
        · have hc_neg : (-1 : ZMod 3) ≠ 0 := by norm_num
          refine (Projectivization.mk_eq_mk_iff (ZMod 3) _ _ hne ne_zero_10_three).mpr
            ⟨Units.mk0 (-1) hc_neg, ?_⟩
          simp [Units.smul_def]
      · rcases hw with rfl | rfl
        · refine (Projectivization.mk_eq_mk_iff (ZMod 3) _ _ hne ne_zero_10_three).mpr ⟨1, ?_⟩
          simp
        · exact absurd (sub_self _) hne
    have hle1 : (Projectivization.affineDirectionSet (ZMod 3) S).ncard ≤ 1 := by
      rw [← Set.ncard_singleton R]
      exact Set.ncard_le_ncard hD_sub (Set.toFinite _)
    change 2 * (Projectivization.affineDirectionSet (ZMod 3) S).ncard < _
    rw [Nat.card_zmod, Module.finrank_fin_fun, show 2 - 2 = 0 from rfl, Projectivization.qSum_zero]
    omega
  · intro hmult
    rw [Projectivization.hasAffineLineMultiplicityDvd_iff] at hmult
    have hdvd := hmult R hRD 0
    have hchar : ringChar (ZMod 3) = 3 := ZMod.ringChar_zmod_n 3
    have hinter : S ∩ Projectivization.affineLine (ZMod 3) 0 R = S := by
      refine Set.inter_eq_left.mpr fun v hv ↦ ?_
      rw [Projectivization.mem_affineLine_iff, sub_zero]
      change v ∈ (Projectivization.mk (ZMod 3) _ _).submodule
      rw [Projectivization.submodule_mk, Submodule.mem_span_singleton]
      rcases hv with rfl | rfl
      · exact ⟨0, zero_smul _ _⟩
      · exact ⟨1, one_smul _ _⟩
    rw [hchar, hinter, hS2] at hdvd
    omega

end GroundWitnessesAndSharpness

end LinearAlgebra.LinearSet.WeightRedeiProj
