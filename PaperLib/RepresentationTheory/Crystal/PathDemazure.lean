module

public import PaperLib.RepresentationTheory.Crystal.Demazure
public import PaperLib.RepresentationTheory.Crystal.PathCrystal
public import TauCeti.GroupTheory.Coxeter.DemazureProduct

import TauCeti.LinearAlgebra.RootSystem.Coxeter.Combinatorics
import TauCeti.LinearAlgebra.RootSystem.Coxeter.Length
import TauCeti.RepresentationTheory.LSPath.Integrality

/-!
# Demazure Subcrystals of Lakshmibai--Seshadri Paths and the Weyl Character Formula

For a finite reduced root datum `P : RootDatum ι X Y` with base `b : P.Base`, Weyl group
`P.weylGroup`, and dominant weight `lam : X` (`hlam : lam ∈ P.dominantChamber b`), this module
constructs Littelmann's Demazure subsets `crystalDemazureSet lam w` of `TauCeti.LSPath P b lam` by
filtering LS paths by the parabolic Bruhat order on their initial minimal coset direction, proves
the initial-direction `i`-string dichotomy and Kashiwara's Demazure `i`-string property
`NormalCrystal.HasDemazureStringProp`, identifies `NormalCrystal.stringSaturate` and
`NormalCrystal.wordSaturate` with `0`-Hecke Demazure multiplication on `P.weylGroup`, and deduces
both Littelmann's refined Demazure character formula and the Weyl character formula for
`(crystal hlam).formalCharacter` from `PaperLib.RepresentationTheory.Crystal.Demazure`.

## Main declarations

* `TauCeti.LSPath.crystalDemazureSet`: Demazure subset of `LSPath P b lam` at `w : P.weylGroup`,
  with `TauCeti.LSPath.mem_crystalDemazureSet_iff`, `TauCeti.LSPath.crystalDemazureSet_mono`,
  `TauCeti.LSPath.crystalDemazureSet_one`, and `TauCeti.LSPath.demazureSet_longestWeyl`.
* `TauCeti.LSPath.dir_zero_fIter_dichotomy`: dichotomy for the initial minimal coset direction
  `(π.dir 0).1` along any lowering `i`-string in `crystal hlam`.
* `TauCeti.LSPath.hasDemazureStringProp_demazureSet`,
  `TauCeti.LSPath.stringSaturate_demazureSet_of_isLeftDescent`,
  `TauCeti.LSPath.stringSaturate_demazureSet_of_not_isLeftDescent`,
  `TauCeti.LSPath.wordSaturate_singleton_straight`: Demazure `i`-string property and lowering
  saturation recursion of `crystalDemazureSet lam w` via `0`-Hecke Demazure products.
* `TauCeti.LSPath.setCharacter_demazureSet_demazureProd`,
  `TauCeti.LSPath.setCharacter_demazureSet_of_isReduced`,
  `TauCeti.LSPath.formalCharacter_crystal_eq_prod_demazureOperator`,
  `TauCeti.LSPath.weylDenominator_mul_formalCharacter_crystal_eq_dotAlternatization`,
  `TauCeti.LSPath.weylDenominator_mul_formalCharacter_crystal`: Littelmann's refined Demazure
  character formula and Weyl character formula for `crystal hlam`.
* `TauCeti.LSPath.demazureSet_witness_typeA1`: rank-one simply connected type `A₁` non-vacuity
  witness separating `straight` and `typeA1HalfPath`.
-/

public section
open scoped TensorProduct
open RootPairing

namespace TauCeti.LSPath

open PaperLib.LSPath

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-! ### Demazure subsets of Lakshmibai--Seshadri paths -/

section DemazureSet
variable {P : RootDatum ι X Y} [Finite ι] [P.IsReduced] {b : P.Base} {lam : X}

/-- **Demazure subset of Lakshmibai--Seshadri paths** (over a `RootDatum` crystal): the set of LS
paths `π : LSPath P b lam` whose initial minimal coset direction `(π.dir 0).1` lies Bruhat-below
the minimal coset representative of `w` modulo `P.wallIndices b lam`. -/
def crystalDemazureSet (lam : X) (w : P.weylGroup) : Set (LSPath P b lam) :=
  {π | (weylCoxeterSystem P b).BruhatLE (π.dir 0).val
    ((weylCoxeterSystem P b).minimalCosetRep (P.wallIndices b lam) w)}

/-- Definitional set-builder formula for `TauCeti.LSPath.crystalDemazureSet`. -/
theorem crystalDemazureSet_def (lam : X) (w : P.weylGroup) :
    crystalDemazureSet (P := P) (b := b) lam w = {π | (weylCoxeterSystem P b).BruhatLE (π.dir 0).val
      ((weylCoxeterSystem P b).minimalCosetRep (P.wallIndices b lam) w)} := (rfl)

/-- Membership in `crystalDemazureSet lam w` is equivalent to `(π.dir 0).1 ≤ w` in the Bruhat
order. -/
@[simp, grind =] theorem mem_crystalDemazureSet_iff {w : P.weylGroup} {π : LSPath P b lam} :
    π ∈ crystalDemazureSet (P := P) (b := b) lam w ↔
      (weylCoxeterSystem P b).BruhatLE (π.dir 0).val w := by
  change (weylCoxeterSystem P b).BruhatLE (π.dir 0).val
      ((weylCoxeterSystem P b).minimalCosetRep (P.wallIndices b lam) w) ↔ _
  refine ⟨fun h ↦ h.trans ((weylCoxeterSystem P b).minimalCosetRep_bruhatLE _ w), fun h ↦ ?_⟩
  have hm := h.minimalCosetRep (P.wallIndices b lam)
  rwa [(π.dir 0).property.minimalCosetRep_eq (weylCoxeterSystem P b)] at hm

/-- `crystalDemazureSet lam` is monotone with respect to the Bruhat order on `P.weylGroup`. -/
theorem crystalDemazureSet_mono {u v : P.weylGroup}
    (huv : (weylCoxeterSystem P b).BruhatLE u v) :
    crystalDemazureSet (P := P) (b := b) lam u ⊆ crystalDemazureSet (P := P) (b := b) lam v :=
  fun _ h ↦ mem_crystalDemazureSet_iff.mpr ((mem_crystalDemazureSet_iff.mp h).trans huv)

/-- The Demazure LS path subset at `1` consists solely of `LSPath.straight lam`. -/
@[simp, grind =] theorem crystalDemazureSet_one :
    crystalDemazureSet (P := P) (b := b) lam 1 = {straight lam} := by
  ext π; rw [mem_crystalDemazureSet_iff, Set.mem_singleton_iff, CoxeterSystem.bruhatLE_one_iff,
    eq_straight_iff_dir_zero_eq_one]

/-- The Demazure LS path subset at `longestWeyl P b` is the full carrier `Set.univ`. -/
@[simp, grind =] theorem demazureSet_longestWeyl :
    crystalDemazureSet (P := P) (b := b) lam (longestWeyl P b) = Set.univ := by
  ext π; simp only [mem_crystalDemazureSet_iff, Set.mem_univ, iff_true]
  exact (isLongest_longestWeyl P b).bruhatLE _

end DemazureSet

/-! ### Initial-direction `i`-string dichotomy and saturation of Demazure LS subsets -/

section StringDichotomyAndSaturation
variable {P : RootDatum ι X Y} [Finite ι] [P.IsReduced] {b : P.Base} {lam : X}

private theorem dir_zero_eq_of_sameRay_head_segments (hlam : lam ∈ P.dominantChamber b)
    (η : LSPath P b lam) {σ : P.weylGroup}
    (hσ : (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b lam) σ) {d : ℚ}
    (hd : 0 < d) {l : List (ℚ ⊗[ℤ] X)}
    (hseg : η.toPLPath ℚ (ratWeightMap P) =
      PLPath.ofSegments ℚ (d • ratWeightMap P (σ • lam) :: l)) :
    (η.dir 0).val = σ := by
  have := P.flip_isReduced
  by_cases h0 : lam = 0
  · subst h0
    exact (eq_of_isMinimalCosetRep_of_smul_eq hlam (η.dir 0).property
      ((weylCoxeterSystem P b).isMinimalCosetRep_one _) (by simp)).trans
      (eq_of_isMinimalCosetRep_of_smul_eq hlam hσ
        ((weylCoxeterSystem P b).isMinimalCosetRep_one _) (by simp)).symm
  have h0S : (0 : ℚ ⊗[ℤ] X) ∉ Set.range fun w : P.weylGroup ↦ ratWeightMap P (w • lam) := by
    rintro ⟨w, hw⟩
    have hw0 : w • lam = 0 := (ratWeightMap_injective P) (hw.trans (map_zero (ratWeightMap P)).symm)
    exact h0 (by simpa [hw0] using (inv_smul_smul w lam).symm)
  have hv0 : d • ratWeightMap P (σ • lam) ≠ 0 := fun hz ↦
    (smul_eq_zero.mp hz).elim hd.ne' fun hw0 ↦ h0S ⟨σ, hw0⟩
  have hSray := pairwise_not_sameRay_ratWeightMap_orbit P b lam
  have hηred := (η.isDistinguished_timed ℚ (ratWeightMap P) hlam
    (ratWeightMap_injective P).injOn).isReduced hSray h0S
  obtain ⟨u, hu, hray⟩ : ∃ u,
      (PLPath.normalize ℚ (d • ratWeightMap P (σ • lam) :: l)).head? = some u ∧
        SameRay ℚ (d • ratWeightMap P (σ • lam)) u := by
    rw [PLPath.normalize_cons]
    rcases PLPath.normalize ℚ l with _ | ⟨w, m⟩
    · rw [PLPath.consMerge_nil_of_ne_zero hv0]; exact ⟨_, rfl, SameRay.rfl⟩
    · by_cases hvw : SameRay ℚ (d • ratWeightMap P (σ • lam)) w
      · rw [PLPath.consMerge_cons_of_sameRay hvw]; exact ⟨_, rfl, SameRay.rfl.add_right hvw⟩
      · rw [PLPath.consMerge_cons_of_not_sameRay hvw]; exact ⟨_, rfl, SameRay.rfl⟩
  have hhead : ((η.timed ℚ (ratWeightMap P)).map Prod.snd).head? =
      some ((η.duration 0 : ℚ) • ratWeightMap P ((η.dir 0).val • lam)) := by
    simp [timed_def, List.ofFn_succ]
  rw [show (η.timed ℚ (ratWeightMap P)).map Prod.snd = (η.toPLPath ℚ (ratWeightMap P)).segments by
      rw [toPLPath_def, PLPath.segments_ofSegments, hηred.normalize_eq],
    hseg, PLPath.segments_ofSegments, hu, Option.some.injEq] at hhead; subst hhead
  have hray' : SameRay ℚ (ratWeightMap P (σ • lam)) (ratWeightMap P ((η.dir 0).val • lam)) := by
    simpa [inv_smul_smul₀ hd.ne', inv_smul_smul₀ (η.duration_pos 0).ne'] using
      (hray.pos_smul_left (inv_pos.mpr hd)).pos_smul_right (inv_pos.mpr (η.duration_pos 0))
  exact (eq_of_isMinimalCosetRep_of_smul_eq hlam hσ (η.dir 0).property (ratWeightMap_injective P
    (by by_contra hne; exact hSray ⟨σ, rfl⟩ ⟨(η.dir 0).val, rfl⟩ hne hray'))).symm

private theorem dir_zero_of_crystal_f_eq_some (hlam : lam ∈ P.dominantChamber b)
    {i : b.support} {π η : LSPath P b lam} (hf : (crystal hlam).f i π = some η) :
    (1 ≤ (crystal hlam).ε i π → (η.dir 0).val = (π.dir 0).val) ∧
      ((η.dir 0).val = (π.dir 0).val ∨ 0 < P.coroot' i ((π.dir 0).val • lam) ∧
        (weylCoxeterSystem P b).MinimalCosetRepCovBy (P.wallIndices b lam) (π.dir 0).val
          ((weylCoxeterSystem P b).simple i * (π.dir 0).val) ∧
        (η.dir 0).val = (weylCoxeterSystem P b).simple i * (π.dir 0).val) := by
  have := P.flip_isReduced; have hlow := (crystal_f_eq_some_iff hlam).mp hf
  have hφpos : 1 ≤ (crystal hlam).φ i π := by
    by_contra hlt
    exact Option.some_ne_none _ (hf.symm.trans ((crystal hlam).φ_eq_zero_iff.mp (by omega)))
  obtain ⟨k₀, j₁, θ, -, hθpos, -, hmin, hrise, -, -, hlow'⟩ :=
    π.exists_lower_toPLPath_eq hlam (ratWeightMap P) i (ratCorootForm P i)
      (ratCorootForm_apply_ratWeightMap P i) (ratWeightMap P (P.root i))
      (by rw [← crystal_φ_cast hlam i π]; exact_mod_cast hφpos)
  have hηseg := Option.some.inj (hlow.symm.trans hlow')
  have hrefl (d : ℚ) (w : P.weylGroup) :
      Module.preReflection (ratWeightMap P (P.root i)) (ratCorootForm P i)
          (d • ratWeightMap P (w • lam)) =
        d • ratWeightMap P (((weylCoxeterSystem P b).simple i * w) • lam) := by
    rw [map_smul, ← P.map_reflection_eq_preReflection i (ratCorootForm_apply_ratWeightMap P i),
      simple_mul_smul_eq_reflection]
  have hk₀_pos_imp (hk₀ : 1 ≤ k₀) : (η.dir 0).val = (π.dir 0).val := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k₀ ≠ 0)
    rw [show (((π.timed ℚ (ratWeightMap P)).map Prod.snd).take (k + 1)) =
        (π.duration 0 : ℚ) • ratWeightMap P ((π.dir 0).val • lam) ::
          (((π.timed ℚ (ratWeightMap P)).map Prod.snd).tail.take k) by
      simp [timed_def, List.ofFn_succ], List.cons_append, List.cons_append] at hηseg
    exact dir_zero_eq_of_sameRay_head_segments hlam η (π.dir 0).property (π.duration_pos 0) hηseg
  refine ⟨fun hε ↦ hk₀_pos_imp ?_, ?_⟩
  · by_contra hk0
    rw [show k₀ = 0 by omega, List.take_zero, List.sum_nil, map_zero] at hmin
    have hε' := crystal_ε_cast hlam i π; rw [← hmin, neg_zero] at hε'
    exact (by exact_mod_cast (by linarith : ((crystal hlam).ε i π : ℚ) < 1) :
      (crystal hlam).ε i π < 1).not_ge hε
  · by_cases hk₀ : 1 ≤ k₀
    · exact Or.inl (hk₀_pos_imp hk₀)
    · obtain rfl : k₀ = 0 := by omega
      have hr0 := hrise 0 le_rfl (Nat.zero_le _)
      simp only [List.take_zero, List.sum_nil, map_zero, timed_def, List.ofFn_succ, List.map_cons,
        List.take_succ_cons, List.sum_cons, add_zero, map_smul, ratCorootForm_apply_ratWeightMap,
        smul_eq_mul] at hr0
      have hpos0 : 0 < P.coroot' i ((π.dir 0).val • lam) :=
        by exact_mod_cast pos_of_mul_pos_right hr0 (Rat.cast_nonneg.mpr (π.duration_pos 0).le)
      have hcov := minimalCosetRepCovBy_simple_mul_of_coroot'_pos hlam (π.dir 0).property hpos0
      refine Or.inr ⟨hpos0, hcov, ?_⟩
      rcases Nat.eq_zero_or_pos (j₁ : ℕ) with hj0' | hjpos
      · obtain rfl : j₁ = 0 := Fin.ext hj0'
        simp only [Fin.val_zero, List.take_zero, List.drop_zero, List.nil_append,
          List.map_singleton, hrefl] at hηseg
        exact dir_zero_eq_of_sameRay_head_segments hlam η hcov.isMinimalCosetRep_right
          (mul_pos hθpos (π.duration_pos 0)) hηseg
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hjpos.ne'
        rw [List.take_zero, List.drop_zero, List.nil_append, hm, show
          ((π.timed ℚ (ratWeightMap P)).map Prod.snd).take (m + 1) =
            (π.duration 0 : ℚ) • ratWeightMap P ((π.dir 0).val • lam) ::
              (((π.timed ℚ (ratWeightMap P)).map Prod.snd).tail.take m) by
            simp [timed_def, List.ofFn_succ],
          List.cons_append, List.map_cons, hrefl, List.cons_append] at hηseg
        exact dir_zero_eq_of_sameRay_head_segments hlam η hcov.isMinimalCosetRep_right
          (π.duration_pos 0) hηseg

/-- **Initial-direction `i`-string dichotomy**: along the `i`-string starting at an `i`-highest LS
path `u` (`(crystal hlam).e i u = none`), either `(u_k.dir 0).1 = (u.dir 0).1` for all `0 ≤ k ≤ φ`,
or else `1 ≤ φ`, `0 < ⟨(u.dir 0).1 • lam, αᵢ^∨⟩`, `sᵢ * (u.dir 0).1` covers `(u.dir 0).1` in the
minimal-coset poset, and `(u_k.dir 0).1 = sᵢ * (u.dir 0).1` for all `1 ≤ k ≤ φ`. -/
theorem dir_zero_fIter_dichotomy (hlam : lam ∈ P.dominantChamber b) {i : b.support}
    {u : LSPath P b lam} (hu : (crystal hlam).e i u = none) :
    (∀ k ≤ (crystal hlam).φ i u, ∀ u_k,
        (crystal hlam).fIter i k u = some u_k → (u_k.dir 0).val = (u.dir 0).val) ∨
      (1 ≤ (crystal hlam).φ i u ∧ 0 < P.coroot' i ((u.dir 0).val • lam) ∧
        (weylCoxeterSystem P b).MinimalCosetRepCovBy (P.wallIndices b lam) (u.dir 0).val
          ((weylCoxeterSystem P b).simple i * (u.dir 0).val) ∧
        ∀ k, 1 ≤ k → k ≤ (crystal hlam).φ i u → ∀ u_k,
          (crystal hlam).fIter i k u = some u_k →
          (u_k.dir 0).val = (weylCoxeterSystem P b).simple i * (u.dir 0).val) := by
  have htail (u₁ : LSPath P b lam) (hu₁ : (crystal hlam).f i u = some u₁) {m : ℕ} :
      ∀ {v : LSPath P b lam}, (crystal hlam).fIter i m u₁ = some v →
        (v.dir 0).val = (u₁.dir 0).val := by
    induction m with
    | zero => intro v hv; rw [NormalCrystal.fIter_zero, Option.some.injEq] at hv; rw [← hv]
    | succ m ih =>
      intro v hv; rw [NormalCrystal.fIter_succ', Option.bind_eq_some_iff] at hv
      obtain ⟨z, hz, hzv⟩ := hv
      have hεz : 1 ≤ (crystal hlam).ε i z := by
        have := (crystal hlam).ε_eq_zero_iff.mpr hu
        have := (crystal hlam).ε_of_fIter_eq_some hz
        have := (crystal hlam).ε_of_f_eq_some hu₁; omega
      rw [(dir_zero_of_crystal_f_eq_some hlam hzv).1 hεz, ih hz]
  by_cases hφ : (crystal hlam).φ i u = 0
  · refine Or.inl fun k hk u_k huk ↦ ?_; obtain rfl : k = 0 := by omega
    rw [NormalCrystal.fIter_zero, Option.some.injEq] at huk; rw [← huk]
  · have hφ1 : 1 ≤ (crystal hlam).φ i u := by omega
    obtain ⟨u₁, hu₁⟩ := Option.isSome_iff_exists.mp
      (((crystal hlam).isSome_fIter_iff (i := i) (n := 1) (x := u)).mpr hφ1)
    rw [NormalCrystal.fIter_one] at hu₁
    rcases (dir_zero_of_crystal_f_eq_some hlam hu₁).2 with hsame | ⟨hpos, hcov, hstep⟩
    · refine Or.inl fun k _ u_k huk ↦ ?_
      rcases k with _ | m
      · rw [NormalCrystal.fIter_zero, Option.some.injEq] at huk; rw [← huk]
      · rw [NormalCrystal.fIter_succ, hu₁, Option.bind_some] at huk; rw [htail u₁ hu₁ huk, hsame]
    · refine Or.inr ⟨hφ1, hpos, hcov, fun k hk1 _ u_k huk ↦ ?_⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [NormalCrystal.fIter_succ, hu₁, Option.bind_some] at huk; rw [htail u₁ hu₁ huk, hstep]

private theorem not_isLeftDescent_dir_zero_of_crystal_e_eq_none
    (hlam : lam ∈ P.dominantChamber b) {i : b.support} {u : LSPath P b lam}
    (hu : (crystal hlam).e i u = none) :
    ¬(weylCoxeterSystem P b).IsLeftDescent (u.dir 0).val i := by
  have := P.flip_isReduced; intro hdesc
  have hc := crystal_ε_cast hlam i u; rw [(crystal hlam).ε_eq_zero_iff.mpr hu, Nat.cast_zero] at hc
  have hle := (show 0 ≤ (u.toPLPath ℚ (ratWeightMap P)).minHeight (ratCorootForm P i) by
    linarith).trans (u.minHeight_le_duration_mul_dir_zero (ratWeightMap P) (ratCorootForm P i))
  rw [ratCorootForm_apply_ratWeightMap] at hle
  have hzero := le_antisymm (coroot'_smul_nonpos_of_isLeftDescent hlam hdesc)
    (by exact_mod_cast nonneg_of_mul_nonneg_right hle (Rat.cast_pos.mpr (u.duration_pos 0)))
  have heq := eq_of_isMinimalCosetRep_of_smul_eq hlam
    ((u.dir 0).property.simple_mul_of_isLeftDescent (weylCoxeterSystem P b) hdesc)
      (u.dir 0).property
    (by rw [simple_mul_smul_eq_reflection, P.reflection_apply, hzero, zero_smul, sub_zero])
  have hlen := (weylCoxeterSystem P b).isLeftDescent_iff.mp hdesc; rw [heq] at hlen; omega

/-- Every `crystalDemazureSet lam w` is closed under the raising operators `(crystal hlam).e i`. -/
theorem mem_demazureSet_of_crystal_e_eq_some (hlam : lam ∈ P.dominantChamber b) {w : P.weylGroup}
    {i : b.support} {x y : LSPath P b lam} (hx : x ∈ crystalDemazureSet (P := P) (b := b) lam w)
    (he : (crystal hlam).e i x = some y) : y ∈ crystalDemazureSet (P := P) (b := b) lam w := by
  rw [mem_crystalDemazureSet_iff] at hx ⊢
  rcases (dir_zero_of_crystal_f_eq_some hlam ((crystal hlam).e_eq_some_iff.mp he)).2 with
    hsame | ⟨-, hcov, hstep⟩
  · rwa [← hsame]
  · exact hcov.bruhatLE.trans (hstep ▸ hx)

/-- Lowering an element `x ∈ crystalDemazureSet lam w` with `(crystal hlam).e i x ≠ none` preserves
`crystalDemazureSet lam w`. -/
theorem mem_demazureSet_of_crystal_f_eq_some_of_e_ne_none (hlam : lam ∈ P.dominantChamber b)
    {w : P.weylGroup} {i : b.support} {x z : LSPath P b lam}
    (hx : x ∈ crystalDemazureSet (P := P) (b := b) lam w) (he : (crystal hlam).e i x ≠ none)
    (hf : (crystal hlam).f i x = some z) : z ∈ crystalDemazureSet (P := P) (b := b) lam w := by
  rw [mem_crystalDemazureSet_iff] at hx ⊢
  have h0 := ((crystal hlam).e_ne_none_iff (i := i) (x := x)).mp he
  rwa [(dir_zero_of_crystal_f_eq_some hlam hf).1 (by omega)]

/-- **Kashiwara's Demazure `i`-string property for LS Demazure subsets**: for every simple root `i`
and Weyl element `w`, `crystalDemazureSet lam w` satisfies
`(crystal hlam).HasDemazureStringProp i`. -/
theorem hasDemazureStringProp_demazureSet (hlam : lam ∈ P.dominantChamber b)
    (i : b.support) (w : P.weylGroup) :
    (crystal hlam).HasDemazureStringProp i (crystalDemazureSet (P := P) (b := b) lam w) :=
  (crystal hlam).hasDemazureStringProp_iff.mpr
    ⟨fun _ _ hx he ↦ mem_demazureSet_of_crystal_e_eq_some hlam hx he,
      fun _ _ hx hne hf ↦ mem_demazureSet_of_crystal_f_eq_some_of_e_ne_none hlam hx hne hf⟩

/-- Lowering `i`-string saturation of `crystalDemazureSet lam w` when `sᵢ` is a left descent of `w`
leaves `crystalDemazureSet lam w` unchanged. -/
theorem stringSaturate_demazureSet_of_isLeftDescent (hlam : lam ∈ P.dominantChamber b)
    {w : P.weylGroup} {i : b.support} (hw : (weylCoxeterSystem P b).IsLeftDescent w i) :
    (crystal hlam).stringSaturate i (crystalDemazureSet (P := P) (b := b) lam w) =
      crystalDemazureSet (P := P) (b := b) lam w := by
  refine Set.Subset.antisymm ?_ ((crystal hlam).subset_stringSaturate i _)
  intro y hy
  obtain ⟨x, hx, n, hxy⟩ := (crystal hlam).mem_stringSaturate_iff.mp hy
  induction n generalizing x with
  | zero => rw [NormalCrystal.fIter_zero, Option.some.injEq] at hxy; exact hxy ▸ hx
  | succ n ih =>
    rw [NormalCrystal.fIter_succ, Option.bind_eq_some_iff] at hxy; obtain ⟨z, hxz, hzy⟩ := hxy
    have hz : z ∈ crystalDemazureSet (P := P) (b := b) lam w := by
      rw [mem_crystalDemazureSet_iff] at hx ⊢
      rcases (dir_zero_of_crystal_f_eq_some hlam hxz).2 with hsame | ⟨-, -, hstep⟩
      · rwa [hsame]
      · rw [hstep]; exact hx.simple_mul_of_isLeftDescent i hw
    exact @ih z hz hzy

/-- Lowering `i`-string saturation of `crystalDemazureSet lam w` when `sᵢ` is not a left descent of
`w` produces `crystalDemazureSet lam (sᵢ * w)`. -/
theorem stringSaturate_demazureSet_of_not_isLeftDescent (hlam : lam ∈ P.dominantChamber b)
    {w : P.weylGroup} {i : b.support} (hw : ¬(weylCoxeterSystem P b).IsLeftDescent w i) :
    (crystal hlam).stringSaturate i (crystalDemazureSet (P := P) (b := b) lam w) =
      crystalDemazureSet (P := P) (b := b) lam ((weylCoxeterSystem P b).simple i * w) := by
  set cs := weylCoxeterSystem P b
  set c := crystal hlam
  have hstep_w : cs.BruhatLE w (cs.simple i * w) :=
    (cs.bruhatStep_simple_mul i (by simp [cs.not_isLeftDescent_iff.mp hw])).bruhatLE
  refine Set.Subset.antisymm ?_ ?_
  · intro y hy
    obtain ⟨x, hx, n, hxy⟩ := c.mem_stringSaturate_iff.mp hy
    set u := c.stringHead i x
    have hu_mem : cs.BruhatLE (u.dir 0).val w := mem_crystalDemazureSet_iff.mp
      (c.stringHead_mem_of_e_closed (fun _ _ ↦ mem_demazureSet_of_crystal_e_eq_some hlam) hx)
    have huy : c.fIter i (c.ε i x + n) u = some y := by
      rw [c.fIter_add_demazure i, c.fIter_ε_stringHead i x, Option.bind_some]; exact hxy
    have hle_phi : c.ε i x + n ≤ c.φ i u :=
      (c.isSome_fIter_iff (i := i) (x := u)).mp (huy ▸ Option.isSome_some)
    rw [mem_crystalDemazureSet_iff]
    rcases dir_zero_fIter_dichotomy hlam (c.e_stringHead i x) with hconst | ⟨-, -, -, hjump⟩
    · rw [hconst _ hle_phi y huy]; exact hu_mem.trans hstep_w
    · by_cases hk0 : c.ε i x + n = 0
      · rw [hk0, NormalCrystal.fIter_zero, Option.some.injEq] at huy
        rw [← huy]; exact hu_mem.trans hstep_w
      · rw [hjump _ (by omega) hle_phi y huy]; exact hu_mem.simple_mul_of_not_isLeftDescent i hw
  · intro y hy
    set u := c.stringHead i y
    have hu_sw : cs.BruhatLE (u.dir 0).val (cs.simple i * w) := mem_crystalDemazureSet_iff.mp
      (c.stringHead_mem_of_e_closed (fun _ _ ↦ mem_demazureSet_of_crystal_e_eq_some hlam) hy)
    have h1 := hu_sw.bruhatLE_simple_mul
      (not_isLeftDescent_dir_zero_of_crystal_e_eq_none hlam (c.e_stringHead i y))
    rw [cs.simple_mul_simple_cancel_left] at h1
    exact c.mem_stringSaturate_iff.mpr ⟨u, mem_crystalDemazureSet_iff.mpr h1, c.ε i y,
      c.fIter_ε_stringHead i y⟩

/-- Iterated lowering saturation from `{straight lam}` along any word `ω : List b.support` yields
`crystalDemazureSet lam ((weylCoxeterSystem P b).demazureProd ω)`. -/
theorem wordSaturate_singleton_straight (hlam : lam ∈ P.dominantChamber b) :
    ∀ ω : List b.support,
      (crystal hlam).wordSaturate ω {straight lam} =
        crystalDemazureSet (P := P) (b := b) lam ((weylCoxeterSystem P b).demazureProd ω)
  | [] => by rw [NormalCrystal.wordSaturate_nil, CoxeterSystem.demazureProd_nil,
      crystalDemazureSet_one]
  | i :: ω => by
    rw [NormalCrystal.wordSaturate_cons, wordSaturate_singleton_straight hlam ω]
    by_cases hd : (weylCoxeterSystem P b).IsLeftDescent
        ((weylCoxeterSystem P b).demazureProd ω) i
    · rw [(weylCoxeterSystem P b).demazureProd_cons_of_isLeftDescent hd,
        stringSaturate_demazureSet_of_isLeftDescent hlam hd]
    · rw [(weylCoxeterSystem P b).demazureProd_cons_of_not_isLeftDescent hd,
        stringSaturate_demazureSet_of_not_isLeftDescent hlam hd]

end StringDichotomyAndSaturation

/-! ### Littelmann's refined Demazure character formula and the Weyl character formula -/

section CharacterFormulas
variable {P : RootDatum ι X Y} [Finite ι] [P.IsReduced] {b : P.Base} {lam : X}

/-- **Littelmann's refined Demazure character formula**: for every word `ω : List b.support`
(reduced or not), the subset character of `crystalDemazureSet lam (demazureProd ω)` in
`crystal hlam` equals the product of integral Demazure operators along `ω` applied to
`single lam 1`. -/
theorem setCharacter_demazureSet_demazureProd (hlam : lam ∈ P.dominantChamber b)
    [Fintype (LSPath P b lam)] (ω : List b.support) :
    (crystal hlam).setCharacter
        (crystalDemazureSet (P := P) (b := b) lam ((weylCoxeterSystem P b).demazureProd ω)) =
      (ω.map fun m : b.support ↦ P.demazureOperator m).prod (AddMonoidAlgebra.single lam 1) := by
  rw [← wordSaturate_singleton_straight hlam ω,
    (crystal hlam).setCharacter_wordSaturate ω fun k _ ↦ by
      rw [wordSaturate_singleton_straight hlam]
      exact hasDemazureStringProp_demazureSet hlam ω[k] _,
    (crystal hlam).setCharacter_singleton, crystal_wt_straight]

/-- Reduced-word form of **Littelmann's Demazure character formula**: for any reduced word `ω`
representing `w : P.weylGroup`, the subset character of `crystalDemazureSet lam w` equals the
product of Demazure operators along `ω` applied to `single lam 1`. -/
theorem setCharacter_demazureSet_of_isReduced (hlam : lam ∈ P.dominantChamber b)
    [Fintype (LSPath P b lam)] {w : P.weylGroup} {ω : List b.support}
    (hω : (weylCoxeterSystem P b).IsReduced ω) (hw : (weylCoxeterSystem P b).wordProd ω = w) :
    (crystal hlam).setCharacter (crystalDemazureSet (P := P) (b := b) lam w) =
      (ω.map fun m : b.support ↦ P.demazureOperator m).prod (AddMonoidAlgebra.single lam 1) := by
  rw [← hw, ← (weylCoxeterSystem P b).demazureProd_eq_wordProd_of_isReduced hω,
    setCharacter_demazureSet_demazureProd hlam ω]

private theorem wordProd_eq_longestWeyl_of_forall_isLeftDescent {ω : List b.support}
    (hdesc : ∀ i, (weylCoxeterSystem P b).IsLeftDescent ((weylCoxeterSystem P b).wordProd ω) i) :
    (weylCoxeterSystem P b).wordProd ω = longestWeyl P b := by
  have hinv : inversions P b ((weylCoxeterSystem P b).wordProd ω)⁻¹ = posRoots P b :=
    inversions_eq_posRoots_of_support_subset fun i hi ↦ (mem_inversions P b _ i).mpr
      ⟨b.isPos_of_mem_support hi, (isRightDescent_weylCoxeterSystem_iff P b _ ⟨i, hi⟩).mp
        ((weylCoxeterSystem P b).isRightDescent_inv_iff.mpr (hdesc ⟨i, hi⟩))⟩
  have heq := (eq_longestElement_iff (P := P) (b := b)).mpr hinv
  rw [inv_eq_iff_eq_inv, longestElement_inv] at heq
  exact heq.trans ((P.isLongest_longestElement b).unique (isLongest_longestWeyl P b))

/-- For any reduced word `ω` of `longestWeyl P b`, the formal character of `crystal hlam` equals the
product of Demazure operators along `ω` applied to `single lam 1`. -/
theorem formalCharacter_crystal_eq_prod_demazureOperator (hlam : lam ∈ P.dominantChamber b)
    [Fintype (LSPath P b lam)] {ω : List b.support}
    (hω : (weylCoxeterSystem P b).IsReduced ω)
    (hw₀ : (weylCoxeterSystem P b).wordProd ω = longestWeyl P b) :
    (crystal hlam).formalCharacter =
      (ω.map fun m : b.support ↦ P.demazureOperator m).prod (AddMonoidAlgebra.single lam 1) := by
  rw [← (crystal hlam).setCharacter_univ, ← demazureSet_longestWeyl (P := P) (b := b) (lam := lam),
    setCharacter_demazureSet_of_isReduced hlam hω hw₀]

/-- Dot-alternatization form of **Littelmann's Weyl character formula** for `crystal hlam`. -/
theorem weylDenominator_mul_formalCharacter_crystal_eq_dotAlternatization
    (hlam : lam ∈ P.dominantChamber b) [Fintype (LSPath P b lam)] [Fintype P.weylGroup] :
    weylDenominator P b * (crystal hlam).formalCharacter =
      P.dotAlternatization b (AddMonoidAlgebra.single lam 1) := by
  obtain ⟨ω, hω, hdesc⟩ := P.exists_isReduced_forall_isLeftDescent b
  have hgen : (crystal hlam).wordSaturate ω {straight lam} = Set.univ := by
    rw [wordSaturate_singleton_straight hlam,
      (weylCoxeterSystem P b).demazureProd_eq_wordProd_of_isReduced hω,
      wordProd_eq_longestWeyl_of_forall_isLeftDescent hdesc, demazureSet_longestWeyl]
  conv_rhs => rw [← crystal_wt_straight hlam]
  exact (crystal hlam).weylDenominator_mul_formalCharacter
    ((forall_crystal_e_eq_none_iff hlam _).mpr rfl) hω hdesc hgen fun k _ ↦ by
      rw [wordSaturate_singleton_straight hlam]
      exact hasDemazureStringProp_demazureSet hlam ω[k] _

/-- **Littelmann's Weyl character formula for the LS path crystal**: multiplying
`(crystal hlam).formalCharacter` by `weylDenominator P b` yields the signed Weyl-orbit sum over the
dot action on `lam`. -/
theorem weylDenominator_mul_formalCharacter_crystal (hlam : lam ∈ P.dominantChamber b)
    [Fintype (LSPath P b lam)] [Fintype P.weylGroup] :
    weylDenominator P b * (crystal hlam).formalCharacter =
      ∑ w : P.weylGroup, (weylSign P b w : ℤ) •
        AddMonoidAlgebra.single (w • lam - ∑ i ∈ inversionsFinset P b w⁻¹, P.root i) 1 := by
  rw [weylDenominator_mul_formalCharacter_crystal_eq_dotAlternatization hlam,
    P.dotAlternatization_single]

end CharacterFormulas

/-! ### Domain-authentic non-vacuity witness -/

section Witnesses

/-- Non-vacuity witness: `crystalDemazureSet` at `1` separates `straight` from `typeA1HalfPath` in
simply connected type `A₁`. -/
theorem demazureSet_witness_typeA1 :
    straight (Pi.single 0 2) ∈
        crystalDemazureSet (P := TauCeti.DynkinType.typeASimplyConnectedRootDatum 1)
          (b := TauCeti.DynkinType.typeASimplyConnectedBase 1) (Pi.single 0 2) 1 ∧
      typeA1HalfPath ∉
        crystalDemazureSet (P := TauCeti.DynkinType.typeASimplyConnectedRootDatum 1)
          (b := TauCeti.DynkinType.typeASimplyConnectedBase 1) (Pi.single 0 2) 1 := by
  refine ⟨by rw [crystalDemazureSet_one]; exact Set.mem_singleton _, fun h ↦ ?_⟩
  rw [crystalDemazureSet_one, Set.mem_singleton_iff] at h
  have hlen := congrArg LSPath.length h
  simp at hlen

end Witnesses

end TauCeti.LSPath
