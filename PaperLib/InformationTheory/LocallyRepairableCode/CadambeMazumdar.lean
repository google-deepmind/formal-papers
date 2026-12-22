module

public import PaperLib.InformationTheory.LocallyRepairableCode.CoordLocality
public import PaperLib.InformationTheory.Coding.SingletonBound

import Mathlib.LinearAlgebra.Dimension.RankNullity
import PaperLib.InformationTheory.Coding.PlotkinGriesmer
import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance
import TauCeti.InformationTheory.Coding.MinimumDistance.Operations

/-!
# The Generalized Cadambe--Mazumdar Bound and $k$-Optimal $(r, \delta)$-LRCs

This module develops the field-dependent upper bound on the dimension of an $(r, \delta)$-locally
repairable code due to Cadambe and Mazumdar (and its $(r, \delta)$ generalization by Prakash et
al.), together with $k$-optimality with respect to this bound:

1. **Optimal fixed-length linear code dimension**: `InformationTheory.optimalCodeDim F n d`,
   defined as the maximum `F`-dimension of a linear code in `Fin n → F` of minimum Hamming
   distance at least `d`, with boundedness, monotonicity, coordinate-reindex transfer, and
   vanishing for `n < d`.
2. **Support locality and the generalized Cadambe--Mazumdar bound**:
   `InformationTheory.HasSupportLocality` (coordinate $(r, \delta)$-locality on every active
   coordinate in `TauCeti.subcodeSupport C`), hereditary invariance of support locality under
   shortening `TauCeti.shorten C Wᶜ`, the local rank bound
   `Module.finrank F (TauCeti.puncture C W) ≤ r` for extensions `W ⊇ S` of size `r + δ - 1`, and
   the full generalized Cadambe--Mazumdar bound
   $$\dim_F C \le s r + k_{\mathrm{opt}}^{(q)}(n - s(r + \delta - 1), d)$$
   for every positive integer $s \ge 1$ (`InformationTheory.finrank_le_generalizedCMBoundTerm`).
3. **Cadambe--Mazumdar $k$-optimality**: `InformationTheory.IsCadambeMazumdarOptimal`, exact
   attainment of the minimum over all positive integers $s \ge 1$
   (`InformationTheory.isCadambeMazumdarOptimal_iff`), and a concrete witness on the binary
   repetition code.

## Main declarations

* `InformationTheory.optimalCodeDimSet`, `InformationTheory.optimalCodeDim`,
  `InformationTheory.optimalCodeDim_def`, `InformationTheory.optimalCodeDim_le`,
  `InformationTheory.finrank_le_optimalCodeDim`, `InformationTheory.optimalCodeDim_le_of_forall`,
  `InformationTheory.optimalCodeDim_eq_zero_of_lt`,
  `InformationTheory.optimalCodeDim_antitone_right`,
  `InformationTheory.optimalCodeDim_lt_of_plotkin`: maximum dimension $k_{\mathrm{opt}}^{(q)}(n, d)$
  of a linear code over `F` of length `n` and minimum distance at least `d`, and its Plotkin
  criterion.
* `InformationTheory.generalizedCMBoundTerm`, `InformationTheory.generalizedCMBoundTerm_def`,
  `InformationTheory.HasSupportLocality`,
  `InformationTheory.HasAllSymbolLocality.hasSupportLocality`,
  `InformationTheory.finrank_le_generalizedCMBoundTerm`: the $s$-th term of the generalized
  Cadambe--Mazumdar bound and the universal upper bound on `Module.finrank F C`.
* `InformationTheory.IsCadambeMazumdarOptimal`, `InformationTheory.isCadambeMazumdarOptimal_def`,
  `InformationTheory.isCadambeMazumdarOptimal_iff`,
  `InformationTheory.isCadambeMazumdarOptimal_of_le`,
  `InformationTheory.isCadambeMazumdarOptimal_repetitionCode_fin_three`: C-M $k$-optimal
  $(r, \delta)$-LRCs, minimum-attainment equivalence, and concrete witness.

## References

* Yuan Gao, Weijun Fang, Jingke Xu, Dong Wang, Sihuang Hu, *Optimal $(2,\delta)$ Locally
  Repairable Codes via Punctured Simplex Codes*, arXiv:2307.04323 (2023) (source licensed under
  CC0 1.0).
-/

@[expose] public section

namespace InformationTheory

open TauCeti

/-! ### Optimal fixed-length linear code dimension $k_{\mathrm{opt}}^{(q)}(n, d)$ -/

section OptimalCodeDim

variable (F : Type*) [Field F] [DecidableEq F]

/-- The set of `F`-dimensions achieved by linear codes in `Fin n → F` of minimum Hamming
distance at least `d`. -/
def optimalCodeDimSet (n d : ℕ) : Set ℕ :=
  { k : ℕ | ∃ C : LinearCode F (Fin n),
    d ≤ (C : Set (Fin n → F)).hammingMinDist ∧ Module.finrank F C = k }

/-- Defining equation for `optimalCodeDimSet`. -/
theorem optimalCodeDimSet_def (n d : ℕ) :
    optimalCodeDimSet F n d =
      { k : ℕ | ∃ C : LinearCode F (Fin n),
        d ≤ (C : Set (Fin n → F)).hammingMinDist ∧ Module.finrank F C = k } :=
  rfl

/-- Membership in `optimalCodeDimSet`. -/
@[simp, grind =]
theorem mem_optimalCodeDimSet {n d k : ℕ} :
    k ∈ optimalCodeDimSet F n d ↔
      ∃ C : LinearCode F (Fin n),
        d ≤ (C : Set (Fin n → F)).hammingMinDist ∧ Module.finrank F C = k :=
  Iff.rfl

/-- `optimalCodeDimSet F n d` is bounded above by the length `n`. -/
theorem bddAbove_optimalCodeDimSet (n d : ℕ) : BddAbove (optimalCodeDimSet F n d) := by
  refine ⟨n, ?_⟩
  rintro k ⟨C, -, rfl⟩
  exact (Submodule.finrank_le C).trans_eq (by simp)

/-- The maximum dimension $k_{\mathrm{opt}}^{(q)}(n, d)$ of a linear code over `F` of length `n`
and minimum Hamming distance at least `d`. -/
noncomputable def optimalCodeDim (n d : ℕ) : ℕ :=
  sSup (optimalCodeDimSet F n d)

/-- Defining equation for `optimalCodeDim`. -/
theorem optimalCodeDim_def (n d : ℕ) :
    optimalCodeDim F n d = sSup (optimalCodeDimSet F n d) :=
  rfl

variable {F}

/-- `optimalCodeDim F n d` never exceeds the block length `n`. -/
theorem optimalCodeDim_le (n d : ℕ) : optimalCodeDim F n d ≤ n :=
  csSup_le' fun _ ⟨C, _, hk⟩ ↦ hk ▸ (Submodule.finrank_le C).trans_eq (by simp)

/-- Every linear code `C : LinearCode F ι` with minimum distance at least `d` has dimension at most
`optimalCodeDim F (Fintype.card ι) d`. -/
theorem finrank_le_optimalCodeDim {ι : Type*} [Fintype ι] {C : LinearCode F ι} {d : ℕ}
    (hd : d ≤ (C : Set (ι → F)).hammingMinDist) :
    Module.finrank F C ≤ optimalCodeDim F (Fintype.card ι) d := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let C' : LinearCode F (Fin (Fintype.card ι)) := TauCeti.reindex C e
  have hd' : d ≤ (C' : Set (Fin (Fintype.card ι) → F)).hammingMinDist := by
    simpa [C'] using hd
  have hmem : Module.finrank F C' ∈ optimalCodeDimSet F (Fintype.card ι) d := ⟨C', hd', rfl⟩
  have hle : Module.finrank F C' ≤ optimalCodeDim F (Fintype.card ι) d :=
    le_csSup (bddAbove_optimalCodeDimSet F (Fintype.card ι) d) hmem
  have hfin : Module.finrank F C' = Module.finrank F C := finrank_reindex C e
  omega

/-- Upper-bound introduction rule for `optimalCodeDim F n d`. -/
theorem optimalCodeDim_le_of_forall {n d M : ℕ}
    (h : ∀ C : LinearCode F (Fin n),
      d ≤ (C : Set (Fin n → F)).hammingMinDist → Module.finrank F C ≤ M) :
    optimalCodeDim F n d ≤ M :=
  csSup_le' fun _ ⟨C, hd, hk⟩ ↦ hk ▸ h C hd

/-- Antitonicity of `optimalCodeDim F n d` in the minimum distance `d`. -/
theorem optimalCodeDim_antitone_right (n : ℕ) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    optimalCodeDim F n d₂ ≤ optimalCodeDim F n d₁ :=
  csSup_le' fun _ ⟨C, hd₂, hk⟩ ↦
    le_csSup (bddAbove_optimalCodeDimSet F n d₁) ⟨C, hd.trans hd₂, hk⟩

/-- When the required distance exceeds the block length (`n < d`), `optimalCodeDim F n d = 0`. -/
theorem optimalCodeDim_eq_zero_of_lt {n d : ℕ} (hnd : n < d) :
    optimalCodeDim F n d = 0 := by
  rw [optimalCodeDim_def]
  have hempty : optimalCodeDimSet F n d = ∅ := by
    ext k
    simp only [mem_optimalCodeDimSet, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro C hd _
    have hle : (C : Set (Fin n → F)).hammingMinDist ≤ n := by
      simpa using (Set.hammingMinDist_le_card (C := (C : Set (Fin n → F))))
    omega
  rw [hempty]
  simp

/-- Plotkin upper bound on `optimalCodeDim F n d`: when `(q - 1) * n < q * d` and
`q * d < q ^ m * (q * d - (q - 1) * n)`, every linear code over `F` of length `n` and minimum
distance at least `d` has dimension strictly less than `m`. -/
theorem optimalCodeDim_lt_of_plotkin [Finite F] {n d m : ℕ}
    (hplot : (Nat.card F - 1) * n < Nat.card F * d)
    (hpow : Nat.card F * d <
      Nat.card F ^ m * (Nat.card F * d - (Nat.card F - 1) * n)) :
    optimalCodeDim F n d < m := by
  let _ : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = Nat.card F := Fintype.card_eq_nat_card
  rw [← hcardF] at hplot hpow
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [pow_zero, one_mul] at hpow
    omega
  · suffices h : optimalCodeDim F n d ≤ m - 1 by omega
    refine optimalCodeDim_le_of_forall fun C hdC ↦ ?_
    have hcardC : Nat.card C = Fintype.card F ^ Module.finrank F C := by
      rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card]
    have hlen : Fintype.card (Fin n) = n := Fintype.card_fin n
    set q := Fintype.card F
    set k := Module.finrank F C
    set dC := (C : Set (Fin n → F)).hammingMinDist
    have hplotC : (q - 1) * Fintype.card (Fin n) < q * dC := by
      rw [hlen]
      exact lt_of_lt_of_le hplot (Nat.mul_le_mul_left q hdC)
    have hmul := plotkin_natCard_mul_sub_le (C := (C : Set (Fin n → F))) hplotC
    rw [SetLike.coe_sort_coe, hcardC, hlen] at hmul
    change q ^ k * (q * dC - (q - 1) * n) ≤ q * dC at hmul
    have hq_pos : 0 < q := Fintype.card_pos
    have hq1_lt : 1 < q := Fintype.one_lt_card
    have hpow_ge1 : 1 ≤ q ^ k := Nat.one_le_pow k q hq_pos
    have hplotC' : (q - 1) * n ≤ q * dC := by
      rw [hlen] at hplotC
      exact hplotC.le
    have hmul' : (q ^ k - 1) * (q * d) ≤ q ^ k * ((q - 1) * n) := by
      have h1 : (q ^ k - 1) * (q * dC) ≤ q ^ k * ((q - 1) * n) := by
        zify [hpow_ge1, hplotC'] at hmul ⊢
        nlinarith
      exact (Nat.mul_le_mul_left (q ^ k - 1) (Nat.mul_le_mul_left q hdC)).trans h1
    have hkey : q ^ k * (q * d - (q - 1) * n) ≤ q * d := by
      zify [hpow_ge1, hplot.le] at hmul' ⊢
      nlinarith
    have hpow_lt : q ^ k < q ^ m := by
      have h1 : q ^ k * (q * d - (q - 1) * n) < q ^ m * (q * d - (q - 1) * n) :=
        lt_of_le_of_lt hkey hpow
      exact Nat.lt_of_mul_lt_mul_right h1
    have hk_lt : k < m := (Nat.pow_lt_pow_iff_right hq1_lt).mp hpow_lt
    omega

end OptimalCodeDim

/-! ### Support locality and the generalized Cadambe--Mazumdar bound -/

section CadambeMazumdarBound

variable {F : Type*} [Field F] [DecidableEq F]

/-- A linear code `C : LinearCode F ι` has **support locality `(r, δ)`** if every coordinate in
`subcodeSupport C` admits a local repair group of size at most `r + δ - 1` and punctured minimum
distance at least `δ`. -/
def HasSupportLocality {ι : Type*} (C : LinearCode F ι) (r δ : ℕ) : Prop :=
  ∀ i ∈ subcodeSupport C, HasCoordLocality C i r δ

/-- Defining equivalence for `HasSupportLocality`. -/
theorem hasSupportLocality_def {ι : Type*} (C : LinearCode F ι) (r δ : ℕ) :
    HasSupportLocality C r δ ↔ ∀ i ∈ subcodeSupport C, HasCoordLocality C i r δ :=
  Iff.rfl

/-- Every code with all-symbol locality `(r, δ)` also has support locality `(r, δ)`. -/
theorem HasAllSymbolLocality.hasSupportLocality {ι : Type*} {C : LinearCode F ι} {r δ : ℕ}
    (h : HasAllSymbolLocality C r δ) :
    HasSupportLocality C r δ :=
  fun i _ ↦ (hasAllSymbolLocality_iff (C := C) (r := r) (δ := δ)).mp h i

/-- Extending a local repair group `S` (`S.card ≤ r + δ - 1`, `δ ≤ d(C|_S)`) inside a finite
ambient coordinate set `ι` to a subset `W ⊇ S` of cardinality `r + δ - 1` yields a punctured code
`puncture C W` of dimension at most `r`. -/
theorem finrank_puncture_le_of_subset {ι : Type*} [Finite ι] {C : LinearCode F ι}
    {S W : Finset ι} {r δ : ℕ} (hδ1 : 1 ≤ δ) (hSW : S ⊆ W) (hWcard : W.card = r + δ - 1)
    (hdist : δ ≤ (puncture C (S : Set ι) : Set (↥(S : Set ι) → F)).hammingMinDist) :
    Module.finrank F (puncture C (W : Set ι)) ≤ r := by
  let _ := Fintype.ofFinite ι
  classical
  have hS_card : Fintype.card ↑(S : Set ι) = S.card := by simp
  have hS_dual := sub_one_le_finrank_localParitySubcode hδ1 hdist
  have hdual_sum := Submodule.finrank_add_finrank_euclideanDual (puncture C (S : Set ι))
  rw [euclideanDual_puncture (S : Set ι) C, ← finrank_localParitySubcode,
    hS_card] at hdual_sum
  have hS_dim : Module.finrank F (puncture C (S : Set ι)) ≤ S.card - (δ - 1) := by omega
  have hS_le_W : S.card ≤ W.card := Finset.card_le_card hSW
  let π : puncture C (W : Set ι) →ₗ[F] puncture C (S : Set ι) :=
    { toFun := fun y ↦
        ⟨fun s ↦ y.val ⟨s.val, Finset.mem_coe.mpr (hSW (Finset.mem_coe.mp s.property))⟩, by
          obtain ⟨x, hxC, hxy⟩ := mem_puncture.mp y.property
          exact mem_puncture.mpr ⟨x, hxC, fun s ↦ hxy ⟨s.val, _⟩⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hrn := π.finrank_range_add_finrank_ker
  have hrange_le : Module.finrank F (LinearMap.range π) ≤ S.card - (δ - 1) :=
    (Submodule.finrank_le (LinearMap.range π)).trans hS_dim
  let T : Finset ι := W \ S
  let ρ : LinearMap.ker π →ₗ[F] (↥(T : Set ι) → F) :=
    { toFun := fun y t ↦
        y.val.val ⟨t.val,
          Finset.mem_coe.mpr (Finset.sdiff_subset (Finset.mem_coe.mp t.property))⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hρ_inj : Function.Injective ρ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro y hy
    rw [Submodule.mem_bot]
    apply Subtype.ext
    apply Subtype.ext
    ext w
    by_cases hwS : w.val ∈ S
    · have hp : (π y).val ⟨w.val, Finset.mem_coe.mpr hwS⟩ = 0 := by
        rw [LinearMap.mem_ker.mp y.property]
        rfl
      exact hp
    · have hwT : w.val ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp w.property, hwS⟩
      exact congrFun (LinearMap.mem_ker.mp hy) ⟨w.val, Finset.mem_coe.mpr hwT⟩
  have hker_le : Module.finrank F (LinearMap.ker π) ≤ W.card - S.card := by
    have hT_card : Fintype.card ↑(T : Set ι) = T.card := by simp
    have h1 := LinearMap.finrank_le_finrank_of_injective hρ_inj
    rw [Module.finrank_fintype_fun_eq_card, hT_card, Finset.card_sdiff] at h1
    have hsub : S ∩ W = S := Finset.inter_eq_left.mpr hSW
    rw [hsub] at h1
    exact h1
  omega

private lemma hasSupportLocality_shorten_compl {ι : Type*} [Finite ι]
    {C : LinearCode F ι} {W : Set ι} {r δ : ℕ} (hloc : HasSupportLocality C r δ) :
    HasSupportLocality (shorten C Wᶜ) r δ := by
  let _ := Fintype.ofFinite ι
  classical
  intro j hj
  obtain ⟨z, hz_sh, hzj⟩ := mem_subcodeSupport.mp hj
  obtain ⟨x, hxC, hxW, hxz⟩ := mem_shorten.mp hz_sh
  have hj_supp : j.val ∈ subcodeSupport C :=
    mem_subcodeSupport.mpr ⟨x, hxC, fun h0 ↦ hzj ((hxz j).symm.trans h0)⟩
  obtain ⟨S, hjS, hScard, hdist⟩ := (hasCoordLocality_iff (C := C) (i := j.val) (r := r)
    (δ := δ)).mp (hloc j.val hj_supp)
  let S' : Finset ↥Wᶜ := Finset.univ.filter fun u : ↥Wᶜ ↦ u.val ∈ S
  have hjS' : j ∈ S' := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjS⟩
  have hS'card : S'.card ≤ r + δ - 1 := by
    refine le_trans ?_ hScard
    exact Finset.card_le_card_of_injOn Subtype.val
      (fun u hu ↦ (Finset.mem_filter.mp hu).2)
      (fun u₁ _ u₂ _ h ↦ Subtype.ext h)
  let P' : LinearCode F ↥(S' : Set ↥Wᶜ) := puncture (shorten C Wᶜ) (S' : Set ↥Wᶜ)
  let y₀ : ↥(S' : Set ↥Wᶜ) → F := fun u ↦ z u.val
  have hy₀_mem : y₀ ∈ P' := mem_puncture.mpr ⟨z, hz_sh, fun _ ↦ rfl⟩
  have hy₀_ne : y₀ ≠ 0 := by
    intro h0
    have hval : y₀ ⟨j, hjS'⟩ = 0 := congrFun h0 ⟨j, hjS'⟩
    exact hzj hval
  have hP'_ne : P' ≠ ⊥ := fun hbot ↦ hy₀_ne (by simpa [hbot] using hy₀_mem)
  have hP'_add : P'.toAddSubgroup ≠ ⊥ := fun h ↦ hP'_ne (Submodule.toAddSubgroup_injective h)
  obtain ⟨y, hyP, hy0, hymin⟩ := Set.exists_hammingNorm_eq_hammingMinDist hP'_add
  rw [Submodule.coe_toAddSubgroup] at hymin
  obtain ⟨z', hz'sh, hz'y⟩ := mem_puncture.mp hyP
  obtain ⟨x', hx'C, hx'W, hx'z'⟩ := mem_shorten.mp hz'sh
  let y' : ↥(S : Set ι) → F := fun u ↦ x' u.val
  have hy'_mem : y' ∈ puncture C (S : Set ι) := mem_puncture.mpr ⟨x', hx'C, fun _ ↦ rfl⟩
  have hy'_ne : y' ≠ 0 := by
    intro h0
    apply hy0
    ext u
    have huS : u.val.val ∈ S := (Finset.mem_filter.mp u.property).2
    have h1 := congrFun h0 ⟨u.val.val, huS⟩
    exact (hz'y u).symm.trans ((hx'z' u.val).symm.trans h1)
  have hnorm_eq : hammingNorm y' = hammingNorm y := by
    have h1 : hammingNorm y' = (Finset.univ.filter fun v : ↥(S : Set ι) ↦ y' v ≠ 0).card := rfl
    have h2 : hammingNorm y = (Finset.univ.filter fun u : ↥(S' : Set ↥Wᶜ) ↦ y u ≠ 0).card := rfl
    rw [h1, h2]
    symm
    refine Finset.card_bij
      (fun (u : ↥(S' : Set ↥Wᶜ)) _ ↦
        (⟨u.val.val, (Finset.mem_filter.mp u.property).2⟩ : ↥(S : Set ι)))
      (fun u hu ↦ ?_) (fun u₁ _ u₂ _ h ↦ ?_) (fun v hv ↦ ?_)
    · rw [Finset.mem_filter] at hu ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa [y', hx'z' u.val, hz'y u] using hu.2
    · exact Subtype.ext (Subtype.ext (Subtype.mk.inj h))
    · rw [Finset.mem_filter] at hv
      have hvW : v.val ∈ Wᶜ := by
        simpa [y'] using mt (hx'W v.val) hv.2
      have hvS' : (⟨v.val, hvW⟩ : ↥Wᶜ) ∈ S' :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.property⟩
      have hy_ne : y ⟨⟨v.val, hvW⟩, hvS'⟩ ≠ 0 := by
        rw [← hz'y ⟨⟨v.val, hvW⟩, hvS'⟩, ← hx'z' ⟨v.val, hvW⟩]
        exact hv.2
      exact ⟨⟨⟨v.val, hvW⟩, hvS'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_ne⟩, rfl⟩
  have hdist' : δ ≤ (P' : Set (↥(S' : Set ↥Wᶜ) → F)).hammingMinDist := by
    rw [← hymin, ← hnorm_eq]
    exact hdist.trans (Set.hammingMinDist_le_hammingNorm (puncture C (S : Set ι)).zero_mem
      hy'_mem hy'_ne)
  exact (hasCoordLocality_iff (C := shorten C Wᶜ) (i := j) (r := r) (δ := δ)).mpr
    ⟨S', hjS', hS'card, hdist'⟩

omit [DecidableEq F] in
private lemma exists_mem_subcodeSupport_of_ne_bot {ι : Type*} {C : LinearCode F ι} (hC : C ≠ ⊥) :
    ∃ i : ι, i ∈ subcodeSupport C := by
  by_contra hnone
  push Not at hnone
  apply hC
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  ext i
  by_contra hxi
  exact hnone i (mem_subcodeSupport.mpr ⟨x, hx, hxi⟩)

private lemma finrank_le_of_supportLocality_aux (s : ℕ) :
    ∀ {ι : Type*} [Fintype ι] (C : LinearCode F ι) {r δ : ℕ},
      C ≠ ⊥ → 1 ≤ r → 2 ≤ δ → 1 ≤ s → s * (r + δ - 1) ≤ Fintype.card ι →
      HasSupportLocality C r δ →
      Module.finrank F C ≤
        s * r + optimalCodeDim F (Fintype.card ι - s * (r + δ - 1))
          (C : Set (ι → F)).hammingMinDist := by
  induction s with
  | zero =>
    intro _ _ _ _ _ _ _ hs0
    omega
  | succ s ih =>
    intro ι _ C r δ hC hr hδ _ hlen hloc
    classical
    have hstep1 : r + δ - 1 ≤ Fintype.card ι := by nlinarith
    obtain ⟨j₀, hj₀⟩ := exists_mem_subcodeSupport_of_ne_bot hC
    obtain ⟨S, hj₀S, hScard, hSdist⟩ := (hasCoordLocality_iff (C := C) (i := j₀) (r := r)
      (δ := δ)).mp (hloc j₀ hj₀)
    have hTcard : r + δ - 1 - S.card ≤ Sᶜ.card := by
      rw [Finset.card_compl]
      omega
    obtain ⟨T, hTS, hT_eq⟩ := Finset.exists_subset_card_eq hTcard
    let W : Finset ι := S ∪ T
    have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun x hxS hxT ↦
      (Finset.mem_compl.mp (hTS hxT)) hxS
    have hSW : S ⊆ W := Finset.subset_union_left
    have hWcard : W.card = r + δ - 1 := by
      rw [Finset.card_union_of_disjoint hdisj, hT_eq]
      omega
    have hpunc_le : Module.finrank F (puncture C (W : Set ι)) ≤ r :=
      finrank_puncture_le_of_subset (by omega) hSW hWcard hSdist
    let C' : LinearCode F ↥(W : Set ι)ᶜ := shorten C (W : Set ι)ᶜ
    have hrn := finrank_shorten_add_finrank_puncture_compl C (W : Set ι)ᶜ
    rw [compl_compl] at hrn
    have hfin_le : Module.finrank F C ≤ r + Module.finrank F C' := by
      dsimp only [C']
      omega
    have hW_card : Fintype.card ↑(W : Set ι) = W.card := by simp
    have hcard_compl : Fintype.card ↥(W : Set ι)ᶜ = Fintype.card ι - (r + δ - 1) := by
      rw [Fintype.card_compl_set, hW_card, hWcard]
    by_cases hC'0 : C' = ⊥
    · have hdim0 : Module.finrank F C' = 0 := by rw [hC'0, finrank_bot]
      have h1 : Module.finrank F C ≤ r := by omega
      have h2 : r ≤ (s + 1) * r := Nat.le_mul_of_pos_left r (by omega)
      omega
    · have hC'_add_ne : (AdditiveCode.shorten C.toAddSubgroup (W : Set ι)ᶜ) ≠ ⊥ := by
        intro h
        rw [← LinearCode.shorten_toAddSubgroup C (W : Set ι)ᶜ] at h
        exact hC'0 (Submodule.toAddSubgroup_injective h)
      have hcoe_eq : (C' : Set (↥(W : Set ι)ᶜ → F)) =
          (AdditiveCode.shorten C.toAddSubgroup (W : Set ι)ᶜ : Set (↥(W : Set ι)ᶜ → F)) := by
        dsimp only [C']
        rw [← Submodule.coe_toAddSubgroup, LinearCode.shorten_toAddSubgroup]
      have hd_le : (C : Set (ι → F)).hammingMinDist ≤
          (C' : Set (↥(W : Set ι)ᶜ → F)).hammingMinDist := by
        rw [← Submodule.coe_toAddSubgroup C, hcoe_eq]
        exact AdditiveCode.hammingMinDist_le_hammingMinDist_shorten
          C.toAddSubgroup (W : Set ι)ᶜ hC'_add_ne
      rcases Nat.eq_zero_or_pos s with rfl | hs_pos
      · simp only [zero_add, one_mul]
        have hopt := finrank_le_optimalCodeDim (C := C') hd_le
        rw [hcard_compl] at hopt
        omega
      · have hloc' : HasSupportLocality C' r δ := hasSupportLocality_shorten_compl hloc
        have hlen' : s * (r + δ - 1) ≤ Fintype.card ↥(W : Set ι)ᶜ := by
          rw [hcard_compl]
          have hmul_eq : (s + 1) * (r + δ - 1) = s * (r + δ - 1) + (r + δ - 1) := by ring
          omega
        have ih' := ih C' hC'0 hr hδ hs_pos hlen' hloc'
        have hsub_eq : Fintype.card ↥(W : Set ι)ᶜ - s * (r + δ - 1) =
            Fintype.card ι - (s + 1) * (r + δ - 1) := by
          rw [hcard_compl]
          have hmul_eq : (s + 1) * (r + δ - 1) = s * (r + δ - 1) + (r + δ - 1) := by ring
          omega
        have hant := optimalCodeDim_antitone_right (F := F)
          (Fintype.card ι - (s + 1) * (r + δ - 1)) hd_le
        rw [hsub_eq] at ih'
        have hmul_r : r + s * r = (s + 1) * r := by ring
        omega

variable (F) in
/-- The $s$-th term $s r + k_{\mathrm{opt}}^{(q)}(n - s(r + \delta - 1), d)$ in the generalized
Cadambe--Mazumdar bound for an $(r, \delta)$-locally repairable code of length `n` and minimum
distance `d` over a finite field `F`. -/
noncomputable def generalizedCMBoundTerm (n r δ d s : ℕ) : ℕ :=
  s * r + optimalCodeDim F (n - s * (r + δ - 1)) d

variable (F) in
/-- Defining equation for `generalizedCMBoundTerm`. -/
theorem generalizedCMBoundTerm_def (n r δ d s : ℕ) :
    generalizedCMBoundTerm F n r δ d s = s * r + optimalCodeDim F (n - s * (r + δ - 1)) d :=
  rfl

/-- **The Generalized Cadambe--Mazumdar Bound**: every nonzero linear code `C : LinearCode F ι`
over a field `F` with all-symbol locality `(r, δ)` (`1 ≤ r`, `2 ≤ δ`) satisfies
$$\dim_F C \le s r + k_{\mathrm{opt}}^{(q)}(|\iota| - s(r + \delta - 1), d_{\min}(C))$$
for every positive integer `1 ≤ s` with `s * (r + δ - 1) ≤ Fintype.card ι`. -/
theorem finrank_le_generalizedCMBoundTerm {ι : Type*} [Fintype ι]
    {C : LinearCode F ι} (hC : C ≠ ⊥) {r δ s : ℕ}
    (hr : 1 ≤ r) (hδ : 2 ≤ δ) (hs : 1 ≤ s)
    (hlen : s * (r + δ - 1) ≤ Fintype.card ι)
    (hloc : HasAllSymbolLocality C r δ) :
    Module.finrank F C ≤
      generalizedCMBoundTerm F (Fintype.card ι) r δ (C : Set (ι → F)).hammingMinDist s :=
  finrank_le_of_supportLocality_aux s C hC hr hδ hs hlen
    (HasAllSymbolLocality.hasSupportLocality hloc)

end CadambeMazumdarBound

/-! ### Cadambe--Mazumdar $k$-optimality and concrete witnesses -/

section CMOptimality

variable {F : Type*} [Field F] [DecidableEq F]

/-- A nonzero linear code `C : LinearCode F ι` is **$k$-optimal with respect to the generalized
Cadambe--Mazumdar bound** (with parameters `(r, δ)`) if it has all-symbol locality `(r, δ)` and
attains equality in the generalized Cadambe--Mazumdar bound for some positive integer `1 ≤ s` with
`s * (r + δ - 1) ≤ Fintype.card ι`. -/
def IsCadambeMazumdarOptimal {ι : Type*} [Fintype ι]
    (C : LinearCode F ι) (r δ : ℕ) : Prop :=
  C ≠ ⊥ ∧ HasAllSymbolLocality C r δ ∧
    ∃ s : ℕ, 1 ≤ s ∧ s * (r + δ - 1) ≤ Fintype.card ι ∧
      generalizedCMBoundTerm F (Fintype.card ι) r δ
        (C : Set (ι → F)).hammingMinDist s ≤ Module.finrank F C

/-- Defining equivalence for `IsCadambeMazumdarOptimal`. -/
theorem isCadambeMazumdarOptimal_def {ι : Type*} [Fintype ι]
    (C : LinearCode F ι) (r δ : ℕ) :
    IsCadambeMazumdarOptimal C r δ ↔
      C ≠ ⊥ ∧ HasAllSymbolLocality C r δ ∧
        ∃ s : ℕ, 1 ≤ s ∧ s * (r + δ - 1) ≤ Fintype.card ι ∧
          generalizedCMBoundTerm F (Fintype.card ι) r δ
            (C : Set (ι → F)).hammingMinDist s ≤ Module.finrank F C :=
  Iff.rfl

/-- Characterization of C-M $k$-optimality (`1 ≤ r`, `2 ≤ δ`) as exact attainment of the minimum
of `generalizedCMBoundTerm` over all positive integers `1 ≤ s` with
`s * (r + δ - 1) ≤ Fintype.card ι`. -/
theorem isCadambeMazumdarOptimal_iff {ι : Type*} [Fintype ι]
    {C : LinearCode F ι} {r δ : ℕ} (hr : 1 ≤ r) (hδ : 2 ≤ δ) :
    IsCadambeMazumdarOptimal C r δ ↔
      C ≠ ⊥ ∧ HasAllSymbolLocality C r δ ∧
        (∀ s : ℕ, 1 ≤ s → s * (r + δ - 1) ≤ Fintype.card ι →
          Module.finrank F C ≤
            generalizedCMBoundTerm F (Fintype.card ι) r δ
              (C : Set (ι → F)).hammingMinDist s) ∧
        (∃ s : ℕ, 1 ≤ s ∧ s * (r + δ - 1) ≤ Fintype.card ι ∧
          generalizedCMBoundTerm F (Fintype.card ι) r δ
            (C : Set (ι → F)).hammingMinDist s = Module.finrank F C) := by
  constructor
  · rintro ⟨hC, hloc, s, hs, hlen, hle⟩
    have hupper := finrank_le_generalizedCMBoundTerm hC hr hδ hs hlen hloc
    exact ⟨hC, hloc,
      fun s' hs' hlen' ↦ finrank_le_generalizedCMBoundTerm hC hr hδ hs' hlen' hloc,
      ⟨s, hs, hlen, le_antisymm hle hupper⟩⟩
  · rintro ⟨hC, hloc, _, s, hs, hlen, heq⟩
    exact ⟨hC, hloc, s, hs, hlen, heq.le⟩

/-- Witness introduction rule for `IsCadambeMazumdarOptimal`. -/
theorem isCadambeMazumdarOptimal_of_le {ι : Type*} [Fintype ι]
    {C : LinearCode F ι} {r δ s : ℕ} (hC : C ≠ ⊥) (hloc : HasAllSymbolLocality C r δ)
    (hs : 1 ≤ s) (hlen : s * (r + δ - 1) ≤ Fintype.card ι)
    (hopt : generalizedCMBoundTerm F (Fintype.card ι) r δ
      (C : Set (ι → F)).hammingMinDist s ≤ Module.finrank F C) :
    IsCadambeMazumdarOptimal C r δ :=
  ⟨hC, hloc, s, hs, hlen, hopt⟩

private local instance instFactPrimeTwoCM : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The `[3, 1, 3]` binary repetition code is a C-M $k$-optimal `(1, 3)`-LRC attaining the
generalized Cadambe--Mazumdar bound `1 * 1 + optimalCodeDim (ZMod 2) 0 3 = 1` with equality. -/
theorem isCadambeMazumdarOptimal_repetitionCode_fin_three :
    IsCadambeMazumdarOptimal (repetitionCode (ZMod 2) (Fin 3)) 1 3 ∧
      (∀ s : ℕ, 1 ≤ s → s * (1 + 3 - 1) ≤ Fintype.card (Fin 3) →
        generalizedCMBoundTerm (ZMod 2) (Fintype.card (Fin 3)) 1 3
          (repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)).hammingMinDist s =
          Module.finrank (ZMod 2) (repetitionCode (ZMod 2) (Fin 3))) := by
  have hMDS : IsMDS (repetitionCode (ZMod 2) (Fin 3)) := isMDS_repetitionCode
  have hne : repetitionCode (ZMod 2) (Fin 3) ≠ ⊥ := hMDS.ne_bot
  have hd : (repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)).hammingMinDist = 3 := by
    simp
  have hfin : Module.finrank (ZMod 2) (repetitionCode (ZMod 2) (Fin 3)) = 1 := by
    have hsing := hMDS.finrank_add_hammingMinDist
    rw [hd, Fintype.card_fin] at hsing
    omega
  have hloc : HasAllSymbolLocality (repetitionCode (ZMod 2) (Fin 3)) 1 3 := by
    rw [hasAllSymbolLocality_iff]
    intro i
    rw [hasCoordLocality_iff]
    refine ⟨Finset.univ, Finset.mem_univ i, by simp, ?_⟩
    let eUniv : ↥(↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3)) ≃ Fin 3 :=
      { toFun := Subtype.val
        invFun := fun j ↦ ⟨j, Finset.mem_coe.mpr (Finset.mem_univ j)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hpunc : puncture (repetitionCode (ZMod 2) (Fin 3))
        (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3)) =
          TauCeti.reindex (repetitionCode (ZMod 2) (Fin 3)) eUniv := by
      ext y
      simp only [mem_puncture, mem_reindex, eUniv]
      rfl
    rw [hpunc, hammingMinDist_reindex, hd]
  have h0 : optimalCodeDim (ZMod 2) (3 - (1 + 3 - 1)) 3 = 0 :=
    optimalCodeDim_eq_zero_of_lt (by omega)
  have hcm : IsCadambeMazumdarOptimal (repetitionCode (ZMod 2) (Fin 3)) 1 3 := by
    refine isCadambeMazumdarOptimal_of_le (s := 1) hne hloc le_rfl (by simp) ?_
    rw [generalizedCMBoundTerm_def, hd, hfin, Fintype.card_fin, one_mul, one_mul, h0]
  refine ⟨hcm, fun s hs hlen ↦ ?_⟩
  rw [Fintype.card_fin] at hlen
  have hs1 : s = 1 := by omega
  subst hs1
  rw [generalizedCMBoundTerm_def, hd, hfin, Fintype.card_fin, one_mul, one_mul, h0]

end CMOptimality

end InformationTheory
