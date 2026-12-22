module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Elementary.Basic
public import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance
public import TauCeti.InformationTheory.Coding.Equivalence

import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Coding.EuclideanDual

/-!
# Locality of Block and Linear Codes and the Singleton-Type Bound

This module develops coordinate repair locality for block and linear codes, equivalence invariance,
the Gopalan--Huang--Simitci--Yekhanin Singleton-type upper bound on minimum Hamming distance, and
Singleton-optimal linear locally repairable codes.

## Main declarations

* `TauCeti.codeSlice`, `TauCeti.codeProjSlice`, `TauCeti.HasLocality`: coordinate value slices,
  their projections, and $r$-locality of a block code.
* `TauCeti.hasLocality_iff_forall_eq_of_eq_on`, `TauCeti.LinearCode.hasLocality_iff_forall_eq_zero`,
  `TauCeti.IsMonomialEquivalent.hasLocality_iff`, `TauCeti.IsPermutationEquivalent.hasLocality_iff`:
  functional, zero-kernel, and monomial/permutation equivalence characterizations of locality.
* `TauCeti.hammingMinDist_add_finrank_add_ceil_le`,
  `TauCeti.hammingMinDist_le_singletonLRCBound`,
  `TauCeti.hammingMinDist_le_singletonLRCBound_int`: the Singleton-type bound
  $d(C) \le n - k - \lceil k / r \rceil + 2$ for nonzero linear codes of locality $r \ge 1$.
* `TauCeti.IsOptimalLRC`, `TauCeti.singletonLRCBound_dist_three_eq`,
  `TauCeti.singletonLRCBound_dist_four_eq`: Singleton-optimal linear locally repairable codes and
  parameter identities for distances $3$ and $4$.
-/

public section

open Finset

namespace TauCeti

/-! ### Coordinate slices and `HasLocality` -/

section BlockCodeLocality

variable {ι A : Type*}

/-- The slice `C(i, a) = {c ∈ C | c i = a}` of codewords taking value `a` at coordinate `i`. -/
@[expose]
def codeSlice (C : Set (ι → A)) (i : ι) (a : A) : Set (ι → A) :=
  {c ∈ C | c i = a}

/-- Defining equation for `codeSlice`. -/
theorem codeSlice_def (C : Set (ι → A)) (i : ι) (a : A) :
    codeSlice C i a = {c ∈ C | c i = a} := rfl

/-- Membership characterization for `codeSlice`. -/
@[simp, grind =]
theorem mem_codeSlice_iff {C : Set (ι → A)} {i : ι} {a : A} {c : ι → A} :
    c ∈ codeSlice C i a ↔ c ∈ C ∧ c i = a := Iff.rfl

/-- The projection `C_I(i, a)` of `codeSlice C i a` onto a coordinate subset `I : Set ι`. -/
@[expose]
def codeProjSlice (C : Set (ι → A)) (I : Set ι) (i : ι) (a : A) : Set (I → A) :=
  I.domRestrict '' codeSlice C i a

/-- Defining equation for `codeProjSlice`. -/
theorem codeProjSlice_def (C : Set (ι → A)) (I : Set ι) (i : ι) (a : A) :
    codeProjSlice C I i a = I.domRestrict '' codeSlice C i a := rfl

/-- Membership characterization for `codeProjSlice`. -/
@[grind =]
theorem mem_codeProjSlice_iff {C : Set (ι → A)} {I : Set ι} {i : ι} {a : A} {w : I → A} :
    w ∈ codeProjSlice C I i a ↔ ∃ c ∈ C, c i = a ∧ I.domRestrict c = w := by
  simp only [codeProjSlice, Set.mem_image, mem_codeSlice_iff, and_assoc]

/-- A block code `C : Set (ι → A)` has **locality `r`** if for every coordinate `i : ι` there is a
finite subset `I : Finset ι` with `i ∉ I` and `I.card ≤ r` such that the projected slices
`codeProjSlice C I i a` and `codeProjSlice C I i b` are disjoint whenever `a ≠ b`. -/
@[expose]
def HasLocality (C : Set (ι → A)) (r : ℕ) : Prop :=
  ∀ i : ι, ∃ I : Finset ι, i ∉ I ∧ I.card ≤ r ∧
    ∀ ⦃a b : A⦄, a ≠ b → Disjoint (codeProjSlice C (I : Set ι) i a)
      (codeProjSlice C (I : Set ι) i b)

/-- Defining equation for `HasLocality`. -/
theorem hasLocality_def (C : Set (ι → A)) (r : ℕ) :
    HasLocality C r ↔ ∀ i : ι, ∃ I : Finset ι, i ∉ I ∧ I.card ≤ r ∧
      ∀ ⦃a b : A⦄, a ≠ b → Disjoint (codeProjSlice C (I : Set ι) i a)
        (codeProjSlice C (I : Set ι) i b) := Iff.rfl

/-- A block code has locality `r` if and only if each coordinate `i` is uniquely determined on `C`
by at most `r` other coordinates. -/
theorem hasLocality_iff_forall_eq_of_eq_on {C : Set (ι → A)} {r : ℕ} :
    HasLocality C r ↔ ∀ i : ι, ∃ I : Finset ι, i ∉ I ∧ I.card ≤ r ∧
      ∀ ⦃x y : ι → A⦄, x ∈ C → y ∈ C → (∀ j ∈ I, x j = y j) → x i = y i := by
  refine forall_congr' fun i ↦ exists_congr fun I ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨fun hdisj x y hx hy hxy ↦ ?_, fun hdet a b hab ↦ ?_⟩
  · by_contra hne
    have hmem₁ : (I : Set ι).domRestrict x ∈ codeProjSlice C (I : Set ι) i (x i) :=
      ⟨x, ⟨hx, rfl⟩, rfl⟩
    have hmem₂ : (I : Set ι).domRestrict x ∈ codeProjSlice C (I : Set ι) i (y i) :=
      ⟨y, ⟨hy, rfl⟩, funext fun ⟨j, hj⟩ ↦ (hxy j hj).symm⟩
    exact Set.disjoint_left.mp (hdisj hne) hmem₁ hmem₂
  · rw [Set.disjoint_left]
    rintro _ ⟨x, ⟨hx, rfl⟩, rfl⟩ ⟨y, ⟨hy, rfl⟩, hyx⟩
    refine hab (hdet hx hy fun j hj ↦ ?_)
    exact (congrFun hyx ⟨j, hj⟩).symm

/-- Locality is monotone in the locality parameter `r`. -/
theorem HasLocality.mono {C : Set (ι → A)} {r r' : ℕ} (h : HasLocality C r) (hr : r ≤ r') :
    HasLocality C r' := by
  intro i
  obtain ⟨I, hiI, hcard, hdisj⟩ := h i
  exact ⟨I, hiI, hcard.trans hr, hdisj⟩

end BlockCodeLocality

/-! ### Linear-code locality and equivalence invariance -/

section LinearCodeLocality

/-- A linear code over a ring `R` has locality `r` if and only if for every coordinate `i`, there
is a repair set `I` of size at most `r` avoiding `i` such that codewords vanishing on `I` vanish
at `i`. -/
theorem LinearCode.hasLocality_iff_forall_eq_zero {R ι : Type*} [Ring R] (C : LinearCode R ι)
    (r : ℕ) :
    HasLocality (C : Set (ι → R)) r ↔ ∀ i : ι, ∃ I : Finset ι, i ∉ I ∧ I.card ≤ r ∧
      ∀ x ∈ C, (∀ j ∈ I, x j = 0) → x i = 0 := by
  rw [hasLocality_iff_forall_eq_of_eq_on]
  refine forall_congr' fun i ↦ exists_congr fun I ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨fun h x hx hx0 ↦ ?_, fun h x y hx hy hxy ↦ ?_⟩
  · simpa using h hx C.zero_mem fun j hj ↦ by simp [hx0 j hj]
  · have hsub : x - y ∈ C := C.sub_mem hx hy
    have hz : (x - y) i = 0 := h (x - y) hsub fun j hj ↦ sub_eq_zero.mpr (hxy j hj)
    exact sub_eq_zero.mp hz

/-- Monomial equivalence preserves `HasLocality`. -/
theorem IsMonomialEquivalent.hasLocality_iff {R ι κ : Type*} [CommRing R]
    {C : LinearCode R ι} {D : LinearCode R κ} (h : IsMonomialEquivalent C D) (r : ℕ) :
    HasLocality (C : Set (ι → R)) r ↔ HasLocality (D : Set (κ → R)) r := by
  classical
  obtain ⟨u, e, rfl⟩ := isMonomialEquivalent_iff.mp h
  rw [LinearCode.hasLocality_iff_forall_eq_zero, LinearCode.hasLocality_iff_forall_eq_zero]
  constructor
  · intro hC k
    obtain ⟨I, hiI, hcard, hzero⟩ := hC (e.symm k)
    refine ⟨I.map e.toEmbedding, ?_, by simpa using hcard, fun y hy hy0 ↦ ?_⟩
    · simp only [Finset.mem_map_equiv]
      exact hiI
    · obtain ⟨x, hxC, rfl⟩ := Submodule.mem_map.mp hy
      have hx0 : ∀ j ∈ I, x j = 0 := fun j hj ↦ by
        have hmem : e j ∈ I.map e.toEmbedding := Finset.mem_map_of_mem e.toEmbedding hj
        have hval := hy0 (e j) hmem
        simp only [LinearEquiv.coe_toLinearMap, monomialEquiv_apply, Equiv.symm_apply_apply,
          Units.mul_right_eq_zero] at hval
        exact hval
      have hxk := hzero x hxC hx0
      simp [hxk]
  · intro hD i
    obtain ⟨J, hjJ, hcard, hzero⟩ := hD (e i)
    refine ⟨J.map e.symm.toEmbedding, ?_, by simpa using hcard, fun x hxC hx0 ↦ ?_⟩
    · simp only [Finset.mem_map_equiv, Equiv.symm_symm]
      exact hjJ
    · have hyD : monomialEquiv u e x ∈ C.map (monomialEquiv u e).toLinearMap :=
        Submodule.mem_map_of_mem hxC
      have hy0 : ∀ k ∈ J, monomialEquiv u e x k = 0 := fun k hk ↦ by
        have hmem : e.symm k ∈ J.map e.symm.toEmbedding :=
          Finset.mem_map_of_mem e.symm.toEmbedding hk
        simp [hx0 (e.symm k) hmem]
      have hyi := hzero _ hyD hy0
      simpa only [monomialEquiv_apply, Equiv.symm_apply_apply, Units.mul_right_eq_zero] using hyi

/-- Permutation equivalence preserves `HasLocality`. -/
theorem IsPermutationEquivalent.hasLocality_iff {R ι κ : Type*} [CommRing R]
    {C : LinearCode R ι} {D : LinearCode R κ} (h : IsPermutationEquivalent C D) (r : ℕ) :
    HasLocality (C : Set (ι → R)) r ↔ HasLocality (D : Set (κ → R)) r :=
  h.isMonomialEquivalent.hasLocality_iff r

/-- Over any ring `R` and `m : ℕ`, `repetitionCode R (Fin (m + 2))` has locality `1`. -/
theorem hasLocality_repetitionCode_fin_succ_succ (R : Type*) [Ring R] (m : ℕ) :
    HasLocality (repetitionCode R (Fin (m + 2)) : Set (Fin (m + 2) → R)) 1 := by
  rw [LinearCode.hasLocality_iff_forall_eq_zero]
  intro i
  by_cases hi0 : i = 0
  · subst hi0
    refine ⟨{1}, Finset.notMem_singleton.mpr Fin.zero_ne_one, by simp, fun x hx hx0 ↦ ?_⟩
    obtain ⟨a, rfl⟩ := (mem_repetitionCode R (Fin (m + 2))).mp hx
    exact hx0 1 (Finset.mem_singleton_self 1)
  · refine ⟨{0}, Finset.notMem_singleton.mpr hi0, by simp, fun x hx hx0 ↦ ?_⟩
    obtain ⟨a, rfl⟩ := (mem_repetitionCode R (Fin (m + 2))).mp hx
    exact hx0 0 (Finset.mem_singleton_self 0)

/-- Over a nontrivial ring `R` and nonempty coordinate set `ι`, the full ambient code `⊤` never has
locality `r` for any `r : ℕ`. -/
theorem not_hasLocality_top {R ι : Type*} [Ring R] [Nontrivial R] [Nonempty ι] (r : ℕ) :
    ¬ HasLocality ((⊤ : LinearCode R ι) : Set (ι → R)) r := by
  classical
  rw [LinearCode.hasLocality_iff_forall_eq_zero]
  push Not
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨i₀, fun I hi₀ _ ↦ ⟨Pi.single i₀ 1, Submodule.mem_top, fun j hj ↦ ?_, by simp⟩⟩
  exact Pi.single_eq_of_ne (by rintro rfl; exact hi₀ hj) 1

end LinearCodeLocality

/-! ### Gopalan–Huang–Simitci–Yekhanin Singleton-type bound -/

section SingletonTypeBound

variable {F ι : Type*} [Field F]

/-- Coordinate restriction linear map from a linear code `C` to `S → F`. -/
private def codeRestrictLinearMap (C : LinearCode F ι) (S : Finset ι) : C →ₗ[F] (S → F) where
  toFun x j := x.val j.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Rank `dim_F (C|_S)` of the projection of `C` onto `S`. -/
private noncomputable def projRank (C : LinearCode F ι) (S : Finset ι) : ℕ :=
  Module.finrank F (LinearMap.range (codeRestrictLinearMap C S))

private lemma projRank_empty (C : LinearCode F ι) : projRank C ∅ = 0 := by
  unfold projRank
  exact Module.finrank_zero_of_subsingleton

private lemma projRank_univ [Fintype ι] (C : LinearCode F ι) :
    projRank C Finset.univ = Module.finrank F C := by
  unfold projRank
  have hinj : Function.Injective (codeRestrictLinearMap C Finset.univ) := by
    intro x y hxy
    ext i
    exact congrFun hxy ⟨i, Finset.mem_univ i⟩
  exact LinearMap.finrank_range_of_inj hinj

private lemma projRank_insert_le [DecidableEq ι] (C : LinearCode F ι) (S : Finset ι)
    (a : ι) :
    projRank C (insert a S) ≤ projRank C S + 1 := by
  let res : LinearMap.range (codeRestrictLinearMap C (insert a S)) →ₗ[F]
      LinearMap.range (codeRestrictLinearMap C S) :=
    { toFun := fun w ↦ ⟨fun j ↦ w.val ⟨j.val, Finset.mem_insert_of_mem j.property⟩, by
        obtain ⟨x, hx⟩ := w.property
        exact ⟨x, funext fun j ↦ congrFun hx ⟨j.val, Finset.mem_insert_of_mem j.property⟩⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hsurj : Function.Surjective res := by
    rintro ⟨u, x, rfl⟩
    exact ⟨⟨codeRestrictLinearMap C (insert a S) x, x, rfl⟩, rfl⟩
  have hrr := LinearMap.finrank_range_add_finrank_ker res
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrr
  let ev : LinearMap.ker res →ₗ[F] F :=
    { toFun := fun z ↦ z.val.val ⟨a, Finset.mem_insert_self a S⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hev_inj : Function.Injective ev := by
    intro z₁ z₂ hz
    ext ⟨j, hj⟩
    rcases Finset.mem_insert.mp hj with rfl | hjS
    · exact hz
    · have h₁ : (res z₁.val).val ⟨j, hjS⟩ = 0 :=
      congrFun (congrArg Subtype.val z₁.property) ⟨j, hjS⟩
      have h₂ : (res z₂.val).val ⟨j, hjS⟩ = 0 :=
        congrFun (congrArg Subtype.val z₂.property) ⟨j, hjS⟩
      exact h₁.trans h₂.symm
  have hker : Module.finrank F (LinearMap.ker res) ≤ 1 := by
    simpa using LinearMap.finrank_le_finrank_of_injective hev_inj
  unfold projRank
  omega

private lemma projRank_union_le_add_card [DecidableEq ι] (C : LinearCode F ι)
    (S A : Finset ι) :
    projRank C (S ∪ A) ≤ projRank C S + A.card := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a B haB ih =>
    rw [Finset.union_insert, Finset.card_insert_of_notMem haB]
    exact (projRank_insert_le C (S ∪ B) a).trans (by omega)

private lemma projRank_insert_eq_of_repair [DecidableEq ι] (C : LinearCode F ι)
    {T I : Finset ι} {i : ι} (hIT : I ⊆ T)
    (hrep : ∀ x ∈ C, (∀ j ∈ I, x j = 0) → x i = 0) :
    projRank C (insert i T) = projRank C T := by
  let res : LinearMap.range (codeRestrictLinearMap C (insert i T)) →ₗ[F]
      LinearMap.range (codeRestrictLinearMap C T) :=
    { toFun := fun w ↦ ⟨fun j ↦ w.val ⟨j.val, Finset.mem_insert_of_mem j.property⟩, by
        obtain ⟨x, hx⟩ := w.property
        exact ⟨x, funext fun j ↦ congrFun hx ⟨j.val, Finset.mem_insert_of_mem j.property⟩⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hbij : Function.Bijective res := by
    refine ⟨fun w₁ w₂ hw ↦ ?_, ?_⟩
    · obtain ⟨x₁, hx₁⟩ := w₁.property
      obtain ⟨x₂, hx₂⟩ := w₂.property
      have hT : ∀ j ∈ I, (x₁.val - x₂.val) j = 0 := fun j hj ↦ by
        have hjT : j ∈ T := hIT hj
        have hval := congrFun (congrArg Subtype.val hw) ⟨j, hjT⟩
        have hv₁ := congrFun hx₁ ⟨j, Finset.mem_insert_of_mem hjT⟩
        have hv₂ := congrFun hx₂ ⟨j, Finset.mem_insert_of_mem hjT⟩
        change w₁.val ⟨j, Finset.mem_insert_of_mem hjT⟩ =
          w₂.val ⟨j, Finset.mem_insert_of_mem hjT⟩ at hval
        change x₁.val j = w₁.val ⟨j, Finset.mem_insert_of_mem hjT⟩ at hv₁
        change x₂.val j = w₂.val ⟨j, Finset.mem_insert_of_mem hjT⟩ at hv₂
        rw [Pi.sub_apply, hv₁, hv₂, hval, sub_self]
      have hi0 : (x₁.val - x₂.val) i = 0 := hrep _ (C.sub_mem x₁.property x₂.property) hT
      ext ⟨j, hj⟩
      rcases Finset.mem_insert.mp hj with rfl | hjT
      · have hv₁ : x₁.val j = w₁.val ⟨j, hj⟩ := congrFun hx₁ ⟨j, hj⟩
        have hv₂ : x₂.val j = w₂.val ⟨j, hj⟩ := congrFun hx₂ ⟨j, hj⟩
        exact hv₁.symm.trans ((sub_eq_zero.mp hi0).trans hv₂)
      · exact congrFun (congrArg Subtype.val hw) ⟨j, hjT⟩
    · rintro ⟨u, x, rfl⟩
      exact ⟨⟨codeRestrictLinearMap C (insert i T) x, x, rfl⟩, rfl⟩
  exact (LinearEquiv.ofBijective res hbij).finrank_eq

private lemma exists_insert_projRank_eq_succ [DecidableEq ι] (C : LinearCode F ι)
    {S : Finset ι} (hS : projRank C S < Module.finrank F C) :
    ∃ i ∉ S, projRank C (insert i S) = projRank C S + 1 := by
  by_contra hnone
  push Not at hnone
  have hinj : Function.Injective (codeRestrictLinearMap C S) := by
    intro x y hxy
    ext i
    by_cases hiS : i ∈ S
    · exact congrFun hxy ⟨i, hiS⟩
    · have hle : projRank C (insert i S) ≤ projRank C S := by
        have h1 := projRank_insert_le C S i
        have h2 := hnone i hiS
        omega
      let res : LinearMap.range (codeRestrictLinearMap C (insert i S)) →ₗ[F]
          LinearMap.range (codeRestrictLinearMap C S) :=
        { toFun := fun w ↦ ⟨fun j ↦ w.val ⟨j.val, Finset.mem_insert_of_mem j.property⟩, by
            obtain ⟨z, hz⟩ := w.property
            exact ⟨z, funext fun j ↦ congrFun hz ⟨j.val, Finset.mem_insert_of_mem j.property⟩⟩⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hsurj : Function.Surjective res := by
        rintro ⟨u, z, rfl⟩
        exact ⟨⟨codeRestrictLinearMap C (insert i S) z, z, rfl⟩, rfl⟩
      have hrr := LinearMap.finrank_range_add_finrank_ker res
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrr
      have hker0 : Module.finrank F (LinearMap.ker res) = 0 := by
        unfold projRank at hle
        omega
      let d : LinearMap.range (codeRestrictLinearMap C (insert i S)) :=
        ⟨codeRestrictLinearMap C (insert i S) (x - y), x - y, rfl⟩
      have hd_ker : d ∈ LinearMap.ker res := by
        ext ⟨j, hj⟩
        have hval := congrFun hxy ⟨j, hj⟩
        dsimp [res, d, codeRestrictLinearMap] at hval ⊢
        exact sub_eq_zero.mpr hval
      rw [Submodule.finrank_eq_zero.mp hker0, Submodule.mem_bot] at hd_ker
      have hdi := congrFun (congrArg Subtype.val hd_ker) ⟨i, Finset.mem_insert_self i S⟩
      exact sub_eq_zero.mp hdi
  have heq : projRank C S = Module.finrank F C := LinearMap.finrank_range_of_inj hinj
  omega

private lemma nat_ceil_div_eq_pred_div_add_one {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    ⌈(k : ℚ) / (r : ℚ)⌉₊ = (k - 1) / r + 1 := by
  have hrQ : (0 : ℚ) < (r : ℚ) := by positivity
  refine le_antisymm ?_ ?_
  · rw [Nat.ceil_le, div_le_iff₀ hrQ]
    have hdiv : k - 1 < ((k - 1) / r + 1) * r := by
      rw [mul_comm]
      exact Nat.lt_mul_div_succ (k - 1) hr
    have hk_le : k ≤ ((k - 1) / r + 1) * r := by omega
    exact_mod_cast hk_le
  · rw [Nat.add_one_le_iff, Nat.lt_ceil, lt_div_iff₀ hrQ]
    have hle : (k - 1) / r * r ≤ k - 1 := by
      rw [mul_comm]
      exact Nat.mul_div_le (k - 1) r
    have hlt : (k - 1) / r * r < k := by omega
    exact_mod_cast hlt

private lemma int_ceil_eq_natCast_ceil {q : ℚ} (hq : 0 ≤ q) :
    (⌈q⌉ : ℤ) = (⌈q⌉₊ : ℤ) := by
  refine le_antisymm (Int.ceil_le.mpr (by exact_mod_cast Nat.le_ceil q)) ?_
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (Int.ceil_nonneg hq)
  rw [hm]
  have hle : ⌈q⌉₊ ≤ m := by
    rw [Nat.ceil_le]
    have hq_le : q ≤ (⌈q⌉ : ℚ) := Int.le_ceil q
    rwa [hm, Int.cast_natCast] at hq_le
  exact_mod_cast hle

/-- **Gopalan–Huang–Simitci–Yekhanin Singleton-Type Bound** (additive form): for any nonzero linear
code `C : LinearCode F ι` with locality `r ≥ 1`,
`d(C) + dim_F C + ⌈dim_F C / r⌉₊ ≤ |ι| + 2`. -/
theorem hammingMinDist_add_finrank_add_ceil_le [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} {r : ℕ} (hC : C ≠ ⊥) (hr : 1 ≤ r)
    (hloc : HasLocality (C : Set (ι → F)) r) :
    (C : Set (ι → F)).hammingMinDist + Module.finrank F C +
      ⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ ≤ Fintype.card ι + 2 := by
  classical
  set k := Module.finrank F C
  have hk_pos : 1 ≤ k := by
    have hpos : 0 < k := Module.finrank_pos_iff.mpr ( Submodule.nontrivial_iff_ne_bot.mpr hC )
    omega
  set t := (k - 1) / r
  have hloc0 := (LinearCode.hasLocality_iff_forall_eq_zero C r).mp hloc
  have hphase1 : ∀ m ≤ t, ∃ S : Finset ι, projRank C S ≤ m * r ∧ projRank C S + m ≤ S.card := by
    intro m hm
    induction m with
    | zero => exact ⟨∅, by simp [projRank_empty], by simp [projRank_empty]⟩
    | succ m ih =>
      obtain ⟨S, hS_rk, hS_card⟩ := ih (by omega)
      have hmr_lt : m * r < k := by
        have htr : t * r ≤ k - 1 := by
          rw [mul_comm]
          exact Nat.mul_div_le (k - 1) r
        have hstep : m * r + r ≤ t * r := by
          simpa [add_one_mul] using Nat.mul_le_mul_right r hm
        omega
      obtain ⟨i, hiS, hinsert⟩ := exists_insert_projRank_eq_succ C (hS_rk.trans_lt hmr_lt)
      obtain ⟨I, hiI, hIcard, hrep⟩ := hloc0 i
      let A := I \ S
      let S' := insert i (S ∪ A)
      have hiSA : i ∉ S ∪ A := by
        simp only [Finset.mem_union, A, Finset.mem_sdiff, not_or, not_and]
        exact ⟨hiS, fun h ↦ absurd h hiI⟩
      have hdisj : Disjoint S A := disjoint_sdiff_self_right
      have hcardS' : S'.card = S.card + 1 + A.card := by
        rw [Finset.card_insert_of_notMem hiSA, Finset.card_union_of_disjoint hdisj]
        omega
      have hA_le : A.card ≤ r := (Finset.card_le_card Finset.sdiff_subset).trans hIcard
      have hIS : I ⊆ S ∪ A := fun j hj ↦ by
        by_cases hjS : j ∈ S
        · exact Finset.mem_union_left _ hjS
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hj, hjS⟩)
      have hrkS' : projRank C S' = projRank C (S ∪ A) :=
        projRank_insert_eq_of_repair C hIS hrep
      have hrk_bound : projRank C S' ≤ projRank C S + A.card := by
        rw [hrkS']
        exact projRank_union_le_add_card C S A
      refine ⟨S', ?_, ?_⟩
      · calc
          projRank C S' ≤ projRank C S + A.card := hrk_bound
          _ ≤ m * r + r := Nat.add_le_add hS_rk hA_le
          _ = (m + 1) * r := by ring
      · omega
  obtain ⟨S₀, hS₀_rk, hS₀_card⟩ := hphase1 t le_rfl
  have htr : t * r ≤ k - 1 := by
    rw [mul_comm]
    exact Nat.mul_div_le (k - 1) r
  have hphase2 : ∀ d : ℕ, ∀ S : Finset ι, projRank C S + d = k - 1 → projRank C S + t ≤ S.card →
      ∃ U : Finset ι, projRank C U = k - 1 ∧ k - 1 + t ≤ U.card := by
    intro d
    induction d with
    | zero =>
      intro S hd hcard
      refine ⟨S, by omega, by omega⟩
    | succ d ih =>
      intro S hd hcard
      obtain ⟨j, hjS, hjrk⟩ := exists_insert_projRank_eq_succ C (show projRank C S < k by omega)
      have hcard' : (insert j S).card = S.card + 1 := Finset.card_insert_of_notMem hjS
      exact ih (insert j S) (by rw [hjrk]; omega) (by rw [hjrk, hcard']; omega)
  obtain ⟨U, hU_rk, hU_card⟩ :=
    hphase2 (k - 1 - projRank C S₀) S₀ (by have := hS₀_rk.trans htr; omega) hS₀_card
  have hrr := LinearMap.finrank_range_add_finrank_ker (codeRestrictLinearMap C U)
  change projRank C U + Module.finrank F (LinearMap.ker (codeRestrictLinearMap C U)) = k at hrr
  have hker_pos : 0 < Module.finrank F (LinearMap.ker (codeRestrictLinearMap C U)) := by omega
  have hker_ne : LinearMap.ker (codeRestrictLinearMap C U) ≠ ⊥ := fun h ↦ by
    rw [h, finrank_bot] at hker_pos
    omega
  obtain ⟨x, hx_ker, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hx0 : (x : ι → F) ≠ 0 := fun h ↦ hx_ne (Subtype.ext h)
  have hwt : hammingNorm (x : ι → F) ≤ Fintype.card ι - U.card := by
    change (Finset.univ.filter fun j ↦ (x : ι → F) j ≠ 0).card ≤ Fintype.card ι - U.card
    have hsub : (Finset.univ.filter fun j ↦ (x : ι → F) j ≠ 0) ⊆ Uᶜ := by
      intro j hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_compl]
      intro hjU
      exact hj.2 (congrFun hx_ker ⟨j, hjU⟩)
    calc
      (Finset.univ.filter fun j ↦ (x : ι → F) j ≠ 0).card ≤ Uᶜ.card := Finset.card_le_card hsub
      _ = Fintype.card ι - U.card := Finset.card_compl U
  have hU_lt : U.card < Fintype.card ι := by
    by_contra hge
    have heq : U = Finset.univ := Finset.eq_univ_of_card U (le_antisymm (Finset.card_le_univ U)
      (Nat.not_lt.mp hge))
    apply hx0
    ext j
    exact congrFun hx_ker ⟨j, heq ▸ Finset.mem_univ j⟩
  have hd_le : (C : Set (ι → F)).hammingMinDist ≤ hammingNorm (x : ι → F) :=
    Set.hammingMinDist_le_hammingNorm C.zero_mem x.property hx0
  rw [nat_ceil_div_eq_pred_div_add_one hk_pos hr]
  omega

/-- Redundancy lower bound `dim_F C + ⌈dim_F C / r⌉₊ ≤ |ι| + 1` for any nonzero linear code with
locality `r ≥ 1`. -/
theorem finrank_add_ceil_le_card_add_one [Fintype ι] {C : LinearCode F ι} {r : ℕ}
    (hC : C ≠ ⊥) (hr : 1 ≤ r) (hloc : HasLocality (C : Set (ι → F)) r) :
    Module.finrank F C + ⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ ≤ Fintype.card ι + 1 := by
  classical
  obtain ⟨x, hxC, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  have hd_pos : 1 ≤ (C : Set (ι → F)).hammingMinDist :=
    (Set.le_hammingMinDist_iff ⟨0, C.zero_mem, x, hxC, hx0.symm⟩).mpr
      fun _ _ _ _ hab ↦ Nat.pos_of_ne_zero (hammingDist_ne_zero.mpr hab)
  have hmain := hammingMinDist_add_finrank_add_ceil_le hC hr hloc
  omega

/-- **Singleton-Type Bound** (`ℕ` form): for any nonzero linear code `C` with locality `r ≥ 1`,
`d(C) ≤ |ι| + 2 - dim_F C - ⌈dim_F C / r⌉₊`. -/
theorem hammingMinDist_le_singletonLRCBound [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} {r : ℕ} (hC : C ≠ ⊥) (hr : 1 ≤ r)
    (hloc : HasLocality (C : Set (ι → F)) r) :
    (C : Set (ι → F)).hammingMinDist ≤
      Fintype.card ι + 2 - Module.finrank F C - ⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ := by
  have hmain := hammingMinDist_add_finrank_add_ceil_le hC hr hloc
  omega

/-- **Singleton-Type Bound** (`ℤ` form, matching `d(C) ≤ n - k - ⌈k / r⌉ + 2`): holds for every
linear code `C : LinearCode F ι` with locality `r ≥ 1` (including `C = ⊥`). -/
theorem hammingMinDist_le_singletonLRCBound_int [DecidableEq F] [Fintype ι]
    (C : LinearCode F ι) {r : ℕ} (hr : 1 ≤ r) (hloc : HasLocality (C : Set (ι → F)) r) :
    ((C : Set (ι → F)).hammingMinDist : ℤ) ≤
      (Fintype.card ι : ℤ) - Module.finrank F C -
        ⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉ + 2 := by
  by_cases hC : C = ⊥
  · subst hC
    have hd0 : ((⊥ : LinearCode F ι) : Set (ι → F)).hammingMinDist = 0 :=
      Set.hammingMinDist_eq_zero_of_subsingleton fun a ha b hb ↦ by
        rw [SetLike.mem_coe, Submodule.mem_bot] at ha hb
        exact ha.trans hb.symm
    rw [hd0, finrank_bot]
    norm_num
    omega
  · have hmain := hammingMinDist_add_finrank_add_ceil_le hC hr hloc
    have hceil : ⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉ =
        (⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ : ℤ) :=
      int_ceil_eq_natCast_ceil (by positivity)
    rw [hceil]
    omega

/-! ### Optimal locally repairable codes and parameter identities -/

/-- A linear code `C : LinearCode F ι` is an **optimal locally repairable code** with locality `r`
if `C ≠ ⊥`, `1 ≤ r`, `C` has locality `r`, and `C` achieves equality in the Singleton-type bound:
`dim_F C + d(C) + ⌈dim_F C / r⌉₊ = |ι| + 2`. -/
@[expose]
def IsOptimalLRC [DecidableEq F] [Fintype ι] (C : LinearCode F ι) (r : ℕ) : Prop :=
  C ≠ ⊥ ∧ 1 ≤ r ∧ HasLocality (C : Set (ι → F)) r ∧
    Module.finrank F C + (C : Set (ι → F)).hammingMinDist +
      ⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ = Fintype.card ι + 2

/-- Defining conjunction for `IsOptimalLRC`. -/
theorem isOptimalLRC_def [DecidableEq F] [Fintype ι] (C : LinearCode F ι) (r : ℕ) :
    IsOptimalLRC C r ↔ C ≠ ⊥ ∧ 1 ≤ r ∧ HasLocality (C : Set (ι → F)) r ∧
      Module.finrank F C + (C : Set (ι → F)).hammingMinDist +
        ⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ = Fintype.card ι + 2 := Iff.rfl

/-- Characterization of `IsOptimalLRC` via the `ℤ` Singleton-type equality
`d(C) = n - k - ⌈k / r⌉ + 2`. -/
theorem isOptimalLRC_iff_int_eq [DecidableEq F] [Fintype ι] {C : LinearCode F ι} {r : ℕ} :
    IsOptimalLRC C r ↔ C ≠ ⊥ ∧ 1 ≤ r ∧ HasLocality (C : Set (ι → F)) r ∧
      ((C : Set (ι → F)).hammingMinDist : ℤ) =
        (Fintype.card ι : ℤ) - Module.finrank F C -
          ⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉ + 2 := by
  have hceil : ⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉ =
      (⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ : ℤ) :=
    int_ceil_eq_natCast_ceil (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  rw [isOptimalLRC_def, hceil]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  omega

/-- Every optimal locally repairable code is nonzero. -/
theorem IsOptimalLRC.ne_bot [DecidableEq F] [Fintype ι] {C : LinearCode F ι} {r : ℕ}
    (h : IsOptimalLRC C r) : C ≠ ⊥ := h.1

/-- Every optimal locally repairable code has positive locality parameter `1 ≤ r`. -/
theorem IsOptimalLRC.one_le_locality [DecidableEq F] [Fintype ι] {C : LinearCode F ι} {r : ℕ}
    (h : IsOptimalLRC C r) : 1 ≤ r := h.2.1

/-- Every optimal locally repairable code has locality `r`. -/
theorem IsOptimalLRC.hasLocality [DecidableEq F] [Fintype ι] {C : LinearCode F ι} {r : ℕ}
    (h : IsOptimalLRC C r) : HasLocality (C : Set (ι → F)) r := h.2.2.1

/-- The zero code is never an optimal locally repairable code. -/
@[simp]
theorem not_isOptimalLRC_bot [DecidableEq F] [Fintype ι] (r : ℕ) :
    ¬ IsOptimalLRC (⊥ : LinearCode F ι) r :=
  fun h ↦ h.1 rfl

/-- Monomial equivalence preserves `IsOptimalLRC`. -/
theorem IsMonomialEquivalent.isOptimalLRC_iff {κ : Type*} [DecidableEq F] [Fintype ι] [Fintype κ]
    {C : LinearCode F ι} {D : LinearCode F κ} (h : IsMonomialEquivalent C D) (r : ℕ) :
    IsOptimalLRC C r ↔ IsOptimalLRC D r := by
  have hcard : Fintype.card ι = Fintype.card κ := by
    obtain ⟨_, e, _⟩ := isMonomialEquivalent_iff.mp h
    exact Fintype.card_congr e
  have hbot : C ≠ ⊥ ↔ D ≠ ⊥ := by
    obtain ⟨u, e, rfl⟩ := isMonomialEquivalent_iff.mp h
    simp [Submodule.map_eq_bot_iff]
  rw [isOptimalLRC_def, isOptimalLRC_def, hbot, h.hasLocality_iff, h.finrank_eq,
    h.hammingMinDist_eq, hcard]

/-- Permutation equivalence preserves `IsOptimalLRC`. -/
theorem IsPermutationEquivalent.isOptimalLRC_iff {κ : Type*} [DecidableEq F] [Fintype ι]
    [Fintype κ] {C : LinearCode F ι} {D : LinearCode F κ}
    (h : IsPermutationEquivalent C D) (r : ℕ) :
    IsOptimalLRC C r ↔ IsOptimalLRC D r :=
  h.isMonomialEquivalent.isOptimalLRC_iff r

/-- For `r ≥ 2`, `n ≥ 1`, and `(r + 1) ∣ n`, setting `k = n - (1 + n / (r + 1))` yields `1 ≤ k` and
`k + 3 + ⌈k / r⌉₊ = n + 2` (equivalently `n - k - ⌈k / r⌉ + 2 = 3`). -/
theorem singletonLRCBound_dist_three_eq {n r : ℕ} (hn : 1 ≤ n) (hr : 2 ≤ r)
    (hdvd : r + 1 ∣ n) :
    let k := n - (1 + n / (r + 1))
    1 ≤ k ∧ k + 3 + ⌈(k : ℚ) / (r : ℚ)⌉₊ = n + 2 := by
  obtain ⟨m, rfl⟩ := hdvd
  have hm_pos : 1 ≤ m := by
    rcases m with _ | m
    · simp at hn
    · omega
  have hdiv : (r + 1) * m / (r + 1) = m := Nat.mul_div_right m (by omega)
  dsimp only
  rw [hdiv]
  have hk_eq : (r + 1) * m - (1 + m) = m * r - 1 := by
    have h1 : (r + 1) * m = m * r + m := by ring
    omega
  rw [hk_eq]
  have hmr : 2 ≤ m * r := by nlinarith
  have hk_pos : 1 ≤ m * r - 1 := by omega
  refine ⟨hk_pos, ?_⟩
  rw [nat_ceil_div_eq_pred_div_add_one hk_pos (by omega)]
  have hpred : m * r - 1 - 1 = (m - 1) * r + (r - 2) := by
    have h2 : (m - 1) * r + r = m * r := by
      calc (m - 1) * r + r = (m - 1 + 1) * r := by ring
      _ = m * r := by rw [Nat.sub_add_cancel hm_pos]
    omega
  have hq : (m * r - 1 - 1) / r = m - 1 := by
    rw [hpred, mul_comm (m - 1) r, Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt (by omega : r - 2 < r)]
    omega
  rw [hq]
  have h3 : (r + 1) * m = m * r + m := by ring
  omega

/-- For `r ≥ 3`, `n ≥ 1`, and `(r + 1) ∣ n`, setting `k = n - (2 + n / (r + 1))` yields `1 ≤ k` and
`k + 4 + ⌈k / r⌉₊ = n + 2` (equivalently `n - k - ⌈k / r⌉ + 2 = 4`). -/
theorem singletonLRCBound_dist_four_eq {n r : ℕ} (hn : 1 ≤ n) (hr : 3 ≤ r)
    (hdvd : r + 1 ∣ n) :
    let k := n - (2 + n / (r + 1))
    1 ≤ k ∧ k + 4 + ⌈(k : ℚ) / (r : ℚ)⌉₊ = n + 2 := by
  obtain ⟨m, rfl⟩ := hdvd
  have hm_pos : 1 ≤ m := by
    rcases m with _ | m
    · simp at hn
    · omega
  have hdiv : (r + 1) * m / (r + 1) = m := Nat.mul_div_right m (by omega)
  dsimp only
  rw [hdiv]
  have hk_eq : (r + 1) * m - (2 + m) = m * r - 2 := by
    have h1 : (r + 1) * m = m * r + m := by ring
    omega
  rw [hk_eq]
  have hmr : 3 ≤ m * r := by nlinarith
  have hk_pos : 1 ≤ m * r - 2 := by omega
  refine ⟨hk_pos, ?_⟩
  rw [nat_ceil_div_eq_pred_div_add_one hk_pos (by omega)]
  have hpred : m * r - 2 - 1 = (m - 1) * r + (r - 3) := by
    have h2 : (m - 1) * r + r = m * r := by
      calc (m - 1) * r + r = (m - 1 + 1) * r := by ring
      _ = m * r := by rw [Nat.sub_add_cancel hm_pos]
    omega
  have hq : (m * r - 2 - 1) / r = m - 1 := by
    rw [hpred, mul_comm (m - 1) r, Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt (by omega : r - 3 < r)]
    omega
  rw [hq]
  have h3 : (r + 1) * m = m * r + m := by ring
  omega

end SingletonTypeBound

/-! ### Non-vacuity and non-tautology witnesses on `[Nontrivial]` carriers -/

section Witnesses

/-- Positive witness: for any field `F` and `r ≥ 1`, the repetition code of length `r + 1` is an
optimal locally repairable code with locality `r`. -/
theorem isOptimalLRC_repetitionCode_succ (F : Type*) [Field F] [DecidableEq F] {r : ℕ}
    (hr : 1 ≤ r) :
    IsOptimalLRC (repetitionCode F (Fin (r + 1))) r := by
  have hm : ∃ m : ℕ, r + 1 = m + 2 := ⟨r - 1, by omega⟩
  obtain ⟨m, hmEq⟩ := hm
  have hloc : HasLocality (repetitionCode F (Fin (r + 1)) : Set (Fin (r + 1) → F)) r := by
    rw [hmEq]
    exact (hasLocality_repetitionCode_fin_succ_succ F m).mono (by omega)
  have hfinrank : Module.finrank F (repetitionCode F (Fin (r + 1))) = 1 := by
    have hinj : Function.Injective (fun a : F ↦ Function.const (Fin (r + 1)) a) :=
      Function.const_injective
    let f : F →ₗ[F] repetitionCode F (Fin (r + 1)) :=
      { toFun := fun a ↦ ⟨Function.const (Fin (r + 1)) a,
          (mem_repetitionCode F (Fin (r + 1))).mpr ⟨a, rfl⟩⟩
        map_add' := fun _ _ ↦ Subtype.ext rfl
        map_smul' := fun _ _ ↦ Subtype.ext rfl }
    let e : F ≃ₗ[F] repetitionCode F (Fin (r + 1)) :=
      LinearEquiv.ofBijective f
        ⟨fun a b hab ↦ hinj (congrArg Subtype.val hab), fun ⟨v, hv⟩ ↦ by
          obtain ⟨a, rfl⟩ := (mem_repetitionCode F (Fin (r + 1))).mp hv
          exact ⟨a, rfl⟩⟩
    simpa using e.symm.finrank_eq
  have hne_bot : repetitionCode F (Fin (r + 1)) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hfinrank
    omega
  have hceil : ⌈(1 : ℚ) / (r : ℚ)⌉₊ = 1 := by
    simpa using nat_ceil_div_eq_pred_div_add_one le_rfl hr
  refine ⟨hne_bot, hr, hloc, ?_⟩
  rw [hfinrank, hammingMinDist_repetitionCode, Fintype.card_fin, Nat.cast_one, hceil]
  omega

/-- Matched positive witness on `LinearCode F (Fin 4)` at locality `1`: `repetitionCode F (Fin 4)`
is nonzero, has locality `1`, and attains the Singleton-type bound (`4 + 1 + ⌈1 / 1⌉ = 6`). -/
theorem exists_ne_bot_hasLocality_and_isOptimalLRC (F : Type*) [Field F] [DecidableEq F] :
    ∃ C : LinearCode F (Fin 4),
      C ≠ ⊥ ∧ HasLocality (C : Set (Fin 4 → F)) 1 ∧ IsOptimalLRC C 1 := by
  let C : LinearCode F (Fin 4) := repetitionCode F (Fin 4)
  have hloc : HasLocality (C : Set (Fin 4 → F)) 1 := hasLocality_repetitionCode_fin_succ_succ F 2
  have hfinrank : Module.finrank F C = 1 := by
    let f : F →ₗ[F] C :=
      { toFun := fun a ↦ ⟨Function.const (Fin 4) a, (mem_repetitionCode F (Fin 4)).mpr ⟨a, rfl⟩⟩
        map_add' := fun _ _ ↦ Subtype.ext rfl
        map_smul' := fun _ _ ↦ Subtype.ext rfl }
    have hbij : Function.Bijective f :=
      ⟨fun a b h ↦ Function.const_injective (congrArg Subtype.val h),
       fun ⟨c, hc⟩ ↦ let ⟨a, ha⟩ := (mem_repetitionCode F (Fin 4)).mp hc; ⟨a, Subtype.ext ha⟩⟩
    simpa using (LinearEquiv.ofBijective f hbij).finrank_eq.symm
  have hne : C ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hfinrank; omega
  have hd : (C : Set (Fin 4 → F)).hammingMinDist = 4 := by
    simp [C]
  refine ⟨C, hne, hloc, hne, le_rfl, hloc, ?_⟩
  rw [hfinrank, hd, Fintype.card_fin]
  norm_num

/-- Matched negative witness on `LinearCode F (Fin 4)` at locality `1`:
`Submodule.span F {![1, 1, 0, 0]}` is nonzero and has locality `1`, yet has minimum distance `2`
and does not attain the Singleton-type bound (`2 + 1 + ⌈1 / 1⌉ = 4 < 6`). -/
theorem exists_ne_bot_hasLocality_and_not_isOptimalLRC (F : Type*) [Field F] [DecidableEq F] :
    ∃ C : LinearCode F (Fin 4),
      C ≠ ⊥ ∧ HasLocality (C : Set (Fin 4 → F)) 1 ∧ ¬ IsOptimalLRC C 1 := by
  let v : Fin 4 → F := ![1, 1, 0, 0]
  let C : LinearCode F (Fin 4) := Submodule.span F {v}
  have hv0 : v ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have hne : C ≠ ⊥ := by
    rw [Submodule.ne_bot_iff]
    exact ⟨v, Submodule.subset_span (Set.mem_singleton v), hv0⟩
  have hloc : HasLocality (C : Set (Fin 4 → F)) 1 := by
    rw [LinearCode.hasLocality_iff_forall_eq_zero]
    intro i
    fin_cases i
    · refine ⟨{1}, Finset.notMem_singleton.mpr Fin.zero_ne_one, by simp, fun x hx hx0 ↦ ?_⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
      have h1 := hx0 1 (Finset.mem_singleton_self 1)
      simpa [v] using h1
    · refine ⟨{0}, by decide, by simp, fun x hx hx0 ↦ ?_⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
      have h0 := hx0 0 (Finset.mem_singleton_self 0)
      simpa [v] using h0
    · refine ⟨{0}, by decide, by simp, fun x hx _ ↦ ?_⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
      simp [v]
    · refine ⟨{0}, by decide, by simp, fun x hx _ ↦ ?_⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
      simp [v]
  refine ⟨C, hne, hloc, fun hopt ↦ ?_⟩
  have hdim : Module.finrank F C = 1 := finrank_span_singleton hv0
  have hd_le : (C : Set (Fin 4 → F)).hammingMinDist ≤ hammingNorm v :=
    Set.hammingMinDist_le_hammingNorm C.zero_mem (Submodule.subset_span (Set.mem_singleton v)) hv0
  have hwt : hammingNorm v ≤ 2 := by
    have hsub : (Finset.univ.filter fun j : Fin 4 ↦ v j ≠ 0) ⊆ {0, 1} := by
      intro j hj
      rw [Finset.mem_filter] at hj
      fin_cases j <;> simp_all [v]
    exact (Finset.card_le_card hsub).trans (by decide)
  have hsum := hopt.2.2.2
  rw [hdim, Fintype.card_fin] at hsum
  norm_num at hsum
  omega

end Witnesses

end TauCeti
