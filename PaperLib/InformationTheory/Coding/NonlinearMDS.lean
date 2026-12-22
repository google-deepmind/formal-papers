module

public import PaperLib.InformationTheory.Coding.PrescribedDistance
public import PaperLib.InformationTheory.Coding.SingletonBound
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

import TauCeti.InformationTheory.Hamming

/-!
# Nonlinear MDS Codes, Weight Distribution, and Partition Weight Enumerator

This module develops the combinatorial theory of nonlinear Maximum Distance Separable (MDS) codes
over arbitrary finite alphabets `α` and finite coordinate sets `ι`:

1. **Nonlinear MDS codes (`InformationTheory.IsNonlinearMDSCode`) and maximum length
   `InformationTheory.maxMDSLength`**:
   A finite code `C : Finset (ι → α)` is an `(n, q^k, n - k + 1)` nonlinear MDS code if
   `C.card = (Fintype.card α)^k` and `(C : Set (ι → α)).hammingMinDist = Fintype.card ι - k + 1`.
   We prove basic parameter bounds (`2 ≤ q`, `1 ≤ k ≤ n`), invariance under Hamming isometries,
   zero-word normalization, equivalence with `TauCeti.IsMDS` for finite linear codes, bijectivity
   of restriction onto every `k`-element subset of coordinates, coordinate puncturing invariance,
   and the well-known upper bound `maxMDSLength q k ≤ q + k - 1` for all `q` and `2 ≤ k`.
2. **Exact codeword support counts and MDS weight distribution**:
   For any nonlinear MDS code containing `0`, we compute `|{c ∈ C : supp(c) ⊆ S}|` for every
   `S : Finset ι`, deduce by Möbius inclusion-exclusion that `|{c ∈ C : supp(c) = S}|` depends only
   on `|S|`, and derive the Tolhuizen–MacWilliams–Sloane MDS weight distribution formula `E(w)` for
   `w ≥ d`, together with the closed form `E(d) = (q - 1) * n.choose d` in terms of
   `Set.weightDistribution`.
3. **Partition Weight Enumerator (El-Khamy–McEliece)**:
   For any partition `N : Fin p → Finset ι` of the coordinate set and any weight profile
   `w : Fin p → ℕ`, we establish the partition weight enumerator formula
   `A^N(w) * n.choose (∑ i, w i) = E(∑ i, w i) * ∏ i, (N i).card.choose (w i)` (and its rational
   form over `ℚ` when `∑ i, w i ≤ n`, as well as the minimum-distance specialization
   `A^N(w) = (q - 1) * ∏ i, ...`).

## Main declarations

* `InformationTheory.IsNonlinearMDSCode`, `InformationTheory.isNonlinearMDSCode_def`,
  `InformationTheory.isNonlinearMDSCode_iff`, `InformationTheory.maxMDSLength`,
  `InformationTheory.maxMDSLength_def`.
* `TauCeti.LinearCode.isMDS_iff_isNonlinearMDSCode`,
  `InformationTheory.IsNonlinearMDSCode.bijective_restrict`,
  `InformationTheory.IsNonlinearMDSCode.puncture`,
  `InformationTheory.IsNonlinearMDSCode.length_le_add_sub_one`,
  `InformationTheory.maxMDSLength_le_add_sub_one`.
* `InformationTheory.supportFinset`, `InformationTheory.mdsExactSuppCount`,
  `InformationTheory.IsNonlinearMDSCode.int_card_filter_supportFinset_eq`,
  `InformationTheory.IsNonlinearMDSCode.int_weightDistribution_eq`,
  `InformationTheory.IsNonlinearMDSCode.weightDistribution_minDist`.
* `InformationTheory.IsCoordPartition`, `InformationTheory.partitionWeightCount`,
  `InformationTheory.IsNonlinearMDSCode.partitionWeightCount_mul_choose_eq`,
  `InformationTheory.IsNonlinearMDSCode.rat_partitionWeightCount_eq`,
  `InformationTheory.IsNonlinearMDSCode.partitionWeightCount_minDist`.
* `InformationTheory.isNonlinearMDSCode_singleParityCheckCode_fin_three`,
  `InformationTheory.not_isNonlinearMDSCode_singleton_fin_two`.

## References

* Jiansheng Yang, Yunying Zhang, *On the Upper Bounds of MDS Codes*, arXiv:0904.4094 (2009)
  (source licensed under CC BY 3.0).
-/

public section

open Finset Function

namespace InformationTheory

open TauCeti

/-! ### Nonlinear MDS codes and basic properties -/

section NonlinearMDSDefs

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]

/-- A finite code `C : Finset (ι → α)` is a nonlinear `(n, q^k, n - k + 1)` Maximum Distance
Separable (MDS) code with parameter `k` if `C.card = Fintype.card α ^ k` and its minimum Hamming
distance equals `Fintype.card ι - k + 1`. -/
def IsNonlinearMDSCode (C : Finset (ι → α)) (k : ℕ) : Prop :=
  C.card = Fintype.card α ^ k ∧
    (C : Set (ι → α)).hammingMinDist = Fintype.card ι - k + 1

/-- Definitional expansion of `InformationTheory.IsNonlinearMDSCode`. -/
theorem isNonlinearMDSCode_def (C : Finset (ι → α)) (k : ℕ) :
    IsNonlinearMDSCode C k =
      (C.card = Fintype.card α ^ k ∧
        (C : Set (ι → α)).hammingMinDist = Fintype.card ι - k + 1) :=
  (rfl)

/-- Equivalence characterization of `InformationTheory.IsNonlinearMDSCode`. -/
@[simp, grind =]
theorem isNonlinearMDSCode_iff {C : Finset (ι → α)} {k : ℕ} :
    IsNonlinearMDSCode C k ↔
      C.card = Fintype.card α ^ k ∧
        (C : Set (ι → α)).hammingMinDist = Fintype.card ι - k + 1 :=
  Iff.rfl

/-- Cardinality of a nonlinear MDS code. -/
theorem IsNonlinearMDSCode.card_eq {C : Finset (ι → α)} {k : ℕ}
    (hC : IsNonlinearMDSCode C k) : C.card = Fintype.card α ^ k :=
  hC.1

/-- Minimum Hamming distance of a nonlinear MDS code. -/
theorem IsNonlinearMDSCode.hammingMinDist_eq {C : Finset (ι → α)} {k : ℕ}
    (hC : IsNonlinearMDSCode C k) :
    (C : Set (ι → α)).hammingMinDist = Fintype.card ι - k + 1 :=
  hC.2

/-- Every nonlinear MDS code contains at least two distinct codewords. -/
theorem IsNonlinearMDSCode.nontrivial {C : Finset (ι → α)} {k : ℕ}
    (hC : IsNonlinearMDSCode C k) : (C : Set (ι → α)).Nontrivial := by
  rw [← Set.hammingMinDist_pos_iff, hC.hammingMinDist_eq]
  omega

/-- Every nonlinear MDS code has at least two elements in its cardinality. -/
theorem IsNonlinearMDSCode.two_le_card {C : Finset (ι → α)} {k : ℕ}
    (hC : IsNonlinearMDSCode C k) : 2 ≤ C.card := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hC.nontrivial
  have hsub : ({x, y} : Finset (ι → α)) ⊆ C := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  simpa [Finset.card_pair hxy] using Finset.card_le_card hsub

/-- A nonlinear MDS code requires an alphabet of size at least `2`. -/
theorem IsNonlinearMDSCode.two_le_card_alphabet {C : Finset (ι → α)} {k : ℕ}
    (hC : IsNonlinearMDSCode C k) : 2 ≤ Fintype.card α := by
  have h2 := hC.two_le_card
  rw [hC.card_eq] at h2
  by_contra hlt
  push Not at hlt
  have hpow : Fintype.card α ^ k ≤ 1 := by
    rcases eq_or_lt_of_le (Nat.zero_le (Fintype.card α)) with hq0 | hq1
    · rw [← hq0]
      cases k <;> simp
    · have hqeq : Fintype.card α = 1 := by omega
      simp [hqeq]
  omega

/-- A nonlinear MDS code has parameter `k ≥ 1`. -/
theorem IsNonlinearMDSCode.one_le_dim {C : Finset (ι → α)} {k : ℕ}
    (hC : IsNonlinearMDSCode C k) : 1 ≤ k := by
  have h2 := hC.two_le_card
  rw [hC.card_eq] at h2
  by_contra hlt
  have hk0 : k = 0 := by omega
  simp [hk0] at h2

/-- A nonlinear MDS code has parameter `k ≤ Fintype.card ι`. -/
theorem IsNonlinearMDSCode.dim_le_length {C : Finset (ι → α)} {k : ℕ}
    (hC : IsNonlinearMDSCode C k) : k ≤ Fintype.card ι := by
  classical
  have hq : 2 ≤ Fintype.card α := hC.two_le_card_alphabet
  have hle : C.card ≤ Fintype.card (ι → α) := by
    simpa only [Finset.card_univ] using Finset.card_le_univ C
  rw [hC.card_eq, Fintype.card_fun] at hle
  by_contra hlt
  push Not at hlt
  have hlt_pow : Fintype.card α ^ Fintype.card ι < Fintype.card α ^ k :=
    Nat.pow_lt_pow_right (by omega) hlt
  omega

/-- The minimum distance of a nonlinear MDS code is positive. -/
theorem IsNonlinearMDSCode.one_le_hammingMinDist {C : Finset (ι → α)} {k : ℕ}
    (hC : IsNonlinearMDSCode C k) : 1 ≤ (C : Set (ι → α)).hammingMinDist := by
  rw [hC.hammingMinDist_eq]
  omega

/-- Every nonlinear MDS code is nonempty. -/
theorem IsNonlinearMDSCode.nonempty {C : Finset (ι → α)} {k : ℕ}
    (hC : IsNonlinearMDSCode C k) : C.Nonempty := by
  obtain ⟨x, hx, _⟩ := hC.nontrivial
  exact ⟨x, hx⟩

/-- Hamming isometries preserve `IsNonlinearMDSCode`. -/
theorem IsNonlinearMDSCode.image_hammingIsometry {κ β : Type*}
    [Fintype κ] [Fintype β] [DecidableEq β]
    {C : Finset (ι → α)} {k : ℕ} (hC : IsNonlinearMDSCode C k)
    (e : κ ≃ ι) (σ : κ → α ≃ β) :
    IsNonlinearMDSCode (C.image (hammingIsometry e σ)) k := by
  have hcard_coord : Fintype.card κ = Fintype.card ι := Fintype.card_congr e
  have hne_ι : Nonempty ι :=
    Fintype.card_pos_iff.mp (by have := hC.one_le_dim; have := hC.dim_le_length; omega)
  have hne_κ : Nonempty κ := ⟨e.symm (Classical.arbitrary ι)⟩
  have hcard_alph : Fintype.card β = Fintype.card α :=
    Fintype.card_congr (σ (Classical.arbitrary κ)).symm
  refine ⟨?_, ?_⟩
  · rw [card_image_hammingIsometry, hC.card_eq, hcard_alph]
  · rw [Finset.coe_image, Set.hammingMinDist_image (hammingIsometry e σ)
      (fun x _ y _ _ ↦ hammingDist_hammingIsometry e σ x y), hC.hammingMinDist_eq, hcard_coord]

/-- Over an alphabet with `0`, every nonlinear MDS code is Hamming-isometric to one containing `0`.
-/
theorem IsNonlinearMDSCode.exists_zero_mem_equiv [Zero α] {C : Finset (ι → α)} {k : ℕ}
    (hC : IsNonlinearMDSCode C k) :
    ∃ C' : Finset (ι → α), IsNonlinearMDSCode C' k ∧ (0 : ι → α) ∈ C' := by
  obtain ⟨x₀, hx₀⟩ := hC.nonempty
  let Φ : (ι → α) ≃ (ι → α) :=
    hammingIsometry (Equiv.refl ι) (fun i ↦ Equiv.swap (x₀ i) 0)
  have hΦx₀ : Φ x₀ = 0 := by
    ext i
    simp [Φ]
  refine ⟨C.image Φ, hC.image_hammingIsometry _ _, ?_⟩
  exact hΦx₀ ▸ Finset.mem_image_of_mem Φ hx₀

/-- Transporting existence of a nonlinear MDS code between arbitrary finite types and
`Fin n → Fin q`. -/
theorem exists_isNonlinearMDSCode_iff_fin {n q k : ℕ}
    (hn : Fintype.card ι = n) (hq : Fintype.card α = q) :
    (∃ C : Finset (ι → α), IsNonlinearMDSCode C k) ↔
      (∃ C : Finset (Fin n → Fin q), IsNonlinearMDSCode C k) := by
  let e : Fin n ≃ ι := (Fintype.equivFinOfCardEq hn).symm
  let σ : α ≃ Fin q := Fintype.equivFinOfCardEq hq
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨C.image (hammingIsometry e (fun _ ↦ σ)), hC.image_hammingIsometry e (fun _ ↦ σ)⟩
  · rintro ⟨C, hC⟩
    exact ⟨C.image (hammingIsometry e.symm (fun _ ↦ σ.symm)),
      hC.image_hammingIsometry e.symm (fun _ ↦ σ.symm)⟩

end NonlinearMDSDefs

end InformationTheory

namespace TauCeti.LinearCode

open InformationTheory

/-- Over a finite field, a linear code `C` is MDS (`TauCeti.IsMDS`) if and only if its underlying
finset of codewords is a nonlinear MDS code of parameter `Module.finrank F C`. -/
theorem isMDS_iff_isNonlinearMDSCode {ι F : Type*} [Fintype ι] [Field F] [Fintype F]
    [DecidableEq F] (C : LinearCode F ι) :
    IsMDS C ↔ ∃ C' : Finset (ι → F), (C' : Set (ι → F)) = C ∧
      IsNonlinearMDSCode C' (Module.finrank F C) := by
  classical
  let Cfin : Finset (ι → F) := (Set.toFinite (C : Set (ι → F))).toFinset
  have hcoe : (Cfin : Set (ι → F)) = C := Set.Finite.coe_toFinset _
  have hcard : Cfin.card = Fintype.card F ^ Module.finrank F C := by
    have hnat : Nat.card C = Fintype.card F ^ Module.finrank F C := by
      rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card]
    have hncard : Cfin.card = Nat.card C := by
      rw [← Fintype.card_coe Cfin, ← Nat.card_eq_fintype_card]
      exact congrArg Nat.card (congrArg Set.Elem hcoe)
    exact hncard.trans hnat
  have hle : Module.finrank F C ≤ Fintype.card ι := by
    simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  constructor
  · intro hmds
    refine ⟨Cfin, hcoe, hcard, ?_⟩
    rw [hcoe, hmds.hammingMinDist_eq]
  · rintro ⟨C', hC'coe, hC'mds⟩
    have hbot : C ≠ ⊥ := by
      intro h0
      have hnt : (C : Set (ι → F)).Nontrivial := hC'coe ▸ hC'mds.nontrivial
      rw [h0, Submodule.bot_coe] at hnt
      exact Set.not_nontrivial_singleton hnt
    rw [isMDS_iff_of_ne_bot hbot]
    have hd := hC'mds.hammingMinDist_eq
    rw [hC'coe] at hd
    omega

end TauCeti.LinearCode

namespace InformationTheory

open TauCeti

/-! ### Coordinate projections, puncturing, and the classical MDS length bound -/

section ProjectionsAndBound

/-- Maximum length `M_q(k)` of a nonlinear `(n, q^k, n - k + 1)` MDS code over a `q`-ary
alphabet. -/
noncomputable def maxMDSLength (q k : ℕ) : ℕ :=
  sSup {n : ℕ | ∃ C : Finset (Fin n → Fin q), IsNonlinearMDSCode C k}

/-- Definitional expansion of `InformationTheory.maxMDSLength`. -/
theorem maxMDSLength_def (q k : ℕ) :
    maxMDSLength q k = sSup {n : ℕ | ∃ C : Finset (Fin n → Fin q), IsNonlinearMDSCode C k} :=
  (rfl)

section CodeProjections

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]

/-- **Coordinate-restriction bijectivity**: for an `(n, q^k, n - k + 1)` MDS code `C` and any
`k`-element coordinate subset `s`, restriction `c ↦ c|_s` is a bijection `C → (s → α)`. -/
theorem IsNonlinearMDSCode.bijective_restrict {C : Finset (ι → α)} {k : ℕ}
    (hC : IsNonlinearMDSCode C k) (s : Finset ι) (hs : s.card = k) :
    Function.Bijective (fun c : C ↦ fun i : s ↦ c.val i) := by
  classical
  have hle : k ≤ Fintype.card ι := hC.dim_le_length
  have hsc : (s : Set ι)ᶜ.ncard < (C : Set (ι → α)).hammingMinDist := by
    have hsum := Set.ncard_add_ncard_compl (s : Set ι)
    rw [Set.ncard_coe_finset, hs, Nat.card_eq_fintype_card] at hsum
    rw [hC.hammingMinDist_eq]
    omega
  have hinj := Set.injective_restrict_of_ncard_compl_lt_hammingMinDist hsc
  have hcard : Fintype.card C = Fintype.card (s → α) := by
    simp only [Fintype.card_coe, Fintype.card_fun, hC.card_eq, hs]
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩

/-- Number of codewords in an MDS code vanishing on a subset `t` of size at most `k`. -/
theorem IsNonlinearMDSCode.card_filter_vanish_on {C : Finset (ι → α)} {k : ℕ}
    (hC : IsNonlinearMDSCode C k) [Zero α] {t : Finset ι} (ht : t.card ≤ k) :
    (C.filter fun c ↦ ∀ i ∈ t, c i = 0).card = Fintype.card α ^ (k - t.card) := by
  classical
  obtain ⟨s, hts, hs_card⟩ := Finset.exists_superset_card_eq ht hC.dim_le_length
  have hbij := hC.bijective_restrict s hs_card
  let e : C ≃ (s → α) := Equiv.ofBijective _ hbij
  have hcard1 : (C.filter fun c ↦ ∀ i ∈ t, c i = 0).card =
      (Finset.univ.filter fun c : C ↦ ∀ i ∈ t, c.val i = 0).card := by
    refine Finset.card_bij (fun c hc ↦ ⟨c, (Finset.mem_filter.mp hc).1⟩) ?_ ?_ ?_
    · intro c hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩
    · intro _ _ _ _ h
      exact congrArg Subtype.val h
    · intro c hc
      exact ⟨c.val, Finset.mem_filter.mpr ⟨c.property, (Finset.mem_filter.mp hc).2⟩, rfl⟩
  have hcard2 : (Finset.univ.filter fun c : C ↦ ∀ i ∈ t, c.val i = 0).card =
      (Finset.univ.filter fun f : s → α ↦ ∀ i ∈ t, ∀ hi : i ∈ s, f ⟨i, hi⟩ = 0).card := by
    refine Finset.card_bij (fun c _ ↦ e c) ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      intro i hit _
      exact hc i hit
    · intro c₁ _ c₂ _ h
      exact e.injective h
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      refine ⟨e.symm f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hit ↦ ?_⟩,
        e.apply_symm_apply f⟩
      have heval : e (e.symm f) ⟨i, hts hit⟩ = f ⟨i, hts hit⟩ :=
        congrFun (e.apply_symm_apply f) ⟨i, hts hit⟩
      change (e.symm f).val i = f ⟨i, hts hit⟩ at heval
      exact heval.trans (hf i hit (hts hit))
  let t' : Finset s := s.attach.filter fun i ↦ i.val ∈ t
  have hcard_t' : t'.card = t.card := by
    refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
    · intro i hi
      exact (Finset.mem_filter.mp hi).2
    · intro i₁ _ i₂ _ h
      exact Subtype.ext h
    · intro i hit
      exact ⟨⟨i, hts hit⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hit⟩, rfl⟩
  let P : (s → α) → Prop := fun f ↦ ∀ i ∈ t, ∀ hi : i ∈ s, f ⟨i, hi⟩ = 0
  have hcard3 : (Finset.univ.filter P).card = Fintype.card ((t'ᶜ : Finset s) → α) := by
    let φ : {f : s → α // f ∈ Finset.univ.filter P} ≃ ((t'ᶜ : Finset s) → α) :=
      { toFun := fun f j ↦ f.val j.val
        invFun := fun g ↦ ⟨fun i ↦ if hi : i ∈ (t'ᶜ : Finset s) then g ⟨i, hi⟩ else 0, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
          intro i hit hi
          have hmem : (⟨i, hi⟩ : s) ∈ t' := Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hit⟩
          simp [Finset.mem_compl, hmem]⟩
        left_inv := fun f ↦ by
          ext i
          by_cases hi : i ∈ (t'ᶜ : Finset s)
          · simp [hi]
          · simp only [Finset.mem_compl, not_not, t', Finset.mem_filter,
              Finset.mem_attach, true_and] at hi
            have hf : P f.val := (Finset.mem_filter.mp f.property).2
            simp [Finset.mem_compl, hf i.val hi i.property]
        right_inv := fun g ↦ by
          ext j
          simp [j.property] }
    rw [← Fintype.card_coe]
    exact Fintype.card_congr φ
  have htot := hcard1.trans (hcard2.trans hcard3)
  rw [Fintype.card_fun, Fintype.card_coe, Finset.card_compl, Fintype.card_coe, hs_card,
    hcard_t'] at htot
  convert htot

/-- **Puncturing invariance of nonlinear MDS codes**: deleting one coordinate from an
`(n, q^k, n - k + 1)` MDS code with `k < n` yields an `(n - 1, q^k, (n - 1) - k + 1)` MDS code. -/
theorem IsNonlinearMDSCode.puncture [DecidableEq ι] {C : Finset (ι → α)} {k : ℕ}
    (hC : IsNonlinearMDSCode C k) (hlt : k < Fintype.card ι) (i₀ : ι) :
    IsNonlinearMDSCode
      (C.image fun c : ι → α ↦ fun i : {j : ι // j ≠ i₀} ↦ c i.val) k := by
  classical
  have hd : 2 ≤ (C : Set (ι → α)).hammingMinDist := by
    rw [hC.hammingMinDist_eq]
    omega
  let proj : (ι → α) → ({j : ι // j ≠ i₀} → α) := fun c i ↦ c i.val
  let C' : Finset ({j : ι // j ≠ i₀} → α) := C.image proj
  have hinj : Set.InjOn proj (C : Set (ι → α)) := by
    intro x hx y hy hxy
    by_contra hne
    have hdiff : {j : ι | x j ≠ y j} ⊆ {i₀} := by
      intro j hj
      rw [Set.mem_singleton_iff]
      by_contra hji₀
      exact hj (congrFun hxy ⟨j, hji₀⟩)
    have hdist : hammingDist x y ≤ 1 := by
      rw [hammingDist_eq_ncard_setOf_ne]
      exact (Set.ncard_le_ncard hdiff).trans (by simp)
    have hle := Set.hammingMinDist_le hx hy hne
    omega
  have hcard_img : C'.card = Fintype.card α ^ k := by
    rw [Finset.card_image_of_injOn hinj, hC.card_eq]
  have hcard_coord : Fintype.card {j : ι // j ≠ i₀} = Fintype.card ι - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hnt_img : (C' : Set ({j : ι // j ≠ i₀} → α)).Nontrivial := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hC.nontrivial
    refine ⟨proj x, Finset.mem_coe.mpr (Finset.mem_image_of_mem proj hx),
      proj y, Finset.mem_coe.mpr (Finset.mem_image_of_mem proj hy), fun h ↦ hxy (hinj hx hy h)⟩
  have hupper : (C' : Set ({j : ι // j ≠ i₀} → α)).hammingMinDist ≤
      Fintype.card {j : ι // j ≠ i₀} - k + 1 := by
    have hsb := Set.natCard_le_pow_card_sub_hammingMinDist_add_one hnt_img
    have hnatc : Nat.card (C' : Set ({j : ι // j ≠ i₀} → α)) = C'.card := by
      rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
    rw [hnatc, hcard_img] at hsb
    have hq := hC.two_le_card_alphabet
    have hk1 : 1 ≤ k := hC.one_le_dim
    have hkle : k ≤ Fintype.card {j : ι // j ≠ i₀} := by omega
    have hd_le : (C' : Set ({j : ι // j ≠ i₀} → α)).hammingMinDist ≤
        Fintype.card {j : ι // j ≠ i₀} := by
      obtain ⟨u, hu, v, hv, huv⟩ := hnt_img
      exact (Set.hammingMinDist_le hu hv huv).trans (hammingDist_le_card_fintype)
    by_contra hgt
    push Not at hgt
    have hlt_exp : Fintype.card {j : ι // j ≠ i₀} -
        (C' : Set ({j : ι // j ≠ i₀} → α)).hammingMinDist + 1 < k := by
      omega
    have hlt_pow := Nat.pow_lt_pow_right (by omega : 1 < Fintype.card α) hlt_exp
    omega
  have hlower : Fintype.card {j : ι // j ≠ i₀} - k + 1 ≤
      (C' : Set ({j : ι // j ≠ i₀} → α)).hammingMinDist := by
    rw [Set.le_hammingMinDist_iff hnt_img]
    rintro u hu v hv huv
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := fun h ↦ huv (congrArg proj h)
    have hsplit : hammingDist x y =
        hammingDist (proj x) (proj y) + if x i₀ = y i₀ then 0 else 1 := by
      simp only [hammingDist, proj]
      have h1 : (Finset.univ.filter fun j : ι ↦ x j ≠ y j) =
          (Finset.univ.filter fun j : ι ↦ x j ≠ y j ∧ j ≠ i₀) ∪
            (Finset.univ.filter fun j : ι ↦ x j ≠ y j ∧ ¬ (j ≠ i₀)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        tauto
      have hdisj : Disjoint (Finset.univ.filter fun j : ι ↦ x j ≠ y j ∧ j ≠ i₀)
          (Finset.univ.filter fun j : ι ↦ x j ≠ y j ∧ ¬ (j ≠ i₀)) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        exact (Finset.mem_filter.mp hj2).2.2 (Finset.mem_filter.mp hj1).2.2
      rw [h1, Finset.card_union_of_disjoint hdisj]
      have hA : (Finset.univ.filter fun j : ι ↦ x j ≠ y j ∧ j ≠ i₀).card =
          (Finset.univ.filter fun j : {j : ι // j ≠ i₀} ↦ x j.val ≠ y j.val).card := by
        refine Finset.card_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).2.2⟩) ?_ ?_ ?_
        · intro j hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩
        · intro _ _ _ _ h
          exact congrArg Subtype.val h
        · intro j hj
          exact ⟨j.val,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2, j.property⟩, rfl⟩
      have hB : (Finset.univ.filter fun j : ι ↦ x j ≠ y j ∧ ¬ (j ≠ i₀)).card =
          if x i₀ = y i₀ then 0 else 1 := by
        by_cases hi₀ : x i₀ = y i₀
        · simp only [hi₀, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j _ ⟨hneq, hnot⟩
          exact hneq (by rw [not_not.mp hnot, hi₀])
        · simp only [hi₀, ↓reduceIte, Finset.card_eq_one]
          refine ⟨i₀, ?_⟩
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, not_not]
          exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ hi₀, h⟩⟩
      rw [hA, hB]
    have hmin := Set.hammingMinDist_le hx hy hxy
    rw [hC.hammingMinDist_eq] at hmin
    rw [hcard_coord]
    split_ifs at hsplit <;> omega
  exact ⟨hcard_img, le_antisymm hupper hlower⟩

/-- **Existence of punctured MDS codes of any intermediate length**: if an `(n, q^k, n - k + 1)`
MDS code exists and `k ≤ n₀ ≤ n`, then an `(n₀, q^k, n₀ - k + 1)` MDS code exists. -/
theorem IsNonlinearMDSCode.exists_fin_of_le {n n₀ k : ℕ} (hk : k ≤ n₀) (hn₀ : n₀ ≤ n)
    (h : ∃ C : Finset (Fin n → α), IsNonlinearMDSCode C k) :
    ∃ C' : Finset (Fin n₀ → α), IsNonlinearMDSCode C' k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn₀
  induction m with
  | zero => simpa using h
  | succ m ih =>
    obtain ⟨C, hC⟩ := h
    have hlt : k < Fintype.card (Fin (n₀ + m + 1)) := by
      rw [Fintype.card_fin]
      omega
    have hP := hC.puncture hlt (0 : Fin (n₀ + m + 1))
    have hcard : Fintype.card {j : Fin (n₀ + m + 1) // j ≠ 0} = n₀ + m := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
      omega
    let e : Fin (n₀ + m) ≃ {j : Fin (n₀ + m + 1) // j ≠ 0} :=
      (Fintype.equivFinOfCardEq hcard).symm
    exact ih (by omega) ⟨_, hP.image_hammingIsometry e (fun _ ↦ Equiv.refl α)⟩

private lemma length_le_add_sub_one_card_eq [Zero α] {C₀ : Finset (ι → α)} {k : ℕ}
    (hC₀ : IsNonlinearMDSCode C₀ k) (hk : 2 ≤ k) {t : Finset ι} (ht_card : t.card = k - 2)
    {i₁ : ι} (hi₁_notin : i₁ ∉ t) (a₁ : α) (hlt : ¬ Fintype.card ι ≤ k) :
    (by classical exact (C₀.filter fun c ↦ (∀ i ∈ t, c i = 0) ∧ c i₁ = a₁).card) =
      Fintype.card α := by
  classical
  have hkn : k ≤ Fintype.card ι := hC₀.dim_le_length
  have hj₀_pos : 0 < (insert i₁ t)ᶜ.card := by
    rw [Finset.card_compl, Finset.card_insert_of_notMem hi₁_notin, ht_card]
    omega
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hj₀_pos
  have hj₀_not : j₀ ∉ insert i₁ t := Finset.mem_compl.mp hj₀
  let s₀ : Finset ι := insert j₀ (insert i₁ t)
  have hs₀_card : s₀.card = k := by
    rw [Finset.card_insert_of_notMem hj₀_not, Finset.card_insert_of_notMem hi₁_notin, ht_card]
    omega
  let e₀ : C₀ ≃ (s₀ → α) := Equiv.ofBijective _ (hC₀.bijective_restrict s₀ hs₀_card)
  have hi₁_s₀ : i₁ ∈ s₀ := Finset.mem_insert_of_mem (Finset.mem_insert_self i₁ t)
  have hj₀_s₀ : j₀ ∈ s₀ := Finset.mem_insert_self j₀ _
  have ht_s₀ : ∀ i ∈ t, i ∈ s₀ := fun i hi ↦
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hi)
  let S₁ : Finset (ι → α) := C₀.filter fun c ↦ (∀ i ∈ t, c i = 0) ∧ c i₁ = a₁
  let φ : S₁ ≃ α :=
    { toFun := fun c ↦ c.val j₀
      invFun := fun b ↦
        let f : s₀ → α := fun u ↦ if u.val = i₁ then a₁ else if u.val = j₀ then b else 0
        ⟨(e₀.symm f).val, Finset.mem_filter.mpr ⟨(e₀.symm f).property, by
          have hf := e₀.apply_symm_apply f
          refine ⟨fun i hi ↦ ?_, ?_⟩
          · have hev : (e₀.symm f).val i = f ⟨i, ht_s₀ i hi⟩ :=
              congrFun hf ⟨i, ht_s₀ i hi⟩
            have hne1 : i ≠ i₁ := fun h ↦ hi₁_notin (h ▸ hi)
            have hne2 : i ≠ j₀ := fun h ↦ hj₀_not (Finset.mem_insert_of_mem (h ▸ hi))
            simpa [f, hne1, hne2] using hev
          · have hev : (e₀.symm f).val i₁ = f ⟨i₁, hi₁_s₀⟩ :=
              congrFun hf ⟨i₁, hi₁_s₀⟩
            simpa [f] using hev⟩⟩
      left_inv := fun c ↦ by
        apply Subtype.ext
        have hc := (Finset.mem_filter.mp c.property).2
        have hmem : c.val ∈ C₀ := (Finset.mem_filter.mp c.property).1
        let f₀ : s₀ → α := fun v ↦ if v.val = i₁ then a₁ else if v.val = j₀ then c.val j₀ else 0
        change (e₀.symm f₀).val = c.val
        have heq : e₀.symm f₀ = ⟨c.val, hmem⟩ := e₀.injective (by
          ext ⟨u, hu⟩
          have hev : (e₀.symm f₀).val u = f₀ ⟨u, hu⟩ :=
            congrFun (e₀.apply_symm_apply f₀) ⟨u, hu⟩
          change (e₀.symm f₀).val u = c.val u
          rw [hev]
          rcases Finset.mem_insert.mp hu with huj₀ | hu'
          · have hne1 : j₀ ≠ i₁ := fun h ↦ hj₀_not (h ▸ Finset.mem_insert_self i₁ t)
            simp [f₀, huj₀, hne1]
          · rcases Finset.mem_insert.mp hu' with hui₁ | hut
            · simp [f₀, hui₁, hc.2]
            · have hne1 : u ≠ i₁ := fun h ↦ hi₁_notin (h ▸ hut)
              have hne2 : u ≠ j₀ := fun h ↦ hj₀_not (Finset.mem_insert_of_mem (h ▸ hut))
              simp [f₀, hne1, hne2, hc.1 u hut])
        exact congrArg Subtype.val heq
      right_inv := fun b ↦ by
        have hne : j₀ ≠ i₁ := fun h ↦ hj₀_not (h ▸ Finset.mem_insert_self i₁ t)
        let f : s₀ → α := fun u ↦ if u.val = i₁ then a₁ else if u.val = j₀ then b else 0
        have hf : (e₀.symm f).val j₀ = f ⟨j₀, hj₀_s₀⟩ :=
          congrFun (e₀.apply_symm_apply f) ⟨j₀, hj₀_s₀⟩
        simpa [f, hne] using hf }
  change S₁.card = Fintype.card α
  rw [← Fintype.card_coe]
  exact Fintype.card_congr φ

private lemma length_le_add_sub_one_of_zero [Zero α] {C : Finset (ι → α)} {k : ℕ}
    (hC : IsNonlinearMDSCode C k) (hk : 2 ≤ k) (hι : ¬ Fintype.card ι ≤ k) :
    Fintype.card ι ≤ Fintype.card α + k - 1 := by
  classical
  have hq : 2 ≤ Fintype.card α := hC.two_le_card_alphabet
  have hkn : k ≤ Fintype.card ι := hC.dim_le_length
  obtain ⟨C₀, hC₀, h0⟩ := hC.exists_zero_mem_equiv
  have ht_le : k - 2 ≤ Fintype.card ι := by omega
  obtain ⟨t, -, ht_card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) ht_le
  have htc_ge : 3 ≤ tᶜ.card := by
    rw [Finset.card_compl, ht_card]
    omega
  obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp (by omega : 0 < tᶜ.card)
  have hi₁_notin : i₁ ∉ t := Finset.mem_compl.mp hi₁
  obtain ⟨a₁, ha₁⟩ : ∃ a₁ : α, a₁ ≠ 0 := by
    obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card α)
    by_cases hu : u = 0
    · exact ⟨v, fun hv ↦ huv (hu.trans hv.symm)⟩
    · exact ⟨u, hu⟩
  let S₁ : Finset (ι → α) := C₀.filter fun c ↦ (∀ i ∈ t, c i = 0) ∧ c i₁ = a₁
  have hS₁_card : S₁.card = Fintype.card α := by
    convert length_le_add_sub_one_card_eq hC₀ hk ht_card hi₁_notin a₁ hι
  have hex_zero : ∀ j ∈ (insert i₁ t)ᶜ, ∃ c ∈ S₁, c j = 0 := by
    intro j hj
    have hj_not : j ∉ insert i₁ t := Finset.mem_compl.mp hj
    let s : Finset ι := insert j (insert i₁ t)
    have hs_card : s.card = k := by
      rw [Finset.card_insert_of_notMem hj_not, Finset.card_insert_of_notMem hi₁_notin, ht_card]
      omega
    let e : C₀ ≃ (s → α) := Equiv.ofBijective _ (hC₀.bijective_restrict s hs_card)
    let f : s → α := fun u ↦ if u.val = i₁ then a₁ else 0
    refine ⟨(e.symm f).val, Finset.mem_filter.mpr ⟨(e.symm f).property, ?_, ?_⟩, ?_⟩
    · intro i hi
      have his : i ∈ s := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hi)
      have hev : (e.symm f).val i = f ⟨i, his⟩ := congrFun (e.apply_symm_apply f) ⟨i, his⟩
      have hne1 : i ≠ i₁ := fun h ↦ hi₁_notin (h ▸ hi)
      simpa [f, hne1] using hev
    · have his : i₁ ∈ s := Finset.mem_insert_of_mem (Finset.mem_insert_self i₁ t)
      have hev : (e.symm f).val i₁ = f ⟨i₁, his⟩ := congrFun (e.apply_symm_apply f) ⟨i₁, his⟩
      simpa [f] using hev
    · have hjs : j ∈ s := Finset.mem_insert_self j _
      have hev : (e.symm f).val j = f ⟨j, hjs⟩ := congrFun (e.apply_symm_apply f) ⟨j, hjs⟩
      have hne : j ≠ i₁ := fun h ↦ hj_not (h ▸ Finset.mem_insert_self i₁ t)
      simpa [f, hne] using hev
  have huniq_zero : ∀ c ∈ S₁, ((insert i₁ t)ᶜ.filter fun j ↦ c j = 0).card ≤ 1 := by
    intro c hc
    by_contra hgt
    push Not at hgt
    obtain ⟨j₁, hj₁, j₂, hj₂, hjne⟩ := Finset.one_lt_card.mp hgt
    rw [Finset.mem_filter] at hj₁ hj₂
    have hc0 : c ≠ 0 := by
      intro h0c
      have hc_i₁ := (Finset.mem_filter.mp hc).2.2
      rw [h0c, Pi.zero_apply] at hc_i₁
      exact ha₁ hc_i₁.symm
    have hagree : insert j₁ (insert j₂ t) ⊆ Finset.univ.filter fun i : ι ↦ c i = 0 := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact hj₁.2
      · rcases Finset.mem_insert.mp hi' with rfl | hit
        · exact hj₂.2
        · exact (Finset.mem_filter.mp hc).2.1 i hit
    have hcard_agree : (insert j₁ (insert j₂ t)).card = k := by
      have hj₁_not : j₁ ∉ insert j₂ t := by
        intro h
        rcases Finset.mem_insert.mp h with rfl | h'
        · exact hjne rfl
        · exact Finset.mem_compl.mp hj₁.1 (Finset.mem_insert_of_mem h')
      have hj₂_not : j₂ ∉ t := fun h ↦ Finset.mem_compl.mp hj₂.1 (Finset.mem_insert_of_mem h)
      rw [Finset.card_insert_of_notMem hj₁_not, Finset.card_insert_of_notMem hj₂_not, ht_card]
      omega
    have hdist_le : hammingDist c 0 ≤ Fintype.card ι - k := by
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
        (fun i : ι ↦ c i = 0)
      rw [Finset.card_univ] at hpart
      have hle_eq : k ≤ (Finset.univ.filter fun i : ι ↦ c i = 0).card := by
        rw [← hcard_agree]
        exact Finset.card_le_card hagree
      have hhd : hammingDist c 0 = (Finset.univ.filter fun i : ι ↦ ¬ c i = 0).card := rfl
      omega
    have hmin := Set.hammingMinDist_le (Finset.mem_coe.mpr (Finset.mem_filter.mp hc).1)
      (Finset.mem_coe.mpr h0) hc0
    rw [hC₀.hammingMinDist_eq] at hmin
    omega
  have hbound : (insert i₁ t)ᶜ.card ≤
      ∑ c ∈ S₁, ((insert i₁ t)ᶜ.filter fun j ↦ c j = 0).card := by
    have hsub : (insert i₁ t)ᶜ ⊆
        S₁.biUnion (fun c ↦ (insert i₁ t)ᶜ.filter fun j ↦ c j = 0) := by
      intro j hj
      obtain ⟨c, hc, hcj⟩ := hex_zero j hj
      exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_filter.mpr ⟨hj, hcj⟩⟩
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hsum_le : ∑ c ∈ S₁, ((insert i₁ t)ᶜ.filter fun j ↦ c j = 0).card ≤ S₁.card := by
    simpa using Finset.sum_le_card_nsmul S₁
      (fun c ↦ ((insert i₁ t)ᶜ.filter fun j ↦ c j = 0).card) 1 huniq_zero
  have hc_compl : (insert i₁ t)ᶜ.card = Fintype.card ι - (k - 1) := by
    rw [Finset.card_compl, Finset.card_insert_of_notMem hi₁_notin, ht_card]
    omega
  omega

/-- **Well-known MDS length bound**: any `(n, q^k, n - k + 1)` MDS code with `k ≥ 2` satisfies
`n ≤ q + k - 1`. -/
theorem IsNonlinearMDSCode.length_le_add_sub_one {C : Finset (ι → α)} {k : ℕ}
    (hC : IsNonlinearMDSCode C k) (hk : 2 ≤ k) :
    Fintype.card ι ≤ Fintype.card α + k - 1 := by
  have hq : 2 ≤ Fintype.card α := hC.two_le_card_alphabet
  by_cases hι : Fintype.card ι ≤ k
  · omega
  · have hne_α : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    let z : Zero α := ⟨Classical.arbitrary α⟩
    exact @length_le_add_sub_one_of_zero _ _ _ _ _ z C k hC hk hι

end CodeProjections

/-- Every `(n, q^k, n - k + 1)` MDS code with `k ≥ 2` has length at most `maxMDSLength q k`. -/
theorem IsNonlinearMDSCode.length_le_maxMDSLength {ι α : Type*}
    [Fintype ι] [Fintype α] [DecidableEq α] {C : Finset (ι → α)} {k : ℕ}
    (hC : IsNonlinearMDSCode C k) (hk : 2 ≤ k) :
    Fintype.card ι ≤ maxMDSLength (Fintype.card α) k := by
  have hmem : Fintype.card ι ∈ {n : ℕ | ∃ C : Finset (Fin n → Fin (Fintype.card α)),
      IsNonlinearMDSCode C k} :=
    (exists_isNonlinearMDSCode_iff_fin (ι := ι) (α := α) rfl rfl).mp ⟨C, hC⟩
  have hbdd : BddAbove {n : ℕ | ∃ C : Finset (Fin n → Fin (Fintype.card α)),
      IsNonlinearMDSCode C k} :=
    ⟨Fintype.card α + k - 1, fun n ⟨C', hC'⟩ ↦ by
      simpa using hC'.length_le_add_sub_one hk⟩
  exact le_csSup hbdd hmem

/-- Upper bound criterion for `maxMDSLength`: if `k ≤ B` and no `(B + 1, q^k, B - k + 2)` MDS code
exists, then `maxMDSLength q k ≤ B`. -/
theorem maxMDSLength_le_of_not_exists {q k B : ℕ} (hkB : k ≤ B)
    (hno : ¬ ∃ C : Finset (Fin (B + 1) → Fin q), IsNonlinearMDSCode C k) :
    maxMDSLength q k ≤ B := by
  rw [maxMDSLength_def]
  apply csSup_le'
  rintro n ⟨C, hC⟩
  by_contra hgt
  push Not at hgt
  exact hno (IsNonlinearMDSCode.exists_fin_of_le (by omega) (by omega) ⟨C, hC⟩)

/-- **Classical upper bound on MDS code length**: for all `q : ℕ` and `k ≥ 2`,
`maxMDSLength q k ≤ q + k - 1`. -/
theorem maxMDSLength_le_add_sub_one {q k : ℕ} (hk : 2 ≤ k) :
    maxMDSLength q k ≤ q + k - 1 := by
  rw [maxMDSLength_def]
  apply csSup_le'
  rintro n ⟨C, hC⟩
  simpa using hC.length_le_add_sub_one hk

end ProjectionsAndBound

/-! ### Support counts, weight distribution, and the Partition Weight Enumerator -/

section WeightDistribution

section BasicSupport

variable {ι α : Type*} [Fintype ι] [Zero α] [DecidableEq α]

/-- The support of a word `x : ι → α` as a `Finset ι`. -/
def supportFinset (x : ι → α) : Finset ι :=
  Finset.univ.filter fun i ↦ x i ≠ 0

/-- Definitional expansion of `InformationTheory.supportFinset`. -/
theorem supportFinset_def (x : ι → α) :
    supportFinset x = Finset.univ.filter fun i ↦ x i ≠ 0 :=
  (rfl)

/-- Membership characterization of `InformationTheory.supportFinset`. -/
@[simp, grind =]
theorem mem_supportFinset {x : ι → α} {i : ι} :
    i ∈ supportFinset x ↔ x i ≠ 0 := by
  simp [supportFinset]

/-- The cardinality of `supportFinset x` is the Hamming weight `hammingNorm x`. -/
@[simp]
theorem card_supportFinset (x : ι → α) :
    (supportFinset x).card = hammingNorm x :=
  (rfl)

/-- A word has empty support if and only if it is the zero word. -/
@[simp]
theorem supportFinset_eq_empty_iff {x : ι → α} :
    supportFinset x = ∅ ↔ x = 0 := by
  simp [Finset.ext_iff, funext_iff]

end BasicSupport

/-- Exact support-count polynomial `f(q, d, w)` giving the number of codewords supported on any
fixed `w`-element coordinate set in an `(n, q^k, d)` MDS code containing `0`. -/
def mdsExactSuppCount (q d w : ℕ) : ℤ :=
  (q - 1 : ℤ) * ∑ j ∈ Finset.range (w - d + 1),
    (-1 : ℤ) ^ j * ((w - 1).choose j : ℤ) * (q : ℤ) ^ (w - d - j)

/-- Definitional expansion of `InformationTheory.mdsExactSuppCount`. -/
theorem mdsExactSuppCount_def (q d w : ℕ) :
    mdsExactSuppCount q d w =
      (q - 1 : ℤ) * ∑ j ∈ Finset.range (w - d + 1),
        (-1 : ℤ) ^ j * ((w - 1).choose j : ℤ) * (q : ℤ) ^ (w - d - j) :=
  (rfl)

/-- Specialization of `mdsExactSuppCount` at minimum distance `w = d`:
`mdsExactSuppCount q d d = q - 1`. -/
@[simp]
theorem mdsExactSuppCount_self (q d : ℕ) :
    mdsExactSuppCount q d d = (q : ℤ) - 1 := by
  simp [mdsExactSuppCount]

private lemma sum_neg_one_pow_choose_mul_diff {w : ℕ} (hw : 1 ≤ w) (g : ℕ → ℤ) :
    ∑ r ∈ Finset.range (w + 1), (-1 : ℤ) ^ (w - r) * (w.choose r : ℤ) * g r =
      ∑ r ∈ Finset.range w,
        (-1 : ℤ) ^ (w - 1 - r) * ((w - 1).choose r : ℤ) * (g (r + 1) - g r) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hw
  have h0 : ∑ r ∈ Finset.range (m + 2), (-1 : ℤ) ^ (m + 1 - r) * ((m + 1).choose r : ℤ) * g r =
      ∑ r ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m + 1 - r) * (m.choose r : ℤ) * g r +
      ∑ r ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - r) * (m.choose r : ℤ) * g (r + 1) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [Nat.choose_self, Nat.sub_self, pow_zero, Nat.choose_zero_right, Nat.sub_zero,
      Nat.cast_one, one_mul]
    have hmid : ∑ r ∈ Finset.range m,
        (-1 : ℤ) ^ (m + 1 - (r + 1)) * ((m + 1).choose (r + 1) : ℤ) * g (r + 1) =
        ∑ r ∈ Finset.range m, (-1 : ℤ) ^ (m - r) * (m.choose (r + 1) : ℤ) * g (r + 1) +
        ∑ r ∈ Finset.range m, (-1 : ℤ) ^ (m - r) * (m.choose r : ℤ) * g (r + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hpas : (m + 1).choose (r + 1) = m.choose r + m.choose (r + 1) :=
        Nat.choose_succ_succ m r
      rw [hpas, Nat.add_sub_add_right]
      push_cast
      ring
    rw [hmid]
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one, one_mul, Nat.choose_self,
      Nat.sub_self, pow_zero, Nat.add_sub_add_right]
    ring
  rw [h0, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_le : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hpow : (-1 : ℤ) ^ (m + 1 - r) = -((-1 : ℤ) ^ (m - r)) := by
    rw [show m + 1 - r = (m - r) + 1 by omega, pow_succ]
    ring
  have hsub : m + 1 - 1 = m := by omega
  rw [hsub, hpow]
  ring

private lemma mdsExactSuppCount_eq_alternating_sum {q d w : ℕ} (hd : 1 ≤ d) (hdw : d ≤ w) :
    mdsExactSuppCount q d w =
      ∑ r ∈ Finset.range (w + 1),
        (-1 : ℤ) ^ (w - r) * (w.choose r : ℤ) *
          (if r < d then 1 else (q : ℤ) ^ (r - (d - 1))) := by
  have hw : 1 ≤ w := le_trans hd hdw
  let g : ℕ → ℤ := fun r ↦ if r < d then 1 else (q : ℤ) ^ (r - (d - 1))
  rw [sum_neg_one_pow_choose_mul_diff hw g]
  have hdiff : ∀ r ∈ Finset.range w,
      g (r + 1) - g r =
        if r < d - 1 then 0 else ((q : ℤ) - 1) * (q : ℤ) ^ (r - (d - 1)) := by
    intro r _
    by_cases hlt : r < d - 1
    · have h1 : r < d := by omega
      have h2 : r + 1 < d := by omega
      simp [g, hlt, h1, h2]
    · simp only [hlt, ↓reduceIte]
      by_cases heq : r = d - 1
      · subst heq
        have h1 : d - 1 < d := by omega
        have h2 : ¬ (d - 1 + 1 < d) := by omega
        simp only [g, h1, ↓reduceIte, h2, Nat.sub_self, pow_zero, mul_one]
        rw [show d - 1 + 1 - (d - 1) = 1 by omega, pow_one]
      · have h1 : ¬ (r < d) := by omega
        have h2 : ¬ (r + 1 < d) := by omega
        simp only [g, h1, ↓reduceIte, h2]
        rw [show r + 1 - (d - 1) = (r - (d - 1)) + 1 by omega, pow_succ']
        ring
  have hsum1 : ∑ r ∈ Finset.range w, (-1 : ℤ) ^ (w - 1 - r) * ((w - 1).choose r : ℤ) *
        (g (r + 1) - g r) =
      ∑ r ∈ Finset.range w, (-1 : ℤ) ^ (w - 1 - r) * ((w - 1).choose r : ℤ) *
        (if r < d - 1 then 0 else ((q : ℤ) - 1) * (q : ℤ) ^ (r - (d - 1))) :=
    Finset.sum_congr rfl fun r hr ↦ by rw [hdiff r hr]
  rw [hsum1, ← Finset.sum_range_reflect _ w]
  have hwdecomp : w = (w - d + 1) + (d - 1) := by omega
  conv_rhs => rw [hwdecomp, Finset.sum_range_add, ← hwdecomp]
  have hzero : ∑ j ∈ Finset.range (d - 1),
      (-1 : ℤ) ^ (w - 1 - (w - 1 - ((w - d + 1) + j))) *
        ((w - 1).choose (w - 1 - ((w - d + 1) + j)) : ℤ) *
        (if w - 1 - ((w - d + 1) + j) < d - 1 then 0
         else ((q : ℤ) - 1) * (q : ℤ) ^ (w - 1 - ((w - d + 1) + j) - (d - 1))) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_lt : j < d - 1 := Finset.mem_range.mp hj
    have hlt : w - 1 - ((w - d + 1) + j) < d - 1 := by omega
    simp [hlt]
  rw [hzero, add_zero, mdsExactSuppCount_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < w - d + 1 := Finset.mem_range.mp hj
  have hge : ¬ (w - 1 - j < d - 1) := by omega
  have hchoose : (w - 1).choose (w - 1 - j) = (w - 1).choose j :=
    Nat.choose_symm (by omega)
  simp [hge, show w - 1 - (w - 1 - j) = j by omega, hchoose,
    show w - 1 - j - (d - 1) = w - d - j by omega]
  ring

private lemma sum_powerset_neg_one_pow {κ : Type*} [DecidableEq κ] (A : Finset κ) :
    ∑ U ∈ A.powerset, (-1 : ℤ) ^ (A.card - U.card) = if A = ∅ then 1 else 0 := by
  induction A using Finset.induction with
  | empty => simp
  | @insert a A ha _ =>
    rw [Finset.powerset_insert]
    have hdisj : Disjoint A.powerset (A.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro U hU hUimg
      rcases Finset.mem_image.mp hUimg with ⟨V, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hU (Finset.mem_insert_self a V))
    rw [Finset.sum_union hdisj]
    have himg : ∑ U ∈ A.powerset.image (insert a), (-1 : ℤ) ^ ((insert a A).card - U.card) =
        ∑ V ∈ A.powerset, (-1 : ℤ) ^ (A.card - V.card) := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun V hV ↦ ?_
        have haV : a ∉ V := fun h ↦ ha (Finset.mem_powerset.mp hV h)
        rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haV]
        simp
      · intro V₁ hV₁ V₂ hV₂ h
        have ha1 : a ∉ V₁ := fun hmem ↦ ha (Finset.mem_powerset.mp hV₁ hmem)
        have ha2 : a ∉ V₂ := fun hmem ↦ ha (Finset.mem_powerset.mp hV₂ hmem)
        ext x
        have hx := Finset.ext_iff.mp h x
        by_cases hxa : x = a
        · subst hxa
          exact ⟨fun h1 ↦ (ha1 h1).elim, fun h2 ↦ (ha2 h2).elim⟩
        · simpa [hxa] using hx
    have hplain : ∑ U ∈ A.powerset, (-1 : ℤ) ^ ((insert a A).card - U.card) =
        - ∑ U ∈ A.powerset, (-1 : ℤ) ^ (A.card - U.card) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun U hU ↦ ?_
      have hle : U.card ≤ A.card := Finset.card_le_card (Finset.mem_powerset.mp hU)
      rw [Finset.card_insert_of_notMem ha,
        show A.card + 1 - U.card = (A.card - U.card) + 1 by omega, pow_succ']
      ring
    simp [himg, hplain, (Finset.insert_nonempty a A).ne_empty]

private lemma sum_powerset_filter_superset_neg_one_pow {κ : Type*} [DecidableEq κ]
    (R S : Finset κ) (hRS : R ⊆ S) :
    ∑ T ∈ S.powerset.filter (fun T ↦ R ⊆ T), (-1 : ℤ) ^ (S.card - T.card) =
      if R = S then 1 else 0 := by
  have hbij : ∑ T ∈ S.powerset.filter (fun T ↦ R ⊆ T), (-1 : ℤ) ^ (S.card - T.card) =
      ∑ U ∈ (S \ R).powerset, (-1 : ℤ) ^ ((S \ R).card - U.card) := by
    refine Finset.sum_bij (fun T _ ↦ T \ R) ?_ ?_ ?_ ?_
    · intro T hT
      rw [Finset.mem_filter, Finset.mem_powerset] at hT
      exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hT.1 Subset.rfl)
    · intro T₁ hT₁ T₂ hT₂ h
      rw [Finset.mem_filter] at hT₁ hT₂
      calc T₁ = (T₁ \ R) ∪ R := (Finset.sdiff_union_of_subset hT₁.2).symm
        _ = (T₂ \ R) ∪ R := by rw [h]
        _ = T₂ := Finset.sdiff_union_of_subset hT₂.2
    · intro U hU
      rw [Finset.mem_powerset] at hU
      refine ⟨U ∪ R, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.union_subset (hU.trans Finset.sdiff_subset) hRS), Finset.subset_union_right⟩, ?_⟩
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      have hx : x ∈ U → x ∉ R := fun hxU ↦ (Finset.mem_sdiff.mp (hU hxU)).2
      tauto
    · intro T hT
      rw [Finset.mem_filter, Finset.mem_powerset] at hT
      rw [Finset.card_sdiff_of_subset hRS, Finset.card_sdiff_of_subset hT.2]
      have hle1 : R.card ≤ T.card := Finset.card_le_card hT.2
      have hle2 : T.card ≤ S.card := Finset.card_le_card hT.1
      rw [show S.card - R.card - (T.card - R.card) = S.card - T.card by omega]
  rw [hbij, sum_powerset_neg_one_pow]
  by_cases heq : R = S
  · subst heq
    simp
  · have hns : S \ R ≠ ∅ := by
      rw [ne_eq, Finset.sdiff_eq_empty_iff_subset]
      exact fun hSR ↦ heq (Finset.Subset.antisymm hRS hSR)
    simp [heq, hns]

section MDSWeightCounts

variable {ι α : Type*} [Fintype ι] [Fintype α] [Zero α] [DecidableEq α]

/-- In an MDS code containing `0`, the only codeword supported in a set of size less than
`d = n - k + 1` is `0`. -/
theorem IsNonlinearMDSCode.card_filter_supportFinset_subset_of_lt [DecidableEq ι]
    {C : Finset (ι → α)} {k : ℕ} (hC : IsNonlinearMDSCode C k) (h0 : 0 ∈ C)
    {S : Finset ι} (hS : S.card < Fintype.card ι - k + 1) :
    (C.filter fun c ↦ supportFinset c ⊆ S).card = 1 := by
  have hflt : C.filter (fun c ↦ supportFinset c ⊆ S) = {0} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hc, hcS⟩
      by_contra hc0
      have hmin := Set.hammingMinDist_le (Finset.mem_coe.mpr hc) (Finset.mem_coe.mpr h0) hc0
      rw [hC.hammingMinDist_eq, hammingDist_zero_right, ← card_supportFinset] at hmin
      have hle := Finset.card_le_card hcS
      omega
    · rintro rfl
      exact ⟨h0, fun i hi ↦ by simp at hi⟩
  rw [hflt, Finset.card_singleton]

/-- In an MDS code, the number of codewords supported inside `S` of size at least `n - k`
equals `q ^ (|S| - (n - k))`. -/
theorem IsNonlinearMDSCode.card_filter_supportFinset_subset_of_le [DecidableEq ι]
    {C : Finset (ι → α)} {k : ℕ} (hC : IsNonlinearMDSCode C k)
    {S : Finset ι} (hS : Fintype.card ι - k ≤ S.card) :
    (C.filter fun c ↦ supportFinset c ⊆ S).card =
      Fintype.card α ^ (S.card - (Fintype.card ι - k)) := by
  have hsc : Sᶜ.card ≤ k := by
    rw [Finset.card_compl]
    omega
  have hflt : (C.filter fun c ↦ supportFinset c ⊆ S) =
      (C.filter fun c ↦ ∀ i ∈ Sᶜ, c i = 0) := by
    ext c
    simp only [Finset.mem_filter, Finset.subset_iff, mem_supportFinset, Finset.mem_compl]
    refine and_congr_right fun _ ↦ ?_
    constructor
    · intro h i hi
      by_contra hci
      exact hi (h hci)
    · intro h i hci
      by_contra hiS
      exact hci (h i hiS)
  have hvan := hC.card_filter_vanish_on hsc
  rw [Finset.card_compl] at hvan
  have hkn := hC.dim_le_length
  have hSle : S.card ≤ Fintype.card ι := Finset.card_le_univ S
  have hsub : k - (Fintype.card ι - S.card) = S.card - (Fintype.card ι - k) := by omega
  calc
    (C.filter fun c ↦ supportFinset c ⊆ S).card
        = (C.filter fun c ↦ ∀ i ∈ Sᶜ, c i = 0).card := by simp [hflt]
    _ = Fintype.card α ^ (S.card - (Fintype.card ι - k)) := by simpa [hsub] using hvan

/-- **Exact support-count formula**: in an `(n, q^k, n - k + 1)` MDS code containing `0`, the
number of codewords with support equal to `S` (for `|S| ≥ n - k + 1`) equals
`mdsExactSuppCount q (n - k + 1) |S|`. -/
theorem IsNonlinearMDSCode.int_card_filter_supportFinset_eq [DecidableEq ι]
    {C : Finset (ι → α)} {k : ℕ} (hC : IsNonlinearMDSCode C k) (h0 : 0 ∈ C)
    {S : Finset ι} (hS : Fintype.card ι - k + 1 ≤ S.card) :
    ((C.filter fun c ↦ supportFinset c = S).card : ℤ) =
      mdsExactSuppCount (Fintype.card α) (Fintype.card ι - k + 1) S.card := by
  let d := Fintype.card ι - k + 1
  have hd : 1 ≤ d := by omega
  have h1 : (∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) *
      ((C.filter fun c ↦ supportFinset c ⊆ T).card : ℤ)) =
      ((C.filter fun c ↦ supportFinset c = S).card : ℤ) := by
    have hrewrite : (∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) *
        ((C.filter fun c ↦ supportFinset c ⊆ T).card : ℤ)) =
        ∑ T ∈ S.powerset, ∑ c ∈ C.filter (fun c ↦ supportFinset c ⊆ S),
          if supportFinset c ⊆ T then (-1 : ℤ) ^ (S.card - T.card) else 0 := by
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      have hTS : T ⊆ S := Finset.mem_powerset.mp hT
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hflt : (C.filter (fun c ↦ supportFinset c ⊆ S)).filter (fun c ↦ supportFinset c ⊆ T) =
          C.filter (fun c ↦ supportFinset c ⊆ T) := by
        ext c
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨hc, _⟩, h2⟩ ↦ ⟨hc, h2⟩, fun ⟨hc, h2⟩ ↦ ⟨⟨hc, h2.trans hTS⟩, h2⟩⟩
      rw [hflt]
      ring
    rw [hrewrite, Finset.sum_comm]
    have hinner : ∀ c ∈ C.filter (fun c ↦ supportFinset c ⊆ S),
        (∑ T ∈ S.powerset, if supportFinset c ⊆ T then (-1 : ℤ) ^ (S.card - T.card) else 0) =
          if supportFinset c = S then 1 else 0 := by
      intro c hc
      rw [← Finset.sum_filter]
      exact sum_powerset_filter_superset_neg_one_pow _ S (Finset.mem_filter.mp hc).2
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext c
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨hc, _⟩, heq⟩ ↦ ⟨hc, heq⟩, fun ⟨hc, heq⟩ ↦ ⟨⟨hc, heq ▸ Subset.rfl⟩, heq⟩⟩
  have h2 : (∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) *
      ((C.filter fun c ↦ supportFinset c ⊆ T).card : ℤ)) =
      mdsExactSuppCount (Fintype.card α) d S.card := by
    have hterm : ∀ T ∈ S.powerset,
        (-1 : ℤ) ^ (S.card - T.card) * ((C.filter fun c ↦ supportFinset c ⊆ T).card : ℤ) =
          (-1 : ℤ) ^ (S.card - T.card) *
            (if T.card < d then 1 else (Fintype.card α : ℤ) ^ (T.card - (d - 1))) := by
      intro T _
      by_cases hT : T.card < d
      · have hs := hC.card_filter_supportFinset_subset_of_lt h0 hT
        simp only [hT, ↓reduceIte]
        simpa using congrArg (fun n : ℕ ↦ (-1 : ℤ) ^ (S.card - T.card) * (n : ℤ)) hs
      · have hs :=
          hC.card_filter_supportFinset_subset_of_le (by omega : Fintype.card ι - k ≤ T.card)
        simp only [hT, ↓reduceIte]
        have hs' : ((C.filter fun c ↦ supportFinset c ⊆ T).card : ℤ) =
            (Fintype.card α : ℤ) ^ (T.card - (d - 1)) := by
          simpa [show Fintype.card ι - k = d - 1 by omega] using congrArg (Nat.cast : ℕ → ℤ) hs
        rw [hs']
    rw [Finset.sum_congr rfl hterm]
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (S.card + 1))
      (fun T hT ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card
        (Finset.mem_powerset.mp hT))))]
    rw [mdsExactSuppCount_eq_alternating_sum hd hS]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hfib : S.powerset.filter (fun T ↦ T.card = r) = S.powersetCard r := by
      ext T
      simp [Finset.mem_powersetCard]
    rw [Finset.sum_congr rfl (fun T hT ↦ by rw [(Finset.mem_filter.mp hT).2]),
      Finset.sum_const, hfib, Finset.card_powersetCard, nsmul_eq_mul]
    ring
  simpa using h1.symm.trans h2

/-- Specialization of support-count formula at minimum distance `d = n - k + 1`:
exactly `q - 1` codewords have support equal to any fixed `d`-element set `S`. -/
theorem IsNonlinearMDSCode.card_filter_supportFinset_eq_minDist [DecidableEq ι]
    {C : Finset (ι → α)} {k : ℕ} (hC : IsNonlinearMDSCode C k) (h0 : 0 ∈ C)
    {S : Finset ι} (hS : S.card = Fintype.card ι - k + 1) :
    (C.filter fun c ↦ supportFinset c = S).card = Fintype.card α - 1 := by
  have hint := hC.int_card_filter_supportFinset_eq h0 (le_of_eq hS.symm)
  rw [hS, mdsExactSuppCount_self] at hint
  have hq := hC.two_le_card_alphabet
  omega

/-- **MDS weight distribution formula (`E(w)`)**: in an `(n, q^k, n - k + 1)` MDS code
containing `0`, for every `w ≥ n - k + 1`,
`((C : Set (ι → α)).weightDistribution w : ℤ) = (n.choose w : ℤ) * mdsExactSuppCount q d w`
where `d = n - k + 1`. -/
theorem IsNonlinearMDSCode.int_weightDistribution_eq
    {C : Finset (ι → α)} {k : ℕ} (hC : IsNonlinearMDSCode C k) (h0 : 0 ∈ C)
    {w : ℕ} (hw : Fintype.card ι - k + 1 ≤ w) :
    ((C : Set (ι → α)).weightDistribution w : ℤ) =
      ((Fintype.card ι).choose w : ℤ) *
        mdsExactSuppCount (Fintype.card α) (Fintype.card ι - k + 1) w := by
  classical
  have hwd : (C : Set (ι → α)).weightDistribution w =
      (C.filter fun c ↦ hammingNorm c = w).card := by
    rw [Set.weightDistribution_eq_card_filter C.finite_toSet w]
    congr 1
    ext x
    simp
  have hpart : (C.filter fun c ↦ hammingNorm c = w) =
      (Finset.univ.powersetCard w).biUnion fun S ↦ C.filter fun c ↦ supportFinset c = S := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ,
      true_and]
    constructor
    · rintro ⟨hc, hwt⟩
      exact ⟨supportFinset c, by simpa using hwt, hc, rfl⟩
    · rintro ⟨S, hScard, hc, rfl⟩
      exact ⟨hc, by simpa using hScard⟩
  have hdisj : ((Finset.univ.powersetCard w : Finset (Finset ι)) : Set (Finset ι)).PairwiseDisjoint
      fun S ↦ C.filter fun c ↦ supportFinset c = S := by
    intro S₁ _ S₂ _ hne
    change Disjoint (C.filter fun c ↦ supportFinset c = S₁) (C.filter fun c ↦ supportFinset c = S₂)
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    exact hne ((Finset.mem_filter.mp hc1).2.symm.trans (Finset.mem_filter.mp hc2).2)
  rw [hwd, hpart, Finset.card_biUnion hdisj]
  push_cast
  have hterm : ∀ S ∈ (Finset.univ : Finset ι).powersetCard w,
      ((C.filter fun c ↦ supportFinset c = S).card : ℤ) =
        mdsExactSuppCount (Fintype.card α) (Fintype.card ι - k + 1) w := by
    intro S hS
    have hScard : S.card = w := (Finset.mem_powersetCard.mp hS).2
    have hwS : Fintype.card ι - k + 1 ≤ S.card := by simpa [hScard] using hw
    simpa [hScard] using hC.int_card_filter_supportFinset_eq h0 hwS
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    nsmul_eq_mul]

/-- Closed-form minimum-weight count in an `(n, q^k, d)` MDS code containing `0`:
`E(d) = (q - 1) * n.choose d`. -/
theorem IsNonlinearMDSCode.weightDistribution_minDist
    {C : Finset (ι → α)} {k : ℕ} (hC : IsNonlinearMDSCode C k) (h0 : 0 ∈ C) :
    (C : Set (ι → α)).weightDistribution (Fintype.card ι - k + 1) =
      (Fintype.card α - 1) * (Fintype.card ι).choose (Fintype.card ι - k + 1) := by
  have hint := hC.int_weightDistribution_eq h0 (le_refl _)
  rw [mdsExactSuppCount_self] at hint
  have hq := hC.two_le_card_alphabet
  have hq1 : 1 ≤ Fintype.card α := by omega
  have hmul : ((C : Set (ι → α)).weightDistribution (Fintype.card ι - k + 1) : ℤ) =
      (((Fintype.card α - 1) * (Fintype.card ι).choose (Fintype.card ι - k + 1) : ℕ) : ℤ) := by
    rw [hint, Nat.cast_mul, Nat.cast_sub hq1]
    push_cast
    ring
  exact Int.ofNat.inj hmul

end MDSWeightCounts

end WeightDistribution

/-! ### Coordinate partitions and the El-Khamy–McEliece Partition Weight Enumerator -/

section PartitionWeightEnumerator

section PartitionDefs

variable {ι α : Type*} [Fintype ι] [DecidableEq ι]

/-- A `p`-part coordinate partition of `ι`: a family `N : Fin p → Finset ι` of pairwise disjoint
subsets covering `Finset.univ`. -/
def IsCoordPartition {p : ℕ} (N : Fin p → Finset ι) : Prop :=
  Pairwise (fun i j ↦ Disjoint (N i) (N j)) ∧ Finset.univ.biUnion N = Finset.univ

/-- Definitional expansion of `InformationTheory.IsCoordPartition`. -/
theorem isCoordPartition_def {p : ℕ} (N : Fin p → Finset ι) :
    IsCoordPartition N =
      (Pairwise (fun i j ↦ Disjoint (N i) (N j)) ∧ Finset.univ.biUnion N = Finset.univ) :=
  (rfl)

/-- Equivalence characterization of `InformationTheory.IsCoordPartition`. -/
@[simp, grind =]
theorem isCoordPartition_iff {p : ℕ} {N : Fin p → Finset ι} :
    IsCoordPartition N ↔
      Pairwise (fun i j ↦ Disjoint (N i) (N j)) ∧ Finset.univ.biUnion N = Finset.univ :=
  Iff.rfl

/-- Number of codewords in `C` whose support intersects each block `N i` in `w i` coordinates
(`A^{\mathcal{T}}(w_1, \dots, w_p)` in El-Khamy–McEliece). -/
def partitionWeightCount {p : ℕ} [Zero α] [DecidableEq α]
    (C : Finset (ι → α)) (N : Fin p → Finset ι) (w : Fin p → ℕ) : ℕ :=
  (C.filter fun c ↦ ∀ i, (supportFinset c ∩ N i).card = w i).card

/-- Definitional expansion of `InformationTheory.partitionWeightCount`. -/
theorem partitionWeightCount_def {p : ℕ} [Zero α] [DecidableEq α]
    (C : Finset (ι → α)) (N : Fin p → Finset ι) (w : Fin p → ℕ) :
    partitionWeightCount C N w =
      (C.filter fun c ↦ ∀ i, (supportFinset c ∩ N i).card = w i).card :=
  (rfl)

/-- For any coordinate partition `N`, every subset `S : Finset ι` satisfies
`S.card = ∑ i, (S ∩ N i).card`. -/
theorem IsCoordPartition.card_eq_sum_inter {p : ℕ} {N : Fin p → Finset ι}
    (hN : IsCoordPartition N) (S : Finset ι) :
    S.card = ∑ i, (S ∩ N i).card := by
  have hS : S = Finset.univ.biUnion fun i ↦ S ∩ N i := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
    constructor
    · intro hx
      have huniv : x ∈ Finset.univ.biUnion N := by rw [hN.2]; exact Finset.mem_univ x
      rcases Finset.mem_biUnion.mp huniv with ⟨i, _, hi⟩
      exact ⟨i, hx, hi⟩
    · rintro ⟨_, hx, _⟩
      exact hx
  have hdisj : ((Finset.univ : Finset (Fin p)) : Set (Fin p)).PairwiseDisjoint (fun i ↦ S ∩ N i) :=
    fun i _ j _ hij ↦ (hN.1 hij).mono Finset.inter_subset_right Finset.inter_subset_right
  conv_lhs => rw [hS]
  exact Finset.card_biUnion hdisj

end PartitionDefs

private lemma card_tuple_powersetCard_eq {ι : Type*} {p : ℕ}
    (N : Fin p → Finset ι) (w : Fin p → ℕ) :
    Fintype.card ((i : Fin p) → (N i).powersetCard (w i)) =
      ∏ i : Fin p, (N i).card.choose (w i) := by
  classical
  simp only [Fintype.card_pi, Fintype.card_coe, Finset.card_powersetCard]

section PWEMain

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Zero α] [DecidableEq α]

private lemma partitionWeightCount_mul_choose_eq_of_lt
    {p : ℕ} {C : Finset (ι → α)} {k : ℕ} (hC : IsNonlinearMDSCode C k) (h0 : 0 ∈ C)
    {N : Fin p → Finset ι} (hN : IsCoordPartition N) (w : Fin p → ℕ)
    (hW_lt : ∑ i, w i < Fintype.card ι - k + 1) :
    partitionWeightCount C N w * (Fintype.card ι).choose (∑ i, w i) =
      (C : Set (ι → α)).weightDistribution (∑ i, w i) * ∏ i, (N i).card.choose (w i) := by
  classical
  let W := ∑ i, w i
  by_cases hW0 : W = 0
  · have hw0 : ∀ i, w i = 0 := by
      have hsum0 : ∑ i, w i = 0 := hW0
      simpa using Finset.sum_eq_zero_iff.mp hsum0
    have hpart : (C.filter fun c ↦ ∀ i, (supportFinset c ∩ N i).card = w i) = {0} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hwt⟩
        have hcard0 : (supportFinset c).card = 0 := by
          rw [hN.card_eq_sum_inter (supportFinset c)]
          exact Finset.sum_eq_zero fun i _ ↦ (hwt i).trans (hw0 i)
        exact supportFinset_eq_empty_iff.mp (Finset.card_eq_zero.mp hcard0)
      · rintro rfl
        have h0s : supportFinset (0 : ι → α) = ∅ := supportFinset_eq_empty_iff.mpr rfl
        exact ⟨h0, fun i ↦ by simp [h0s, hw0 i]⟩
    have hE0 : (C : Set (ι → α)).weightDistribution 0 = 1 :=
      Set.weightDistribution_zero (Finset.mem_coe.mpr h0)
    have hprod1 : ∏ i, (N i).card.choose (w i) = 1 :=
      Finset.prod_eq_one fun i _ ↦ by simp [hw0 i]
    rw [partitionWeightCount_def, hpart]
    change ({0} : Finset (ι → α)).card * (Fintype.card ι).choose W =
        (C : Set (ι → α)).weightDistribution W * ∏ i, (N i).card.choose (w i)
    rw [hW0, hE0, Finset.card_singleton, hprod1, Nat.choose_zero_right]
  · have hWpos : 0 < W := Nat.pos_of_ne_zero hW0
    have hA0 : partitionWeightCount C N w = 0 := by
      rw [partitionWeightCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c hc hwt
      have hc0 : c ≠ 0 := by
        intro hc0
        subst hc0
        have h0s : supportFinset (0 : ι → α) = ∅ := supportFinset_eq_empty_iff.mpr rfl
        exact hW0 (Finset.sum_eq_zero fun i _ ↦ by simpa [h0s] using (hwt i).symm)
      have hcard : (supportFinset c).card = W := by
        rw [hN.card_eq_sum_inter (supportFinset c)]
        exact Finset.sum_congr rfl fun i _ ↦ hwt i
      have hmin := Set.hammingMinDist_le (Finset.mem_coe.mpr hc) (Finset.mem_coe.mpr h0) hc0
      rw [hC.hammingMinDist_eq, hammingDist_zero_right, ← card_supportFinset, hcard] at hmin
      omega
    have hE0 : (C : Set (ι → α)).weightDistribution W = 0 := by
      rw [Set.weightDistribution_eq_card_filter C.finite_toSet W, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro c hc hcW
      have hcC : c ∈ C := by simpa using hc
      have hc0 : c ≠ 0 := by
        intro hc0
        subst hc0
        have hnorm0 : hammingNorm (0 : ι → α) = 0 := hammingNorm_zero
        omega
      have hmin := Set.hammingMinDist_le (Finset.mem_coe.mpr hcC) (Finset.mem_coe.mpr h0) hc0
      rw [hC.hammingMinDist_eq, hammingDist_zero_right] at hmin
      omega
    change partitionWeightCount C N w * (Fintype.card ι).choose W =
        (C : Set (ι → α)).weightDistribution W * ∏ i, (N i).card.choose (w i)
    simp [hA0, hE0]

private lemma partitionWeightCount_mul_choose_eq_of_le
    {p : ℕ} {C : Finset (ι → α)} {k : ℕ} (hC : IsNonlinearMDSCode C k) (h0 : 0 ∈ C)
    {N : Fin p → Finset ι} (hN : IsCoordPartition N) (w : Fin p → ℕ)
    (hw : Fintype.card ι - k + 1 ≤ ∑ i, w i) (hWle : ∑ i, w i ≤ Fintype.card ι) :
    partitionWeightCount C N w * (Fintype.card ι).choose (∑ i, w i) =
      (C : Set (ι → α)).weightDistribution (∑ i, w i) * ∏ i, (N i).card.choose (w i) := by
  classical
  let W := ∑ i, w i
  let m : ℕ := (mdsExactSuppCount (Fintype.card α) (Fintype.card ι - k + 1) W).toNat
  have hm_nonneg : (0 : ℤ) ≤
      mdsExactSuppCount (Fintype.card α) (Fintype.card ι - k + 1) W := by
    obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) hWle
    have hwS : Fintype.card ι - k + 1 ≤ S.card := by simpa [W, hS] using hw
    have hint := hC.int_card_filter_supportFinset_eq h0 hwS
    rw [hS] at hint
    change _ = mdsExactSuppCount (Fintype.card α) (Fintype.card ι - k + 1) W at hint
    omega
  have hm_eq : ∀ S : Finset ι, S.card = W → (C.filter fun c ↦ supportFinset c = S).card = m := by
    intro S hS
    have hwS : Fintype.card ι - k + 1 ≤ S.card := by simpa [W, hS] using hw
    have hint := hC.int_card_filter_supportFinset_eq h0 hwS
    rw [hS] at hint
    change ((C.filter fun c ↦ supportFinset c = S).card : ℤ) =
        mdsExactSuppCount (Fintype.card α) (Fintype.card ι - k + 1) W at hint
    omega
  have hE : (C : Set (ι → α)).weightDistribution W = (Fintype.card ι).choose W * m := by
    have hint := hC.int_weightDistribution_eq h0 hw
    have hcoe : ((C : Set (ι → α)).weightDistribution W : ℤ) =
        (((Fintype.card ι).choose W * m : ℕ) : ℤ) := by
      rw [hint]
      push_cast
      rw [Int.toNat_of_nonneg hm_nonneg]
    exact Int.ofNat.inj hcoe
  let T := (i : Fin p) → (N i).powersetCard (w i)
  let unionSup : T → Finset ι := fun f ↦ Finset.univ.biUnion fun i ↦ (f i).val
  have hinter : ∀ f : T, ∀ i : Fin p, unionSup f ∩ N i = (f i).val := by
    intro f i
    ext x
    simp only [unionSup, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨j, hxj⟩, hxi⟩
      by_cases hij : j = i
      · subst hij; exact hxj
      · exfalso
        have hsub : (f j).val ⊆ N j := (Finset.mem_powersetCard.mp (f j).property).1
        exact (Finset.disjoint_left.mp (hN.1 hij)) (hsub hxj) hxi
    · intro hx
      exact ⟨⟨i, hx⟩, (Finset.mem_powersetCard.mp (f i).property).1 hx⟩
  have hunion_inj : Function.Injective unionSup := by
    intro f g hfg
    funext i
    apply Subtype.ext
    rw [← hinter f i, ← hinter g i, hfg]
  have hunion_card : ∀ f : T, (unionSup f).card = W := by
    intro f
    rw [hN.card_eq_sum_inter (unionSup f)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hinter f i]
    exact (Finset.mem_powersetCard.mp (f i).property).2
  have hpart : (C.filter fun c ↦ ∀ i, (supportFinset c ∩ N i).card = w i) =
      (Finset.univ : Finset T).biUnion fun f ↦
        C.filter fun c ↦ supportFinset c = unionSup f := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hc, hwt⟩
      let f : T := fun i ↦ ⟨supportFinset c ∩ N i,
        Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hwt i⟩⟩
      refine ⟨f, hc, ?_⟩
      ext x
      simp only [unionSup, f, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
      constructor
      · intro hx
        have huniv : x ∈ Finset.univ.biUnion N := by rw [hN.2]; exact Finset.mem_univ x
        rcases Finset.mem_biUnion.mp huniv with ⟨i, _, hi⟩
        exact ⟨i, hx, hi⟩
      · rintro ⟨_, hx, _⟩
        exact hx
    · rintro ⟨f, hc, hsup⟩
      refine ⟨hc, fun i ↦ ?_⟩
      rw [hsup, hinter f i]
      exact (Finset.mem_powersetCard.mp (f i).property).2
  have hdisj : ((Finset.univ : Finset T) : Set T).PairwiseDisjoint
      fun f ↦ C.filter fun c ↦ supportFinset c = unionSup f := by
    intro f _ g _ hne
    change Disjoint (C.filter fun c ↦ supportFinset c = unionSup f)
      (C.filter fun c ↦ supportFinset c = unionSup g)
    rw [Finset.disjoint_left]
    intro c hcf hcg
    have hsup := (Finset.mem_filter.mp hcf).2.symm.trans (Finset.mem_filter.mp hcg).2
    exact hne (hunion_inj hsup)
  have hA : partitionWeightCount C N w = (∏ i, (N i).card.choose (w i)) * m := by
    rw [partitionWeightCount_def, hpart, Finset.card_biUnion hdisj]
    have hterm : ∀ f ∈ (Finset.univ : Finset T),
        (C.filter fun c ↦ supportFinset c = unionSup f).card = m := fun f _ ↦
      hm_eq (unionSup f) (hunion_card f)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      card_tuple_powersetCard_eq N w]
  rw [hA, hE]
  ring

/-- **Partition Weight Enumerator (integral product form)**: for an `(n, q^k, n - k + 1)` MDS
code `C` containing `0`, any coordinate partition `N`, and any weight profile `w`,
`A^N(w) * n.choose (∑ i, w i) = E(∑ i, w i) * ∏ i, (N i).card.choose (w i)`. -/
theorem IsNonlinearMDSCode.partitionWeightCount_mul_choose_eq
    {p : ℕ} {C : Finset (ι → α)} {k : ℕ} (hC : IsNonlinearMDSCode C k) (h0 : 0 ∈ C)
    {N : Fin p → Finset ι} (hN : IsCoordPartition N) (w : Fin p → ℕ) :
    partitionWeightCount C N w * (Fintype.card ι).choose (∑ i, w i) =
      (C : Set (ι → α)).weightDistribution (∑ i, w i) * ∏ i, (N i).card.choose (w i) := by
  by_cases hW : Fintype.card ι < ∑ i, w i
  · have hch : (Fintype.card ι).choose (∑ i, w i) = 0 := Nat.choose_eq_zero_of_lt hW
    have hE0 : (C : Set (ι → α)).weightDistribution (∑ i, w i) = 0 :=
      Set.weightDistribution_eq_zero_of_card_lt hW
    simp [hch, hE0]
  · have hWle : ∑ i, w i ≤ Fintype.card ι := Nat.le_of_not_lt hW
    by_cases hW_lt : ∑ i, w i < Fintype.card ι - k + 1
    · exact partitionWeightCount_mul_choose_eq_of_lt hC h0 hN w hW_lt
    · exact partitionWeightCount_mul_choose_eq_of_le hC h0 hN w (Nat.le_of_not_lt hW_lt) hWle

/-- **Partition Weight Enumerator (rational formula)**: for an `(n, q^k, n - k + 1)` MDS code `C`
containing `0`, any coordinate partition `N`, and any weight profile `w` with `∑ i, w i ≤ n`,
`A^N(w) = E(∑ i, w i) * (∏ i, (N i).card.choose (w i)) / n.choose (∑ i, w i)` in `ℚ`. -/
theorem IsNonlinearMDSCode.rat_partitionWeightCount_eq
    {p : ℕ} {C : Finset (ι → α)} {k : ℕ} (hC : IsNonlinearMDSCode C k) (h0 : 0 ∈ C)
    {N : Fin p → Finset ι} (hN : IsCoordPartition N) (w : Fin p → ℕ)
    (hw_le : ∑ i, w i ≤ Fintype.card ι) :
    (partitionWeightCount C N w : ℚ) =
      ((C : Set (ι → α)).weightDistribution (∑ i, w i) : ℚ) *
          (∏ i, ((N i).card.choose (w i) : ℚ)) /
        (((Fintype.card ι).choose (∑ i, w i) : ℕ) : ℚ) := by
  have hpos : (0 : ℚ) < (((Fintype.card ι).choose (∑ i, w i) : ℕ) : ℚ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hw_le)
  have hmul := hC.partitionWeightCount_mul_choose_eq h0 hN w
  have hmulQ : (partitionWeightCount C N w : ℚ) * (((Fintype.card ι).choose (∑ i, w i) : ℕ) : ℚ) =
      ((C : Set (ι → α)).weightDistribution (∑ i, w i) : ℚ) *
        (∏ i, ((N i).card.choose (w i) : ℚ)) := by
    exact_mod_cast hmul
  exact (eq_div_iff hpos.ne').mpr hmulQ

/-- **Partition Weight Enumerator at minimum distance**: when `∑ i, w i = n - k + 1`,
`A^N(w) = (q - 1) * ∏ i, (N i).card.choose (w i)`. -/
theorem IsNonlinearMDSCode.partitionWeightCount_minDist
    {p : ℕ} {C : Finset (ι → α)} {k : ℕ} (hC : IsNonlinearMDSCode C k) (h0 : 0 ∈ C)
    {N : Fin p → Finset ι} (hN : IsCoordPartition N) (w : Fin p → ℕ)
    (hw : ∑ i, w i = Fintype.card ι - k + 1) :
    partitionWeightCount C N w = (Fintype.card α - 1) * ∏ i, (N i).card.choose (w i) := by
  have hk1 : 1 ≤ k := hC.one_le_dim
  have hkn : k ≤ Fintype.card ι := hC.dim_le_length
  have hle : ∑ i, w i ≤ Fintype.card ι := by omega
  have hpos : 0 < (Fintype.card ι).choose (∑ i, w i) := Nat.choose_pos hle
  have hmul := hC.partitionWeightCount_mul_choose_eq h0 hN w
  rw [hw, hC.weightDistribution_minDist h0, ← hw] at hmul
  have hmul' : partitionWeightCount C N w * (Fintype.card ι).choose (∑ i, w i) =
      ((Fintype.card α - 1) * ∏ i, (N i).card.choose (w i)) *
        (Fintype.card ι).choose (∑ i, w i) := by
    linarith
  exact Nat.eq_of_mul_eq_mul_right hpos hmul'

end PWEMain

end PartitionWeightEnumerator

/-! ### Concrete witnesses -/

section Witnesses

/-- Positive witness: over any finite field `F`, the length-`3` single-parity-check code yields a
concrete nonlinear MDS code of parameter `k = 2`. -/
theorem isNonlinearMDSCode_singleParityCheckCode_fin_three
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    ∃ C : Finset (Fin 3 → F),
      (C : Set (Fin 3 → F)) = singleParityCheckCode F (Fin 3) ∧
      IsNonlinearMDSCode C 2 := by
  have hmds := isMDS_singleParityCheckCode (F := F) (ι := Fin 3) (by simp)
  have hdim := finrank_singleParityCheckCode (R := F) (ι := Fin 3)
  rw [Fintype.card_fin] at hdim
  rw [LinearCode.isMDS_iff_isNonlinearMDSCode, hdim] at hmds
  exact hmds

/-- Negative witness: a singleton code `{x}` in `Fin 2 → Fin 2` is not a nonlinear MDS code for
any parameter `k`. -/
theorem not_isNonlinearMDSCode_singleton_fin_two (x : Fin 2 → Fin 2) (k : ℕ) :
    ¬ IsNonlinearMDSCode ({x} : Finset (Fin 2 → Fin 2)) k := by
  intro hC
  have h2 := hC.two_le_card
  simp at h2

end Witnesses

end InformationTheory
