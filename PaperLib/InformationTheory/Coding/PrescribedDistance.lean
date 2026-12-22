module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.InformationTheory.Hamming

import TauCeti.InformationTheory.Hamming

/-!
# Prescribed-Distance Codes, Hamming Isometries, and the Standard $\{2, 4\}$-Distance Code

This module develops combinatorial infrastructure for codes whose distinct codewords have pairwise
Hamming distances lying in a prescribed set $D \subseteq \mathbb{N}$:

1. **Prescribed-distance codes and extremal cardinality $A_q(n, D)$**:
   `TauCeti.IsPrescribedDistCode` and `TauCeti.maxPrescribedDistCodeCard`, together with
   monotonicity in the distance set and alphabet size, subset heredity, invariance under coordinate
   relabeling and coordinatewise symbol injections, transport across arbitrary finite coordinate
   and alphabet types of sizes `n` and `q`, attainment by a code in `Fin n → Fin q`, and an
   exact extremal characterization (`maxPrescribedDistCodeCard_eq_iff`).
2. **Hamming isometries and zero-word / indicator normalization**:
   `TauCeti.hammingIsometry` combining a coordinate bijection `e : κ ≃ ι` with coordinatewise
   alphabet bijections `σ : κ → α ≃ β`, its distance-preservation and code-preservation API,
   normalization of any nonempty prescribed-distance code to contain the zero word `0`, and
   simultaneous normalization placing `0` and any chosen weight-`k` codeword onto `0` and the
   indicator word `fun i ↦ if i ∈ S then a else 0` of a prescribed `k`-element subset `S`.
3. **Standard $\{2, 4\}$-distance code construction**:
   `TauCeti.stdTwoFourCode`, consisting of the zero word together with all weight-`2` indicator
   words with a fixed nonzero symbol `a`, its distance membership in `{2, 4}`, its exact size
   `1 + (Fintype.card ι).choose 2`, the resulting general lower bound
   `1 + n.choose 2 ≤ maxPrescribedDistCodeCard q n {2, 4}` for `2 ≤ q`, and concrete positive
   and negative `[Nontrivial]` witnesses on `Fin 4 → Fin 3`.

## Main declarations

* `TauCeti.IsPrescribedDistCode`, `TauCeti.isPrescribedDistCode_def`,
  `TauCeti.isPrescribedDistCode_iff`, `TauCeti.isPrescribedDistCode_empty`,
  `TauCeti.isPrescribedDistCode_singleton`, `TauCeti.IsPrescribedDistCode.mono`,
  `TauCeti.IsPrescribedDistCode.subset`, `TauCeti.IsPrescribedDistCode.image_coordEquiv`,
  `TauCeti.IsPrescribedDistCode.image_symbolInj`.
* `TauCeti.maxPrescribedDistCodeCard`, `TauCeti.maxPrescribedDistCodeCard_def`,
  `TauCeti.IsPrescribedDistCode.card_le_maxPrescribedDistCodeCard_fin`,
  `TauCeti.IsPrescribedDistCode.card_le_maxPrescribedDistCodeCard`,
  `TauCeti.exists_isPrescribedDistCode_card_eq_maxPrescribedDistCodeCard`,
  `TauCeti.maxPrescribedDistCodeCard_eq_iff`,
  `TauCeti.maxPrescribedDistCodeCard_mono_alphabet`,
  `TauCeti.maxPrescribedDistCodeCard_mono_dist`.
* `TauCeti.hammingIsometry`, `TauCeti.hammingIsometry_apply`,
  `TauCeti.hammingIsometry_symm_apply`, `TauCeti.hammingIsometry_refl`,
  `TauCeti.hammingIsometry_trans`, `TauCeti.hammingDist_hammingIsometry`,
  `TauCeti.hammingNorm_hammingIsometry`, `TauCeti.IsPrescribedDistCode.image_hammingIsometry`,
  `TauCeti.card_image_hammingIsometry`,
  `TauCeti.exists_zero_mem_isPrescribedDistCode_card_eq`,
  `TauCeti.exists_zero_mem_and_indicator_mem_card_eq`.
* `TauCeti.stdTwoFourCode`, `TauCeti.stdTwoFourCode_def`, `TauCeti.mem_stdTwoFourCode`,
  `TauCeti.zero_mem_stdTwoFourCode`, `TauCeti.isPrescribedDistCode_stdTwoFourCode`,
  `TauCeti.card_stdTwoFourCode`, `TauCeti.one_add_choose_two_le_maxPrescribedDistCodeCard`,
  `TauCeti.isPrescribedDistCode_stdTwoFourCode_fin_four_fin_three`,
  `TauCeti.not_isPrescribedDistCode_pair_fin_four_fin_three`.

## References

* Krishna Gopal Benerjee, Adrish Banerjee, *Bounds on Size of Homopolymer Free Codes*,
  arXiv:2305.10741 (2023) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace TauCeti

/-! ### Prescribed-distance codes and extremal cardinality -/

section PrescribedDistance

variable {ι α : Type*} [Fintype ι] [DecidableEq α]

/-- A finite code `C ⊆ ι → α` is a `D`-distance (prescribed-distance) code if every pair of
distinct codewords in `C` has Hamming distance belonging to `D`. -/
def IsPrescribedDistCode (D : Set ℕ) (C : Finset (ι → α)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → hammingDist x y ∈ D

/-- Definitional expansion of `TauCeti.IsPrescribedDistCode`. -/
theorem isPrescribedDistCode_def (D : Set ℕ) (C : Finset (ι → α)) :
    IsPrescribedDistCode D C = (∀ x ∈ C, ∀ y ∈ C, x ≠ y → hammingDist x y ∈ D) := by
  rfl

/-- Equivalence characterization of `IsPrescribedDistCode D C`: every pair of distinct codewords
in `C` has Hamming distance in `D`. -/
@[simp, grind =]
theorem isPrescribedDistCode_iff {D : Set ℕ} {C : Finset (ι → α)} :
    IsPrescribedDistCode D C ↔ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → hammingDist x y ∈ D :=
  Iff.rfl

/-- The empty code is vacuously a `D`-distance code for every distance set `D`. -/
theorem isPrescribedDistCode_empty (D : Set ℕ) :
    IsPrescribedDistCode D (∅ : Finset (ι → α)) := by
  simp

/-- Every singleton code is vacuously a `D`-distance code for every distance set `D`. -/
theorem isPrescribedDistCode_singleton (D : Set ℕ) (x : ι → α) :
    IsPrescribedDistCode D ({x} : Finset (ι → α)) := by
  simp

/-- Enlarging the allowed distance set preserves `IsPrescribedDistCode`. -/
theorem IsPrescribedDistCode.mono {D₁ D₂ : Set ℕ} {C : Finset (ι → α)}
    (hC : IsPrescribedDistCode D₁ C) (hD : D₁ ⊆ D₂) : IsPrescribedDistCode D₂ C :=
  fun x hx y hy hne ↦ hD (hC x hx y hy hne)

/-- Every subcode of a `D`-distance code is a `D`-distance code. -/
theorem IsPrescribedDistCode.subset {D : Set ℕ} {C₁ C₂ : Finset (ι → α)}
    (hC : IsPrescribedDistCode D C₂) (hsub : C₁ ⊆ C₂) : IsPrescribedDistCode D C₁ :=
  fun x hx y hy hne ↦ hC x (hsub hx) y (hsub hy) hne

/-- Relabeling coordinates along an equivalence `e : κ ≃ ι` preserves
`IsPrescribedDistCode D`. -/
theorem IsPrescribedDistCode.image_coordEquiv {κ : Type*} [Fintype κ]
    {D : Set ℕ} {C : Finset (ι → α)} (hC : IsPrescribedDistCode D C) (e : κ ≃ ι) :
    IsPrescribedDistCode D (C.image fun x ↦ x ∘ e) := by
  intro u hu v hv hne
  rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
  rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
  have hxy : x ≠ y := fun h ↦ hne (congrArg (· ∘ e) h)
  rw [Equiv.hammingDist_comp e x y]
  exact hC x hx y hy hxy

/-- Applying coordinatewise symbol injections `f : ι → α → β` preserves
`IsPrescribedDistCode D`. -/
theorem IsPrescribedDistCode.image_symbolInj {β : Type*} [DecidableEq β]
    {D : Set ℕ} {C : Finset (ι → α)} (hC : IsPrescribedDistCode D C)
    (f : ι → α → β) (hf : ∀ i, Function.Injective (f i)) :
    IsPrescribedDistCode D (C.image fun x i ↦ f i (x i)) := by
  intro u hu v hv hne
  rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
  rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
  have hxy : x ≠ y := fun h ↦ hne (by subst h; rfl)
  rw [hammingDist_comp f hf]
  exact hC x hx y hy hxy

end PrescribedDistance

section ExtremalSize

/-- The extremal cardinality $A_q(n, D)$ of a `D`-distance code of block length `n` over an
alphabet of size `q`, defined as the maximum cardinality of a `D`-distance code in
`Fin n → Fin q`. -/
noncomputable def maxPrescribedDistCodeCard (q n : ℕ) (D : Set ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun C : Finset (Fin n → Fin q) ↦ IsPrescribedDistCode D C).sup
    Finset.card

/-- Definitional expansion of `TauCeti.maxPrescribedDistCodeCard` for any `DecidablePred` instance
on `IsPrescribedDistCode D`. -/
theorem maxPrescribedDistCodeCard_def (q n : ℕ) (D : Set ℕ)
    [DecidablePred fun C : Finset (Fin n → Fin q) ↦ IsPrescribedDistCode D C] :
    maxPrescribedDistCodeCard q n D =
      (Finset.univ.filter fun C : Finset (Fin n → Fin q) ↦ IsPrescribedDistCode D C).sup
        Finset.card := by
  unfold maxPrescribedDistCodeCard
  congr 1
  exact Finset.filter_congr_decidable _ _ _

/-- Every `D`-distance code in `Fin n → Fin q` has cardinality at most
`maxPrescribedDistCodeCard q n D`. -/
theorem IsPrescribedDistCode.card_le_maxPrescribedDistCodeCard_fin {q n : ℕ} {D : Set ℕ}
    {C : Finset (Fin n → Fin q)} (hC : IsPrescribedDistCode D C) :
    C.card ≤ maxPrescribedDistCodeCard q n D := by
  classical
  rw [maxPrescribedDistCodeCard_def]
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ C, hC⟩)

/-- Every `D`-distance code in `ι → α` with `Fintype.card ι = n` and `Fintype.card α = q` has
cardinality at most `maxPrescribedDistCodeCard q n D`. -/
theorem IsPrescribedDistCode.card_le_maxPrescribedDistCodeCard {ι α : Type*}
    [Fintype ι] [Fintype α] [DecidableEq α] {q n : ℕ} {D : Set ℕ}
    {C : Finset (ι → α)} (hC : IsPrescribedDistCode D C)
    (hn : Fintype.card ι = n) (hq : Fintype.card α = q) :
    C.card ≤ maxPrescribedDistCodeCard q n D := by
  let e : Fin n ≃ ι := (Fintype.equivFinOfCardEq hn).symm
  let σ : α ≃ Fin q := Fintype.equivFinOfCardEq hq
  let C₁ : Finset (Fin n → α) := C.image fun x ↦ x ∘ e
  let C₂ : Finset (Fin n → Fin q) := C₁.image fun x i ↦ σ (x i)
  have hC₁ : IsPrescribedDistCode D C₁ := hC.image_coordEquiv e
  have hC₂ : IsPrescribedDistCode D C₂ :=
    hC₁.image_symbolInj (fun _ ↦ σ) (fun _ ↦ σ.injective)
  have hcard₁ : C₁.card = C.card :=
    Finset.card_image_of_injective C e.surjective.injective_comp_right
  have hcard₂ : C₂.card = C₁.card :=
    Finset.card_image_of_injective C₁ fun x y hxy ↦
      funext fun i ↦ σ.injective (congrFun hxy i)
  calc
    C.card = C₂.card := by rw [hcard₂, hcard₁]
    _ ≤ maxPrescribedDistCodeCard q n D := hC₂.card_le_maxPrescribedDistCodeCard_fin

/-- The extremal cardinality `maxPrescribedDistCodeCard q n D` is attained by some `D`-distance
code in `Fin n → Fin q`. -/
theorem exists_isPrescribedDistCode_card_eq_maxPrescribedDistCodeCard (q n : ℕ) (D : Set ℕ) :
    ∃ C : Finset (Fin n → Fin q),
      IsPrescribedDistCode D C ∧ C.card = maxPrescribedDistCodeCard q n D := by
  classical
  let S : Finset (Finset (Fin n → Fin q)) :=
    Finset.univ.filter fun C : Finset (Fin n → Fin q) ↦ IsPrescribedDistCode D C
  have hne : S.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isPrescribedDistCode_empty D⟩⟩
  obtain ⟨C, hCS, hsup⟩ := Finset.exists_mem_eq_sup S hne Finset.card
  refine ⟨C, (Finset.mem_filter.mp hCS).2, ?_⟩
  rw [maxPrescribedDistCodeCard_def]
  exact hsup.symm

/-- Extremal characterization of `maxPrescribedDistCodeCard q n D = M`: attainment by a
`D`-distance code of size `M` together with the universal upper bound `≤ M`. -/
theorem maxPrescribedDistCodeCard_eq_iff (q n : ℕ) (D : Set ℕ) (M : ℕ) :
    maxPrescribedDistCodeCard q n D = M ↔
      (∃ C : Finset (Fin n → Fin q), IsPrescribedDistCode D C ∧ C.card = M) ∧
      (∀ C : Finset (Fin n → Fin q), IsPrescribedDistCode D C → C.card ≤ M) := by
  constructor
  · rintro rfl
    exact ⟨exists_isPrescribedDistCode_card_eq_maxPrescribedDistCodeCard q n D,
      fun _ hC ↦ hC.card_le_maxPrescribedDistCodeCard_fin⟩
  · rintro ⟨⟨C, hC, hcard⟩, hub⟩
    obtain ⟨C₀, hC₀, hcard₀⟩ :=
      exists_isPrescribedDistCode_card_eq_maxPrescribedDistCodeCard q n D
    exact le_antisymm
      (hcard₀ ▸ hub C₀ hC₀) (hcard ▸ hC.card_le_maxPrescribedDistCodeCard_fin)

/-- The extremal code size `maxPrescribedDistCodeCard q n D` is monotone in the alphabet size
`q`. -/
theorem maxPrescribedDistCodeCard_mono_alphabet {q r : ℕ} (hqr : q ≤ r) (n : ℕ)
    (D : Set ℕ) :
    maxPrescribedDistCodeCard q n D ≤ maxPrescribedDistCodeCard r n D := by
  obtain ⟨C, hC, hcard⟩ :=
    exists_isPrescribedDistCode_card_eq_maxPrescribedDistCodeCard q n D
  let C' : Finset (Fin n → Fin r) := C.image fun x i ↦ Fin.castLE hqr (x i)
  have hC' : IsPrescribedDistCode D C' :=
    hC.image_symbolInj (fun _ ↦ Fin.castLE hqr) (fun _ ↦ Fin.castLE_injective hqr)
  have hcard' : C'.card = C.card :=
    Finset.card_image_of_injective C fun x y hxy ↦
      funext fun i ↦ Fin.castLE_injective hqr (congrFun hxy i)
  calc
    maxPrescribedDistCodeCard q n D = C.card := hcard.symm
    _ = C'.card := hcard'.symm
    _ ≤ maxPrescribedDistCodeCard r n D := hC'.card_le_maxPrescribedDistCodeCard_fin

/-- The extremal code size `maxPrescribedDistCodeCard q n D` is monotone in the allowed distance
set `D`. -/
theorem maxPrescribedDistCodeCard_mono_dist (q n : ℕ) {D₁ D₂ : Set ℕ} (hD : D₁ ⊆ D₂) :
    maxPrescribedDistCodeCard q n D₁ ≤ maxPrescribedDistCodeCard q n D₂ := by
  obtain ⟨C, hC, hcard⟩ :=
    exists_isPrescribedDistCode_card_eq_maxPrescribedDistCodeCard q n D₁
  exact hcard ▸ (hC.mono hD).card_le_maxPrescribedDistCodeCard_fin

end ExtremalSize

/-! ### Hamming isometries and zero-word normalization -/

section HammingIsometry

/-- The Hamming isometry `(ι → α) ≃ (κ → β)` induced by a coordinate bijection `e : κ ≃ ι` and
coordinatewise alphabet bijections `σ : κ → α ≃ β`, mapping `x` to `fun j ↦ σ j (x (e j))`. -/
def hammingIsometry {ι κ α β : Type*} (e : κ ≃ ι) (σ : κ → α ≃ β) :
    (ι → α) ≃ (κ → β) where
  toFun x j := σ j (x (e j))
  invFun y i := (σ (e.symm i)).symm (y (e.symm i))
  left_inv x := by
    ext i
    simp
  right_inv y := by
    ext j
    simp

@[simp, grind =]
theorem hammingIsometry_apply {ι κ α β : Type*} (e : κ ≃ ι) (σ : κ → α ≃ β)
    (x : ι → α) (j : κ) :
    hammingIsometry e σ x j = σ j (x (e j)) :=
  rfl

@[simp, grind =]
theorem hammingIsometry_symm_apply {ι κ α β : Type*} (e : κ ≃ ι) (σ : κ → α ≃ β)
    (y : κ → β) (i : ι) :
    (hammingIsometry e σ).symm y i = (σ (e.symm i)).symm (y (e.symm i)) :=
  rfl

@[simp]
theorem hammingIsometry_refl {ι α : Type*} :
    hammingIsometry (Equiv.refl ι) (fun _ : ι ↦ Equiv.refl α) = Equiv.refl (ι → α) := by
  ext x i
  rfl

/-- Composition of two Hamming isometries is again a Hamming isometry. -/
theorem hammingIsometry_trans {ι κ μ α β γ : Type*}
    (e₁ : κ ≃ ι) (σ₁ : κ → α ≃ β) (e₂ : μ ≃ κ) (σ₂ : μ → β ≃ γ) :
    (hammingIsometry e₁ σ₁).trans (hammingIsometry e₂ σ₂) =
      hammingIsometry (e₂.trans e₁) (fun k ↦ (σ₁ (e₂ k)).trans (σ₂ k)) := by
  ext x k
  rfl

/-- Every `hammingIsometry e σ` preserves Hamming distance between words. -/
@[simp]
theorem hammingDist_hammingIsometry {ι κ α β : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq α] [DecidableEq β]
    (e : κ ≃ ι) (σ : κ → α ≃ β) (x y : ι → α) :
    hammingDist (hammingIsometry e σ x) (hammingIsometry e σ y) = hammingDist x y := by
  calc
    hammingDist (hammingIsometry e σ x) (hammingIsometry e σ y)
        = hammingDist (fun j ↦ σ j ((x ∘ e) j)) (fun j ↦ σ j ((y ∘ e) j)) := rfl
    _ = hammingDist (x ∘ e) (y ∘ e) :=
        hammingDist_comp (fun j ↦ σ j) (fun j ↦ (σ j).injective)
    _ = hammingDist x y := Equiv.hammingDist_comp e x y

/-- A Hamming isometry whose coordinatewise symbol bijections preserve `0` preserves Hamming
weight. -/
theorem hammingNorm_hammingIsometry {ι κ α β : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq α] [DecidableEq β] [Zero α] [Zero β]
    (e : κ ≃ ι) (σ : κ → α ≃ β) (hσ0 : ∀ j, σ j 0 = 0) (x : ι → α) :
    hammingNorm (hammingIsometry e σ x) = hammingNorm x := by
  have hzero : hammingIsometry e σ (0 : ι → α) = 0 := by
    ext j
    exact hσ0 j
  rw [← hammingDist_zero_right, ← hzero, hammingDist_hammingIsometry, hammingDist_zero_right]

/-- The image of a `D`-distance code under a Hamming isometry is again a `D`-distance code. -/
theorem IsPrescribedDistCode.image_hammingIsometry {ι κ α β : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq α] [DecidableEq β]
    {D : Set ℕ} {C : Finset (ι → α)} (hC : IsPrescribedDistCode D C)
    (e : κ ≃ ι) (σ : κ → α ≃ β) :
    IsPrescribedDistCode D (C.image (hammingIsometry e σ)) := by
  intro u hu v hv hne
  rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
  rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
  have hxy : x ≠ y := fun h ↦ hne (congrArg (hammingIsometry e σ) h)
  rw [hammingDist_hammingIsometry]
  exact hC x hx y hy hxy

/-- The image of a code under a Hamming isometry has the same cardinality as the original code. -/
@[simp]
theorem card_image_hammingIsometry {ι κ α β : Type*} [Fintype κ] [DecidableEq β]
    (C : Finset (ι → α)) (e : κ ≃ ι) (σ : κ → α ≃ β) :
    (C.image (hammingIsometry e σ)).card = C.card :=
  Finset.card_image_of_injective C (hammingIsometry e σ).injective

/-- **Zero-word normalization**: every nonempty `D`-distance code in `ι → α` (with `0 : α`) is
Hamming-isometric to a `D`-distance code of the same cardinality containing the zero word `0`. -/
theorem exists_zero_mem_isPrescribedDistCode_card_eq {ι α : Type*}
    [Fintype ι] [DecidableEq α] [Zero α] {D : Set ℕ} {C : Finset (ι → α)}
    (hC : IsPrescribedDistCode D C) (hne : C.Nonempty) :
    ∃ C' : Finset (ι → α),
      IsPrescribedDistCode D C' ∧ (0 : ι → α) ∈ C' ∧ C'.card = C.card := by
  obtain ⟨x₀, hx₀⟩ := hne
  let Φ : (ι → α) ≃ (ι → α) :=
    hammingIsometry (Equiv.refl ι) (fun i ↦ Equiv.swap (x₀ i) 0)
  have hΦx₀ : Φ x₀ = 0 := by
    ext i
    simp [Φ]
  refine ⟨C.image Φ, hC.image_hammingIsometry _ _, ?_, card_image_hammingIsometry C _ _⟩
  exact hΦx₀ ▸ Finset.mem_image_of_mem Φ hx₀

/-- **Zero-word and indicator normalization**: if a `D`-distance code `C` contains `0` and a word
`z` of Hamming weight `k`, then for any `k`-element subset `S ⊆ ι` and any nonzero symbol
`a ≠ 0`, there exists a Hamming-isometric `D`-distance code `C'` of the same cardinality
containing both `0` and the indicator word `fun i ↦ if i ∈ S then a else 0`. -/
theorem exists_zero_mem_and_indicator_mem_card_eq {ι α : Type*}
    [Fintype ι] [DecidableEq ι] [DecidableEq α] [Zero α] {D : Set ℕ} {C : Finset (ι → α)}
    (hC : IsPrescribedDistCode D C) (h0 : (0 : ι → α) ∈ C) {z : ι → α} (hz : z ∈ C)
    {k : ℕ} (hwt : hammingNorm z = k) {S : Finset ι} (hS : S.card = k) {a : α} (ha : a ≠ 0) :
    ∃ C' : Finset (ι → α),
      IsPrescribedDistCode D C' ∧ (0 : ι → α) ∈ C' ∧
      (fun i ↦ if i ∈ S then a else 0) ∈ C' ∧ C'.card = C.card := by
  let T : Finset ι := Finset.univ.filter fun i ↦ z i ≠ 0
  have hT_card : T.card = k := hwt
  have hST_card : Fintype.card {i : ι // i ∈ S} = Fintype.card {i : ι // i ∈ T} := by
    simp [Fintype.card_coe, hS, hT_card]
  have hST_compl_card : Fintype.card {i : ι // i ∉ S} = Fintype.card {i : ι // i ∉ T} := by
    have h1 : Fintype.card {i : ι // i ∉ S} = Sᶜ.card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ by simp)
    have h2 : Fintype.card {i : ι // i ∉ T} = Tᶜ.card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ by simp)
    rw [h1, h2, Finset.card_compl, Finset.card_compl, hS, hT_card]
  let e₁ : {i : ι // i ∈ S} ≃ {i : ι // i ∈ T} := Fintype.equivOfCardEq hST_card
  let e₂ : {i : ι // i ∉ S} ≃ {i : ι // i ∉ T} := Fintype.equivOfCardEq hST_compl_card
  let e : ι ≃ ι :=
    (Equiv.sumCompl (· ∈ S)).symm.trans
      ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ T)))
  have he_mem : ∀ i : ι, i ∈ S → e i ∈ T := fun i hi ↦ by
    change
      (Equiv.sumCompl (· ∈ T)) ((Equiv.sumCongr e₁ e₂) ((Equiv.sumCompl (· ∈ S)).symm i)) ∈ T
    rw [Equiv.sumCompl_symm_apply_of_pos hi]
    exact (e₁ ⟨i, hi⟩).property
  have he_notMem : ∀ i : ι, i ∉ S → e i ∉ T := fun i hi ↦ by
    change
      (Equiv.sumCompl (· ∈ T)) ((Equiv.sumCongr e₁ e₂) ((Equiv.sumCompl (· ∈ S)).symm i)) ∉ T
    rw [Equiv.sumCompl_symm_apply_of_neg hi]
    exact (e₂ ⟨i, hi⟩).property
  let σ : ι → α ≃ α := fun i ↦ if i ∈ S then Equiv.swap (z (e i)) a else Equiv.refl α
  let Φ : (ι → α) ≃ (ι → α) := hammingIsometry e σ
  have hΦ0 : Φ 0 = 0 := by
    ext i
    simp only [Φ, hammingIsometry_apply, Pi.zero_apply, σ]
    split_ifs with hi
    · have hze : z (e i) ≠ 0 := (Finset.mem_filter.mp (he_mem i hi)).2
      exact Equiv.swap_apply_of_ne_of_ne hze.symm ha.symm
    · rfl
  have hΦz : Φ z = fun i ↦ if i ∈ S then a else 0 := by
    ext i
    simp only [Φ, hammingIsometry_apply, σ]
    split_ifs with hi
    · exact Equiv.swap_apply_left (z (e i)) a
    · have hze : e i ∉ T := he_notMem i hi
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hze
      exact hze
  refine ⟨C.image Φ, hC.image_hammingIsometry e σ, ?_, ?_, card_image_hammingIsometry C e σ⟩
  · exact hΦ0 ▸ Finset.mem_image_of_mem Φ h0
  · exact hΦz ▸ Finset.mem_image_of_mem Φ hz

end HammingIsometry

/-! ### Standard $\{2, 4\}$-distance code construction -/

private lemma indicator_injective_of_ne_zero {ι α : Type*} [DecidableEq ι] [Zero α]
    {a : α} (ha : a ≠ 0) :
    Function.Injective (fun p : Finset ι ↦ fun i : ι ↦ if i ∈ p then a else 0) := by
  intro p q hpq
  ext i
  have hi := congrFun hpq i
  by_cases hp : i ∈ p <;> by_cases hq : i ∈ q <;> simp [hp, hq, ha, ha.symm] at hi ⊢

section StandardTwoFourCode

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Zero α] [DecidableEq α]

/-- The standard $\{2, 4\}$-distance code with symbol `a : α`, consisting of the zero word `0`
together with all weight-`2` indicator words `fun i ↦ if i ∈ p then a else 0` indexed by
`2`-element subsets `p ⊆ ι`. -/
def stdTwoFourCode (a : α) : Finset (ι → α) :=
  insert (0 : ι → α) ((Finset.univ.powersetCard 2).image fun p i ↦ if i ∈ p then a else 0)

/-- Definitional expansion of `TauCeti.stdTwoFourCode`. -/
theorem stdTwoFourCode_def (a : α) :
    stdTwoFourCode (ι := ι) a =
      insert (0 : ι → α)
        ((Finset.univ.powersetCard 2).image fun p i ↦ if i ∈ p then a else 0) := by
  rfl

/-- Membership characterization of `stdTwoFourCode a`: either the zero word or the `a`-indicator
of a `2`-element subset of `ι`. -/
@[simp, grind =]
theorem mem_stdTwoFourCode {a : α} {x : ι → α} :
    x ∈ stdTwoFourCode (ι := ι) a ↔
      x = 0 ∨ ∃ p : Finset ι, p.card = 2 ∧ x = fun i ↦ if i ∈ p then a else 0 := by
  rw [stdTwoFourCode_def, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro (rfl | ⟨p, hp, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨p, (Finset.mem_powersetCard.mp hp).2, rfl⟩
  · rintro (rfl | ⟨p, hp, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨p, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ p, hp⟩, rfl⟩

/-- The zero word belongs to `stdTwoFourCode a`. -/
theorem zero_mem_stdTwoFourCode (a : α) : (0 : ι → α) ∈ stdTwoFourCode (ι := ι) a :=
  mem_stdTwoFourCode.mpr (Or.inl rfl)

private lemma hammingNorm_indicator_of_ne_zero {a : α} (ha : a ≠ 0) (p : Finset ι) :
    hammingNorm (fun i ↦ if i ∈ p then a else 0) = p.card := by
  have hfilter : (Finset.univ.filter fun i : ι ↦ (if i ∈ p then a else 0) ≠ 0) = p := by
    ext i
    by_cases hi : i ∈ p <;> simp [hi, ha]
  rw [hammingNorm, hfilter]

private lemma hammingDist_indicator_of_ne_zero {a : α} (ha : a ≠ 0) (p q : Finset ι) :
    hammingDist (fun i ↦ if i ∈ p then a else 0) (fun i ↦ if i ∈ q then a else 0) =
      (p \ q).card + (q \ p).card := by
  have hfilter :
      (Finset.univ.filter fun i : ι ↦
          (if i ∈ p then a else 0) ≠ (if i ∈ q then a else 0)) = (p \ q) ∪ (q \ p) := by
    ext i
    by_cases hp : i ∈ p <;> by_cases hq : i ∈ q <;> simp [hp, hq, ha, ha.symm]
  rw [hammingDist, hfilter, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
    (Finset.mem_sdiff.mp hi₁).2 (Finset.mem_sdiff.mp hi₂).1

/-- For every nonzero symbol `a ≠ 0`, `stdTwoFourCode a` is a `{2, 4}`-distance code. -/
theorem isPrescribedDistCode_stdTwoFourCode {a : α} (ha : a ≠ 0) :
    IsPrescribedDistCode {2, 4} (stdTwoFourCode (ι := ι) a) := by
  intro x hx y hy hne
  rcases mem_stdTwoFourCode.mp hx with rfl | ⟨p, hp, rfl⟩
  · rcases mem_stdTwoFourCode.mp hy with rfl | ⟨q, hq, rfl⟩
    · exact absurd rfl hne
    · rw [hammingDist_zero_left, hammingNorm_indicator_of_ne_zero ha, hq]
      simp
  · rcases mem_stdTwoFourCode.mp hy with rfl | ⟨q, hq, rfl⟩
    · rw [hammingDist_zero_right, hammingNorm_indicator_of_ne_zero ha, hp]
      simp
    · have hpq : p ≠ q := fun h ↦ hne (by subst h; rfl)
      have hinter_lt : (p ∩ q).card < 2 := by
        by_contra hge
        push Not at hge
        have hle : (p ∩ q).card ≤ 2 :=
          (Finset.card_le_card Finset.inter_subset_left).trans_eq hp
        have heq_card : (p ∩ q).card = 2 := le_antisymm hle hge
        have hpeq : p ∩ q = p :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (hp.trans heq_card.symm).le
        have hqeq : p ∩ q = q :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (hq.trans heq_card.symm).le
        exact hpq (hpeq.symm.trans hqeq)
      have hdist :
          hammingDist (fun i ↦ if i ∈ p then a else 0) (fun i ↦ if i ∈ q then a else 0) =
            (2 - (p ∩ q).card) + (2 - (p ∩ q).card) := by
        rw [hammingDist_indicator_of_ne_zero ha, Finset.card_sdiff, Finset.card_sdiff,
          Finset.inter_comm q p, hp, hq]
      rw [hdist]
      have hcases : (p ∩ q).card = 0 ∨ (p ∩ q).card = 1 := by omega
      rcases hcases with h0 | h1
      · simp [h0]
      · simp [h1]

/-- For every nonzero symbol `a ≠ 0`, `stdTwoFourCode a` has exact cardinality
`1 + (Fintype.card ι).choose 2`. -/
theorem card_stdTwoFourCode {a : α} (ha : a ≠ 0) :
    (stdTwoFourCode (ι := ι) a).card = 1 + (Fintype.card ι).choose 2 := by
  rw [stdTwoFourCode_def, Finset.card_insert_of_notMem,
    Finset.card_image_of_injective _ (indicator_injective_of_ne_zero ha),
    Finset.card_powersetCard, Finset.card_univ, add_comm]
  intro hmem
  rcases Finset.mem_image.mp hmem with ⟨p, hp, hp0⟩
  have hcard2 : p.card = 2 := (Finset.mem_powersetCard.mp hp).2
  have hwt : hammingNorm (fun i : ι ↦ if i ∈ p then a else 0) = 0 := by
    rw [hp0, hammingNorm_zero]
  rw [hammingNorm_indicator_of_ne_zero ha, hcard2] at hwt
  omega

/-- Lower bound on the extremal $\{2, 4\}$-distance code size: for every alphabet size `q ≥ 2` and
block length `n`, `1 + n.choose 2 ≤ maxPrescribedDistCodeCard q n {2, 4}`. -/
theorem one_add_choose_two_le_maxPrescribedDistCodeCard {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    1 + n.choose 2 ≤ maxPrescribedDistCodeCard q n {2, 4} := by
  have : NeZero q := ⟨by omega⟩
  let a : Fin q := ⟨1, by omega⟩
  have ha : a ≠ 0 := by
    intro h
    have hval : (1 : ℕ) = 0 := congrArg Fin.val h
    omega
  have hcode : IsPrescribedDistCode {2, 4} (stdTwoFourCode (ι := Fin n) a) :=
    isPrescribedDistCode_stdTwoFourCode ha
  have hcard : (stdTwoFourCode (ι := Fin n) a).card = 1 + n.choose 2 := by
    simpa [Fintype.card_fin] using card_stdTwoFourCode (ι := Fin n) ha
  exact hcard ▸ hcode.card_le_maxPrescribedDistCodeCard_fin

/-- **Positive `[Nontrivial]` witness for `IsPrescribedDistCode`**: the standard
`{2, 4}`-distance code `stdTwoFourCode (1 : Fin 3)` in `Fin 4 → Fin 3` satisfies
`IsPrescribedDistCode {2, 4}`. -/
theorem isPrescribedDistCode_stdTwoFourCode_fin_four_fin_three :
    IsPrescribedDistCode {2, 4} (stdTwoFourCode (ι := Fin 4) (1 : Fin 3)) :=
  isPrescribedDistCode_stdTwoFourCode (by decide)

/-- **Negative `[Nontrivial]` witness for `IsPrescribedDistCode`**: the two-word code
`{0, fun i ↦ if i = 0 then 1 else 0}` in `Fin 4 → Fin 3` has pairwise Hamming distance
`1 ∉ {2, 4}`, so it does not satisfy `IsPrescribedDistCode {2, 4}`. -/
theorem not_isPrescribedDistCode_pair_fin_four_fin_three :
    ¬ IsPrescribedDistCode {2, 4}
        ({0, fun i : Fin 4 ↦ if i = 0 then (1 : Fin 3) else 0} : Finset (Fin 4 → Fin 3)) := by
  intro h
  let x : Fin 4 → Fin 3 := fun i ↦ if i = 0 then 1 else 0
  have hne : (0 : Fin 4 → Fin 3) ≠ x := by
    intro heq
    have h0 := congrFun heq 0
    simp [x] at h0
  have hmem : hammingDist (0 : Fin 4 → Fin 3) x ∈ ({2, 4} : Set ℕ) :=
    h 0 (by simp) x (by simp [x]) hne
  have hdist : hammingDist (0 : Fin 4 → Fin 3) x = 1 := by
    have hfilter : (Finset.univ.filter fun i : Fin 4 ↦ x i ≠ 0) = {0} := by
      ext i
      by_cases hi : i = 0 <;> simp [x, hi]
    rw [hammingDist_zero_left, hammingNorm, hfilter, Finset.card_singleton]
  rw [hdist] at hmem
  simp at hmem

end StandardTwoFourCode

end TauCeti
