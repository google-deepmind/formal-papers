module

public import PaperLib.InformationTheory.Coding.SingletonBound

import Mathlib.Data.ZMod.Defs
import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance

/-!
# Nonlinear MDS Codes and Singleton Characterizations

This module defines the general (nonlinear) Maximum Distance Separable (MDS) property
`Coding.IsMDSCode` over arbitrary finite coordinate types and possibly infinite dependent
alphabets, and develops its distance bounds, symmetries, cardinality formulas, Singleton
characterizations, equivalence with linear MDS codes, alphabet-uniformity theorem, and
$\mathbb{F}_3$ witnesses.

## Main declarations

* `Coding.IsMDSCode`, `Coding.isMDSCode_def`, `Coding.isMDSCode_iff`,
  `Coding.IsMDSCode.le_card`, `Coding.IsMDSCode.dist_ge`, `Coding.IsMDSCode.le_hammingMinDist`,
  `Coding.isMDSCode_zero`, `Coding.isMDSCode_univ`, `Coding.IsMDSCode.reindex`,
  `Coding.IsMDSCode.image_symbolEquiv`.
* `Coding.IsMDSCode.restrictEquiv`, `Coding.IsMDSCode.equiv_restrict`,
  `Coding.IsMDSCode.ncard_eq_prod`, `Coding.IsMDSCode.ncard_eq_pow`,
  `Coding.IsMDSCode.hammingMinDist_eq`, `Coding.isMDSCode_iff_ncard_eq`,
  `Coding.isMDSCode_iff_ncard_eq_of_hammingMinDist`.
* `Coding.isMDS_iff_isMDSCode`, `Coding.IsMDSCode.isMDS_of_linear`,
  `Coding.IsMDSCode.nonempty_equiv_of_pos_of_lt`.
* `Coding.isMDSCode_fin_two_zmod_three`, `Coding.not_isMDSCode_card_three_fin_two_zmod_three`,
  `Coding.not_isMDSCode_dist_two_card_two_fin_two_zmod_three`.

## References

* Vladimir N. Potapov, *Embedding in MDS codes and Latin cubes*, arXiv:2109.14962 (2021) (source
  licensed under CC BY 4.0).
-/

public section

namespace Coding

open TauCeti

/-! ### Core predicate, distance bounds, and symmetry -/

section Core

/-- A code `M ⊆ ∀ i, α i` on a finite coordinate set `ι` is an **MDS code** of parameter `t`
(corresponding to minimum distance `t + 1` when nontrivial) if `t ≤ Fintype.card ι` and every
tuple on a subset `s` of `Fintype.card ι - t` coordinates (`sᶜ.ncard = t`) extends uniquely to a
codeword in `M`. -/
def IsMDSCode (t : ℕ) {ι : Type*} {α : ι → Type*} [Fintype ι] (M : Set (∀ i, α i)) : Prop :=
  t ≤ Fintype.card ι ∧
    ∀ s : Set ι, sᶜ.ncard = t → ∀ y : ∀ i : s, α i,
      ∃! x : ∀ i, α i, x ∈ M ∧ ∀ i : s, x i = y i

/-- Definitional expansion of `Coding.IsMDSCode`. -/
theorem isMDSCode_def (t : ℕ) {ι : Type*} {α : ι → Type*} [Fintype ι]
    (M : Set (∀ i, α i)) :
    IsMDSCode t M = (t ≤ Fintype.card ι ∧
      ∀ s : Set ι, sᶜ.ncard = t → ∀ y : ∀ i : s, α i,
        ∃! x : ∀ i, α i, x ∈ M ∧ ∀ i : s, x i = y i) :=
  (rfl)

/-- Characterization of `Coding.IsMDSCode` by coordinate-restriction unique extension. -/
@[simp, grind =]
theorem isMDSCode_iff (t : ℕ) {ι : Type*} {α : ι → Type*} [Fintype ι]
    (M : Set (∀ i, α i)) :
    IsMDSCode t M ↔ t ≤ Fintype.card ι ∧
      ∀ s : Set ι, sᶜ.ncard = t → ∀ y : ∀ i : s, α i,
        ∃! x : ∀ i, α i, x ∈ M ∧ ∀ i : s, x i = y i :=
  Iff.rfl

/-- An MDS code parameter `t` never exceeds the block length `Fintype.card ι`. -/
theorem IsMDSCode.le_card {t : ℕ} {ι : Type*} {α : ι → Type*} [Fintype ι]
    {M : Set (∀ i, α i)} (h : IsMDSCode t M) : t ≤ Fintype.card ι :=
  h.1

private lemma exists_compl_ncard_eq {ι : Type*} [Fintype ι] {t : ℕ} (ht : t ≤ Fintype.card ι) :
    ∃ s : Set ι, sᶜ.ncard = t := by
  have hk : Fintype.card ι - t ≤ (Set.univ : Set ι).ncard := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    omega
  obtain ⟨s, -, hs⟩ := Set.exists_subset_card_eq hk
  have hsum := Set.ncard_add_ncard_compl s
  rw [Nat.card_eq_fintype_card, hs] at hsum
  exact ⟨s, by omega⟩

/-- Distinct codewords in an `IsMDSCode t M` code lie at Hamming distance at least `t + 1`. -/
theorem IsMDSCode.dist_ge {t : ℕ} {ι : Type*} {α : ι → Type*} [Fintype ι]
    [∀ i, DecidableEq (α i)] {M : Set (∀ i, α i)} (h : IsMDSCode t M) :
    ∀ x ∈ M, ∀ y ∈ M, x ≠ y → t + 1 ≤ hammingDist x y := by
  intro x hx y hy hxy
  by_contra hlt
  let d : Set ι := {i | x i ≠ y i}
  have hd : d.ncard ≤ t := by
    rw [← hammingDist_eq_ncard_setOf_ne]
    omega
  have hdc : Fintype.card ι - t ≤ dᶜ.ncard := by
    have hsum := Set.ncard_add_ncard_compl d
    rw [Nat.card_eq_fintype_card] at hsum
    have hle := h.le_card
    omega
  obtain ⟨s, hs_sub, hs_card⟩ := Set.exists_subset_card_eq hdc
  have hsc : sᶜ.ncard = t := by
    have hsum := Set.ncard_add_ncard_compl s
    rw [Nat.card_eq_fintype_card, hs_card] at hsum
    have hle := h.le_card
    omega
  let z : ∀ i : s, α i := fun i ↦ x i
  have hyz : ∀ i : s, y i = z i := by
    intro i
    by_contra hne
    exact hs_sub i.property (Ne.symm hne)
  obtain ⟨w, -, hw_uniq⟩ := h.2 s hsc z
  exact hxy ((hw_uniq x ⟨hx, fun _ ↦ rfl⟩).trans (hw_uniq y ⟨hy, hyz⟩).symm)

/-- A nontrivial `IsMDSCode t M` code has minimum Hamming distance at least `t + 1`. -/
theorem IsMDSCode.le_hammingMinDist {t : ℕ} {ι : Type*} {α : ι → Type*} [Fintype ι]
    [∀ i, DecidableEq (α i)] {M : Set (∀ i, α i)} (h : IsMDSCode t M) (hM : M.Nontrivial) :
    t + 1 ≤ M.hammingMinDist :=
  (Set.le_hammingMinDist_iff hM).mpr h.dist_ge

/-- A code has MDS parameter `0` if and only if it is the entire ambient word space `Set.univ`. -/
theorem isMDSCode_zero {ι : Type*} {α : ι → Type*} [Fintype ι] (M : Set (∀ i, α i)) :
    IsMDSCode 0 M ↔ M = Set.univ := by
  constructor
  · intro h
    ext x
    simp only [Set.mem_univ, iff_true]
    have hsc : (Set.univ : Set ι)ᶜ.ncard = 0 := by simp
    obtain ⟨w, ⟨hwM, hw_eq⟩, _⟩ := h.2 Set.univ hsc (fun i ↦ x i)
    have hwx : w = x := funext fun i ↦ hw_eq ⟨i, Set.mem_univ i⟩
    exact hwx ▸ hwM
  · rintro rfl
    refine ⟨Nat.zero_le _, fun s hs y ↦ ?_⟩
    have hse : sᶜ = ∅ := (Set.ncard_eq_zero (Set.toFinite sᶜ)).mp hs
    have hsu : s = Set.univ := by
      rw [← compl_compl s, hse, Set.compl_empty]
    refine ⟨fun i ↦ y ⟨i, hsu ▸ Set.mem_univ i⟩, ⟨Set.mem_univ _, fun i ↦ rfl⟩, fun w hw ↦ ?_⟩
    exact funext fun i ↦ hw.2 ⟨i, hsu ▸ Set.mem_univ i⟩

/-- The ambient word space `Set.univ` is always an MDS code with parameter `0`. -/
theorem isMDSCode_univ {ι : Type*} {α : ι → Type*} [Fintype ι] :
    IsMDSCode 0 (Set.univ : Set (∀ i, α i)) :=
  (isMDSCode_zero Set.univ).mpr rfl

/-- Relabeling coordinates along an equivalence `e : κ ≃ ι` preserves `IsMDSCode`. -/
theorem IsMDSCode.reindex {t : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    {α : ι → Type*} {M : Set (∀ i, α i)} (h : IsMDSCode t M) (e : κ ≃ ι) :
    IsMDSCode t ((fun x k ↦ x (e k)) '' M) := by
  refine ⟨(Fintype.card_congr e).symm ▸ h.1, fun s hs y ↦ ?_⟩
  let s' : Set ι := e '' s
  have hsc' : (s')ᶜ.ncard = t := by
    have hceq : (s')ᶜ = e '' sᶜ := (Equiv.image_compl e s).symm
    rw [hceq, Set.ncard_image_of_injective _ e.injective, hs]
  let e_s : s ≃ s' :=
    { toFun k := ⟨e k.val, Set.mem_image_of_mem e k.property⟩
      invFun i := ⟨e.symm i.val, by
        rcases i.property with ⟨k, hk, hki⟩
        simpa [← hki] using hk⟩
      left_inv k := Subtype.ext (e.symm_apply_apply k.val)
      right_inv i := Subtype.ext (e.apply_symm_apply i.val) }
  let y' : ∀ i : s', α i := fun i ↦
    (congrArg (fun j ↦ j.val) (e_s.right_inv i)) ▸ y (e_s.symm i)
  have hy'_apply : ∀ k : s, y' (e_s k) = y k := by
    intro k
    dsimp [y']
    have h1 : e_s.symm (e_s k) = k := e_s.left_inv k
    refine eq_of_heq ((eqRec_heq _ _).trans ?_)
    rw [h1]
  obtain ⟨x, ⟨hxM, hxy⟩, hx_uniq⟩ := h.2 s' hsc' y'
  refine ⟨fun k ↦ x (e k), ⟨⟨x, hxM, rfl⟩, fun k ↦ ?_⟩, ?_⟩
  · exact (hxy (e_s k)).trans (hy'_apply k)
  · rintro z ⟨⟨x', hx'M, rfl⟩, hz⟩
    have hx' : x' = x := hx_uniq x' ⟨hx'M, fun i ↦ ?_⟩
    · subst hx'; rfl
    · have hk := hz (e_s.symm i)
      have hi : e (e_s.symm i).val = i.val := congrArg Subtype.val (e_s.right_inv i)
      dsimp [y']
      refine eq_of_heq (HEq.trans ?_ (eqRec_heq _ _).symm)
      rw [← hk]
      exact (congr_arg_heq x' hi).symm

/-- Applying coordinatewise symbol bijections `σ : ∀ i, α i ≃ β i` preserves `IsMDSCode`. -/
theorem IsMDSCode.image_symbolEquiv {t : ℕ} {ι : Type*} {α β : ι → Type*} [Fintype ι]
    {M : Set (∀ i, α i)} (h : IsMDSCode t M) (σ : ∀ i, α i ≃ β i) :
    IsMDSCode t ((fun x i ↦ σ i (x i)) '' M) := by
  refine ⟨h.1, fun s hs y ↦ ?_⟩
  let y' : ∀ i : s, α i := fun i ↦ (σ i.val).symm (y i)
  obtain ⟨x, ⟨hxM, hxy⟩, hx_uniq⟩ := h.2 s hs y'
  refine ⟨fun i ↦ σ i (x i), ⟨⟨x, hxM, rfl⟩, fun i ↦ ?_⟩, ?_⟩
  · simp [hxy i, y']
  · rintro z ⟨⟨x', hx'M, rfl⟩, hz⟩
    have hx' : x' = x := hx_uniq x' ⟨hx'M, fun i ↦ by simp [y', ← hz i]⟩
    subst hx'; rfl

end Core

/-! ### Cardinality formulas, Singleton characterization, and linear equivalence -/

section CardinalityAndLinear

/-- Restriction to `Fintype.card ι - t` coordinates gives a bijection `M ≃ ∀ i : s, α i`
for any `IsMDSCode t M` code. -/
noncomputable def IsMDSCode.restrictEquiv {t : ℕ} {ι : Type*} {α : ι → Type*} [Fintype ι]
    {M : Set (∀ i, α i)} (h : IsMDSCode t M) {s : Set ι} (hs : sᶜ.ncard = t) :
    M ≃ ∀ i : s, α i :=
  Equiv.ofBijective (fun x i ↦ x.val i)
    ⟨fun x₁ x₂ h12 ↦ by
      obtain ⟨w, -, hw⟩ := h.2 s hs (fun i ↦ x₁.val i)
      exact Subtype.ext ((hw x₁.val ⟨x₁.property, fun _ ↦ rfl⟩).trans
        (hw x₂.val ⟨x₂.property, fun i ↦ (congrFun h12 i).symm⟩).symm),
    fun y ↦ by
      obtain ⟨x, ⟨hxM, hxy⟩, _⟩ := h.2 s hs y
      exact ⟨⟨x, hxM⟩, funext hxy⟩⟩

@[simp]
theorem IsMDSCode.restrictEquiv_apply {t : ℕ} {ι : Type*} {α : ι → Type*} [Fintype ι]
    {M : Set (∀ i, α i)} (h : IsMDSCode t M) {s : Set ι} (hs : sᶜ.ncard = t) (x : M) (i : s) :
    h.restrictEquiv hs x i = x.val i :=
  (rfl)

@[simp]
theorem IsMDSCode.restrictEquiv_symm_apply {t : ℕ} {ι : Type*} {α : ι → Type*} [Fintype ι]
    {M : Set (∀ i, α i)} (h : IsMDSCode t M) {s : Set ι} (hs : sᶜ.ncard = t)
    (y : ∀ i : s, α i) (i : s) :
    ((h.restrictEquiv hs).symm y : ∀ j, α j) i = y i :=
  congrFun ((h.restrictEquiv hs).apply_symm_apply y) i

/-- Every `IsMDSCode t M` code admits a bijection onto the product word space over any
`(Fintype.card ι - t)`-element retained coordinate set. -/
theorem IsMDSCode.equiv_restrict {t : ℕ} {ι : Type*} {α : ι → Type*} [Fintype ι]
    {M : Set (∀ i, α i)} (h : IsMDSCode t M) {s : Set ι} (hs : sᶜ.ncard = t) :
    Nonempty (M ≃ ∀ i : s, α i) :=
  ⟨h.restrictEquiv hs⟩

/-- When every alphabet `α i` (`i ∈ s`) on a retained coordinate set `s` with `sᶜ.ncard = t` is
finite, the cardinality of an `IsMDSCode t M` code equals `∏ i : s, Nat.card (α i)`. -/
theorem IsMDSCode.ncard_eq_prod {t : ℕ} {ι : Type*} {α : ι → Type*} [Fintype ι]
    {M : Set (∀ i, α i)} (h : IsMDSCode t M) (s : Set ι) [Fintype s] [∀ i : s, Finite (α i)]
    (hs : sᶜ.ncard = t) :
    M.ncard = ∏ i : s, Nat.card (α i) := by
  have : Finite (∀ i : s, α i) := Pi.finite
  have : Finite M := Finite.of_equiv _ (h.restrictEquiv hs).symm
  rw [← Nat.card_coe_set_eq, Nat.card_congr (h.restrictEquiv hs), Nat.card_pi]

/-- Over a finite uniform alphabet `α`, an `IsMDSCode t M` code has cardinality
`Fintype.card α ^ (Fintype.card ι - t)`. -/
theorem IsMDSCode.ncard_eq_pow {t : ℕ} {ι α : Type*} [Fintype ι] [Fintype α]
    {M : Set (ι → α)} (h : IsMDSCode t M) :
    M.ncard = Fintype.card α ^ (Fintype.card ι - t) := by
  classical
  obtain ⟨s, hs⟩ := exists_compl_ncard_eq h.le_card
  have hsum := Set.ncard_add_ncard_compl s
  rw [Nat.card_eq_fintype_card, hs] at hsum
  have hcards : Fintype.card s = Fintype.card ι - t := by
    rw [Set.fintypeCard_eq_ncard]
    omega
  rw [h.ncard_eq_prod s hs, Finset.prod_const, Finset.card_univ, Nat.card_eq_fintype_card,
    hcards]

/-- For `t < Fintype.card ι` and alphabet size `2 ≤ Fintype.card α`, an `IsMDSCode t M` code
attains exact minimum Hamming distance `t + 1`. -/
theorem IsMDSCode.hammingMinDist_eq {t : ℕ} {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {M : Set (ι → α)} (h : IsMDSCode t M) (ht : t < Fintype.card ι)
    (hα : 2 ≤ Fintype.card α) :
    M.hammingMinDist = t + 1 := by
  have hcard : M.ncard = Fintype.card α ^ (Fintype.card ι - t) := h.ncard_eq_pow
  have hnt : M.Nontrivial := by
    refine (Set.one_lt_ncard (Set.toFinite M)).mp ?_
    rw [hcard]
    have h1 : 1 ≤ Fintype.card ι - t := by omega
    calc 1 < 2 ^ 1 := by omega
      _ ≤ Fintype.card α ^ (Fintype.card ι - t) :=
        (Nat.pow_le_pow_iff_left (by omega)).mpr hα |>.trans (Nat.pow_le_pow_right (by omega) h1)
  have hlb : t + 1 ≤ M.hammingMinDist := h.le_hammingMinDist hnt
  have hub := Set.natCard_le_pow_card_sub_hammingMinDist_add_one hnt
  rw [Nat.card_coe_set_eq, hcard] at hub
  have hexp : Fintype.card ι - t ≤ Fintype.card ι - M.hammingMinDist + 1 :=
    (Nat.pow_le_pow_iff_right (by omega : 1 < Fintype.card α)).mp hub
  have hle_card : M.hammingMinDist ≤ Fintype.card ι := Set.hammingMinDist_le_card
  omega

/-- **Nonlinear Singleton characterization**: a code `M ⊆ ι → α` of pairwise distance at least
`t + 1` (with `t ≤ Fintype.card ι`) is `IsMDSCode t M` if and only if
`M.ncard = Fintype.card α ^ (Fintype.card ι - t)`. -/
theorem isMDSCode_iff_ncard_eq {t : ℕ} {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {M : Set (ι → α)} (ht : t ≤ Fintype.card ι)
    (hdist : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → t + 1 ≤ hammingDist x y) :
    IsMDSCode t M ↔ M.ncard = Fintype.card α ^ (Fintype.card ι - t) := by
  refine ⟨fun h ↦ h.ncard_eq_pow, fun hcard ↦ ⟨ht, fun s hs y ↦ ?_⟩⟩
  classical
  let f : M → (s → α) := fun x i ↦ x.val i
  have hinj : Function.Injective f := by
    intro x₁ x₂ h12
    by_contra hne
    have hval : x₁.val ≠ x₂.val := fun h ↦ hne (Subtype.ext h)
    have hsub : {i | x₁.val i ≠ x₂.val i} ⊆ sᶜ := fun i hi his ↦ hi (congrFun h12 ⟨i, his⟩)
    have hd : hammingDist x₁.val x₂.val ≤ t := by
      rw [hammingDist_eq_ncard_setOf_ne, ← hs]
      exact Set.ncard_le_ncard hsub
    exact absurd (hdist x₁.val x₁.property x₂.val x₂.property hval) (by omega)
  have hsum := Set.ncard_add_ncard_compl s
  rw [Nat.card_eq_fintype_card, hs] at hsum
  have hfeq : Fintype.card M = Fintype.card (s → α) := by
    rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq, hcard, Fintype.card_fun,
      Set.fintypeCard_eq_ncard]
    congr 1
    omega
  obtain ⟨x, hx⟩ := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hfeq⟩ |>.2 y
  exact ⟨x.val, ⟨x.property, fun i ↦ congrFun hx i⟩, fun x' ⟨hx'M, hx'y⟩ ↦
    congrArg Subtype.val (hinj (a₁ := ⟨x', hx'M⟩) (a₂ := x)
      (funext fun i ↦ (hx'y i).trans (congrFun hx i).symm))⟩

/-- **Nonlinear Singleton characterization via `hammingMinDist`**: if `t ≤ Fintype.card ι` and
`t + 1 ≤ M.hammingMinDist`, then `IsMDSCode t M` holds if and only if
`M.ncard = Fintype.card α ^ (Fintype.card ι - t)`. -/
theorem isMDSCode_iff_ncard_eq_of_hammingMinDist {t : ℕ} {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq α] {M : Set (ι → α)} (ht : t ≤ Fintype.card ι)
    (hdist : t + 1 ≤ M.hammingMinDist) :
    IsMDSCode t M ↔ M.ncard = Fintype.card α ^ (Fintype.card ι - t) := by
  have hnt : M.Nontrivial := Set.hammingMinDist_pos_iff.mp (by omega)
  exact isMDSCode_iff_ncard_eq ht ((Set.le_hammingMinDist_iff hnt).mp hdist)

/-- Over an arbitrary field `F` (not necessarily finite), a nonzero linear code `C : LinearCode F ι`
is `IsMDS C` if and only if its underlying set satisfies
`IsMDSCode (Fintype.card ι - Module.finrank F C)`. -/
theorem isMDS_iff_isMDSCode {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} (hC : C ≠ ⊥) :
    IsMDS C ↔ IsMDSCode (Fintype.card ι - Module.finrank F C) (C : Set (ι → F)) := by
  have hle : Module.finrank F C ≤ Fintype.card ι := by
    simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  rw [isMDS_iff_forall_isInformationSet hC, isMDSCode_iff]
  refine ⟨fun h ↦ ⟨Nat.sub_le _ _, fun s hs y ↦ ?_⟩, fun ⟨_, h⟩ s hs ↦ ?_⟩
  · have hsum := Set.ncard_add_ncard_compl s
    rw [Nat.card_eq_fintype_card, hs] at hsum
    obtain ⟨x, hx, hx_uniq⟩ := (isInformationSet_iff_existsUnique C s).mp (h s (by omega)) y
    exact ⟨x.val, ⟨x.property, hx⟩, fun x' ⟨hx'C, hx'y⟩ ↦
      congrArg Subtype.val (hx_uniq ⟨x', hx'C⟩ hx'y)⟩
  · have hsum := Set.ncard_add_ncard_compl s
    rw [Nat.card_eq_fintype_card, hs] at hsum
    refine (isInformationSet_iff_existsUnique C s).mpr fun y ↦ ?_
    obtain ⟨x, ⟨hxC, hxy⟩, hx_uniq⟩ := h s (by omega) y
    exact ⟨⟨x, hxC⟩, hxy, fun x' hx'y ↦ Subtype.ext (hx_uniq x'.val ⟨x'.property, hx'y⟩)⟩

/-- If the underlying set of a nonzero linear code `C : LinearCode F ι` satisfies `IsMDSCode t`,
then `C` is linearly MDS (`IsMDS C`) and `Fintype.card ι - Module.finrank F C = t`. -/
theorem IsMDSCode.isMDS_of_linear {t : ℕ} {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} (hC : C ≠ ⊥) (h : IsMDSCode t (C : Set (ι → F))) :
    IsMDS C ∧ Fintype.card ι - Module.finrank F C = t := by
  obtain ⟨s, hsc⟩ := exists_compl_ncard_eq h.le_card
  have hinfo : IsInformationSet C s := (isInformationSet_iff_existsUnique C s).mpr fun y ↦ by
    obtain ⟨x, ⟨hxC, hxy⟩, hx_uniq⟩ := h.2 s hsc y
    exact ⟨⟨x, hxC⟩, hxy, fun x' hx'y ↦ Subtype.ext (hx_uniq x'.val ⟨x'.property, hx'y⟩)⟩
  have hfin : s.ncard = Module.finrank F C := hinfo.ncard_eq_finrank
  have hsum := Set.ncard_add_ncard_compl s
  rw [Nat.card_eq_fintype_card, hsc, hfin] at hsum
  have ht : Fintype.card ι - Module.finrank F C = t := by omega
  exact ⟨(isMDS_iff_isMDSCode hC).mpr (ht ▸ h), ht⟩

/-- For `1 ≤ t < Fintype.card ι`, every nonempty `IsMDSCode t M` code forces all coordinate
alphabets `α i` to be pairwise equivalent (requiring no finiteness on the alphabets). -/
theorem IsMDSCode.nonempty_equiv_of_pos_of_lt {t : ℕ} {ι : Type*} {α : ι → Type*} [Fintype ι]
    {M : Set (∀ i, α i)} (h : IsMDSCode t M) (ht0 : 1 ≤ t) (htn : t < Fintype.card ι)
    (hM : M.Nonempty) (i j : ι) :
    Nonempty (α i ≃ α j) := by
  by_cases hij : i = j
  · subst hij; exact ⟨Equiv.refl _⟩
  classical
  obtain ⟨x₀, hx₀⟩ := hM
  have h2 : ({i, j} : Set ι).ncard = 2 := Set.ncard_pair hij
  have huc : ({i, j}ᶜ : Set ι).ncard = Fintype.card ι - 2 := by
    have hsum := Set.ncard_add_ncard_compl ({i, j} : Set ι)
    rw [Nat.card_eq_fintype_card, h2] at hsum
    omega
  obtain ⟨r, hr_sub, hr_card⟩ := Set.exists_subset_card_eq
    (show Fintype.card ι - t - 1 ≤ ({i, j}ᶜ : Set ι).ncard by rw [huc]; omega)
  have hir : i ∉ r := fun hi ↦ hr_sub hi (by simp)
  have hjr : j ∉ r := fun hj ↦ hr_sub hj (by simp)
  let s₁ : Set ι := insert i r
  let s₂ : Set ι := insert j r
  have hs₁c : s₁ᶜ.ncard = t := by
    have hsum := Set.ncard_add_ncard_compl s₁
    rw [Nat.card_eq_fintype_card, Set.ncard_insert_of_notMem hir, hr_card] at hsum
    omega
  have hs₂c : s₂ᶜ.ncard = t := by
    have hsum := Set.ncard_add_ncard_compl s₂
    rw [Nat.card_eq_fintype_card, Set.ncard_insert_of_notMem hjr, hr_card] at hsum
    omega
  let y₁ : α i → ∀ k : s₁, α k := fun a k ↦ if hk : k.val = i then hk ▸ a else x₀ k.val
  let y₂ : α j → ∀ k : s₂, α k := fun b k ↦ if hk : k.val = j then hk ▸ b else x₀ k.val
  let φ₁ (a : α i) : ∀ k, α k := Classical.choose (h.2 s₁ hs₁c (y₁ a))
  let φ₂ (b : α j) : ∀ k, α k := Classical.choose (h.2 s₂ hs₂c (y₂ b))
  have hφ₁ (a : α i) : φ₁ a ∈ M ∧ ∀ k : s₁, φ₁ a k = y₁ a k :=
    (Classical.choose_spec (h.2 s₁ hs₁c (y₁ a))).1
  have hφ₁_u (a : α i) : ∀ x, x ∈ M ∧ (∀ k : s₁, x k = y₁ a k) → x = φ₁ a :=
    (Classical.choose_spec (h.2 s₁ hs₁c (y₁ a))).2
  have hφ₂ (b : α j) : φ₂ b ∈ M ∧ ∀ k : s₂, φ₂ b k = y₂ b k :=
    (Classical.choose_spec (h.2 s₂ hs₂c (y₂ b))).1
  have hφ₂_u (b : α j) : ∀ x, x ∈ M ∧ (∀ k : s₂, x k = y₂ b k) → x = φ₂ b :=
    (Classical.choose_spec (h.2 s₂ hs₂c (y₂ b))).2
  let f : α i → α j := fun a ↦ φ₁ a j
  let g : α j → α i := fun b ↦ φ₂ b i
  refine ⟨{ toFun := f, invFun := g, left_inv := fun a ↦ ?_, right_inv := fun b ↦ ?_ }⟩
  · have heq : φ₁ a = φ₂ (f a) := hφ₂_u (f a) (φ₁ a) ⟨(hφ₁ a).1, fun k ↦ by
      by_cases hkj : k.val = j
      · dsimp only [y₂, f]
        simp only [hkj, ↓reduceDIte]
        exact eq_of_heq ((congr_arg_heq (φ₁ a) hkj).trans (eqRec_heq _ _).symm)
      · have hkr : k.val ∈ r := (Set.mem_insert_iff.mp k.property).resolve_left hkj
        have hki : k.val ≠ i := fun h ↦ hir (h ▸ hkr)
        have h1 := (hφ₁ a).2 ⟨k.val, Set.mem_insert_of_mem _ hkr⟩
        simp only [y₁, y₂, hki, hkj, ↓reduceDIte] at h1 ⊢
        exact h1⟩
    have hi := congrFun heq i
    have h1 := (hφ₁ a).2 ⟨i, Set.mem_insert i r⟩
    simp only [y₁, ↓reduceDIte] at h1
    dsimp [g]
    rw [← hi, h1]
  · have heq : φ₂ b = φ₁ (g b) := hφ₁_u (g b) (φ₂ b) ⟨(hφ₂ b).1, fun k ↦ by
      by_cases hki : k.val = i
      · dsimp only [y₁, g]
        simp only [hki, ↓reduceDIte]
        exact eq_of_heq ((congr_arg_heq (φ₂ b) hki).trans (eqRec_heq _ _).symm)
      · have hkr : k.val ∈ r := (Set.mem_insert_iff.mp k.property).resolve_left hki
        have hkj : k.val ≠ j := fun h ↦ hjr (h ▸ hkr)
        have h2 := (hφ₂ b).2 ⟨k.val, Set.mem_insert_of_mem _ hkr⟩
        simp only [y₁, y₂, hki, hkj, ↓reduceDIte] at h2 ⊢
        exact h2⟩
    have hj := congrFun heq j
    have h2 := (hφ₂ b).2 ⟨j, Set.mem_insert j r⟩
    simp only [y₂, ↓reduceDIte] at h2
    dsimp [f]
    rw [← hj, h2]

end CardinalityAndLinear

/-! ### Concrete nonlinear positive, negative, and sharpness witnesses -/

section Witnesses

/-- Positive witness: `{![0, 1], ![1, 0], ![2, 2]} ⊆ Fin 2 → ZMod 3` is a genuinely nonlinear
(`0 ∉ M`) `MDS(1, 2, 3)` code. -/
theorem isMDSCode_fin_two_zmod_three :
    IsMDSCode 1 ({![(0 : ZMod 3), 1], ![1, 0], ![2, 2]} : Set (Fin 2 → ZMod 3)) ∧
      (0 : Fin 2 → ZMod 3) ∉ ({![(0 : ZMod 3), 1], ![1, 0], ![2, 2]} : Set (Fin 2 → ZMod 3)) := by
  let M : Set (Fin 2 → ZMod 3) := {![0, 1], ![1, 0], ![2, 2]}
  have hcard : M.ncard = Fintype.card (ZMod 3) ^ (Fintype.card (Fin 2) - 1) := by
    rw [show M = {![(0 : ZMod 3), 1], ![1, 0], ![2, 2]} from rfl,
      Set.ncard_insert_of_notMem (by decide), Set.ncard_insert_of_notMem (by decide),
      Set.ncard_singleton, ZMod.card, Fintype.card_fin]
    norm_num
  have hdist : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → 1 + 1 ≤ hammingDist x y := by decide
  exact ⟨(isMDSCode_iff_ncard_eq (by decide) hdist).mpr hcard, by decide⟩

/-- Negative / sharpness witness: a code in `Fin 2 → ZMod 3` of Singleton size `3 = 3 ^ (2 - 1)`
that fails to be `IsMDSCode 1` because its minimum distance is `1 < 2`. -/
theorem not_isMDSCode_card_three_fin_two_zmod_three :
    let N : Set (Fin 2 → ZMod 3) := {![0, 0], ![0, 1], ![1, 2]}
    N.ncard = 3 ^ (2 - 1) ∧ N.hammingMinDist = 1 ∧ ¬ IsMDSCode 1 N := by
  intro N
  have hcard : N.ncard = 3 ^ (2 - 1) := by
    rw [Set.ncard_insert_of_notMem (by decide), Set.ncard_insert_of_notMem (by decide),
      Set.ncard_singleton]
    norm_num
  have hnt : N.Nontrivial := ⟨![0, 0], by simp [N], ![0, 1], by simp [N], by decide⟩
  have hpos : 0 < N.hammingMinDist := Set.hammingMinDist_pos_iff.mpr hnt
  have hle : N.hammingMinDist ≤ 1 := by
    have hd : hammingDist (![(0 : ZMod 3), 0]) (![0, 1]) = 1 := by decide
    exact hd ▸ Set.hammingMinDist_le (by simp [N]) (by simp [N]) (by decide)
  have hmin : N.hammingMinDist = 1 := by omega
  have hnmds : ¬ IsMDSCode 1 N := fun h ↦ by
    have hge := h.le_hammingMinDist hnt
    omega
  exact ⟨hcard, hmin, hnmds⟩

/-- Negative / sharpness witness: a two-word code `{0, ![1, 1]}` in `Fin 2 → ZMod 3` of minimum
distance `2` that fails to be `IsMDSCode 1` because its size `2 < 3 = 3 ^ (2 - 1)`. -/
theorem not_isMDSCode_dist_two_card_two_fin_two_zmod_three :
    let N : Set (Fin 2 → ZMod 3) := {0, ![1, 1]}
    N.hammingMinDist = 2 ∧ N.ncard = 2 ∧ ¬ IsMDSCode 1 N := by
  intro N
  have hmin : N.hammingMinDist = 2 := by
    have hd : hammingDist (0 : Fin 2 → ZMod 3) ![1, 1] = 2 := by decide
    simpa [N, Set.hammingMinDist_pair] using hd
  have hcard : N.ncard = 2 := by
    rw [Set.ncard_insert_of_notMem (by decide), Set.ncard_singleton]
  have hnmds : ¬ IsMDSCode 1 N := fun h ↦ by
    have hpow := h.ncard_eq_pow
    rw [Fintype.card_fin, ZMod.card] at hpow
    omega
  exact ⟨hmin, hcard, hnmds⟩

end Witnesses

end Coding
