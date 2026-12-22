module

public import PaperLib.InformationTheory.Coding.DecreasingMonomial.MinimumWeight
public import PaperLib.InformationTheory.Coding.ReedMuller.MinimumWeight

import PaperLib.InformationTheory.Coding.ReedMuller.AffineAction
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.FinCases
import TauCeti.InformationTheory.Coding.Binary.Basic

/-!
# Kasami–Tokura Weight Gap and Flat-Pair Characterization at Weight $1.5 w_{\min}$

This module establishes the Kasami–Tokura minimum-weight gap
`InformationTheory.kasamiTokura_weight_gap` and flat-pair characterization
`InformationTheory.mem_reedMullerCode_and_two_mul_hammingNorm_eq_iff` for binary Reed–Muller codes
$\mathcal{R}_2(r, m)$ at Hamming weight $1.5 \cdot 2^{m - r}$, together with concrete witnesses on
$\mathcal{R}_2(2, 4)$.

## Main declarations

* `InformationTheory.kasamiTokura_weight_gap`: for $1 \le r \le m$ and $c \in \mathcal{R}_2(r, m)$,
  $2^{m - r} < \mathrm{wt}_{\mathrm{H}}(c)$ implies
  $3 \cdot 2^{m - r} \le 2\,\mathrm{wt}_{\mathrm{H}}(c)$.
* `InformationTheory.mem_reedMullerCode_and_two_mul_hammingNorm_eq_iff`: for $1 \le r \le m$,
  $c \in \mathcal{R}_2(r, m)$ and $2\,\mathrm{wt}_{\mathrm{H}}(c) = 3 \cdot 2^{m - r}$ hold iff
  $2 \le r \wedge r + 2 \le m$ and $c = \chi(L_1) + \chi(L_2)$ for two nonempty
  $(m - r)$-flats $L_1, L_2$ in $\mathbb{F}_2^m$ whose intersection $L_1 \sqcap L_2$ is a
  nonempty $(m - r - 2)$-flat.
* `InformationTheory.flatPair_weight_six_mem_reedMullerCode_two_four`,
  `InformationTheory.not_exists_mem_reedMullerCode_two_four_hammingNorm_five`.

## References

* Mohammad Rowshan, Vlad-Florin Dragoi, *Towards Weight Distribution-Aware Polar Codes*,
  arXiv:2506.15467 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Submodule TauCeti
open scoped BigOperators

namespace InformationTheory

/-! ### 1. Affine slice, prism, and double-hyperplane flat constructions over $\mathbb{F}_2$ -/

noncomputable section KasamiTokuraInternal

local notation "rk" => Module.finrank (ZMod 2)

section BinaryAffineFlats

private abbrev F2Vec (m : ℕ) := Fin m → ZMod 2

private abbrev F2Word (m : ℕ) := F2Vec m → ZMod 2

private abbrev F2Set (m : ℕ) := Set (F2Vec m)

private abbrev AffineF2 (m : ℕ) := AffineSubspace (ZMod 2) (F2Vec m)

private abbrev indF {m : ℕ} (L : AffineF2 m) : F2Word m := flatIndicator (ZMod 2) (L : F2Set m)

private abbrev sp {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (v : V) :
    Submodule (ZMod 2) V := Submodule.span (ZMod 2) {v}

private lemma zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma zmod_two_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> decide

private lemma zmod2_two : (2 : ZMod 2) = 0 := by decide

private lemma zmod_two_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ b = a := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one b with rfl | rfl <;> decide

private lemma pi_zmod_two_add_self {n : ℕ} (v : F2Vec n) : v + v = 0 :=
  funext fun i ↦ zmod_two_add_self (v i)

private lemma zmod2_add_cancel_eq {ι : Type*} (f g : ι → ZMod 2) : f + (f + g) = g :=
  funext fun y ↦ by simp only [Pi.add_apply]; rw [← add_assoc, zmod_two_add_self, zero_add]

private lemma zmod2_char2_finish {ι : Type*} {f g : ι → ZMod 2} (h : ∀ y, f y + g y = 0) : f = g :=
  funext fun y ↦ ((zmod_two_add_eq_zero_iff (f y) (g y)).mp (h y)).symm

private lemma eq_of_split_eq {m : ℕ} {f g : F2Word (m + 1)}
    (h0 : rmSplit₀ f = rmSplit₀ g) (h1 : rmSplit₁ f = rmSplit₁ g) : f = g := by
  ext x; have hx := Fin.cons_self_tail x
  rcases zmod_two_eq_zero_or_one (x 0) with hx0 | hx1 <;> [rw [← hx, hx0]; rw [← hx, hx1]]
  · simpa [← rmSplit₀_apply] using congrFun h0 (Fin.tail x)
  · simpa [← rmSplit₁_apply] using congrFun h1 (Fin.tail x)

private lemma mem_inf_subspace {m : ℕ} {L₁ L₂ : AffineF2 m} {x : F2Vec m} :
    x ∈ L₁ ⊓ L₂ ↔ x ∈ L₁ ∧ x ∈ L₂ := Iff.rfl

private lemma coe_inf_subset_left {m : ℕ} (A B : AffineF2 m) :
    ((A ⊓ B : AffineF2 m) : F2Set m) ⊆ A := fun _ h ↦ h.1

private lemma coe_inf_subset_right {m : ℕ} (A B : AffineF2 m) :
    ((A ⊓ B : AffineF2 m) : F2Set m) ⊆ B := fun _ h ↦ h.2

private lemma vsub_mem_dir {m : ℕ} {L : AffineF2 m} {x y : F2Vec m} (hx : x ∈ L) (hy : y ∈ L) :
    x - y ∈ L.direction := by simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hx hy

private lemma vadd_mem_of_dir {m : ℕ} {L : AffineF2 m} {v p : F2Vec m} (hv : v ∈ L.direction)
    (hp : p ∈ L) : v + p ∈ L := by simpa using AffineSubspace.vadd_mem_of_mem_direction hv hp

private lemma vsub_vadd_mem_of_dir {m : ℕ} {L : AffineF2 m} {x p : F2Vec m}
    (h : x - p ∈ L.direction) (hp : p ∈ L) : x ∈ L := by
  simpa using AffineSubspace.vadd_mem_of_mem_direction h hp

private lemma indF_of_mem {m : ℕ} {L : AffineF2 m} {x : F2Vec m} (hx : x ∈ L) : indF L x = 1 :=
  flatIndicator_of_mem hx

private lemma indF_of_notMem {m : ℕ} {L : AffineF2 m} {x : F2Vec m} (hx : x ∉ L) : indF L x = 0 :=
  flatIndicator_of_notMem hx

private lemma indF_vadd_dir {m : ℕ} {L : AffineF2 m} {y t : F2Vec m} (ht : t ∈ L.direction) :
    indF L (y + t) = indF L y := by
  have hiff : y + t ∈ L ↔ y ∈ L :=
    ⟨fun h ↦ by simpa [add_comm, add_assoc] using vadd_mem_of_dir (neg_mem ht) h,
     fun h ↦ by simpa [add_comm] using vadd_mem_of_dir ht h⟩
  classical simp [indF, hiff]

private lemma ncard_eq_pow {m : ℕ} {L : AffineF2 m} (hL : (L : F2Set m).Nonempty) :
    (L : F2Set m).ncard = 2 ^ rk L.direction := ncard_affineSubspace_eq_pow_finrank_direction hL

private lemma finrank_eq_of_ncard_eq_pow {m k : ℕ} {L : AffineF2 m}
    (hL : (L : F2Set m).Nonempty) (hc : (L : F2Set m).ncard = 2 ^ k) : rk L.direction = k :=
  Nat.pow_right_injective (by decide) ((ncard_eq_pow hL).symm.trans hc)

private lemma two_pow_add_one {a b : ℕ} (h : a = b + 1) : 2 ^ a = 2 * 2 ^ b := by rw [h, pow_succ']

private lemma two_pow_add_two {a b : ℕ} (h : a = b + 2) : 2 ^ a = 4 * 2 ^ b := by
  rw [h, pow_add]; ring

private lemma card_support_inter_indF {m : ℕ} (L₁ L₂ : AffineF2 m) :
    (univ.filter fun i ↦ indF L₁ i ≠ 0 ∧ indF L₂ i ≠ 0).card =
      ((L₁ ⊓ L₂ : AffineF2 m) : F2Set m).ncard := by
  classical rw [AffineSubspace.coe_inf, ← Set.ncard_coe_finset]; congr 1; ext i; simp

private lemma dir_inf_of_mem_inf {m : ℕ} {A B : AffineF2 m} {p : F2Vec m} (hp : p ∈ A ⊓ B) :
    (A ⊓ B).direction = A.direction ⊓ B.direction := by
  ext v; simp only [Submodule.mem_inf, ← AffineSubspace.vadd_mem_iff_mem_direction _ hp,
    ← AffineSubspace.vadd_mem_iff_mem_direction _ hp.1,
    ← AffineSubspace.vadd_mem_iff_mem_direction _ hp.2]; exact mem_inf_subspace

private lemma affineSubspace_eq_mk' {m : ℕ} {M : AffineF2 m} {p : F2Vec m} (hp : p ∈ M)
    {W : Submodule (ZMod 2) (F2Vec m)} (hW : M.direction = W) : M = AffineSubspace.mk' p W := by
  ext y; rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hp, vsub_eq_sub, hW,
    AffineSubspace.mem_mk', vsub_eq_sub]

private lemma mem_sup_span_singleton_iff {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {W : Submodule (ZMod 2) V} {v z : V} :
    z ∈ W ⊔ sp v ↔ ∃ w ∈ W, ∃ c : ZMod 2, w + c • v = z := by
  simp only [Submodule.mem_sup, Submodule.mem_span_singleton]
  exact ⟨fun ⟨w, hw, _, ⟨c, rfl⟩, h⟩ ↦ ⟨w, hw, c, h⟩,
    fun ⟨w, hw, c, h⟩ ↦ ⟨w, hw, c • v, ⟨c, rfl⟩, h⟩⟩

private lemma finrank_sup_span_singleton_eq {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (W : Submodule (ZMod 2) V) {v : V} (hv : v ∉ W) :
    rk ↥(W ⊔ sp v) = rk W + 1 := by
  have := finrank_lt_finrank_of_lt (lt_of_le_of_ne (le_sup_left : W ≤ W ⊔ sp v) fun h ↦
    hv (h ▸ mem_sup_right (mem_span_singleton_self v)))
  have := finrank_sup_add_finrank_inf_eq W (sp v)
  have : rk (sp v) ≤ 1 := (finrank_span_le_card ({v} : Set V)).trans (by simp); omega

private lemma eq_sup_span_singleton_of_finrank_succ {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V] {U W : Submodule (ZMod 2) V} {v : V}
    (hWU : W ≤ U) (hvU : v ∈ U) (hvW : v ∉ W) (hdim : rk U = rk W + 1) : U = W ⊔ sp v :=
  (Submodule.eq_of_le_of_finrank_eq (sup_le hWU (span_le.mpr (Set.singleton_subset_iff.mpr hvU)))
    (by rw [finrank_sup_span_singleton_eq W hvW, hdim])).symm

private lemma exists_mem_notMem_of_finrank_lt {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V] {U W : Submodule (ZMod 2) V}
    (hlt : rk W < rk U) : ∃ v ∈ U, v ∉ W := by
  by_contra h; push Not at h; have := finrank_mono (h : U ≤ W); omega

private lemma exists_mem_notMem_of_ncard_lt {ι : Type*} [Finite ι] {A B : Set ι}
    (hlt : A.ncard < B.ncard) : ∃ p ∈ B, p ∉ A := by
  by_contra h; push Not at h; have := Set.ncard_le_ncard h (Set.toFinite _); omega

private lemma ncard_inter_lt_pow_le {m k : ℕ} {A B : AffineF2 m}
    (hlt : ((A ⊓ B : AffineF2 m) : F2Set m).ncard < 2 ^ (k + 1)) :
    ((A ⊓ B : AffineF2 m) : F2Set m).ncard ≤ 2 ^ k := by
  rcases ncard_affineSubspace_inter_eq_zero_or_two_pow A B with h0 | hd
  · rw [← AffineSubspace.coe_inf] at h0; omega
  · rw [← AffineSubspace.coe_inf] at hd; rw [hd] at hlt ⊢
    exact Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ
      ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt))

private lemma inter_disjoint_union_of_subset_symmDiff {m : ℕ} {X M₁ M₂ : AffineF2 m}
    (hsub : (X : F2Set m) ⊆ ((M₁ : F2Set m) \ M₂) ∪ ((M₂ : F2Set m) \ M₁)) :
    Disjoint ((X ⊓ M₁ : AffineF2 m) : F2Set m) ((X ⊓ M₂ : AffineF2 m) : F2Set m) ∧
      ((X ⊓ M₁ : AffineF2 m) : F2Set m) ∪ ((X ⊓ M₂ : AffineF2 m) : F2Set m) = X :=
  ⟨Set.disjoint_left.mpr fun _ h1 h2 ↦ (hsub h1.1).elim (fun h ↦ h.2 h2.2) (fun h ↦ h.2 h1.2), by
    ext y; exact ⟨fun h ↦ h.elim And.left And.left, fun hy ↦ (hsub hy).elim
      (fun h1 ↦ Or.inl ⟨hy, h1.1⟩) (fun h2 ↦ Or.inr ⟨hy, h2.1⟩)⟩⟩

private lemma indF_disjoint_union {m : ℕ} {A B M : AffineF2 m}
    (hd : Disjoint (A : F2Set m) B) (hu : (A : F2Set m) ∪ B = M) : indF M = indF A + indF B := by
  rw [indF, flatIndicator_add_zmod_two, ← hu]; congr 1; ext x
  exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl ⟨h1, Set.disjoint_left.mp hd h1⟩)
      (fun h2 ↦ Or.inr ⟨h2, fun h1 ↦ Set.disjoint_left.mp hd h1 h2⟩),
    fun h ↦ h.elim (Or.inl ∘ And.left) (Or.inr ∘ And.left)⟩

private lemma direction_eq_of_disjoint_union_eq {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {L₀ L₁ L₂ : AffineSubspace (ZMod 2) V} (hL₀ : (L₀ : Set V).Nonempty)
    (hL₁ : (L₁ : Set V).Nonempty) (hdisj : (L₀ : Set V) ∩ L₁ = ∅)
    (hunion : (L₀ : Set V) ∪ L₁ = L₂) : L₀.direction = L₁.direction := by
  have sub : ∀ {A B : AffineSubspace (ZMod 2) V} {pA pB : V}, pA ∈ A → pB ∈ B →
      (A : Set V) ∩ B = ∅ → (A : Set V) ∪ B = L₂ → A.direction ≤ B.direction :=
    fun {A B pA pB} hpA hpB hAB hU v hv ↦ by
      have hnot : pB - pA ∉ A.direction := fun hm ↦ Set.eq_empty_iff_forall_notMem.mp hAB pB
        ⟨by simpa using AffineSubspace.vadd_mem_of_mem_direction hm hpA, hpB⟩
      have hv₂ : v +ᵥ pB ∈ (L₂ : Set V) := AffineSubspace.vadd_mem_of_mem_direction
        (AffineSubspace.direction_le (fun _ hx ↦ SetLike.mem_coe.mp (hU ▸ Set.mem_union_left _ hx))
          hv) (SetLike.mem_coe.mp (hU ▸ Set.mem_union_right _ hpB))
      rcases hU ▸ hv₂ with h | h
      · exact False.elim (hnot (by simpa [vsub_eq_sub, vadd_eq_add] using
          AffineSubspace.vsub_mem_direction h (AffineSubspace.vadd_mem_of_mem_direction hv hpA)))
      · simpa [vsub_eq_sub, vadd_eq_add] using AffineSubspace.vsub_mem_direction h hpB
  rcases hL₀ with ⟨p₀, hp₀⟩; rcases hL₁ with ⟨p₁, hp₁⟩
  exact le_antisymm (sub hp₀ hp₁ hdisj hunion) (sub hp₁ hp₀ (Set.inter_comm _ _ ▸ hdisj)
    (Set.union_comm _ _ ▸ hunion))

private lemma indF_mk'_sup_singleton {m : ℕ} (p v : F2Vec m) (W : Submodule (ZMod 2) (F2Vec m))
    (hv : v ∉ W) : indF (AffineSubspace.mk' p (W ⊔ sp v)) =
      indF (AffineSubspace.mk' p W) + indF (AffineSubspace.mk' (p + v) W) := by
  classical
  have hU : ((AffineSubspace.mk' p W : AffineF2 m) : F2Set m) ∪
      ((AffineSubspace.mk' (p + v) W : AffineF2 m) : F2Set m) =
      ((AffineSubspace.mk' p (W ⊔ sp v) : AffineF2 m) : F2Set m) := by
    ext y; simp only [Set.mem_union, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
      mem_sup_span_singleton_iff]
    refine ⟨fun h ↦ h.elim (fun h0 ↦ ⟨y - p, h0, 0, by simp⟩)
      (fun h1 ↦ ⟨y - (p + v), h1, 1, by rw [one_smul]; abel⟩), ?_⟩
    rintro ⟨w, hw, c, heq⟩; rcases zmod_two_eq_zero_or_one c with rfl | rfl
    · exact Or.inl (by simpa [← heq] using hw)
    · exact Or.inr (by rwa [show y - (p + v) = (y - p) - v by abel, ← heq, one_smul,
        add_sub_cancel_right])
  refine indF_disjoint_union (Set.disjoint_left.mpr fun y h0 h1 ↦ ?_) hU
  simp only [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub] at h0 h1
  exact hv ((show v = (y - p) - (y - (p + v)) by abel) ▸ Submodule.sub_mem _ h0 h1)

private lemma indF_mk'_sup_pair {m : ℕ} (p v₁ v₂ : F2Vec m) (W : Submodule (ZMod 2) (F2Vec m))
    (hv₁ : v₁ ∉ W) (hv₂ : v₂ ∉ W ⊔ sp v₁) :
    indF (AffineSubspace.mk' p ((W ⊔ sp v₁) ⊔ sp v₂)) = indF (AffineSubspace.mk' p W) +
      indF (AffineSubspace.mk' (p + v₁) W) + indF (AffineSubspace.mk' (p + v₂) W) +
      indF (AffineSubspace.mk' (p + v₁ + v₂) W) := by
  rw [indF_mk'_sup_singleton p v₂ _ hv₂, indF_mk'_sup_singleton p v₁ W hv₁,
    indF_mk'_sup_singleton (p + v₂) v₁ W hv₁, show p + v₂ + v₁ = p + v₁ + v₂ by abel]; abel

private abbrev vAddMap (m : ℕ) (s : F2Vec m) : F2Vec m →ᵃ[ZMod 2] F2Vec m :=
  (AffineEquiv.constVAdd (ZMod 2) (F2Vec m) s).toAffineMap

private lemma map_vAddMap_mk' {m : ℕ} (p s : F2Vec m) (W : Submodule (ZMod 2) (F2Vec m)) :
    (AffineSubspace.mk' p W).map (vAddMap m s) = AffineSubspace.mk' (p + s) W := by
  ext y; simp only [vAddMap, AffineSubspace.mem_map, AffineSubspace.mem_mk',
    AffineEquiv.coe_toAffineMap, AffineEquiv.constVAdd_apply, vadd_eq_add, vsub_eq_sub]
  exact ⟨fun ⟨z, hz, hzy⟩ ↦ (show y - (p + s) = z - p by rw [← hzy]; abel) ▸ hz,
    fun hy ↦ ⟨y - s, (show y - s - p = y - (p + s) by abel) ▸ hy, add_sub_cancel s y⟩⟩

private lemma map_vAddMap_zero {m : ℕ} (L : AffineF2 m) : L.map (vAddMap m 0) = L := by ext y; simp

private lemma map_vAddMap_disjoint {m : ℕ} (L : AffineF2 m) {s : F2Vec m} (hs : s ∉ L.direction) :
    Disjoint (L : F2Set m) (L.map (vAddMap m s)) := by
  rw [Set.disjoint_left]; intro y hy1 hy2; rcases AffineSubspace.mem_map.mp hy2 with ⟨z, hz, rfl⟩
  exact hs ((show (s + z) - z = s by abel) ▸ vsub_mem_dir hy1 hz)

private lemma flatIndicator_map_vAddMap {m : ℕ} (L : AffineF2 m) (s y : F2Vec m) :
    indF (L.map (vAddMap m s)) y = indF L (y + s) := by
  classical simp only [vAddMap, flatIndicator_apply, SetLike.mem_coe, AffineSubspace.mem_map,
    AffineEquiv.coe_toAffineMap, AffineEquiv.constVAdd_apply, vadd_eq_add]
  congr 1; exact propext ⟨fun ⟨z, hz, hzy⟩ ↦ (show y + s = z by
      rw [← hzy, add_comm s z, add_assoc, pi_zmod_two_add_self, add_zero]) ▸ hz,
    fun hy ↦ ⟨y + s, hy, by rw [add_comm s (y + s), add_assoc, pi_zmod_two_add_self, add_zero]⟩⟩

private def consZeroLinear (m : ℕ) : F2Vec m →ₗ[ZMod 2] F2Vec (m + 1) :=
  { toFun := Fin.cons (α := fun _ ↦ ZMod 2) 0
    map_add' := fun _ _ ↦ by ext j; refine Fin.cases (by simp) (fun _ ↦ by simp) j
    map_smul' := fun _ _ ↦ by ext j; refine Fin.cases (by simp) (fun _ ↦ by simp) j }

private def sliceFlat {m : ℕ} (b : ZMod 2) (M : AffineF2 m) : AffineF2 (m + 1) :=
  M.map (AffineMap.mk (Fin.cons (α := fun _ ↦ ZMod 2) b) (consZeroLinear m) fun _ _ ↦ by
    ext j; refine Fin.cases (by simp [consZeroLinear]) (fun _ ↦ by simp [consZeroLinear]) j)

private lemma mem_sliceFlat_iff {m : ℕ} (b : ZMod 2) (M : AffineF2 m) (x : F2Vec (m + 1)) :
    x ∈ sliceFlat b M ↔ x 0 = b ∧ Fin.tail x ∈ M := by
  rw [sliceFlat, AffineSubspace.mem_map]
  exact ⟨fun ⟨y, hy, hx⟩ ↦ by subst hx; simp [hy], fun ⟨hx0, hxt⟩ ↦
    ⟨Fin.tail x, hxt, by ext j; refine Fin.cases (by simp [hx0]) (fun _ ↦ rfl) j⟩⟩

private lemma sliceFlat_nonempty {m : ℕ} (b : ZMod 2) {M : AffineF2 m}
    (hM : (M : F2Set m).Nonempty) : (sliceFlat b M : F2Set (m + 1)).Nonempty :=
  let ⟨p, hp⟩ := hM; ⟨Fin.cons b p, (mem_sliceFlat_iff b M _).mpr ⟨rfl, by simpa using hp⟩⟩

private lemma finrank_direction_sliceFlat {m : ℕ} (b : ZMod 2) (M : AffineF2 m) :
    rk (sliceFlat b M).direction = rk M.direction := by
  rw [sliceFlat, AffineSubspace.map_direction]
  exact (Submodule.equivMapOfInjective (consZeroLinear m) (fun _ _ h ↦ by
    ext k; simpa [consZeroLinear] using congrFun h k.succ) M.direction).symm.finrank_eq

private lemma rmSplit₀_flatIndicator_sliceFlat_one {m : ℕ} (M : AffineF2 m) :
    rmSplit₀ (indF (sliceFlat 1 M)) = 0 := by
  classical ext y; simp [rmSplit₀_apply, mem_sliceFlat_iff]

private lemma rmSplit₁_flatIndicator_sliceFlat_one {m : ℕ} (M : AffineF2 m) :
    rmSplit₁ (indF (sliceFlat 1 M)) = indF M := by
  classical ext y; simp [rmSplit₁_apply, mem_sliceFlat_iff]

private lemma sliceFlat_inf_sliceFlat {m : ℕ} (b : ZMod 2) (M₁ M₂ : AffineF2 m) :
    sliceFlat b M₁ ⊓ sliceFlat b M₂ = sliceFlat b (M₁ ⊓ M₂) := by
  ext x; simp only [AffineSubspace.mem_inf_iff, mem_sliceFlat_iff]; tauto

private def shearTailLinear (m : ℕ) (s : F2Vec m) : F2Vec (m + 1) →ₗ[ZMod 2] F2Vec m :=
  { toFun := fun x ↦ Fin.tail x - x 0 • s
    map_add' := fun _ _ ↦ by ext j; simp [Fin.tail]; ring
    map_smul' := fun _ _ ↦ by ext j; simp [Fin.tail]; ring }

private def twistedPrism {m : ℕ} (M : AffineF2 m) (s : F2Vec m) : AffineF2 (m + 1) :=
  M.comap (shearTailLinear m s).toAffineMap

private lemma mem_twistedPrism_iff {m : ℕ} (M : AffineF2 m) (s : F2Vec m) (x : F2Vec (m + 1)) :
    x ∈ twistedPrism M s ↔ Fin.tail x - x 0 • s ∈ M := Iff.rfl

private lemma twistedPrism_nonempty {m : ℕ} {M : AffineF2 m} (s : F2Vec m)
    (hM : (M : F2Set m).Nonempty) : (twistedPrism M s : F2Set (m + 1)).Nonempty :=
  let ⟨p, hp⟩ := hM; ⟨Fin.cons 0 p, by rw [SetLike.mem_coe, mem_twistedPrism_iff]; simpa using hp⟩

private lemma finrank_direction_twistedPrism {m : ℕ} {M : AffineF2 m} (s : F2Vec m)
    (hM : (M : F2Set m).Nonempty) : rk (twistedPrism M s).direction = rk M.direction + 1 := by
  rw [twistedPrism, AffineSubspace.direction_comap
    ((AffineSubspace.nonempty_iff_ne_bot _).mp (twistedPrism_nonempty s hM))]
  let e : (M.direction.comap (shearTailLinear m s)) ≃ₗ[ZMod 2] (ZMod 2 × M.direction) :=
    { toFun := fun z ↦ (z.val 0, ⟨shearTailLinear m s z.val, z.property⟩)
      map_add' := fun _ _ ↦ by ext <;> simp, map_smul' := fun _ _ ↦ by ext <;> simp
      invFun := fun p ↦ ⟨Fin.cons p.1 (p.2.val +
          p.1 • s), by rw [mem_comap]; simp [shearTailLinear]⟩
      left_inv := fun z ↦ by
        ext j; refine Fin.cases (by simp) (fun _ ↦ by simp [shearTailLinear, Fin.tail]) j
      right_inv := fun p ↦ by ext <;> simp [shearTailLinear] }
  change rk (M.direction.comap (shearTailLinear m s)) = _
  rw [LinearEquiv.finrank_eq e, Module.finrank_prod, Module.finrank_self, add_comm]

private lemma rmSplit₀_flatIndicator_twistedPrism {m : ℕ} (M : AffineF2 m) (s : F2Vec m) :
    rmSplit₀ (indF (twistedPrism M s)) = indF M := by
  classical ext y; simp [rmSplit₀_apply, mem_twistedPrism_iff]

private lemma rmSplit₁_flatIndicator_twistedPrism {m : ℕ} (M : AffineF2 m) (s : F2Vec m) :
    rmSplit₁ (indF (twistedPrism M s)) = indF (M.map (vAddMap m s)) := by
  classical ext y; simp only [rmSplit₁_apply, flatIndicator_apply, SetLike.mem_coe,
    mem_twistedPrism_iff, AffineSubspace.mem_map, vAddMap, Fin.tail_cons, Fin.cons_zero, one_smul,
    AffineEquiv.coe_toAffineMap, AffineEquiv.constVAdd_apply, vadd_eq_add]
  congr 1; exact propext ⟨fun hy ↦ ⟨y - s, hy, add_sub_cancel s y⟩,
    fun ⟨_, hz, h⟩ ↦ by subst h; simpa using hz⟩

private lemma twistedPrism_inf_twistedPrism {m : ℕ} (M₁ M₂ : AffineF2 m) (s : F2Vec m) :
    twistedPrism M₁ s ⊓ twistedPrism M₂ s = twistedPrism (M₁ ⊓ M₂) s :=
  (AffineSubspace.comap_inf M₁ M₂ (shearTailLinear m s).toAffineMap).symm

private lemma twistedPrism_inf_twistedPrism_zero {m : ℕ} {B₁ B₂ : AffineF2 m} {s : F2Vec m}
    (hs : s ∈ B₂.direction) : twistedPrism B₁ s ⊓ twistedPrism B₂ 0 = twistedPrism (B₁ ⊓ B₂) s := by
  have hB₂ : twistedPrism B₂ 0 = twistedPrism B₂ s := by
    ext x; simp only [mem_twistedPrism_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ by simpa [vadd_eq_add] using
      AffineSubspace.vadd_mem_of_mem_direction (smul_mem _ (x 0) hs) h⟩
    rw [sub_eq_add_neg, add_comm]; exact AffineSubspace.vadd_mem_of_mem_direction
      (neg_mem (smul_mem _ (x 0) hs)) (by simpa using h)
  rw [hB₂, twistedPrism_inf_twistedPrism]

private lemma sliceFlat_one_inf_twistedPrism {m : ℕ} (M₁ M₂ : AffineF2 m) (s : F2Vec m) :
    sliceFlat 1 M₁ ⊓ twistedPrism M₂ s = sliceFlat 1 (M₁ ⊓ M₂.map (vAddMap m s)) := by
  ext x; simp only [vAddMap, AffineSubspace.mem_inf_iff, mem_sliceFlat_iff, mem_twistedPrism_iff,
    AffineSubspace.mem_map, AffineEquiv.coe_toAffineMap, AffineEquiv.constVAdd_apply, vadd_eq_add]
  exact ⟨fun ⟨⟨hx0, hx1⟩, hx2⟩ ↦ ⟨hx0, hx1, Fin.tail x - s,
      by rwa [hx0, one_smul] at hx2, add_sub_cancel s (Fin.tail x)⟩,
    fun ⟨hx0, hx1, z, hz, hzx⟩ ↦ ⟨⟨hx0, hx1⟩, by rw [hx0, one_smul, ← hzx]; simpa using hz⟩⟩

private lemma exists_parallel_compl_flat {m : ℕ} {M₁ M₂ : AffineF2 m} (hsub : M₁ ≤ M₂)
    (hM₁ : (M₁ : F2Set m).Nonempty) (hdim : rk M₂.direction = rk M₁.direction + 1) :
    ∃ s : F2Vec m, let M'₁ := M₁.map (vAddMap m s)
      (M'₁ : F2Set m).Nonempty ∧ M'₁.direction = M₁.direction ∧ Disjoint (M₁ : F2Set m) M'₁ ∧
      (M₁ : F2Set m) ∪ (M'₁ : F2Set m) = M₂ ∧ indF M₂ = indF M₁ + indF M'₁ := by
  classical rcases hM₁ with ⟨p₁, hp₁⟩; have hM₂ : (M₂ : F2Set m).Nonempty := ⟨p₁, hsub hp₁⟩
  obtain ⟨p₂, hp₂, hp₂_not⟩ := exists_mem_notMem_of_ncard_lt (by
    rw [ncard_eq_pow ⟨p₁, hp₁⟩, ncard_eq_pow hM₂, hdim, pow_succ]
    have : 0 < 2 ^ rk M₁.direction := (by positivity); omega :
      (M₁ : F2Set m).ncard < (M₂ : F2Set m).ncard)
  let s := p₂ - p₁; let M'₁ := M₁.map (vAddMap m s)
  have hM'₁_ne : (M'₁ : F2Set m).Nonempty :=
    ⟨p₂, AffineSubspace.mem_map.mpr ⟨p₁, hp₁, by simp [vAddMap, vadd_eq_add, s]⟩⟩
  have hM'₁_dir : M'₁.direction = M₁.direction := by simp [M'₁, vAddMap]
  have hdisj := map_vAddMap_disjoint M₁ fun hdir ↦ hp₂_not (vsub_vadd_mem_of_dir hdir hp₁)
  have hunion : (M₁ : F2Set m) ∪ (M'₁ : F2Set m) = M₂ := by
    refine Set.eq_of_subset_of_ncard_le (Set.union_subset hsub fun q ⟨r, hr, hreq⟩ ↦ hreq ▸
      (show (vAddMap m s) r = (r - p₁) + p₂ by simp [vAddMap, vadd_eq_add, s]; abel) ▸
        vadd_mem_of_dir (AffineSubspace.direction_le hsub (vsub_mem_dir hr hp₁)) hp₂)
      ?_ (Set.toFinite _)
    rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), ncard_eq_pow ⟨p₁, hp₁⟩,
      ncard_eq_pow hM'₁_ne, ncard_eq_pow hM₂, hM'₁_dir, hdim, pow_succ]; omega
  exact ⟨s, hM'₁_ne, hM'₁_dir, hdisj, hunion, indF_disjoint_union hdisj hunion⟩
end BinaryAffineFlats
/-! ### 2. Kasami–Tokura weight gap and flat-pair characterization -/
section KasamiTokuraSection
private def HasFlatPairDecomp (r m : ℕ) (c : F2Word m) : Prop :=
  2 ≤ r ∧ r + 2 ≤ m ∧ ∃ L₁ L₂ : AffineF2 m,
    (L₁ : F2Set m).Nonempty ∧ rk L₁.direction = m - r ∧ (L₂ : F2Set m).Nonempty ∧
    rk L₂.direction = m - r ∧ ((L₁ ⊓ L₂ : AffineF2 m) : F2Set m).Nonempty ∧
    rk (L₁ ⊓ L₂).direction = m - r - 2 ∧ c = indF L₁ + indF L₂

private lemma flatPairDecomp_mem_and_weight {r m : ℕ} {c : F2Word m}
    (hc : HasFlatPairDecomp r m c) :
    c ∈ reedMullerCode (ZMod 2) (r : ℤ) m ∧ 2 * hammingNorm c = 3 * 2 ^ (m - r) := by
  rcases hc with ⟨_, hrm2, L₁, L₂, hL₁, hdim₁, hL₂, hdim₂, hL₁₂, hdim₁₂, rfl⟩
  refine ⟨add_mem (flatIndicator_mem_reedMullerCode_of_finrank (by omega) hL₁ hdim₁)
    (flatIndicator_mem_reedMullerCode_of_finrank (by omega) hL₂ hdim₂), ?_⟩
  have htri := hammingNorm_add_add_two_mul_card_support_inter (indF L₁) (indF L₂)
  rw [card_support_inter_indF, ncard_eq_pow hL₁₂, hdim₁₂] at htri
  have hw₁ : hammingNorm (indF L₁) = 2 ^ (m - r) := by
    rw [indF, hammingNorm_flatIndicator, ncard_eq_pow hL₁, hdim₁]
  have hw₂ : hammingNorm (indF L₂) = 2 ^ (m - r) := by
    rw [indF, hammingNorm_flatIndicator, ncard_eq_pow hL₂, hdim₂]
  have hpow : 2 ^ (m - r) = 4 * 2 ^ (m - r - 2) := two_pow_add_two (by omega)
  rw [hpow] at hw₁ hw₂ ⊢; omega

private lemma hasFlatPairDecomp_slice_twistedPrism {r m : ℕ} (hr2 : 2 ≤ r) (hrm : r + 1 ≤ m)
    {c : F2Word (m + 1)} {M₁ M₂ : AffineF2 m} (s : F2Vec m)
    (hM₁ : (M₁ : F2Set m).Nonempty) (hdim₁ : rk M₁.direction = m + 1 - r)
    (hM₂ : (M₂ : F2Set m).Nonempty) (hdim₂ : rk M₂.direction = m - r)
    (hK : ((M₁ ⊓ M₂.map (vAddMap m s) : AffineF2 m) : F2Set m).Nonempty)
    (hdimK : rk (M₁ ⊓ M₂.map (vAddMap m s)).direction = m - r - 1)
    (h0 : rmSplit₀ c = indF M₂) (h1 : rmSplit₁ c = indF M₁ + indF (M₂.map (vAddMap m s))) :
    HasFlatPairDecomp r (m + 1) c :=
  let hinf := sliceFlat_one_inf_twistedPrism M₁ M₂ s
  ⟨hr2, by omega, sliceFlat 1 M₁, twistedPrism M₂ s, sliceFlat_nonempty 1 hM₁,
    by rw [finrank_direction_sliceFlat, hdim₁], twistedPrism_nonempty s hM₂,
    by rw [finrank_direction_twistedPrism s hM₂, hdim₂]; omega, hinf ▸ sliceFlat_nonempty 1 hK,
    by rw [hinf, finrank_direction_sliceFlat, hdimK]; omega, eq_of_split_eq
      (by simp [rmSplit₀_flatIndicator_sliceFlat_one, rmSplit₀_flatIndicator_twistedPrism, h0])
      (by simp [rmSplit₁_flatIndicator_sliceFlat_one, rmSplit₁_flatIndicator_twistedPrism, h1])⟩

private lemma hasFlatPairDecomp_twistedPrism_pair {r m : ℕ} (hr2 : 2 ≤ r) (hrm2 : r + 2 ≤ m)
    {c : F2Word (m + 1)} {A₁ A₂ K : AffineF2 m} (s₁ s₂ sK : F2Vec m)
    (hA₁ : (A₁ : F2Set m).Nonempty) (hdim₁ : rk A₁.direction = m - r)
    (hA₂ : (A₂ : F2Set m).Nonempty) (hdim₂ : rk A₂.direction = m - r)
    (hK : (K : F2Set m).Nonempty) (hdimK : rk K.direction = m - r - 2)
    (hinf : twistedPrism A₁ s₁ ⊓ twistedPrism A₂ s₂ = twistedPrism K sK)
    (h0 : rmSplit₀ c = indF A₁ + indF A₂)
    (h1 : rmSplit₁ c = indF (A₁.map (vAddMap m s₁)) + indF (A₂.map (vAddMap m s₂))) :
    HasFlatPairDecomp r (m + 1) c :=
  ⟨hr2, by omega, twistedPrism A₁ s₁, twistedPrism A₂ s₂, twistedPrism_nonempty s₁ hA₁,
    by rw [finrank_direction_twistedPrism s₁ hA₁, hdim₁]; omega, twistedPrism_nonempty s₂ hA₂,
    by rw [finrank_direction_twistedPrism s₂ hA₂, hdim₂]; omega,
    hinf ▸ twistedPrism_nonempty sK hK,
    by rw [hinf, finrank_direction_twistedPrism sK hK, hdimK]; omega,
    eq_of_split_eq (by simp [rmSplit₀_flatIndicator_twistedPrism, h0])
      (by simp [rmSplit₁_flatIndicator_twistedPrism, h1])⟩

private lemma kasamiTokura_boundary {r m : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m)
    (hb : r = 1 ∨ r = m ∨ r + 1 = m) {c : F2Word m} (hc : c ∈ reedMullerCode (ZMod 2) (r : ℤ) m) :
    (2 ^ (m - r) < hammingNorm c → 3 * 2 ^ (m - r) ≤ 2 * hammingNorm c) ∧
      (2 * hammingNorm c = 3 * 2 ^ (m - r) → HasFlatPairDecomp r m c) := by
  rcases hb with rfl | rfl | hpred
  · have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := two_pow_add_one (by omega)
    have hpos : 0 < 2 ^ (m - 1) := (by positivity)
    have hsum : hammingNorm c + hammingNorm (c + 1) = 2 ^ m := by
      simp only [hammingNorm, card_filter, ← sum_add_distrib]
      rw [sum_congr rfl fun x _ ↦ (by
          rcases zmod_two_eq_zero_or_one (c x) with h0 | h1
          · simp only [h0, Pi.add_apply, Pi.one_apply]; decide
          · simp only [h1, Pi.add_apply, Pi.one_apply]; decide :
          (if c x ≠ 0 then 1 else 0) + (if (c + 1) x ≠ 0 then 1 else 0) = (1 : ℕ)),
        sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, smul_eq_mul, mul_one]
    by_cases hc0 : c = 0; · subst hc0; simp only [hammingNorm_zero]; omega
    · by_cases hc1 : c + 1 = 0; · have : hammingNorm (c + 1) = 0 := (by simp [hc1]); omega
      · have hone : (1 : F2Word m) ∈ reedMullerCode (ZMod 2) 1 m :=
          (show (1 : F2Word m) = monomialFun (ZMod 2) 0 by ext x; simp) ▸
            monomialFun_mem_reedMullerCode (ZMod 2)
              (mem_reducedExponents_iff.mpr fun _ ↦ (by simp : 0 < Fintype.card (ZMod 2))) (by simp)
        have := le_hammingNorm_of_mem_reedMullerCode_zmod_two hrm hc hc0
        have := le_hammingNorm_of_mem_reedMullerCode_zmod_two hrm (add_mem hc hone) hc1; omega
  · simp only [Nat.sub_self, pow_zero, mul_one]; omega
  · have hr_eq : r = m - 1 := (by omega); subst hr_eq
    rw [reedMullerCode_eq_span_flatIndicator (by omega)] at hc
    have hev : Even (hammingNorm c) := by
      refine span_induction ?_ (by simp) (fun x y _ _ ⟨k, hk⟩ ⟨ℓ, hℓ⟩ ↦ by
        have htri := hammingNorm_add_add_two_mul_card_support_inter x y
        exact ⟨k + ℓ - (univ.filter fun i ↦ x i ≠ 0 ∧ y i ≠ 0).card, by omega⟩)
        (fun a x _ hx ↦ by rcases zmod_two_eq_zero_or_one a with rfl | rfl <;> simp [hx]) hc
      rintro _ ⟨L, hL, hdim, rfl⟩
      rw [hammingNorm_flatIndicator, ncard_eq_pow hL, hdim, show m - (m - 1) = 1 by omega, pow_one]
      exact even_iff_two_dvd.mpr dvd_rfl
    rcases hev with ⟨k, hk⟩; rw [show m - (m - 1) = 1 by omega, pow_one]; omega

private def flipZeroVec {m : ℕ} : F2Vec (m + 1) := Pi.single 0 1

private def flipZeroWord {m : ℕ} (c : F2Word (m + 1)) : F2Word (m + 1) :=
  aglFuncRep (ZMod 2) (m + 1) (aglPureTranslation flipZeroVec) c

private lemma hammingNorm_flipZeroWord {m : ℕ} (c : F2Word (m + 1)) :
    hammingNorm (flipZeroWord c) = hammingNorm c := by
  rw [show flipZeroWord c = c ∘ Equiv.addRight flipZeroVec by
    ext x; simp [flipZeroWord, aglFuncRep_apply], Equiv.hammingNorm_comp]

private lemma rmSplit₀_flipZeroWord {m : ℕ} (c : F2Word (m + 1)) :
    rmSplit₀ (flipZeroWord c) = rmSplit₁ c := by
  ext y; rw [rmSplit₀_apply, flipZeroWord, aglFuncRep_apply, aglActVec_pureTranslation,
    rmSplit₁_apply]
  congr 1; ext j; refine Fin.cases (by simp [flipZeroVec]) (fun _ ↦ by simp [flipZeroVec]) j

private lemma rmSplit₁_flipZeroWord {m : ℕ} (c : F2Word (m + 1)) :
    rmSplit₁ (flipZeroWord c) = rmSplit₀ c := by
  ext y; rw [rmSplit₁_apply, flipZeroWord, aglFuncRep_apply, aglActVec_pureTranslation,
    rmSplit₀_apply]
  congr 1; ext j
  refine Fin.cases (by
    simp only [Pi.add_apply, Fin.cons_zero, flipZeroVec, Pi.single_eq_same]; decide)
    (fun _ ↦ by simp [flipZeroVec]) j

private lemma exists_flatPairDecomp_of_flipZeroWord {r m : ℕ} {c : F2Word (m + 1)}
    (h : HasFlatPairDecomp r (m + 1) (flipZeroWord c)) : HasFlatPairDecomp r (m + 1) c := by
  rcases h with ⟨hr2, hrm2, L₁, L₂, hL₁, hdim₁, hL₂, hdim₂, hL₁₂, hdim₁₂, hceq⟩
  let e := AffineEquiv.constVAdd (ZMod 2) (F2Vec (m + 1)) flipZeroVec
  have he_inv : ∀ x, e (e x) = x := fun x ↦ by
    ext j; simp only [e, AffineEquiv.constVAdd_apply, vadd_eq_add, Pi.add_apply]
    rw [← add_assoc, zmod_two_add_self, zero_add]
  have hne : ∀ {L : AffineF2 (m + 1)}, (L : F2Set (m + 1)).Nonempty →
      (L.comap e.toAffineMap : F2Set (m + 1)).Nonempty :=
    fun {L} ⟨p, hp⟩ ↦ ⟨e p, by change e (e p) ∈ L; rwa [he_inv]⟩
  have hdim : ∀ {L : AffineF2 (m + 1)}, (L : F2Set (m + 1)).Nonempty →
      rk (L.comap e.toAffineMap).direction = rk L.direction := fun {L} hL ↦ by
    rw [AffineSubspace.direction_comap ((AffineSubspace.nonempty_iff_ne_bot _).mp (hne hL))]
    exact congrArg (fun W : Submodule (ZMod 2) (F2Vec (m + 1)) ↦ rk ↥W) (comap_id L.direction)
  have hinf := (AffineSubspace.comap_inf L₁ L₂ e.toAffineMap).symm
  refine ⟨hr2, hrm2, L₁.comap e.toAffineMap, L₂.comap e.toAffineMap, hne hL₁,
    (hdim hL₁).trans hdim₁, hne hL₂, (hdim hL₂).trans hdim₂, hinf ▸ hne hL₁₂,
    hinf ▸ (hdim hL₁₂).trans hdim₁₂, ?_⟩
  classical ext x
  have hx : c x = flipZeroWord c (e x) := by
    rw [flipZeroWord, aglFuncRep_apply, aglActVec_pureTranslation, add_comm (e x)]
    change c x = c (e (e x)); rw [he_inv]
  rw [hx, hceq]; rfl

private lemma exists_flatPairDecomp_of_parallelSub {r m : ℕ} (hr2 : 2 ≤ r) (hrm : r + 1 ≤ m)
    {c : F2Word (m + 1)} {M₁ M₂ M_u : AffineF2 m} (hdim₁ : rk M₁.direction = m + 1 - r)
    (hM₂ : (M₂ : F2Set m).Nonempty) (hdim₂ : rk M₂.direction = m + 1 - r)
    (hK : ((M₁ ⊓ M₂ : AffineF2 m) : F2Set m).Nonempty) (hdimK : rk (M₁ ⊓ M₂).direction = m - r - 1)
    (hMu : (M_u : F2Set m).Nonempty) (hdimMu : rk M_u.direction = m - r)
    (hdisj_uw : ∀ y, ¬ (rmSplit₀ c y ≠ 0 ∧ rmSplit₁ c y ≠ 0)) (hsub : M_u ≤ M₁)
    (hu_eq : rmSplit₀ c = indF M_u) (hv_eq : rmSplit₀ c + rmSplit₁ c = indF M₁ + indF M₂) :
    HasFlatPairDecomp r (m + 1) c := by
  obtain ⟨s, _, _, _, hunion, hsplit₁⟩ := exists_parallel_compl_flat hsub hMu (by omega)
  let M'₁ := M_u.map (vAddMap m s)
  have hK_le_M'₁ : M₁ ⊓ M₂ ≤ M'₁ := fun p ⟨hp1, hp2⟩ ↦
    (hunion ▸ hp1 : p ∈ (M_u : F2Set m) ∪ M'₁).resolve_left fun hpMu ↦ by
      have hu_p : rmSplit₀ c p = 1 := by rw [hu_eq, indF_of_mem hpMu]
      have hv_p : (rmSplit₀ c + rmSplit₁ c) p = 0 := by
        rw [hv_eq, Pi.add_apply, indF_of_mem hp1, indF_of_mem hp2]; decide
      have hw_p : rmSplit₁ c p = 1 := (zmod_two_eq_zero_or_one (rmSplit₁ c p)).resolve_left
        fun h0 ↦ by rw [Pi.add_apply, hu_p, h0] at hv_p; simp at hv_p
      exact hdisj_uw p ⟨by rw [hu_p]; decide, by rw [hw_p]; decide⟩
  have hinf_eq : M₂ ⊓ M'₁ = M₁ ⊓ M₂ := le_antisymm (fun p ⟨hp2, hp'⟩ ↦
    mem_inf_subspace.mpr ⟨by rw [← SetLike.mem_coe, ← hunion]; exact Or.inr hp', hp2⟩)
    (le_inf inf_le_right hK_le_M'₁)
  refine hasFlatPairDecomp_slice_twistedPrism hr2 hrm s hM₂ hdim₂ hMu hdimMu
    (hinf_eq ▸ hK) (hinf_eq ▸ hdimK) hu_eq ?_
  rw [(zmod2_add_cancel_eq (rmSplit₀ c) (rmSplit₁ c)).symm, hv_eq, hu_eq, hsplit₁]
  exact zmod2_char2_finish fun y ↦ by simp only [Pi.add_apply]; ring_nf; simp [zmod2_two]

private lemma finrank_two_subspaces_union_half {m k : ℕ} {M_u A₁ A₂ : AffineF2 m}
    (hMu : (M_u : F2Set m).Nonempty) (hdimMu : rk M_u.direction = k + 1)
    (hA₁ : (A₁ : F2Set m).Nonempty) (hA₂ : (A₂ : F2Set m).Nonempty)
    (hdisj : Disjoint (A₁ : F2Set m) A₂) (hunion : (A₁ : F2Set m) ∪ A₂ = M_u) :
    rk A₁.direction = k ∧ rk A₂.direction = k := by
  have hcard := congrArg Set.ncard hunion
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), ncard_eq_pow hA₁,
    ncard_eq_pow hA₂, ncard_eq_pow hMu, hdimMu, pow_succ'] at hcard
  have hle : ∀ d : ℕ, 2 ^ d < 2 * 2 ^ k → 2 ^ d ≤ 2 ^ k := fun d hlt ↦ Nat.pow_le_pow_right
    (by decide) (Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (by rw [pow_succ']; exact hlt)))
  have h1 := hle (rk A₁.direction) (by have : 0 < 2 ^ rk A₂.direction := (by positivity); linarith)
  have h2 := hle (rk A₂.direction) (by have : 0 < 2 ^ rk A₁.direction := (by positivity); linarith)
  exact ⟨Nat.pow_right_injective (by decide : 1 < 2) (by linarith),
    Nat.pow_right_injective (by decide : 1 < 2) (by linarith)⟩

private lemma lin_indep_four_zmod2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {K : Submodule (ZMod 2) V} {v₁ v₂ u₁ u₂ : V} (hK₁ : v₁ ∉ K) (hK₂ : v₂ ∉ K ⊔ sp v₁)
    (hK₃ : u₁ ∉ K ⊔ sp v₁ ⊔ sp v₂) (hK₄ : u₂ ∉ K ⊔ sp v₁ ⊔ sp v₂ ⊔ sp u₁) {k : V} (hk : k ∈ K)
    {c₁ c₂ d₁ d₂ : ZMod 2} (h0 : k + c₁ • v₁ + c₂ • v₂ + d₁ • u₁ + d₂ • u₂ = 0) :
    k = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ d₁ = 0 ∧ d₂ = 0 := by
  have kill : ∀ {S : Submodule (ZMod 2) V} {x y : V} (c : ZMod 2),
      x ∉ S → y ∈ S → y + c • x = 0 → c = 0 := fun {S x y} c hx hy heq ↦ by
    rcases zmod_two_eq_zero_or_one c with rfl | rfl; · rfl
    rw [one_smul] at heq; exact False.elim (hx (eq_neg_of_add_eq_zero_right heq ▸ neg_mem hy))
  have sm : ∀ (S : Submodule (ZMod 2) V) (a : ZMod 2) (x : V), a • x ∈ S ⊔ sp x :=
    fun S a x ↦ mem_sup_right (smul_mem _ a (mem_span_singleton_self x))
  have hd₂ := kill d₂ hK₄ (add_mem (mem_sup_left (add_mem (mem_sup_left (add_mem
    (mem_sup_left hk) (sm _ c₁ v₁))) (sm _ c₂ v₂))) (sm _ d₁ u₁)) h0; subst hd₂
  have hd₁ := kill d₁ hK₃ (add_mem (mem_sup_left (add_mem (mem_sup_left hk) (sm _ c₁ v₁)))
    (sm _ c₂ v₂)) (by simpa using h0); subst hd₁
  have hc₂ := kill c₂ hK₂ (add_mem (mem_sup_left hk) (sm _ c₁ v₁)) (by simpa using h0); subst hc₂
  have hc₁ := kill c₁ hK₁ hk (by simpa using h0); subst hc₁
  exact ⟨by simpa using h0, rfl, rfl, rfl, rfl⟩

private lemma exists_flatPairDecomp_of_crossingHyperplane {r m : ℕ} (hr2 : 2 ≤ r) (hrm : r + 1 ≤ m)
    {c : F2Word (m + 1)} {M₁ M₂ M_u : AffineF2 m}
    (hdim₁ : rk M₁.direction = m + 1 - r) (hdim₂ : rk M₂.direction = m + 1 - r)
    (hK : ((M₁ ⊓ M₂ : AffineF2 m) : F2Set m).Nonempty) (hdimK : rk (M₁ ⊓ M₂).direction = m - r - 1)
    (hMu : (M_u : F2Set m).Nonempty) (hdimMu : rk M_u.direction = m - r)
    (hdisj_uw : ∀ y, ¬ (rmSplit₀ c y ≠ 0 ∧ rmSplit₁ c y ≠ 0))
    (hu_eq : rmSplit₀ c = indF M_u) (hv_eq : rmSplit₀ c + rmSplit₁ c = indF M₁ + indF M₂)
    (hnot₁ : ¬ (M_u ≤ M₁)) (hnot₂ : ¬ (M_u ≤ M₂)) : HasFlatPairDecomp r (m + 1) c := by
  classical let K := M₁ ⊓ M₂
  have hMu_sub : (M_u : F2Set m) ⊆ ((M₁ : F2Set m) \ M₂) ∪ ((M₂ : F2Set m) \ M₁) := fun y hy ↦ by
    have hu1 : rmSplit₀ c y = 1 := by rw [hu_eq, indF_of_mem hy]
    have hw0 : rmSplit₁ c y = 0 := by by_contra h; exact hdisj_uw y ⟨by rw [hu1]; decide, h⟩
    have h1 : indF M₁ y + indF M₂ y = 1 := by
      rw [← Pi.add_apply, ← hv_eq, Pi.add_apply, hu1, hw0, add_zero]
    by_cases hy1 : y ∈ (M₁ : F2Set m) <;> by_cases hy2 : y ∈ (M₂ : F2Set m)
    · exfalso; rw [indF_of_mem hy1, indF_of_mem hy2] at h1; revert h1; decide
    · exact Or.inl ⟨hy1, hy2⟩
    · exact Or.inr ⟨hy2, hy1⟩
    · exfalso; rw [indF_of_notMem hy1, indF_of_notMem hy2] at h1; revert h1; decide
  let A₁ := M_u ⊓ M₁; let A₂ := M_u ⊓ M₂
  have hcov : ∀ y ∈ M_u, y ∈ M₁ ∨ y ∈ M₂ :=
    fun y hy ↦ (hMu_sub hy).elim (Or.inl ∘ And.left) (Or.inr ∘ And.left)
  have hA_ne : ∀ {X Y : AffineF2 m}, ¬ (M_u ≤ Y) → (∀ y ∈ M_u, y ∈ X ∨ y ∈ Y) →
      ((M_u ⊓ X : AffineF2 m) : F2Set m).Nonempty := fun hnot hc ↦ by_contra fun hemp ↦
    hnot fun y hy ↦ (hc y hy).resolve_left fun hx ↦
      Set.eq_empty_iff_forall_notMem.mp (Set.not_nonempty_iff_eq_empty.mp hemp) y ⟨hy, hx⟩
  have hA₁_ne := hA_ne hnot₂ hcov; have hA₂_ne := hA_ne hnot₁ fun y hy ↦ (hcov y hy).symm
  obtain ⟨hA_disj, hA_union⟩ := inter_disjoint_union_of_subset_symmDiff hMu_sub
  obtain ⟨hdimA₁, _⟩ := finrank_two_subspaces_union_half hMu
    (by omega : rk M_u.direction = m - r - 1 + 1) hA₁_ne hA₂_ne hA_disj hA_union
  have hdir_A₂_eq_A₁ := (direction_eq_of_disjoint_union_eq hA₁_ne hA₂_ne
    (Set.disjoint_iff_inter_eq_empty.mp hA_disj) hA_union).symm
  rcases hK with ⟨p, hp⟩
  have hK_dir_eq : K.direction = M₁.direction ⊓ M₂.direction := dir_inf_of_mem_inf hp
  have hdir_A₁_eq_K : A₁.direction = K.direction :=
    Submodule.eq_of_le_of_finrank_eq (hK_dir_eq ▸ le_inf (AffineSubspace.direction_le inf_le_right)
      (hdir_A₂_eq_A₁ ▸ AffineSubspace.direction_le inf_le_right)) (hdimA₁.trans hdimK.symm)
  rcases hA₁_ne, hA₂_ne with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩; let u₁ := a - p; let w₁ := b - p
  have hu₁_not_K : u₁ ∉ K.direction := fun hm ↦
    Set.disjoint_left.mp hA_disj ha ⟨ha.1, (vsub_vadd_mem_of_dir hm hp).2⟩
  have hw₁_not_K : w₁ ∉ K.direction := fun hm ↦
    Set.disjoint_left.mp hA_disj ⟨hb.1, (vsub_vadd_mem_of_dir hm hp).1⟩ hb
  let K₁ := K.direction ⊔ sp u₁; let K₂ := K.direction ⊔ sp w₁
  have hK₁_dim : rk K₁ = m - r := by rw [finrank_sup_span_singleton_eq _ hu₁_not_K, hdimK]; omega
  have hK₂_dim : rk K₂ = m - r := by rw [finrank_sup_span_singleton_eq _ hw₁_not_K, hdimK]; omega
  obtain ⟨u₂, hu₂_M₁, hu₂_not_K₁⟩ :=
    exists_mem_notMem_of_finrank_lt (by rw [hdim₁, hK₁_dim]; omega : rk K₁ < rk M₁.direction)
  obtain ⟨w₂, hw₂_M₂, hw₂_not_K₂⟩ :=
    exists_mem_notMem_of_finrank_lt (by rw [hdim₂, hK₂_dim]; omega : rk K₂ < rk M₂.direction)
  have hM₁_dir_eq := eq_sup_span_singleton_of_finrank_succ (sup_le
    (AffineSubspace.direction_le inf_le_left) (span_le.mpr (Set.singleton_subset_iff.mpr
      (vsub_mem_dir ha.2 hp.1 : u₁ ∈ M₁.direction)))) hu₂_M₁ hu₂_not_K₁
    (by rw [hdim₁, hK₁_dim]; omega)
  have hM₂_dir_eq := eq_sup_span_singleton_of_finrank_succ (sup_le
    (AffineSubspace.direction_le inf_le_right) (span_le.mpr (Set.singleton_subset_iff.mpr
      (vsub_mem_dir hb.2 hp.2 : w₁ ∈ M₂.direction)))) hw₂_M₂ hw₂_not_K₂
    (by rw [hdim₂, hK₂_dim]; omega)
  have hw₁_not_M₁ : w₁ ∉ K₁ ⊔ sp u₂ := fun hm ↦ hw₁_not_K (hK_dir_eq ▸
    Submodule.mem_inf.mpr ⟨hM₁_dir_eq ▸ hm, vsub_mem_dir hb.2 hp.2⟩)
  have hw₂_not_M₁w₁ : w₂ ∉ (K₁ ⊔ sp u₂) ⊔ sp w₁ := fun hm ↦ by
    rcases mem_sup_span_singleton_iff.mp hm with ⟨x₁, hx₁, d₁, heq⟩
    exact hw₂_not_K₂ (mem_sup_span_singleton_iff.mpr ⟨w₂ - d₁ • w₁, hK_dir_eq ▸
      Submodule.mem_inf.mpr ⟨(show w₂ - d₁ • w₁ = x₁ by rw [← heq]; abel) ▸ hM₁_dir_eq ▸ hx₁,
        sub_mem hw₂_M₂ (smul_mem _ d₁ (vsub_mem_dir hb.2 hp.2 : w₁ ∈ M₂.direction))⟩, d₁, by abel⟩)
  let W₁ := K₁ ⊔ sp (u₁ + u₂ + w₂); let W₂ := K.direction ⊔ sp (u₁ + w₁)
  have hnot_K₁ : u₁ + u₂ + w₂ ∉ K₁ := fun hmem ↦ by
    rcases mem_sup_span_singleton_iff.mp hmem with ⟨k, hk, c₁, heq⟩
    exact zero_ne_one (neg_eq_zero.mp (lin_indep_four_zmod2 hu₁_not_K hu₂_not_K₁ hw₁_not_M₁
      hw₂_not_M₁w₁ hk (c₁ := c₁ - 1) (c₂ := -1) (d₁ := 0) (d₂ := -1)
      (by rw [← sub_eq_zero.mpr heq]; module)).2.2.2.2).symm
  have huw_not_K : u₁ + w₁ ∉ K.direction := fun hmem ↦ zero_ne_one (neg_eq_zero.mp
    (lin_indep_four_zmod2 hu₁_not_K hu₂_not_K₁ hw₁_not_M₁ hw₂_not_M₁w₁ hmem
      (c₁ := -1) (c₂ := 0) (d₁ := -1) (d₂ := 0) (by module)).2.1).symm
  have hW_inf : W₁ ⊓ W₂ = K.direction := by
    refine le_antisymm (fun z ⟨hz1, hz2⟩ ↦ ?_)
      (le_inf (le_trans le_sup_left le_sup_left) le_sup_left)
    rcases mem_sup_span_singleton_iff.mp hz1 with ⟨x₁, hx₁, α₁, heq₁⟩
    rcases mem_sup_span_singleton_iff.mp hx₁ with ⟨k₁, hk₁, β₁, rfl⟩
    rcases mem_sup_span_singleton_iff.mp hz2 with ⟨k₂, hk₂, α₂, heq₂⟩
    have h := lin_indep_four_zmod2 hu₁_not_K hu₂_not_K₁ hw₁_not_M₁ hw₂_not_M₁w₁
      (sub_mem hk₁ hk₂) (c₁ := α₁ + β₁ - α₂) (c₂ := α₁) (d₁ := -α₂) (d₂ := α₁)
      (by rw [← sub_eq_zero.mpr (heq₁.trans heq₂.symm)]; module)
    have hα₂ : α₂ = 0 := neg_eq_zero.mp h.2.2.2.1; subst hα₂
    rw [zero_smul, add_zero] at heq₂; exact heq₂ ▸ hk₂
  let M'₁ := AffineSubspace.mk' (p + u₁ + w₂) W₁; let M'₂ := AffineSubspace.mk' (p + u₁) W₂
  have hM'₁_M'₂ : M'₁ ⊓ M'₂.map (vAddMap m w₂) = AffineSubspace.mk' (p + u₁ + w₂) K.direction := by
    rw [map_vAddMap_mk']; ext y; dsimp only [M'₁]
    simp only [mem_inf_subspace, AffineSubspace.mem_mk', vsub_eq_sub, ← hW_inf, Submodule.mem_inf,
      add_assoc]
  have hA₁_eq : M_u ⊓ M₁ = AffineSubspace.mk' (p + u₁) K.direction :=
    (affineSubspace_eq_mk' ha hdir_A₁_eq_K).trans (by congr 1; simp [u₁])
  have hA₂_eq : M_u ⊓ M₂ = AffineSubspace.mk' (p + w₁) K.direction :=
    (affineSubspace_eq_mk' hb (hdir_A₂_eq_A₁.trans hdir_A₁_eq_K)).trans (by congr 1; simp [w₁])
  have hM'₂_eq : M'₂ = M_u := by
    ext y; change y ∈ AffineSubspace.mk' (p + u₁) W₂ ↔ y ∈ (M_u : F2Set m)
    rw [← hA_union, Set.mem_union, SetLike.mem_coe, SetLike.mem_coe, hA₁_eq, hA₂_eq]
    simp only [AffineSubspace.mem_mk', vsub_eq_sub, W₂]
    refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun h1 ↦ mem_sup_span_singleton_iff.mpr ⟨_, h1, 0, by simp⟩)
      fun h2 ↦ mem_sup_span_singleton_iff.mpr ⟨y - (p + w₁), h2, 1, by
        rw [one_smul, show y - (p + w₁) + (u₁ + w₁) = y - (p + u₁) + (u₁ + u₁) by abel,
          pi_zmod_two_add_self, add_zero]⟩⟩
    rcases mem_sup_span_singleton_iff.mp h with ⟨k, hk, c, heq⟩
    rcases zmod_two_eq_zero_or_one c with rfl | rfl
    · exact Or.inl (by simpa [← heq] using hk)
    · exact Or.inr (by rwa [show y - (p + w₁) = (y - (p + u₁)) - (u₁ + w₁) + (u₁ + u₁) by abel,
        pi_zmod_two_add_self, add_zero, ← heq, one_smul, add_sub_cancel_right])
  refine hasFlatPairDecomp_slice_twistedPrism hr2 hrm w₂ (AffineSubspace.mk'_nonempty _ _)
    (by rw [AffineSubspace.direction_mk', finrank_sup_span_singleton_eq _ hnot_K₁, hK₁_dim]; omega)
    (AffineSubspace.mk'_nonempty _ _)
    (by rw [AffineSubspace.direction_mk', finrank_sup_span_singleton_eq _ huw_not_K, hdimK]; omega)
    (hM'₁_M'₂ ▸ AffineSubspace.mk'_nonempty _ _)
    (by rw [hM'₁_M'₂, AffineSubspace.direction_mk', hdimK])
    (by dsimp only [M'₂] at hM'₂_eq; rw [hu_eq, hM'₂_eq]) ?_
  rw [map_vAddMap_mk', (zmod2_add_cancel_eq (rmSplit₀ c) (rmSplit₁ c)).symm, hv_eq, hu_eq,
    indF_disjoint_union hA_disj hA_union, hA₁_eq, hA₂_eq,
    affineSubspace_eq_mk' hp.1 hM₁_dir_eq, affineSubspace_eq_mk' hp.2 hM₂_dir_eq]
  dsimp only [M'₁, W₁, W₂, K₁, K₂]
  rw [indF_mk'_sup_pair _ _ _ K.direction hu₁_not_K hnot_K₁,
    indF_mk'_sup_pair _ _ _ K.direction hu₁_not_K hu₂_not_K₁,
    indF_mk'_sup_pair _ _ _ K.direction hw₁_not_K hw₂_not_K₂,
    indF_mk'_sup_singleton _ _ _ huw_not_K,
    show p + u₁ + w₂ + u₁ = p + w₂ by
      rw [show p + u₁ + w₂ + u₁ = p + w₂ + (u₁ + u₁) by abel, pi_zmod_two_add_self, add_zero],
    show p + u₁ + w₂ + (u₁ + u₂ + w₂) = p + u₂ by
      rw [show p + u₁ + w₂ + (u₁ + u₂ + w₂) = p + u₂ + (u₁ + u₁) + (w₂ + w₂) by abel,
        pi_zmod_two_add_self, pi_zmod_two_add_self, add_zero, add_zero],
    show p + w₂ + (u₁ + u₂ + w₂) = p + u₁ + u₂ by
      rw [show p + w₂ + (u₁ + u₂ + w₂) = p + u₁ + u₂ + (w₂ + w₂) by abel,
        pi_zmod_two_add_self, add_zero],
    show p + u₁ + w₂ + (u₁ + w₁) = p + w₁ + w₂ by
      rw [show p + u₁ + w₂ + (u₁ + w₁) = p + w₁ + w₂ + (u₁ + u₁) by abel,
        pi_zmod_two_add_self, add_zero]]
  exact zmod2_char2_finish fun y ↦ by simp only [Pi.add_apply]; ring_nf; simp [zmod2_two]

private lemma exists_flatPairDecomp_of_bothThreeHalves_subset {r m : ℕ}
    (hr2 : 2 ≤ r) (hrm2 : r + 2 ≤ m) {c : F2Word (m + 1)}
    {M B₁ B₂ : AffineF2 m} (hM : (M : F2Set m).Nonempty) (hdimM : rk M.direction = m + 1 - r)
    (hB₁ : (B₁ : F2Set m).Nonempty) (hdimB₁ : rk B₁.direction = m - r)
    (hB₂ : (B₂ : F2Set m).Nonempty) (hdimB₂ : rk B₂.direction = m - r)
    (hB₁₂ : ((B₁ ⊓ B₂ : AffineF2 m) : F2Set m).Nonempty)
    (hdimB₁₂ : rk (B₁ ⊓ B₂).direction = m - r - 2)
    (hu_B : rmSplit₀ c = indF B₁ + indF B₂) (hw_eq : rmSplit₁ c = rmSplit₀ c + indF M)
    (hle₁ : B₁ ≤ M) (hcard₂ : ((B₂ ⊓ M : AffineF2 m) : F2Set m).ncard = 2 ^ (m - r - 1)) :
    HasFlatPairDecomp r (m + 1) c := by
  obtain ⟨q, hq_BM, hq_not⟩ := exists_mem_notMem_of_ncard_lt (by
    rw [ncard_eq_pow hB₁₂, hdimB₁₂, hcard₂, two_pow_add_one (by omega : m - r - 1 = m - r - 2 + 1)]
    have : 0 < 2 ^ (m - r - 2) := (by positivity); omega :
      ((B₁ ⊓ B₂ : AffineF2 m) : F2Set m).ncard < ((B₂ ⊓ M : AffineF2 m) : F2Set m).ncard)
  rcases hB₁₂ with ⟨p, hp⟩; let s : F2Vec m := q - p; let B'₁ := B₁.map (vAddMap m s)
  have hdisj_B₁ := map_vAddMap_disjoint B₁ fun hs₁ ↦ hq_not ⟨vsub_vadd_mem_of_dir hs₁ hp.1, hq_BM.1⟩
  have hunion_M : (B₁ : F2Set m) ∪ (B'₁ : F2Set m) = M := by
    refine Set.eq_of_subset_of_ncard_le (Set.union_subset hle₁ fun x ⟨z, hz, hx⟩ ↦ hx ▸
      vadd_mem_of_dir (vsub_mem_dir hq_BM.2 (hle₁ hp.1)) (hle₁ hz)) ?_ (Set.toFinite _)
    have hB'₁_ne : (B'₁ : F2Set m).Nonempty := ⟨s + p, AffineSubspace.mem_map.mpr ⟨p, hp.1, rfl⟩⟩
    rw [Set.ncard_union_eq hdisj_B₁ (Set.toFinite _) (Set.toFinite _), ncard_eq_pow hB₁,
      ncard_eq_pow hB'₁_ne, ncard_eq_pow hM, show B'₁.direction = B₁.direction by simp [B'₁],
      hdimB₁, hdimM, show m + 1 - r = m - r + 1 by omega, pow_succ]; omega
  refine hasFlatPairDecomp_twistedPrism_pair hr2 (by omega) s 0 s hB₁ hdimB₁ hB₂ hdimB₂ ⟨p, hp⟩
    hdimB₁₂ (twistedPrism_inf_twistedPrism_zero (B₁ := B₁) (vsub_mem_dir hq_BM.1 hp.2)) hu_B ?_
  rw [map_vAddMap_zero, hw_eq, hu_B, indF_disjoint_union hdisj_B₁ hunion_M]; dsimp only [B'₁, s]
  exact zmod2_char2_finish fun y ↦ by simp only [Pi.add_apply]; ring_nf; simp [zmod2_two]

private lemma exists_flatPairDecomp_of_bothThreeHalves_disjoint {r m : ℕ}
    (hr2 : 2 ≤ r) (hrm2 : r + 2 ≤ m) {c : F2Word (m + 1)}
    {M A₁ A₂ : AffineF2 m} (hdimM : rk M.direction = m + 1 - r)
    (hdimA₁ : rk A₁.direction = m - r) (hdimA₂ : rk A₂.direction = m - r)
    (hA₁₂ : ((A₁ ⊓ A₂ : AffineF2 m) : F2Set m).Nonempty)
    (hdimA₁₂ : rk (A₁ ⊓ A₂).direction = m - r - 2)
    (hM₁_half : ((A₁ ⊓ M : AffineF2 m) : F2Set m).ncard = 2 ^ (m - r - 1))
    (hM₂_half : ((A₂ ⊓ M : AffineF2 m) : F2Set m).ncard = 2 ^ (m - r - 1))
    (hN_emp : (((A₁ ⊓ A₂) ⊓ M : AffineF2 m) : F2Set m) = ∅)
    (hu_eq : rmSplit₀ c = indF A₁ + indF A₂) (hw_eq : rmSplit₁ c = rmSplit₀ c + indF M) :
    HasFlatPairDecomp r (m + 1) c := by
  let M₁ := A₁ ⊓ M; let M₂ := A₂ ⊓ M; let K := A₁ ⊓ A₂
  have hM₁_ne : (M₁ : F2Set m).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [hM₁_half]; positivity)
  have hM₂_ne : (M₂ : F2Set m).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [hM₂_half]; positivity)
  have hdimM₁ := finrank_eq_of_ncard_eq_pow hM₁_ne hM₁_half
  have hdimM₂ := finrank_eq_of_ncard_eq_pow hM₂_ne hM₂_half
  rcases hA₁₂ with ⟨p, hp⟩; have hp_not_M : p ∉ M := fun hpM ↦
    Set.eq_empty_iff_forall_notMem.mp hN_emp p (mem_inf_subspace.mpr ⟨hp, hpM⟩)
  have hK_le_dir : ∀ {B : AffineF2 m}, rk B.direction = m - r → K ≤ B →
      ((B ⊓ M : AffineF2 m) : F2Set m).Nonempty → rk (B ⊓ M).direction = m - r - 1 →
      K.direction ≤ (B ⊓ M).direction := fun {B} hdimB hK_B hBM_ne hdimBM z hz ↦ by
    obtain ⟨sB, _, _, _, hunionB, _⟩ :=
      exists_parallel_compl_flat (M₁ := B ⊓ M) (M₂ := B) inf_le_left hBM_ne (by omega)
    let BM' := (B ⊓ M).map (vAddMap m sB)
    have hmem_B' : ∀ x ∈ K, x ∉ M → x ∈ (BM' : F2Set m) := fun x hxK hxM ↦
      ((by rw [← Set.mem_union, hunionB]; exact hK_B hxK :
        x ∈ ((B ⊓ M : AffineF2 m) : F2Set m) ∨ x ∈ (BM' : F2Set m))).resolve_left fun h1 ↦ hxM h1.2
    have hpw_not_M : z + p ∉ M := fun h ↦ Set.eq_empty_iff_forall_notMem.mp hN_emp (z + p)
      (mem_inf_subspace.mpr ⟨vadd_mem_of_dir hz hp, h⟩)
    rw [← (by simp [BM', vAddMap] : BM'.direction = (B ⊓ M).direction)]
    exact (show (z + p) - p = z by abel) ▸ vsub_mem_dir
      (hmem_B' (z + p) (vadd_mem_of_dir hz hp) hpw_not_M) (hmem_B' p hp hp_not_M)
  obtain ⟨v₁, hv₁_M₁, hv₁_not_K⟩ := exists_mem_notMem_of_finrank_lt
    (by rw [hdimM₁, hdimA₁₂]; omega : rk K.direction < rk M₁.direction)
  obtain ⟨v₂, hv₂_M₂, hv₂_not_K⟩ := exists_mem_notMem_of_finrank_lt
    (by rw [hdimM₂, hdimA₁₂]; omega : rk K.direction < rk M₂.direction)
  have hK_dir_eq : K.direction = A₁.direction ⊓ A₂.direction := dir_inf_of_mem_inf hp
  have hv₂_not_A₁ : v₂ ∉ A₁.direction := fun h ↦ hv₂_not_K
    (hK_dir_eq ▸ Submodule.mem_inf.mpr ⟨h, AffineSubspace.direction_le inf_le_left hv₂_M₂⟩)
  have hM₁_dir_eq := eq_sup_span_singleton_of_finrank_succ
    (hK_le_dir hdimA₁ inf_le_left hM₁_ne hdimM₁) hv₁_M₁ hv₁_not_K (by rw [hdimM₁, hdimA₁₂]; omega)
  have hM₂_dir_eq := eq_sup_span_singleton_of_finrank_succ
    (hK_le_dir hdimA₂ inf_le_right hM₂_ne hdimM₂) hv₂_M₂ hv₂_not_K (by rw [hdimM₂, hdimA₁₂]; omega)
  rcases hM₁_ne, hM₂_ne with ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩; let u_a := q₁ - p; let u_b := q₂ - p
  have hu_a_not_M₁ : u_a ∉ M₁.direction := fun hm ↦ hp_not_M <| (show p = -u_a + q₁ by
    simp only [u_a]; abel) ▸ vadd_mem_of_dir (AffineSubspace.direction_le inf_le_right (neg_mem hm))
      hq₁.2
  have hu_b_not_M₂ : u_b ∉ M₂.direction := fun hm ↦ hp_not_M <| (show p = -u_b + q₂ by
    simp only [u_b]; abel) ▸ vadd_mem_of_dir (AffineSubspace.direction_le inf_le_right (neg_mem hm))
      hq₂.2
  have hA₁_dir_eq := eq_sup_span_singleton_of_finrank_succ (AffineSubspace.direction_le inf_le_left)
    (vsub_mem_dir hq₁.1 hp.1) hu_a_not_M₁ (by rw [hdimA₁, hdimM₁]; omega)
  have hA₂_dir_eq := eq_sup_span_singleton_of_finrank_succ (AffineSubspace.direction_le inf_le_left)
    (vsub_mem_dir hq₂.1 hp.2) hu_b_not_M₂ (by rw [hdimA₂, hdimM₂]; omega)
  have hv₂_not_M₁ : v₂ ∉ M₁.direction :=
    fun h ↦ hv₂_not_A₁ (AffineSubspace.direction_le inf_le_left h)
  have hub_sub_contr : ∀ c₂ : ZMod 2, u_b - c₂ • v₂ ∈ A₁.direction → False := fun c₂ h_in_A₁ ↦
    hu_b_not_M₂ ((show u_b = (u_b - c₂ • v₂) + c₂ • v₂ by abel) ▸ add_mem
      (hK_le_dir hdimA₂ inf_le_right ⟨q₂, hq₂⟩ hdimM₂ (hK_dir_eq ▸ Submodule.mem_inf.mpr ⟨h_in_A₁,
        sub_mem (vsub_mem_dir hq₂.1 hp.2) (smul_mem _ c₂ (AffineSubspace.direction_le inf_le_left
          hv₂_M₂))⟩)) (smul_mem _ c₂ hv₂_M₂))
  have hub_ua_not_D₁₂ : u_b - u_a ∉ M₁.direction ⊔ sp v₂ := fun hmem ↦ by
    rcases mem_sup_span_singleton_iff.mp hmem with ⟨m₁, hm₁, c₂, heq⟩
    exact hub_sub_contr c₂ ((show u_b - c₂ • v₂ = m₁ + u_a by rw [← sub_eq_zero,
      show u_b - c₂ • v₂ - (m₁ + u_a) = (u_b - u_a) - (m₁ + c₂ • v₂) by abel, ← heq, sub_self]) ▸
      add_mem (AffineSubspace.direction_le inf_le_left hm₁) (vsub_mem_dir hq₁.1 hp.1))
  have hM_dir_eq := eq_sup_span_singleton_of_finrank_succ (sup_le
    (AffineSubspace.direction_le inf_le_right) (span_le.mpr
      (Set.singleton_subset_iff.mpr (AffineSubspace.direction_le inf_le_right hv₂_M₂))))
    ((show u_b - u_a = q₂ - q₁ by simp only [u_a, u_b]; abel) ▸ vsub_mem_dir hq₂.2 hq₁.2)
    hub_ua_not_D₁₂
    (by rw [finrank_sup_span_singleton_eq M₁.direction hv₂_not_M₁, hdimM₁, hdimM]; omega)
  have hu_a_not_D₁₂ : u_a ∉ (K.direction ⊔ sp v₁) ⊔ sp v₂ := fun hm ↦ by
    rcases mem_sup_span_singleton_iff.mp hm with ⟨x₁, hx₁, c₂, heq⟩
    exact hu_a_not_M₁ (dir_inf_of_mem_inf hq₁ ▸ Submodule.mem_inf.mpr ⟨vsub_mem_dir hq₁.1 hp.1,
      (show u_a = x₁ + c₂ • v₂ by rw [← heq]) ▸ add_mem
        (AffineSubspace.direction_le inf_le_right (hM₁_dir_eq ▸ hx₁))
        (smul_mem _ c₂ (AffineSubspace.direction_le inf_le_right hv₂_M₂))⟩)
  have hu_b_not_D₁₂a : u_b ∉ ((K.direction ⊔ sp v₁) ⊔ sp v₂) ⊔ sp u_a := fun hm ↦ by
    rcases mem_sup_span_singleton_iff.mp hm with ⟨x₁₂, hx₁₂, d₁, heq⟩
    rcases mem_sup_span_singleton_iff.mp hx₁₂ with ⟨x₁, hx₁, c₂, rfl⟩
    rcases zmod_two_eq_zero_or_one d₁ with rfl | rfl
    · simp only [zero_smul, add_zero] at heq
      exact hub_sub_contr c₂ ((show u_b - c₂ • v₂ = x₁ by rw [← heq]; abel) ▸
        AffineSubspace.direction_le inf_le_left (hM₁_dir_eq ▸ hx₁))
    · rw [one_smul] at heq; exact hub_ua_not_D₁₂ (mem_sup_span_singleton_iff.mpr
        ⟨x₁, hM₁_dir_eq ▸ hx₁, c₂, by rw [← heq]; abel⟩)
  have hinf_L : twistedPrism A₁ v₂ ⊓ twistedPrism A₂ v₁ = twistedPrism K (v₁ + v₂) := by
    ext x; simp only [mem_inf_subspace, mem_twistedPrism_iff]
    rcases zmod_two_eq_zero_or_one (x 0) with hx0 | hx1; · simp [hx0, K, mem_inf_subspace]
    simp only [hx1, one_smul]; rw [affineSubspace_eq_mk' hp.1 rfl, affineSubspace_eq_mk' hp.2 rfl,
      affineSubspace_eq_mk' (M := K) hp rfl, hA₁_dir_eq, hM₁_dir_eq, hA₂_dir_eq, hM₂_dir_eq]
    simp only [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_sup, Submodule.mem_span_singleton]
    refine ⟨?_, fun hk ↦
      ⟨⟨_, ⟨_, hk, 1 • v₁, ⟨1, rfl⟩, rfl⟩, 0, ⟨0, zero_smul _ _⟩, by simp; abel⟩,
       ⟨_, ⟨_, hk, 1 • v₂, ⟨1, rfl⟩, rfl⟩, 0, ⟨0, zero_smul _ _⟩, by simp; abel⟩⟩⟩
    rintro ⟨⟨_, ⟨k₁, hk₁, _, ⟨c₁, rfl⟩, rfl⟩, _, ⟨d₁, rfl⟩, heq₁⟩,
      ⟨_, ⟨k₂, hk₂, _, ⟨c₂, rfl⟩, rfl⟩, _, ⟨d₂, rfl⟩, heq₂⟩⟩
    have h0 := lin_indep_four_zmod2 hv₁_not_K (hM₁_dir_eq ▸ hv₂_not_M₁) hu_a_not_D₁₂ hu_b_not_D₁₂a
      (sub_mem hk₁ hk₂) (c₁ := c₁ - 1) (c₂ := 1 - c₂) (d₁ := d₁) (d₂ := -d₂) (by
        rw [show (k₁ - k₂) + (c₁ - 1) • v₁ + (1 - c₂) • v₂ + d₁ • u_a + -d₂ • u_b =
          (k₁ + c₁ • v₁ + d₁ • u_a) - (k₂ + c₂ • v₂ + d₂ • u_b) - (v₁ - v₂) by module, heq₁, heq₂]
        module)
    obtain ⟨hc₁1, hd₁0⟩ : c₁ = 1 ∧ d₁ = 0 := ⟨sub_eq_zero.mp h0.2.1, h0.2.2.2.1⟩
    subst hc₁1 hd₁0; rwa [show Fin.tail x - (v₁ + v₂) - p = (Fin.tail x - v₂ - p) - v₁ by abel,
      ← heq₁, show k₁ + (1 : ZMod 2) • v₁ + (0 : ZMod 2) • u_a - v₁ = k₁ by module]
  refine hasFlatPairDecomp_twistedPrism_pair hr2 (by omega) v₂ v₁ (v₁ + v₂)
    ⟨p, hp.1⟩ hdimA₁ ⟨p, hp.2⟩ hdimA₂ ⟨p, hp⟩ hdimA₁₂ hinf_L hu_eq ?_
  rw [hw_eq, hu_eq, affineSubspace_eq_mk' hp.1 (hA₁_dir_eq.trans (by rw [hM₁_dir_eq])),
    affineSubspace_eq_mk' hp.2 (hA₂_dir_eq.trans (by rw [hM₂_dir_eq])),
    affineSubspace_eq_mk' hq₁.2 (hM_dir_eq.trans (by
      change M₁.direction ⊔ _ ⊔ _ = _; rw [hM₁_dir_eq])),
    map_vAddMap_mk', map_vAddMap_mk',
    indF_mk'_sup_pair _ _ _ K.direction hv₁_not_K (hM₁_dir_eq ▸ (by simpa [u_a] using hu_a_not_M₁)),
    indF_mk'_sup_pair _ _ _ K.direction hv₂_not_K (hM₂_dir_eq ▸ (by simpa [u_b] using hu_b_not_M₂)),
    indF_mk'_sup_pair _ _ _ K.direction hv₁_not_K (hM₁_dir_eq ▸ (by simpa [u_a] using hu_a_not_M₁)),
    indF_mk'_sup_pair _ _ _ K.direction hv₂_not_K (hM₂_dir_eq ▸ (by simpa [u_b] using hu_b_not_M₂)),
    indF_mk'_sup_pair _ _ _ (K.direction ⊔ sp v₁) (hM₁_dir_eq ▸ hv₂_not_M₁)
      (hM₁_dir_eq ▸ (hub_ua_not_D₁₂ : u_b - u_a ∉ M₁.direction ⊔ _)),
    indF_mk'_sup_singleton _ v₁ K.direction hv₁_not_K,
    indF_mk'_sup_singleton (q₁ + v₂) v₁ K.direction hv₁_not_K,
    indF_mk'_sup_singleton (q₁ + (u_b - u_a)) v₁ K.direction hv₁_not_K,
    indF_mk'_sup_singleton (q₁ + v₂ + (u_b - u_a)) v₁ K.direction hv₁_not_K]
  simp only [show q₂ - p = u_b from rfl, show q₁ = p + u_a by simp [u_a],
    show p + u_a + (u_b - u_a) = p + u_b by abel, show p + v₂ + v₁ = p + v₁ + v₂ by abel,
    show p + v₂ + u_b = p + u_b + v₂ by abel, show p + u_a + v₂ = p + v₂ + u_a by abel,
    show p + v₂ + u_a + v₁ = p + v₁ + v₂ + u_a by abel, show p + v₁ + u_b = p + u_b + v₁ by abel]
  exact zmod2_char2_finish fun y ↦ by simp only [Pi.add_apply]; ring_nf; simp [zmod2_two]

private lemma exists_flatPairDecomp_of_bothThreeHalves {r m : ℕ} (hr2 : 2 ≤ r) (hrm2 : r + 2 ≤ m)
    {c : F2Word (m + 1)} {M : AffineF2 m} (hM : (M : F2Set m).Nonempty)
    (hdimM : rk M.direction = m + 1 - r) (hu_pair : HasFlatPairDecomp r m (rmSplit₀ c))
    (hw_norm : 2 * hammingNorm (rmSplit₁ c) = 3 * 2 ^ (m - r))
    (hv_eq : rmSplit₀ c + rmSplit₁ c = indF M) : HasFlatPairDecomp r (m + 1) c := by
  classical have hu_mw := flatPairDecomp_mem_and_weight hu_pair
  rcases hu_pair with ⟨_, _, A₁, A₂, hA₁, hdimA₁, hA₂, hdimA₂, hA₁₂, hdimA₁₂, hu_eq⟩
  let u := rmSplit₀ c; let v := indF M
  have hw_eq_uv : rmSplit₁ c = u + v := (hv_eq ▸ zmod2_add_cancel_eq u (rmSplit₁ c)).symm
  have hpow2 : 2 ^ (m - r) = 4 * 2 ^ (m - r - 2) := two_pow_add_two (by omega)
  have hpow1 : 2 ^ (m - r - 1) = 2 * 2 ^ (m - r - 2) := two_pow_add_one (by omega)
  have hinter_uv : (univ.filter fun y ↦ u y ≠ 0 ∧ v y ≠ 0).card = 2 ^ (m - r) := by
    have htri := hammingNorm_add_add_two_mul_card_support_inter u v; have hu_n := hu_mw.2
    have hv_n : hammingNorm v = 2 * 2 ^ (m - r) := by
      dsimp only [v]; rw [indF, hammingNorm_flatIndicator, ncard_eq_pow hM, hdimM,
        two_pow_add_one (by omega : m + 1 - r = m - r + 1)]
    rw [← hw_eq_uv] at htri; dsimp only [u] at hu_n htri ⊢; omega
  let M₁ := A₁ ⊓ M; let M₂ := A₂ ⊓ M; let N := (A₁ ⊓ A₂) ⊓ M
  have hsum_inter : (M₁ : F2Set m).ncard + (M₂ : F2Set m).ncard =
      2 ^ (m - r) + 2 * (N : F2Set m).ncard := by
    have htri := hammingNorm_add_add_two_mul_card_support_inter (indF M₁) (indF M₂)
    have hN_eq : M₁ ⊓ M₂ = N := by ext y; simp only [M₁, M₂, N, mem_inf_subspace]; tauto
    have huM : hammingNorm (indF M₁ + indF M₂) = 2 ^ (m - r) := by
      rw [← hinter_uv]; simp only [hammingNorm]; congr 1; ext y
      simp only [mem_filter, mem_univ, true_and, u, v, hu_eq, Pi.add_apply, M₁, M₂]
      by_cases hyM : y ∈ M <;> by_cases hy1 : y ∈ A₁ <;>
        by_cases hy2 : y ∈ A₂ <;> simp [hyM, hy1, hy2]
    rw [card_support_inter_indF, hN_eq, hammingNorm_flatIndicator,
      hammingNorm_flatIndicator, huM] at htri; omega
  have hM_le : ∀ {X : AffineF2 m}, (X : F2Set m).Nonempty → rk X.direction = m - r →
      ((X ⊓ M : AffineF2 m) : F2Set m).ncard ≤ 2 ^ (m - r) := fun hX hdimX ↦
    (Set.ncard_le_ncard (coe_inf_subset_left _ M) (Set.toFinite _)).trans_eq
      (by rw [ncard_eq_pow hX, hdimX])
  have hcase_sub : ∀ {B₁ B₂ : AffineF2 m}, (B₁ : F2Set m).Nonempty → rk B₁.direction = m - r →
      (B₂ : F2Set m).Nonempty → rk B₂.direction = m - r →
      ((B₁ ⊓ B₂ : AffineF2 m) : F2Set m).Nonempty → rk (B₁ ⊓ B₂).direction = m - r - 2 →
      rmSplit₀ c = indF B₁ + indF B₂ → ((B₁ ⊓ M : AffineF2 m) : F2Set m).ncard = 2 ^ (m - r) →
      ((B₁ ⊓ M : AffineF2 m) : F2Set m).ncard + ((B₂ ⊓ M : AffineF2 m) : F2Set m).ncard =
        2 ^ (m - r) + 2 * (((B₁ ⊓ B₂) ⊓ M : AffineF2 m) : F2Set m).ncard →
      HasFlatPairDecomp r (m + 1) c := fun {B₁ B₂} hB₁ hdB₁ hB₂ hdB₂ hB₁₂ hdB₁₂ huB hB₁M hsumB ↦ by
    have hB₁_le : B₁ ≤ M := fun _ hx ↦ (mem_inf_subspace.mp (Set.eq_of_subset_of_ncard_le
      (coe_inf_subset_left B₁ M) (by rw [ncard_eq_pow hB₁, hdB₁, hB₁M]) (Set.toFinite _) ▸ hx :
      _ ∈ ((B₁ ⊓ M : AffineF2 m) : F2Set m))).2
    have hN_card : (((B₁ ⊓ B₂) ⊓ M : AffineF2 m) : F2Set m).ncard = 2 ^ (m - r - 2) := by
      rw [inf_eq_left.mpr (inf_le_left.trans hB₁_le), ncard_eq_pow hB₁₂, hdB₁₂]
    refine exists_flatPairDecomp_of_bothThreeHalves_subset hr2 hrm2 hM hdimM hB₁ hdB₁ hB₂ hdB₂
      hB₁₂ hdB₁₂ huB hw_eq_uv hB₁_le ?_
    rw [hB₁M, hN_card, hpow2] at hsumB; rw [hpow1]; omega
  by_cases hM₁_eq : (M₁ : F2Set m).ncard = 2 ^ (m - r)
  · exact hcase_sub hA₁ hdimA₁ hA₂ hdimA₂ hA₁₂ hdimA₁₂ hu_eq hM₁_eq hsum_inter
  · by_cases hM₂_eq : (M₂ : F2Set m).ncard = 2 ^ (m - r)
    · exact hcase_sub hA₂ hdimA₂ hA₁ hdimA₁ (inf_comm A₂ A₁ ▸ hA₁₂) (inf_comm A₂ A₁ ▸ hdimA₁₂)
        (add_comm (indF A₁) _ ▸ hu_eq) hM₂_eq
        (by rw [add_comm ((A₂ ⊓ M : AffineF2 m) : F2Set m).ncard, inf_comm A₂ A₁]; exact hsum_inter)
    · have hM₁_half := ncard_inter_lt_pow_le (show (M₁ : F2Set m).ncard < 2 ^ (m - r - 1 + 1) by
        rw [show m - r - 1 + 1 = m - r by omega]; exact lt_of_le_of_ne (hM_le hA₁ hdimA₁) hM₁_eq)
      have hM₂_half := ncard_inter_lt_pow_le (show (M₂ : F2Set m).ncard < 2 ^ (m - r - 1 + 1) by
        rw [show m - r - 1 + 1 = m - r by omega]; exact lt_of_le_of_ne (hM_le hA₂ hdimA₂) hM₂_eq)
      dsimp only [M₁, M₂, N] at hsum_inter
      rw [two_pow_add_one (by omega : m - r = m - r - 1 + 1)] at hsum_inter
      have hN0 : (((A₁ ⊓ A₂) ⊓ M : AffineF2 m) : F2Set m).ncard = 0 := by omega
      exact exists_flatPairDecomp_of_bothThreeHalves_disjoint hr2 hrm2 hdimM hdimA₁ hdimA₂ hA₁₂
        hdimA₁₂ (by omega) (by omega) ((Set.ncard_eq_zero (s := (N : F2Set m))).mp hN0) hu_eq
        hw_eq_uv

private lemma zmod_two_eq_of_ne_zero_iff {a b : ZMod 2} (h : a ≠ 0 ↔ b ≠ 0) : a = b := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one b with rfl | rfl <;> simp_all

private lemma prod_eq_monomialFun_ite {m : ℕ} (T : Finset (Fin m)) :
    (fun y : F2Vec m ↦ ∏ j ∈ T, y j) = monomialFun (ZMod 2) (fun j ↦ if j ∈ T then 1 else 0) := by
  ext y; rw [monomialFun_apply]
  simp_rw [show ∀ j : Fin m, y j ^ (if j ∈ T then 1 else 0) = if j ∈ T then y j else 1 from
    fun j ↦ by split_ifs <;> simp, ← prod_filter]; congr 1; ext j; simp

private lemma shift_add_mem_reedMullerCode_pred {m k : ℕ} (s : F2Vec m)
    {f : F2Word m} (hf : f ∈ reedMullerCode (ZMod 2) (k : ℤ) m) :
    (fun y ↦ f (y + s) + f y) ∈ reedMullerCode (ZMod 2) ((k - 1 : ℕ) : ℤ) m := by
  rw [reedMullerCode_def] at hf
  refine Submodule.span_induction ?_ ?_ (fun f₁ f₂ _ _ h₁ h₂ ↦ ?_) (fun a g _ hg ↦ ?_) hf
  · rintro _ ⟨i, hi, rfl⟩; rcases mem_reducedExponentsLE_iff.mp hi with ⟨hilt, hisum⟩
    let S : Finset (Fin m) := univ.filter fun j ↦ i j = 1
    have hi01 : ∀ j : Fin m, i j = 0 ∨ i j = 1 :=
      fun j ↦ by have hj := hilt j; rw [ZMod.card] at hj; omega
    have hmon_eq : monomialFun (ZMod 2) i = fun y ↦ ∏ j ∈ S, y j := by
      rw [prod_eq_monomialFun_ite S]
      exact congrArg _ (funext fun j ↦ by rcases hi01 j with h | h <;> simp [S, h])
    have hcard_S : (S.card : ℤ) ≤ k := by
      rw [← Nat.cast_sum] at hisum; have : ∑ j : Fin m, i j = S.card := by
        rw [card_eq_sum_ones, sum_filter]
        exact sum_congr rfl fun j _ ↦ by rcases hi01 j with h | h <;> simp [h]
      omega
    have hexp : (fun y : F2Vec m ↦ (∏ j ∈ S, (y j + s j)) + ∏ j ∈ S, y j) =
        ∑ T ∈ S.powerset.erase S, (∏ j ∈ S \ T, s j) • fun y ↦ ∏ j ∈ T, y j := by
      ext y; rw [prod_add (fun j ↦ y j) (fun j ↦ s j) S,
        ← add_sum_erase S.powerset _ (mem_powerset.mpr Subset.rfl)]
      rw [sdiff_self, bot_eq_empty, prod_empty, mul_one, Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [add_assoc (∏ j ∈ S, y j), add_comm (∑ x ∈ S.powerset.erase S, _), ← add_assoc,
        zmod_two_add_self, zero_add]; exact sum_congr rfl fun T _ ↦ mul_comm _ _
    rw [show (fun y ↦ monomialFun (ZMod 2) i (y + s) + monomialFun (ZMod 2) i y) =
        fun y ↦ (∏ j ∈ S, (y j + s j)) + ∏ j ∈ S, y j by rw [hmon_eq]; rfl, hexp]
    refine Submodule.sum_mem _ fun T hT ↦ smul_mem _ _ ?_
    have hT_card : (T.card : ℤ) ≤ ((k - 1 : ℕ) : ℤ) := by
      have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨mem_powerset.mp (mem_of_mem_erase hT), ne_of_mem_erase hT⟩); omega
    rw [prod_eq_monomialFun_ite T]; refine monomialFun_mem_reedMullerCode (ZMod 2)
      (mem_reducedExponents_iff.mpr fun j ↦ by rw [ZMod.card]; split_ifs <;> decide) ?_
    rw [← Nat.cast_sum]; simpa using hT_card
  · exact (show (fun y ↦ (0 : F2Word m) (y + s) + (0 : F2Word m) y) = 0 by ext y; simp) ▸ zero_mem _
  · exact (show (fun y ↦ (f₁ + f₂) (y + s) + (f₁ + f₂) y) = (fun y ↦ f₁ (y + s) + f₁ y) +
      (fun y ↦ f₂ (y + s) + f₂ y) by ext y; simp only [Pi.add_apply]; ring) ▸ add_mem h₁ h₂
  · rw [show (fun y ↦ (a • g) (y + s) + (a • g) y) = a • (fun y ↦ g (y + s) + g y) by
      ext y; simp only [Pi.smul_apply, smul_eq_mul]; ring]; exact smul_mem _ a hg

private lemma not_inv_mem_dir_left {r m : ℕ} (hrm2 : r + 2 ≤ m) {B₁ B₂ : AffineF2 m}
    {s : F2Vec m} {u : F2Word m} (hB₁ : (B₁ : F2Set m).Nonempty) (hdimB₁ : rk B₁.direction = m - r)
    (hB₂ : (B₂ : F2Set m).Nonempty) (hdimB₂ : rk B₂.direction = m - r)
    (hB₁₂ : ((B₁ ⊓ B₂ : AffineF2 m) : F2Set m).Nonempty)
    (hdimB₁₂ : rk (B₁ ⊓ B₂).direction = m - r - 2)
    (hu_B : u = indF B₁ + indF B₂) (hs_inv : ∀ y, u (y + s) = u y) : s ∈ B₁.direction := by
  classical by_contra hs_not; let B₁' := B₁.map (vAddMap m s)
  have hdisj := map_vAddMap_disjoint B₁ hs_not
  have hsub_inter : ((fun y ↦ y + s) '' ((B₁ : F2Set m) \ B₂)) ⊆
      ((B₁' ⊓ B₂ : AffineF2 m) : F2Set m) := by
    rintro _ ⟨y, ⟨hy1, hy2⟩, rfl⟩; have hys_u : u (y + s) = 1 := by
      rw [hs_inv y, hu_B, Pi.add_apply, indF_of_mem hy1, indF_of_notMem hy2]; decide
    have hys_in : y + s ∈ B₁' :=
      AffineSubspace.mem_map.mpr ⟨y, hy1, by simp [vAddMap, vadd_eq_add, add_comm]⟩
    refine ⟨hys_in, by_contra fun hn ↦ ?_⟩
    rw [hu_B, Pi.add_apply, indF_of_notMem fun h ↦ Set.disjoint_left.mp hdisj h hys_in,
      indF_of_notMem hn] at hys_u; revert hys_u; decide
  have hdiff_card : ((B₁ : F2Set m) \ B₂).ncard = 3 * 2 ^ (m - r - 2) := by
    rw [show (B₁ : F2Set m) \ B₂ = (B₁ : F2Set m) \ ((B₁ ⊓ B₂ : AffineF2 m) : F2Set m) by
        ext y; simp, Set.ncard_sdiff (coe_inf_subset_left B₁ B₂) (Set.toFinite _),
      ncard_eq_pow hB₁, hdimB₁, ncard_eq_pow hB₁₂, hdimB₁₂,
      two_pow_add_two (a := m - r) (b := m - r - 2) (by omega)]; omega
  have hcard_ge : 3 * 2 ^ (m - r - 2) ≤ ((B₁' ⊓ B₂ : AffineF2 m) : F2Set m).ncard :=
    hdiff_card.symm ▸ (Set.ncard_image_of_injective _ (add_left_injective s)).symm ▸
      Set.ncard_le_ncard hsub_inter (Set.toFinite _)
  have hcard_le : ((B₁' ⊓ B₂ : AffineF2 m) : F2Set m).ncard ≤ 2 ^ (m - r) :=
    (Set.ncard_le_ncard (coe_inf_subset_right B₁' B₂) (Set.toFinite _)).trans_eq
      (by rw [ncard_eq_pow hB₂, hdimB₂])
  rcases ncard_affineSubspace_inter_eq_zero_or_two_pow B₁' B₂ with h0 | hd
  · rw [← AffineSubspace.coe_inf] at h0; have : 0 < 2 ^ (m - r - 2) := (by positivity); omega
  · rw [← AffineSubspace.coe_inf] at hd; set d := rk (B₁' ⊓ B₂).direction
    have hlt_pow : 2 ^ (m - r - 1) < 2 ^ d := by
      rw [two_pow_add_one (by omega : m - r - 1 = m - r - 2 + 1), ← hd]
      have : 0 < 2 ^ (m - r - 2) := (by positivity); omega
    have hd_eq : d = m - r := by
      have h1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt_pow
      have h2 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hd ▸ hcard_le); omega
    have hB₁'₂_eq : B₁' ⊓ B₂ = B₂ := SetLike.coe_injective <| Set.eq_of_subset_of_ncard_le
      inf_le_right (by rw [ncard_eq_pow hB₂, hdimB₂, ← hd_eq, hd]) (Set.toFinite _)
    rcases hB₁₂ with ⟨q₀, hq₀⟩; exact Set.disjoint_left.mp hdisj hq₀.1 (hB₁'₂_eq ▸ hq₀.2).1

private lemma not_inv_mem_inf_dir {r m : ℕ} (hrm2 : r + 2 ≤ m) {A₁ A₂ : AffineF2 m}
    {s : F2Vec m} {u : F2Word m} (hA₁ : (A₁ : F2Set m).Nonempty) (hdimA₁ : rk A₁.direction = m - r)
    (hA₂ : (A₂ : F2Set m).Nonempty) (hdimA₂ : rk A₂.direction = m - r)
    (hA₁₂ : ((A₁ ⊓ A₂ : AffineF2 m) : F2Set m).Nonempty)
    (hdimA₁₂ : rk (A₁ ⊓ A₂).direction = m - r - 2)
    (hu_eq : u = indF A₁ + indF A₂) (hs_inv : ∀ y, u (y + s) = u y) : s ∈ (A₁ ⊓ A₂).direction := by
  rcases hA₁₂ with ⟨pN, hpN⟩; rw [dir_inf_of_mem_inf hpN]; exact Submodule.mem_inf.mpr
    ⟨not_inv_mem_dir_left hrm2 hA₁ hdimA₁ hA₂ hdimA₂ ⟨pN, hpN⟩ hdimA₁₂ hu_eq hs_inv,
     not_inv_mem_dir_left hrm2 hA₂ hdimA₂ hA₁ hdimA₁ (inf_comm A₂ A₁ ▸ ⟨pN, hpN⟩)
       (inf_comm A₂ A₁ ▸ hdimA₁₂) (add_comm (indF A₁) _ ▸ hu_eq) hs_inv⟩

private lemma neq_min_weight_of_supp_v {r m : ℕ} (hr3 : 3 ≤ r) (hrm2 : r + 2 ≤ m)
    {M₁ M₂ : AffineF2 m} (hM₁ : (M₁ : F2Set m).Nonempty) (hdim₁ : rk M₁.direction = m + 1 - r)
    (hM₂ : (M₂ : F2Set m).Nonempty) (hdim₂ : rk M₂.direction = m + 1 - r)
    (hK : ((M₁ ⊓ M₂ : AffineF2 m) : F2Set m).Nonempty) (hdimK : rk (M₁ ⊓ M₂).direction = m - r - 1)
    {u' : F2Word m} (hu'_mem : u' ∈ reedMullerCode (ZMod 2) ((r - 1 : ℕ) : ℤ) m)
    (hu'_supp : ∀ y, u' y ≠ 0 → y ∈ (M₁ : F2Set m) \ M₂ ∨ y ∈ (M₂ : F2Set m) \ M₁) :
    hammingNorm u' ≠ 2 ^ (m - (r - 1)) := by
  classical intro heq; let K := M₁ ⊓ M₂; rcases hK with ⟨pK, hpK⟩
  have hK_dir_eq : K.direction = M₁.direction ⊓ M₂.direction := dir_inf_of_mem_inf hpK
  obtain ⟨M', hM', hdimM', hu'_eq⟩ := (mem_reedMullerCode_and_hammingNorm_eq_iff
    (r := r - 1) (m := m) (by omega) u').mp ⟨hu'_mem, heq⟩
  have hM'_sub : (M' : F2Set m) ⊆ ((M₁ : F2Set m) \ M₂) ∪ ((M₂ : F2Set m) \ M₁) := fun y hy ↦
    hu'_supp y (by rw [hu'_eq, flatIndicator_of_mem hy]; decide)
  let H₁ := M' ⊓ M₁; let H₂ := M' ⊓ M₂
  obtain ⟨hH_disj, hH_union⟩ := inter_disjoint_union_of_subset_symmDiff hM'_sub
  have hM'_card : (M' : F2Set m).ncard = 2 ^ (m + 1 - r) := by
    rw [ncard_eq_pow hM', show rk M'.direction = m - (r - 1) from hdimM']; congr 1; omega
  have hH_le : ∀ {X : AffineF2 m}, (X : F2Set m).Nonempty → rk X.direction = m + 1 - r → K ≤ X →
      (∀ y ∈ M', y ∈ X → y ∉ K) → ((M' ⊓ X : AffineF2 m) : F2Set m).ncard ≤ 2 ^ (m - r) :=
    fun {X} hX hdimX hK_X hdisj_K ↦ by
      by_cases hle : M' ≤ X
      · have hsub : (M' : F2Set m) ⊆ (X : F2Set m) \ K := fun y hy ↦ ⟨hle hy, hdisj_K y hy (hle hy)⟩
        have hpow2 : 2 ^ (m + 1 - r) = 4 * 2 ^ (m - r - 1) := two_pow_add_two (by omega)
        have hdiff_card : ((X : F2Set m) \ K).ncard = 3 * 2 ^ (m - r - 1) := by
          rw [Set.ncard_sdiff (hK_X : (K : F2Set m) ⊆ X) (Set.toFinite _), ncard_eq_pow hX, hdimX,
            ncard_eq_pow ⟨pK, hpK⟩, hdimK, hpow2]; omega
        have hle_c := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq hdiff_card
        rw [hM'_card, hpow2] at hle_c; have : 0 < 2 ^ (m - r - 1) := (by positivity); omega
      · refine ncard_inter_lt_pow_le ?_
        by_cases hne : ((M' ⊓ X : AffineF2 m) : F2Set m).Nonempty
        · rcases hne with ⟨q, hq⟩; rw [ncard_eq_pow ⟨q, hq⟩]
          refine Nat.pow_lt_pow_right (by decide) ?_
          rw [show m - r + 1 = m - (r - 1) by omega, ← hdimM']
          exact finrank_lt_finrank_of_lt (lt_of_le_of_ne (AffineSubspace.direction_le inf_le_left)
            fun hd_eq ↦ hle fun y hy ↦ vsub_vadd_mem_of_dir
              (AffineSubspace.direction_le inf_le_right (hd_eq.ge (vsub_mem_dir hy hq.1))) hq.2)
        · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]; positivity
  have hH₁_le : (H₁ : F2Set m).ncard ≤ 2 ^ (m - r) := hH_le hM₁ hdim₁ inf_le_left fun y hy hy₁ hyK ↦
    (hM'_sub hy).elim (fun ⟨_, h2⟩ ↦ h2 hyK.2) (fun ⟨_, h1⟩ ↦ h1 hy₁)
  have hH₂_le : (H₂ : F2Set m).ncard ≤ _ := hH_le hM₂ hdim₂ inf_le_right fun y hy hy₂ hyK ↦
    (hM'_sub hy).elim (fun ⟨_, h2⟩ ↦ h2 hy₂) (fun ⟨_, h1⟩ ↦ h1 hyK.1)
  have hH_sum : (H₁ : F2Set m).ncard + (H₂ : F2Set m).ncard = 2 * 2 ^ (m - r) := by
    have hnc := congrArg Set.ncard hH_union
    rwa [Set.ncard_union_eq hH_disj (Set.toFinite _) (Set.toFinite _), hM'_card,
      two_pow_add_one (by omega : m + 1 - r = m - r + 1)] at hnc
  have hH₁_eq : (H₁ : F2Set m).ncard = 2 ^ (m - r) := by dsimp only [H₁, H₂] at *; omega
  have hH₂_eq : (H₂ : F2Set m).ncard = 2 ^ (m - r) := by dsimp only [H₁, H₂] at *; omega
  have hH₁_ne : (H₁ : F2Set m).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [hH₁_eq]; positivity)
  have hdir_H := direction_eq_of_disjoint_union_eq hH₁_ne
    (Set.nonempty_of_ncard_ne_zero (by rw [hH₂_eq]; positivity))
    (Set.disjoint_iff_inter_eq_empty.mp hH_disj) hH_union
  have hfin := finrank_mono (hK_dir_eq ▸ le_inf (AffineSubspace.direction_le inf_le_right)
    (hdir_H ▸ AffineSubspace.direction_le inf_le_right) : H₁.direction ≤ K.direction)
  change rk H₁.direction ≤ rk K.direction at hfin
  rw [finrank_eq_of_ncard_eq_pow hH₁_ne hH₁_eq, hdimK] at hfin; omega

private lemma exists_flatPairDecomp_of_equalThreeHalves_v_gt {r m : ℕ} (hr3 : 3 ≤ r)
    (hrm2 : r + 2 ≤ m) {c : F2Word (m + 1)} {M₁ M₂ : AffineF2 m}
    (hM₁ : (M₁ : F2Set m).Nonempty) (hdim₁ : rk M₁.direction = m + 1 - r)
    (hM₂ : (M₂ : F2Set m).Nonempty) (hdim₂ : rk M₂.direction = m + 1 - r)
    (hK : ((M₁ ⊓ M₂ : AffineF2 m) : F2Set m).Nonempty) (hdimK : rk (M₁ ⊓ M₂).direction = m - r - 1)
    (hu_pair : HasFlatPairDecomp r m (rmSplit₀ c))
    (hdisj_uw : ∀ y, ¬ (rmSplit₀ c y ≠ 0 ∧ rmSplit₁ c y ≠ 0))
    (hv_decomp : rmSplit₀ c + rmSplit₁ c = indF M₁ + indF M₂)
    (hw_eq : 2 * hammingNorm (rmSplit₁ c) = 3 * 2 ^ (m - r))
    (ih_step : ∀ {r' : ℕ}, 1 ≤ r' → r' ≤ m → ∀ f ∈ reedMullerCode (ZMod 2) (r' : ℤ) m,
      2 ^ (m - r') < hammingNorm f → 3 * 2 ^ (m - r') ≤ 2 * hammingNorm f) :
    HasFlatPairDecomp r (m + 1) c := by
  classical have hu_mw := flatPairDecomp_mem_and_weight hu_pair
  rcases hu_pair with ⟨hr2, _, A₁, A₂, hA₁, hdimA₁, hA₂, hdimA₂, hA₁₂, hdimA₁₂, hu_eq⟩
  let u := rmSplit₀ c; let v := u + rmSplit₁ c; let K := M₁ ⊓ M₂; let N := A₁ ⊓ A₂
  rcases hK, hA₁₂ with ⟨⟨pK, hpK⟩, ⟨pN, hpN⟩⟩
  have hK_dir_eq : K.direction = M₁.direction ⊓ M₂.direction := dir_inf_of_mem_inf hpK
  have hu_le_v : ∀ y, u y ≠ 0 → v y ≠ 0 := fun y huy hvy ↦ hdisj_uw y
    ⟨huy, fun hw0 ↦ huy (by dsimp only [u, v] at hvy ⊢; rwa [Pi.add_apply, hw0, add_zero] at hvy)⟩
  have hv_mem_iff : ∀ y, v y ≠ 0 ↔ y ∈ (M₁ : F2Set m) \ M₂ ∨ y ∈ (M₂ : F2Set m) \ M₁ := fun y ↦ by
    dsimp only [v]; rw [hv_decomp, Pi.add_apply]
    by_cases h1 : y ∈ M₁ <;> by_cases h2 : y ∈ M₂
    · simp only [ne_eq, Set.mem_sdiff, SetLike.mem_coe, h1, h2, not_true_eq_false, and_false,
        or_self, iff_false, not_not, indF_of_mem h1, indF_of_mem h2]; decide
    · simp only [ne_eq, Set.mem_sdiff, SetLike.mem_coe, h1, h2, not_false_eq_true, and_true,
        false_and, or_false, iff_true, indF_of_mem h1, indF_of_notMem h2]; decide
    · simp only [ne_eq, Set.mem_sdiff, SetLike.mem_coe, h1, h2, not_false_eq_true, and_true,
        false_and, or_true, iff_true, indF_of_notMem h1, indF_of_mem h2]; decide
    · simp only [ne_eq, Set.mem_sdiff, SetLike.mem_coe, h1, h2, not_false_eq_true, and_true,
        or_self, iff_false, not_not, indF_of_notMem h1, indF_of_notMem h2]; decide
  have hv_inv : ∀ y t, t ∈ K.direction → v (y + t) = v y := fun y t ht ↦ by
    dsimp only [v]; rw [hv_decomp, Pi.add_apply, Pi.add_apply,
      indF_vadd_dir (hK_dir_eq ▸ ht).1, indF_vadd_dir (hK_dir_eq ▸ ht).2]
  obtain ⟨s, hsK, hs_not_N⟩ := exists_mem_notMem_of_finrank_lt
    (by rw [show rk N.direction = m - r - 2 from hdimA₁₂, hdimK]; omega :
      rk N.direction < rk K.direction)
  have hu_not_inv : ∃ y, u (y + s) ≠ u y := by_contra fun hall ↦ hs_not_N (not_inv_mem_inf_dir
    hrm2 hA₁ hdimA₁ hA₂ hdimA₂ ⟨pN, hpN⟩ hdimA₁₂ hu_eq fun y ↦ by_contra fun h ↦ hall ⟨y, h⟩)
  let u' := fun y ↦ u (y + s) + u y; have hu'_mem := shift_add_mem_reedMullerCode_pred s hu_mw.1
  have hu'_ne0 : u' ≠ 0 := by
    rcases hu_not_inv with ⟨y₀, hy₀⟩; intro h0; exact hy₀ ((zmod_two_add_eq_zero_iff (u y₀)
      (u (y₀ + s))).mp (by simpa [u', add_comm] using congrFun h0 y₀))
  have hu'_supp_v : ∀ y, u' y ≠ 0 → v y ≠ 0 := fun y hyu ↦ by
    by_cases huy : u y ≠ 0; · exact hu_le_v y huy
    · rw [← hv_inv y s hsK]; exact hu_le_v (y + s) fun h ↦ hyu (by
        have hu0 : u y = 0 := by by_contra hn; exact huy hn
        dsimp only [u']; rw [h, hu0, add_zero])
  have hu'_norm_le : hammingNorm u' ≤ hammingNorm v := card_le_card fun y hy ↦
    mem_filter.mpr ⟨mem_univ y, hu'_supp_v y (mem_filter.mp hy).2⟩
  have hv_norm : hammingNorm v = 3 * 2 ^ (m - r) := by
    have htri : hammingNorm v + 2 * (univ.filter fun y ↦ u y ≠ 0 ∧ rmSplit₁ c y ≠ 0).card =
        hammingNorm u + hammingNorm (rmSplit₁ c) :=
      hammingNorm_add_add_two_mul_card_support_inter u (rmSplit₁ c)
    have hdisj_card : (univ.filter fun y ↦ u y ≠ 0 ∧ rmSplit₁ c y ≠ 0).card = 0 :=
      card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun y hy ↦ hdisj_uw y (mem_filter.mp hy).2)
    have hu_n : 2 * hammingNorm u = 3 * 2 ^ (m - r) := hu_mw.2
    rw [hdisj_card, mul_zero, add_zero] at htri; omega
  have hu'_ge3 : 3 * 2 ^ (m - r) ≤ hammingNorm u' := by
    have hlt := lt_of_le_of_ne (le_hammingNorm_of_mem_reedMullerCode_zmod_two (by omega)
        hu'_mem hu'_ne0) (neq_min_weight_of_supp_v hr3 hrm2 hM₁ hdim₁ hM₂ hdim₂ ⟨pK, hpK⟩ hdimK
          hu'_mem (fun y hy ↦ (hv_mem_iff y).mp (hu'_supp_v y hy))).symm
    have h3 := ih_step (by omega) (by omega) u' hu'_mem hlt
    rw [two_pow_add_one (by omega : m - (r - 1) = m - r + 1)] at h3; omega
  have hu'_eq_v : u' = v := funext fun y ↦ zmod_two_eq_of_ne_zero_iff <| by
    simpa using Finset.ext_iff.mp (eq_of_subset_of_card_le (fun y hy ↦ mem_filter.mpr
      ⟨mem_univ y, hu'_supp_v y (mem_filter.mp hy).2⟩)
      (by omega : hammingNorm v ≤ hammingNorm u')) y
  have hw_shift : ∀ y, rmSplit₁ c y = u (y + s) := fun y ↦ by
    have h2 := congrFun hu'_eq_v y; dsimp only [u', v, Pi.add_apply] at h2
    rw [add_comm (u (y + s))] at h2; exact add_left_cancel h2.symm
  refine hasFlatPairDecomp_twistedPrism_pair hr2 (by omega) s s s hA₁ hdimA₁ hA₂ hdimA₂ ⟨pN, hpN⟩
    hdimA₁₂ (twistedPrism_inf_twistedPrism A₁ A₂ s) hu_eq ?_
  ext y; rw [hw_shift y]; dsimp only [u]
  rw [hu_eq, Pi.add_apply, Pi.add_apply, flatIndicator_map_vAddMap, flatIndicator_map_vAddMap]

private lemma kasamiTokura_v_eq_oneMin_ordered {r m : ℕ} (hr2 : 2 ≤ r) (hrm : r + 1 ≤ m)
    {d : F2Word (m + 1)} (hd : d ∈ reedMullerCode (ZMod 2) (r : ℤ) (m + 1))
    (hv_d : hammingNorm (rmSplit₀ d + rmSplit₁ d) = 2 ^ (m - (r - 1)))
    (hle_uw : hammingNorm (rmSplit₀ d) ≤ hammingNorm (rmSplit₁ d))
    (ih_r : ∀ f ∈ reedMullerCode (ZMod 2) (r : ℤ) m,
      (2 ^ (m - r) < hammingNorm f → 3 * 2 ^ (m - r) ≤ 2 * hammingNorm f) ∧
        (2 * hammingNorm f = 3 * 2 ^ (m - r) → HasFlatPairDecomp r m f)) :
    (2 ^ (m + 1 - r) < hammingNorm d → 3 * 2 ^ (m + 1 - r) ≤ 2 * hammingNorm d) ∧
      (2 * hammingNorm d = 3 * 2 ^ (m + 1 - r) → HasFlatPairDecomp r (m + 1) d) := by
  classical obtain ⟨hu_d, hv_d_mem⟩ := (mem_reedMullerCode_succ_iff (r : ℤ) d).mp hd
  let u := rmSplit₀ d; let w := rmSplit₁ d; let v := u + w
  change hammingNorm u ≤ hammingNorm w at hle_uw
  have hwt_d : hammingNorm d = hammingNorm u + hammingNorm w := hammingNorm_eq_add_split d
  have hpow_d : 2 ^ (m + 1 - r) = 2 * 2 ^ (m - r) := two_pow_add_one (by omega)
  have hv_mem' : v ∈ reedMullerCode (ZMod 2) ((r - 1 : ℕ) : ℤ) m := by
    simpa [show ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 by omega] using hv_d_mem
  obtain ⟨M, hM, hdimM, hv_flat⟩ := (mem_reedMullerCode_and_hammingNorm_eq_iff
    (r := r - 1) (m := m) (by omega) v).mp ⟨hv_mem', hv_d⟩
  have hdimM' : rk M.direction = m + 1 - r := (by omega)
  have hw_mem : w ∈ reedMullerCode (ZMod 2) (r : ℤ) m :=
    (zmod2_add_cancel_eq u w) ▸ add_mem hu_d (reedMullerCode_mono (ZMod 2) (by omega) m hv_mem')
  by_cases hu_gt : 2 ^ (m - r) < hammingNorm u
  · have h_u := (ih_r u hu_d).1 hu_gt; have step : 2 ^ (m + 1 - r) < hammingNorm d →
        3 * 2 ^ (m + 1 - r) ≤ 2 * hammingNorm d ∧ 3 * 2 ^ (m - r) ≤ 2 * hammingNorm w := by
      intro hgt; have hw_gt : 2 ^ (m - r) < hammingNorm w := by rw [hpow_d] at hgt; omega
      have h_w := (ih_r w hw_mem).1 hw_gt; rw [hpow_d]; omega
    refine ⟨fun hgt ↦ (step hgt).1, fun heq_d ↦ ?_⟩
    have : 0 < 2 ^ (m + 1 - r) := (by positivity); have h_w := (step (by omega)).2
    rw [hpow_d] at heq_d; have hw_eq3 : 2 * hammingNorm w = 3 * 2 ^ (m - r) := by omega
    have hu_pair := (ih_r u hu_d).2 (by omega)
    exact exists_flatPairDecomp_of_bothThreeHalves hr2 hu_pair.2.1 hM hdimM' hu_pair hw_eq3 hv_flat
  · by_cases hu0 : u = 0
    · have hwt_eq : hammingNorm d = 2 ^ (m + 1 - r) := by
        have hvw : v = w := by ext y; simp [v, hu0]
        rw [hwt_d, show hammingNorm u = 0 by simp [hu0], zero_add, ← hvw, hv_d]; congr 1; omega
      have : 0 < 2 ^ (m + 1 - r) := (by positivity); exact ⟨fun hgt ↦ by omega, fun heq ↦ by omega⟩
    · have hu_eq_min : hammingNorm u = 2 ^ (m - r) := le_antisymm (Nat.le_of_not_lt hu_gt)
        (le_hammingNorm_of_mem_reedMullerCode_zmod_two (by omega) hu_d hu0)
      obtain ⟨M_u, hMu, hdimMu, hu_flat⟩ := (mem_reedMullerCode_and_hammingNorm_eq_iff
        (r := r) (m := m) (by omega) u).mp ⟨hu_d, hu_eq_min⟩
      have htri : hammingNorm (u + v) + 2 * (univ.filter fun y ↦ u y ≠ 0 ∧ v y ≠ 0).card =
          hammingNorm u + hammingNorm v := hammingNorm_add_add_two_mul_card_support_inter u v
      rw [show u + v = w from zmod2_add_cancel_eq u w, hu_flat, hv_flat,
        card_support_inter_indF M_u M, ← hu_flat, ← hv_flat] at htri
      have hv_n : hammingNorm v = 2 ^ (m + 1 - r) := by rw [hv_d]; congr 1; omega
      have hwt_M : hammingNorm d =
          2 * 2 ^ (m + 1 - r) - 2 * ((M_u ⊓ M : AffineF2 m) : F2Set m).ncard := by
        rw [hv_n, hu_eq_min, hpow_d] at htri; rw [hwt_d, hu_eq_min, hpow_d]; omega
      have hpow_m2 : 2 ^ (m + 1 - r) = 4 * 2 ^ (m - r - 1) := two_pow_add_two (by omega)
      refine ⟨fun hgt_d ↦ ?_, fun heq_d ↦ ?_⟩
      · have hcard_le := ncard_inter_lt_pow_le (show ((M_u ⊓ M : AffineF2 m) : F2Set m).ncard <
            2 ^ (m - r - 1 + 1) by
          rw [show m - r - 1 + 1 = m - r by omega]; rw [hpow_d] at hgt_d hwt_M; omega)
        rw [hpow_m2] at hwt_M ⊢; omega
      · have hinter_eq' : ((M_u ⊓ M : AffineF2 m) : F2Set m).ncard = 2 ^ (m - r - 1) := by
          rw [hpow_m2] at hwt_M heq_d; omega
        have hne_inter : ((M_u ⊓ M : AffineF2 m) : F2Set m).Nonempty :=
          Set.nonempty_of_ncard_ne_zero (by rw [hinter_eq']; positivity)
        refine hasFlatPairDecomp_slice_twistedPrism hr2 hrm 0 hM hdimM' hMu hdimMu
          (by rw [map_vAddMap_zero]; exact inf_comm M M_u ▸ hne_inter)
          (by rw [map_vAddMap_zero, inf_comm M M_u]
              exact finrank_eq_of_ncard_eq_pow hne_inter hinter_eq') hu_flat ?_
        rw [map_vAddMap_zero]; dsimp only [indF]; rw [← hv_flat, ← hu_flat, add_comm]
        exact (zmod2_add_cancel_eq u w).symm

private lemma kasamiTokura_v_eq_oneMin {r m : ℕ} (hr2 : 2 ≤ r) (hrm : r + 1 ≤ m)
    {c : F2Word (m + 1)} (hc : c ∈ reedMullerCode (ZMod 2) (r : ℤ) (m + 1))
    (hv_eq_min : hammingNorm (rmSplit₀ c + rmSplit₁ c) = 2 ^ (m - (r - 1)))
    (ih_r : ∀ f ∈ reedMullerCode (ZMod 2) (r : ℤ) m,
      (2 ^ (m - r) < hammingNorm f → 3 * 2 ^ (m - r) ≤ 2 * hammingNorm f) ∧
        (2 * hammingNorm f = 3 * 2 ^ (m - r) → HasFlatPairDecomp r m f)) :
    (2 ^ (m + 1 - r) < hammingNorm c → 3 * 2 ^ (m + 1 - r) ≤ 2 * hammingNorm c) ∧
      (2 * hammingNorm c = 3 * 2 ^ (m + 1 - r) → HasFlatPairDecomp r (m + 1) c) := by
  by_cases hle : hammingNorm (rmSplit₀ c) ≤ hammingNorm (rmSplit₁ c)
  · exact kasamiTokura_v_eq_oneMin_ordered hr2 hrm hc hv_eq_min hle ih_r
  · have hres := kasamiTokura_v_eq_oneMin_ordered hr2 hrm (d := flipZeroWord c)
      (aglFuncRep_mem_reedMullerCode (ZMod 2) (aglPureTranslation flipZeroVec) hc)
      (by rwa [rmSplit₀_flipZeroWord, rmSplit₁_flipZeroWord, add_comm])
      (by rw [rmSplit₀_flipZeroWord, rmSplit₁_flipZeroWord]; omega) ih_r
    rw [hammingNorm_flipZeroWord] at hres
    exact ⟨hres.1, fun heq ↦ exists_flatPairDecomp_of_flipZeroWord (hres.2 heq)⟩

private lemma kasamiTokura_v_gt_branch {r m : ℕ} (hr3 : 3 ≤ r) (hrm1 : r + 1 ≤ m)
    {M₁ M₂ : AffineF2 m} (hM₁ : (M₁ : F2Set m).Nonempty) (hdim₁' : rk M₁.direction = m + 1 - r)
    (hM₂ : (M₂ : F2Set m).Nonempty) (hdim₂' : rk M₂.direction = m + 1 - r)
    (hK : ((M₁ ⊓ M₂ : AffineF2 m) : F2Set m).Nonempty) (hdimK' : rk (M₁ ⊓ M₂).direction = m - r - 1)
    (ih_r : ∀ f ∈ reedMullerCode (ZMod 2) (r : ℤ) m,
      (2 ^ (m - r) < hammingNorm f → 3 * 2 ^ (m - r) ≤ 2 * hammingNorm f) ∧
        (2 * hammingNorm f = 3 * 2 ^ (m - r) → HasFlatPairDecomp r m f))
    (ih_step : ∀ {r' : ℕ}, 1 ≤ r' → r' ≤ m → ∀ f ∈ reedMullerCode (ZMod 2) (r' : ℤ) m,
      2 ^ (m - r') < hammingNorm f → 3 * 2 ^ (m - r') ≤ 2 * hammingNorm f)
    {d : F2Word (m + 1)} (hd : d ∈ reedMullerCode (ZMod 2) (r : ℤ) (m + 1))
    (heq_d : 2 * hammingNorm d = 3 * 2 ^ (m + 1 - r))
    (hle_uw : hammingNorm (rmSplit₀ d) ≤ hammingNorm (rmSplit₁ d))
    (hv_flat_d : rmSplit₀ d + rmSplit₁ d = indF M₁ + indF M₂)
    (hdisj_d : ∀ y, ¬ (rmSplit₀ d y ≠ 0 ∧ rmSplit₁ d y ≠ 0)) : HasFlatPairDecomp r (m + 1) d := by
  obtain ⟨hu_d, _⟩ := (mem_reedMullerCode_succ_iff (r : ℤ) d).mp hd
  have hwt_d := hammingNorm_eq_add_split d
  have hpow_mr : 2 ^ (m + 1 - r) = 2 * 2 ^ (m - r) := two_pow_add_one (by omega)
  by_cases hu0 : rmSplit₀ d = 0
  · refine ⟨by omega, by omega, sliceFlat 1 M₁, sliceFlat 1 M₂, sliceFlat_nonempty 1 hM₁,
      by rw [finrank_direction_sliceFlat, hdim₁'], sliceFlat_nonempty 1 hM₂,
      by rw [finrank_direction_sliceFlat, hdim₂'],
      by rw [sliceFlat_inf_sliceFlat]; exact sliceFlat_nonempty 1 hK,
      by rw [sliceFlat_inf_sliceFlat, finrank_direction_sliceFlat, hdimK']; omega,
      eq_of_split_eq (by rw [rmSplit₀_add, rmSplit₀_flatIndicator_sliceFlat_one,
          rmSplit₀_flatIndicator_sliceFlat_one, add_zero, hu0])
        (by rw [rmSplit₁_add, rmSplit₁_flatIndicator_sliceFlat_one,
          rmSplit₁_flatIndicator_sliceFlat_one, ← hv_flat_d, hu0, zero_add])⟩
  · have hu_ge := le_hammingNorm_of_mem_reedMullerCode_zmod_two (by omega) hu_d hu0
    by_cases hu_gt : 2 ^ (m - r) < hammingNorm (rmSplit₀ d)
    · have hu_ge3 := (ih_r _ hu_d).1 hu_gt; rw [hpow_mr] at heq_d
      have hu_pair := (ih_r _ hu_d).2 (by rw [hwt_d] at heq_d; omega)
      exact exists_flatPairDecomp_of_equalThreeHalves_v_gt hr3 hu_pair.2.1 hM₁ hdim₁' hM₂ hdim₂'
        hK hdimK' hu_pair hdisj_d hv_flat_d (by rw [hwt_d] at heq_d; omega) ih_step
    · obtain ⟨M_u, hMu, hdimMu, hu_flat⟩ := (mem_reedMullerCode_and_hammingNorm_eq_iff
        (r := r) (m := m) (by omega) _).mp ⟨hu_d, by omega⟩
      by_cases hsub1 : M_u ≤ M₁
      · exact exists_flatPairDecomp_of_parallelSub (by omega) hrm1 hdim₁' hM₂ hdim₂' hK hdimK'
          hMu hdimMu hdisj_d hsub1 hu_flat hv_flat_d
      · by_cases hsub2 : M_u ≤ M₂
        · exact exists_flatPairDecomp_of_parallelSub (by omega) hrm1 hdim₂' hM₁ hdim₁'
            (inf_comm M₂ M₁ ▸ hK) (inf_comm M₂ M₁ ▸ hdimK') hMu hdimMu hdisj_d hsub2
            hu_flat (add_comm (indF M₁) (indF M₂) ▸ hv_flat_d)
        · exact exists_flatPairDecomp_of_crossingHyperplane (by omega) hrm1 hdim₁' hdim₂' hK
            hdimK' hMu hdimMu hdisj_d hu_flat hv_flat_d hsub1 hsub2

private lemma kasamiTokura_step : ∀ m r : ℕ, 1 ≤ r → r ≤ m →
    ∀ c ∈ reedMullerCode (ZMod 2) (r : ℤ) m,
      (2 ^ (m - r) < hammingNorm c → 3 * 2 ^ (m - r) ≤ 2 * hammingNorm c) ∧
        (2 * hammingNorm c = 3 * 2 ^ (m - r) → HasFlatPairDecomp r m c)
  | 0, r, hr, hrm, c, hc => kasamiTokura_boundary hr hrm (by omega) hc
  | m + 1, r, hr, hrm, c, hc => by
    by_cases hb : r = 1 ∨ r = m + 1 ∨ r + 1 = m + 1; · exact kasamiTokura_boundary hr hrm hb hc
    · have hr2 : 2 ≤ r := (by omega); have hrm1 : r + 1 ≤ m := (by omega)
      obtain ⟨hu_mem, hv_mem⟩ := (mem_reedMullerCode_succ_iff (r : ℤ) c).mp hc
      let u := rmSplit₀ c; let w := rmSplit₁ c; let v := u + w
      have hv_mem' : v ∈ reedMullerCode (ZMod 2) ((r - 1 : ℕ) : ℤ) m := by
        simpa [show ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 by omega] using hv_mem
      have ih_r := fun f hf ↦ kasamiTokura_step m r (by omega) (by omega) f hf
      have ih_r1 := fun f hf ↦ kasamiTokura_step m (r - 1) (by omega) (by omega) f hf
      by_cases hv0 : v = 0
      · have hwu : w = u := (zmod2_char2_finish (congrFun hv0)).symm
        have hwt : hammingNorm c = 2 * hammingNorm u := by
          rw [hammingNorm_eq_add_split]; change hammingNorm u + hammingNorm w = _; rw [hwu]; omega
        have hpow : 2 ^ (m + 1 - r) = 2 * 2 ^ (m - r) := two_pow_add_one (by omega)
        refine ⟨fun hgt ↦ ?_, fun heq ↦ ?_⟩
        · have := (ih_r u hu_mem).1 (by rw [hpow] at hgt; omega); rw [hpow]; omega
        · rcases (ih_r u hu_mem).2 (by rw [hpow] at heq; omega) with
            ⟨_, hrm2, M₁, M₂, hM₁, hdim₁, hM₂, hdim₂, hM₁₂, hdim₁₂, hu_flat⟩
          refine hasFlatPairDecomp_twistedPrism_pair hr2 hrm2 0 0 0 hM₁ hdim₁ hM₂ hdim₂ hM₁₂ hdim₁₂
            (twistedPrism_inf_twistedPrism M₁ M₂ 0) hu_flat ?_
          rw [map_vAddMap_zero, map_vAddMap_zero, ← hu_flat]; exact hwu
      · have hv_ge := le_hammingNorm_of_mem_reedMullerCode_zmod_two (by omega) hv_mem' hv0
        have htri : hammingNorm v + 2 * (univ.filter fun y ↦ u y ≠ 0 ∧ w y ≠ 0).card =
            hammingNorm u + hammingNorm w := hammingNorm_add_add_two_mul_card_support_inter u w
        have hwt : hammingNorm c = hammingNorm u + hammingNorm w := hammingNorm_eq_add_split c
        have hv_pow : 2 ^ (m - (r - 1)) = 2 ^ (m + 1 - r) := by congr 1; omega
        by_cases hv_gt : 2 ^ (m - (r - 1)) < hammingNorm v
        · have ihv := ih_r1 v hv_mem'; have hv_ge3 := ihv.1 hv_gt; rw [hv_pow] at hv_ge3
          refine ⟨fun _ ↦ by omega, fun heq ↦ ?_⟩
          have hv_eq3 : 2 * hammingNorm v = 3 * 2 ^ (m - (r - 1)) := by rw [hv_pow]; omega
          have hdisj_uw : ∀ y, ¬ (u y ≠ 0 ∧ w y ≠ 0) := fun y hy ↦ by
            have hcard0 : (univ.filter fun y ↦ u y ≠ 0 ∧ w y ≠ 0).card = 0 := by omega
            exact notMem_empty y ((card_eq_zero.mp hcard0) ▸ mem_filter.mpr ⟨mem_univ y, hy⟩)
          rcases ihv.2 hv_eq3 with ⟨_, _, M₁, M₂, hM₁, hdim₁, hM₂, hdim₂, hK, hdimK, hv_flat⟩
          have hdim₁' : rk M₁.direction = m + 1 - r := hdim₁.trans (by omega)
          have hdim₂' : rk M₂.direction = m + 1 - r := hdim₂.trans (by omega)
          have hdimK' : rk (M₁ ⊓ M₂).direction = m - r - 1 := hdimK.trans (by omega)
          have hih_s : ∀ {r' : ℕ}, 1 ≤ r' → r' ≤ m → ∀ f ∈ reedMullerCode (ZMod 2) (r' : ℤ) m,
              2 ^ (m - r') < hammingNorm f → 3 * 2 ^ (m - r') ≤ 2 * hammingNorm f :=
            fun hr' hrm' f hf hgt_f ↦ (kasamiTokura_step m _ hr' hrm' f hf).1 hgt_f
          by_cases hle_uw : hammingNorm u ≤ hammingNorm w
          · exact kasamiTokura_v_gt_branch (by omega) hrm1 hM₁ hdim₁' hM₂ hdim₂' hK hdimK' ih_r
              hih_s hc heq hle_uw hv_flat hdisj_uw
          · exact exists_flatPairDecomp_of_flipZeroWord (kasamiTokura_v_gt_branch (by omega) hrm1
              hM₁ hdim₁' hM₂ hdim₂' hK hdimK' ih_r hih_s
              (aglFuncRep_mem_reedMullerCode (ZMod 2) (aglPureTranslation flipZeroVec) hc)
              (by rw [hammingNorm_flipZeroWord]; exact heq)
              (by rw [rmSplit₀_flipZeroWord, rmSplit₁_flipZeroWord]; exact Nat.le_of_not_ge hle_uw)
              (by rw [rmSplit₀_flipZeroWord, rmSplit₁_flipZeroWord, add_comm]; exact hv_flat)
              fun y ⟨h0, h1⟩ ↦ hdisj_uw y ⟨by dsimp only [u]; rwa [← rmSplit₁_flipZeroWord c],
                by dsimp only [w]; rwa [← rmSplit₀_flipZeroWord c]⟩)
        · exact kasamiTokura_v_eq_oneMin hr2 hrm1 hc
            (le_antisymm (Nat.le_of_not_lt hv_gt) hv_ge) ih_r
end KasamiTokuraSection
/-- **Kasami–Tokura minimum-weight gap**: for `1 ≤ r ≤ m`, any codeword
`c ∈ reedMullerCode (ZMod 2) (r : ℤ) m` with Hamming weight strictly above the minimum distance
`2 ^ (m - r)` satisfies `3 * 2 ^ (m - r) ≤ 2 * hammingNorm c`. -/
theorem kasamiTokura_weight_gap {r m : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m)
    {c : (Fin m → ZMod 2) → ZMod 2} (hc : c ∈ reedMullerCode (ZMod 2) (r : ℤ) m)
    (hgt : 2 ^ (m - r) < hammingNorm c) : 3 * 2 ^ (m - r) ≤ 2 * hammingNorm c :=
  (kasamiTokura_step m r hr hrm c hc).1 hgt

/-- **Kasami–Tokura flat-pair characterization at weight $1.5 \cdot w_{\min}$**: for `1 ≤ r ≤ m`,
a binary word `c : (Fin m → ZMod 2) → ZMod 2` belongs to `reedMullerCode (ZMod 2) (r : ℤ) m` and
satisfies `2 * hammingNorm c = 3 * 2 ^ (m - r)` if and only if `2 ≤ r`, `r + 2 ≤ m`, and `c` is the
sum `flatIndicator (ZMod 2) L₁ + flatIndicator (ZMod 2) L₂` of two nonempty `(m - r)`-flats whose
intersection `L₁ ⊓ L₂` is a nonempty `(m - r - 2)`-flat. -/
theorem mem_reedMullerCode_and_two_mul_hammingNorm_eq_iff {r m : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m)
    (c : (Fin m → ZMod 2) → ZMod 2) :
    (c ∈ reedMullerCode (ZMod 2) (r : ℤ) m ∧ 2 * hammingNorm c = 3 * 2 ^ (m - r)) ↔
      2 ≤ r ∧ r + 2 ≤ m ∧
        ∃ L₁ L₂ : AffineSubspace (ZMod 2) (Fin m → ZMod 2),
          (L₁ : Set (Fin m → ZMod 2)).Nonempty ∧
          Module.finrank (ZMod 2) L₁.direction = m - r ∧
          (L₂ : Set (Fin m → ZMod 2)).Nonempty ∧
          Module.finrank (ZMod 2) L₂.direction = m - r ∧
          ((L₁ ⊓ L₂ : AffineSubspace (ZMod 2) (Fin m → ZMod 2)) : Set (Fin m → ZMod 2)).Nonempty ∧
          Module.finrank (ZMod 2) (L₁ ⊓ L₂).direction = m - r - 2 ∧
          c = flatIndicator (ZMod 2) (L₁ : Set (Fin m → ZMod 2)) +
            flatIndicator (ZMod 2) (L₂ : Set (Fin m → ZMod 2)) :=
  ⟨fun ⟨hc, heq⟩ ↦ (kasamiTokura_step m r hr hrm c hc).2 heq, flatPairDecomp_mem_and_weight⟩
end KasamiTokuraInternal
/-! ### 3. Concrete witnesses on $\mathcal{R}_2(2, 4)$ -/
section ConcreteWitnesses
/-- Positive witness at weight `1.5 * w_min = 6` in $\mathcal{R}_2(2, 4)$: the sum of
`coordOneFlat {0, 1}` and `coordOneFlat {2, 3}` lies in `reedMullerCode (ZMod 2) 2 4` and has
Hamming weight `6`. -/
theorem flatPair_weight_six_mem_reedMullerCode_two_four :
    let L₁ : AffineSubspace (ZMod 2) (Fin 4 → ZMod 2) := coordOneFlat {0, 1}
    let L₂ : AffineSubspace (ZMod 2) (Fin 4 → ZMod 2) := coordOneFlat {2, 3}
    let c := flatIndicator (ZMod 2) (L₁ : Set (Fin 4 → ZMod 2)) +
      flatIndicator (ZMod 2) (L₂ : Set (Fin 4 → ZMod 2))
    c ∈ reedMullerCode (ZMod 2) 2 4 ∧ hammingNorm c = 6 := by
  let L₁ : AffineF2 4 := coordOneFlat {0, 1}; let L₂ : AffineF2 4 := coordOneFlat {2, 3}
  have hinf : L₁ ⊓ L₂ = coordOneFlat univ := by
    ext x; simp only [L₁, L₂, AffineSubspace.mem_inf_iff, mem_coordOneFlat_iff, mem_insert,
      mem_singleton, mem_univ, true_implies]
    exact ⟨fun ⟨h1, h2⟩ j ↦ by fin_cases j <;> simp [h1, h2],
      fun h ↦ ⟨fun _ _ ↦ h _, fun _ _ ↦ h _⟩⟩
  have hres := (mem_reedMullerCode_and_two_mul_hammingNorm_eq_iff (r := 2) (m := 4)
    (by omega) (by omega) _).mpr ⟨by omega, by omega, L₁, L₂, coordAffineSubspace_nonempty _ _,
      by rw [finrank_direction_coordOneFlat]; decide, coordAffineSubspace_nonempty _ _,
      by rw [finrank_direction_coordOneFlat]; decide, ⟨1, by rw [hinf]; exact fun _ _ ↦ rfl⟩,
      by rw [hinf, finrank_direction_coordOneFlat]; decide, rfl⟩
  exact ⟨hres.1, Nat.mul_left_cancel (by decide : 0 < 2)
    (by dsimp only [L₁, L₂] at hres; exact hres.2)⟩

/-- Negative weight-gap sharpness witness on $\mathcal{R}_2(2, 4)$: no codeword has Hamming weight
`5`, strictly between $w_{\min} = 4$ and $1.5\,w_{\min} = 6$. -/
theorem not_exists_mem_reedMullerCode_two_four_hammingNorm_five :
    ¬ ∃ c ∈ reedMullerCode (ZMod 2) 2 4, hammingNorm c = 5 := by
  rintro ⟨c, hc, h5⟩
  have := kasamiTokura_weight_gap (r := 2) (m := 4) (by omega) (by omega) hc (by omega); omega
end ConcreteWitnesses
end InformationTheory
