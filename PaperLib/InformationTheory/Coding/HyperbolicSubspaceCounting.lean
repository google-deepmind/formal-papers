module

public import PaperLib.InformationTheory.Coding.SpherePacking
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.LinearCombination

/-!
# Hyperbolic Bilinear Spaces, Subspace Counting, and Pless–Pierce Double Counting

This module develops hyperbolic-plane induction and double-counting formulas over finite fields
for isotropic vectors, self-dual subspaces of hyperbolic symmetric bilinear spaces, and Lagrangian
subspaces of nondegenerate alternating bilinear spaces, together with the Pless–Pierce
double-counting existence lemmas for linear codes of prescribed minimum Hamming distance.

## Main declarations
* `InformationTheory.HasHyperbolicDiscr`, `InformationTheory.hasHyperbolicDiscr_def`,
  `InformationTheory.HasHyperbolicDiscr.forall_basis`: basis-independent discriminant criterion
  `det (B.toMatrix b) = (-1) ^ r * c ^ 2` (`c ≠ 0`) for a `2 * r`-dimensional symmetric space.
* `InformationTheory.exists_isotropic_of_hasHyperbolicDiscr` and
  `InformationTheory.exists_hyperbolicPair_and_discr`: isotropic vector existence and
  hyperbolic-plane splitting `V = span {v, w} ⊕ P⊥` preserving `HasHyperbolicDiscr`.
* `InformationTheory.natCard_isotropic_of_hasHyperbolicDiscr`,
  `InformationTheory.natCard_selfDual_of_hasHyperbolicDiscr`, and
  `InformationTheory.natCard_lagrangians_of_isAlt`: exact counts of isotropic vectors, self-dual
  subspaces, and alternating Lagrangian subspaces.
* `InformationTheory.exists_good_code_of_natCard`,
  `InformationTheory.le_hammingMinDist_of_submodule`, and
  `InformationTheory.exists_isSelfDual_of_lagrangian_equiv`: Pless–Pierce double-counting
  existence lemmas for codes and self-dual codes with minimum distance at least `d`.

## References

* Maouche Youcef, *Linear codes with arbitrary dimensional hull and pure LCD code*,
  arXiv:2306.00285 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace InformationTheory

/-! ### Internal bilinear-form and double-counting helpers -/

section Helpers

private lemma mem_orthogonal_span_pair_iff {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (B : LinearMap.BilinForm F V) (v w x : V) :
    x ∈ B.orthogonal (Submodule.span F ({v, w} : Set V)) ↔ B v x = 0 ∧ B w x = 0 := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  refine ⟨fun hx ↦ ⟨hx v (Submodule.subset_span (by simp)),
    hx w (Submodule.subset_span (by simp))⟩, fun ⟨hvx, hwx⟩ p hp ↦ ?_⟩
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by simp [ha, hb])
    (fun _ _ _ ha ↦ by simp [ha]) hp
  rintro y (rfl | rfl); exacts [hvx, hwx]

private lemma linearIndependent_pair_of_hyperbolic {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {B : LinearMap.BilinForm F V} {v w : V}
    (hvv : B v v = 0) (hvw : B v w = 1) (hwv : B w v ≠ 0) :
    LinearIndependent F ![v, w] := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hsum : c 0 • v + c 1 • w = 0 := by simpa [Fin.sum_univ_two] using hc
  have hc1 : c 1 = 0 := by simpa [map_add, map_smul, hvv, hvw] using congrArg (B v) hsum
  have hc0 : c 0 = 0 := by simpa [hc1, hwv] using congrArg (B w) hsum
  intro i; fin_cases i <;> assumption

private lemma finrank_orthogonal_span_singleton {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {B : LinearMap.BilinForm F V} (hRefl : B.IsRefl)
    (hND : B.Nondegenerate) {v : V} (hv : v ≠ 0) :
    Module.finrank F (B.orthogonal (F ∙ v)) = Module.finrank F V - 1 := by
  have hadd := LinearMap.BilinForm.finrank_add_finrank_orthogonal hRefl (F ∙ v)
  rw [LinearMap.BilinForm.orthogonal_top_eq_bot hND, inf_bot_eq, finrank_bot, add_zero,
    finrank_span_singleton hv] at hadd
  change 1 + Module.finrank F (B.orthogonal (F ∙ v)) = Module.finrank F V at hadd; omega

private lemma exists_symplectic_partner {F W : Type*} [Field F] [AddCommGroup W] [Module F W]
    {ω : LinearMap.BilinForm F W} (hAlt : ω.IsAlt) (hND : ω.Nondegenerate) {v : W} (hv : v ≠ 0) :
    ∃ w : W, ω v w = 1 ∧ ω w v ≠ 0 := by
  have hexu : ∃ u : W, ω v u ≠ 0 := by by_contra hall; push Not at hall; exact hv (hND.1 v hall)
  obtain ⟨u, hvu⟩ := hexu
  have hvw : ω v ((ω v u)⁻¹ • u) = 1 := by simp [inv_mul_cancel₀ hvu]
  exact ⟨(ω v u)⁻¹ • u, hvw, by rw [← hAlt.neg_eq v _, hvw]; exact neg_ne_zero.mpr one_ne_zero⟩

private lemma natCard_selfDual_of_finrank_zero {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (B : LinearMap.BilinForm F V)
    (hdim : Module.finrank F V = 0) :
    Nat.card {W : Submodule F V // B.orthogonal W = W} = 1 := by
  have : Subsingleton V := Module.finrank_zero_iff.mp hdim
  have : Unique {W : Submodule F V // B.orthogonal W = W} :=
    ⟨⟨⊥, Subsingleton.elim _ _⟩, fun W ↦ Subtype.ext (Subsingleton.elim W.val ⊥)⟩
  simp

private lemma eq_prod_range_succ_of_mul_sub_one {N q m A P : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m)
    (h : N * (q ^ m - 1) = ((q ^ m - 1) * A) * P) : N = P * A := by
  have hpos : 0 < q ^ m - 1 := by
    have : 2 ≤ q ^ m := hq.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < q) hm)
    omega
  exact Nat.eq_of_mul_eq_mul_right hpos (by
    calc N * (q ^ m - 1) = ((q ^ m - 1) * A) * P := h
      _ = (P * A) * (q ^ m - 1) := by ring)

/-- In any finite field `F` with `d₁ ≠ 0` and `d₂ ≠ 0`, `d₁ * x ^ 2 + d₂ * y ^ 2 = -d₃` has a
solution `(x, y) : F × F`. -/
private lemma exists_sq_add_sq_eq_neg {F : Type*} [Field F] [Finite F]
    {d₁ d₂ : F} (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (d₃ : F) :
    ∃ x y : F, d₁ * x ^ 2 + d₂ * y ^ 2 = -d₃ := by
  classical
  have := Fintype.ofFinite F
  let S : Finset F := Finset.univ.image (fun x : F ↦ x ^ 2)
  let fib (y : F) : Finset F := Finset.univ.filter fun x : F ↦ x ^ 2 = y
  have h0S : (0 : F) ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
  have hcard_lt : Fintype.card F < 2 * S.card := by
    have hpart : Fintype.card F = ∑ y ∈ S, (fib y).card := by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := fun x : F ↦ x ^ 2) (t := S)
        fun x _ ↦ Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩]
    have hle2 : ∀ y ∈ S.erase 0, (fib y).card ≤ 2 := fun y hy ↦ by
      obtain ⟨x₀, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hy)
      refine (Finset.card_le_card (t := {x₀, -x₀}) fun x hx ↦ ?_).trans Finset.card_le_two
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (Finset.mem_filter.mp hx).2 with rfl | rfl <;> simp
    have hsum_le : ∑ y ∈ S, (fib y).card ≤ 1 + 2 * (S.card - 1) := by
      rw [← Finset.add_sum_erase _ _ h0S, show fib 0 = {0} by ext x; simp [fib],
        Finset.card_singleton]
      have h1 := Finset.sum_le_sum hle2
      rw [Finset.sum_const, smul_eq_mul, mul_comm, Finset.card_erase_of_mem h0S] at h1; omega
    have hSpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨0, h0S⟩
    omega
  let A : Finset F := S.image (fun s ↦ d₁ * s)
  let B : Finset F := S.image (fun s ↦ -d₃ - d₂ * s)
  have hnotdisj : ¬ Disjoint A B := fun hdisj ↦ by
    have hle : (A ∪ B).card ≤ Fintype.card F := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective S (mul_right_injective₀ hd₁),
      Finset.card_image_of_injective S fun _ _ hab ↦
        mul_right_injective₀ hd₂ (by linear_combination -hab)] at hle; omega
  obtain ⟨_, hzA, hzB⟩ := Finset.not_disjoint_iff.mp hnotdisj
  obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp hzA
  obtain ⟨s₂, hs₂, hEq⟩ := Finset.mem_image.mp hzB
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hs₁
  obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hs₂
  exact ⟨x, y, by linear_combination -hEq⟩

/-- Unified bijection between self-dual subspaces of a reflexive bilinear space `(V, B)` containing
`v` and self-dual subspaces of `P⊥`, where `P = span {v, w}` is a hyperbolic plane. -/
private noncomputable def selfDualContainingEquiv {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {B : LinearMap.BilinForm F V} (hRefl : B.IsRefl)
    {v w : V} (hvv : B v v = 0) (hvw : B v w = 1) (hwv : B w v ≠ 0) :
    {W : Submodule F V // B.orthogonal W = W ∧ v ∈ W} ≃
      {U : Submodule F (B.orthogonal (Submodule.span F ({v, w} : Set V))) //
        (B.restrict (B.orthogonal (Submodule.span F ({v, w} : Set V)))).orthogonal U = U} := by
  let Q : Submodule F V := B.orthogonal (Submodule.span F ({v, w} : Set V))
  have hmemQ : ∀ x : V, x ∈ Q ↔ B v x = 0 ∧ B w x = 0 := mem_orthogonal_span_pair_iff B v w
  have hdecomp : ∀ x : V, B v x = 0 → ∃ a : F, x - a • v ∈ Q := fun x hvx ↦
    ⟨(B w v)⁻¹ * B w x, (hmemQ _).mpr ⟨by simp [hvx, hvv], by
      simp only [map_sub, map_smul, smul_eq_mul]; field_simp [hwv]; ring⟩⟩
  refine
    { toFun := fun ⟨W, hW, hvW⟩ ↦ ⟨W.comap Q.subtype, by
        ext ⟨u, hu⟩
        simp only [LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_comap,
          Submodule.coe_subtype, LinearMap.BilinForm.restrict_apply]
        refine ⟨fun hu_orth ↦ ?_, fun huW ⟨y, _⟩ hyW ↦
          (LinearMap.BilinForm.mem_orthogonal_iff.mp (hW.symm ▸ huW)) y hyW⟩
        rw [← hW, LinearMap.BilinForm.mem_orthogonal_iff]; intro x hxW
        obtain ⟨a, hxaQ⟩ :=
          hdecomp x ((LinearMap.BilinForm.mem_orthogonal_iff.mp (hW.symm ▸ hxW)) v hvW)
        have h1 : B (x - a • v) u = 0 :=
          hu_orth ⟨x - a • v, hxaQ⟩ (W.sub_mem hxW (W.smul_mem a hvW))
        rw [show B x u = B (x - a • v) u + a * B v u by simp [map_sub, map_smul],
          h1, ((hmemQ u).mp hu).1, mul_zero, add_zero]⟩
      invFun := fun ⟨U, hU⟩ ↦ ⟨(F ∙ v) ⊔ U.map Q.subtype, ⟨by
        ext z; rw [LinearMap.BilinForm.mem_orthogonal_iff]
        refine ⟨fun hz ↦ ?_, fun hz x hx ↦ ?_⟩
        · obtain ⟨a, hzaQ⟩ :=
            hdecomp z (hz v (Submodule.mem_sup_left (Submodule.mem_span_singleton_self v)))
          have hzaU : ⟨z - a • v, hzaQ⟩ ∈ U := by
            rw [← hU, LinearMap.BilinForm.mem_orthogonal_iff]; intro ⟨y, hyQ⟩ hyU
            simp [LinearMap.BilinForm.restrict_apply, map_sub, map_smul,
              hz y (Submodule.mem_sup_right (Submodule.mem_map_of_mem hyU)),
              hRefl.eq_zero ((hmemQ y).mp hyQ).1]
          rw [show z = a • v + (z - a • v) by abel]
          exact Submodule.add_mem_sup (Submodule.smul_mem _ a (Submodule.mem_span_singleton_self v))
            (Submodule.mem_map_of_mem hzaU)
        · obtain ⟨_, hx₁, _, hx₂, rfl⟩ := Submodule.mem_sup.mp hx
          obtain ⟨_, hz₁, _, hz₂, rfl⟩ := Submodule.mem_sup.mp hz
          obtain ⟨_, rfl⟩ := Submodule.mem_span_singleton.mp hx₁
          obtain ⟨_, rfl⟩ := Submodule.mem_span_singleton.mp hz₁
          obtain ⟨⟨ux, huxQ⟩, huxU, rfl⟩ := Submodule.mem_map.mp hx₂
          obtain ⟨⟨uz, huzQ⟩, huzU, rfl⟩ := Submodule.mem_map.mp hz₂
          have h3 : B ux uz = 0 :=
            (LinearMap.BilinForm.mem_orthogonal_iff.mp (hU.symm ▸ huzU)) ⟨ux, huxQ⟩ huxU
          simp [map_add, map_smul, hvv, ((hmemQ uz).mp huzQ).1,
            hRefl.eq_zero ((hmemQ ux).mp huxQ).1, h3],
        Submodule.mem_sup_left (Submodule.mem_span_singleton_self v)⟩⟩
      left_inv := fun ⟨W, hW, hvW⟩ ↦ by
        apply Subtype.ext; ext z
        refine ⟨fun hz ↦ ?_, fun hzW ↦ ?_⟩
        · obtain ⟨_, hz₁, _, hz₂, rfl⟩ := Submodule.mem_sup.mp hz
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz₁
          obtain ⟨⟨_, _⟩, huW, rfl⟩ := Submodule.mem_map.mp hz₂
          exact W.add_mem (W.smul_mem c hvW) huW
        · obtain ⟨a, hzaQ⟩ :=
          hdecomp z ((LinearMap.BilinForm.mem_orthogonal_iff.mp (hW.symm ▸ hzW)) v hvW)
          rw [show z = a • v + (z - a • v) by abel]
          exact Submodule.add_mem_sup (Submodule.smul_mem _ a (Submodule.mem_span_singleton_self v))
            (Submodule.mem_map.mpr ⟨⟨z - a • v, hzaQ⟩, W.sub_mem hzW (W.smul_mem a hvW), rfl⟩)
      right_inv := fun ⟨U, hU⟩ ↦ by
        apply Subtype.ext; ext ⟨u, huQ⟩
        simp only [Submodule.mem_comap, Submodule.coe_subtype]
        refine ⟨fun hu ↦ ?_, fun huU ↦ Submodule.mem_sup_right (Submodule.mem_map_of_mem huU)⟩
        obtain ⟨_, hz₁, _, hz₂, hsum⟩ := Submodule.mem_sup.mp hu
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz₁
        obtain ⟨⟨u', hu'Q⟩, hu'U, rfl⟩ := Submodule.mem_map.mp hz₂
        have hc : c = 0 := by
          simpa [map_add, map_smul, hvw, hRefl.eq_zero ((hmemQ u).mp huQ).2,
            hRefl.eq_zero ((hmemQ u').mp hu'Q).2] using congrArg (fun x ↦ B x w) hsum
        subst hc; simp only [zero_smul, zero_add] at hsum
        exact (Subtype.ext hsum : (⟨u', hu'Q⟩ : Q) = ⟨u, huQ⟩) ▸ hu'U }

/-- Every self-dual subspace `W` of a finite-dimensional nondegenerate reflexive space `(V, B)`
satisfies `2 * finrank F W = finrank F V`. -/
private lemma two_mul_finrank_eq_of_orthogonal_eq {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {B : LinearMap.BilinForm F V} (hRefl : B.IsRefl) (hND : B.Nondegenerate)
    {W : Submodule F V} (hW : B.orthogonal W = W) :
    2 * Module.finrank F W = Module.finrank F V := by
  have hadd := LinearMap.BilinForm.finrank_add_finrank_orthogonal hRefl W
  rw [LinearMap.BilinForm.orthogonal_top_eq_bot hND, inf_bot_eq, finrank_bot, add_zero, hW] at hadd
  omega

/-- Double-counting identity for self-dual subspaces and nonzero isotropic vectors in any
`2 * s`-dimensional nondegenerate reflexive bilinear space `(V, B)`. -/
private lemma natCard_selfDual_mul_sub_one {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Finite V] {B : LinearMap.BilinForm F V}
    (hRefl : B.IsRefl) (hND : B.Nondegenerate) {s : ℕ} (hdim : Module.finrank F V = 2 * s)
    {k : ℕ} (hconst : ∀ v : V, v ≠ 0 → B v v = 0 →
      Nat.card {W : Submodule F V // B.orthogonal W = W ∧ v ∈ W} = k) :
    Nat.card {W : Submodule F V // B.orthogonal W = W} * (Fintype.card F ^ s - 1) =
      (Nat.card {v : V // B v v = 0} - 1) * k := by
  classical
  have := Fintype.ofFinite V
  let SD : Finset (Submodule F V) := Finset.univ.filter fun W : Submodule F V ↦ B.orthogonal W = W
  let Iso : Finset V := (Finset.univ.filter fun v : V ↦ B v v = 0).erase 0
  have hLHS : ∑ W ∈ SD, (Iso.filter fun v ↦ v ∈ W).card = SD.card * (Fintype.card F ^ s - 1) := by
    have hterm : ∀ W ∈ SD, (Iso.filter fun v ↦ v ∈ W).card = Fintype.card F ^ s - 1 := fun W hW ↦ by
      have hWsd : B.orthogonal W = W := (Finset.mem_filter.mp hW).2
      have hfinW : Module.finrank F W = s := by
        have := two_mul_finrank_eq_of_orthogonal_eq hRefl hND hWsd; omega
      have hbij : (Iso.filter fun v ↦ v ∈ W).card = (Finset.univ.erase (0 : W)).card :=
        Finset.card_bij (fun v hv ↦ ⟨v, (Finset.mem_filter.mp hv).2⟩)
          (fun v hv ↦ Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp
            (Finset.mem_filter.mp hv).1).1 (congrArg Subtype.val h), Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun u hu ↦ ⟨u.val, Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hu).1 (Subtype.ext h),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (LinearMap.BilinForm.mem_orthogonal_iff.mp
                    (hWsd.symm ▸ u.property)) u.val u.property⟩⟩,
              u.property⟩, rfl⟩)
      rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Module.card_eq_pow_finrank (K := F) (V := W), hfinW]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hRHS : ∑ v ∈ Iso, (SD.filter fun W ↦ v ∈ W).card = Iso.card * k := by
    have hterm : ∀ v ∈ Iso, (SD.filter fun W ↦ v ∈ W).card = k := fun v hv ↦ by
      rw [show SD.filter (fun W ↦ v ∈ W) =
          Finset.univ.filter fun W : Submodule F V ↦ B.orthogonal W = W ∧ v ∈ W by ext W; simp [SD],
        ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact hconst v (Finset.mem_erase.mp hv).1 (Finset.mem_filter.mp (Finset.mem_erase.mp hv).2).2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← show Iso.card =
      Nat.card {v : V // B v v = 0} - 1 by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩),
      Nat.card_eq_fintype_card, Fintype.card_subtype], ← hLHS,
    show ∑ W ∈ SD, (Iso.filter fun v ↦ v ∈ W).card = ∑ v ∈ Iso, (SD.filter fun W ↦ v ∈ W).card by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm, hRHS]

/-- A hyperbolic plane `P = span {v, w}` (`B v v = 0`, `B w w = 0`, `B v w = 1`, `B w v ≠ 0`)
has nondegenerate restriction `B|_P`, `IsCompl P P⊥`, nondegenerate `B|_{P⊥}`, `finrank P = 2`,
and `finrank P⊥ + 2 = finrank V`. -/
private lemma hyperbolicPlane_props {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {B : LinearMap.BilinForm F V} (hRefl : B.IsRefl) (hND : B.Nondegenerate)
    {v w : V} (hvv : B v v = 0) (hww : B w w = 0) (hvw : B v w = 1) (hwv : B w v ≠ 0) :
    (B.restrict (Submodule.span F ({v, w} : Set V))).Nondegenerate ∧
      IsCompl (Submodule.span F ({v, w} : Set V))
        (B.orthogonal (Submodule.span F ({v, w} : Set V))) ∧
      (B.restrict (B.orthogonal (Submodule.span F ({v, w} : Set V)))).Nondegenerate ∧
      Module.finrank F (Submodule.span F ({v, w} : Set V)) = 2 ∧
      Module.finrank F (B.orthogonal (Submodule.span F ({v, w} : Set V))) + 2 =
        Module.finrank F V := by
  let P := Submodule.span F ({v, w} : Set V)
  have hspan : Submodule.span F (Set.range ![v, w]) = P := by congr 1; ext x; simp [or_comm]
  have hfinP : Module.finrank F P = 2 := by
    rw [← hspan, finrank_span_eq_card (linearIndependent_pair_of_hyperbolic hvv hvw hwv),
      Fintype.card_fin]
  have hP_sepL : (B.restrict P).SeparatingLeft := fun ⟨x, hx⟩ h0 ↦ by
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hspan.symm ▸ hx)
    have hsum : (c.sum fun i a ↦ a • ![v, w] i) = c 0 • v + c 1 • w := by
      rw [Finsupp.sum_fintype c (fun i a ↦ a • ![v, w] i) (fun _ ↦ zero_smul _ _),
        Fin.sum_univ_two]; rfl
    have hc0 : c 0 = 0 := by
      simpa [hsum, map_add, map_smul, hvw, hww] using h0 ⟨w, Submodule.subset_span (by simp)⟩
    have hc1 : c 1 = 0 := by
      simpa [hsum, hc0, hwv] using h0 ⟨v, Submodule.subset_span (by simp)⟩
    apply Subtype.ext; simp [hsum, hc0, hc1]
  have hP_nd : (B.restrict P).Nondegenerate :=
    ⟨hP_sepL, fun y hy ↦ hP_sepL y fun x ↦ hRefl.eq_zero (hy x)⟩
  have hcompl : IsCompl P (B.orthogonal P) :=
    LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate hRefl hP_nd
  have hadd := LinearMap.BilinForm.finrank_add_finrank_orthogonal hRefl P
  rw [LinearMap.BilinForm.orthogonal_top_eq_bot hND, inf_bot_eq, finrank_bot, add_zero,
    hfinP] at hadd
  exact ⟨hP_nd, hcompl, LinearMap.BilinForm.nondegenerate_restrict_of_disjoint_orthogonal B hRefl
    (by rw [LinearMap.BilinForm.orthogonal_orthogonal hND hRefl P]; exact hcompl.disjoint.symm),
    hfinP, by change 2 + Module.finrank F (B.orthogonal (Submodule.span F ({v, w} : Set V))) =
      Module.finrank F V at hadd; omega⟩

end Helpers

/-! ### Hyperbolic symmetric bilinear spaces and subspace counting -/

section HyperbolicSymmetric

/-- Discriminant condition for a `2 * r`-dimensional symmetric bilinear space `(V, B)` to be
hyperbolic: in some basis `b : Module.Basis (Fin (2 * r)) F V`,
`det (B.toMatrix b) = (-1) ^ r * c ^ 2` for some `c ≠ 0`. -/
def HasHyperbolicDiscr {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (B : LinearMap.BilinForm F V) (r : ℕ) : Prop :=
  ∃ (b : Module.Basis (Fin (2 * r)) F V) (c : F),
    c ≠ 0 ∧ (LinearMap.BilinForm.toMatrix b B).det = (-1 : F) ^ r * c ^ 2

/-- Definitional unfolding of `HasHyperbolicDiscr`. -/
@[simp]
theorem hasHyperbolicDiscr_def {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (B : LinearMap.BilinForm F V) (r : ℕ) :
    HasHyperbolicDiscr B r ↔
      ∃ (b : Module.Basis (Fin (2 * r)) F V) (c : F),
        c ≠ 0 ∧ (LinearMap.BilinForm.toMatrix b B).det = (-1 : F) ^ r * c ^ 2 :=
  Iff.rfl

/-- If `HasHyperbolicDiscr B r` holds, the discriminant condition holds in every basis. -/
theorem HasHyperbolicDiscr.forall_basis {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {B : LinearMap.BilinForm F V} {r : ℕ}
    (h : HasHyperbolicDiscr B r) (b' : Module.Basis (Fin (2 * r)) F V) :
    ∃ c' : F, c' ≠ 0 ∧ (LinearMap.BilinForm.toMatrix b' B).det = (-1 : F) ^ r * c' ^ 2 := by
  obtain ⟨b, c, hc, hdet⟩ := h
  have hdet_eq : (LinearMap.BilinForm.toMatrix b' B).det =
      (b.toMatrix b').det ^ 2 * (LinearMap.BilinForm.toMatrix b B).det := by
    rw [← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b b' B, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose]; ring
  have hP_ne : (b.toMatrix b').det ≠ 0 := by
    have hmul := congrArg Matrix.det (b.toMatrix_mul_toMatrix_flip b')
    rw [Matrix.det_mul, Matrix.det_one] at hmul; exact left_ne_zero_of_mul_eq_one hmul
  exact ⟨(b.toMatrix b').det * c, mul_ne_zero hP_ne hc, by rw [hdet_eq, hdet]; ring⟩

/-- Every nondegenerate symmetric bilinear space `(V, B)` of dimension `2 * r` (`r ≥ 1`) over a
finite field `F` satisfying `HasHyperbolicDiscr B r` contains a nonzero isotropic vector. -/
theorem exists_isotropic_of_hasHyperbolicDiscr {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {B : LinearMap.BilinForm F V} (hSymm : B.IsSymm) (hND : B.Nondegenerate)
    {r : ℕ} (hr : 1 ≤ r) (hdim : Module.finrank F V = 2 * r)
    (hdiscr : HasHyperbolicDiscr B r) :
    ∃ v : V, v ≠ 0 ∧ B v v = 0 := by
  have hRefl := hSymm.isRefl
  have hV_nt : Nontrivial V := Module.nontrivial_of_finrank_pos (R := F) (M := V) (by omega)
  by_cases hr1 : r = 1
  · subst hr1
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    by_cases h0 : B v₀ v₀ = 0
    · exact ⟨v₀, hv₀, h0⟩
    · have hQ_nt : Nontrivial (B.orthogonal (F ∙ v₀)) :=
        Module.nontrivial_of_finrank_pos (R := F) (M := B.orthogonal (F ∙ v₀))
          (by rw [finrank_orthogonal_span_singleton hRefl hND hv₀]; omega)
      obtain ⟨⟨v₁, hv₁Q⟩, hv₁_ne⟩ := exists_ne (0 : B.orthogonal (F ∙ v₀))
      have hv₁ : v₁ ≠ 0 := fun h ↦ hv₁_ne (Subtype.ext h)
      have hv₀₁ : B v₀ v₁ = 0 :=
        (LinearMap.BilinForm.mem_orthogonal_iff.mp hv₁Q) v₀ (Submodule.mem_span_singleton_self v₀)
      have hv₁₀ : B v₁ v₀ = 0 := hSymm.eq_iff.mp hv₀₁
      have hli : LinearIndependent F ![v₀, v₁] := by
        rw [Fintype.linearIndependent_iff]; intro a ha
        have hsum : a 0 • v₀ + a 1 • v₁ = 0 := by simpa [Fin.sum_univ_two] using ha
        have ha0 : a 0 = 0 := by simpa [map_add, map_smul, hv₀₁, h0] using congrArg (B v₀) hsum
        have ha1 : a 1 = 0 := by simp [ha0] at hsum; exact hsum.resolve_right hv₁
        intro i; fin_cases i <;> assumption
      let b' : Module.Basis (Fin 2) F V :=
        basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim])
      obtain ⟨c, -, hdet⟩ := hdiscr.forall_basis b'
      have hmat : LinearMap.BilinForm.toMatrix b' B =
        Matrix.of ![![B v₀ v₀, 0], ![0, B v₁ v₁]] := by
        ext i j; rw [LinearMap.BilinForm.toMatrix_apply]
        fin_cases i <;> fin_cases j <;> simp [b', hv₀₁, hv₁₀]
      rw [hmat, Matrix.det_fin_two] at hdet
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
        sub_zero, pow_one] at hdet
      refine ⟨c • v₀ + (B v₀ v₀) • v₁, fun hzero ↦ h0 (Fintype.linearIndependent_iff.mp hli
        ![c, B v₀ v₀] (by simpa [Fin.sum_univ_two] using hzero) 1), ?_⟩
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hv₀₁, hv₁₀, mul_zero, add_zero, zero_add]
      linear_combination (B v₀ v₀) * hdet
  · obtain ⟨v₁, hv₁⟩ := exists_ne (0 : V)
    by_cases h1 : B v₁ v₁ = 0
    · exact ⟨v₁, hv₁, h1⟩
    · let V₁ := B.orthogonal (F ∙ v₁)
      have hV₁_nd : (B.restrict V₁).Nondegenerate :=
        LinearMap.BilinForm.restrict_nondegenerate_orthogonal_spanSingleton B hND hRefl h1
      have hV₁_nt : Nontrivial V₁ := Module.nontrivial_of_finrank_pos (R := F) (M := V₁)
        (by rw [finrank_orthogonal_span_singleton hRefl hND hv₁]; omega)
      obtain ⟨⟨v₂, hv₂_mem⟩, hv₂_ne⟩ := exists_ne (0 : V₁)
      have hv₂ : v₂ ≠ 0 := fun h ↦ hv₂_ne (Subtype.ext h)
      by_cases h2 : B v₂ v₂ = 0
      · exact ⟨v₂, hv₂, h2⟩
      · let V₂ := (B.restrict V₁).orthogonal (F ∙ (⟨v₂, hv₂_mem⟩ : V₁))
        have hV₂_nt : Nontrivial V₂ := Module.nontrivial_of_finrank_pos (R := F) (M := V₂) (by
          rw [finrank_orthogonal_span_singleton (hSymm.restrict V₁).isRefl hV₁_nd hv₂_ne,
            finrank_orthogonal_span_singleton hRefl hND hv₁]; omega)
        obtain ⟨⟨⟨v₃, hv₃_mem₁⟩, hv₃_mem₂⟩, hv₃_ne⟩ := exists_ne (0 : V₂)
        have hv₃ : v₃ ≠ 0 := fun h ↦ hv₃_ne (Subtype.ext (Subtype.ext h))
        by_cases h3 : B v₃ v₃ = 0
        · exact ⟨v₃, hv₃, h3⟩
        · have h12 : B v₁ v₂ = 0 := (LinearMap.BilinForm.mem_orthogonal_iff.mp hv₂_mem) v₁
            (Submodule.mem_span_singleton_self v₁)
          have h13 : B v₁ v₃ = 0 := (LinearMap.BilinForm.mem_orthogonal_iff.mp hv₃_mem₁) v₁
            (Submodule.mem_span_singleton_self v₁)
          have h23 : B v₂ v₃ = 0 := (LinearMap.BilinForm.mem_orthogonal_iff.mp hv₃_mem₂)
            ⟨v₂, hv₂_mem⟩ (Submodule.mem_span_singleton_self _)
          have hli := LinearMap.BilinForm.linearIndependent_of_iIsOrtho (B := B)
            (v := ![v₁, v₂, v₃]) (by
              rw [LinearMap.BilinForm.iIsOrtho_def]; intro i j hij
              fin_cases i <;> fin_cases j <;> simp_all [hSymm.eq_iff.mp h12, hSymm.eq_iff.mp h13,
                hSymm.eq_iff.mp h23]) (fun i ↦ by fin_cases i <;> simp [h1, h2, h3])
          obtain ⟨x, y, hxy⟩ := exists_sq_add_sq_eq_neg h1 h2 (B v₃ v₃)
          refine ⟨x • v₁ + y • v₂ + v₃, fun hzero ↦ one_ne_zero (Fintype.linearIndependent_iff.mp
            hli ![x, y, 1] (by simpa [Fin.sum_univ_three, one_smul] using hzero) 2), ?_⟩
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
            h12, h13, h23, hSymm.eq_iff.mp h12, hSymm.eq_iff.mp h13, hSymm.eq_iff.mp h23,
            mul_zero, add_zero, zero_add]
          linear_combination hxy

/-- Given a nonzero isotropic vector `v` in `(V, B)` (`2 ≠ 0`), constructs a hyperbolic partner `w`
and proves that `P⊥` inherits `HasHyperbolicDiscr (B.restrict P⊥) (r - 1)`. -/
theorem exists_hyperbolicPair_and_discr {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (h2 : (2 : F) ≠ 0)
    {B : LinearMap.BilinForm F V} (hSymm : B.IsSymm) (hND : B.Nondegenerate)
    {r : ℕ} (hr : 1 ≤ r) (hdim : Module.finrank F V = 2 * r)
    (hdiscr : HasHyperbolicDiscr B r) {v : V} (hv : v ≠ 0) (hvv : B v v = 0) :
    ∃ w : V, B v w = 1 ∧ B w w = 0 ∧
      HasHyperbolicDiscr (B.restrict (B.orthogonal (Submodule.span F ({v, w} : Set V))))
        (r - 1) := by
  have hexu : ∃ u : V, B v u ≠ 0 := by by_contra hall; push Not at hall; exact hv (hND.1 v hall)
  obtain ⟨u, hvu⟩ := hexu
  let u' : V := (B v u)⁻¹ • u
  have hvu' : B v u' = 1 := by simp [u', inv_mul_cancel₀ hvu]
  let w : V := u' - (B u' u' / 2) • v
  have hvw : B v w = 1 := by simp [w, hvu', hvv]
  have hwv : B w v = 1 := by rw [LinearMap.BilinForm.isSymm_def.mp hSymm w v, hvw]
  have hww : B w w = 0 := by
    simp only [w, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hvu', LinearMap.BilinForm.isSymm_def.mp hSymm u' v, hvv, mul_one, mul_zero, sub_zero]
    field_simp [h2]; ring
  refine ⟨w, hvw, hww, ?_⟩
  let P := Submodule.span F ({v, w} : Set V)
  let Q := B.orthogonal P
  obtain ⟨_, hcompl, _, hfinP, hfinQ_add⟩ :=
    hyperbolicPlane_props hSymm.isRefl hND hvv hww hvw (by rw [hwv]; exact one_ne_zero)
  change Module.finrank F P = 2 at hfinP
  change Module.finrank F Q + 2 = Module.finrank F V at hfinQ_add
  have hfinQ : Module.finrank F Q = 2 * (r - 1) := by omega
  have hliP : LinearIndependent F
      ![((⟨v, Submodule.subset_span (by simp)⟩ : P)), (⟨w,
        Submodule.subset_span (by simp)⟩ : P)] := by
    have hli := linearIndependent_pair_of_hyperbolic hvv hvw (by rw [hwv]; exact one_ne_zero)
    rw [Fintype.linearIndependent_iff] at hli ⊢
    exact fun a ha ↦ hli a (by simpa [Fin.sum_univ_two] using congrArg Subtype.val ha)
  let bP : Module.Basis (Fin 2) F P :=
    basisOfLinearIndependentOfCardEqFinrank hliP (by simp [hfinP])
  let bQ : Module.Basis (Fin (2 * (r - 1))) F Q :=
    (Module.finBasis F Q).reindex (finCongr hfinQ)
  let bProd : Module.Basis (Fin 2 ⊕ Fin (2 * (r - 1))) F V :=
    (bP.prod bQ).map (Submodule.prodEquivOfIsCompl P Q hcompl)
  let eFin : Fin 2 ⊕ Fin (2 * (r - 1)) ≃ Fin (2 * r) :=
    finSumFinEquiv.trans (finCongr (by omega))
  let bV : Module.Basis (Fin (2 * r)) F V := bProd.reindex eFin
  obtain ⟨c, hc, hdetV⟩ := hdiscr.forall_basis bV
  let J2 : Matrix (Fin 2) (Fin 2) F := Matrix.of ![![(0 : F), 1], ![1, 0]]
  have hmat_prod : LinearMap.BilinForm.toMatrix bProd B =
      Matrix.fromBlocks J2 0 0 (LinearMap.BilinForm.toMatrix bQ (B.restrict Q)) := by
    ext (i | i) (j | j)
    · rw [LinearMap.BilinForm.toMatrix_apply, Matrix.fromBlocks_apply₁₁]
      fin_cases i <;> fin_cases j <;> simp [bProd, J2, bP, hvv, hvw, hwv, hww]
    · rw [LinearMap.BilinForm.toMatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      simpa [bProd] using (LinearMap.BilinForm.mem_orthogonal_iff.mp (bQ j).property) (bP i).val
          (bP i).property
    · rw [LinearMap.BilinForm.toMatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      simpa [bProd] using hSymm.eq_iff.mp
        ((LinearMap.BilinForm.mem_orthogonal_iff.mp (bQ i).property) (bP j).val (bP j).property)
    · simp [bProd, LinearMap.BilinForm.toMatrix_apply]
  rw [show (LinearMap.BilinForm.toMatrix bV B).det = (LinearMap.BilinForm.toMatrix bProd B).det by
    rw [show LinearMap.BilinForm.toMatrix bV B =
        Matrix.reindex eFin eFin (LinearMap.BilinForm.toMatrix bProd B) by
      ext i j; simp [bV, LinearMap.BilinForm.toMatrix_apply, Matrix.reindex_apply],
      Matrix.det_reindex_self],
    hmat_prod, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_two] at hdetV
  simp only [J2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
    mul_one, zero_sub] at hdetV
  have hpow : (-1 : F) ^ r = (-1 : F) * (-1 : F) ^ (r - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ']
  rw [hpow, mul_assoc] at hdetV
  exact ⟨bQ, c, hc, mul_left_cancel₀ (neg_ne_zero.mpr one_ne_zero) hdetV⟩

/-- Exact count of isotropic vectors (including `0`) in a `2 * r`-dimensional hyperbolic symmetric
bilinear space `(V, B)` over a finite field `F` with `(2 : F) ≠ 0`. -/
theorem natCard_isotropic_of_hasHyperbolicDiscr.{u} {F : Type u} [Field F] [Fintype F]
    (h2 : (2 : F) ≠ 0) (r : ℕ) :
    ∀ {V : Type u} [AddCommGroup V] [Module F V] [Finite V]
      (B : LinearMap.BilinForm F V),
      B.IsSymm → B.Nondegenerate → Module.finrank F V = 2 * r → HasHyperbolicDiscr B r →
      Nat.card {x : V // B x x = 0} =
        if r = 0 then 1 else 1 + (Fintype.card F ^ r - 1) * (Fintype.card F ^ (r - 1) + 1) := by
  induction r with
  | zero =>
    intro V _ _ _ B _ _ hdim _
    have hsub : Subsingleton V := Module.finrank_zero_iff.mp (by simpa using hdim)
    have : Unique {x : V // B x x = 0} :=
      ⟨⟨0, by simp⟩, fun x ↦ Subtype.ext (Subsingleton.elim x.val 0)⟩
    simp
  | succ r ih =>
    intro V _ _ _ B hSymm hND hdim hdiscr
    classical
    have := Fintype.ofFinite V
    obtain ⟨v, hv, hvv⟩ :=
      exists_isotropic_of_hasHyperbolicDiscr hSymm hND (Nat.succ_pos r) hdim hdiscr
    obtain ⟨w, hvw, hww, hQ_discr⟩ :=
      exists_hyperbolicPair_and_discr h2 hSymm hND (Nat.succ_pos r) hdim hdiscr hv hvv
    have hwv : B w v = 1 := by rw [LinearMap.BilinForm.isSymm_def.mp hSymm w v, hvw]
    let Q := B.orthogonal (Submodule.span F ({v, w} : Set V))
    obtain ⟨_, _, hQ_nd, _, hfinQ_add⟩ :=
      hyperbolicPlane_props hSymm.isRefl hND hvv hww hvw (by rw [hwv]; exact one_ne_zero)
    change Module.finrank F Q + 2 = Module.finrank F V at hfinQ_add
    have hfinQ : Module.finrank F Q = 2 * r := by omega
    have hmemQ : ∀ x : V, x ∈ Q ↔ B v x = 0 ∧ B w x = 0 := mem_orthogonal_span_pair_iff B v w
    let eV : (F × F × Q) ≃ V :=
      { toFun := fun ⟨a, b, u⟩ ↦ a • v + b • w + u.val
        invFun := fun x ↦ (B x w, B x v, ⟨x - B x w • v - B x v • w, (hmemQ _).mpr ⟨by
          simp [map_sub, map_smul, hvv, hvw, LinearMap.BilinForm.isSymm_def.mp hSymm v x], by
          simp [map_sub, map_smul, hww, hwv, LinearMap.BilinForm.isSymm_def.mp hSymm w x]⟩⟩)
        left_inv := fun ⟨a, b, u⟩ ↦ by
          have h1 : B (a • v + b • w + u.val) w = a := by
            simp [hvw, hww, hSymm.eq_iff.mp ((hmemQ u.val).mp u.property).2]
          have h2' : B (a • v + b • w + u.val) v = b := by
            simp [hvv, hwv, hSymm.eq_iff.mp ((hmemQ u.val).mp u.property).1]
          refine Prod.ext h1 (Prod.ext h2' (Subtype.ext ?_)); simp only [h1, h2']; abel
        right_inv := fun x ↦ by dsimp only; abel }
    have hB_eval : ∀ a b : F, ∀ u : Q,
        B (eV (a, b, u)) (eV (a, b, u)) = 2 * a * b + B u.val u.val := fun a b u ↦ by
      have hvu : B v u.val = 0 := ((hmemQ u.val).mp u.property).1
      have hwu : B w u.val = 0 := ((hmemQ u.val).mp u.property).2
      simp only [eV, Equiv.coe_fn_mk, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, hvv, hvw, hwv, hww, hvu, hwu, hSymm.eq_iff.mp hvu, hSymm.eq_iff.mp hwu]; ring
    let S := Finset.univ.filter fun t : F × F × Q ↦ 2 * t.1 * t.2.1 + B t.2.2.val t.2.2.val = 0
    have hcard_eq : Nat.card {x : V // B x x = 0} = S.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact Finset.card_bij (fun x _ ↦ eV.symm x) (fun x hx ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by
          have := hB_eval (eV.symm x).1 (eV.symm x).2.1 (eV.symm x).2.2
          simpa [eV.apply_symm_apply, (Finset.mem_filter.mp hx).2] using this.symm⟩)
        (fun _ _ _ _ h ↦ eV.symm.injective h)
        (fun t ht ↦ ⟨eV t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [hB_eval]; exact (Finset.mem_filter.mp ht).2⟩, eV.symm_apply_apply t⟩)
    rw [hcard_eq, ← Finset.card_filter_add_card_filter_not (s := S) (p := fun t ↦ t.2.1 = 0)]
    have hzero_card : (S.filter fun t ↦ t.2.1 = 0).card =
        Fintype.card F * Nat.card {u : Q // (B.restrict Q) u u = 0} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.card_univ (α := F),
        ← Finset.card_product]
      exact Finset.card_bij (fun t _ ↦ (t.1, t.2.2)) (fun t ht ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [ht.2] using ht.1⟩⟩)
        (fun t₁ ht₁ t₂ ht₂ h ↦ by
          simp only [Prod.mk.injEq] at h
          exact Prod.ext h.1 (Prod.ext
            ((Finset.mem_filter.mp ht₁).2.trans (Finset.mem_filter.mp ht₂).2.symm) h.2))
        (fun ⟨a, u⟩ hau ↦ by
          simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at hau
          exact ⟨(a, 0, u), Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hau⟩, rfl⟩, rfl⟩)
    have hnz_card : (S.filter fun t ↦ t.2.1 ≠ 0).card =
        (Fintype.card F - 1) * Fintype.card F ^ (2 * r) := by
      rw [← show Fintype.card Q = Fintype.card F ^ (2 * r) by
        rw [Module.card_eq_pow_finrank (K := F) (V := Q), hfinQ], ← Finset.card_univ (α := Q),
        ← show (Finset.univ.erase (0 : F)).card = Fintype.card F - 1 by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ], ← Finset.card_product]
      exact Finset.card_bij (fun t _ ↦ (t.2.1, t.2.2))
        (fun t ht ↦ Finset.mem_product.mpr
          ⟨Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp ht).2, Finset.mem_univ _⟩,
            Finset.mem_univ _⟩)
        (fun t₁ ht₁ t₂ ht₂ h ↦ by
          simp only [Prod.mk.injEq] at h
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
          have ha : t₁.1 = t₂.1 := mul_right_cancel₀ (mul_ne_zero h2 ht₁.2) (by
            have h1 : t₁.1 * (2 * t₁.2.1) = -B t₁.2.2.val t₁.2.2.val := by linear_combination ht₁.1
            have h2' : t₂.1 * (2 * t₁.2.1) = -B t₁.2.2.val t₁.2.2.val := by
              rw [h.1, h.2]; linear_combination ht₂.1
            exact h1.trans h2'.symm)
          exact Prod.ext ha (Prod.ext h.1 h.2))
        (fun ⟨b, u⟩ hbu ↦ by
          have hb : b ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp hbu).1).1
          refine ⟨(-(B u.val u.val) / (2 * b), b, u), Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hb⟩, rfl⟩
          have h2b : 2 * b ≠ 0 := mul_ne_zero h2 hb; field_simp [h2b]; ring)
    have hIH := ih (B.restrict Q) (hSymm.restrict Q) hQ_nd hfinQ hQ_discr
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [hzero_card, hnz_card, hIH]
    set q := Fintype.card F
    have hq1 : 1 ≤ q := Fintype.card_pos
    cases r with
    | zero =>
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      simp only [mul_one, Nat.mul_zero, zero_add, pow_zero, pow_one]
      omega
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hpow1 : 1 ≤ q ^ k := Nat.one_le_pow k q hq1
      have hpow2 : 1 ≤ q ^ (k + 1) := Nat.one_le_pow (k + 1) q hq1
      have hpow3 : 1 ≤ q ^ (k + 2) := Nat.one_le_pow (k + 2) q hq1
      zify [hq1, hpow1, hpow2, hpow3]; ring

/-- Exact count of self-dual subspaces in a `2 * r`-dimensional hyperbolic symmetric bilinear space
`(V, B)` over a finite field `F` with `(2 : F) ≠ 0`: `∏ i ∈ range r, (q ^ i + 1)`. -/
theorem natCard_selfDual_of_hasHyperbolicDiscr.{u} {F : Type u} [Field F] [Fintype F]
    (h2 : (2 : F) ≠ 0) (r : ℕ) :
    ∀ {V : Type u} [AddCommGroup V] [Module F V] [Finite V]
      (B : LinearMap.BilinForm F V),
      B.IsSymm → B.Nondegenerate → Module.finrank F V = 2 * r → HasHyperbolicDiscr B r →
      Nat.card {W : Submodule F V // B.orthogonal W = W} =
        ∏ i ∈ Finset.range r, (Fintype.card F ^ i + 1) := by
  induction r with
  | zero =>
    intro V _ _ _ B _ _ hdim _
    rw [natCard_selfDual_of_finrank_zero B (by simpa using hdim), Finset.prod_range_zero]
  | succ r ih =>
    intro V _ _ _ B hSymm hND hdim hdiscr
    set q := Fintype.card F
    have hconst : ∀ v : V, v ≠ 0 → B v v = 0 →
        Nat.card {W : Submodule F V // B.orthogonal W = W ∧ v ∈ W} =
          ∏ i ∈ Finset.range r, (q ^ i + 1) := fun v hv hvv ↦ by
      obtain ⟨w, hvw, hww, hQ_discr⟩ :=
        exists_hyperbolicPair_and_discr h2 hSymm hND (Nat.succ_pos r) hdim hdiscr hv hvv
      have hwv : B w v = 1 := by rw [LinearMap.BilinForm.isSymm_def.mp hSymm w v, hvw]
      let Q := B.orthogonal (Submodule.span F ({v, w} : Set V))
      obtain ⟨_, _, hQ_nd, _, hfinQ_add⟩ :=
        hyperbolicPlane_props hSymm.isRefl hND hvv hww hvw (by rw [hwv]; exact one_ne_zero)
      change Module.finrank F Q + 2 = Module.finrank F V at hfinQ_add
      rw [Nat.card_congr (selfDualContainingEquiv hSymm.isRefl hvv hvw
        (by rw [hwv]; exact one_ne_zero))]
      exact ih (B.restrict Q) (hSymm.restrict Q) hQ_nd (by omega) hQ_discr
    have hdouble := natCard_selfDual_mul_sub_one hSymm.isRefl hND hdim hconst
    have hiso := natCard_isotropic_of_hasHyperbolicDiscr h2 (r + 1) B hSymm hND hdim hdiscr
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hiso
    rw [hiso, Nat.add_sub_cancel_left] at hdouble
    rw [Finset.prod_range_succ]
    exact eq_prod_range_succ_of_mul_sub_one Fintype.one_lt_card (Nat.succ_pos r) hdouble

end HyperbolicSymmetric

/-! ### Lagrangian subspaces of alternating bilinear spaces -/

section AlternatingLagrangian

/-- Exact count of Lagrangian (`ω.orthogonal U = U`) subspaces in any `2 * s`-dimensional
nondegenerate alternating bilinear space `(W, ω)` over a finite field `F`:
`∏ i ∈ range s, (q ^ (i + 1) + 1)`. -/
theorem natCard_lagrangians_of_isAlt.{u} {F : Type u} [Field F] [Fintype F] (s : ℕ) :
    ∀ {W : Type u} [AddCommGroup W] [Module F W] [Finite W]
      (ω : LinearMap.BilinForm F W),
      ω.IsAlt → ω.Nondegenerate → Module.finrank F W = 2 * s →
      Nat.card {U : Submodule F W // ω.orthogonal U = U} =
        ∏ i ∈ Finset.range s, (Fintype.card F ^ (i + 1) + 1) := by
  induction s with
  | zero =>
    intro W _ _ _ ω _ _ hdim
    rw [natCard_selfDual_of_finrank_zero ω (by simpa using hdim), Finset.prod_range_zero]
  | succ s ih =>
    intro W _ _ _ ω hAlt hND hdim
    set q := Fintype.card F
    have hconst : ∀ v : W, v ≠ 0 → ω v v = 0 →
        Nat.card {U : Submodule F W // ω.orthogonal U = U ∧ v ∈ U} =
          ∏ i ∈ Finset.range s, (q ^ (i + 1) + 1) := fun v hv _ ↦ by
      obtain ⟨w, hvw, hwv⟩ := exists_symplectic_partner hAlt hND hv
      let Q := ω.orthogonal (Submodule.span F ({v, w} : Set W))
      obtain ⟨_, _, hQ_nd, _, hfinQ_add⟩ :=
        hyperbolicPlane_props hAlt.isRefl hND (hAlt.self_eq_zero v) (hAlt.self_eq_zero w) hvw hwv
      change Module.finrank F Q + 2 = Module.finrank F W at hfinQ_add
      rw [Nat.card_congr (selfDualContainingEquiv hAlt.isRefl (hAlt.self_eq_zero v) hvw hwv)]
      exact ih (ω.restrict Q) (fun x ↦ hAlt.self_eq_zero x.val) hQ_nd (by omega)
    have hdouble := natCard_selfDual_mul_sub_one hAlt.isRefl hND hdim hconst
    have hiso : Nat.card {v : W // ω v v = 0} = q ^ (2 * (s + 1)) := by
      have := Fintype.ofFinite W
      rw [Nat.card_congr (Equiv.subtypeUnivEquiv hAlt.self_eq_zero), Nat.card_eq_fintype_card,
        Module.card_eq_pow_finrank (K := F) (V := W), hdim]
    have hfac : q ^ (2 * (s + 1)) - 1 = (q ^ (s + 1) - 1) * (q ^ (s + 1) + 1) := by
      have h1 : 1 ≤ q ^ (s + 1) := Nat.one_le_pow (s + 1) q Fintype.card_pos
      have h2' : 1 ≤ q ^ (2 * (s + 1)) := Nat.one_le_pow (2 * (s + 1)) q Fintype.card_pos
      zify [h1, h2']; rw [mul_comm 2 (s + 1), pow_mul]; ring
    rw [hiso, hfac] at hdouble
    rw [Finset.prod_range_succ]
    exact eq_prod_range_succ_of_mul_sub_one Fintype.one_lt_card (Nat.succ_pos s) hdouble

end AlternatingLagrangian

/-! ### Pless–Pierce double-counting and minimum-distance bridges -/

section PlessPierceCounting

/-- Shared double-counting step for the Pless–Pierce Gilbert–Varshamov bound using `Nat.card`. -/
theorem exists_good_code_of_natCard {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n k d Nprev : ℕ} (hd : 1 ≤ d) (hNprev_pos : 0 < Nprev)
    (P : Submodule F (Fin n → F) → Prop)
    (hSD_card : Nat.card {C : Submodule F (Fin n → F) // P C} = (Fintype.card F ^ k + 1) * Nprev)
    (hvol : TauCeti.hammingBallVolume (Fintype.card F) n (d - 1) - 1 <
      (Fintype.card F - 1) * (Fintype.card F ^ k + 1))
    (hub : ∀ v : Fin n → F, v ≠ 0 → hammingNorm v ≤ d - 1 →
      Nat.card {C : Submodule F (Fin n → F) // P C ∧ v ∈ C} ≤ Nprev) :
    ∃ C : Submodule F (Fin n → F), P C ∧ ∀ v ∈ C, v ≠ 0 → d ≤ hammingNorm v := by
  classical
  set q := Fintype.card F
  let SD : Finset (Submodule F (Fin n → F)) := Finset.univ.filter P
  have hSD_eq : SD.card = (q ^ k + 1) * Nprev := by
    rw [← hSD_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  let BadVec : Finset (Fin n → F) := (TauCeti.hammingBall (0 : Fin n → F) (d - 1)).erase 0
  have hBadVec_card : BadVec.card = TauCeti.hammingBallVolume q n (d - 1) - 1 := by
    rw [Finset.card_erase_of_mem (TauCeti.self_mem_hammingBall _ _), TauCeti.card_hammingBall,
      Fintype.card_fin]
  let BadCodes : Finset (Submodule F (Fin n → F)) := SD.filter fun C ↦ ∃ v ∈ BadVec, v ∈ C
  have hcount_lb : (q - 1) * BadCodes.card ≤ ∑ C ∈ SD, (BadVec.filter fun v ↦ v ∈ C).card := by
    calc (q - 1) * BadCodes.card
        = ∑ _C ∈ BadCodes, (q - 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ C ∈ BadCodes, (BadVec.filter fun v ↦ v ∈ C).card := by
          refine Finset.sum_le_sum fun C hC ↦ ?_
          obtain ⟨v, hvBad, hvC⟩ := (Finset.mem_filter.mp hC).2
          have hv_ne : v ≠ 0 := (Finset.mem_erase.mp hvBad).1
          have hv_wt : hammingNorm v ≤ d - 1 := by
            have := TauCeti.mem_hammingBall.mp (Finset.mem_erase.mp hvBad).2
            rwa [hammingDist_zero_left] at this
          have hsub : (Finset.univ.erase (0 : F)).image (fun a : F ↦ a • v) ⊆
              BadVec.filter fun u ↦ u ∈ C := fun u hu ↦ by
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
            refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
              ⟨smul_ne_zero (Finset.mem_erase.mp ha).1 hv_ne, TauCeti.mem_hammingBall.mpr ?_⟩,
              C.smul_mem a hvC⟩
            rw [hammingDist_zero_left]
            exact (Finset.card_le_card fun i hi ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.smul_apply,
                smul_eq_mul] at hi ⊢
              exact right_ne_zero_of_mul hi).trans hv_wt
          calc q - 1 = (Finset.univ.erase (0 : F)).card := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
            _ = ((Finset.univ.erase (0 : F)).image (fun a : F ↦ a • v)).card :=
                (Finset.card_image_of_injOn fun _ _ _ _ h ↦ smul_left_injective F hv_ne h).symm
            _ ≤ (BadVec.filter fun u ↦ u ∈ C).card := Finset.card_le_card hsub
      _ ≤ ∑ C ∈ SD, (BadVec.filter fun v ↦ v ∈ C).card :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hcount_ub : ∑ C ∈ SD, (BadVec.filter fun v ↦ v ∈ C).card ≤ BadVec.card * Nprev := by
    rw [show ∑ C ∈ SD, (BadVec.filter fun v ↦ v ∈ C).card =
        ∑ v ∈ BadVec, (SD.filter fun C ↦ v ∈ C).card by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm]
    calc ∑ v ∈ BadVec, (SD.filter fun C ↦ v ∈ C).card
        ≤ ∑ _v ∈ BadVec, Nprev := Finset.sum_le_sum fun v hv ↦ by
          rw [show SD.filter (fun C ↦ v ∈ C) =
              Finset.univ.filter fun C : Submodule F (Fin n → F) ↦ P C ∧ v ∈ C by ext C; simp [SD],
            ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
          exact hub v (Finset.mem_erase.mp hv).1
            (by have := TauCeti.mem_hammingBall.mp (Finset.mem_erase.mp hv).2
                rwa [hammingDist_zero_left] at this)
      _ = BadVec.card * Nprev := by rw [Finset.sum_const, smul_eq_mul]
  have hlt : BadCodes.card < SD.card := Nat.lt_of_mul_lt_mul_left (by
    calc (q - 1) * BadCodes.card
        ≤ BadVec.card * Nprev := hcount_lb.trans hcount_ub
      _ < ((q - 1) * (q ^ k + 1)) * Nprev := by
          rw [hBadVec_card]; exact Nat.mul_lt_mul_of_pos_right hvol hNprev_pos
      _ = (q - 1) * SD.card := by rw [hSD_eq, mul_assoc])
  have hsub : BadCodes ⊆ SD := Finset.filter_subset _ _
  have hne : (SD \ BadCodes).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset hsub]; omega
  obtain ⟨C, hC⟩ := hne
  rw [Finset.mem_sdiff] at hC
  refine ⟨C, (Finset.mem_filter.mp hC.1).2, fun v hvC hv0 ↦ ?_⟩
  by_contra hlt_d; push Not at hlt_d
  exact hC.2 (Finset.mem_filter.mpr ⟨hC.1, v, Finset.mem_erase.mpr
    ⟨hv0, TauCeti.mem_hammingBall.mpr (by rw [hammingDist_zero_left]; omega)⟩, hvC⟩)

/-- Bridges `Set.le_hammingMinDist_iff_hammingNorm` from `AddSubgroup` to a nonzero `Submodule`. -/
theorem le_hammingMinDist_of_submodule {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {C : Submodule F (ι → F)} (hC : C ≠ ⊥) {d : ℕ} (h : ∀ v ∈ C, v ≠ 0 → d ≤ hammingNorm v) :
    d ≤ (C : Set (ι → F)).hammingMinDist := by
  have hadd : C.toAddSubgroup ≠ ⊥ := fun hbot ↦ hC (by ext x; simpa using congrArg (x ∈ ·) hbot)
  exact (Set.le_hammingMinDist_iff_hammingNorm (E := C.toAddSubgroup) hadd).mpr h

/-- Quotient-space counting step for self-dual codes with an opaque finite-dimensional symplectic
carrier `W`. -/
theorem exists_isSelfDual_of_lagrangian_equiv.{u} {F W : Type u} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup W] [Module F W] [Finite W] {r d : ℕ} (hr2 : 2 ≤ r) (hd1 : 1 ≤ d)
    (ω : LinearMap.BilinForm F W) (hAlt : ω.IsAlt) (hND : ω.Nondegenerate)
    (hdimW : Module.finrank F W = 2 * (r - 1))
    (Lperp : Submodule F (Fin (2 * r) → F))
    (hSD_le : ∀ C : Submodule F (Fin (2 * r) → F), C.IsSelfDual → C ≤ Lperp)
    (eLag : {C : Submodule F (Fin (2 * r) → F) // C.IsSelfDual} ≃
      {U : Submodule F W // ω.orthogonal U = U})
    (proj : Lperp → W)
    (hproj_mem : ∀ (C : {C : Submodule F (Fin (2 * r) → F) // C.IsSelfDual}) (v : Lperp),
      v.val ∈ C.val ↔ proj v ∈ (eLag C).val)
    (hproj_ne : ∀ (v : Lperp), v.val ≠ 0 → hammingNorm v.val ≤ d - 1 → proj v ≠ 0)
    (hvol : TauCeti.hammingBallVolume (Fintype.card F) (2 * r) (d - 1) - 1 <
      (Fintype.card F - 1) * (Fintype.card F ^ (r - 1) + 1)) :
    ∃ C : TauCeti.LinearCode F (Fin (2 * r)),
      C.IsSelfDual ∧ Module.finrank F C = r ∧
      d ≤ (C : Set (Fin (2 * r) → F)).hammingMinDist := by
  set q := Fintype.card F
  let Lprev : ℕ := ∏ i ∈ Finset.range (r - 2), (q ^ (i + 1) + 1)
  have hSD_card : Nat.card {C : Submodule F (Fin (2 * r) → F) // C.IsSelfDual} =
      (q ^ (r - 1) + 1) * Lprev := by
    rw [Nat.card_congr eLag, natCard_lagrangians_of_isAlt (r - 1) ω hAlt hND hdimW]
    have hr_eq : r - 1 = (r - 2) + 1 := by omega
    conv_lhs => rw [hr_eq, Finset.prod_range_succ, mul_comm]
    rw [← hr_eq]
  obtain ⟨C, hC_sd, hCwt⟩ := exists_good_code_of_natCard hd1
    (Finset.prod_pos fun _ _ ↦ by positivity : 0 < Lprev)
    (fun C : Submodule F (Fin (2 * r) → F) ↦ C.IsSelfDual) hSD_card hvol
    (fun v hv_ne hv_wt ↦ by
      by_cases hvLp : v ∈ Lperp
      · let w₀ : W := proj ⟨v, hvLp⟩
        have hw₀_ne : w₀ ≠ 0 := hproj_ne ⟨v, hvLp⟩ hv_ne hv_wt
        let eV : {C : Submodule F (Fin (2 * r) → F) // C.IsSelfDual ∧ v ∈ C} ≃
            {U : Submodule F W // ω.orthogonal U = U ∧ w₀ ∈ U} :=
          { toFun := fun ⟨C, hCsd, hvC⟩ ↦
              ⟨(eLag ⟨C, hCsd⟩).val, (eLag ⟨C, hCsd⟩).property,
                  (hproj_mem ⟨C, hCsd⟩ ⟨v, hvLp⟩).mp hvC⟩
            invFun := fun ⟨U, hUlag, hw₀U⟩ ↦
              ⟨(eLag.symm ⟨U, hUlag⟩).val, (eLag.symm ⟨U, hUlag⟩).property,
                (hproj_mem (eLag.symm ⟨U, hUlag⟩) ⟨v, hvLp⟩).mpr (by
                  rw [eLag.apply_symm_apply]; exact hw₀U)⟩
            left_inv := fun ⟨C, hCsd, _⟩ ↦ by
              apply Subtype.ext; simp only [Subtype.coe_eta, eLag.symm_apply_apply]
            right_inv := fun ⟨U, hUlag, _⟩ ↦ by
              apply Subtype.ext; simp only [Subtype.coe_eta, eLag.apply_symm_apply] }
        obtain ⟨w₁, hvw, hwv⟩ := exists_symplectic_partner hAlt hND hw₀_ne
        let Q := ω.orthogonal (Submodule.span F ({w₀, w₁} : Set W))
        obtain ⟨_, _, hQ_nd, _, hfinQ_add⟩ :=
          hyperbolicPlane_props hAlt.isRefl hND (hAlt.self_eq_zero w₀) (hAlt.self_eq_zero w₁)
            hvw hwv
        change Module.finrank F Q + 2 = Module.finrank F W at hfinQ_add
        rw [Nat.card_congr eV,
          Nat.card_congr (selfDualContainingEquiv hAlt.isRefl (hAlt.self_eq_zero w₀) hvw hwv)]
        exact (natCard_lagrangians_of_isAlt (r - 2) (ω.restrict Q)
          (fun x ↦ hAlt.self_eq_zero x.val) hQ_nd (by omega)).le
      · have : IsEmpty {C : Submodule F (Fin (2 * r) → F) // C.IsSelfDual ∧ v ∈ C} :=
          ⟨fun ⟨C, hCsd, hvC⟩ ↦ hvLp (hSD_le C hCsd hvC)⟩
        simp)
  have hC_dim : Module.finrank F C = r := by
    have := hC_sd.two_mul_finrank_eq_card; rw [Fintype.card_fin] at this; omega
  exact ⟨C, hC_sd, hC_dim, le_hammingMinDist_of_submodule
    (fun hbot ↦ by rw [hbot, finrank_bot] at hC_dim; omega) hCwt⟩

end PlessPierceCounting

end InformationTheory
