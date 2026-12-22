module

public import PaperLib.InformationTheory.Coding.MDSBounds.Defect
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.NumberTheory.Wilson
import TauCeti.InformationTheory.Coding.Duality

/-!
# Projective $k$-Arcs, Segre's Lemma of Tangents, and Ball's Prime-Field MDS Bound

This module develops, under standard Lean axioms, projective $k$-arcs (`IsKArc`), the
projective-line tangent product over `ZMod p`, Segre's Lemma of Tangents
(`segre_lemma_of_tangents`), homogeneous Lagrange vanishing
(`sum_mvPolynomial_eval_div_prod_det_eq_zero`), and Ball's prime-field MDS bound $n \le p + 1$ for
$2 \le k \le p$, together with sharpness witnesses and a boundary counterexample.

## Main declarations

* `InformationTheory.Coding.IsKArc`, `InformationTheory.Coding.isKArc_def`,
  `InformationTheory.Coding.IsKArc.linearIndepOn`,
  `InformationTheory.Coding.IsKArc.comp_injective`,
  `InformationTheory.Coding.exists_isKArc_of_isMDS_of_finrank_eq`:
  projective $k$-arcs and their correspondence with generator matrices of MDS codes.
* `InformationTheory.Coding.projLineReps`,
  `InformationTheory.Coding.prod_det_projLineReps_eq_neg`,
  `InformationTheory.Coding.augDet`, `InformationTheory.Coding.segre_lemma_of_tangents`,
  `InformationTheory.Coding.sum_mvPolynomial_eval_div_prod_det_eq_zero`:
  the projective-line tangent product, Segre's Lemma of Tangents, and homogeneous Lagrange
  vanishing.
* `InformationTheory.Coding.IsKArc.card_le_prime_add_one`,
  `InformationTheory.Coding.card_le_prime_add_one_of_isMDS`:
  Ball's prime-field MDS bound $n \le p + 1$ for $2 \le k \le p$.
* `InformationTheory.Coding.isMDS_repetitionCode_prime_add_two`,
  `InformationTheory.Coding.isMDS_singleParityCheckCode_prime_add_two`,
  `InformationTheory.Coding.isMDS_singleParityCheckCode_prime_add_one`,
  `InformationTheory.Coding.isMDS_singleParityCheckCode_zmod_two_fin_three`,
  `InformationTheory.Coding.not_segre_lemma_of_tangents_add_three`:
  sharpness witnesses, concrete MDS witnesses, and boundary counterexample.

## References

* Tim L. Alderson, *Bounds on MLDR Codes Over ${\mathbb Z}_{p^t}$*, arXiv:2408.11107 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace InformationTheory.Coding

open TauCeti

/-! ### Projective $k$-arcs and generator-matrix bridge -/

section KArc

/-- An indexed family `v : J → Fin k → F` is a **$k$-arc** if every subset `s : Set J` with
`s.ncard = k` indexes linearly independent vectors in `Fin k → F` (for finite `J` or `k ≠ 0`,
equivalently every `k`-element subset of `J`). -/
def IsKArc (F : Type*) [Field F] {J : Type*} (k : ℕ) (v : J → Fin k → F) : Prop :=
  ∀ s : Set J, s.ncard = k → LinearIndepOn F v s

/-- Defining universal property of `IsKArc`. -/
theorem isKArc_def (F : Type*) [Field F] {J : Type*} (k : ℕ) (v : J → Fin k → F) :
    IsKArc F k v ↔ ∀ s : Set J, s.ncard = k → LinearIndepOn F v s := Iff.rfl

/-- Every subset `s : Set J` with `s.ncard = k` in a `k`-arc is linearly independent. -/
theorem IsKArc.linearIndepOn {F : Type*} [Field F] {J : Type*} {k : ℕ} {v : J → Fin k → F}
    (hv : IsKArc F k v) {s : Set J} (hs : s.ncard = k) : LinearIndepOn F v s :=
  hv s hs

/-- Precomposing a `k`-arc with an injective map yields a `k`-arc. -/
theorem IsKArc.comp_injective {F : Type*} [Field F] {J J' : Type*} {k : ℕ}
    {v : J → Fin k → F} (hv : IsKArc F k v) {f : J' → J} (hf : Function.Injective f) :
    IsKArc F k (v ∘ f) := by
  intro s hs
  have himg : (f '' s).ncard = k := by rw [Set.ncard_image_of_injective s hf, hs]
  exact (hv (f '' s) himg).comp (fun x ↦ ⟨f x.val, Set.mem_image_of_mem f x.property⟩)
    (fun _ _ h ↦ Subtype.ext (hf (congrArg Subtype.val h)))

/-- Every MDS linear code of dimension `k` admits a `k`-arc `v : ι → Fin k → F` given by the
columns of a full-row-rank generator matrix. -/
theorem exists_isKArc_of_isMDS_of_finrank_eq {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} (hC : IsMDS C) {k : ℕ} (hk : Module.finrank F C = k) :
    ∃ v : ι → Fin k → F, IsKArc F k v := by
  subst hk
  obtain ⟨G, hG, hli⟩ := LinearCode.exists_isGeneratorMatrix C
  exact ⟨G.col, (LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix hC.ne_bot hG hli).mp
    hC⟩

private lemma isMDS_generatedBy_of_isKArc {F J : Type*} [Field F] [DecidableEq F] [Fintype J]
    {k : ℕ} {v : J → Fin k → F} (hv : IsKArc F k v) (hk1 : 1 ≤ k) (hkJ : k ≤ Fintype.card J) :
    let G : Matrix (Fin k) J F := Matrix.of fun r j ↦ v j r
    IsMDS G.generatedBy ∧ Module.finrank F G.generatedBy = k := by
  intro G
  classical
  obtain ⟨s, -, hscard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset J))
    (by simpa only [Finset.card_univ] using hkJ)
  have hli_s : LinearIndepOn F v (s : Set J) := hv (s : Set J) (by rwa [Set.ncard_coe_finset])
  have hspan_col : Submodule.span F (Set.range fun j : s ↦ G.col j) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hli' : LinearIndependent F (fun j : s ↦ G.col j) := hli_s
    rw [finrank_span_eq_card hli', Fintype.card_coe, hscard, Module.finrank_fin_fun]
  have hrk : G.rank = k := by
    apply le_antisymm
    · simpa only [Fintype.card_fin] using G.rank_le_card_height
    · rw [← Matrix.rank_transpose, ← Matrix.finrank_span_range_row]
      have hle : Submodule.span F (Set.range fun j : s ↦ G.col j) ≤
          Submodule.span F (Set.range Gᵀ.row) :=
        Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact Submodule.subset_span ⟨j.val, rfl⟩)
      rw [hspan_col, top_le_iff] at hle
      rw [hle, finrank_top, Module.finrank_fin_fun]
  have hrow : LinearIndependent F G.row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin]
    exact hrk.symm.trans (Matrix.finrank_span_range_row G).symm
  have hdim : Module.finrank F G.generatedBy = k := by rw [Matrix.finrank_generatedBy, hrk]
  have hne : G.generatedBy ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hdim; omega
  have hmds : IsMDS G.generatedBy := by
    rw [LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix hne
      (Matrix.isGeneratorMatrix_generatedBy G) hrow, hdim]
    exact fun t ht ↦ hv t ht
  exact ⟨hmds, hdim⟩

end KArc

/-! ### Projective line product, Segre's Lemma of Tangents, and Lagrange vanishing -/

section ProjLineAndSegreLagrange

/-- Canonical set of projective-line representatives `{(1, a) | a ∈ ZMod p} ∪ {(0, 1)}` in
`Fin 2 → ZMod p` (having cardinality `p + 1` when `2 ≤ p`). -/
def projLineReps (p : ℕ) [NeZero p] : Finset (Fin 2 → ZMod p) :=
  insert ![0, 1] (Finset.univ.image fun a : ZMod p ↦ ![1, a])

/-- Definitional formula for `projLineReps`. -/
theorem projLineReps_def (p : ℕ) [NeZero p] :
    projLineReps p = insert ![0, 1] (Finset.univ.image fun a : ZMod p ↦ ![1, a]) := (rfl)

/-- Membership characterization for `projLineReps p`. -/
theorem mem_projLineReps {p : ℕ} [NeZero p] {u : Fin 2 → ZMod p} :
    u ∈ projLineReps p ↔ u = ![0, 1] ∨ ∃ a : ZMod p, u = ![1, a] := by
  rw [projLineReps_def, Finset.mem_insert, Finset.mem_image]
  simp only [Finset.mem_univ, true_and, eq_comm]

private lemma vec_one_inj {R : Type*} [One R] : Function.Injective (fun a : R ↦ ![1, a]) := by
  intro a b hab
  simpa using congrFun hab 1

/-- When `p` is prime, `projLineReps p` has cardinality `p + 1`. -/
@[simp]
theorem card_projLineReps (p : ℕ) [Fact p.Prime] : (projLineReps p).card = p + 1 := by
  have hnot : ![0, 1] ∉ Finset.univ.image (fun a : ZMod p ↦ ![1, a]) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro ⟨a, ha⟩
    exact (one_ne_zero : (1 : ZMod p) ≠ 0) (congrFun ha 0)
  rw [projLineReps_def, Finset.card_insert_of_notMem hnot,
    Finset.card_image_of_injective Finset.univ vec_one_inj, Finset.card_univ, ZMod.card p]

private lemma det_fin_two_vec {R : Type*} [CommRing R] (x y : Fin 2 → R) :
    Matrix.det ![x, y] = x 0 * y 1 - x 1 * y 0 :=
  Matrix.det_fin_two ![x, y]

private lemma det_smul_left_vec {R : Type*} [CommRing R] (c : R) (x y : Fin 2 → R) :
    Matrix.det ![c • x, y] = c * Matrix.det ![x, y] := by
  rw [det_fin_two_vec, det_fin_two_vec]; simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma prod_univ_erase_zero_zmod (p : ℕ) [Fact p.Prime] :
    ∏ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, x = -1 := by
  rw [← ZMod.prod_Ico_one_prime p]
  refine Finset.prod_bij (fun x _ ↦ x.val) ?_ (fun _ _ _ _ h ↦ ZMod.val_injective p h) ?_
    (fun x _ ↦ (ZMod.natCast_zmod_val x).symm)
  · intro x hx
    rw [Finset.mem_erase] at hx
    exact Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero fun h0 ↦
      hx.1 (ZMod.val_injective p (by simpa using h0)), ZMod.val_lt x⟩
  · intro b hb
    rw [Finset.mem_Ico] at hb
    refine ⟨(b : ZMod p), Finset.mem_erase.mpr ⟨fun h0 ↦ ?_, Finset.mem_univ _⟩,
      ZMod.val_natCast_of_lt hb.2⟩
    have hlt := ZMod.val_natCast_of_lt hb.2
    rw [h0, ZMod.val_zero] at hlt
    omega

/-- **Two-dimensional projective-line product identity**: for any prime `p`, any representative
`r ∈ projLineReps p`, and any `c : ZMod p`,
`∏ u ∈ (projLineReps p).erase r, Matrix.det ![c • r, u] = -c`. -/
theorem prod_det_projLineReps_eq_neg {p : ℕ} [Fact p.Prime]
    {r : Fin 2 → ZMod p} (hr : r ∈ projLineReps p) (c : ZMod p) :
    ∏ u ∈ (projLineReps p).erase r, Matrix.det ![c • r, u] = -c := by
  have hbase : ∏ u ∈ (projLineReps p).erase r, Matrix.det ![r, u] = -1 := by
    rcases mem_projLineReps.mp hr with rfl | ⟨b, rfl⟩
    · have hnot : ![0, 1] ∉ Finset.univ.image (fun a : ZMod p ↦ ![1, a]) := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        rintro ⟨a, ha⟩; exact (one_ne_zero : (1 : ZMod p) ≠ 0) (congrFun ha 0)
      rw [projLineReps_def, Finset.erase_insert hnot,
        Finset.prod_image (fun x _ y _ hxy ↦ vec_one_inj hxy)]
      have hterm : ∀ a : ZMod p, Matrix.det ![![0, 1], ![1, a]] = (-1 : ZMod p) := fun a ↦ by
        rw [det_fin_two_vec]; simp
      simp_rw [hterm, Finset.prod_const, Finset.card_univ, ZMod.card p, ZMod.pow_card]
    · have hne : (![0, 1] : Fin 2 → ZMod p) ≠ ![1, b] := fun h ↦ one_ne_zero (congrFun h 0).symm
      rw [projLineReps_def, Finset.erase_insert_of_ne hne, Finset.prod_insert]
      · have h01 : Matrix.det ![![1, b], ![0, 1]] = (1 : ZMod p) := by rw [det_fin_two_vec]; simp
        rw [h01, one_mul]
        have himg : (Finset.univ.image fun a : ZMod p ↦ (![1, a] : Fin 2 → ZMod p)).erase ![1, b] =
            (Finset.univ.erase b).image (fun a : ZMod p ↦ ![1, a]) := by
          ext u
          simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and, and_true]
          constructor
          · rintro ⟨hub, a, rfl⟩; exact ⟨a, fun hab ↦ hub (by rw [hab]), rfl⟩
          · rintro ⟨a, hab, rfl⟩; exact ⟨fun h ↦ hab (vec_one_inj h), a, rfl⟩
        rw [himg, Finset.prod_image (fun x _ y _ hxy ↦ vec_one_inj hxy)]
        have hdet : ∀ a : ZMod p, Matrix.det ![![1, b], ![1, a]] = a - b := fun a ↦ by
          rw [det_fin_two_vec]; simp
        simp_rw [hdet, ← prod_univ_erase_zero_zmod p]
        refine Finset.prod_bij (fun a _ ↦ a - b) ?_ (fun _ _ _ _ h ↦ sub_left_inj.mp h) ?_
          (fun _ _ ↦ rfl)
        · intro a ha; rw [Finset.mem_erase] at ha ⊢; exact ⟨sub_ne_zero.mpr ha.1, Finset.mem_univ _⟩
        · intro y hy
          rw [Finset.mem_erase] at hy
          refine ⟨y + b, Finset.mem_erase.mpr ⟨fun h0 ↦ hy.1 (by simpa using eq_sub_of_add_eq h0),
            Finset.mem_univ _⟩, add_sub_cancel_right y b⟩
      · simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and, ne_eq]
        rintro ⟨-, a, ha⟩; exact one_ne_zero (congrFun ha 0)
  have hcard : ((projLineReps p).erase r).card = p := by
    rw [Finset.card_erase_of_mem hr, card_projLineReps p, Nat.add_sub_cancel]
  calc ∏ u ∈ (projLineReps p).erase r, Matrix.det ![c • r, u]
      = ∏ u ∈ (projLineReps p).erase r, (c * Matrix.det ![r, u]) :=
        Finset.prod_congr rfl fun u _ ↦ det_smul_left_vec c r u
    _ = c ^ p * ∏ u ∈ (projLineReps p).erase r, Matrix.det ![r, u] := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
    _ = -c := by rw [hbase, ZMod.pow_card, mul_neg_one]

/-- Determinant of the `k × k` matrix whose first `k - 2` rows are `u 0, ..., u (k - 3)` and
whose last two rows are `y` and `z`. -/
def augDet {F : Type*} [CommRing F] {k : ℕ} (u : Fin (k - 2) → Fin k → F)
    (y z : Fin k → F) : F :=
  Matrix.det (Matrix.of fun r : Fin k ↦
    if h : (r : ℕ) < k - 2 then u ⟨r, h⟩ else if (r : ℕ) = k - 2 then y else z)

/-- Definitional formula for `augDet`. -/
theorem augDet_def {F : Type*} [CommRing F] {k : ℕ} (u : Fin (k - 2) → Fin k → F)
    (y z : Fin k → F) :
    augDet u y z = Matrix.det (Matrix.of fun r : Fin k ↦
      if h : (r : ℕ) < k - 2 then u ⟨r, h⟩ else if (r : ℕ) = k - 2 then y else z) := (rfl)

private def augMat {F : Type*} {k : ℕ} (u : Fin (k - 2) → Fin k → F) (y z : Fin k → F) :
    Matrix (Fin k) (Fin k) F :=
  Matrix.of fun r : Fin k ↦
    if h : (r : ℕ) < k - 2 then u ⟨r, h⟩ else if (r : ℕ) = k - 2 then y else z

private lemma augMat_updateRow_left {F : Type*} {k : ℕ} (hk : 3 ≤ k)
    (u : Fin (k - 2) → Fin k → F) (y y' z : Fin k → F) :
    augMat u y' z = (augMat u y z).updateRow ⟨k - 2, by omega⟩ y' := by
  ext r j
  by_cases hr : r = ⟨k - 2, by omega⟩
  · subst hr; simp [augMat]
  · have hrv : (r : ℕ) ≠ k - 2 := fun h ↦ hr (Fin.ext h)
    simp [augMat, hr, hrv]

private lemma augMat_updateRow_right {F : Type*} {k : ℕ} (hk : 3 ≤ k)
    (u : Fin (k - 2) → Fin k → F) (y z z' : Fin k → F) :
    augMat u y z' = (augMat u y z).updateRow ⟨k - 1, by omega⟩ z' := by
  ext r j
  by_cases hr : r = ⟨k - 1, by omega⟩
  · subst hr; simp [augMat, show ¬ (k - 1 < k - 2) by omega, show ¬ (k - 1 = k - 2) by omega]
  · simp only [augMat, Matrix.of_apply, Matrix.updateRow_apply, hr, ↓reduceIte]
    split_ifs
    · rfl
    · rfl
    · exfalso; have hne : (r : ℕ) ≠ k - 1 := fun h ↦ hr (Fin.ext h); have := r.isLt; omega

section AugDetProps

variable {F : Type*} [CommRing F] {k : ℕ} (hk : 3 ≤ k)
include hk

private lemma augDet_add_right {u : Fin (k - 2) → Fin k → F} (y z₁ z₂ : Fin k → F) :
    augDet u y (z₁ + z₂) = augDet u y z₁ + augDet u y z₂ := by
  change (augMat u y (z₁ + z₂)).det = (augMat u y z₁).det + (augMat u y z₂).det
  rw [augMat_updateRow_right hk u y z₁ (z₁ + z₂), Matrix.det_updateRow_add,
    ← augMat_updateRow_right hk u y z₁ z₁, ← augMat_updateRow_right hk u y z₁ z₂]

private lemma augDet_smul_right {u : Fin (k - 2) → Fin k → F} (c : F) (y z : Fin k → F) :
    augDet u y (c • z) = c * augDet u y z := by
  change (augMat u y (c • z)).det = c * (augMat u y z).det
  rw [augMat_updateRow_right hk u y z (c • z), Matrix.det_updateRow_smul,
    ← augMat_updateRow_right hk u y z z]

private lemma augDet_add_left {u : Fin (k - 2) → Fin k → F} (y₁ y₂ z : Fin k → F) :
    augDet u (y₁ + y₂) z = augDet u y₁ z + augDet u y₂ z := by
  change (augMat u (y₁ + y₂) z).det = (augMat u y₁ z).det + (augMat u y₂ z).det
  rw [augMat_updateRow_left hk u y₁ (y₁ + y₂) z, Matrix.det_updateRow_add,
    ← augMat_updateRow_left hk u y₁ y₁ z, ← augMat_updateRow_left hk u y₁ y₂ z]

private lemma augDet_smul_left {u : Fin (k - 2) → Fin k → F} (c : F) (y z : Fin k → F) :
    augDet u (c • y) z = c * augDet u y z := by
  change (augMat u (c • y) z).det = c * (augMat u y z).det
  rw [augMat_updateRow_left hk u y (c • y) z, Matrix.det_updateRow_smul,
    ← augMat_updateRow_left hk u y y z]

private lemma augDet_self {u : Fin (k - 2) → Fin k → F} (y : Fin k → F) :
    augDet u y y = 0 := by
  rw [augDet_def]
  refine Matrix.det_zero_of_row_eq (i := ⟨k - 2, by omega⟩) (j := ⟨k - 1, by omega⟩)
    (fun h ↦ by have h' := congrArg Fin.val h; dsimp at h'; omega) ?_
  ext j
  simp [show ¬ (k - 1 < k - 2) by omega]

private lemma augDet_swap {u : Fin (k - 2) → Fin k → F} (y z : Fin k → F) :
    augDet u z y = -augDet u y z := by
  have h := augDet_self hk (u := u) (y + z)
  rw [augDet_add_left hk, augDet_add_right hk, augDet_add_right hk, augDet_self hk,
    augDet_self hk, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

private lemma augDet_mem_left {u : Fin (k - 2) → Fin k → F} (j : Fin (k - 2)) (z : Fin k → F) :
    augDet u (u j) z = 0 := by
  rw [augDet_def]
  refine Matrix.det_zero_of_row_eq (i := ⟨j.val, by omega⟩) (j := ⟨k - 2, by omega⟩)
    (fun h ↦ by have h' := congrArg Fin.val h; dsimp at h'; omega) ?_
  ext m
  simp [j.isLt]

private lemma augDet_mem_right {u : Fin (k - 2) → Fin k → F} (y : Fin k → F) (j : Fin (k - 2)) :
    augDet u y (u j) = 0 := by
  rw [augDet_swap hk, augDet_mem_left hk, neg_zero]

private lemma augDet_zero_right {u : Fin (k - 2) → Fin k → F} (y : Fin k → F) :
    augDet u y 0 = 0 := by
  simpa using augDet_smul_right hk (0 : F) y 0

private lemma augDet_zero_left {u : Fin (k - 2) → Fin k → F} (z : Fin k → F) :
    augDet u 0 z = 0 := by
  simpa using augDet_smul_left hk (0 : F) 0 z

end AugDetProps

private lemma augDet_ne_zero_of_isKArc {F J : Type*} [Field F] {k : ℕ} (hk : 3 ≤ k)
    {v : J → Fin k → F} (hv : IsKArc F k v) (a : Fin (k - 2) ↪ J) {y z : J}
    (hy : y ∉ Finset.univ.map a) (hz : z ∉ Finset.univ.map a) (hyz : y ≠ z) :
    augDet (v ∘ a) (v y) (v z) ≠ 0 := by
  classical
  let f : Fin k → J := fun r ↦
    if h : (r : ℕ) < k - 2 then a ⟨r, h⟩ else if (r : ℕ) = k - 2 then y else z
  have hf : Function.Injective f := by
    intro r₁ r₂ hr
    by_cases h1 : (r₁ : ℕ) < k - 2 <;> by_cases h2 : (r₂ : ℕ) < k - 2
    · simp only [f, h1, h2, ↓reduceDIte] at hr
      exact Fin.ext (by simpa using congrArg Fin.val (a.injective hr))
    · simp only [f, h1, h2, ↓reduceDIte] at hr
      split_ifs at hr
      · exact absurd (Finset.mem_map.mpr ⟨⟨r₁, h1⟩, Finset.mem_univ _, hr⟩) hy
      · exact absurd (Finset.mem_map.mpr ⟨⟨r₁, h1⟩, Finset.mem_univ _, hr⟩) hz
    · simp only [f, h1, h2, ↓reduceDIte] at hr
      split_ifs at hr
      · exact absurd (Finset.mem_map.mpr ⟨⟨r₂, h2⟩, Finset.mem_univ _, hr.symm⟩) hy
      · exact absurd (Finset.mem_map.mpr ⟨⟨r₂, h2⟩, Finset.mem_univ _, hr.symm⟩) hz
    · simp only [f, h1, h2, ↓reduceDIte] at hr
      split_ifs at hr with h1' h2' h2'
      · exact Fin.ext (by omega)
      · exact absurd hr hyz
      · exact absurd hr.symm hyz
      · exact Fin.ext (by omega)
  have hncard : (Set.range f).ncard = k := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hf, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hli : LinearIndependent F (fun r : Fin k ↦ v (f r)) :=
    (hv (Set.range f) hncard).comp (fun r ↦ ⟨f r, Set.mem_range_self r⟩)
      (fun _ _ h ↦ hf (congrArg Subtype.val h))
  have hmat : (Matrix.of fun r : Fin k ↦ v (f r)) =
      Matrix.of (fun r : Fin k ↦ if h : (r : ℕ) < k - 2 then (v ∘ a) ⟨r, h⟩
        else if (r : ℕ) = k - 2 then v y else v z) := by
    ext r j; simp only [Matrix.of_apply, Function.comp_apply, f]; split_ifs <;> rfl
  rw [augDet_def, ← hmat, ← Matrix.nonsingular_iff_det_ne_zero, ← Matrix.linearIndependent_row_iff]
  exact hli

private lemma segre_det_projection {F J : Type*} [Field F] {k : ℕ} (hk : 3 ≤ k)
    (v : J → Fin k → F) (a : Fin (k - 2) ↪ J) {e₁ e₂ : J}
    (hΔ : augDet (v ∘ a) (v e₁) (v e₂) ≠ 0) :
    let Δ := augDet (v ∘ a) (v e₁) (v e₂)
    let φ : (Fin k → F) →ₗ[F] (Fin 2 → F) :=
      { toFun := fun z ↦ ![augDet (v ∘ a) (v e₁) z, augDet (v ∘ a) (v e₂) z]
        map_add' := fun z₁ z₂ ↦ by ext i; fin_cases i <;> simp [augDet_add_right hk]
        map_smul' := fun c z ↦ by ext i; fin_cases i <;> simp [augDet_smul_right hk] }
    ∀ y z : Fin k → F, Matrix.det ![φ y, φ z] = Δ * augDet (v ∘ a) y z := by
  intro Δ φ
  let rows : Fin k → Fin k → F := fun r ↦
    if h : (r : ℕ) < k - 2 then v (a ⟨r, h⟩) else if (r : ℕ) = k - 2 then v e₁ else v e₂
  have hli_rows : LinearIndependent F rows :=
    (Matrix.linearIndependent_row_iff (A := Matrix.of rows)).mpr
      (Matrix.nonsingular_iff_det_ne_zero.mpr hΔ)
  have hspan_rows : Submodule.span F (Set.range rows) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli_rows, Fintype.card_fin, Module.finrank_fin_fun]
  let B : (Fin k → F) → (Fin k → F) → F := fun y z ↦ Matrix.det ![φ y, φ z] - Δ * augDet (v ∘ a) y z
  have hB_al : ∀ (j : Fin (k - 2)) (z : Fin k → F), B (v (a j)) z = 0 := fun j z ↦ by
    simp only [B, φ, LinearMap.coe_mk, AddHom.coe_mk, det_fin_two_vec, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    change (augDet (v ∘ a) (v e₁) ((v ∘ a) j) * augDet (v ∘ a) (v e₂) z -
        augDet (v ∘ a) (v e₂) ((v ∘ a) j) * augDet (v ∘ a) (v e₁) z) -
      Δ * augDet (v ∘ a) ((v ∘ a) j) z = 0
    rw [augDet_mem_right hk, augDet_mem_right hk, augDet_mem_left hk]; ring
  have hB_ar : ∀ (y : Fin k → F) (j : Fin (k - 2)), B y (v (a j)) = 0 := fun y j ↦ by
    simp only [B, φ, LinearMap.coe_mk, AddHom.coe_mk, det_fin_two_vec, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    change (augDet (v ∘ a) (v e₁) y * augDet (v ∘ a) (v e₂) ((v ∘ a) j) -
        augDet (v ∘ a) (v e₂) y * augDet (v ∘ a) (v e₁) ((v ∘ a) j)) -
      Δ * augDet (v ∘ a) y ((v ∘ a) j) = 0
    rw [augDet_mem_right hk, augDet_mem_right hk, augDet_mem_right hk]; ring
  have hB_ee : ∀ x : Fin k → F, B x x = 0 := fun x ↦ by
    simp only [B, det_fin_two_vec, augDet_self hk]; ring
  have hB_12 : B (v e₁) (v e₂) = 0 := by
    simp only [B, φ, LinearMap.coe_mk, AddHom.coe_mk, det_fin_two_vec, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [augDet_self hk, augDet_self hk, augDet_swap hk (v e₁) (v e₂)]
    dsimp only [Δ]; ring
  have hB_21 : B (v e₂) (v e₁) = 0 := by
    simp only [B, φ, LinearMap.coe_mk, AddHom.coe_mk, det_fin_two_vec, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [augDet_self hk, augDet_self hk, augDet_swap hk (v e₁) (v e₂)]
    dsimp only [Δ]; ring
  have hB_gen : ∀ r₁ r₂ : Fin k, B (rows r₁) (rows r₂) = 0 := by
    intro r₁ r₂
    by_cases h1 : (r₁ : ℕ) < k - 2 <;> by_cases h2 : (r₂ : ℕ) < k - 2
    · simp only [rows, h1, ↓reduceDIte]; exact hB_al _ _
    · simp only [rows, h1, ↓reduceDIte]; exact hB_al _ _
    · simp only [rows, h2, ↓reduceDIte]; exact hB_ar _ _
    · simp only [rows, h1, h2, ↓reduceDIte]
      by_cases h1' : (r₁ : ℕ) = k - 2 <;> by_cases h2' : (r₂ : ℕ) = k - 2
      · simp [h1', h2', hB_ee]
      · simp [h1', h2', hB_12]
      · simp [h1', h2', hB_21]
      · simp [h1', h2', hB_ee]
  intro y z
  have hy_mem : y ∈ Submodule.span F (Set.range rows) := hspan_rows ▸ Submodule.mem_top
  have hz_mem : z ∈ Submodule.span F (Set.range rows) := hspan_rows ▸ Submodule.mem_top
  refine sub_eq_zero.mp ?_
  refine Submodule.span_induction (p := fun y _ ↦ B y z = 0) ?_ ?_ ?_ ?_ hy_mem
  · rintro _ ⟨r₁, rfl⟩
    refine Submodule.span_induction (p := fun z _ ↦ B (rows r₁) z = 0) ?_ ?_ ?_ ?_ hz_mem
    · rintro _ ⟨r₂, rfl⟩; exact hB_gen r₁ r₂
    · simp [B, det_fin_two_vec, augDet_zero_right hk]
    · intro z₁ z₂ _ _ h1 h2
      have hadd : B (rows r₁) (z₁ + z₂) = B (rows r₁) z₁ + B (rows r₁) z₂ := by
        simp only [B, map_add, det_fin_two_vec, Pi.add_apply, augDet_add_right hk]; ring
      rw [hadd, h1, h2, add_zero]
    · intro c w _ hw
      have hsm : B (rows r₁) (c • w) = c * B (rows r₁) w := by
        simp only [B, map_smul, det_fin_two_vec, Pi.smul_apply, smul_eq_mul, augDet_smul_right hk]
        ring
      rw [hsm, hw, mul_zero]
  · simp [B, det_fin_two_vec, augDet_zero_left hk]
  · intro y₁ y₂ _ _ h1 h2
    have hadd : B (y₁ + y₂) z = B y₁ z + B y₂ z := by
      simp only [B, map_add, det_fin_two_vec, Pi.add_apply, augDet_add_left hk]; ring
    rw [hadd, h1, h2, add_zero]
  · intro c w _ hw
    have hsm : B (c • w) z = c * B w z := by
      simp only [B, map_smul, det_fin_two_vec, Pi.smul_apply, smul_eq_mul, augDet_smul_left hk]
      ring
    rw [hsm, hw, mul_zero]

/-- **Segre's Lemma of Tangents**: for `3 ≤ k ≤ p + 2`, a `k`-arc `v : J → Fin k → ZMod p` with
`Fintype.card J = p + 2`, and a `(k - 2)`-element subset `A` enumerated by
`a : Fin (k - 2) ↪ J`, there exist a homogeneous polynomial `Q` of degree `k - 3`, a linear
projection `φ : (Fin k → ZMod p) →ₗ[ZMod p] (Fin 2 → ZMod p)`, and nonzero scalars `Δ, C` such
that `det ![φ y, φ z] = Δ * augDet (v ∘ a) y z` and
`Q(φ(v x)) * ∏ y ∈ (univ \ A).erase x, augDet (v ∘ a) (v y) (v x) = C` for all `x ∈ univ \ A`. -/
theorem segre_lemma_of_tangents {p : ℕ} [Fact p.Prime] {J : Type*} [Fintype J] [DecidableEq J]
    {k : ℕ} (hk : 3 ≤ k) (hk_le : k ≤ p + 2) {v : J → Fin k → ZMod p}
    (hv : IsKArc (ZMod p) k v) (hJ : Fintype.card J = p + 2)
    {A : Finset J} (a : Fin (k - 2) ↪ J) (ha : Finset.univ.map a = A) :
    ∃ (Q : MvPolynomial (Fin 2) (ZMod p))
      (φ : (Fin k → ZMod p) →ₗ[ZMod p] (Fin 2 → ZMod p)) (Δ C : ZMod p),
      Q.IsHomogeneous (k - 3) ∧ Δ ≠ 0 ∧ C ≠ 0 ∧
      (∀ y z : Fin k → ZMod p, Matrix.det ![φ y, φ z] = Δ * augDet (v ∘ a) y z) ∧
      ∀ x ∈ Finset.univ \ A,
        MvPolynomial.eval (φ (v x)) Q *
          ∏ y ∈ (Finset.univ \ A).erase x, augDet (v ∘ a) (v y) (v x) = C := by
  have hAcard : A.card = k - 2 := by
    rw [← ha, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hcompl_card : (Finset.univ \ A).card = p + 4 - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, hJ, hAcard]; omega
  obtain ⟨e₁, he₁, e₂, he₂, he₁₂⟩ :=
    Finset.one_lt_card.mp (show 1 < (Finset.univ \ A).card by omega)
  let Δ : ZMod p := augDet (v ∘ a) (v e₁) (v e₂)
  have hΔ : Δ ≠ 0 := augDet_ne_zero_of_isKArc hk hv a
    (by simpa [ha] using (Finset.mem_sdiff.mp he₁).2)
    (by simpa [ha] using (Finset.mem_sdiff.mp he₂).2) he₁₂
  let φ : (Fin k → ZMod p) →ₗ[ZMod p] (Fin 2 → ZMod p) :=
    { toFun := fun z ↦ ![augDet (v ∘ a) (v e₁) z, augDet (v ∘ a) (v e₂) z]
      map_add' := fun z₁ z₂ ↦ by ext i; fin_cases i <;> simp [augDet_add_right hk]
      map_smul' := fun c z ↦ by ext i; fin_cases i <;> simp [augDet_smul_right hk] }
  have hφ_det : ∀ y z : Fin k → ZMod p, Matrix.det ![φ y, φ z] = Δ * augDet (v ∘ a) y z :=
    segre_det_projection hk v a hΔ
  have hnorm : ∀ y ∈ Finset.univ \ A, ∃ μ : ZMod p, ∃ r ∈ projLineReps p,
      μ ≠ 0 ∧ φ (v y) = μ • r := by
    intro y hy
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < ((Finset.univ \ A).erase y).card by
      rw [Finset.card_erase_of_mem hy]; omega)
    have hdet_ne : Matrix.det ![φ (v y), φ (v z)] ≠ 0 := by
      rw [hφ_det]
      exact mul_ne_zero hΔ (augDet_ne_zero_of_isKArc hk hv a
        (by simpa [ha] using (Finset.mem_sdiff.mp hy).2)
        (by simpa [ha] using (Finset.mem_sdiff.mp (Finset.mem_erase.mp hz).2).2)
        (Finset.mem_erase.mp hz).1.symm)
    have hφy0 : φ (v y) ≠ 0 := fun h0 ↦ hdet_ne (by rw [h0, det_fin_two_vec]; simp)
    by_cases hw0 : φ (v y) 0 = 0
    · have hw1 : φ (v y) 1 ≠ 0 := fun h1 ↦ hφy0 (by ext i; fin_cases i <;> simp [hw0, h1])
      exact ⟨φ (v y) 1, ![0, 1], mem_projLineReps.mpr (Or.inl rfl), hw1,
        by ext i; fin_cases i <;> simp [hw0]⟩
    · exact ⟨φ (v y) 0, ![1, (φ (v y) 0)⁻¹ * φ (v y) 1], mem_projLineReps.mpr (Or.inr ⟨_, rfl⟩),
        hw0, by ext i; fin_cases i <;> simp [← mul_assoc, mul_inv_cancel₀ hw0]⟩
  choose μ r hr_mem hμ_ne hr_eq using hnorm
  let Simg : Finset (Fin 2 → ZMod p) := (Finset.univ \ A).attach.image fun y ↦ r y.val y.property
  have hSimg_sub : Simg ⊆ projLineReps p := fun u hu ↦ by
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hu; exact hr_mem y.val y.property
  have hr_inj : ∀ y₁ (hy₁ : y₁ ∈ Finset.univ \ A) y₂ (hy₂ : y₂ ∈ Finset.univ \ A),
      r y₁ hy₁ = r y₂ hy₂ → y₁ = y₂ := by
    intro y₁ hy₁ y₂ hy₂ heq
    by_contra hy₁₂
    have hdet_ne : Matrix.det ![φ (v y₁), φ (v y₂)] ≠ 0 := by
      rw [hφ_det]
      exact mul_ne_zero hΔ (augDet_ne_zero_of_isKArc hk hv a
        (by simpa [ha] using (Finset.mem_sdiff.mp hy₁).2)
        (by simpa [ha] using (Finset.mem_sdiff.mp hy₂).2) hy₁₂)
    apply hdet_ne
    rw [hr_eq y₁ hy₁, hr_eq y₂ hy₂, heq, det_smul_left_vec, det_fin_two_vec]
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  let T : Finset (Fin 2 → ZMod p) := projLineReps p \ Simg
  have hT_card : T.card = k - 3 := by
    have hSimg_card : Simg.card = p + 4 - k := by
      rw [Finset.card_image_of_injective _
          (fun y₁ y₂ h ↦ Subtype.ext (hr_inj y₁.val y₁.property y₂.val y₂.property h)),
        Finset.card_attach, hcompl_card]
    rw [Finset.card_sdiff_of_subset hSimg_sub, card_projLineReps p, hSimg_card]; omega
  let Q : MvPolynomial (Fin 2) (ZMod p) :=
    ∏ u ∈ T, (MvPolynomial.C (u 1) * MvPolynomial.X 0 - MvPolynomial.C (u 0) * MvPolynomial.X 1)
  have hQ_hom : Q.IsHomogeneous (k - 3) := by
    have hprod := MvPolynomial.IsHomogeneous.prod T
      (fun u ↦ MvPolynomial.C (σ := Fin 2) (u 1) * MvPolynomial.X 0 -
        MvPolynomial.C (u 0) * MvPolynomial.X 1)
      (fun _ ↦ 1) (fun u _ ↦
        (MvPolynomial.isHomogeneous_C_mul_X (σ := Fin 2) (u 1) 0).sub
          (MvPolynomial.isHomogeneous_C_mul_X (σ := Fin 2) (u 0) 1))
    rw [Finset.sum_const, smul_eq_mul, mul_one, hT_card] at hprod
    simpa [Q] using hprod
  have hQ_eval : ∀ w : Fin 2 → ZMod p, MvPolynomial.eval w Q = ∏ u ∈ T, Matrix.det ![w, u] := by
    intro w
    simp only [Q, map_prod, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    refine Finset.prod_congr rfl fun u _ ↦ ?_; rw [det_fin_two_vec]; ring
  let μProd : ZMod p := ∏ y ∈ (Finset.univ \ A).attach, μ y.val y.property
  have hμProd_ne : μProd ≠ 0 := Finset.prod_ne_zero_iff.mpr fun y _ ↦ hμ_ne y.val y.property
  let mExp : ℕ := p + 3 - k
  have hΔpow_ne : Δ ^ mExp ≠ 0 := pow_ne_zero mExp hΔ
  let C : ZMod p := ((-1 : ZMod p) ^ mExp * (-μProd)) / Δ ^ mExp
  have hC_ne : C ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero _ (by simp))
    (neg_ne_zero.mpr hμProd_ne)) hΔpow_ne
  refine ⟨Q, φ, Δ, C, hQ_hom, hΔ, hC_ne, hφ_det, fun x hx ↦ ?_⟩
  have hx_att : (⟨x, hx⟩ : ↥(Finset.univ \ A)) ∈ (Finset.univ \ A).attach := Finset.mem_attach _ _
  have hpart : T ∪ Simg.erase (r x hx) = (projLineReps p).erase (r x hx) := by
    ext u
    simp only [T, Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase]
    exact ⟨fun h ↦ h.elim (fun ⟨hu1, hu2⟩ ↦ ⟨fun he ↦ hu2 (he ▸ Finset.mem_image_of_mem _ hx_att),
      hu1⟩) (fun ⟨hne, hu⟩ ↦ ⟨hne, hSimg_sub hu⟩), fun ⟨hne, hu⟩ ↦
      if hus : u ∈ Simg then Or.inr ⟨hne, hus⟩ else Or.inl ⟨hu, hus⟩⟩
  have hdisj : Disjoint T (Simg.erase (r x hx)) := Finset.disjoint_left.mpr fun u huT huS ↦
    (Finset.mem_sdiff.mp huT).2 (Finset.erase_subset _ _ huS)
  have hSimg_prod :
      (∏ y ∈ (Finset.univ \ A).erase x, Matrix.det ![φ (v y), φ (v x)]) =
        (-1 : ZMod p) ^ mExp * (∏ y ∈ (Finset.univ \ A).attach.erase ⟨x, hx⟩, μ y.val y.property) *
          ∏ u ∈ Simg.erase (r x hx), Matrix.det ![φ (v x), u] := by
    have hbij :
        (∏ y ∈ (Finset.univ \ A).erase x, Matrix.det ![φ (v y), φ (v x)]) =
          ∏ y ∈ (Finset.univ \ A).attach.erase ⟨x, hx⟩,
            (-(μ y.val y.property) * Matrix.det ![φ (v x), r y.val y.property]) := by
      refine Finset.prod_bij (fun (y : J) hy ↦ ⟨y, (Finset.mem_erase.mp hy).2⟩)
        (fun y hy ↦ Finset.mem_erase.mpr
          ⟨fun h ↦ (Finset.mem_erase.mp hy).1 (congrArg Subtype.val h), Finset.mem_attach _ _⟩)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun y hy ↦ ⟨y.val, Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hy).1
            (Subtype.ext h),
          y.property⟩, rfl⟩)
        (fun y hy ↦ by
          rw [hr_eq y (Finset.mem_erase.mp hy).2, det_smul_left_vec, det_fin_two_vec,
            det_fin_two_vec]; ring)
    have hcard_er : ((Finset.univ \ A).attach.erase ⟨x, hx⟩).card = mExp := by
      rw [Finset.card_erase_of_mem hx_att, Finset.card_attach, hcompl_card]; omega
    have himg_er : Simg.erase (r x hx) =
        ((Finset.univ \ A).attach.erase ⟨x, hx⟩).image (fun y ↦ r y.val y.property) := by
      ext u
      simp only [Simg, Finset.mem_erase, Finset.mem_image, Finset.mem_attach, true_and, and_true]
      constructor
      · rintro ⟨hne, y, hy⟩; exact ⟨y, fun h ↦ hne (by rw [← hy, h]), hy⟩
      · rintro ⟨y, hy, hyu⟩
        exact ⟨fun h ↦ hy (Subtype.ext (hr_inj y.val y.property x hx (hyu.trans h))), y, hyu⟩
    rw [hbij, Finset.prod_mul_distrib, mul_assoc]
    have hneg_prod : (∏ y ∈ (Finset.univ \ A).attach.erase ⟨x, hx⟩, -(μ y.val y.property)) =
        (-1 : ZMod p) ^ mExp * ∏ y ∈
            (Finset.univ \ A).attach.erase ⟨x, hx⟩, μ y.val y.property := by
      have hterm : ∀ y : ↥(Finset.univ \ A), -(μ y.val y.property) =
          (-1 : ZMod p) * μ y.val y.property :=
        fun _ ↦ neg_eq_neg_one_mul _
      rw [Finset.prod_congr rfl fun y _ ↦ hterm y, Finset.prod_mul_distrib, Finset.prod_const,
        hcard_er]
    rw [hneg_prod, mul_assoc]
    congr 1
    rw [himg_er, Finset.prod_image (fun y₁ _ y₂ _ h ↦ Subtype.ext
        (hr_inj y₁.val y₁.property y₂.val y₂.property h))]
  have hprod_line : Q.eval (φ (v x)) * ∏ u ∈ Simg.erase (r x hx), Matrix.det ![φ (v x), u] =
      -(μ x hx) := by
    rw [hQ_eval, ← Finset.prod_union hdisj, hpart, hr_eq x hx]
    exact prod_det_projLineReps_eq_neg (hr_mem x hx) (μ x hx)
  have hprod_aug :
      (∏ y ∈ (Finset.univ \ A).erase x, Matrix.det ![φ (v y), φ (v x)]) =
        Δ ^ mExp * ∏ y ∈ (Finset.univ \ A).erase x, augDet (v ∘ a) (v y) (v x) := by
    have hcard_er : ((Finset.univ \ A).erase x).card = mExp := by
      rw [Finset.card_erase_of_mem hx, hcompl_card]; omega
    simp_rw [hφ_det, Finset.prod_mul_distrib, Finset.prod_const, hcard_er]
  have hμ_split : (-(μ x hx)) * ∏ y ∈ (Finset.univ \ A).attach.erase ⟨x, hx⟩, μ y.val y.property =
      -μProd := by
    rw [neg_mul, Finset.mul_prod_erase (Finset.univ \ A).attach (fun y ↦ μ y.val y.property) hx_att]
  rw [eq_div_iff hΔpow_ne]
  calc (Q.eval (φ (v x)) * ∏ y ∈ (Finset.univ \ A).erase x, augDet (v ∘ a) (v y) (v x)) *
        Δ ^ mExp
      = Q.eval (φ (v x)) * ∏ y ∈ (Finset.univ \ A).erase x, Matrix.det ![φ (v y), φ (v x)] := by
        rw [hprod_aug]; ring
    _ = (-1 : ZMod p) ^ mExp *
          ((Q.eval (φ (v x)) * ∏ u ∈ Simg.erase (r x hx), Matrix.det ![φ (v x), u]) *
            ∏ y ∈ (Finset.univ \ A).attach.erase ⟨x, hx⟩, μ y.val y.property) := by
        rw [hSimg_prod]; ring
    _ = (-1 : ZMod p) ^ mExp * (-μProd) := by
        rw [hprod_line, hμ_split]

private lemma sum_mvPolynomial_eval_div_prod_det_of_snd_ne_zero
    {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    {t : ℕ} (ht : Fintype.card ι = t + 2)
    {w : ι → Fin 2 → F} (hw : ∀ r i, r ≠ i → Matrix.det ![w r, w i] ≠ 0)
    (hw1 : ∀ i : ι, w i 1 ≠ 0)
    {Q : MvPolynomial (Fin 2) F} (hQ : Q.IsHomogeneous t) :
    ∑ i : ι, MvPolynomial.eval (w i) Q /
      ∏ r ∈ Finset.univ.erase i, Matrix.det ![w r, w i] = 0 := by
  let lam : ι → F := fun i ↦ w i 0 / w i 1
  have hlam_inj : Set.InjOn lam (Set.univ : Set ι) := by
    intro r _ i _ hri
    by_contra hne
    have hdet := hw r i hne
    rw [det_fin_two_vec] at hdet
    have heq : w r 0 * w i 1 = w r 1 * w i 0 := by
      have hmul : w r 0 / w r 1 = w i 0 / w i 1 := hri
      field_simp [hw1 r, hw1 i] at hmul
      exact hmul
    exact hdet (sub_eq_zero.mpr heq)
  let vProd : F := ∏ r : ι, w r 1
  have hvProd_ne : vProd ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ ↦ hw1 r
  have hden : ∀ i : ι, (∏ r ∈ Finset.univ.erase i, Matrix.det ![w r, w i]) =
      (-1 : F) ^ (t + 1) * vProd * (w i 1) ^ t *
        ∏ r ∈ Finset.univ.erase i, (lam i - lam r) := by
    intro i
    have hterm : ∀ r : ι, Matrix.det ![w r, w i] = (-1 : F) * w r 1 * w i 1 * (lam i - lam r) := by
      intro r; rw [det_fin_two_vec]; simp only [lam]; field_simp [hw1 r, hw1 i]; ring
    have hcard_er : (Finset.univ.erase i).card = t + 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, ht]; omega
    calc ∏ r ∈ Finset.univ.erase i, Matrix.det ![w r, w i]
        = ∏ r ∈ Finset.univ.erase i, ((-1 : F) * w r 1 * w i 1 * (lam i - lam r)) :=
          Finset.prod_congr rfl fun r _ ↦ hterm r
      _ = (-1 : F) ^ (t + 1) * ((∏ r ∈ Finset.univ.erase i, w r 1) * w i 1) * (w i 1) ^ t *
            ∏ r ∈ Finset.univ.erase i, (lam i - lam r) := by
          simp_rw [Finset.prod_mul_distrib, Finset.prod_const, hcard_er, pow_succ]; ring
      _ = (-1 : F) ^ (t + 1) * vProd * (w i 1) ^ t *
            ∏ r ∈ Finset.univ.erase i, (lam i - lam r) := by
          rw [Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have hmono : ∀ d : Fin 2 →₀ ℕ, d ∈ Q.support →
      ∑ i : ι, MvPolynomial.eval (w i) (MvPolynomial.monomial d (Q.coeff d)) /
        ∏ r ∈ Finset.univ.erase i, Matrix.det ![w r, w i] = 0 := by
    intro d hd
    have hdeg : d 0 + d 1 = t := by
      have h := hQ (MvPolynomial.mem_support_iff.mp hd)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
        Fin.sum_univ_two] at h
      simpa using h
    have hterm_mono : ∀ i : ι,
        MvPolynomial.eval (w i) (MvPolynomial.monomial d (Q.coeff d)) /
          ∏ r ∈ Finset.univ.erase i, Matrix.det ![w r, w i] =
          (Q.coeff d / ((-1 : F) ^ (t + 1) * vProd)) *
            ((Polynomial.X ^ d 0 : Polynomial F).eval (lam i) /
              ∏ r ∈ Finset.univ.erase i, (lam i - lam r)) := by
      intro i
      rw [MvPolynomial.eval_monomial]
      have hprod_d : (d.prod fun n e ↦ w i n ^ e) = w i 0 ^ d 0 * w i 1 ^ d 1 := by
        rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ d.support) _ (fun _ _ ↦ by simp),
          Fin.prod_univ_two]
      rw [hprod_d, hden i]
      have hw0 : w i 0 = lam i * w i 1 := by simp [lam, div_mul_cancel₀ _ (hw1 i)]
      rw [hw0, mul_pow, mul_assoc, ← pow_add, hdeg]
      simp only [Polynomial.eval_pow, Polynomial.eval_X]
      have hpow_ne : (w i 1) ^ t ≠ 0 := pow_ne_zero t (hw1 i)
      field_simp [hpow_ne]
    simp_rw [hterm_mono, ← Finset.mul_sum]
    have hlt : ((Polynomial.X ^ d 0 : Polynomial F)).degree < (Finset.univ : Finset ι).card := by
      rw [Polynomial.degree_X_pow, Finset.card_univ, ht]
      exact Nat.cast_lt.mpr (by omega)
    have hlag := Lagrange.coeff_eq_sum (s := (Finset.univ : Finset ι)) (by simpa using hlam_inj) hlt
    have hcoeff0 : ((Polynomial.X ^ d 0 : Polynomial F)).coeff ((Finset.univ : Finset ι).card - 1) =
        0 := by
      rw [Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ by
        rw [Finset.card_univ, ht] at h; omega)]
    rw [hcoeff0] at hlag
    rw [← hlag, mul_zero]
  rw [Q.as_sum]
  simp only [map_sum, div_eq_mul_inv, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun d hd ↦ by simpa only [div_eq_mul_inv] using hmono d hd

private lemma sum_mvPolynomial_of_change {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    {t : ℕ} (ht : Fintype.card ι = t + 2)
    {w w' : ι → Fin 2 → F} (hw : ∀ r i, r ≠ i → Matrix.det ![w r, w i] ≠ 0)
    (hw1 : ∀ i : ι, w' i 1 ≠ 0) (c : F) (hc : c ≠ 0)
    (hdet : ∀ r i, Matrix.det ![w' r, w' i] = c * Matrix.det ![w r, w i])
    {Q : MvPolynomial (Fin 2) F} (hQ : Q.IsHomogeneous t)
    (g : Fin 2 → MvPolynomial (Fin 2) F) (hg_hom : ∀ j : Fin 2, (g j).IsHomogeneous 1)
    (hg_eval : ∀ i j, MvPolynomial.eval (w' i) (g j) = w i j) :
    ∑ i : ι, MvPolynomial.eval (w i) Q /
      ∏ r ∈ Finset.univ.erase i, Matrix.det ![w r, w i] = 0 := by
  let Q' : MvPolynomial (Fin 2) F := MvPolynomial.aeval g Q
  have hQ' : Q'.IsHomogeneous t := by
    rw [← one_mul t]
    exact hQ.aeval g hg_hom
  have heval' : ∀ i, MvPolynomial.eval (w' i) Q' = MvPolynomial.eval (w i) Q := by
    intro i
    dsimp only [Q']
    clear hQ hQ'
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p j hp => simp [hp, hg_eval i j]
  have hsum' := sum_mvPolynomial_eval_div_prod_det_of_snd_ne_zero ht
    (w := w') (fun r i hri ↦ by rw [hdet]; exact mul_ne_zero hc (hw r i hri)) hw1 hQ'
  have hcongr : (∑ i : ι, MvPolynomial.eval (w' i) Q' /
      ∏ r ∈ Finset.univ.erase i, Matrix.det ![w' r, w' i]) =
      (c ^ (t + 1))⁻¹ * ∑ i : ι, MvPolynomial.eval (w i) Q /
        ∏ r ∈ Finset.univ.erase i, Matrix.det ![w r, w i] := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcard_er : (Finset.univ.erase i).card = t + 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, ht]; omega
    have hprod : (∏ r ∈ Finset.univ.erase i, Matrix.det ![w' r, w' i]) =
        c ^ (t + 1) * ∏ r ∈ Finset.univ.erase i, Matrix.det ![w r, w i] := by
      rw [Finset.prod_congr rfl fun r _ ↦ hdet r i, Finset.prod_mul_distrib, Finset.prod_const,
        hcard_er]
    rw [heval', hprod, div_mul_eq_div_div_swap, inv_mul_eq_div]
  rw [hcongr, mul_eq_zero] at hsum'
  exact hsum'.resolve_left (inv_ne_zero (pow_ne_zero _ hc))

/-- **One-dimensional homogeneous Lagrange vanishing**: for `t + 2` vectors `w : ι → Fin 2 → F`
over a finite field `F` with `t + 2 ≤ Fintype.card F` and `Matrix.det ![w r, w i] ≠ 0` for all
`r ≠ i`, and any homogeneous polynomial `Q` of degree `t`,
`∑ i, Q(w i) / ∏ r ≠ i, det(w r, w i) = 0`. -/
theorem sum_mvPolynomial_eval_div_prod_det_eq_zero
    {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι]
    {t : ℕ} (ht : Fintype.card ι = t + 2) (hle : t + 2 ≤ Fintype.card F)
    {w : ι → Fin 2 → F} (hw : ∀ r i, r ≠ i → Matrix.det ![w r, w i] ≠ 0)
    {Q : MvPolynomial (Fin 2) F} (hQ : Q.IsHomogeneous t) :
    ∑ i : ι, MvPolynomial.eval (w i) Q /
      ∏ r ∈ Finset.univ.erase i, Matrix.det ![w r, w i] = 0 := by
  classical
  have hw_ne : ∀ i : ι, w i ≠ 0 := fun i hi ↦ by
    obtain ⟨r, -, s, -, hrs⟩ := Finset.one_lt_card.mp (show 1 < (Finset.univ : Finset ι).card by
      rw [Finset.card_univ, ht]; omega)
    by_cases hir : r = i
    · have h0 := hw s i (by subst hir; exact hrs.symm); rw [hi, det_fin_two_vec] at h0; simp at h0
    · have h0 := hw r i hir; rw [hi, det_fin_two_vec] at h0; simp at h0
  by_cases hfst : ∀ i : ι, w i 0 ≠ 0
  · exact sum_mvPolynomial_of_change ht hw (w' := fun i ↦ ![w i 1, w i 0])
      (fun i ↦ by simp [hfst i]) (-1) (by simp)
      (fun r i ↦ by rw [det_fin_two_vec, det_fin_two_vec]; simp) hQ
      ![MvPolynomial.X 1, MvPolynomial.X 0]
      (fun j ↦ match j with
        | 0 => MvPolynomial.isHomogeneous_X F 1
        | 1 => MvPolynomial.isHomogeneous_X F 0)
      (fun i j ↦ match j with | 0 => by simp | 1 => by simp)
  · push Not at hfst
    obtain ⟨i₀, hi₀⟩ := hfst
    have hi₀1 : w i₀ 1 ≠ 0 := fun h1 ↦ hw_ne i₀ (by ext j; fin_cases j <;> simp [hi₀, h1])
    let bad : ι → Finset F := fun i ↦ Finset.univ.filter fun a : F ↦ w i 1 - a * w i 0 = 0
    have hbad_card : ∀ i : ι, (bad i).card ≤ 1 := fun i ↦ by
      by_cases hwi0 : w i 0 = 0
      · have hbot : bad i = ∅ := by
          ext a
          simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, hwi0, mul_zero, sub_zero]
          exact fun h1 ↦ hw_ne i (by ext j; fin_cases j <;> simp [hwi0, h1])
        simp [hbot]
      · have hsing : bad i = {w i 1 / w i 0} := by
          ext a
          simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            sub_eq_zero]
          exact ⟨fun h ↦ (eq_div_iff hwi0).mpr h.symm, fun h ↦ by rw [h, div_mul_cancel₀ _ hwi0]⟩
        simp [hsing]
    have hlt_card : ((Finset.univ.erase i₀).biUnion bad).card < (Finset.univ : Finset F).card := by
      calc ((Finset.univ.erase i₀).biUnion bad).card
          ≤ ∑ i ∈ Finset.univ.erase i₀, (bad i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ Finset.univ.erase i₀, 1 := Finset.sum_le_sum fun i _ ↦ hbad_card i
        _ = t + 1 := by
            rw [Finset.sum_const, smul_eq_mul, mul_one,
              Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, ht]; omega
        _ < (Finset.univ : Finset F).card := by rw [Finset.card_univ]; omega
    obtain ⟨a, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
    have ha_ne : ∀ i : ι, w i 1 - a * w i 0 ≠ 0 := fun i h0 ↦ by
      by_cases hi : i = i₀
      · subst hi; rw [hi₀, mul_zero, sub_zero] at h0; exact hi₀1 h0
      · exact ha.2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩)
    exact sum_mvPolynomial_of_change ht hw (w' := fun i ↦ ![w i 0, w i 1 - a * w i 0])
      (fun i ↦ by simpa using ha_ne i) 1 one_ne_zero
      (fun r i ↦ by rw [det_fin_two_vec, det_fin_two_vec]; simp; ring) hQ
      ![MvPolynomial.X 0, MvPolynomial.X 1 + MvPolynomial.C a * MvPolynomial.X 0]
      (fun j ↦ match j with
        | 0 => MvPolynomial.isHomogeneous_X F 0
        | 1 => (MvPolynomial.isHomogeneous_X F 1).add (MvPolynomial.isHomogeneous_C_mul_X a 0))
      (fun i j ↦ match j with | 0 => by simp | 1 => by simp)

end ProjLineAndSegreLagrange

/-! ### Ball's prime-field MDS bound -/

section BallsBound

private def snocDet {F : Type*} [CommRing F] {k : ℕ} (t : Fin (k - 1) → Fin k → F)
    (y : Fin k → F) : F :=
  Matrix.det (Matrix.of fun r : Fin k ↦ if h : (r : ℕ) < k - 1 then t ⟨r, h⟩ else y)

private lemma snocDet_ne_zero_of_isKArc {F J : Type*} [Field F] {k : ℕ} (hk : 2 ≤ k)
    {v : J → Fin k → F} (hv : IsKArc F k v) (t : Fin (k - 1) ↪ J) {y : J}
    (hy : y ∉ Finset.univ.map t) :
    snocDet (v ∘ t) (v y) ≠ 0 := by
  classical
  let f : Fin k → J := fun r ↦ if h : (r : ℕ) < k - 1 then t ⟨r, h⟩ else y
  have hf : Function.Injective f := by
    intro r₁ r₂ hr
    by_cases h1 : (r₁ : ℕ) < k - 1 <;> by_cases h2 : (r₂ : ℕ) < k - 1
    · simp only [f, h1, h2, ↓reduceDIte] at hr
      exact Fin.ext (by simpa using congrArg Fin.val (t.injective hr))
    · simp only [f, h1, h2, ↓reduceDIte] at hr
      exact absurd (Finset.mem_map.mpr ⟨⟨r₁, h1⟩, Finset.mem_univ _, hr⟩) hy
    · simp only [f, h1, h2, ↓reduceDIte] at hr
      exact absurd (Finset.mem_map.mpr ⟨⟨r₂, h2⟩, Finset.mem_univ _, hr.symm⟩) hy
    · exact Fin.ext (by omega)
  have hncard : (Set.range f).ncard = k := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hf, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hli : LinearIndependent F (fun r : Fin k ↦ v (f r)) :=
    (hv (Set.range f) hncard).comp (fun r ↦ ⟨f r, Set.mem_range_self r⟩)
      (fun _ _ h ↦ hf (congrArg Subtype.val h))
  have hmat : (Matrix.of fun r : Fin k ↦ v (f r)) =
      Matrix.of (fun r : Fin k ↦ if h : (r : ℕ) < k - 1 then (v ∘ t) ⟨r, h⟩ else v y) := by
    ext r j; simp only [Matrix.of_apply, Function.comp_apply, f]; split_ifs <;> rfl
  rw [snocDet, ← hmat, ← Matrix.nonsingular_iff_det_ne_zero, ← Matrix.linearIndependent_row_iff]
  exact hli

private lemma exists_perm_snocDet_eq_augDet {F J : Type*} [CommRing F] [DecidableEq J] {k : ℕ}
    (hk : 3 ≤ k) (v : J → Fin k → F) (a : Fin (k - 2) ↪ J) (t : Fin (k - 1) ↪ J) {x : J}
    (hx : x ∉ Finset.univ.map a) (ht : Finset.univ.map t = insert x (Finset.univ.map a)) :
    ∃ σ : Equiv.Perm (Fin k), ∀ y : Fin k → F,
      snocDet (v ∘ t) y = (Equiv.Perm.sign σ : F) * augDet (v ∘ a) y (v x) := by
  let hA : Fin (k - 1) → J := fun r ↦ if h : (r : ℕ) < k - 2 then a ⟨r, h⟩ else x
  have hA_inj : Function.Injective hA := by
    intro r₁ r₂ hr
    by_cases h1 : (r₁ : ℕ) < k - 2 <;> by_cases h2 : (r₂ : ℕ) < k - 2
    · simp only [hA, h1, h2, ↓reduceDIte] at hr
      exact Fin.ext (by simpa using congrArg Fin.val (a.injective hr))
    · simp only [hA, h1, h2, ↓reduceDIte] at hr
      exact absurd (Finset.mem_map.mpr ⟨⟨r₁, h1⟩, Finset.mem_univ _, hr⟩) hx
    · simp only [hA, h1, h2, ↓reduceDIte] at hr
      exact absurd (Finset.mem_map.mpr ⟨⟨r₂, h2⟩, Finset.mem_univ _, hr.symm⟩) hx
    · exact Fin.ext (by have := r₁.isLt; have := r₂.isLt; omega)
  have hrange : Set.range t = Set.range hA := by
    have ht_set : Set.range t = (Finset.univ.map t : Set J) := by
      ext z; simp only [Set.mem_range, Finset.mem_coe, Finset.mem_map, Finset.mem_univ, true_and]
    have hA_set : Set.range hA = (insert x (Finset.univ.map a) : Set J) := by
      ext z
      constructor
      · rintro ⟨r, rfl⟩
        by_cases h : (r : ℕ) < k - 2
        · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨⟨r, h⟩, Finset.mem_univ _,
            by simp [hA, h]⟩))
        · exact Or.inl (by simp [hA, h])
      · rintro (rfl | hz)
        · exact ⟨⟨k - 2, by omega⟩, by simp [hA]⟩
        · obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hz)
          exact ⟨⟨j.val, by omega⟩, by simp [hA, j.isLt]⟩
    rw [ht_set, hA_set, ht, Finset.coe_insert]
  let e₁ : Fin (k - 1) ≃ Set.range t := Equiv.ofInjective t t.injective
  let e_rng : Set.range hA ≃ Set.range t :=
    ⟨fun z ↦ ⟨z.val, hrange.symm ▸ z.property⟩, fun z ↦ ⟨z.val, hrange ▸ z.property⟩,
      fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
  let e₂ : Fin (k - 1) ≃ Set.range t := (Equiv.ofInjective hA hA_inj).trans e_rng
  let τ : Equiv.Perm (Fin (k - 1)) := e₁.trans e₂.symm
  have hτ : ∀ r : Fin (k - 1), hA (τ r) = t r := fun r ↦
    congrArg Subtype.val (e₂.apply_symm_apply (e₁ r))
  let τExt : Equiv.Perm (Fin k) :=
    { toFun := fun r ↦ if h : (r : ℕ) < k - 1 then ⟨(τ ⟨r, h⟩ : ℕ), by omega⟩ else r
      invFun := fun r ↦ if h : (r : ℕ) < k - 1 then ⟨(τ.symm ⟨r, h⟩ : ℕ), by omega⟩ else r
      left_inv := fun r ↦ by
        dsimp only
        by_cases h1 : (r : ℕ) < k - 1
        · have h2 : (τ ⟨r, h1⟩ : ℕ) < k - 1 := (τ ⟨r, h1⟩).isLt
          simp [h1, h2]
        · simp [h1]
      right_inv := fun r ↦ by
        dsimp only
        by_cases h1 : (r : ℕ) < k - 1
        · have h2 : (τ.symm ⟨r, h1⟩ : ℕ) < k - 1 := (τ.symm ⟨r, h1⟩).isLt
          simp [h1, h2]
        · simp [h1] }
  let sw : Equiv.Perm (Fin k) := Equiv.swap ⟨k - 2, by omega⟩ ⟨k - 1, by omega⟩
  let σ : Equiv.Perm (Fin k) := τExt.trans sw
  have hsw_lt : ∀ {m : ℕ} (hm : m < k - 2), sw ⟨m, by omega⟩ = ⟨m, by omega⟩ := fun hm ↦
    Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp; omega))
      (Fin.ne_of_val_ne (by dsimp; omega))
  refine ⟨σ, fun y ↦ ?_⟩
  rw [snocDet, augDet_def]
  have hmat : (Matrix.of fun r : Fin k ↦ if h : (r : ℕ) < k - 1 then (v ∘ t) ⟨r, h⟩ else y) =
      (Matrix.of fun r : Fin k ↦ if h : (r : ℕ) < k - 2 then (v ∘ a) ⟨r, h⟩
        else if (r : ℕ) = k - 2 then y else v x).submatrix σ id := by
    ext r j
    simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, Function.comp_apply]
    by_cases hr : (r : ℕ) < k - 1
    · have hσr : σ r = sw ⟨(τ ⟨r, hr⟩ : ℕ), by omega⟩ := by simp [σ, τExt, hr]
      have htr : t ⟨r, hr⟩ = hA (τ ⟨r, hr⟩) := (hτ ⟨r, hr⟩).symm
      simp only [hr, ↓reduceDIte]
      rw [hσr, htr]
      by_cases hτ_lt : (τ ⟨r, hr⟩ : ℕ) < k - 2
      · simp [hA, hτ_lt, hsw_lt hτ_lt]
      · have hτ_eq : (τ ⟨r, hr⟩ : ℕ) = k - 2 := by have := (τ ⟨r, hr⟩).isLt; omega
        have hfin : (⟨(τ ⟨r, hr⟩ : ℕ), by omega⟩ : Fin k) = ⟨k - 2, by omega⟩ := Fin.ext hτ_eq
        have hsw_eq : sw ⟨k - 2, by omega⟩ = ⟨k - 1, by omega⟩ := Equiv.swap_apply_left _ _
        simp [hA, hτ_lt, hfin, hsw_eq, show ¬ (k - 1 < k - 2) by omega,
          show ¬ (k - 1 = k - 2) by omega]
    · have hr_eq : (r : ℕ) = k - 1 := by have := r.isLt; omega
      have hsw_r : sw r = ⟨k - 2, by omega⟩ := by
        rw [show r = ⟨k - 1, by omega⟩ from Fin.ext hr_eq]; exact Equiv.swap_apply_right _ _
      have hσr : σ r = ⟨k - 2, by omega⟩ := by simp [σ, τExt, hr, hsw_r]
      simp [hr, hσr]
  rw [hmat, Matrix.det_permute]

private lemma johnson_contraction {p : ℕ} [Fact p.Prime] {J : Type*} [DecidableEq J]
    {k : ℕ} (hk3 : 3 ≤ k) (hkp : k ≤ p) {B : Finset J} (hBcard : B.card = 2 * k - 3)
    (g : Finset J → ZMod p) (hg_ne : ∀ T ∈ B.powersetCard (k - 1), g T ≠ 0)
    (hsum_A : ∀ A ∈ B.powersetCard (k - 2), ∑ x ∈ B \ A, g (insert x A) = 0) : False := by
  obtain ⟨T₀, hT₀B, hT₀c⟩ :=
    Finset.exists_subset_card_eq (show k - 1 ≤ B.card by rw [hBcard]; omega)
  have hT₀_mem : T₀ ∈ B.powersetCard (k - 1) := Finset.mem_powersetCard.mpr ⟨hT₀B, hT₀c⟩
  let u (A : Finset J) : ZMod p :=
    (-1 : ZMod p) ^ (A ∩ T₀).card * (Nat.factorial (A ∩ T₀).card : ZMod p) *
      (Nat.factorial (k - 2 - (A ∩ T₀).card) : ZMod p)
  have hbig : ∑ T ∈ B.powersetCard (k - 1), (∑ x ∈ T, u (T.erase x)) * g T = 0 := by
    have h0 : ∑ A ∈ B.powersetCard (k - 2), ∑ x ∈ B \ A, u A * g (insert x A) = 0 :=
      Finset.sum_eq_zero fun A hA ↦ by rw [← Finset.mul_sum, hsum_A A hA, mul_zero]
    rw [← h0]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨T, x⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hp ⊢
      exact ⟨⟨Finset.Subset.trans (Finset.erase_subset _ _) hp.1.1,
        by rw [Finset.card_erase_of_mem hp.2, hp.1.2]; omega⟩, hp.1.1 hp.2, Finset.notMem_erase _ _⟩
    · intro ⟨T₁, x₁⟩ hp₁ ⟨T₂, x₂⟩ hp₂ heq
      simp only [Sigma.mk.inj_iff] at heq
      obtain ⟨h1, h2⟩ := heq
      have hx₂ : x₂ = x₁ := eq_of_heq h2.symm
      subst hx₂
      simp only [Finset.mem_sigma] at hp₁ hp₂
      have hT : T₁ = T₂ := by rw [← Finset.insert_erase hp₁.2, ← Finset.insert_erase hp₂.2, h1]
      subst hT; rfl
    · intro ⟨A, x⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hp
      have hxB : x ∈ B := (Finset.mem_sdiff.mp hp.2).1
      have hxA : x ∉ A := (Finset.mem_sdiff.mp hp.2).2
      refine ⟨⟨insert x A, x⟩, Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.insert_subset_iff.mpr ⟨hxB, hp.1.1⟩, by
          rw [Finset.card_insert_of_notMem hxA, hp.1.2]; omega⟩,
        Finset.mem_insert_self _ _⟩, ?_⟩
      ext y <;> simp [Finset.erase_insert hxA]
    · intro ⟨T, x⟩ hp
      simp only [Finset.mem_sigma] at hp
      rw [Finset.insert_erase hp.2]
  have hinner_ne : ∀ T ∈ B.powersetCard (k - 1), T ≠ T₀ → ∑ x ∈ T, u (T.erase x) = 0 := by
    intro T hT hTT₀
    obtain ⟨hTB, hTc⟩ := Finset.mem_powersetCard.mp hT
    let s := (T ∩ T₀).card
    have hs1 : 1 ≤ s := by
      have hun := Finset.card_union_add_card_inter T T₀
      have hle : (T ∪ T₀).card ≤ B.card := Finset.card_le_card (Finset.union_subset hTB hT₀B)
      rw [hTc, hT₀c] at hun
      rw [hBcard] at hle
      omega
    have hs_lt : s < k - 1 := by
      by_contra hge
      have hle : s ≤ k - 1 := (Finset.card_le_card Finset.inter_subset_left).trans_eq hTc
      have heq_s : (T ∩ T₀).card = T.card := by rw [hTc]; omega
      have hsub1 : T ⊆ T₀ := Finset.Subset.trans
        (Finset.eq_of_subset_of_card_le Finset.inter_subset_left heq_s.ge).symm.subset
        Finset.inter_subset_right
      exact hTT₀ (Finset.eq_of_subset_of_card_le hsub1 (by rw [hTc, hT₀c]))
    have hsplit : ∑ x ∈ T, u (T.erase x) =
        ∑ x ∈ T \ T₀, u (T.erase x) + ∑ x ∈ T ∩ T₀, u (T.erase x) := by
      have hsub : T \ (T ∩ T₀) = T \ T₀ := by ext y; simp
      rw [← Finset.sum_sdiff (s₁ := T ∩ T₀) (s₂ := T) Finset.inter_subset_left, hsub, add_comm]
    have h1 : ∀ x ∈ T \ T₀, u (T.erase x) =
        (-1 : ZMod p) ^ s * (Nat.factorial s : ZMod p) *
          (Nat.factorial (k - 2 - s) : ZMod p) := fun x hx ↦ by
      have hinter : T.erase x ∩ T₀ = T ∩ T₀ := by
        ext y; simp only [Finset.mem_inter, Finset.mem_erase]
        exact ⟨fun ⟨⟨_, hyT⟩, hy0⟩ ↦ ⟨hyT, hy0⟩,
          fun ⟨hyT, hy0⟩ ↦ ⟨⟨fun h ↦ (Finset.mem_sdiff.mp hx).2 (h ▸ hy0), hyT⟩, hy0⟩⟩
      simp [u, hinter, s]
    have h2 : ∀ x ∈ T ∩ T₀, u (T.erase x) =
        (-1 : ZMod p) ^ (s - 1) * (Nat.factorial (s - 1) : ZMod p) *
          (Nat.factorial (k - 1 - s) : ZMod p) := fun x hx ↦ by
      have hinter : T.erase x ∩ T₀ = (T ∩ T₀).erase x := by
        ext y; simp only [Finset.mem_inter, Finset.mem_erase]; tauto
      have hcard_er : (T.erase x ∩ T₀).card = s - 1 := by rw [hinter, Finset.card_erase_of_mem hx]
      simp only [u, hcard_er, show k - 2 - (s - 1) = k - 1 - s by omega]
    have hcard_diff : (T \ T₀).card = k - 1 - s := by
      have : T \ (T ∩ T₀) = T \ T₀ := by ext y; simp
      rw [← this, Finset.card_sdiff_of_subset Finset.inter_subset_left, hTc]
    rw [hsplit, Finset.sum_congr rfl h1, Finset.sum_congr rfl h2,
      Finset.sum_const, Finset.sum_const, hcard_diff, nsmul_eq_mul, nsmul_eq_mul]
    have hZ : (((k - 1 - s : ℕ) : ℤ) *
          ((-1 : ℤ) ^ s * (Nat.factorial s : ℤ) * (Nat.factorial (k - 2 - s) : ℤ)) +
        (s : ℤ) *
          ((-1 : ℤ) ^ (s - 1) * (Nat.factorial (s - 1) : ℤ) * (Nat.factorial (k - 1 - s) : ℤ))) =
        0 := by
      have hfac1 : ((k - 1 - s : ℕ) : ℤ) * (Nat.factorial (k - 2 - s) : ℤ) =
          (Nat.factorial (k - 1 - s) : ℤ) := by
        rw [show k - 1 - s = (k - 2 - s) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
      have hfac2 : (s : ℤ) * (Nat.factorial (s - 1) : ℤ) = (Nat.factorial s : ℤ) := by
        exact_mod_cast Nat.mul_factorial_pred (by omega : s ≠ 0)
      have hneg : (-1 : ℤ) ^ s = -((-1 : ℤ) ^ (s - 1)) := by
        conv_lhs => rw [show s = (s - 1) + 1 by omega]
        rw [pow_succ]; ring
      calc _ = (-1 : ℤ) ^ s * (Nat.factorial s : ℤ) *
              (((k - 1 - s : ℕ) : ℤ) * (Nat.factorial (k - 2 - s) : ℤ)) +
            (-1 : ℤ) ^ (s - 1) * ((s : ℤ) * (Nat.factorial (s - 1) : ℤ)) *
              (Nat.factorial (k - 1 - s) : ℤ) := by ring
        _ = (-1 : ℤ) ^ s * (Nat.factorial s : ℤ) * (Nat.factorial (k - 1 - s) : ℤ) +
            (-1 : ℤ) ^ (s - 1) * (Nat.factorial s : ℤ) * (Nat.factorial (k - 1 - s) : ℤ) := by
            rw [hfac1, hfac2]
        _ = 0 := by rw [hneg]; ring
    simpa [mul_assoc] using congrArg (Int.cast (R := ZMod p)) hZ
  have hinner_T₀ : ∑ x ∈ T₀, u (T₀.erase x) =
      (-1 : ZMod p) ^ (k - 2) * (Nat.factorial (k - 1) : ZMod p) := by
    have h1 : ∀ x ∈ T₀, u (T₀.erase x) =
        (-1 : ZMod p) ^ (k - 2) * (Nat.factorial (k - 2) : ZMod p) := fun x hx ↦ by
      have hinter : T₀.erase x ∩ T₀ = T₀.erase x :=
        Finset.inter_eq_left.mpr (Finset.erase_subset _ _)
      have hcard_er : (T₀.erase x ∩ T₀).card = k - 2 := by
        rw [hinter, Finset.card_erase_of_mem hx, hT₀c]; omega
      simp only [u, hcard_er, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, hT₀c, nsmul_eq_mul]
    have hfac : (k - 1 : ℕ) * Nat.factorial (k - 2) = Nat.factorial (k - 1) := by
      rw [show k - 1 = (k - 2) + 1 by omega, Nat.factorial_succ]
    calc ((k - 1 : ℕ) : ZMod p) *
          ((-1 : ZMod p) ^ (k - 2) * (Nat.factorial (k - 2) : ZMod p))
        = (-1 : ZMod p) ^ (k - 2) * (((k - 1) * Nat.factorial (k - 2) : ℕ) : ZMod p) := by
          push_cast; ring
      _ = (-1 : ZMod p) ^ (k - 2) * (Nat.factorial (k - 1) : ZMod p) := by rw [hfac]
  rw [← Finset.add_sum_erase _ _ hT₀_mem] at hbig
  have hrest0 : ∑ T ∈ (B.powersetCard (k - 1)).erase T₀, (∑ x ∈ T, u (T.erase x)) * g T = 0 :=
    Finset.sum_eq_zero fun T hT ↦ by
      rw [hinner_ne T (Finset.mem_erase.mp hT).2 (Finset.mem_erase.mp hT).1, zero_mul]
  rw [hrest0, add_zero, hinner_T₀] at hbig
  have hfac_ne : (Nat.factorial (k - 1) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, Nat.Prime.dvd_factorial (Fact.out (p := Nat.Prime p))]; omega
  exact absurd hbig (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by simp)) hfac_ne) (hg_ne T₀ hT₀_mem))

private lemma card_le_prime_add_one_of_le_half {p : ℕ} [Fact p.Prime] {J : Type*} [Fintype J]
    {k : ℕ} {v : J → Fin k → ZMod p} (hv : IsKArc (ZMod p) k v)
    (hJ : Fintype.card J = p + 2) (hk3 : 3 ≤ k) (hkhalf : 2 * k ≤ p + 1) : False := by
  classical
  have hp1_even : Even (p + 1) := ((Fact.out (p := p.Prime)).odd_of_ne_two (by omega)).add_one
  obtain ⟨B, -, hBcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset J))
    (n := 2 * k - 3) (by rw [Finset.card_univ, hJ]; omega)
  have hex_ord : ∀ (m : ℕ) (S : Finset J), S.card = m →
      ∃ f : Fin m ↪ J, Finset.univ.map f = S := by
    intro m S hS
    let e := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS])
    refine ⟨⟨fun i ↦ (e.symm i).val, Subtype.val_injective.comp e.symm.injective⟩, ?_⟩
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e.symm i).property, fun hx ↦ ⟨e ⟨x, hx⟩, by simp⟩⟩
  let g (T : Finset J) : ZMod p :=
    if h : T.card = k - 1 then
      let t := Classical.choose (hex_ord (k - 1) T h)
      ((∏ y ∈ Finset.univ \ T, snocDet (v ∘ t) (v y)) *
        (∏ y ∈ B \ T, snocDet (v ∘ t) (v y)))⁻¹
    else 0
  have hg_ne : ∀ T ∈ B.powersetCard (k - 1), g T ≠ 0 := by
    intro T hT
    have hTc : T.card = k - 1 := (Finset.mem_powersetCard.mp hT).2
    simp only [g, hTc, ↓reduceDIte]
    set t := Classical.choose (hex_ord (k - 1) T hTc)
    have ht : Finset.univ.map t = T := Classical.choose_spec (hex_ord (k - 1) T hTc)
    refine inv_ne_zero (mul_ne_zero ?_ ?_) <;>
      · rw [Finset.prod_ne_zero_iff]
        intro y hy
        exact snocDet_ne_zero_of_isKArc (by omega) hv t (by
          rw [ht]; exact (Finset.mem_sdiff.mp hy).2)
  have hsum_A : ∀ A ∈ B.powersetCard (k - 2), ∑ x ∈ B \ A, g (insert x A) = 0 := by
    intro A hA
    obtain ⟨hAB, hAc⟩ := Finset.mem_powersetCard.mp hA
    obtain ⟨a, ha⟩ := hex_ord (k - 2) A hAc
    obtain ⟨Q, φ, Δ, C, hQ, hΔ, hC, hφ_det, hsegre⟩ :=
      segre_lemma_of_tangents hk3 (by omega) hv hJ a ha
    have hBA_card : Fintype.card ↥(B \ A) = (k - 3) + 2 := by
      rw [Fintype.card_coe, Finset.card_sdiff_of_subset hAB, hBcard, hAc]; omega
    have hlag := sum_mvPolynomial_eval_div_prod_det_eq_zero hBA_card (by rw [ZMod.card p]; omega)
      (w := fun x : ↥(B \ A) ↦ φ (v x.val)) (fun r i hri ↦ by
        rw [hφ_det]
        exact mul_ne_zero hΔ (augDet_ne_zero_of_isKArc hk3 hv a
          (by simpa [ha] using (Finset.mem_sdiff.mp r.property).2)
          (by simpa [ha] using (Finset.mem_sdiff.mp i.property).2) (Subtype.coe_ne_coe.mpr hri))) hQ
    have hlag' : ∑ x ∈ B \ A, Q.eval (φ (v x)) /
        ∏ r ∈ (B \ A).erase x, Matrix.det ![φ (v r), φ (v x)] = 0 := by
      rw [← hlag, ← Finset.sum_coe_sort (B \ A)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      congr 1
      symm
      refine Finset.prod_bij (fun (r : ↥(B \ A)) _ ↦ r.val)
        (fun r hr ↦ Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hr).1
            (Subtype.ext h), r.property⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun r hr ↦ ⟨⟨r, (Finset.mem_erase.mp hr).2⟩, Finset.mem_erase.mpr
          ⟨fun h ↦ (Finset.mem_erase.mp hr).1 (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    have hterm : ∀ x ∈ B \ A,
        Q.eval (φ (v x)) / ∏ r ∈ (B \ A).erase x, Matrix.det ![φ (v r), φ (v x)] =
          (C / Δ ^ (k - 2)) * g (insert x A) := by
      intro x hx
      have hxB := (Finset.mem_sdiff.mp hx).1
      have hxA := (Finset.mem_sdiff.mp hx).2
      have hx_univ : x ∈ Finset.univ \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxA⟩
      have hT_card : (insert x A).card = k - 1 := by
        rw [Finset.card_insert_of_notMem hxA, hAc]; omega
      simp only [g, hT_card, ↓reduceDIte]
      set t := Classical.choose (hex_ord (k - 1) (insert x A) hT_card)
      have ht : Finset.univ.map t = insert x A :=
        Classical.choose_spec (hex_ord (k - 1) (insert x A) hT_card)
      have hxa : x ∉ Finset.univ.map a := by rwa [ha]
      obtain ⟨σ, hσ⟩ := exists_perm_snocDet_eq_augDet hk3 v a t hxa (by rwa [ha])
      have hsign_sq : ((Equiv.Perm.sign σ : ZMod p)) ^ 2 = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
      have hpow_even : ((Equiv.Perm.sign σ : ZMod p)) ^ (p + 1) = 1 := by
        obtain ⟨m, hm⟩ := hp1_even; rw [show p + 1 = 2 * m by omega, pow_mul, hsign_sq, one_pow]
      have hpart1 : Finset.univ \ insert x A = (Finset.univ \ A).erase x := by
        ext y; simp [Finset.mem_sdiff, Finset.mem_erase]
      have hpart2 : B \ insert x A = (B \ A).erase x := by
        ext y; simp [Finset.mem_sdiff, Finset.mem_erase]; tauto
      have hcard_sum : (Finset.univ \ insert x A).card + (B \ insert x A).card = p + 1 := by
        have hsub : insert x A ⊆ B := Finset.insert_subset_iff.mpr ⟨hxB, hAB⟩
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_sdiff_of_subset hsub,
          Finset.card_univ, hJ, hBcard, hT_card]; omega
      have hprod_rel :
          (∏ y ∈ Finset.univ \ insert x A, snocDet (v ∘ t) (v y)) *
              (∏ y ∈ B \ insert x A, snocDet (v ∘ t) (v y)) =
            (∏ y ∈ (Finset.univ \ A).erase x, augDet (v ∘ a) (v y) (v x)) *
              (∏ y ∈ (B \ A).erase x, augDet (v ∘ a) (v y) (v x)) := by
        simp_rw [hσ, Finset.prod_mul_distrib, Finset.prod_const]
        rw [← hpart1, ← hpart2]
        calc _ = ((Equiv.Perm.sign σ : ZMod p) ^
              ((Finset.univ \ insert x A).card + (B \ insert x A).card)) *
              ((∏ y ∈ Finset.univ \ insert x A, augDet (v ∘ a) (v y) (v x)) *
                (∏ y ∈ B \ insert x A, augDet (v ∘ a) (v y) (v x))) := by
              rw [pow_add]; ring
          _ = _ := by rw [hcard_sum, hpow_even, one_mul]
      have hden_val : (∏ r ∈ (B \ A).erase x, Matrix.det ![φ (v r), φ (v x)]) =
          Δ ^ (k - 2) * ∏ r ∈ (B \ A).erase x, augDet (v ∘ a) (v r) (v x) := by
        have hcard_er : ((B \ A).erase x).card = k - 2 := by
          rw [Finset.card_erase_of_mem hx, Finset.card_sdiff_of_subset hAB, hBcard, hAc]; omega
        simp_rw [hφ_det, Finset.prod_mul_distrib, Finset.prod_const, hcard_er]
      have hp1_ne : (∏ y ∈ (Finset.univ \ A).erase x, augDet (v ∘ a) (v y) (v x)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun y hy ↦ by
          rw [Finset.mem_erase, Finset.mem_sdiff] at hy
          exact augDet_ne_zero_of_isKArc hk3 hv a (by simpa [ha] using hy.2.2) hxa hy.1
      have hp2_ne : (∏ y ∈ (B \ A).erase x, augDet (v ∘ a) (v y) (v x)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun y hy ↦ by
          rw [Finset.mem_erase, Finset.mem_sdiff] at hy
          exact augDet_ne_zero_of_isKArc hk3 hv a (by simpa [ha] using hy.2.2) hxa hy.1
      have hQ_eq : Q.eval (φ (v x)) =
          C / ∏ y ∈ (Finset.univ \ A).erase x, augDet (v ∘ a) (v y) (v x) :=
        eq_div_of_mul_eq hp1_ne (hsegre x hx_univ)
      rw [hprod_rel, hden_val, hQ_eq]
      have hΔpow_ne : Δ ^ (k - 2) ≠ 0 := pow_ne_zero _ hΔ
      field_simp [hp1_ne, hp2_ne, hΔpow_ne]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, mul_eq_zero] at hlag'
    exact hlag'.resolve_left (div_ne_zero hC (pow_ne_zero _ hΔ))
  exact johnson_contraction hk3 (by omega) hBcard g hg_ne hsum_A

/-- **Ball's prime-field MDS bound ($k$-arc form)**: for any prime `p` and `2 ≤ k ≤ p`, every
`k`-arc `v : J → Fin k → ZMod p` satisfies `Fintype.card J ≤ p + 1`. -/
theorem IsKArc.card_le_prime_add_one {p : ℕ} [Fact p.Prime] {J : Type*} [Fintype J]
    {k : ℕ} {v : J → Fin k → ZMod p} (hv : IsKArc (ZMod p) k v)
    (hk2 : 2 ≤ k) (hkp : k ≤ p) :
    Fintype.card J ≤ p + 1 := by
  by_contra hlt
  have hge : p + 2 ≤ Fintype.card J := by omega
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset J))
    (by simpa only [Finset.card_univ] using hge)
  let J' := ↥s
  let v' : J' → Fin k → ZMod p := v ∘ Subtype.val
  have hv' : IsKArc (ZMod p) k v' := hv.comp_injective Subtype.val_injective
  have hJ' : Fintype.card J' = p + 2 := by simpa only [J', Fintype.card_coe] using hs
  have hmds_of_two : ∀ (u : J' → Fin 2 → ZMod p), IsKArc (ZMod p) 2 u → False := by
    intro u hu
    have ⟨hmds, hdim⟩ := isMDS_generatedBy_of_isKArc hu (by omega) (by omega)
    have hbound := card_le_card_field_add_one_of_isMDS_of_finrank_eq_two hmds hdim
    rw [hJ', ZMod.card p] at hbound
    omega
  by_cases hk2_eq : k = 2
  · subst hk2_eq; exact hmds_of_two v' hv'
  · have hp_odd : Odd p := (Fact.out (p := p.Prime)).odd_of_ne_two (by omega)
    by_cases hkhalf : 2 * k ≤ p + 1
    · exact card_le_prime_add_one_of_le_half hv' hJ' (by omega) hkhalf
    · have ⟨hmds, hdim⟩ := isMDS_generatedBy_of_isKArc hv' (by omega) (by omega)
      let G : Matrix (Fin k) J' (ZMod p) := Matrix.of fun r j ↦ v' j r
      change IsMDS G.generatedBy at hmds
      change Module.finrank (ZMod p) G.generatedBy = k at hdim
      have hne_top : G.generatedBy ≠ ⊤ := by
        intro h
        have htop : Module.finrank (ZMod p) G.generatedBy = Fintype.card J' := by
          rw [h, finrank_top, Module.finrank_fintype_fun_eq_card]
        omega
      have hdual_mds : IsMDS G.generatedBy.euclideanDual := hmds.euclideanDual hne_top
      have hdual_dim : Module.finrank (ZMod p) G.generatedBy.euclideanDual = p + 2 - k := by
        have hd := Submodule.finrank_add_finrank_euclideanDual G.generatedBy
        rw [hdim, hJ'] at hd; omega
      obtain ⟨w, hw⟩ := exists_isKArc_of_isMDS_of_finrank_eq hdual_mds hdual_dim
      by_cases hk'2 : p + 2 - k = 2
      · let L := LinearEquiv.funCongrLeft (ZMod p) (ZMod p) (finCongr hk'2.symm)
        refine hmds_of_two (fun j ↦ L (w j)) fun t ht ↦ ?_
        exact (hw t (by rw [ht, hk'2])).map' L.toLinearMap L.ker
      · obtain ⟨m, hm⟩ := hp_odd
        exact card_le_prime_add_one_of_le_half hw hJ' (by omega) (by omega)

/-- **Ball's prime-field MDS bound (linear code form)**: for any prime `p`, every MDS linear code
`C ≤ ι → ZMod p` of dimension `2 ≤ Module.finrank (ZMod p) C ≤ p` has block length
`Fintype.card ι ≤ p + 1`. -/
theorem card_le_prime_add_one_of_isMDS {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
    {C : LinearCode (ZMod p) ι} (hC : IsMDS C)
    (hk2 : 2 ≤ Module.finrank (ZMod p) C) (hkp : Module.finrank (ZMod p) C ≤ p) :
    Fintype.card ι ≤ p + 1 := by
  obtain ⟨v, hv⟩ := exists_isKArc_of_isMDS_of_finrank_eq hC rfl
  exact hv.card_le_prime_add_one hk2 hkp

end BallsBound

/-! ### Sharpness witnesses and boundary counterexamples -/

section SharpnessAndWitnesses

/-- Sharpness of `2 ≤ k` in Ball's bound: for every prime `p`, the repetition code of length
`p + 2` over `ZMod p` is MDS of dimension `1` and length `p + 2 > p + 1`. -/
theorem isMDS_repetitionCode_prime_add_two (p : ℕ) [Fact p.Prime] :
    IsMDS (repetitionCode (ZMod p) (Fin (p + 2))) ∧
      Module.finrank (ZMod p) (repetitionCode (ZMod p) (Fin (p + 2))) = 1 ∧
        p + 1 < Fintype.card (Fin (p + 2)) :=
  ⟨isMDS_repetitionCode, finrank_repetitionCode, by simp⟩

/-- Sharpness of `k ≤ p` in Ball's bound: for every prime `p`, the single-parity-check code of
length `p + 2` over `ZMod p` is MDS of dimension `p + 1` and length `p + 2 > p + 1`. -/
theorem isMDS_singleParityCheckCode_prime_add_two (p : ℕ) [Fact p.Prime] :
    IsMDS (singleParityCheckCode (ZMod p) (Fin (p + 2))) ∧
      Module.finrank (ZMod p) (singleParityCheckCode (ZMod p) (Fin (p + 2))) = p + 1 ∧
        p + 1 < Fintype.card (Fin (p + 2)) :=
  ⟨isMDS_singleParityCheckCode (by simp), by simp [finrank_singleParityCheckCode], by simp⟩

/-- Exact attainment of Ball's bound `n = p + 1` at `k = p`: for every prime `p`, the
single-parity-check code of length `p + 1` over `ZMod p` is MDS of dimension `p` and length
`p + 1`. -/
theorem isMDS_singleParityCheckCode_prime_add_one (p : ℕ) [Fact p.Prime] :
    IsMDS (singleParityCheckCode (ZMod p) (Fin (p + 1))) ∧
      Module.finrank (ZMod p) (singleParityCheckCode (ZMod p) (Fin (p + 1))) = p ∧
        Fintype.card (Fin (p + 1)) = p + 1 :=
  ⟨isMDS_singleParityCheckCode (by have := (Fact.out (p := p.Prime)).two_le; simp; omega),
    by simp [finrank_singleParityCheckCode], by simp⟩

/-- Joint non-vacuity witness on `Fin 3` over `ZMod 2`: `singleParityCheckCode (ZMod 2) (Fin 3)`
is MDS of dimension `2` and length `3`, attaining both Bush's bound and Ball's bound. -/
theorem isMDS_singleParityCheckCode_zmod_two_fin_three :
    IsMDS (singleParityCheckCode (ZMod 2) (Fin 3)) ∧
      Module.finrank (ZMod 2) (singleParityCheckCode (ZMod 2) (Fin 3)) = 2 ∧
        Fintype.card (Fin 3) = 3 :=
  ⟨isMDS_singleParityCheckCode (by simp), by simp [finrank_singleParityCheckCode], by simp⟩

/-- Counterexample showing `k ≤ p + 2` is necessary in `segre_lemma_of_tangents`: when `k = p + 3`
and `|J| = p + 2`, the zero map `v = 0` is vacuously a `k`-arc, `A = Finset.univ.erase 0` has
cardinality `k - 2 = p + 1`, and no homogeneous polynomial of degree `p` and nonzero constant `C`
satisfy the Segre tangents conclusion. -/
theorem not_segre_lemma_of_tangents_add_three (p : ℕ) [Fact p.Prime] :
    let J := Fin (p + 2)
    let k := p + 3
    let v : J → Fin k → ZMod p := 0
    let A : Finset J := Finset.univ.erase 0
    let a : Fin (k - 2) ↪ J :=
      ⟨fun i ↦ ⟨i.val + 1, by have := i.isLt; dsimp [k] at *; omega⟩,
        fun i j h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    IsKArc (ZMod p) k v ∧ Fintype.card J = p + 2 ∧ Finset.univ.map a = A ∧
      ¬ ∃ (Q : MvPolynomial (Fin 2) (ZMod p))
          (φ : (Fin k → ZMod p) →ₗ[ZMod p] (Fin 2 → ZMod p)) (Δ C : ZMod p),
          Q.IsHomogeneous (k - 3) ∧ Δ ≠ 0 ∧ C ≠ 0 ∧
          (∀ y z : Fin k → ZMod p, Matrix.det ![φ y, φ z] = Δ * augDet (v ∘ a) y z) ∧
          ∀ x ∈ Finset.univ \ A,
            MvPolynomial.eval (φ (v x)) Q *
              ∏ y ∈ (Finset.univ \ A).erase x, augDet (v ∘ a) (v y) (v x) = C := by
  intro J k v A a
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  refine ⟨?_, by simp [J], ?_, ?_⟩
  · intro s hs
    exfalso
    have hle : s.ncard ≤ Fintype.card J := by
      rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ (α := J)]
      exact Set.ncard_le_ncard (Set.subset_univ s)
    simp only [J, k, Fintype.card_fin] at hs hle
    omega
  · ext j
    simp only [Finset.mem_map, Finset.mem_univ, true_and, a, A, Finset.mem_erase, ne_eq]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨?_, trivial⟩
      intro h0
      have hv0 := congrArg Fin.val h0
      change i.val + 1 = 0 at hv0
      omega
    · rintro ⟨hj0, -⟩
      have hj_pos : 0 < j.val := Nat.pos_of_ne_zero (fun h ↦ hj0 (Fin.ext h))
      refine ⟨⟨j.val - 1, by have := j.isLt; dsimp [J, k] at *; omega⟩, Fin.ext ?_⟩
      change (j.val - 1) + 1 = j.val; omega
  · rintro ⟨Q, φ, Δ, C, hQ, -, hC, -, hfor⟩
    have h0mem : (0 : J) ∈ Finset.univ \ A := by simp [A]
    have h0eq := hfor 0 h0mem
    have hφ0 : φ (v 0) = 0 := by simp [v]
    have hQ0 : MvPolynomial.eval (0 : Fin 2 → ZMod p) Q = 0 := by
      rw [Q.as_sum, map_sum]
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      have hdeg := hQ (MvPolynomial.mem_support_iff.mp hd)
      have hd_ne : d ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hdeg; dsimp [k] at hdeg; omega
      obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hd_ne
      rw [MvPolynomial.eval_monomial]
      have hprod0 : (d.prod fun n e ↦ (0 : Fin 2 → ZMod p) n ^ e) = 0 :=
        Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hj) (by simp [zero_pow hj])
      rw [hprod0, mul_zero]
    rw [hφ0, hQ0, zero_mul] at h0eq
    exact hC h0eq.symm

end SharpnessAndWitnesses

end InformationTheory.Coding
