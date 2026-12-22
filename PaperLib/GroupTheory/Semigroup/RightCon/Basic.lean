/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.MonoidAction.Coherent
public import PaperLib.GroupTheory.Semigroup.BiIdeal

import Mathlib.Data.Finset.Lattice.Fold

/-!
# Right Congruences, One-Sided Ideal Finite Generation, and Weak Monoid Coherency

Reusable semigroup and monoid-act foundations built directly on top of Mathlib's `SMulCon`,
`PaperLib.Algebra.MonoidAction.Coherent`, and `PaperLib.GroupTheory.Semigroup.BiIdeal`:

1. **Ascending chains of scalar congruences (`SMulCon`)**: membership in monotone countable
   suprema (`SMulCon.mem_iSup_of_monotone`) and the ascending-chain obstruction to
   finite generation (`SMulCon.not_fg_iSup_of_strictMono`).
2. **Right congruences (`Semigroup.RightCon`) as `SMulCon Sᵐᵒᵖ S`**: direct
   magma/monoid constructor (`Semigroup.RightCon.ofMulRight`), set-generated right
   congruences (`Semigroup.rightConGen`), the $Y$-sequence criterion for monoids
   (`Semigroup.mem_rightConGen_iff_ySeq`, `Semigroup.ySeq_iff_exists_isYSeqList`;
   Kilp–Knauer–Mikhalev 2000, Lemma 1.4.37), transport across multiplicative equivalences
   (`Semigroup.RightCon.mapEquiv`), and semigroup right annihilator congruences
   (`Semigroup.rightAnnCong`, bridged to `MulAction.rightAnnihilatorCon` on monoids via
   `Semigroup.rightAnnCong_eq_rightAnnihilatorCon`).
3. **Finite generation of bundled one-sided semigroup ideals**: empty ideal, binary intersection,
   and finite generation (`Semigroup.RightIdeal.IsFG`,
   `Semigroup.LeftIdeal.IsFG`) defined via `RightIdeal.span` / `LeftIdeal.span` (valid
   for arbitrary non-unital semigroups as well as monoids), monoid characterizations, and the
   `SubMulAction` bridge (`Semigroup.RightIdeal.isFG_iff_toSubMulAction_fg`).
4. **Weak right and weak left coherency (`Monoid.IsWeaklyRightCoherent`,
   `Monoid.IsWeaklyLeftCoherent`)**: Gould's weak coherency conditions (Gould 1992,
   Corollary 3.4), equivalence with the `SubMulAction` / `MulAction.rightAnnihilatorCon`
   formulation, implication from `Monoid.IsRightCoherent` / `Monoid.IsLeftCoherent`, left-ideal
   characterization, `MulEquiv` invariance, finite monoid weak coherency, and a nontrivial
   witness.

## Main definitions

* `Semigroup.RightCon`, `Semigroup.RightCon.ofMulRight`,
  `Semigroup.rightConGen`, `Semigroup.YSeqStep`, `Semigroup.YSeq`,
  `Semigroup.IsYSeqList`, `Semigroup.RightCon.mapEquiv`,
  `Semigroup.rightAnnCong`.
* `Semigroup.RightIdeal.empty`, `Semigroup.RightIdeal.inter`,
  `Semigroup.RightIdeal.IsFG`, `Semigroup.RightIdeal.toSubMulAction`.
* `Semigroup.LeftIdeal.empty`, `Semigroup.LeftIdeal.inter`,
  `Semigroup.LeftIdeal.IsFG`.
* `Monoid.IsWeaklyRightCoherent`, `Monoid.IsWeaklyLeftCoherent`.

## Main results

* `SMulCon.mem_iSup_of_monotone`, `SMulCon.not_fg_iSup_of_strictMono`.
* `Semigroup.RightCon.fg_iff_exists_finset_rightConGen`,
  `Semigroup.mem_rightConGen_iff_ySeq`,
  `Semigroup.ySeq_iff_exists_isYSeqList`,
  `Semigroup.RightCon.mapEquiv_rightConGen`,
  `Semigroup.RightCon.fg_mapEquiv_iff`,
  `Semigroup.rightAnnCong_eq_rightAnnihilatorCon`.
* `Semigroup.RightIdeal.isFG_empty`, `Semigroup.RightIdeal.isFG_principal`,
  `Semigroup.RightIdeal.isFG_of_empty_or_principal`,
  `Semigroup.RightIdeal.isFG_monoid_iff`,
  `Semigroup.RightIdeal.isFG_iff_toSubMulAction_fg`.
* `Semigroup.LeftIdeal.isFG_empty`, `Semigroup.LeftIdeal.isFG_principal`,
  `Semigroup.LeftIdeal.isFG_of_empty_or_principal`,
  `Semigroup.LeftIdeal.isFG_monoid_iff`.
* `Monoid.isWeaklyRightCoherent_iff_subMulAction`,
  `Monoid.IsRightCoherent.isWeaklyRightCoherent`,
  `Monoid.IsLeftCoherent.isWeaklyLeftCoherent`,
  `Monoid.isWeaklyLeftCoherent_iff_left`,
  `MulEquiv.isWeaklyRightCoherent_iff`,
  `MulEquiv.isWeaklyLeftCoherent_iff`,
  `Monoid.isWeaklyRightCoherent_of_finite`,
  `Monoid.exists_nontrivial_isWeaklyRightCoherent`.

## References

* M. Kilp, U. Knauer, and A. V. Mikhalev, *Monoids, Acts and Categories*, de Gruyter Expositions
  in Mathematics, vol. 29, Walter de Gruyter, Berlin, 2000, Lemma 1.4.37.
* V. Gould, "Coherent monoids", *J. Aust. Math. Soc. Ser. A* **53** (1992), 166–182,
  Corollary 3.4.
* Matthew Brookes, Victoria Gould, Nik Ruskuc, *Coherency properties for monoids of
  transformations and partitions*, arXiv:2312.13665 (2023) (source licensed under CC BY 4.0).

## Tags

right congruence, semigroup ideal, finite generation, Y-sequence, weakly coherent monoid
-/

public section

/-! ### 1. Ascending Chains of Scalar Congruences -/

section AscendingChain

variable {S M : Type*} [SMul S M]

/-- Membership in the supremum of a monotone sequence of scalar congruences. -/
theorem SMulCon.mem_iSup_of_monotone {σ : ℕ → SMulCon S M} (hmono : Monotone σ) {a b : M} :
    (⨆ n, σ n) a b ↔ ∃ n : ℕ, σ n a b := by
  constructor
  · intro h
    let τ : SMulCon S M :=
      { r := fun x y ↦ ∃ n : ℕ, σ n x y
        iseqv :=
          { refl := fun x ↦ ⟨0, (σ 0).refl x⟩
            symm := fun ⟨n, hn⟩ ↦ ⟨n, (σ n).symm hn⟩
            trans := fun ⟨n, hn⟩ ⟨m, hm⟩ ↦ ⟨max n m,
              (σ (max n m)).trans (hmono (le_max_left n m) hn) (hmono (le_max_right n m) hm)⟩ }
        smul := fun s _ _ ⟨n, hn⟩ ↦ ⟨n, (σ n).smul s hn⟩ }
    have hle : (⨆ n, σ n) ≤ τ := iSup_le fun n _ _ hxy ↦ ⟨n, hxy⟩
    exact hle h
  · rintro ⟨n, hn⟩
    exact (le_iSup σ n) hn

/-- The supremum of a strictly increasing sequence of scalar congruences is not finitely
generated. -/
theorem SMulCon.not_fg_iSup_of_strictMono {σ : ℕ → SMulCon S M} (hstrict : StrictMono σ) :
    ¬ (⨆ n, σ n).FG := by
  classical
  intro hfg
  obtain ⟨Y, hY⟩ := SMulCon.fg_iff_finset.mp hfg
  have hY_mem : ∀ p : M × M, p ∈ Y → ∃ n : ℕ, σ n p.1 p.2 := fun p hp ↦
    (SMulCon.mem_iSup_of_monotone hstrict.monotone).mp
      (hY ▸ SMulCon.rel_smulConGen_of (r := fun x y ↦ (x, y) ∈ Y) hp)
  let N : ℕ := Y.sup fun p ↦ if hp : p ∈ Y then Classical.choose (hY_mem p hp) else 0
  have hle : (⨆ n, σ n) ≤ σ N := by
    rw [hY, SMulCon.smulConGen_le]
    intro x y hxy
    have hchoose := Classical.choose_spec (hY_mem (x, y) hxy)
    have hleN : Classical.choose (hY_mem (x, y) hxy) ≤ N := by
      have hsub :=
        Finset.le_sup (f := fun q ↦ if hq : q ∈ Y then Classical.choose (hY_mem q hq) else 0) hxy
      simpa only [hxy, ↓reduceDIte] using hsub
    exact hstrict.monotone hleN hchoose
  exact not_le_of_gt (hstrict (Nat.lt_succ_self N)) ((le_iSup σ (N + 1)).trans hle)

end AscendingChain

/-! ### 2. Right Congruences, $Y$-Sequences, Transport, and Right Annihilators -/

/-- A right congruence on a multiplicative type `S`, identified canonically with `SMulCon Sᵐᵒᵖ S`
via right multiplication `MulOpposite.op c • a = a * c`. -/
abbrev Semigroup.RightCon (S : Type*) [Mul S] : Type _ := SMulCon Sᵐᵒᵖ S

section RightConBasic

variable {S : Type*} [Mul S]

/-- Constructs a right congruence `Semigroup.RightCon S` directly from an equivalence relation
compatible with right multiplication. -/
@[expose] def Semigroup.RightCon.ofMulRight (r : S → S → Prop) (iseqv : Equivalence r)
    (mul_right : ∀ {a b : S}, r a b → ∀ c : S, r (a * c) (b * c)) :
    Semigroup.RightCon S where
  r := r
  iseqv := iseqv
  smul c _ _ h := mul_right h c.unop

/-- Membership in `Semigroup.RightCon.ofMulRight` reduces to the underlying relation `r`. -/
@[simp, grind =] theorem Semigroup.RightCon.ofMulRight_rel (r : S → S → Prop)
    (iseqv : Equivalence r) (mul_right : ∀ {a b : S}, r a b → ∀ c : S, r (a * c) (b * c))
    (a b : S) :
    Semigroup.RightCon.ofMulRight r iseqv mul_right a b ↔ r a b := Iff.rfl

/-- Right compatibility of a right congruence `ρ : Semigroup.RightCon S`. -/
theorem Semigroup.RightCon.mul_right (ρ : Semigroup.RightCon S) {a b : S} (h : ρ a b) (c : S) :
    ρ (a * c) (b * c) :=
  ρ.smul (MulOpposite.op c) h

end RightConBasic

/-- The right congruence generated by a subset `Y ⊆ S × S`. -/
@[expose] def Semigroup.rightConGen {S : Type*} [Mul S] (Y : Set (S × S)) :
    Semigroup.RightCon S :=
  SMulCon.smulConGen fun x y ↦ (x, y) ∈ Y

/-- Definitional unfolding of `Semigroup.rightConGen`. -/
lemma Semigroup.rightConGen_def {S : Type*} [Mul S] (Y : Set (S × S)) :
    Semigroup.rightConGen Y = SMulCon.smulConGen (S := Sᵐᵒᵖ) (fun x y ↦ (x, y) ∈ Y) := rfl

/-- Characterization of `SMulCon.FG` for `Semigroup.RightCon S` using `Semigroup.rightConGen`. -/
theorem Semigroup.RightCon.fg_iff_exists_finset_rightConGen {S : Type*} [Mul S]
    {ρ : Semigroup.RightCon S} :
    ρ.FG ↔ ∃ Y : Finset (S × S), ρ = Semigroup.rightConGen (Y : Set (S × S)) := by
  simpa only [Semigroup.rightConGen_def, Finset.mem_coe] using (SMulCon.fg_iff_finset (c := ρ))

/-- Every pair in `Y` is related by `Semigroup.rightConGen Y`. -/
theorem Semigroup.rightConGen_of_mem {S : Type*} [Mul S] {Y : Set (S × S)} {a b : S}
    (h : (a, b) ∈ Y) : Semigroup.rightConGen Y a b :=
  SMulCon.rel_smulConGen_of h

/-- Galois bound: `Semigroup.rightConGen Y ≤ ρ` iff every pair in `Y` is related by `ρ`. -/
theorem Semigroup.rightConGen_le_iff {S : Type*} [Mul S] {Y : Set (S × S)}
    {ρ : Semigroup.RightCon S} :
    Semigroup.rightConGen Y ≤ ρ ↔ ∀ p ∈ Y, ρ p.1 p.2 := by
  rw [Semigroup.rightConGen_def, SMulCon.smulConGen_le]
  exact ⟨fun h p hp ↦ h p.1 p.2 hp, fun h x y hxy ↦ h (x, y) hxy⟩

/-- Monotonicity of `Semigroup.rightConGen`. -/
@[gcongr] theorem Semigroup.rightConGen_mono {S : Type*} [Mul S] {Y₁ Y₂ : Set (S × S)}
    (h : Y₁ ⊆ Y₂) : Semigroup.rightConGen Y₁ ≤ Semigroup.rightConGen Y₂ :=
  Semigroup.rightConGen_le_iff.mpr fun _ hp ↦ Semigroup.rightConGen_of_mem (h hp)

/-- One elementary $Y$-transition `x = c * t` and `y = d * t` with `(c, d) ∈ Y ∪ Y⁻¹` and
right multiplier `t : S` (which characterizes `Semigroup.rightConGen` on monoids). -/
@[expose] def Semigroup.YSeqStep {S : Type*} [Mul S] (Y : Set (S × S)) (x y : S) : Prop :=
  ∃ c d t : S, ((c, d) ∈ Y ∨ (d, c) ∈ Y) ∧ x = c * t ∧ y = d * t

/-- Definitional unfolding of `Semigroup.YSeqStep`. -/
lemma Semigroup.ySeqStep_def {S : Type*} [Mul S] (Y : Set (S × S)) (x y : S) :
    Semigroup.YSeqStep Y x y =
      ∃ c d t : S, ((c, d) ∈ Y ∨ (d, c) ∈ Y) ∧ x = c * t ∧ y = d * t := rfl

/-- Reflexive-transitive closure of `Semigroup.YSeqStep Y`. -/
@[expose] def Semigroup.YSeq {S : Type*} [Mul S] (Y : Set (S × S)) : S → S → Prop :=
  Relation.ReflTransGen (Semigroup.YSeqStep Y)

/-- Definitional unfolding of `Semigroup.YSeq`. -/
lemma Semigroup.ySeq_def {S : Type*} [Mul S] (Y : Set (S × S)) :
    Semigroup.YSeq Y = Relation.ReflTransGen (Semigroup.YSeqStep Y) := rfl

/-- Explicit list-indexed `Y`-sequence of length `steps.length` from `a` to `b`. -/
@[expose] def Semigroup.IsYSeqList {S : Type*} [Mul S] (Y : Set (S × S)) :
    S → S → List (S × S × S) → Prop
  | a, b, [] => a = b
  | a, b, (c, d, t) :: rest =>
      ((c, d) ∈ Y ∨ (d, c) ∈ Y) ∧ a = c * t ∧ Semigroup.IsYSeqList Y (d * t) b rest

section YSeqCriterion

variable {S : Type*} [_root_.Monoid S]

/-- `Semigroup.YSeqStep` is symmetric. -/
lemma Semigroup.YSeqStep.symm {Y : Set (S × S)} {x y : S} (h : Semigroup.YSeqStep Y x y) :
    Semigroup.YSeqStep Y y x :=
  let ⟨c, d, t, hcd, hx, hy⟩ := h
  ⟨d, c, t, hcd.symm, hy, hx⟩

/-- `Semigroup.YSeqStep` is right-compatible in a monoid. -/
lemma Semigroup.YSeqStep.mul_right {Y : Set (S × S)} {x y : S} (h : Semigroup.YSeqStep Y x y)
    (s : S) : Semigroup.YSeqStep Y (x * s) (y * s) :=
  let ⟨c, d, t, hcd, hx, hy⟩ := h
  ⟨c, d, t * s, hcd, by rw [hx, mul_assoc], by rw [hy, mul_assoc]⟩

/-- Symmetry of `Semigroup.YSeq Y`. -/
theorem Semigroup.YSeq.symm {Y : Set (S × S)} {x y : S} (h : Semigroup.YSeq Y x y) :
    Semigroup.YSeq Y y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head hstep.symm ih

/-- Right compatibility of `Semigroup.YSeq Y`. -/
theorem Semigroup.YSeq.mul_right {Y : Set (S × S)} {x y : S} (h : Semigroup.YSeq Y x y)
    (s : S) : Semigroup.YSeq Y (x * s) (y * s) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (hstep.mul_right s)

/-- The $Y$-sequence criterion on a monoid `S` (Kilp–Knauer–Mikhalev 2000, Lemma 1.4.37):
`(a, b) ∈ Semigroup.rightConGen Y` iff `Semigroup.YSeq Y a b`. -/
theorem Semigroup.mem_rightConGen_iff_ySeq {Y : Set (S × S)} {a b : S} :
    Semigroup.rightConGen Y a b ↔ Semigroup.YSeq Y a b := by
  constructor
  · intro h
    let ρ : Semigroup.RightCon S :=
      Semigroup.RightCon.ofMulRight (Semigroup.YSeq Y)
        ⟨fun _ ↦ Relation.ReflTransGen.refl, fun hxy ↦ Semigroup.YSeq.symm hxy,
          fun hxy hyz ↦ hxy.trans hyz⟩
        fun hxy s ↦ Semigroup.YSeq.mul_right hxy s
    have hle : Semigroup.rightConGen Y ≤ ρ := Semigroup.rightConGen_le_iff.mpr fun p hp ↦
      Relation.ReflTransGen.single
        ⟨p.1, p.2, 1, Or.inl hp, (mul_one p.1).symm, (mul_one p.2).symm⟩
    exact hle h
  · intro h
    induction h with
    | refl => exact (Semigroup.rightConGen Y).refl _
    | tail _ hstep ih =>
      rcases hstep with ⟨c, d, t, hcd, hx, hy⟩
      have hcd' : Semigroup.rightConGen Y c d := hcd.elim Semigroup.rightConGen_of_mem
        (fun h' ↦ (Semigroup.rightConGen Y).symm (Semigroup.rightConGen_of_mem h'))
      refine (Semigroup.rightConGen Y).trans ih ?_
      rw [hx, hy]
      exact Semigroup.RightCon.mul_right (Semigroup.rightConGen Y) hcd' t

/-- Equivalence between `Semigroup.YSeq Y a b` and the existence of an explicit
`Semigroup.IsYSeqList`. -/
theorem Semigroup.ySeq_iff_exists_isYSeqList {Y : Set (S × S)} {a b : S} :
    Semigroup.YSeq Y a b ↔ ∃ steps : List (S × S × S), Semigroup.IsYSeqList Y a b steps := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨[], rfl⟩
    | head hstep _ ih =>
      rcases hstep with ⟨c, d, t, hcd, ha, rfl⟩
      rcases ih with ⟨steps, hsteps⟩
      exact ⟨(c, d, t) :: steps, hcd, ha, hsteps⟩
  · rintro ⟨steps, hsteps⟩
    induction steps generalizing a with
    | nil => exact hsteps ▸ Relation.ReflTransGen.refl
    | cons s rest ih =>
      rcases s with ⟨c, d, t⟩
      rcases hsteps with ⟨hcd, ha, hrest⟩
      exact Relation.ReflTransGen.head ⟨c, d, t, hcd, ha, rfl⟩ (ih hrest)

end YSeqCriterion

section MapEquiv

private def rightConPush {S T : Type*} [Mul S] [Mul T] (e : S ≃* T)
    (ρ : Semigroup.RightCon S) : Semigroup.RightCon T :=
  Semigroup.RightCon.ofMulRight (fun x y ↦ ρ (e.symm x) (e.symm y))
    ⟨fun x ↦ ρ.refl (e.symm x), fun h ↦ ρ.symm h, fun h₁ h₂ ↦ ρ.trans h₁ h₂⟩
    fun {a b} h c ↦ by
      rw [map_mul e.symm, map_mul e.symm]
      exact Semigroup.RightCon.mul_right ρ h (e.symm c)

/-- Order isomorphism `Semigroup.RightCon S ≃o Semigroup.RightCon T` induced by a multiplicative
equivalence `e : S ≃* T`. -/
def Semigroup.RightCon.mapEquiv {S T : Type*} [Mul S] [Mul T] (e : S ≃* T) :
    Semigroup.RightCon S ≃o Semigroup.RightCon T where
  toFun := rightConPush e
  invFun := rightConPush e.symm
  left_inv ρ := SMulCon.ext fun a b ↦ by
    change ρ (e.symm (e a)) (e.symm (e b)) ↔ ρ a b
    simp
  right_inv σ := SMulCon.ext fun x y ↦ by
    change σ (e (e.symm x)) (e (e.symm y)) ↔ σ x y
    simp
  map_rel_iff' {ρ σ} :=
    ⟨fun h a b hab ↦ by
       have h' : σ (e.symm (e a)) (e.symm (e b)) :=
         h (show ρ (e.symm (e a)) (e.symm (e b)) by
           rwa [e.symm_apply_apply, e.symm_apply_apply])
       rwa [e.symm_apply_apply, e.symm_apply_apply] at h',
     fun h _ _ hab ↦ h hab⟩

/-- Characterization of the relation induced by `Semigroup.RightCon.mapEquiv`. -/
@[simp, grind =] theorem Semigroup.RightCon.mapEquiv_apply {S T : Type*} [Mul S] [Mul T]
    (e : S ≃* T) (ρ : Semigroup.RightCon S) (x y : T) :
    Semigroup.RightCon.mapEquiv e ρ x y ↔ ρ (e.symm x) (e.symm y) := Iff.rfl

/-- Characterization of the relation induced by `(Semigroup.RightCon.mapEquiv e).symm`. -/
@[simp, grind =] theorem Semigroup.RightCon.mapEquiv_symm_apply {S T : Type*} [Mul S] [Mul T]
    (e : S ≃* T) (σ : Semigroup.RightCon T) (a b : S) :
    (Semigroup.RightCon.mapEquiv e).symm σ a b ↔ σ (e a) (e b) := Iff.rfl

/-- `Semigroup.RightCon.mapEquiv e` sends `Semigroup.rightConGen Y` to the right congruence
generated by the image of `Y` under `e × e`. -/
theorem Semigroup.RightCon.mapEquiv_rightConGen {S T : Type*} [Mul S] [Mul T] (e : S ≃* T)
    (Y : Set (S × S)) :
    Semigroup.RightCon.mapEquiv e (Semigroup.rightConGen Y) =
      Semigroup.rightConGen ((fun p : S × S ↦ (e p.1, e p.2)) '' Y) := by
  apply le_antisymm
  · have hle : Semigroup.rightConGen Y ≤
        (Semigroup.RightCon.mapEquiv e).symm
          (Semigroup.rightConGen ((fun p : S × S ↦ (e p.1, e p.2)) '' Y)) :=
      Semigroup.rightConGen_le_iff.mpr fun p hp ↦ Semigroup.rightConGen_of_mem ⟨p, hp, rfl⟩
    exact (Semigroup.RightCon.mapEquiv e).le_symm_apply.mp hle
  · refine Semigroup.rightConGen_le_iff.mpr ?_
    rintro _ ⟨p, hp, rfl⟩
    simp only [Semigroup.RightCon.mapEquiv_apply, MulEquiv.symm_apply_apply]
    exact Semigroup.rightConGen_of_mem hp

private theorem rightCon_fg_mapEquiv_aux {S T : Type*} [Mul S] [Mul T] (e : S ≃* T)
    {ρ : Semigroup.RightCon S} (h : ρ.FG) : (Semigroup.RightCon.mapEquiv e ρ).FG := by
  rw [Semigroup.RightCon.fg_iff_exists_finset_rightConGen] at h ⊢
  rcases h with ⟨Y, rfl⟩
  refine ⟨Y.map ⟨fun p : S × S ↦ (e p.1, e p.2), fun p q h ↦
    Prod.ext (e.injective (Prod.mk.inj h).1) (e.injective (Prod.mk.inj h).2)⟩, ?_⟩
  rw [Semigroup.RightCon.mapEquiv_rightConGen, Finset.coe_map]
  rfl

/-- Transport along a multiplicative equivalence preserves and reflects `SMulCon.FG`. -/
@[simp, grind =] theorem Semigroup.RightCon.fg_mapEquiv_iff {S T : Type*} [Mul S] [Mul T]
    (e : S ≃* T) {ρ : Semigroup.RightCon S} :
    (Semigroup.RightCon.mapEquiv e ρ).FG ↔ ρ.FG :=
  ⟨fun h ↦ by
     have h' := rightCon_fg_mapEquiv_aux e.symm h
     have heq : Semigroup.RightCon.mapEquiv e.symm (Semigroup.RightCon.mapEquiv e ρ) = ρ :=
       SMulCon.ext fun a b ↦ by simp
     rwa [heq] at h',
   rightCon_fg_mapEquiv_aux e⟩

end MapEquiv

section RightAnnCong

/-- The right annihilator congruence `r(a ρ) = {(u, v) | (a * u) ρ (a * v)}` on a semigroup `S`. -/
@[expose] def Semigroup.rightAnnCong {S : Type*} [_root_.Semigroup S] (a : S)
    (ρ : Semigroup.RightCon S) : Semigroup.RightCon S :=
  Semigroup.RightCon.ofMulRight (fun u v ↦ ρ (a * u) (a * v))
    ⟨fun u ↦ ρ.refl (a * u), fun h ↦ ρ.symm h, fun h₁ h₂ ↦ ρ.trans h₁ h₂⟩
    fun {_ _} h c ↦ by
      rw [← mul_assoc, ← mul_assoc]
      exact Semigroup.RightCon.mul_right ρ h c

/-- Definitional unfolding of `Semigroup.rightAnnCong`. -/
lemma Semigroup.rightAnnCong_def {S : Type*} [_root_.Semigroup S] (a : S)
    (ρ : Semigroup.RightCon S) :
    Semigroup.rightAnnCong a ρ =
      Semigroup.RightCon.ofMulRight (fun u v ↦ ρ (a * u) (a * v))
        ⟨fun u ↦ ρ.refl (a * u), fun h ↦ ρ.symm h, fun h₁ h₂ ↦ ρ.trans h₁ h₂⟩
        fun {_ _} h c ↦ by
          rw [← mul_assoc, ← mul_assoc]
          exact Semigroup.RightCon.mul_right ρ h c := rfl

/-- Membership in `Semigroup.rightAnnCong a ρ` relates `u` and `v` iff `ρ (a * u) (a * v)`. -/
@[simp, grind =] theorem Semigroup.rightAnnCong_rel_iff {S : Type*} [_root_.Semigroup S] (a : S)
    (ρ : Semigroup.RightCon S) (u v : S) :
    Semigroup.rightAnnCong a ρ u v ↔ ρ (a * u) (a * v) := Iff.rfl

/-- Right annihilator with respect to `⊥` relates `u` and `v` iff `a * u = a * v`. -/
theorem Semigroup.rightAnnCong_bot_rel_iff {S : Type*} [_root_.Semigroup S] (a u v : S) :
    Semigroup.rightAnnCong a ⊥ u v ↔ a * u = a * v := Iff.rfl

/-- On a monoid `S`, `Semigroup.rightAnnCong a ρ` coincides identically with
`MulAction.rightAnnihilatorCon S (ρ.mk' a)`. -/
theorem Semigroup.rightAnnCong_eq_rightAnnihilatorCon {S : Type*} [_root_.Monoid S] (a : S)
    (ρ : Semigroup.RightCon S) :
    Semigroup.rightAnnCong a ρ = MulAction.rightAnnihilatorCon S (ρ.mk' a) := by
  ext u v
  rw [Semigroup.rightAnnCong_rel_iff, MulAction.rightAnnihilatorCon_mk'_rel]
  rfl

end RightAnnCong

/-! ### 3. Finite Generation of Bundled One-Sided Ideals -/

section RightIdealFG

open _root_.Semigroup (RightIdeal greenRLE_monoid_iff)

section SemigroupFG

variable {S : Type*} [_root_.Semigroup S]

/-- The empty right ideal of a semigroup. -/
@[expose] def Semigroup.RightIdeal.empty : RightIdeal S :=
  RightIdeal.ofSet ∅ fun _ _ h ↦ False.elim h

/-- No element belongs to the empty right ideal. -/
@[simp] theorem Semigroup.RightIdeal.notMem_empty (x : S) :
    x ∉ (Semigroup.RightIdeal.empty : RightIdeal S) := id

/-- Intersection of two bundled right ideals. -/
@[expose] def Semigroup.RightIdeal.inter (I J : RightIdeal S) : RightIdeal S :=
  RightIdeal.ofSet ((I : Set S) ∩ (J : Set S))
    fun _ s hx ↦ ⟨I.mul_right_mem hx.1 s, J.mul_right_mem hx.2 s⟩

/-- Membership in the intersection of two right ideals. -/
@[simp, grind =] theorem Semigroup.RightIdeal.mem_inter_iff {I J : RightIdeal S} {x : S} :
    x ∈ Semigroup.RightIdeal.inter I J ↔ x ∈ I ∧ x ∈ J := Iff.rfl

/-- A right ideal `I` of a semigroup `S` is finitely generated if `I = RightIdeal.span F` for some
finite subset `F : Finset S` (valid for arbitrary non-unital semigroups as well as monoids). -/
@[expose] def Semigroup.RightIdeal.IsFG (I : RightIdeal S) : Prop :=
  ∃ F : Finset S, RightIdeal.span (F : Set S) = I

/-- Definitional unfolding of `Semigroup.RightIdeal.IsFG`. -/
lemma Semigroup.RightIdeal.isFG_def {I : RightIdeal S} :
    Semigroup.RightIdeal.IsFG I ↔ ∃ F : Finset S, RightIdeal.span (F : Set S) = I := Iff.rfl

/-- The empty right ideal is finitely generated. -/
theorem Semigroup.RightIdeal.isFG_empty :
    Semigroup.RightIdeal.IsFG (Semigroup.RightIdeal.empty : RightIdeal S) :=
  ⟨∅, RightIdeal.ext fun x ↦ by
    simp only [Finset.coe_empty, RightIdeal.mem_span_iff, Set.mem_empty_iff_false, false_and,
      exists_false, Semigroup.RightIdeal.notMem_empty]⟩

/-- Every principal right ideal `a S¹` of a semigroup is finitely generated. -/
theorem Semigroup.RightIdeal.isFG_principal (a : S) :
    Semigroup.RightIdeal.IsFG (RightIdeal.principal a) :=
  ⟨{a}, by rw [Finset.coe_singleton, RightIdeal.span_singleton]⟩

/-- If a right ideal `I` of a semigroup is empty or principal, then `I` is finitely generated. -/
theorem Semigroup.RightIdeal.isFG_of_empty_or_principal {I : RightIdeal S}
    (h : (∀ x, x ∉ I) ∨ ∃ e : S, I = RightIdeal.principal e) :
    Semigroup.RightIdeal.IsFG I := by
  rcases h with hemp | ⟨e, rfl⟩
  · have hI : I = Semigroup.RightIdeal.empty :=
      RightIdeal.ext fun x ↦ ⟨fun hx ↦ False.elim (hemp x hx), False.elim⟩
    exact hI ▸ Semigroup.RightIdeal.isFG_empty
  · exact Semigroup.RightIdeal.isFG_principal e

end SemigroupFG

section MonoidFG

variable {S : Type*} [_root_.Monoid S]

/-- In a monoid `S`, membership in `RightIdeal.principal a` holds iff `x = a * s` for some `s`. -/
theorem Semigroup.RightIdeal.mem_principal_monoid_iff {a x : S} :
    x ∈ RightIdeal.principal a ↔ ∃ s : S, a * s = x :=
  RightIdeal.mem_principal_iff.trans greenRLE_monoid_iff

/-- In a monoid `S`, `Semigroup.RightIdeal.IsFG` coincides with existence of a finite
subset `F ⊆ I` such that `I = F * S`. -/
theorem Semigroup.RightIdeal.isFG_monoid_iff {I : RightIdeal S} :
    Semigroup.RightIdeal.IsFG I ↔
      ∃ F : Finset S, (∀ x ∈ F, x ∈ I) ∧ ∀ y ∈ I, ∃ x ∈ F, ∃ s : S, x * s = y := by
  constructor
  · rintro ⟨F, rfl⟩
    refine ⟨F, fun x hx ↦ RightIdeal.subset_span (F : Set S) hx, fun y hy ↦ ?_⟩
    obtain ⟨x, hxF, hR⟩ := RightIdeal.mem_span_iff.mp hy
    obtain ⟨s, hs⟩ := greenRLE_monoid_iff.mp hR
    exact ⟨x, hxF, s, hs⟩
  · rintro ⟨F, hF_mem, hF_gen⟩
    refine ⟨F, RightIdeal.ext fun y ↦ ?_⟩
    rw [RightIdeal.mem_span_iff]
    constructor
    · rintro ⟨x, hxF, hR⟩
      obtain ⟨s, rfl⟩ := greenRLE_monoid_iff.mp hR
      exact I.mul_right_mem (hF_mem x hxF) s
    · intro hy
      obtain ⟨x, hxF, s, hs⟩ := hF_gen y hy
      exact ⟨x, hxF, greenRLE_monoid_iff.mpr ⟨s, hs⟩⟩

/-- Views a bundled right ideal `I : RightIdeal S` of a monoid `S` as a right `S`-subact
`SubMulAction Sᵐᵒᵖ S`. -/
@[expose] def Semigroup.RightIdeal.toSubMulAction (I : RightIdeal S) : SubMulAction Sᵐᵒᵖ S where
  carrier := (I : Set S)
  smul_mem' s _ hx := I.mul_right_mem hx s.unop

/-- Membership in `Semigroup.RightIdeal.toSubMulAction I` coincides with membership in `I`. -/
@[simp, grind =] theorem Semigroup.RightIdeal.mem_toSubMulAction {I : RightIdeal S} {x : S} :
    x ∈ Semigroup.RightIdeal.toSubMulAction I ↔ x ∈ I := Iff.rfl

/-- `toSubMulAction` sends `RightIdeal.principal a` to `SubMulAction.closure Sᵐᵒᵖ {a}`. -/
theorem Semigroup.RightIdeal.toSubMulAction_principal (a : S) :
    Semigroup.RightIdeal.toSubMulAction (RightIdeal.principal a) =
      SubMulAction.closure Sᵐᵒᵖ ({a} : Set S) := by
  ext x
  rw [Semigroup.RightIdeal.mem_toSubMulAction, Semigroup.RightIdeal.mem_principal_monoid_iff,
    SubMulAction.mem_closure_singleton_iff]
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨MulOpposite.op s, hs⟩, fun ⟨s, hs⟩ ↦ ⟨s.unop, hs⟩⟩

/-- `toSubMulAction` preserves binary intersections. -/
theorem Semigroup.RightIdeal.toSubMulAction_inter (I J : RightIdeal S) :
    Semigroup.RightIdeal.toSubMulAction (Semigroup.RightIdeal.inter I J) =
      Semigroup.RightIdeal.toSubMulAction I ⊓ Semigroup.RightIdeal.toSubMulAction J := rfl

/-- On a monoid `S`, `Semigroup.RightIdeal.IsFG I` is equivalent to
`(Semigroup.RightIdeal.toSubMulAction I).FG`. -/
theorem Semigroup.RightIdeal.isFG_iff_toSubMulAction_fg (I : RightIdeal S) :
    Semigroup.RightIdeal.IsFG I ↔ (Semigroup.RightIdeal.toSubMulAction I).FG := by
  rw [Semigroup.RightIdeal.isFG_monoid_iff, SubMulAction.fg_def]
  constructor
  · rintro ⟨F, hF_mem, hF_gen⟩
    refine ⟨(F : Set S), F.finite_toSet, ?_⟩
    ext y
    rw [Semigroup.RightIdeal.mem_toSubMulAction, SubMulAction.mem_closure_iff]
    constructor
    · intro hy
      obtain ⟨x, hxF, s, hs⟩ := hF_gen y hy
      exact ⟨x, hxF, MulOpposite.op s, hs⟩
    · rintro ⟨x, hxF, s, rfl⟩
      exact I.mul_right_mem (hF_mem x hxF) s.unop
  · rintro ⟨G, hGfin, hGeq⟩
    refine ⟨hGfin.toFinset, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · have hxG : x ∈ G := hGfin.mem_toFinset.mp hx
      have hx' : x ∈ Semigroup.RightIdeal.toSubMulAction I :=
        hGeq ▸ SubMulAction.subset_closure hxG
      exact hx'
    · have hy' : y ∈ SubMulAction.closure Sᵐᵒᵖ G := hGeq ▸ hy
      obtain ⟨x, hxG, s, hs⟩ := SubMulAction.mem_closure_iff.mp hy'
      exact ⟨x, hGfin.mem_toFinset.mpr hxG, s.unop, hs⟩

end MonoidFG

end RightIdealFG

section LeftIdealFG

open _root_.Semigroup (LeftIdeal greenLLE_monoid_iff)

section SemigroupFG

variable {S : Type*} [_root_.Semigroup S]

/-- The empty left ideal of a semigroup. -/
@[expose] def Semigroup.LeftIdeal.empty : LeftIdeal S :=
  LeftIdeal.ofSet ∅ fun _ _ h ↦ False.elim h

/-- No element belongs to the empty left ideal. -/
@[simp] theorem Semigroup.LeftIdeal.notMem_empty (x : S) :
    x ∉ (Semigroup.LeftIdeal.empty : LeftIdeal S) := id

/-- Intersection of two bundled left ideals. -/
@[expose] def Semigroup.LeftIdeal.inter (L₁ L₂ : LeftIdeal S) : LeftIdeal S :=
  LeftIdeal.ofSet ((L₁ : Set S) ∩ (L₂ : Set S))
    fun s _ hx ↦ ⟨L₁.mul_left_mem s hx.1, L₂.mul_left_mem s hx.2⟩

/-- Membership in the intersection of two left ideals. -/
@[simp, grind =] theorem Semigroup.LeftIdeal.mem_inter_iff {L₁ L₂ : LeftIdeal S} {x : S} :
    x ∈ Semigroup.LeftIdeal.inter L₁ L₂ ↔ x ∈ L₁ ∧ x ∈ L₂ := Iff.rfl

/-- A left ideal `L` of a semigroup `S` is finitely generated if `L = LeftIdeal.span F` for some
finite subset `F : Finset S`. -/
@[expose] def Semigroup.LeftIdeal.IsFG (L : LeftIdeal S) : Prop :=
  ∃ F : Finset S, LeftIdeal.span (F : Set S) = L

/-- Definitional unfolding of `Semigroup.LeftIdeal.IsFG`. -/
lemma Semigroup.LeftIdeal.isFG_def {L : LeftIdeal S} :
    Semigroup.LeftIdeal.IsFG L ↔ ∃ F : Finset S, LeftIdeal.span (F : Set S) = L := Iff.rfl

/-- The empty left ideal is finitely generated. -/
theorem Semigroup.LeftIdeal.isFG_empty :
    Semigroup.LeftIdeal.IsFG (Semigroup.LeftIdeal.empty : LeftIdeal S) :=
  ⟨∅, LeftIdeal.ext fun x ↦ by
    simp only [Finset.coe_empty, LeftIdeal.mem_span_iff, Set.mem_empty_iff_false, false_and,
      exists_false, Semigroup.LeftIdeal.notMem_empty]⟩

/-- Every principal left ideal `S¹ a` of a semigroup is finitely generated. -/
theorem Semigroup.LeftIdeal.isFG_principal (a : S) :
    Semigroup.LeftIdeal.IsFG (LeftIdeal.principal a) :=
  ⟨{a}, by rw [Finset.coe_singleton, LeftIdeal.span_singleton]⟩

/-- If a left ideal `L` of a semigroup is empty or principal, then `L` is finitely generated. -/
theorem Semigroup.LeftIdeal.isFG_of_empty_or_principal {L : LeftIdeal S}
    (h : (∀ x, x ∉ L) ∨ ∃ e : S, L = LeftIdeal.principal e) :
    Semigroup.LeftIdeal.IsFG L := by
  rcases h with hemp | ⟨e, rfl⟩
  · have hL : L = Semigroup.LeftIdeal.empty :=
      LeftIdeal.ext fun x ↦ ⟨fun hx ↦ False.elim (hemp x hx), False.elim⟩
    exact hL ▸ Semigroup.LeftIdeal.isFG_empty
  · exact Semigroup.LeftIdeal.isFG_principal e

end SemigroupFG

section MonoidFG

variable {S : Type*} [_root_.Monoid S]

/-- In a monoid `S`, membership in `LeftIdeal.principal a` holds iff `x = s * a` for some `s`. -/
theorem Semigroup.LeftIdeal.mem_principal_monoid_iff {a x : S} :
    x ∈ LeftIdeal.principal a ↔ ∃ s : S, s * a = x :=
  LeftIdeal.mem_principal_iff.trans greenLLE_monoid_iff

/-- In a monoid `S`, `Semigroup.LeftIdeal.IsFG` coincides with existence of a finite
subset `F ⊆ L` such that `L = S * F`. -/
theorem Semigroup.LeftIdeal.isFG_monoid_iff {L : LeftIdeal S} :
    Semigroup.LeftIdeal.IsFG L ↔
      ∃ F : Finset S, (∀ x ∈ F, x ∈ L) ∧ ∀ y ∈ L, ∃ x ∈ F, ∃ s : S, s * x = y := by
  constructor
  · rintro ⟨F, rfl⟩
    refine ⟨F, fun x hx ↦ LeftIdeal.subset_span (F : Set S) hx, fun y hy ↦ ?_⟩
    obtain ⟨x, hxF, hL⟩ := LeftIdeal.mem_span_iff.mp hy
    obtain ⟨s, hs⟩ := greenLLE_monoid_iff.mp hL
    exact ⟨x, hxF, s, hs⟩
  · rintro ⟨F, hF_mem, hF_gen⟩
    refine ⟨F, LeftIdeal.ext fun y ↦ ?_⟩
    rw [LeftIdeal.mem_span_iff]
    constructor
    · rintro ⟨x, hxF, hL⟩
      obtain ⟨s, rfl⟩ := greenLLE_monoid_iff.mp hL
      exact L.mul_left_mem s (hF_mem x hxF)
    · intro hy
      obtain ⟨x, hxF, s, hs⟩ := hF_gen y hy
      exact ⟨x, hxF, greenLLE_monoid_iff.mpr ⟨s, hs⟩⟩

end MonoidFG

end LeftIdealFG

/-! ### 4. Weak Right and Weak Left Coherency of Monoids -/

section WeakCoherency

open _root_.Semigroup (RightIdeal LeftIdeal)
open _root_.Monoid (IsRightCoherent IsLeftCoherent isRightCoherent_tfae)

/-- A monoid `S` is *weakly right coherent* (Gould 1992, Corollary 3.4) if for every `a, b : S`,
the right ideal `a S ∩ b S` is finitely generated and the right annihilator congruence
`r(a Δ)` is finitely generated. -/
@[expose] def Monoid.IsWeaklyRightCoherent (S : Type*) [_root_.Monoid S] : Prop :=
  ∀ a b : S,
    Semigroup.RightIdeal.IsFG
        (Semigroup.RightIdeal.inter (RightIdeal.principal a) (RightIdeal.principal b)) ∧
      (Semigroup.rightAnnCong a ⊥).FG

/-- Definitional unfolding of `Monoid.IsWeaklyRightCoherent`. -/
lemma Monoid.isWeaklyRightCoherent_def (S : Type*) [_root_.Monoid S] :
    Monoid.IsWeaklyRightCoherent S = ∀ a b : S,
      Semigroup.RightIdeal.IsFG
          (Semigroup.RightIdeal.inter (RightIdeal.principal a) (RightIdeal.principal b)) ∧
        (Semigroup.rightAnnCong a ⊥).FG := rfl

/-- Equivalence between `Monoid.IsWeaklyRightCoherent` and the `SubMulAction` /
`MulAction.rightAnnihilatorCon` formulation. -/
theorem Monoid.isWeaklyRightCoherent_iff_subMulAction {S : Type*} [_root_.Monoid S] :
    Monoid.IsWeaklyRightCoherent S ↔
      ∀ a b : S,
        (SubMulAction.closure Sᵐᵒᵖ ({a} : Set S) ⊓ SubMulAction.closure Sᵐᵒᵖ ({b} : Set S)).FG ∧
          (MulAction.rightAnnihilatorCon S ((⊥ : SMulCon Sᵐᵒᵖ S).mk' a)).FG := by
  refine forall_congr' fun a ↦ forall_congr' fun b ↦ ?_
  rw [Semigroup.RightIdeal.isFG_iff_toSubMulAction_fg,
    Semigroup.RightIdeal.toSubMulAction_inter,
    Semigroup.RightIdeal.toSubMulAction_principal,
    Semigroup.RightIdeal.toSubMulAction_principal,
    Semigroup.rightAnnCong_eq_rightAnnihilatorCon]

/-- Every right coherent monoid (`Monoid.IsRightCoherent`) is weakly right coherent. -/
theorem Monoid.IsRightCoherent.isWeaklyRightCoherent {S : Type*} [_root_.Monoid S]
    [h : IsRightCoherent S] : Monoid.IsWeaklyRightCoherent S := by
  rw [Monoid.isWeaklyRightCoherent_iff_subMulAction]
  have hgould := ((isRightCoherent_tfae S).out 1 3).mp h
  intro a b
  obtain ⟨hinter, hann⟩ := hgould (ρ := (⊥ : SMulCon Sᵐᵒᵖ S)) SMulCon.fg_bot a b
  refine ⟨?_, hann⟩
  let e : PaperLib.MulActionEquiv Sᵐᵒᵖ (⊥ : SMulCon Sᵐᵒᵖ S).Quotient S :=
    { toFun := (⊥ : SMulCon Sᵐᵒᵖ S).lift (MulActionHom.id Sᵐᵒᵖ) fun _ _ hxy ↦ hxy
      invFun := (⊥ : SMulCon Sᵐᵒᵖ S).mk'
      left_inv q := q.inductionOn fun _ ↦ rfl
      right_inv _ := rfl
      map_smul' s q := q.inductionOn fun _ ↦ rfl }
  have hmap :
      (SubMulAction.closure Sᵐᵒᵖ ({(⊥ : SMulCon Sᵐᵒᵖ S).mk' a} : Set _) ⊓
        SubMulAction.closure Sᵐᵒᵖ ({(⊥ : SMulCon Sᵐᵒᵖ S).mk' b} : Set _)).map e.toMulActionHom =
      SubMulAction.closure Sᵐᵒᵖ ({a} : Set S) ⊓ SubMulAction.closure Sᵐᵒᵖ ({b} : Set S) := by
    ext x
    simp only [SubMulAction.mem_map]
    constructor
    · rintro ⟨q, ⟨hqa, hqb⟩, rfl⟩
      obtain ⟨s, hs⟩ := SubMulAction.mem_closure_singleton_iff.mp hqa
      obtain ⟨t, ht⟩ := SubMulAction.mem_closure_singleton_iff.mp hqb
      refine ⟨SubMulAction.mem_closure_singleton_iff.mpr ⟨s, ?_⟩,
        SubMulAction.mem_closure_singleton_iff.mpr ⟨t, ?_⟩⟩
      · have := congrArg e hs; rw [map_smul] at this; exact this
      · have := congrArg e ht; rw [map_smul] at this; exact this
    · rintro ⟨hxa, hxb⟩
      obtain ⟨s, hs⟩ := SubMulAction.mem_closure_singleton_iff.mp hxa
      obtain ⟨t, ht⟩ := SubMulAction.mem_closure_singleton_iff.mp hxb
      refine ⟨(⊥ : SMulCon Sᵐᵒᵖ S).mk' x,
        ⟨SubMulAction.mem_closure_singleton_iff.mpr ⟨s, (⊥ : SMulCon Sᵐᵒᵖ S).eq_iff.mpr hs⟩,
         SubMulAction.mem_closure_singleton_iff.mpr ⟨t, (⊥ : SMulCon Sᵐᵒᵖ S).eq_iff.mpr ht⟩⟩, rfl⟩
  rw [← hmap]
  exact hinter.map e.toMulActionHom

/-- A monoid `S` is *weakly left coherent* if its opposite monoid `Sᵐᵒᵖ` is weakly right coherent.
-/
@[expose] def Monoid.IsWeaklyLeftCoherent (S : Type*) [_root_.Monoid S] : Prop :=
  Monoid.IsWeaklyRightCoherent Sᵐᵒᵖ

/-- Definitional unfolding of `Monoid.IsWeaklyLeftCoherent`. -/
lemma Monoid.isWeaklyLeftCoherent_def (S : Type*) [_root_.Monoid S] :
    Monoid.IsWeaklyLeftCoherent S = Monoid.IsWeaklyRightCoherent Sᵐᵒᵖ := rfl

/-- Every left coherent monoid (`Monoid.IsLeftCoherent`) is weakly left coherent. -/
theorem Monoid.IsLeftCoherent.isWeaklyLeftCoherent {S : Type*} [_root_.Monoid S]
    [h : IsLeftCoherent S] : Monoid.IsWeaklyLeftCoherent S := by
  let e : Sᵐᵒᵖᵐᵒᵖ ≃* S :=
    { toFun := fun x ↦ x.unop.unop
      invFun := fun x ↦ MulOpposite.op (MulOpposite.op x)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have : IsRightCoherent Sᵐᵒᵖ := (_root_.MulEquiv.isLeftCoherent_iff e).mpr h
  exact Monoid.IsRightCoherent.isWeaklyRightCoherent (S := Sᵐᵒᵖ)

private lemma mem_rightIdeal_inter_principal_op_iff {S : Type*} [_root_.Monoid S] {a b : S}
    {x : Sᵐᵒᵖ} :
    x ∈ Semigroup.RightIdeal.inter (RightIdeal.principal (MulOpposite.op a))
        (RightIdeal.principal (MulOpposite.op b)) ↔
      x.unop ∈ Semigroup.LeftIdeal.inter (LeftIdeal.principal a) (LeftIdeal.principal b) := by
  simp only [Semigroup.RightIdeal.mem_inter_iff, Semigroup.RightIdeal.mem_principal_monoid_iff,
    Semigroup.LeftIdeal.mem_inter_iff, Semigroup.LeftIdeal.mem_principal_monoid_iff]
  constructor
  · rintro ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
    exact ⟨⟨s.unop, congrArg MulOpposite.unop hs⟩, ⟨t.unop, congrArg MulOpposite.unop ht⟩⟩
  · rintro ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
    exact ⟨⟨MulOpposite.op s, congrArg MulOpposite.op hs⟩,
      ⟨MulOpposite.op t, congrArg MulOpposite.op ht⟩⟩

private lemma leftIdeal_inter_principal_isFG_iff_op {S : Type*} [_root_.Monoid S] (a b : S) :
    Semigroup.LeftIdeal.IsFG
        (Semigroup.LeftIdeal.inter (LeftIdeal.principal a) (LeftIdeal.principal b)) ↔
      Semigroup.RightIdeal.IsFG
        (Semigroup.RightIdeal.inter (RightIdeal.principal (MulOpposite.op a))
          (RightIdeal.principal (MulOpposite.op b))) := by
  rw [Semigroup.LeftIdeal.isFG_monoid_iff, Semigroup.RightIdeal.isFG_monoid_iff]
  constructor
  · rintro ⟨F, hF_mem, hF_gen⟩
    refine ⟨F.map ⟨MulOpposite.op, MulOpposite.op_injective⟩, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨u, hu, rfl⟩
      exact mem_rightIdeal_inter_principal_op_iff.mpr (hF_mem u hu)
    · intro y hy
      obtain ⟨u, huF, v, huv⟩ := hF_gen y.unop (mem_rightIdeal_inter_principal_op_iff.mp hy)
      exact ⟨MulOpposite.op u, Finset.mem_map.mpr ⟨u, huF, rfl⟩,
        MulOpposite.op v, congrArg MulOpposite.op huv⟩
  · rintro ⟨F, hF_mem, hF_gen⟩
    refine ⟨F.map ⟨MulOpposite.unop, MulOpposite.unop_injective⟩, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨u, hu, rfl⟩
      exact mem_rightIdeal_inter_principal_op_iff.mp (hF_mem u hu)
    · intro y hy
      obtain ⟨u, huF, v, huv⟩ := hF_gen (MulOpposite.op y)
        (mem_rightIdeal_inter_principal_op_iff.mpr (by simpa using hy))
      exact ⟨u.unop, Finset.mem_map.mpr ⟨u, huF, rfl⟩, v.unop, congrArg MulOpposite.unop huv⟩

/-- Characterization of `Monoid.IsWeaklyLeftCoherent S` in terms of principal left ideals
`S a ∩ S b` and opposite right annihilator congruences `r(op a Δ)`. -/
theorem Monoid.isWeaklyLeftCoherent_iff_left {S : Type*} [_root_.Monoid S] :
    Monoid.IsWeaklyLeftCoherent S ↔
      ∀ a b : S,
        Semigroup.LeftIdeal.IsFG
            (Semigroup.LeftIdeal.inter (LeftIdeal.principal a) (LeftIdeal.principal b)) ∧
          (Semigroup.rightAnnCong (MulOpposite.op a) ⊥).FG := by
  constructor
  · intro h a b
    obtain ⟨hfg, hann⟩ := h (MulOpposite.op a) (MulOpposite.op b)
    exact ⟨(leftIdeal_inter_principal_isFG_iff_op a b).mpr hfg, hann⟩
  · intro h a' b'
    obtain ⟨hfg, hann⟩ := h a'.unop b'.unop
    exact ⟨(leftIdeal_inter_principal_isFG_iff_op a'.unop b'.unop).mp hfg, hann⟩

/-- Every finite monoid is weakly right coherent. -/
theorem Monoid.isWeaklyRightCoherent_of_finite (S : Type*) [_root_.Monoid S] [Finite S] :
    Monoid.IsWeaklyRightCoherent S :=
  Monoid.IsRightCoherent.isWeaklyRightCoherent (S := S)

/-- Concrete nontrivial witness: `WithZero Unit` (the two-element monoid `{0, 1}`) is both weakly
right coherent and weakly left coherent. -/
theorem Monoid.exists_nontrivial_isWeaklyRightCoherent :
    ∃ (S : Type) (_ : _root_.Monoid S) (_ : Nontrivial S),
      Monoid.IsWeaklyRightCoherent S ∧ Monoid.IsWeaklyLeftCoherent S := by
  have : Finite (WithZero Unit) := inferInstanceAs (Finite (Option Unit))
  have : Finite (WithZero Unit)ᵐᵒᵖ := Finite.of_equiv (WithZero Unit) MulOpposite.opEquiv
  exact ⟨WithZero Unit, inferInstance, inferInstance,
    Monoid.isWeaklyRightCoherent_of_finite (WithZero Unit),
    Monoid.isWeaklyRightCoherent_of_finite (WithZero Unit)ᵐᵒᵖ⟩

private lemma mem_rightIdeal_inter_principal_symm_iff {A B : Type*} [_root_.Monoid A]
    [_root_.Monoid B] (φ : A ≃* B) {a b : B} {x : A} :
    x ∈ Semigroup.RightIdeal.inter (RightIdeal.principal (φ.symm a))
        (RightIdeal.principal (φ.symm b)) ↔
      φ x ∈ Semigroup.RightIdeal.inter (RightIdeal.principal a) (RightIdeal.principal b) := by
  simp only [Semigroup.RightIdeal.mem_inter_iff, Semigroup.RightIdeal.mem_principal_monoid_iff]
  constructor
  · rintro ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
    exact ⟨⟨φ s, by have h := congrArg φ hs; simpa only [map_mul, φ.apply_symm_apply] using h⟩,
      ⟨φ t, by have h := congrArg φ ht; simpa only [map_mul, φ.apply_symm_apply] using h⟩⟩
  · rintro ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
    exact ⟨⟨φ.symm s, by rw [← map_mul, hs, φ.symm_apply_apply]⟩,
      ⟨φ.symm t, by rw [← map_mul, ht, φ.symm_apply_apply]⟩⟩

private lemma rightIdeal_inter_principal_isFG_of_mulEquiv {A B : Type*} [_root_.Monoid A]
    [_root_.Monoid B] (φ : A ≃* B) {a b : B}
    (hfg : Semigroup.RightIdeal.IsFG
      (Semigroup.RightIdeal.inter (RightIdeal.principal (φ.symm a))
        (RightIdeal.principal (φ.symm b)))) :
    Semigroup.RightIdeal.IsFG
      (Semigroup.RightIdeal.inter (RightIdeal.principal a) (RightIdeal.principal b)) := by
  obtain ⟨F, hF_mem, hF_gen⟩ := Semigroup.RightIdeal.isFG_monoid_iff.mp hfg
  refine Semigroup.RightIdeal.isFG_monoid_iff.mpr ⟨F.map ⟨⇑φ, φ.injective⟩, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_map.mp hy with ⟨x, hxF, rfl⟩
    exact (mem_rightIdeal_inter_principal_symm_iff φ).mp (hF_mem x hxF)
  · intro y hy
    obtain ⟨x, hxF, u, hxu⟩ :=
      hF_gen (φ.symm y) ((mem_rightIdeal_inter_principal_symm_iff φ).mpr (by simpa using hy))
    exact ⟨φ x, Finset.mem_map.mpr ⟨x, hxF, rfl⟩, φ u,
      by rw [← map_mul, hxu, φ.apply_symm_apply]⟩

private theorem isWeaklyRightCoherent_of_mulEquiv {A B : Type*} [_root_.Monoid A] [_root_.Monoid B]
    (φ : A ≃* B) (hA : Monoid.IsWeaklyRightCoherent A) : Monoid.IsWeaklyRightCoherent B := by
  intro a b
  obtain ⟨hfg, hann⟩ := hA (φ.symm a) (φ.symm b)
  refine ⟨rightIdeal_inter_principal_isFG_of_mulEquiv φ hfg, ?_⟩
  have heq : Semigroup.rightAnnCong a (⊥ : Semigroup.RightCon B) =
      Semigroup.RightCon.mapEquiv φ
        (Semigroup.rightAnnCong (φ.symm a) (⊥ : Semigroup.RightCon A)) :=
    SMulCon.ext fun x y ↦ by
      simp only [Semigroup.rightAnnCong_bot_rel_iff, Semigroup.RightCon.mapEquiv_apply]
      exact ⟨fun h ↦ by simpa only [map_mul] using congrArg φ.symm h,
        fun h ↦ by simpa only [map_mul, φ.apply_symm_apply] using congrArg φ h⟩
  rw [heq]
  exact (Semigroup.RightCon.fg_mapEquiv_iff φ).mpr hann

/-- Multiplicative equivalences preserve and reflect `Monoid.IsWeaklyRightCoherent`. -/
theorem MulEquiv.isWeaklyRightCoherent_iff {S T : Type*} [_root_.Monoid S] [_root_.Monoid T]
    (e : S ≃* T) : Monoid.IsWeaklyRightCoherent S ↔ Monoid.IsWeaklyRightCoherent T :=
  ⟨isWeaklyRightCoherent_of_mulEquiv e, isWeaklyRightCoherent_of_mulEquiv e.symm⟩

/-- Multiplicative equivalences preserve and reflect `Monoid.IsWeaklyLeftCoherent`. -/
theorem MulEquiv.isWeaklyLeftCoherent_iff {S T : Type*} [_root_.Monoid S] [_root_.Monoid T]
    (e : S ≃* T) : Monoid.IsWeaklyLeftCoherent S ↔ Monoid.IsWeaklyLeftCoherent T :=
  MulEquiv.isWeaklyRightCoherent_iff e.op

end WeakCoherency
