module

public import PaperLib.GroupTheory.Braid.ArtinFaithfulness

import Mathlib.Tactic.Group

/-!
# Cylindrical Braid Groups and Pure Cylindrical Braid Groups

This module defines the $n$-strand cylindrical (annular) braid group
`KnotTheory.CylindricalBraidGroup n` ($CB_n$) by its finite presentation on the Artin crossing
generators $\sigma_0, \dots, \sigma_{n-2}$ together with the cyclic shift generator $\zeta$,
subject to the classical braid relations, the interior and wrap-around shift relations, and the
circular adjacent braid and distant commutation relations for the wrap-around crossing
$\sigma_{n-1} = \zeta \sigma_0 \zeta^{-1}$.

Building on `TauCeti.BraidGroup` and `PaperLib.GroupTheory.Braid.GarsideTwist`, we establish the
universal property `CylindricalBraidGroup.lift`, generator induction and extensionality, the
defining relations and centrality of $\zeta^n$, the canonical Artin braid homomorphism `ofBraid`
with the torus braid `deltaC` ($T_n$) satisfying `deltaC n ^ n = ofBraid n (fullTwist n)` and
adjacent shift conjugation, the strand-permutation homomorphism `permHom` sending $\sigma_i$ to
`transposition i` and $\zeta$ to `(cyclicShiftPerm n)⁻¹`, the pure cylindrical braid group
`pureSubgroup n` ($CPB_n$), and the exponent-weight homomorphisms `zetaWeight` and `sigmaWeight`
witnessing nontriviality and infinite order of $\zeta$ for all $n : \mathbb{N}$
(including $n \le 1$).

## Main declarations

- `KnotTheory.CylindricalBraidGen`, `KnotTheory.CylindricalBraidGroup.relSet`,
  `KnotTheory.CylindricalBraidGroup.relNormal`, `KnotTheory.CylindricalBraidGroup.relNormal_def`,
  `KnotTheory.CylindricalBraidGroup.instNormalRelNormal`, `KnotTheory.CylindricalBraidGroup`:
  generators, defining relator set, normal closure, and quotient presentation of $CB_n$.
- `KnotTheory.CylindricalBraidGroup.mk`, `KnotTheory.CylindricalBraidGroup.mk_def`,
  `KnotTheory.CylindricalBraidGroup.mk_surjective`,
  `KnotTheory.CylindricalBraidGroup.mk_eq_one_iff`,
  `KnotTheory.CylindricalBraidGroup.induction_on`, `KnotTheory.CylindricalBraidGroup.sigma`,
  `KnotTheory.CylindricalBraidGroup.sigma_def`, `KnotTheory.CylindricalBraidGroup.zeta`,
  `KnotTheory.CylindricalBraidGroup.zeta_def`, `KnotTheory.CylindricalBraidGroup.sigmaLast`,
  `KnotTheory.CylindricalBraidGroup.sigmaLast_def`,
  `KnotTheory.CylindricalBraidGroup.gen_induction_on`,
  `KnotTheory.CylindricalBraidGroup.lift`, `KnotTheory.CylindricalBraidGroup.lift_mk`,
  `KnotTheory.CylindricalBraidGroup.lift_sigma`, `KnotTheory.CylindricalBraidGroup.lift_zeta`,
  `KnotTheory.CylindricalBraidGroup.hom_ext`: canonical generators, induction principles, and
  universal mapping property.
- `KnotTheory.CylindricalBraidGroup.sigma_mul_sigma_comm`,
  `KnotTheory.CylindricalBraidGroup.sigma_braid`,
  `KnotTheory.CylindricalBraidGroup.zeta_mul_sigma_mul_zeta_inv`,
  `KnotTheory.CylindricalBraidGroup.zeta_inv_mul_sigma_mul_zeta`,
  `KnotTheory.CylindricalBraidGroup.zeta_sq_mul_sigma_zero_mul_zeta_sq_inv`,
  `KnotTheory.CylindricalBraidGroup.zeta_inv_mul_sigma_last_mul_zeta`,
  `KnotTheory.CylindricalBraidGroup.sigmaLast_braid`,
  `KnotTheory.CylindricalBraidGroup.sigmaLast_mul_sigma_comm`,
  `KnotTheory.CylindricalBraidGroup.zeta_pow_commute_sigma`,
  `KnotTheory.CylindricalBraidGroup.zeta_pow_mem_center`: defining relations and centrality of
  $\zeta^n$.
- `KnotTheory.CylindricalBraidGroup.ofBraid`, `KnotTheory.CylindricalBraidGroup.ofBraid_sigma`,
  `KnotTheory.CylindricalBraidGroup.deltaC`, `KnotTheory.CylindricalBraidGroup.deltaC_def`,
  `KnotTheory.CylindricalBraidGroup.deltaC_zero`, `KnotTheory.CylindricalBraidGroup.deltaC_one`,
  `KnotTheory.CylindricalBraidGroup.deltaC_two`, `KnotTheory.CylindricalBraidGroup.deltaC_pow_self`,
  `KnotTheory.CylindricalBraidGroup.deltaC_mul_sigma`: Artin braid map and cylindrical torus braid.
- `KnotTheory.CylindricalBraidGroup.permHom`, `KnotTheory.CylindricalBraidGroup.permHom_sigma`,
  `KnotTheory.CylindricalBraidGroup.permHom_zeta`,
  `KnotTheory.CylindricalBraidGroup.permHom_comp_ofBraid`,
  `KnotTheory.CylindricalBraidGroup.pureSubgroup`,
  `KnotTheory.CylindricalBraidGroup.mem_pureSubgroup_iff`,
  `KnotTheory.CylindricalBraidGroup.ofBraid_mem_pureSubgroup_iff`,
  `KnotTheory.CylindricalBraidGroup.pureOfBraidHom`: permutation homomorphism and pure cylindrical
  braid subgroup $CPB_n$.
- `KnotTheory.CylindricalBraidGroup.zetaWeight`, `KnotTheory.CylindricalBraidGroup.sigmaWeight`,
  `KnotTheory.CylindricalBraidGroup.zeta_zpow_ne_one`,
  `KnotTheory.CylindricalBraidGroup.zeta_ne_one`,
  `KnotTheory.CylindricalBraidGroup.orderOf_zeta`, `KnotTheory.CylindricalBraidGroup.sigma_ne_one`,
  `KnotTheory.CylindricalBraidGroup.sigma_not_mem_pureSubgroup`,
  `KnotTheory.CylindricalBraidGroup.zeta_pow_mem_pureSubgroup`,
  `KnotTheory.CylindricalBraidGroup.zeta_inv_pow_mem_pureSubgroup`: weight homomorphisms,
  nontriviality, infinite order of $\zeta$, and purity witnesses.

## References

* Yangzhou Liu, *The nontrivial kernel of Manturov-Nikonov map from classical braids to virtual
  braids*, arXiv:2603.26851 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace KnotTheory

open TauCeti

/-- Generators of the $n$-strand cylindrical braid group: classical Artin crossings `sigma i` for
`i : Fin (n - 1)` and the cyclic shift generator `zeta`. -/
inductive CylindricalBraidGen (n : ℕ) : Type
  | /-- Classical Artin braid crossing generator $\sigma_i$. -/
    sigma (i : Fin (n - 1))
  | /-- Cyclic annular shift generator $\zeta$. -/
    zeta
  deriving DecidableEq

namespace CylindricalBraidGroup

/-! ### 1. Presentation, Generators, and Universal Property -/

section Presentation

/-- Defining relator set of the cylindrical braid group $CB_n$, comprising the classical Artin
braid relations, interior and wrap-around cyclic shift relations, and circular relations for the
wrap-around crossing $\zeta \sigma_0 \zeta^{-1}$. -/
def relSet (n : ℕ) : Set (FreeGroup (CylindricalBraidGen n)) :=
  let s : Fin (n - 1) → FreeGroup (CylindricalBraidGen n) := fun i ↦ FreeGroup.of (.sigma i)
  let z : FreeGroup (CylindricalBraidGen n) := FreeGroup.of .zeta
  { x | (∃ i j : Fin (n - 1), i.val + 1 < j.val ∧ x = s i * s j * (s j * s i)⁻¹) ∨
        (∃ i j : Fin (n - 1), i.val + 1 = j.val ∧ x = s i * s j * s i * (s j * s i * s j)⁻¹) ∨
        (∃ i j : Fin (n - 1), i.val + 1 = j.val ∧ x = z * s j * z⁻¹ * (s i)⁻¹) ∨
        (∃ h : 0 < n - 1, x = z ^ 2 * s ⟨0, h⟩ * (z ^ 2)⁻¹ * (s ⟨n - 2, by omega⟩)⁻¹) ∨
        (∃ h : 1 < n - 1,
          let sl := z * s ⟨0, by omega⟩ * z⁻¹
          x = sl * s ⟨0, by omega⟩ * sl * (s ⟨0, by omega⟩ * sl * s ⟨0, by omega⟩)⁻¹) ∨
        (∃ (h : 2 < n - 1) (j : Fin (n - 1)), 1 ≤ j.val ∧ j.val ≤ n - 3 ∧
          let sl := z * s ⟨0, by omega⟩ * z⁻¹
          x = sl * s j * (s j * sl)⁻¹) }

/-- Normal closure of `relSet n` in `FreeGroup (CylindricalBraidGen n)`. -/
def relNormal (n : ℕ) : Subgroup (FreeGroup (CylindricalBraidGen n)) :=
  Subgroup.normalClosure (relSet n)

/-- Definitional formula for `relNormal n`. -/
lemma relNormal_def (n : ℕ) : relNormal n = Subgroup.normalClosure (relSet n) := (rfl)

/-- Normality of `relNormal n` in `FreeGroup (CylindricalBraidGen n)`. -/
instance instNormalRelNormal (n : ℕ) : (relNormal n).Normal := Subgroup.normalClosure_normal

end Presentation

end CylindricalBraidGroup

/-- The $n$-strand cylindrical (annular) braid group $CB_n$, defined as the quotient of
`FreeGroup (CylindricalBraidGen n)` by `CylindricalBraidGroup.relNormal n`. -/
abbrev CylindricalBraidGroup (n : ℕ) : Type :=
  FreeGroup (CylindricalBraidGen n) ⧸ CylindricalBraidGroup.relNormal n

namespace CylindricalBraidGroup

section Basic

/-- Canonical quotient homomorphism
`FreeGroup (CylindricalBraidGen n) →* CylindricalBraidGroup n`. -/
def mk (n : ℕ) : FreeGroup (CylindricalBraidGen n) →* CylindricalBraidGroup n :=
  QuotientGroup.mk' (relNormal n)

/-- Definitional formula for `mk n`. -/
lemma mk_def (n : ℕ) : mk n = QuotientGroup.mk' (relNormal n) := (rfl)

/-- The quotient projection `mk n` is surjective. -/
theorem mk_surjective (n : ℕ) : Function.Surjective (mk n) :=
  QuotientGroup.mk'_surjective (relNormal n)

/-- An element of `FreeGroup (CylindricalBraidGen n)` maps to `1` in `CylindricalBraidGroup n`
iff it belongs to `relNormal n`. -/
theorem mk_eq_one_iff {n : ℕ} {x : FreeGroup (CylindricalBraidGen n)} :
    mk n x = 1 ↔ x ∈ relNormal n := QuotientGroup.eq_one_iff x

/-- Quotient induction principle for `CylindricalBraidGroup n` via `mk n`. -/
@[induction_eliminator]
theorem induction_on {n : ℕ} {P : CylindricalBraidGroup n → Prop} (w : CylindricalBraidGroup n)
    (h : ∀ x : FreeGroup (CylindricalBraidGen n), P (mk n x)) : P w := Quotient.inductionOn w h

/-- The `i`-th classical Artin crossing generator $\sigma_i \in CB_n$. -/
def sigma {n : ℕ} (i : Fin (n - 1)) : CylindricalBraidGroup n := mk n (FreeGroup.of (.sigma i))

/-- Definitional formula for `sigma i`. -/
lemma sigma_def {n : ℕ} (i : Fin (n - 1)) : sigma i = mk n (FreeGroup.of (.sigma i)) := (rfl)

/-- The cyclic shift generator $\zeta \in CB_n$. -/
def zeta {n : ℕ} : CylindricalBraidGroup n := mk n (FreeGroup.of .zeta)

/-- Definitional formula for `zeta`. -/
lemma zeta_def {n : ℕ} : (zeta : CylindricalBraidGroup n) = mk n (FreeGroup.of .zeta) := (rfl)

/-- The wrap-around crossing $\sigma_{\mathrm{last}} = \zeta \sigma_0 \zeta^{-1} \in CB_n$ for
`2 ≤ n`. -/
def sigmaLast {n : ℕ} (hn : 2 ≤ n) : CylindricalBraidGroup n :=
  zeta * sigma ⟨0, by omega⟩ * zeta⁻¹

/-- Definitional formula for `sigmaLast hn`. -/
lemma sigmaLast_def {n : ℕ} (hn : 2 ≤ n) :
    sigmaLast hn = zeta * sigma ⟨0, by omega⟩ * zeta⁻¹ := (rfl)

/-- Generator induction principle for `CylindricalBraidGroup n`. -/
theorem gen_induction_on {n : ℕ} {P : CylindricalBraidGroup n → Prop} (w : CylindricalBraidGroup n)
    (one : P 1) (sigma : ∀ i : Fin (n - 1), P (CylindricalBraidGroup.sigma i))
    (zeta : P CylindricalBraidGroup.zeta)
    (mul : ∀ a b : CylindricalBraidGroup n, P a → P b → P (a * b))
    (inv : ∀ a : CylindricalBraidGroup n, P a → P a⁻¹) : P w := by
  induction w with | h x =>
  induction x using FreeGroup.induction_on with
  | one => simpa only [map_one] using one
  | of g => cases g with | sigma i => exact sigma i | zeta => exact zeta
  | inv_of g =>
    rw [map_inv]
    cases g with | sigma i => exact inv _ (sigma i) | zeta => exact inv _ zeta
  | mul a b ha hb => rw [map_mul]; exact mul _ _ ha hb

/-- Universal property of `CylindricalBraidGroup n`: a family `fs : Fin (n - 1) → G` and element
`fz : G` satisfying the six defining families of cylindrical braid relations induce a unique group
homomorphism `CylindricalBraidGroup n →* G`. -/
def lift {n : ℕ} {G : Type*} [Group G] (fs : Fin (n - 1) → G) (fz : G)
    (hss_comm : ∀ {i j : Fin (n - 1)}, i.val + 1 < j.val → fs i * fs j = fs j * fs i)
    (hss_braid : ∀ {i j : Fin (n - 1)}, i.val + 1 = j.val → fs i * fs j * fs i = fs j * fs i * fs j)
    (hz_shift : ∀ {i j : Fin (n - 1)}, i.val + 1 = j.val → fz * fs j * fz⁻¹ = fs i)
    (hz_wrap : ∀ h : 0 < n - 1, fz ^ 2 * fs ⟨0, h⟩ * (fz ^ 2)⁻¹ = fs ⟨n - 2, by omega⟩)
    (hsl_braid : ∀ h : 1 < n - 1,
      let sl := fz * fs ⟨0, by omega⟩ * fz⁻¹
      sl * fs ⟨0, by omega⟩ * sl = fs ⟨0, by omega⟩ * sl * fs ⟨0, by omega⟩)
    (hsl_comm : ∀ (h : 2 < n - 1) {j : Fin (n - 1)}, 1 ≤ j.val ∧ j.val ≤ n - 3 →
      let sl := fz * fs ⟨0, by omega⟩ * fz⁻¹
      sl * fs j = fs j * sl) :
    CylindricalBraidGroup n →* G :=
  let φ : FreeGroup (CylindricalBraidGen n) →* G :=
    FreeGroup.lift fun g ↦ match g with | .sigma i => fs i | .zeta => fz
  QuotientGroup.lift (relNormal n) φ fun x hx ↦ by
    have hle : relNormal n ≤ φ.ker := by
      rw [relNormal_def]
      refine Subgroup.normalClosure_le_normal fun y hy ↦ ?_
      rw [SetLike.mem_coe, MonoidHom.mem_ker]
      rcases hy with ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ |
        ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, j, hj1, hj2, rfl⟩ <;>
        simp only [φ, map_mul, map_inv, map_pow, FreeGroup.lift_apply_of]
      · exact mul_inv_eq_one.mpr (hss_comm hij)
      · exact mul_inv_eq_one.mpr (hss_braid hij)
      · exact mul_inv_eq_one.mpr (hz_shift hij)
      · exact mul_inv_eq_one.mpr (hz_wrap h)
      · exact mul_inv_eq_one.mpr (hsl_braid h)
      · exact mul_inv_eq_one.mpr (hsl_comm h ⟨hj1, hj2⟩)
    exact hle hx

/-- Evaluating `lift` on a quotient class `mk n x`. -/
@[simp] theorem lift_mk {n : ℕ} {G : Type*} [Group G] (fs : Fin (n - 1) → G) (fz : G)
    (h1 h2 h3 h4 h5 h6) (x : FreeGroup (CylindricalBraidGen n)) :
    lift fs fz h1 h2 h3 h4 h5 h6 (mk n x) =
      FreeGroup.lift (fun g ↦ match g with | .sigma i => fs i | .zeta => fz) x := (rfl)

/-- Evaluating `lift` on a classical generator `sigma i` gives `fs i`. -/
@[simp, grind =] theorem lift_sigma {n : ℕ} {G : Type*} [Group G] (fs : Fin (n - 1) → G) (fz : G)
    (h1 h2 h3 h4 h5 h6) (i : Fin (n - 1)) :
    lift fs fz h1 h2 h3 h4 h5 h6 (sigma i) = fs i := by
  rw [sigma_def, lift_mk, FreeGroup.lift_apply_of]

/-- Evaluating `lift` on the cyclic shift generator `zeta` gives `fz`. -/
@[simp, grind =] theorem lift_zeta {n : ℕ} {G : Type*} [Group G] (fs : Fin (n - 1) → G) (fz : G)
    (h1 h2 h3 h4 h5 h6) :
    lift fs fz h1 h2 h3 h4 h5 h6 zeta = fz := by
  rw [zeta_def, lift_mk, FreeGroup.lift_apply_of]

/-- Two group homomorphisms out of `CylindricalBraidGroup n` agree if they agree on all `sigma i`
and on `zeta`. -/
@[ext] theorem hom_ext {n : ℕ} {G : Type*} [Group G] {φ ψ : CylindricalBraidGroup n →* G}
    (hs : ∀ i : Fin (n - 1), φ (sigma i) = ψ (sigma i))
    (hz : φ zeta = ψ zeta) : φ = ψ := by
  apply MonoidHom.ext
  intro w
  induction w using gen_induction_on with
  | one => rw [map_one, map_one]
  | sigma i => exact hs i
  | zeta => exact hz
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb]
  | inv a ha => rw [map_inv, map_inv, ha]

private lemma eq_of_mul_inv_mem_relSet {n : ℕ} {a b : FreeGroup (CylindricalBraidGen n)}
    (h : a * b⁻¹ ∈ relSet n) : mk n a = mk n b := by
  apply eq_of_mul_inv_eq_one
  rw [← map_inv, ← map_mul, mk_eq_one_iff, relNormal_def]
  exact Subgroup.subset_normalClosure h

/-! ### 2. Defining Relations and Centrality of `zeta ^ n` -/

/-- Distant classical crossings commute in `CylindricalBraidGroup n`. -/
theorem sigma_mul_sigma_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) : sigma i * sigma j = sigma j * sigma i :=
  h.elim (fun hij ↦ eq_of_mul_inv_mem_relSet (Or.inl ⟨i, j, by omega, rfl⟩))
    (fun hji ↦ (eq_of_mul_inv_mem_relSet (Or.inl ⟨j, i, by omega, rfl⟩)).symm)

/-- Adjacent classical crossings satisfy the Artin braid relation in `CylindricalBraidGroup n`. -/
theorem sigma_braid {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    sigma i * sigma j * sigma i = sigma j * sigma i * sigma j :=
  h.elim (fun hij ↦ eq_of_mul_inv_mem_relSet (Or.inr (Or.inl ⟨i, j, hij, rfl⟩)))
    (fun hji ↦ (eq_of_mul_inv_mem_relSet (Or.inr (Or.inl ⟨j, i, hji, rfl⟩))).symm)

/-- Interior shift relation: $\zeta \sigma_j \zeta^{-1} = \sigma_i$ when `i.1 + 1 = j.1`. -/
theorem zeta_mul_sigma_mul_zeta_inv {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    zeta * sigma j * zeta⁻¹ = sigma i := by
  have hrel := eq_of_mul_inv_mem_relSet (Or.inr (Or.inr (Or.inl ⟨i, j, h, rfl⟩)))
  simpa only [map_mul, map_inv, ← sigma_def, ← zeta_def] using hrel

/-- Inverse interior shift relation: $\zeta^{-1} \sigma_i \zeta = \sigma_j$ when
`i.1 + 1 = j.1`. -/
theorem zeta_inv_mul_sigma_mul_zeta {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    zeta⁻¹ * sigma i * zeta = sigma j := by
  rw [← zeta_mul_sigma_mul_zeta_inv h]
  group

/-- Wrap-around shift relation: $\zeta^2 \sigma_0 \zeta^{-2} = \sigma_{n-2}$ for `0 < n - 1`. -/
theorem zeta_sq_mul_sigma_zero_mul_zeta_sq_inv {n : ℕ} (h : 0 < n - 1) :
    zeta ^ 2 * sigma ⟨0, h⟩ * (zeta ^ 2)⁻¹ = sigma ⟨n - 2, by omega⟩ := by
  have hrel := eq_of_mul_inv_mem_relSet (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩))))
  simpa only [map_mul, map_inv, map_pow, ← sigma_def, ← zeta_def] using hrel

/-- Conjugating $\sigma_{n-2}$ by $\zeta^{-1}$ yields the wrap-around crossing `sigmaLast hn` for
`2 ≤ n`. -/
theorem zeta_inv_mul_sigma_last_mul_zeta {n : ℕ} (hn : 2 ≤ n) :
    zeta⁻¹ * sigma ⟨n - 2, by omega⟩ * zeta = sigmaLast hn := by
  rw [sigmaLast_def, ← zeta_sq_mul_sigma_zero_mul_zeta_sq_inv (by omega : 0 < n - 1)]
  group

/-- Circular adjacent braid relation between `sigmaLast` and `sigma 0` for `3 ≤ n`. -/
theorem sigmaLast_braid {n : ℕ} (hn : 3 ≤ n) :
    sigmaLast (n := n) (by omega) * sigma ⟨0, by omega⟩ * sigmaLast (n := n) (by omega) =
      sigma ⟨0, by omega⟩ * sigmaLast (n := n) (by omega) * sigma ⟨0, by omega⟩ := by
  have hrel := eq_of_mul_inv_mem_relSet (n := n)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by omega : 1 < n - 1), rfl⟩)))))
  simpa only [map_mul, map_inv, ← sigma_def, ← zeta_def,
    ← sigmaLast_def (n := n) (by omega : 2 ≤ n)] using hrel

/-- Circular distant commutation between `sigmaLast` and `sigma j` (`1 ≤ j.1 ≤ n - 3`) for
`4 ≤ n`. -/
theorem sigmaLast_mul_sigma_comm {n : ℕ} (hn : 4 ≤ n) {j : Fin (n - 1)}
    (hj : 1 ≤ j.val ∧ j.val ≤ n - 3) :
    sigmaLast (n := n) (by omega) * sigma j = sigma j * sigmaLast (n := n) (by omega) := by
  have hrel := eq_of_mul_inv_mem_relSet (n := n)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by omega : 2 < n - 1), j, hj.1, hj.2, rfl⟩)))))
  simpa only [map_mul, map_inv, ← sigma_def, ← zeta_def,
    ← sigmaLast_def (n := n) (by omega : 2 ≤ n)] using hrel

private lemma zeta_pow_mul_sigma_mul_zeta_pow_inv {n : ℕ} (r k : ℕ) (hk : k < n - 1)
    (hr : r ≤ k) :
    zeta ^ r * sigma ⟨k, hk⟩ * (zeta ^ r)⁻¹ = sigma ⟨k - r, by omega⟩ := by
  induction r generalizing k with
  | zero => simp
  | succ r ih =>
    have h1 : zeta * sigma ⟨k, hk⟩ * zeta⁻¹ = sigma ⟨k - 1, by omega⟩ :=
      zeta_mul_sigma_mul_zeta_inv (i := ⟨k - 1, by omega⟩) (j := ⟨k, hk⟩) (by dsimp; omega)
    calc
      zeta ^ (r + 1) * sigma ⟨k, hk⟩ * (zeta ^ (r + 1))⁻¹
          = zeta ^ r * (zeta * sigma ⟨k, hk⟩ * zeta⁻¹) * (zeta ^ r)⁻¹ := by
        rw [pow_succ]; group
      _ = zeta ^ r * sigma ⟨k - 1, by omega⟩ * (zeta ^ r)⁻¹ := by rw [h1]
      _ = sigma ⟨k - 1 - r, by omega⟩ := ih (k - 1) (by omega) (by omega)
      _ = sigma ⟨k - (r + 1), by omega⟩ := congrArg sigma (Fin.ext (by dsimp; omega))

/-- The `n`-th power `zeta ^ n` commutes with every classical generator `sigma i`. -/
theorem zeta_pow_commute_sigma {n : ℕ} (i : Fin (n - 1)) : Commute (zeta ^ n) (sigma i) := by
  have hi : i.val < n - 1 := i.isLt
  have hn0 : 0 < n - 1 := by omega
  have h1 : (zeta (n := n)) ^ i.val * sigma i * (zeta ^ i.val)⁻¹ = sigma ⟨0, hn0⟩ := by
    simpa [Fin.ext_iff] using zeta_pow_mul_sigma_mul_zeta_pow_inv i.val i.val hi le_rfl
  have h2 : (zeta (n := n)) ^ 2 * sigma ⟨0, hn0⟩ * (zeta ^ 2)⁻¹ = sigma ⟨n - 2, by omega⟩ :=
    zeta_sq_mul_sigma_zero_mul_zeta_sq_inv (n := n) hn0
  have h3 : (zeta (n := n)) ^ (n - 2 - i.val) * sigma ⟨n - 2, by omega⟩ *
      (zeta ^ (n - 2 - i.val))⁻¹ = sigma i := by
    have h := zeta_pow_mul_sigma_mul_zeta_pow_inv (n := n) (n - 2 - i.val) (n - 2) (by omega)
      (by omega)
    convert h using 2
    exact Fin.ext (by dsimp; omega)
  have hn : n = n - 2 - i.val + 2 + i.val := by omega
  have hzpow : (zeta (n := n)) ^ n = zeta ^ (n - 2 - i.val) * zeta ^ 2 * zeta ^ i.val := by
    rw [congrArg ((zeta (n := n)) ^ ·) hn, pow_add, pow_add]
  have hconj : zeta ^ n * sigma i * (zeta ^ n)⁻¹ = sigma i := by
    calc
      zeta ^ n * sigma i * (zeta ^ n)⁻¹
          = (zeta ^ (n - 2 - i.val) * zeta ^ 2 * zeta ^ i.val) * sigma i *
            (zeta ^ (n - 2 - i.val) * zeta ^ 2 * zeta ^ i.val)⁻¹ := by rw [hzpow]
      _ = zeta ^ (n - 2 - i.val) * (zeta ^ 2 * (zeta ^ i.val * sigma i * (zeta ^ i.val)⁻¹) *
            (zeta ^ 2)⁻¹) * (zeta ^ (n - 2 - i.val))⁻¹ := by group
      _ = sigma i := by rw [h1, h2, h3]
  exact mul_inv_eq_iff_eq_mul.mp hconj

/-- For every `n : ℕ`, `zeta ^ n` lies in `Subgroup.center (CylindricalBraidGroup n)`. -/
theorem zeta_pow_mem_center (n : ℕ) :
    (zeta : CylindricalBraidGroup n) ^ n ∈ Subgroup.center (CylindricalBraidGroup n) := by
  rw [Subgroup.mem_center_iff]
  have hcomm : ∀ w : CylindricalBraidGroup n, Commute w (zeta ^ n) := fun w ↦ by
    induction w using gen_induction_on with
    | one => exact Commute.one_left _
    | sigma i => exact (zeta_pow_commute_sigma i).symm
    | zeta => exact (Commute.refl _).pow_right n
    | mul a b ha hb => exact ha.mul_left hb
    | inv a ha => exact ha.inv_left
  exact fun w ↦ (hcomm w).eq

end Basic

/-! ### 3. Artin Braid Map, Torus Braid, Permutation Map, and Pure Subgroup -/

section Homomorphisms

/-- Canonical homomorphism `BraidGroup n →* CylindricalBraidGroup n` sending
`BraidGroup.sigma i ↦ sigma i`. -/
def ofBraid (n : ℕ) : BraidGroup n →* CylindricalBraidGroup n :=
  BraidGroup.lift sigma (fun h ↦ sigma_mul_sigma_comm h) (fun h ↦ sigma_braid h)

/-- Evaluating `ofBraid n` on `BraidGroup.sigma i` gives `sigma i`. -/
@[simp, grind =] theorem ofBraid_sigma {n : ℕ} (i : Fin (n - 1)) :
    ofBraid n (BraidGroup.sigma i) = sigma i := by
  rw [ofBraid, BraidGroup.lift_sigma]

/-- The cylindrical torus braid $\delta_C = \sigma_0 \sigma_1 \cdots \sigma_{n-2} \in CB_n$, the
image under `ofBraid n` of `BraidGroup.torusBraid n`. -/
def deltaC (n : ℕ) : CylindricalBraidGroup n := ofBraid n (BraidGroup.torusBraid n)

/-- Definitional formula for `deltaC n`. -/
lemma deltaC_def (n : ℕ) : deltaC n = ofBraid n (BraidGroup.torusBraid n) := (rfl)

/-- On zero strands, `deltaC 0` is `1`. -/
@[simp, grind =] theorem deltaC_zero : deltaC 0 = 1 := by
  rw [deltaC_def, BraidGroup.torusBraid_zero, map_one]

/-- On one strand, `deltaC 1` is `1`. -/
@[simp, grind =] theorem deltaC_one : deltaC 1 = 1 := by
  rw [deltaC_def, BraidGroup.torusBraid_one, map_one]

/-- On two strands, `deltaC 2` is `sigma 0`. -/
@[simp, grind =] theorem deltaC_two : deltaC 2 = sigma 0 := by
  rw [deltaC_def, BraidGroup.torusBraid_two, ofBraid_sigma]

/-- The `n`-th power of `deltaC n` equals the image of the Garside full twist
`BraidGroup.fullTwist n`. -/
theorem deltaC_pow_self (n : ℕ) : deltaC n ^ n = ofBraid n (BraidGroup.fullTwist n) := by
  rw [deltaC_def, ← map_pow, BraidGroup.torusBraid_pow_eq_fullTwist]

private lemma ascSweep_comm_sigmaNat_of_lt {n i len j : ℕ} (h : j + 1 < i) :
    BraidGroup.ascSweep n i len * BraidGroup.sigmaNat n j =
      BraidGroup.sigmaNat n j * BraidGroup.ascSweep n i len := by
  induction len with
  | zero => simp
  | succ len ih =>
    rw [BraidGroup.ascSweep_succ, mul_assoc,
      BraidGroup.sigmaNat_mul_sigmaNat_comm (Or.inr (by omega)), ← mul_assoc, ih, mul_assoc]

private lemma ascSweep_comm_sigmaNat_of_gt {n i len j : ℕ} (h : i + len < j) :
    BraidGroup.ascSweep n i len * BraidGroup.sigmaNat n j =
      BraidGroup.sigmaNat n j * BraidGroup.ascSweep n i len := by
  induction len with
  | zero => simp
  | succ len ih =>
    rw [BraidGroup.ascSweep_succ, mul_assoc,
      BraidGroup.sigmaNat_mul_sigmaNat_comm (Or.inl (by omega)), ← mul_assoc, ih (by omega),
      mul_assoc]

private lemma torusBraid_mul_sigma {n : ℕ} {i : Fin (n - 1)} (h : i.val + 1 < n - 1) :
    BraidGroup.torusBraid n * BraidGroup.sigma i =
      BraidGroup.sigma ⟨i.val + 1, h⟩ * BraidGroup.torusBraid n := by
  set k := i.val
  have hsplit : n - 1 = k + (2 + (n - 1 - (k + 2))) := by omega
  have h2 : BraidGroup.ascSweep n k 2 =
      BraidGroup.sigmaNat n k * BraidGroup.sigmaNat n (k + 1) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, BraidGroup.ascSweep_succ, BraidGroup.ascSweep_one]
  have htorus : BraidGroup.torusBraid n =
      BraidGroup.ascSweep n 0 k * (BraidGroup.sigmaNat n k * BraidGroup.sigmaNat n (k + 1)) *
        BraidGroup.ascSweep n (k + 2) (n - 1 - (k + 2)) := by
    rw [BraidGroup.torusBraid_def, congrArg (BraidGroup.ascSweep n 0) hsplit,
      BraidGroup.ascSweep_add, BraidGroup.ascSweep_add, zero_add, h2]
    simp only [mul_assoc]
  rw [← BraidGroup.sigmaNat_eq_sigma i.isLt, ← BraidGroup.sigmaNat_eq_sigma h, htorus]
  calc
    (BraidGroup.ascSweep n 0 k * (BraidGroup.sigmaNat n k * BraidGroup.sigmaNat n (k + 1)) *
        BraidGroup.ascSweep n (k + 2) (n - 1 - (k + 2))) * BraidGroup.sigmaNat n k
        = BraidGroup.ascSweep n 0 k *
            ((BraidGroup.sigmaNat n k * BraidGroup.sigmaNat n (k + 1) * BraidGroup.sigmaNat n k) *
              BraidGroup.ascSweep n (k + 2) (n - 1 - (k + 2))) := by
      rw [mul_assoc, mul_assoc,
        ascSweep_comm_sigmaNat_of_lt (j := k) (i := k + 2) (by omega)]
      simp only [mul_assoc]
    _ = BraidGroup.ascSweep n 0 k *
          ((BraidGroup.sigmaNat n (k + 1) * BraidGroup.sigmaNat n k *
            BraidGroup.sigmaNat n (k + 1)) *
            BraidGroup.ascSweep n (k + 2) (n - 1 - (k + 2))) := by
      rw [BraidGroup.sigmaNat_braid h]
    _ = (BraidGroup.ascSweep n 0 k * BraidGroup.sigmaNat n (k + 1)) *
          ((BraidGroup.sigmaNat n k * BraidGroup.sigmaNat n (k + 1)) *
            BraidGroup.ascSweep n (k + 2) (n - 1 - (k + 2))) := by
      simp only [mul_assoc]
    _ = BraidGroup.sigmaNat n (k + 1) *
          (BraidGroup.ascSweep n 0 k * (BraidGroup.sigmaNat n k * BraidGroup.sigmaNat n (k + 1)) *
            BraidGroup.ascSweep n (k + 2) (n - 1 - (k + 2))) := by
      rw [ascSweep_comm_sigmaNat_of_gt (i := 0) (len := k) (j := k + 1) (by omega)]
      simp only [mul_assoc]

/-- Conjugating `sigma i` (`i.1 + 1 < n - 1`) by `deltaC n` shifts the crossing index up by `1`:
`deltaC n * sigma i = sigma ⟨i.1 + 1, by omega⟩ * deltaC n`. -/
theorem deltaC_mul_sigma {n : ℕ} {i : Fin (n - 1)} (h : i.val + 1 < n - 1) :
    deltaC n * sigma i = sigma ⟨i.val + 1, by omega⟩ * deltaC n := by
  have hb := congrArg (ofBraid n) (torusBraid_mul_sigma h)
  simpa only [map_mul, ofBraid_sigma, ← deltaC_def] using hb

private lemma perm_conj_swap {α : Type*} [DecidableEq α] (p : Equiv.Perm α) (a b : α) :
    p * Equiv.swap a b * p⁻¹ = Equiv.swap (p a) (p b) := by
  ext x
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.swap_apply_def,
    Equiv.swap_apply_def]
  simp only [p.symm_apply_eq]
  split_ifs <;> first | rfl | exact p.apply_symm_apply x

private lemma perm_sq_conj {G : Type*} [Group G] (p x : G) :
    p ^ 2 * x * (p ^ 2)⁻¹ = p * (p * x * p⁻¹) * p⁻¹ := by
  rw [sq, mul_inv_rev]
  simp only [mul_assoc]

private lemma cyclicShiftPerm_inv_of_zero {n : ℕ} (hn : 0 < n) :
    (BraidGroup.cyclicShiftPerm n)⁻¹ ⟨0, hn⟩ = ⟨n - 1, by omega⟩ := by
  rcases n with _ | m
  · omega
  · rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
    have h0 : (⟨0, hn⟩ : Fin (m + 1)) = 0 := rfl
    have hlast : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp)
    rw [h0, hlast]
    exact (BraidGroup.cyclicShiftPerm_last m).symm

private lemma cyclicShiftPerm_inv_of_pos {n : ℕ} {k : Fin n} (hk : 0 < k.val) :
    (BraidGroup.cyclicShiftPerm n)⁻¹ k = ⟨k.val - 1, by omega⟩ := by
  rcases n with _ | m
  · exact k.elim0
  · rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
    have hcs := BraidGroup.cyclicShiftPerm_castSucc (⟨k.val - 1, by omega⟩ : Fin m)
    have hsucc : (⟨k.val - 1, by omega⟩ : Fin m).succ = k := Fin.ext (by dsimp; omega)
    rw [hsucc] at hcs
    exact hcs.symm

private lemma cyclicShiftPerm_inv_conj_transposition_zero {n : ℕ} (h : 0 < n - 1) :
    (BraidGroup.cyclicShiftPerm n)⁻¹ * BraidGroup.transposition ⟨0, h⟩ *
      ((BraidGroup.cyclicShiftPerm n)⁻¹)⁻¹ =
      Equiv.swap ⟨n - 1, by omega⟩ ⟨0, by omega⟩ := by
  rw [BraidGroup.transposition_eq_swap, perm_conj_swap]
  have h0 : BraidGroup.strand (n := n) ⟨0, h⟩ = ⟨0, by omega⟩ :=
    Fin.ext (BraidGroup.val_strand _)
  have h1 : BraidGroup.strandSucc (n := n) ⟨0, h⟩ = ⟨1, by omega⟩ :=
    Fin.ext (BraidGroup.val_strandSucc _)
  rw [h0, h1, cyclicShiftPerm_inv_of_zero, cyclicShiftPerm_inv_of_pos (Nat.zero_lt_one)]
  rfl

/-- Strand-permutation homomorphism `CylindricalBraidGroup n →* Equiv.Perm (Fin n)` sending
`sigma i` to `transposition i` and `zeta` to `(BraidGroup.cyclicShiftPerm n)⁻¹`. -/
def permHom (n : ℕ) : CylindricalBraidGroup n →* Equiv.Perm (Fin n) :=
  lift BraidGroup.transposition (BraidGroup.cyclicShiftPerm n)⁻¹
    (fun h ↦ BraidGroup.transposition_mul_transposition_comm (Or.inl (by omega)))
    (fun h ↦ BraidGroup.transposition_braid (Or.inl h))
    (fun {i j} hij ↦ by
      rw [BraidGroup.transposition_eq_swap, perm_conj_swap]
      have hsj : 0 < (BraidGroup.strand j).val := by simp [BraidGroup.val_strand]; omega
      have hssj : 0 < (BraidGroup.strandSucc j).val := by simp [BraidGroup.val_strandSucc]
      rw [cyclicShiftPerm_inv_of_pos hsj, cyclicShiftPerm_inv_of_pos hssj,
        BraidGroup.transposition_eq_swap]
      congr 1 <;> ext <;> simp [BraidGroup.val_strand, BraidGroup.val_strandSucc] <;> omega)
    (fun h ↦ by
      rw [perm_sq_conj, cyclicShiftPerm_inv_conj_transposition_zero h, perm_conj_swap,
        cyclicShiftPerm_inv_of_pos h, cyclicShiftPerm_inv_of_zero, BraidGroup.transposition_eq_swap]
      congr 1 <;> ext <;> simp [BraidGroup.val_strand, BraidGroup.val_strandSucc] <;> omega)
    (fun h ↦ by
      dsimp only
      rw [cyclicShiftPerm_inv_conj_transposition_zero (by omega), BraidGroup.transposition_eq_swap]
      have h0 : BraidGroup.strand (n := n) ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
        Fin.ext (BraidGroup.val_strand _)
      have h1 : BraidGroup.strandSucc (n := n) ⟨0, by omega⟩ = ⟨1, by omega⟩ :=
        Fin.ext (BraidGroup.val_strandSucc _)
      rw [h0, h1]
      exact swap_braid (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega)))
    (fun h {j} hj ↦ by
      dsimp only
      rw [cyclicShiftPerm_inv_conj_transposition_zero (by omega), BraidGroup.transposition_eq_swap]
      refine (Equiv.Perm.disjoint_swap_swap ?_).commute.eq
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, and_true,
        not_or, not_false_eq_true, Fin.ext_iff, BraidGroup.val_strand, BraidGroup.val_strandSucc]
      omega)

/-- Evaluating `permHom n` on `sigma i` gives `BraidGroup.transposition i`. -/
@[simp, grind =] theorem permHom_sigma {n : ℕ} (i : Fin (n - 1)) :
    permHom n (sigma i) = BraidGroup.transposition i := by
  rw [permHom, lift_sigma]

/-- Evaluating `permHom n` on `zeta` gives `(BraidGroup.cyclicShiftPerm n)⁻¹`. -/
@[simp, grind =] theorem permHom_zeta (n : ℕ) :
    permHom n zeta = (BraidGroup.cyclicShiftPerm n)⁻¹ := by
  rw [permHom, lift_zeta]

/-- Restricting `permHom n` along `ofBraid n` recovers `BraidGroup.permHom n`. -/
@[simp] theorem permHom_comp_ofBraid (n : ℕ) :
    (permHom n).comp (ofBraid n) = BraidGroup.permHom n :=
  BraidGroup.hom_ext fun i ↦ by
    rw [MonoidHom.comp_apply, ofBraid_sigma, permHom_sigma, BraidGroup.permHom_sigma]

/-- Evaluating `permHom n` on `ofBraid n b` gives `BraidGroup.permHom n b`. -/
@[simp, grind =] theorem permHom_ofBraid (n : ℕ) (b : BraidGroup n) :
    permHom n (ofBraid n b) = BraidGroup.permHom n b := by
  rw [← MonoidHom.comp_apply, permHom_comp_ofBraid]

/-- The pure cylindrical braid group $CPB_n = \ker(\mathrm{permHom}\;n) \trianglelefteq CB_n$. -/
def pureSubgroup (n : ℕ) : Subgroup (CylindricalBraidGroup n) := (permHom n).ker

/-- Normality of `pureSubgroup n` in `CylindricalBraidGroup n`. -/
instance instNormalPureSubgroup (n : ℕ) : (pureSubgroup n).Normal := (permHom n).normal_ker

/-- Membership in `pureSubgroup n` is triviality of the induced strand permutation. -/
@[simp, grind =] theorem mem_pureSubgroup_iff {n : ℕ} {w : CylindricalBraidGroup n} :
    w ∈ pureSubgroup n ↔ permHom n w = 1 := MonoidHom.mem_ker

/-- An Artin braid maps into `pureSubgroup n` under `ofBraid n` iff it belongs to
`BraidGroup.pureSubgroup n`. -/
theorem ofBraid_mem_pureSubgroup_iff {n : ℕ} {b : BraidGroup n} :
    ofBraid n b ∈ pureSubgroup n ↔ b ∈ BraidGroup.pureSubgroup n := by
  rw [mem_pureSubgroup_iff, permHom_ofBraid, BraidGroup.mem_pureSubgroup]

/-- Canonical restriction of `ofBraid n` to the pure braid subgroups
`BraidGroup.pureSubgroup n →* pureSubgroup n`. -/
def pureOfBraidHom (n : ℕ) : BraidGroup.pureSubgroup n →* pureSubgroup n where
  toFun b := ⟨ofBraid n b.val, ofBraid_mem_pureSubgroup_iff.mpr b.property⟩
  map_one' := Subtype.ext (map_one (ofBraid n))
  map_mul' a b := Subtype.ext (map_mul (ofBraid n) a.val b.val)

/-- Coercing `pureOfBraidHom n b` to `CylindricalBraidGroup n` equals `ofBraid n b.1`. -/
@[simp, grind =] theorem coe_pureOfBraidHom {n : ℕ} (b : BraidGroup.pureSubgroup n) :
    (pureOfBraidHom n b : CylindricalBraidGroup n) = ofBraid n b.val := (rfl)

end Homomorphisms

/-! ### 4. Weight Homomorphisms and Nontriviality Witnesses -/

section WeightsAndWitnesses

/-- The $\zeta$-exponent-sum homomorphism `CylindricalBraidGroup n →* Multiplicative ℤ` sending
each `sigma i` to `1` and `zeta` to `Multiplicative.ofAdd 1`. -/
def zetaWeight (n : ℕ) : CylindricalBraidGroup n →* Multiplicative ℤ :=
  lift (fun _ ↦ 1) (Multiplicative.ofAdd 1)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun _ ↦ by simp) (fun _ _ _ ↦ by simp)

/-- Evaluating `zetaWeight n` on `sigma i` gives `1`. -/
@[simp, grind =] theorem zetaWeight_sigma {n : ℕ} (i : Fin (n - 1)) :
    zetaWeight n (sigma i) = 1 := by
  rw [zetaWeight, lift_sigma]

/-- Evaluating `zetaWeight n` on `zeta` gives `Multiplicative.ofAdd 1`. -/
@[simp, grind =] theorem zetaWeight_zeta (n : ℕ) :
    zetaWeight n zeta = Multiplicative.ofAdd 1 := by
  rw [zetaWeight, lift_zeta]

/-- The $\sigma$-exponent-sum (writhe) homomorphism `CylindricalBraidGroup n →* Multiplicative ℤ`
sending each `sigma i` to `Multiplicative.ofAdd 1` and `zeta` to `1`. -/
def sigmaWeight (n : ℕ) : CylindricalBraidGroup n →* Multiplicative ℤ :=
  lift (fun _ ↦ Multiplicative.ofAdd 1) 1
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun _ ↦ by simp) (fun _ _ _ ↦ by simp)

/-- Evaluating `sigmaWeight n` on `sigma i` gives `Multiplicative.ofAdd 1`. -/
@[simp, grind =] theorem sigmaWeight_sigma {n : ℕ} (i : Fin (n - 1)) :
    sigmaWeight n (sigma i) = Multiplicative.ofAdd 1 := by
  rw [sigmaWeight, lift_sigma]

/-- Evaluating `sigmaWeight n` on `zeta` gives `1`. -/
@[simp, grind =] theorem sigmaWeight_zeta (n : ℕ) : sigmaWeight n zeta = 1 := by
  rw [sigmaWeight, lift_zeta]

/-- For every `n : ℕ` and nonzero integer `k`, `zeta ^ k ≠ 1` in `CylindricalBraidGroup n`. -/
theorem zeta_zpow_ne_one (n : ℕ) {k : ℤ} (hk : k ≠ 0) :
    (zeta : CylindricalBraidGroup n) ^ k ≠ 1 := by
  intro h
  have hw := congrArg (fun w ↦ Multiplicative.toAdd (zetaWeight n w)) h
  rw [map_zpow, zetaWeight_zeta, ← ofAdd_zsmul, smul_eq_mul, mul_one, toAdd_ofAdd, map_one,
    toAdd_one] at hw
  exact hk hw

/-- For every `n : ℕ`, the cyclic shift generator `zeta` is nontrivial in
`CylindricalBraidGroup n`. -/
theorem zeta_ne_one (n : ℕ) : (zeta : CylindricalBraidGroup n) ≠ 1 := by
  simpa using zeta_zpow_ne_one n one_ne_zero

/-- For every `n : ℕ`, the cyclic shift generator `zeta` has infinite order. -/
theorem orderOf_zeta (n : ℕ) : orderOf (zeta : CylindricalBraidGroup n) = 0 :=
  orderOf_eq_zero_iff'.mpr fun k hk h ↦
    zeta_zpow_ne_one n (Int.natCast_ne_zero.mpr hk.ne') (by simpa using h)

/-- Every classical crossing generator `sigma i` is nontrivial in `CylindricalBraidGroup n`. -/
theorem sigma_ne_one {n : ℕ} (i : Fin (n - 1)) : sigma i ≠ 1 := by
  intro h
  have hw := congrArg (fun w ↦ Multiplicative.toAdd (sigmaWeight n w)) h
  rw [sigmaWeight_sigma, toAdd_ofAdd, map_one, toAdd_one] at hw
  exact one_ne_zero hw

/-- Every classical crossing generator `sigma i` lies outside `pureSubgroup n`. -/
theorem sigma_not_mem_pureSubgroup {n : ℕ} (i : Fin (n - 1)) : sigma i ∉ pureSubgroup n := by
  intro h
  rw [← ofBraid_sigma, ofBraid_mem_pureSubgroup_iff] at h
  exact BraidGroup.sigma_not_mem_pureSubgroup i h

/-- For every `n : ℕ`, `zeta ^ n` belongs to `pureSubgroup n`. -/
theorem zeta_pow_mem_pureSubgroup (n : ℕ) :
    (zeta : CylindricalBraidGroup n) ^ n ∈ pureSubgroup n := by
  rw [mem_pureSubgroup_iff, map_pow, permHom_zeta, inv_pow,
    BraidGroup.cyclicShiftPerm_pow_self, inv_one]

/-- For every `n : ℕ`, `(zeta : CylindricalBraidGroup n)⁻¹ ^ n` belongs to `pureSubgroup n`. -/
theorem zeta_inv_pow_mem_pureSubgroup (n : ℕ) :
    (zeta : CylindricalBraidGroup n)⁻¹ ^ n ∈ pureSubgroup n := by
  rw [mem_pureSubgroup_iff, map_pow, map_inv, permHom_zeta, inv_inv,
    BraidGroup.cyclicShiftPerm_pow_self]

end WeightsAndWitnesses

end CylindricalBraidGroup

end KnotTheory
