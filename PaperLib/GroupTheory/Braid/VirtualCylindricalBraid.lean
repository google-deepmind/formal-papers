module

public import PaperLib.GroupTheory.Braid.CylindricalBraid

import Mathlib.Tactic.Group

/-!
# Virtual Cylindrical Braid Groups and Pure Virtual Cylindrical Braid Groups

This module defines the $n$-strand virtual cylindrical (annular) braid group
`KnotTheory.VirtualCylindricalBraidGroup n` ($VCB_n$) by its finite presentation on the classical
Artin crossings $\sigma_0, \dots, \sigma_{n-2}$, virtual crossings $\tau_0, \dots, \tau_{n-2}$,
and cyclic shift generator $\zeta$, subject to the classical cylindrical relations on
$(\sigma_i, \zeta)$, the virtual cylindrical relations on $(\tau_i, \zeta)$ (with $\tau_i^2 = 1$),
distant mixed commutation $\sigma_i \tau_j = \tau_j \sigma_i$ ($|i - j| \ge 2$), and the interior
mixed detour relation $\tau_i \tau_{i+1} \sigma_i = \sigma_{i+1} \tau_i \tau_{i+1}$.

We establish the universal property `lift`, generator induction and extensionality, defining and
derived relations (`mixed_detour_rev` and centrality of $\zeta^n$), canonical homomorphisms
`ofCylindrical` and `ofBraid`, virtual sweeps `tauAscSweep` and the virtual torus element `deltaV`
($\Delta_v = \tau_0 \cdots \tau_{n-2}$), the strand-permutation homomorphism `permHom` with
`permHom n (deltaV n) = cyclicShiftPerm n`, the pure subgroup `pureSubgroup n` containing
`deltaV n * zeta`, and the weights `zetaWeight` and `sigmaWeight` witnessing generator orders.

## Main declarations

- `KnotTheory.VirtualCylindricalBraidGen`, `KnotTheory.VirtualCylindricalBraidGroup.relSet`,
  `KnotTheory.VirtualCylindricalBraidGroup.relNormal`, `KnotTheory.VirtualCylindricalBraidGroup`,
  `KnotTheory.VirtualCylindricalBraidGroup.lift`, `KnotTheory.VirtualCylindricalBraidGroup.hom_ext`.
- `KnotTheory.VirtualCylindricalBraidGroup.mixed_detour`,
  `KnotTheory.VirtualCylindricalBraidGroup.mixed_detour_rev`,
  `KnotTheory.VirtualCylindricalBraidGroup.zeta_pow_commute_sigma`,
  `KnotTheory.VirtualCylindricalBraidGroup.zeta_pow_commute_tau`,
  `KnotTheory.VirtualCylindricalBraidGroup.zeta_pow_mem_center`.
- `KnotTheory.VirtualCylindricalBraidGroup.ofCylindrical`,
  `KnotTheory.VirtualCylindricalBraidGroup.ofBraid`,
  `KnotTheory.VirtualCylindricalBraidGroup.deltaV`,
  `KnotTheory.VirtualCylindricalBraidGroup.permHom`,
  `KnotTheory.VirtualCylindricalBraidGroup.permHom_deltaV`,
  `KnotTheory.VirtualCylindricalBraidGroup.pureSubgroup`,
  `KnotTheory.VirtualCylindricalBraidGroup.deltaV_mul_zeta_mem_pureSubgroup`,
  `KnotTheory.VirtualCylindricalBraidGroup.zetaWeight`,
  `KnotTheory.VirtualCylindricalBraidGroup.sigmaWeight`,
  `KnotTheory.VirtualCylindricalBraidGroup.zeta_ne_one`,
  `KnotTheory.VirtualCylindricalBraidGroup.sigma_ne_one`,
  `KnotTheory.VirtualCylindricalBraidGroup.tau_ne_one`.

## References

* Yangzhou Liu, *The nontrivial kernel of Manturov-Nikonov map from classical braids to virtual
  braids*, arXiv:2603.26851 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace KnotTheory

open TauCeti

/-- Generators of the $n$-strand virtual cylindrical braid group: classical Artin crossings
`sigma i`, virtual crossings `tau i` (`i : Fin (n - 1)`), and the cyclic shift generator `zeta`. -/
inductive VirtualCylindricalBraidGen (n : ℕ) : Type
  | /-- Classical Artin braid crossing generator $\sigma_i$. -/
    sigma (i : Fin (n - 1))
  | /-- Virtual braid crossing generator $\tau_i$. -/
    tau (i : Fin (n - 1))
  | /-- Cyclic annular shift generator $\zeta$. -/
    zeta
  deriving DecidableEq

namespace VirtualCylindricalBraidGroup

/-! ### 1. Presentation, Generators, and Universal Property -/

section Presentation

/-- Defining relator set of the $n$-strand virtual cylindrical braid group $VCB_n$, comprising the
classical cylindrical braid relations on $(\sigma_i, \zeta)$, the virtual cylindrical relations on
$(\tau_i, \zeta)$, distant mixed commutation, and the interior mixed detour relation. -/
def relSet (n : ℕ) : Set (FreeGroup (VirtualCylindricalBraidGen n)) :=
  let s : Fin (n - 1) → FreeGroup (VirtualCylindricalBraidGen n) := fun i ↦ FreeGroup.of (.sigma i)
  let t : Fin (n - 1) → FreeGroup (VirtualCylindricalBraidGen n) := fun i ↦ FreeGroup.of (.tau i)
  let z : FreeGroup (VirtualCylindricalBraidGen n) := FreeGroup.of .zeta
  { x | (∃ i j : Fin (n - 1), i.val + 1 < j.val ∧ x = s i * s j * (s j * s i)⁻¹) ∨
        (∃ i j : Fin (n - 1), i.val + 1 = j.val ∧ x = s i * s j * s i * (s j * s i * s j)⁻¹) ∨
        (∃ i j : Fin (n - 1), i.val + 1 = j.val ∧ x = z * s j * z⁻¹ * (s i)⁻¹) ∨
        (∃ h : 0 < n - 1, x = z ^ 2 * s ⟨0, h⟩ * (z ^ 2)⁻¹ * (s ⟨n - 2, by omega⟩)⁻¹) ∨
        (∃ h : 1 < n - 1,
          let sl := z * s ⟨0, by omega⟩ * z⁻¹
          x = sl * s ⟨0, by omega⟩ * sl * (s ⟨0, by omega⟩ * sl * s ⟨0, by omega⟩)⁻¹) ∨
        (∃ (h : 2 < n - 1) (j : Fin (n - 1)), 1 ≤ j.val ∧ j.val ≤ n - 3 ∧
          let sl := z * s ⟨0, by omega⟩ * z⁻¹
          x = sl * s j * (s j * sl)⁻¹) ∨
        (∃ i : Fin (n - 1), x = t i * t i) ∨
        (∃ i j : Fin (n - 1), i.val + 1 < j.val ∧ x = t i * t j * (t j * t i)⁻¹) ∨
        (∃ i j : Fin (n - 1), i.val + 1 = j.val ∧ x = t i * t j * t i * (t j * t i * t j)⁻¹) ∨
        (∃ i j : Fin (n - 1), i.val + 1 = j.val ∧ x = z * t j * z⁻¹ * (t i)⁻¹) ∨
        (∃ h : 0 < n - 1, x = z ^ 2 * t ⟨0, h⟩ * (z ^ 2)⁻¹ * (t ⟨n - 2, by omega⟩)⁻¹) ∨
        (∃ h : 1 < n - 1,
          let tl := z * t ⟨0, by omega⟩ * z⁻¹
          x = tl * t ⟨0, by omega⟩ * tl * (t ⟨0, by omega⟩ * tl * t ⟨0, by omega⟩)⁻¹) ∨
        (∃ (h : 2 < n - 1) (j : Fin (n - 1)), 1 ≤ j.val ∧ j.val ≤ n - 3 ∧
          let tl := z * t ⟨0, by omega⟩ * z⁻¹
          x = tl * t j * (t j * tl)⁻¹) ∨
        (∃ i j : Fin (n - 1), (i.val + 1 < j.val ∨ j.val + 1 < i.val) ∧
          x = s i * t j * (t j * s i)⁻¹) ∨
        (∃ i j : Fin (n - 1), i.val + 1 = j.val ∧ x = t i * t j * s i * (s j * t i * t j)⁻¹) }

/-- Normal closure of `relSet n` in `FreeGroup (VirtualCylindricalBraidGen n)`. -/
def relNormal (n : ℕ) : Subgroup (FreeGroup (VirtualCylindricalBraidGen n)) :=
  Subgroup.normalClosure (relSet n)

lemma relNormal_def (n : ℕ) : relNormal n = Subgroup.normalClosure (relSet n) := (rfl)

/-- Normality of `relNormal n` in `FreeGroup (VirtualCylindricalBraidGen n)`. -/
instance instNormalRelNormal (n : ℕ) : (relNormal n).Normal := Subgroup.normalClosure_normal

end Presentation
end VirtualCylindricalBraidGroup

/-- The $n$-strand virtual cylindrical (annular) braid group $VCB_n$, defined as the quotient of
`FreeGroup (VirtualCylindricalBraidGen n)` by `VirtualCylindricalBraidGroup.relNormal n`. -/
abbrev VirtualCylindricalBraidGroup (n : ℕ) : Type :=
  FreeGroup (VirtualCylindricalBraidGen n) ⧸ VirtualCylindricalBraidGroup.relNormal n

namespace VirtualCylindricalBraidGroup

section Basic

/-- Canonical quotient homomorphism into `VirtualCylindricalBraidGroup n`. -/
def mk (n : ℕ) : FreeGroup (VirtualCylindricalBraidGen n) →* VirtualCylindricalBraidGroup n :=
  QuotientGroup.mk' (relNormal n)

lemma mk_def (n : ℕ) : mk n = QuotientGroup.mk' (relNormal n) := (rfl)

/-- The quotient projection `mk n` is surjective. -/
theorem mk_surjective (n : ℕ) : Function.Surjective (mk n) :=
  QuotientGroup.mk'_surjective (relNormal n)

/-- Kernel characterization of `mk n` via `relNormal n`. -/
theorem mk_eq_one_iff {n : ℕ} {x : FreeGroup (VirtualCylindricalBraidGen n)} :
    mk n x = 1 ↔ x ∈ relNormal n := QuotientGroup.eq_one_iff x

/-- Quotient induction principle for `VirtualCylindricalBraidGroup n` via `mk n`. -/
@[induction_eliminator]
theorem induction_on {n : ℕ} {P : VirtualCylindricalBraidGroup n → Prop}
    (w : VirtualCylindricalBraidGroup n)
    (h : ∀ x : FreeGroup (VirtualCylindricalBraidGen n), P (mk n x)) : P w :=
  Quotient.inductionOn w h

/-- The `i`-th classical Artin crossing generator $\sigma_i \in VCB_n$. -/
def sigma {n : ℕ} (i : Fin (n - 1)) : VirtualCylindricalBraidGroup n :=
  mk n (FreeGroup.of (.sigma i))

lemma sigma_def {n : ℕ} (i : Fin (n - 1)) : sigma i = mk n (FreeGroup.of (.sigma i)) := (rfl)

/-- The `i`-th virtual crossing generator $\tau_i \in VCB_n$. -/
def tau {n : ℕ} (i : Fin (n - 1)) : VirtualCylindricalBraidGroup n :=
  mk n (FreeGroup.of (.tau i))

lemma tau_def {n : ℕ} (i : Fin (n - 1)) : tau i = mk n (FreeGroup.of (.tau i)) := (rfl)

/-- The cyclic shift generator $\zeta \in VCB_n$. -/
def zeta {n : ℕ} : VirtualCylindricalBraidGroup n := mk n (FreeGroup.of .zeta)

lemma zeta_def {n : ℕ} : (zeta : VirtualCylindricalBraidGroup n) = mk n (FreeGroup.of .zeta) :=
  (rfl)

/-- The wrap-around classical crossing $\sigma_{\mathrm{last}} = \zeta \sigma_0 \zeta^{-1}$
(`2 ≤ n`). -/
def sigmaLast {n : ℕ} (hn : 2 ≤ n) : VirtualCylindricalBraidGroup n :=
  zeta * sigma ⟨0, by omega⟩ * zeta⁻¹

lemma sigmaLast_def {n : ℕ} (hn : 2 ≤ n) :
    sigmaLast hn = zeta * sigma ⟨0, by omega⟩ * zeta⁻¹ := (rfl)

/-- The wrap-around virtual crossing $\tau_{\mathrm{last}} = \zeta \tau_0 \zeta^{-1}$ (`2 ≤ n`). -/
def tauLast {n : ℕ} (hn : 2 ≤ n) : VirtualCylindricalBraidGroup n :=
  zeta * tau ⟨0, by omega⟩ * zeta⁻¹

lemma tauLast_def {n : ℕ} (hn : 2 ≤ n) :
    tauLast hn = zeta * tau ⟨0, by omega⟩ * zeta⁻¹ := (rfl)

/-- Generator induction principle for `VirtualCylindricalBraidGroup n`. -/
theorem gen_induction_on {n : ℕ} {P : VirtualCylindricalBraidGroup n → Prop}
    (w : VirtualCylindricalBraidGroup n) (one : P 1)
    (sigma : ∀ i : Fin (n - 1), P (VirtualCylindricalBraidGroup.sigma i))
    (tau : ∀ i : Fin (n - 1), P (VirtualCylindricalBraidGroup.tau i))
    (zeta : P VirtualCylindricalBraidGroup.zeta)
    (mul : ∀ a b : VirtualCylindricalBraidGroup n, P a → P b → P (a * b))
    (inv : ∀ a : VirtualCylindricalBraidGroup n, P a → P a⁻¹) : P w := by
  induction w with | h x =>
  induction x using FreeGroup.induction_on with
  | one => simpa only [map_one] using one
  | of g => cases g with | sigma i => exact sigma i | tau i => exact tau i | zeta => exact zeta
  | inv_of g =>
    rw [map_inv]
    cases g with
    | sigma i => exact inv _ (sigma i) | tau i => exact inv _ (tau i) | zeta => exact inv _ zeta
  | mul a b ha hb => rw [map_mul]; exact mul _ _ ha hb

/-- Universal property of `VirtualCylindricalBraidGroup n`: families `fs ft : Fin (n - 1) → G` and
`fz : G` satisfying the fifteen defining relation families induce `VCB_n →* G`. -/
def lift {n : ℕ} {G : Type*} [Group G] (fs ft : Fin (n - 1) → G) (fz : G)
    (hss_comm : ∀ {i j : Fin (n - 1)}, i.val + 1 < j.val → fs i * fs j = fs j * fs i)
    (hss_braid : ∀ {i j : Fin (n - 1)}, i.val + 1 = j.val → fs i * fs j * fs i = fs j * fs i * fs j)
    (hzs_shift : ∀ {i j : Fin (n - 1)}, i.val + 1 = j.val → fz * fs j * fz⁻¹ = fs i)
    (hzs_wrap : ∀ h : 0 < n - 1, fz ^ 2 * fs ⟨0, h⟩ * (fz ^ 2)⁻¹ = fs ⟨n - 2, by omega⟩)
    (hsl_braid : ∀ h : 1 < n - 1, let sl := fz * fs ⟨0, by omega⟩ * fz⁻¹
      sl * fs ⟨0, by omega⟩ * sl = fs ⟨0, by omega⟩ * sl * fs ⟨0, by omega⟩)
    (hsl_comm : ∀ (h : 2 < n - 1) {j : Fin (n - 1)}, 1 ≤ j.val ∧ j.val ≤ n - 3 →
      let sl := fz * fs ⟨0, by omega⟩ * fz⁻¹; sl * fs j = fs j * sl)
    (htt_inv : ∀ i : Fin (n - 1), ft i * ft i = 1)
    (htt_comm : ∀ {i j : Fin (n - 1)}, i.val + 1 < j.val → ft i * ft j = ft j * ft i)
    (htt_braid : ∀ {i j : Fin (n - 1)}, i.val + 1 = j.val → ft i * ft j * ft i = ft j * ft i * ft j)
    (hzt_shift : ∀ {i j : Fin (n - 1)}, i.val + 1 = j.val → fz * ft j * fz⁻¹ = ft i)
    (hzt_wrap : ∀ h : 0 < n - 1, fz ^ 2 * ft ⟨0, h⟩ * (fz ^ 2)⁻¹ = ft ⟨n - 2, by omega⟩)
    (htl_braid : ∀ h : 1 < n - 1, let tl := fz * ft ⟨0, by omega⟩ * fz⁻¹
      tl * ft ⟨0, by omega⟩ * tl = ft ⟨0, by omega⟩ * tl * ft ⟨0, by omega⟩)
    (htl_comm : ∀ (h : 2 < n - 1) {j : Fin (n - 1)}, 1 ≤ j.val ∧ j.val ≤ n - 3 →
      let tl := fz * ft ⟨0, by omega⟩ * fz⁻¹; tl * ft j = ft j * tl)
    (hst_comm : ∀ {i j : Fin (n - 1)}, i.val + 1 < j.val ∨ j.val + 1 < i.val →
        fs i * ft j = ft j * fs i)
    (hmixed : ∀ {i j : Fin (n - 1)}, i.val + 1 = j.val → ft i * ft j * fs i = fs j * ft i * ft j) :
    VirtualCylindricalBraidGroup n →* G :=
  let φ : FreeGroup (VirtualCylindricalBraidGen n) →* G :=
    FreeGroup.lift fun g ↦ match g with | .sigma i => fs i | .tau i => ft i | .zeta => fz
  QuotientGroup.lift (relNormal n) φ fun x hx ↦ by
    refine Subgroup.normalClosure_le_normal (fun y hy ↦ ?_) hx
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    rcases hy with ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ |
      ⟨h, j, hj1, hj2, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ |
      ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, j, hj1, hj2, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ <;>
      simp only [φ, map_mul, map_inv, map_pow, FreeGroup.lift_apply_of] <;>
      first
      | exact htt_inv i
      | exact mul_inv_eq_one.mpr (by first
          | exact hss_comm hij | exact hss_braid hij | exact hzs_shift hij | exact hzs_wrap h
          | exact hsl_braid h | exact hsl_comm h ⟨hj1, hj2⟩ | exact htt_comm hij
          | exact htt_braid hij | exact hzt_shift hij | exact hzt_wrap h | exact htl_braid h
          | exact htl_comm h ⟨hj1, hj2⟩ | exact hst_comm hij | exact hmixed hij)

@[simp, grind =] theorem lift_mk {n : ℕ} {G : Type*} [Group G] (fs ft : Fin (n - 1) → G) (fz : G)
    (h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15)
    (x : FreeGroup (VirtualCylindricalBraidGen n)) :
    lift fs ft fz h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 (mk n x) =
      FreeGroup.lift
        (fun g ↦ match g with | .sigma i => fs i | .tau i => ft i | .zeta => fz) x := (rfl)

@[simp, grind =] theorem lift_sigma {n : ℕ} {G : Type*} [Group G] (fs ft : Fin (n - 1) → G)
    (fz : G) (h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15) (i : Fin (n - 1)) :
    lift fs ft fz h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 (sigma i) = fs i := by
  rw [sigma_def, lift_mk, FreeGroup.lift_apply_of]

@[simp, grind =] theorem lift_tau {n : ℕ} {G : Type*} [Group G] (fs ft : Fin (n - 1) → G) (fz : G)
    (h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15) (i : Fin (n - 1)) :
    lift fs ft fz h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 (tau i) = ft i := by
  rw [tau_def, lift_mk, FreeGroup.lift_apply_of]

@[simp, grind =] theorem lift_zeta {n : ℕ} {G : Type*} [Group G] (fs ft : Fin (n - 1) → G) (fz : G)
    (h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15) :
    lift fs ft fz h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 zeta = fz := by
  rw [zeta_def, lift_mk, FreeGroup.lift_apply_of]

/-- Homomorphisms out of `VirtualCylindricalBraidGroup n` are determined by `sigma`, `tau`, and
`zeta`. -/
@[ext] theorem hom_ext {n : ℕ} {G : Type*} [Group G]
    {φ ψ : VirtualCylindricalBraidGroup n →* G}
    (hs : ∀ i : Fin (n - 1), φ (sigma i) = ψ (sigma i))
    (ht : ∀ i : Fin (n - 1), φ (tau i) = ψ (tau i))
    (hz : φ zeta = ψ zeta) : φ = ψ :=
  MonoidHom.ext fun w ↦ by induction w using gen_induction_on <;> simp_all

private lemma eq_one_of_mem_relSet {n : ℕ} {x : FreeGroup (VirtualCylindricalBraidGen n)}
    (h : x ∈ relSet n) : mk n x = 1 :=
  mk_eq_one_iff.mpr (Subgroup.subset_normalClosure h)

private lemma eq_of_mul_inv_mem_relSet {n : ℕ} {a b : FreeGroup (VirtualCylindricalBraidGen n)}
    (h : a * b⁻¹ ∈ relSet n) : mk n a = mk n b := by
  apply eq_of_mul_inv_eq_one; rw [← map_inv, ← map_mul]; exact eq_one_of_mem_relSet h

/-! ### 2. Defining Relations, Reverse Mixed Detour, and Centrality of `zeta ^ n` -/

/-- Distant classical crossings commute in `VirtualCylindricalBraidGroup n`. -/
theorem sigma_mul_sigma_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) : sigma i * sigma j = sigma j * sigma i :=
  h.elim (fun hij ↦ eq_of_mul_inv_mem_relSet (.inl ⟨i, j, by omega, rfl⟩))
    (fun hji ↦ (eq_of_mul_inv_mem_relSet (.inl ⟨j, i, by omega, rfl⟩)).symm)

/-- Adjacent classical crossings satisfy the Artin braid relation. -/
theorem sigma_braid {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    sigma i * sigma j * sigma i = sigma j * sigma i * sigma j :=
  h.elim (fun hij ↦ eq_of_mul_inv_mem_relSet (.inr (.inl ⟨i, j, hij, rfl⟩)))
    (fun hji ↦ (eq_of_mul_inv_mem_relSet (.inr (.inl ⟨j, i, hji, rfl⟩))).symm)

/-- Classical interior shift relation $\zeta \sigma_j \zeta^{-1} = \sigma_i$ (`i.1 + 1 = j.1`). -/
theorem zeta_mul_sigma_mul_zeta_inv {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    zeta * sigma j * zeta⁻¹ = sigma i := by
  simpa only [map_mul, map_inv, ← sigma_def, ← zeta_def] using
    eq_of_mul_inv_mem_relSet (.inr (.inr (.inl ⟨i, j, h, rfl⟩)))

/-- Inverse classical interior shift relation $\zeta^{-1} \sigma_i \zeta = \sigma_j$. -/
theorem zeta_inv_mul_sigma_mul_zeta {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    zeta⁻¹ * sigma i * zeta = sigma j := by rw [← zeta_mul_sigma_mul_zeta_inv h]; group

/-- Classical wrap-around shift relation $\zeta^2 \sigma_0 \zeta^{-2} = \sigma_{n-2}$. -/
theorem zeta_sq_mul_sigma_zero_mul_zeta_sq_inv {n : ℕ} (h : 0 < n - 1) :
    zeta ^ 2 * sigma ⟨0, h⟩ * (zeta ^ 2)⁻¹ = sigma ⟨n - 2, by omega⟩ := by
  simpa only [map_mul, map_inv, map_pow, ← sigma_def, ← zeta_def] using
    eq_of_mul_inv_mem_relSet (.inr (.inr (.inr (.inl ⟨h, rfl⟩))))

/-- Circular adjacent braid relation between `sigmaLast` and `sigma 0` for `3 ≤ n`. -/
theorem sigmaLast_braid {n : ℕ} (hn : 3 ≤ n) :
    sigmaLast (n := n) (by omega) * sigma ⟨0, by omega⟩ * sigmaLast (n := n) (by omega) =
      sigma ⟨0, by omega⟩ * sigmaLast (n := n) (by omega) * sigma ⟨0, by omega⟩ := by
  simpa only [map_mul, map_inv, ← sigma_def, ← zeta_def,
    ← sigmaLast_def (n := n) (by omega : 2 ≤ n)] using
    eq_of_mul_inv_mem_relSet (n := n) (.inr (.inr (.inr (.inr (.inl ⟨by omega, rfl⟩)))))

/-- Circular distant commutation between `sigmaLast` and `sigma j` (`1 ≤ j.1 ≤ n - 3`). -/
theorem sigmaLast_mul_sigma_comm {n : ℕ} (hn : 4 ≤ n) {j : Fin (n - 1)}
    (hj : 1 ≤ j.val ∧ j.val ≤ n - 3) :
    sigmaLast (n := n) (by omega) * sigma j = sigma j * sigmaLast (n := n) (by omega) := by
  simpa only [map_mul, map_inv, ← sigma_def, ← zeta_def,
    ← sigmaLast_def (n := n) (by omega : 2 ≤ n)] using eq_of_mul_inv_mem_relSet (n := n)
      (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, j, hj.1, hj.2, rfl⟩))))))

/-- Every virtual crossing generator `tau i` is an involution: `tau i * tau i = 1`. -/
@[simp, grind =] theorem tau_mul_self {n : ℕ} (i : Fin (n - 1)) : tau i * tau i = 1 := by
  simpa only [map_mul, ← tau_def] using
    eq_one_of_mem_relSet (n := n) (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, rfl⟩)))))))

@[simp, grind =] theorem tau_inv {n : ℕ} (i : Fin (n - 1)) : (tau i)⁻¹ = tau i :=
  inv_eq_of_mul_eq_one_right (tau_mul_self i)

@[simp, grind =] theorem tau_sq {n : ℕ} (i : Fin (n - 1)) : tau i ^ 2 = 1 := by
  rw [sq, tau_mul_self]

/-- Distant virtual crossings commute in `VirtualCylindricalBraidGroup n`. -/
theorem tau_mul_tau_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) : tau i * tau j = tau j * tau i :=
  h.elim (fun hij ↦ eq_of_mul_inv_mem_relSet
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, j, by omega, rfl⟩)))))))))
    (fun hji ↦ (eq_of_mul_inv_mem_relSet
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨j, i, by omega, rfl⟩))))))))).symm)

/-- Adjacent virtual crossings satisfy the symmetric-group braid relation. -/
theorem tau_braid {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    tau i * tau j * tau i = tau j * tau i * tau j :=
  h.elim (fun hij ↦ eq_of_mul_inv_mem_relSet
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, j, hij, rfl⟩))))))))))
    (fun hji ↦ (eq_of_mul_inv_mem_relSet
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨j, i, hji, rfl⟩)))))))))).symm)

/-- Virtual interior shift relation $\zeta \tau_j \zeta^{-1} = \tau_i$ (`i.1 + 1 = j.1`). -/
theorem zeta_mul_tau_mul_zeta_inv {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    zeta * tau j * zeta⁻¹ = tau i := by
  simpa only [map_mul, map_inv, ← tau_def, ← zeta_def] using eq_of_mul_inv_mem_relSet
    (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, j, h, rfl⟩))))))))))

/-- Inverse virtual interior shift relation $\zeta^{-1} \tau_i \zeta = \tau_j$. -/
theorem zeta_inv_mul_tau_mul_zeta {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    zeta⁻¹ * tau i * zeta = tau j := by rw [← zeta_mul_tau_mul_zeta_inv h]; group

/-- Virtual wrap-around shift relation $\zeta^2 \tau_0 \zeta^{-2} = \tau_{n-2}$. -/
theorem zeta_sq_mul_tau_zero_mul_zeta_sq_inv {n : ℕ} (h : 0 < n - 1) :
    zeta ^ 2 * tau ⟨0, h⟩ * (zeta ^ 2)⁻¹ = tau ⟨n - 2, by omega⟩ := by
  simpa only [map_mul, map_inv, map_pow, ← tau_def, ← zeta_def] using eq_of_mul_inv_mem_relSet
    (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨h, rfl⟩)))))))))))

/-- The wrap-around virtual crossing `tauLast hn` is an involution. -/
@[simp, grind =] theorem tauLast_mul_self {n : ℕ} (hn : 2 ≤ n) :
    tauLast hn * tauLast hn = 1 := by
  calc
    tauLast hn * tauLast hn = zeta * (tau ⟨0, by omega⟩ * tau ⟨0, by omega⟩) * zeta⁻¹ := by
      rw [tauLast_def]; group
    _ = 1 := by rw [tau_mul_self]; group

/-- Circular adjacent virtual braid relation between `tauLast` and `tau 0` for `3 ≤ n`. -/
theorem tauLast_braid {n : ℕ} (hn : 3 ≤ n) :
    tauLast (n := n) (by omega) * tau ⟨0, by omega⟩ * tauLast (n := n) (by omega) =
      tau ⟨0, by omega⟩ * tauLast (n := n) (by omega) * tau ⟨0, by omega⟩ := by
  simpa only [map_mul, map_inv, ← tau_def, ← zeta_def,
    ← tauLast_def (n := n) (by omega : 2 ≤ n)] using eq_of_mul_inv_mem_relSet (n := n)
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        (.inl ⟨by omega, rfl⟩))))))))))))

/-- Circular distant virtual commutation between `tauLast` and `tau j` (`1 ≤ j.1 ≤ n - 3`). -/
theorem tauLast_mul_tau_comm {n : ℕ} (hn : 4 ≤ n) {j : Fin (n - 1)}
    (hj : 1 ≤ j.val ∧ j.val ≤ n - 3) :
    tauLast (n := n) (by omega) * tau j = tau j * tauLast (n := n) (by omega) := by
  simpa only [map_mul, map_inv, ← tau_def, ← zeta_def,
    ← tauLast_def (n := n) (by omega : 2 ≤ n)] using eq_of_mul_inv_mem_relSet (n := n)
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        (.inl ⟨by omega, j, hj.1, hj.2, rfl⟩)))))))))))))

/-- Distant classical and virtual crossings commute in `VirtualCylindricalBraidGroup n`. -/
theorem sigma_mul_tau_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) : sigma i * tau j = tau j * sigma i :=
  eq_of_mul_inv_mem_relSet (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
    (.inr (.inr (.inl ⟨i, j, by omega, rfl⟩))))))))))))))

/-- Symmetric distant commutation `tau i * sigma j = sigma j * tau i` for `|i - j| ≥ 2`. -/
theorem tau_mul_sigma_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) : tau i * sigma j = sigma j * tau i :=
  (sigma_mul_tau_comm h.symm).symm

/-- Interior mixed detour relation `tau i * tau j * sigma i = sigma j * tau i * tau j`. -/
theorem mixed_detour {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    tau i * tau j * sigma i = sigma j * tau i * tau j :=
  eq_of_mul_inv_mem_relSet (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
    (.inr (.inr (.inr ⟨i, j, h, rfl⟩))))))))))))))

/-- Reverse interior mixed detour relation `tau j * tau i * sigma j = sigma i * tau j * tau i`. -/
theorem mixed_detour_rev {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    tau j * tau i * sigma j = sigma i * tau j * tau i := by
  have hm : (tau (n := n) i)⁻¹ * (tau j)⁻¹ * sigma i = sigma j * (tau i)⁻¹ * (tau j)⁻¹ := by
    simpa only [tau_inv] using mixed_detour (n := n) h
  calc
    tau j * tau i * sigma j
        = tau j * tau i * ((sigma j * (tau i)⁻¹ * (tau j)⁻¹) * tau j * tau i) := by group
    _ = tau j * tau i * (((tau i)⁻¹ * (tau j)⁻¹ * sigma i) * tau j * tau i) := by rw [hm]
    _ = sigma i * tau j * tau i := by group

private lemma zeta_pow_mul_gen_mul_zeta_pow_inv {n : ℕ}
    (f : Fin (n - 1) → VirtualCylindricalBraidGroup n)
    (hshift : ∀ {i j : Fin (n - 1)}, i.val + 1 = j.val → zeta * f j * zeta⁻¹ = f i)
    (r k : ℕ) (hk : k < n - 1) (hr : r ≤ k) :
    zeta ^ r * f ⟨k, hk⟩ * (zeta ^ r)⁻¹ = f ⟨k - r, by omega⟩ := by
  induction r generalizing k with
  | zero => simp
  | succ r ih =>
    have h1 := hshift (i := ⟨k - 1, by omega⟩) (j := ⟨k, hk⟩) (by dsimp; omega)
    calc
      zeta ^ (r + 1) * f ⟨k, hk⟩ * (zeta ^ (r + 1))⁻¹
          = zeta ^ r * (zeta * f ⟨k, hk⟩ * zeta⁻¹) * (zeta ^ r)⁻¹ := by rw [pow_succ]; group
      _ = f ⟨k - 1 - r, by omega⟩ := by rw [h1, ih (k - 1) (by omega) (by omega)]
      _ = f ⟨k - (r + 1), by omega⟩ := congrArg f (Fin.ext (by dsimp; omega))

private lemma zeta_pow_commute_of_shift {n : ℕ}
    (f : Fin (n - 1) → VirtualCylindricalBraidGroup n)
    (hshift : ∀ {i j : Fin (n - 1)}, i.val + 1 = j.val → zeta * f j * zeta⁻¹ = f i)
    (hwrap : ∀ h : 0 < n - 1, zeta ^ 2 * f ⟨0, h⟩ * (zeta ^ 2)⁻¹ = f ⟨n - 2, by omega⟩)
    (i : Fin (n - 1)) : Commute (zeta ^ n) (f i) := by
  have hi : i.val < n - 1 := i.isLt
  have hn0 : 0 < n - 1 := by omega
  have h1 : (zeta (n := n)) ^ i.val * f i * (zeta ^ i.val)⁻¹ = f ⟨0, hn0⟩ := by
    simpa [Fin.ext_iff] using zeta_pow_mul_gen_mul_zeta_pow_inv f hshift i.val i.val hi le_rfl
  have h3 : (zeta (n := n)) ^ (n - 2 - i.val) * f ⟨n - 2, by omega⟩ *
      (zeta ^ (n - 2 - i.val))⁻¹ = f i := by
    convert zeta_pow_mul_gen_mul_zeta_pow_inv f hshift (n - 2 - i.val) (n - 2) (by omega)
      (by omega) using 2
    exact Fin.ext (by dsimp; omega)
  have hzpow : (zeta (n := n)) ^ n = zeta ^ (n - 2 - i.val) * zeta ^ 2 * zeta ^ i.val := by
    rw [congrArg ((zeta (n := n)) ^ ·) (by omega : n = n - 2 - i.val + 2 + i.val), pow_add, pow_add]
  refine mul_inv_eq_iff_eq_mul.mp ?_
  calc
    zeta ^ n * f i * (zeta ^ n)⁻¹
        = zeta ^ (n - 2 - i.val) * (zeta ^ 2 * (zeta ^ i.val * f i * (zeta ^ i.val)⁻¹) *
            (zeta ^ 2)⁻¹) * (zeta ^ (n - 2 - i.val))⁻¹ := by rw [hzpow]; group
    _ = f i := by rw [h1, hwrap hn0, h3]

/-- The `n`-th power `zeta ^ n` commutes with every classical generator `sigma i`. -/
theorem zeta_pow_commute_sigma {n : ℕ} (i : Fin (n - 1)) : Commute (zeta ^ n) (sigma i) :=
  zeta_pow_commute_of_shift sigma (fun h ↦ zeta_mul_sigma_mul_zeta_inv h)
    zeta_sq_mul_sigma_zero_mul_zeta_sq_inv i

/-- The `n`-th power `zeta ^ n` commutes with every virtual generator `tau i`. -/
theorem zeta_pow_commute_tau {n : ℕ} (i : Fin (n - 1)) : Commute (zeta ^ n) (tau i) :=
  zeta_pow_commute_of_shift tau (fun h ↦ zeta_mul_tau_mul_zeta_inv h)
    zeta_sq_mul_tau_zero_mul_zeta_sq_inv i

/-- For every `n : ℕ`, `zeta ^ n` lies in `Subgroup.center (VirtualCylindricalBraidGroup n)`. -/
theorem zeta_pow_mem_center (n : ℕ) :
    (zeta : VirtualCylindricalBraidGroup n) ^ n ∈
      Subgroup.center (VirtualCylindricalBraidGroup n) :=
  Subgroup.mem_center_iff.mpr fun w ↦ Commute.eq <| by
    induction w using gen_induction_on with
    | one => exact Commute.one_left _
    | sigma i => exact (zeta_pow_commute_sigma i).symm
    | tau i => exact (zeta_pow_commute_tau i).symm
    | zeta => exact (Commute.refl _).pow_right n
    | mul _ _ ha hb => exact ha.mul_left hb
    | inv _ ha => exact ha.inv_left

end Basic

/-! ### 3. Canonical Homomorphisms, Virtual Sweeps, Pure Subgroup, and Weights -/

section Structure

/-- Canonical homomorphism `CylindricalBraidGroup n →* VirtualCylindricalBraidGroup n`. -/
def ofCylindrical (n : ℕ) : CylindricalBraidGroup n →* VirtualCylindricalBraidGroup n :=
  CylindricalBraidGroup.lift sigma zeta
    (fun h ↦ sigma_mul_sigma_comm (Or.inl (by omega))) (fun h ↦ sigma_braid (Or.inl h))
    (fun h ↦ zeta_mul_sigma_mul_zeta_inv h) zeta_sq_mul_sigma_zero_mul_zeta_sq_inv
    (fun _ ↦ by simpa only [← sigmaLast_def (n := n) (by omega)] using sigmaLast_braid (by omega))
    (fun _ {_} hj ↦ by
      simpa only [← sigmaLast_def (n := n) (by omega)] using
        sigmaLast_mul_sigma_comm (by omega) hj)

@[simp, grind =] theorem ofCylindrical_sigma {n : ℕ} (i : Fin (n - 1)) :
    ofCylindrical n (CylindricalBraidGroup.sigma i) = sigma i := by
  rw [ofCylindrical, CylindricalBraidGroup.lift_sigma]

@[simp, grind =] theorem ofCylindrical_zeta (n : ℕ) :
    ofCylindrical n CylindricalBraidGroup.zeta = zeta := by
  rw [ofCylindrical, CylindricalBraidGroup.lift_zeta]

/-- Canonical homomorphism `BraidGroup n →* VirtualCylindricalBraidGroup n`. -/
def ofBraid (n : ℕ) : BraidGroup n →* VirtualCylindricalBraidGroup n :=
  (ofCylindrical n).comp (CylindricalBraidGroup.ofBraid n)

lemma ofBraid_def (n : ℕ) :
    ofBraid n = (ofCylindrical n).comp (CylindricalBraidGroup.ofBraid n) := (rfl)

@[simp, grind =] theorem ofBraid_sigma {n : ℕ} (i : Fin (n - 1)) :
    ofBraid n (BraidGroup.sigma i) = sigma i := by
  rw [ofBraid_def, MonoidHom.comp_apply, CylindricalBraidGroup.ofBraid_sigma, ofCylindrical_sigma]

/-- Totalized virtual crossing lookup in `VirtualCylindricalBraidGroup n`. -/
def tauNat (n k : ℕ) : VirtualCylindricalBraidGroup n :=
  if h : k < n - 1 then tau ⟨k, h⟩ else 1

lemma tauNat_def (n k : ℕ) : tauNat n k = if h : k < n - 1 then tau ⟨k, h⟩ else 1 := (rfl)

@[simp, grind =] theorem tauNat_eq_tau {n k : ℕ} (hk : k < n - 1) :
    tauNat n k = tau ⟨k, hk⟩ := by rw [tauNat_def]; split_ifs; rfl

@[simp, grind =] theorem tauNat_of_le {n k : ℕ} (hk : n - 1 ≤ k) : tauNat n k = 1 := by
  rw [tauNat_def]; split_ifs <;> first | omega | rfl

/-- Ascending virtual sweep $\tau_{\mathrm{start}} \cdots \tau_{\mathrm{start}+\mathrm{len}-1}$. -/
def tauAscSweep (n start : ℕ) : (len : ℕ) → VirtualCylindricalBraidGroup n
  | 0 => 1
  | len + 1 => tauAscSweep n start len * tauNat n (start + len)

@[simp, grind =] theorem tauAscSweep_zero (n start : ℕ) : tauAscSweep n start 0 = 1 := (rfl)

/-- Right-step recurrence for `tauAscSweep`. -/
theorem tauAscSweep_succ (n start len : ℕ) :
    tauAscSweep n start (len + 1) = tauAscSweep n start len * tauNat n (start + len) := (rfl)

@[simp, grind =] theorem tauAscSweep_one (n start : ℕ) :
    tauAscSweep n start 1 = tauNat n start := by
  rw [tauAscSweep_succ, tauAscSweep_zero, one_mul, add_zero]

/-- Concatenation formula for ascending virtual sweeps. -/
theorem tauAscSweep_add (n start l₁ l₂ : ℕ) :
    tauAscSweep n start (l₁ + l₂) = tauAscSweep n start l₁ * tauAscSweep n (start + l₁) l₂ := by
  induction l₂ with
  | zero => simp
  | succ l₂ ih => rw [← add_assoc, tauAscSweep_succ, ih, tauAscSweep_succ, add_assoc, mul_assoc]

/-- The virtual torus element $\Delta_v = \tau_0 \tau_1 \cdots \tau_{n-2} \in VCB_n$. -/
def deltaV (n : ℕ) : VirtualCylindricalBraidGroup n := tauAscSweep n 0 (n - 1)

lemma deltaV_def (n : ℕ) : deltaV n = tauAscSweep n 0 (n - 1) := (rfl)

@[simp, grind =] theorem deltaV_zero : deltaV 0 = 1 := (rfl)

@[simp, grind =] theorem deltaV_one : deltaV 1 = 1 := (rfl)

@[simp, grind =] theorem deltaV_two : deltaV 2 = tau 0 := by
  rw [deltaV_def, tauAscSweep_one, tauNat_eq_tau (by decide)]; rfl

private abbrev csInv (n : ℕ) : Equiv.Perm (Fin n) := (BraidGroup.cyclicShiftPerm n)⁻¹

private lemma perm_z_shift {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    csInv n * BraidGroup.transposition j * (csInv n)⁻¹ = BraidGroup.transposition i := by
  simpa only [map_mul, map_inv, CylindricalBraidGroup.permHom_zeta,
    CylindricalBraidGroup.permHom_sigma] using
    congrArg (CylindricalBraidGroup.permHom n)
      (CylindricalBraidGroup.zeta_mul_sigma_mul_zeta_inv h)

private lemma perm_z_wrap {n : ℕ} (h : 0 < n - 1) :
    csInv n ^ 2 * BraidGroup.transposition ⟨0, h⟩ * (csInv n ^ 2)⁻¹ =
      BraidGroup.transposition ⟨n - 2, by omega⟩ := by
  simpa only [map_mul, map_inv, map_pow, CylindricalBraidGroup.permHom_zeta,
    CylindricalBraidGroup.permHom_sigma] using
    congrArg (CylindricalBraidGroup.permHom n)
      (CylindricalBraidGroup.zeta_sq_mul_sigma_zero_mul_zeta_sq_inv h)

private lemma perm_sl_braid {n : ℕ} (h : 1 < n - 1) :
    let sl := csInv n * BraidGroup.transposition ⟨0, by omega⟩ * (csInv n)⁻¹
    sl * BraidGroup.transposition ⟨0, by omega⟩ * sl =
      BraidGroup.transposition ⟨0, by omega⟩ * sl * BraidGroup.transposition ⟨0, by omega⟩ := by
  simpa only [CylindricalBraidGroup.sigmaLast_def, map_mul, map_inv,
    CylindricalBraidGroup.permHom_zeta, CylindricalBraidGroup.permHom_sigma] using
    congrArg (CylindricalBraidGroup.permHom n) (CylindricalBraidGroup.sigmaLast_braid (by omega))

private lemma perm_sl_comm {n : ℕ} (h : 2 < n - 1) {j : Fin (n - 1)} (hj : 1 ≤ j.val ∧
    j.val ≤ n - 3) :
    let sl := csInv n * BraidGroup.transposition ⟨0, by omega⟩ * (csInv n)⁻¹
    sl * BraidGroup.transposition j = BraidGroup.transposition j * sl := by
  simpa only [CylindricalBraidGroup.sigmaLast_def, map_mul, map_inv,
    CylindricalBraidGroup.permHom_zeta, CylindricalBraidGroup.permHom_sigma] using
    congrArg (CylindricalBraidGroup.permHom n)
      (CylindricalBraidGroup.sigmaLast_mul_sigma_comm (by omega) hj)

/-- Strand-permutation homomorphism `VirtualCylindricalBraidGroup n →* Equiv.Perm (Fin n)`. -/
def permHom (n : ℕ) : VirtualCylindricalBraidGroup n →* Equiv.Perm (Fin n) :=
  lift BraidGroup.transposition BraidGroup.transposition (BraidGroup.cyclicShiftPerm n)⁻¹
    (fun h ↦ BraidGroup.transposition_mul_transposition_comm (Or.inl (by omega)))
    (fun h ↦ BraidGroup.transposition_braid (Or.inl h))
    perm_z_shift perm_z_wrap perm_sl_braid perm_sl_comm BraidGroup.transposition_mul_self
    (fun h ↦ BraidGroup.transposition_mul_transposition_comm (Or.inl (by omega)))
    (fun h ↦ BraidGroup.transposition_braid (Or.inl h))
    perm_z_shift perm_z_wrap perm_sl_braid perm_sl_comm
    (fun h ↦ BraidGroup.transposition_mul_transposition_comm (by omega))
    (fun h ↦ BraidGroup.transposition_braid (Or.inl h))

@[simp, grind =] theorem permHom_sigma {n : ℕ} (i : Fin (n - 1)) :
    permHom n (sigma i) = BraidGroup.transposition i := by rw [permHom, lift_sigma]

@[simp, grind =] theorem permHom_tau {n : ℕ} (i : Fin (n - 1)) :
    permHom n (tau i) = BraidGroup.transposition i := by rw [permHom, lift_tau]

@[simp, grind =] theorem permHom_zeta (n : ℕ) :
    permHom n zeta = (BraidGroup.cyclicShiftPerm n)⁻¹ := by rw [permHom, lift_zeta]

@[simp] theorem permHom_comp_ofCylindrical (n : ℕ) :
    (permHom n).comp (ofCylindrical n) = CylindricalBraidGroup.permHom n :=
  CylindricalBraidGroup.hom_ext (fun _ ↦ by simp) (by simp)

@[simp, grind =] theorem permHom_ofCylindrical (n : ℕ) (w : CylindricalBraidGroup n) :
    permHom n (ofCylindrical n w) = CylindricalBraidGroup.permHom n w := by
  rw [← MonoidHom.comp_apply, permHom_comp_ofCylindrical]

@[simp] theorem permHom_comp_ofBraid (n : ℕ) :
    (permHom n).comp (ofBraid n) = BraidGroup.permHom n :=
  BraidGroup.hom_ext fun _ ↦ by simp

@[simp, grind =] theorem permHom_ofBraid (n : ℕ) (b : BraidGroup n) :
    permHom n (ofBraid n b) = BraidGroup.permHom n b := by
  rw [← MonoidHom.comp_apply, permHom_comp_ofBraid]

private lemma val_permHom_tauAscSweep_zero {m l : ℕ} (hl : l ≤ m) (x : Fin (m + 1)) :
    (permHom (m + 1) (tauAscSweep (m + 1) 0 l) x : ℕ) =
      if (x : ℕ) < l then (x : ℕ) + 1 else if (x : ℕ) = l then 0 else (x : ℕ) := by
  induction l generalizing x with
  | zero => simp only [tauAscSweep_zero, map_one, Equiv.Perm.one_apply]; split_ifs <;> omega
  | succ l ih =>
    have hl' : l < m + 1 - 1 := by omega
    rw [tauAscSweep_succ, zero_add, tauNat_eq_tau hl', map_mul, Equiv.Perm.mul_apply,
      permHom_tau, ih (by omega), BraidGroup.val_transposition_apply]
    dsimp only; split_ifs <;> omega

/-- The virtual torus element `deltaV n` induces `BraidGroup.cyclicShiftPerm n`. -/
@[simp, grind =] theorem permHom_deltaV (n : ℕ) :
    permHom n (deltaV n) = BraidGroup.cyclicShiftPerm n := by
  rcases n with _ | m
  · ext x; exact x.elim0
  · ext x
    have hx := x.isLt
    rw [deltaV_def, show m + 1 - 1 = m from rfl, val_permHom_tauAscSweep_zero le_rfl,
      BraidGroup.val_cyclicShiftPerm_apply]
    split_ifs with hlt heq
    · exact (Nat.mod_eq_of_lt (by omega)).symm
    · rw [heq, Nat.mod_self]
    · omega

/-- The pure virtual cylindrical braid subgroup $\ker(\mathrm{permHom}\;n) \trianglelefteq VCB_n$.
-/
def pureSubgroup (n : ℕ) : Subgroup (VirtualCylindricalBraidGroup n) := (permHom n).ker

/-- Normality of `pureSubgroup n` in `VirtualCylindricalBraidGroup n`. -/
instance instNormalPureSubgroup (n : ℕ) : (pureSubgroup n).Normal := (permHom n).normal_ker

@[simp, grind =] theorem mem_pureSubgroup_iff {n : ℕ} {w : VirtualCylindricalBraidGroup n} :
    w ∈ pureSubgroup n ↔ permHom n w = 1 := MonoidHom.mem_ker

/-- The product `deltaV n * zeta` is a pure virtual cylindrical braid for every `n : ℕ`. -/
theorem deltaV_mul_zeta_mem_pureSubgroup (n : ℕ) : deltaV n * zeta ∈ pureSubgroup n := by
  rw [mem_pureSubgroup_iff, map_mul, permHom_deltaV, permHom_zeta, mul_inv_cancel]

/-- For every `n : ℕ`, `zeta ^ n` belongs to `pureSubgroup n`. -/
theorem zeta_pow_mem_pureSubgroup (n : ℕ) :
    (zeta : VirtualCylindricalBraidGroup n) ^ n ∈ pureSubgroup n := by
  rw [mem_pureSubgroup_iff, map_pow, permHom_zeta, inv_pow,
    BraidGroup.cyclicShiftPerm_pow_self, inv_one]

/-- The $\zeta$-exponent-sum homomorphism `VirtualCylindricalBraidGroup n →* Multiplicative ℤ`. -/
def zetaWeight (n : ℕ) : VirtualCylindricalBraidGroup n →* Multiplicative ℤ :=
  lift (fun _ ↦ 1) (fun _ ↦ 1) (Multiplicative.ofAdd 1)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ ↦ mul_one 1)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ ↦ rfl) (fun _ ↦ rfl)

@[simp, grind =] theorem zetaWeight_sigma {n : ℕ} (i : Fin (n - 1)) :
    zetaWeight n (sigma i) = 1 := by rw [zetaWeight, lift_sigma]

@[simp, grind =] theorem zetaWeight_tau {n : ℕ} (i : Fin (n - 1)) :
    zetaWeight n (tau i) = 1 := by rw [zetaWeight, lift_tau]

@[simp, grind =] theorem zetaWeight_zeta (n : ℕ) :
    zetaWeight n zeta = Multiplicative.ofAdd 1 := by rw [zetaWeight, lift_zeta]

/-- The classical $\sigma$-writhe homomorphism
`VirtualCylindricalBraidGroup n →* Multiplicative ℤ`. -/
def sigmaWeight (n : ℕ) : VirtualCylindricalBraidGroup n →* Multiplicative ℤ :=
  lift (fun _ ↦ Multiplicative.ofAdd 1) (fun _ ↦ 1) 1
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ ↦ mul_one 1)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)

@[simp, grind =] theorem sigmaWeight_sigma {n : ℕ} (i : Fin (n - 1)) :
    sigmaWeight n (sigma i) = Multiplicative.ofAdd 1 := by rw [sigmaWeight, lift_sigma]

@[simp, grind =] theorem sigmaWeight_tau {n : ℕ} (i : Fin (n - 1)) :
    sigmaWeight n (tau i) = 1 := by rw [sigmaWeight, lift_tau]

@[simp, grind =] theorem sigmaWeight_zeta (n : ℕ) : sigmaWeight n zeta = 1 := by
  rw [sigmaWeight, lift_zeta]

private lemma zpow_ne_one_of_weight {n : ℕ} (φ : VirtualCylindricalBraidGroup n →* Multiplicative ℤ)
    {x : VirtualCylindricalBraidGroup n} (hx : φ x = Multiplicative.ofAdd 1) {k : ℤ}
    (hk : k ≠ 0) : x ^ k ≠ 1 := fun h ↦ hk <| by
  simpa only [map_zpow, hx, ← ofAdd_zsmul, smul_eq_mul, mul_one, toAdd_ofAdd, map_one,
    toAdd_one] using congrArg (fun w ↦ Multiplicative.toAdd (φ w)) h

/-- Nonzero integer powers of `zeta` are nontrivial in `VirtualCylindricalBraidGroup n`. -/
theorem zeta_zpow_ne_one (n : ℕ) {k : ℤ} (hk : k ≠ 0) :
    (zeta : VirtualCylindricalBraidGroup n) ^ k ≠ 1 :=
  zpow_ne_one_of_weight (zetaWeight n) (zetaWeight_zeta n) hk

/-- For every `n : ℕ`, `zeta` is nontrivial in `VirtualCylindricalBraidGroup n`. -/
theorem zeta_ne_one (n : ℕ) : (zeta : VirtualCylindricalBraidGroup n) ≠ 1 := by
  simpa using zeta_zpow_ne_one n one_ne_zero

/-- For every `n : ℕ`, `zeta` has infinite order in `VirtualCylindricalBraidGroup n`. -/
theorem orderOf_zeta (n : ℕ) : orderOf (zeta : VirtualCylindricalBraidGroup n) = 0 :=
  orderOf_eq_zero_iff'.mpr fun k hk h ↦
    zeta_zpow_ne_one n (Int.natCast_ne_zero.mpr hk.ne') (by simpa using h)

/-- Nonzero integer powers of `sigma i` are nontrivial in `VirtualCylindricalBraidGroup n`. -/
theorem sigma_zpow_ne_one {n : ℕ} (i : Fin (n - 1)) {k : ℤ} (hk : k ≠ 0) : sigma i ^ k ≠ 1 :=
  zpow_ne_one_of_weight (sigmaWeight n) (sigmaWeight_sigma i) hk

/-- Every classical crossing generator `sigma i` is nontrivial in
`VirtualCylindricalBraidGroup n`. -/
theorem sigma_ne_one {n : ℕ} (i : Fin (n - 1)) : sigma i ≠ 1 := by
  simpa using sigma_zpow_ne_one i one_ne_zero

/-- Every classical crossing generator `sigma i` has infinite order. -/
theorem orderOf_sigma {n : ℕ} (i : Fin (n - 1)) : orderOf (sigma i) = 0 :=
  orderOf_eq_zero_iff'.mpr fun k hk h ↦
    sigma_zpow_ne_one i (Int.natCast_ne_zero.mpr hk.ne') (by simpa using h)

private lemma transposition_ne_one {n : ℕ} (i : Fin (n - 1)) :
    BraidGroup.transposition i ≠ 1 := fun h ↦
  BraidGroup.strand_ne_strandSucc i <| by
    simpa only [BraidGroup.transposition_apply_strand, Equiv.Perm.one_apply] using
      (congrArg (fun p : Equiv.Perm (Fin n) ↦ p (BraidGroup.strand i)) h).symm

/-- Every virtual crossing generator `tau i` is nontrivial in `VirtualCylindricalBraidGroup n`. -/
theorem tau_ne_one {n : ℕ} (i : Fin (n - 1)) : tau i ≠ 1 := fun h ↦
  transposition_ne_one i (by simpa only [permHom_tau, map_one] using congrArg (permHom n) h)

/-- Every virtual crossing generator `tau i` has exact order `2`. -/
theorem orderOf_tau {n : ℕ} (i : Fin (n - 1)) : orderOf (tau i) = 2 :=
  orderOf_eq_prime (tau_sq i) (tau_ne_one i)

/-- Every classical crossing generator `sigma i` lies outside `pureSubgroup n`. -/
theorem sigma_not_mem_pureSubgroup {n : ℕ} (i : Fin (n - 1)) : sigma i ∉ pureSubgroup n := by
  rw [mem_pureSubgroup_iff, permHom_sigma]; exact transposition_ne_one i

/-- Every virtual crossing generator `tau i` lies outside `pureSubgroup n`. -/
theorem tau_not_mem_pureSubgroup {n : ℕ} (i : Fin (n - 1)) : tau i ∉ pureSubgroup n := by
  rw [mem_pureSubgroup_iff, permHom_tau]; exact transposition_ne_one i

end Structure

end VirtualCylindricalBraidGroup

end KnotTheory
