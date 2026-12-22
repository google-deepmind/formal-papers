/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.RatFunc.ProjectiveLattice
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

import PaperLib.FieldTheory.RatFunc.QuadraticIsotropy

/-!
# Birkhoff–Grothendieck Diagonalization, Riemann–Roch, and Minkowski's Theorem

This module proves the Birkhoff–Grothendieck splitting theorem for full-rank projective lattice
pairs over $F(X)$, defines the canonical antitone slope tuple
`RatFunc.ProjectiveLatticePair.slopes`, degree `RatFunc.ProjectiveLatticePair.degree`, and sheaf
Euler characteristic `RatFunc.ProjectiveLatticePair.eulerChar`, establishes uniqueness of sorted
slopes together with functorial, twisting, and scaling identities, proves the exact and asymptotic
Riemann–Roch formulas and Minkowski's nonzero global section theorem, and deduces the existence of
nonzero isotropic twisted global sections for quadratic forms in dimension at least five over
$\mathbb{F}_q(X)$. All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `RatFunc.ProjectiveLatticePair.slopes`: canonical antitone Birkhoff–Grothendieck slope tuple
  $k_0 \ge \dots \ge k_{r-1}$ of a projective lattice pair.
- `RatFunc.ProjectiveLatticePair.degree`: degree $\deg(L) = \sum_i k_i$.
- `RatFunc.ProjectiveLatticePair.eulerChar`: sheaf Euler characteristic
  $\chi(L) = \sum_i (k_i + 1) = \mathrm{rk}(L) + \deg(L)$.

## Main results

- `RatFunc.ProjectiveLatticePair.IsFullLattice.exists_splitting_basis`: Birkhoff–Grothendieck
  diagonalization of every full-rank projective lattice pair into $\mathcal{O}_b(k)$ with antitone
  slopes $k_0 \ge \dots \ge k_{r-1}$.
- `RatFunc.ProjectiveLatticePair.eq_of_antitone_of_sum_max_eq`,
  `RatFunc.ProjectiveLatticePair.slopes_ofBasis_eq_of_antitone`,
  `RatFunc.ProjectiveLatticePair.eulerChar_ofBasis`,
  `RatFunc.ProjectiveLatticePair.eulerChar_trivial`: uniqueness of sorted slopes and diagonal and
  trivial Euler characteristic formulas.
- `RatFunc.ProjectiveLatticePair.IsFullLattice.finrank_globalSection`,
  `RatFunc.ProjectiveLatticePair.IsFullLattice.eulerChar_add_rank_mul_le_finrank_globalSection`,
  `RatFunc.ProjectiveLatticePair.IsFullLattice.finrank_globalSection_eq_of_ge`,
  `RatFunc.ProjectiveLatticePair.IsFullLattice.exists_finrank_globalSection_eq`,
  `RatFunc.ProjectiveLatticePair.exists_ne_zero_mem_globalSection_of_finrank_pos`,
  `RatFunc.ProjectiveLatticePair.IsFullLattice.exists_ne_zero_mem_globalSection`: exact,
  lower-bound, and asymptotic Riemann–Roch formulas on $\mathbb{P}^1_F$ and Minkowski's nonzero
  global section theorem.
- `RatFunc.ProjectiveLatticePair.IsFullLattice.slopes_map`,
  `RatFunc.ProjectiveLatticePair.IsFullLattice.eulerChar_map`,
  `RatFunc.ProjectiveLatticePair.IsFullLattice.slopes_twist`,
  `RatFunc.ProjectiveLatticePair.IsFullLattice.eulerChar_twist`,
  `RatFunc.ProjectiveLatticePair.IsFullLattice.eulerChar_scaleNeg`,
  `RatFunc.ProjectiveLatticePair.IsFullLattice.eulerChar_scalePos`: behavior of canonical slopes and
  Euler characteristic under linear isomorphisms, twists, and finite/infinite-place scalings.
- `RatFunc.ProjectiveLatticePair.IsFullLattice.exists_ne_zero_mem_globalSection_and_eq_zero`:
  existence of a nonzero isotropic twisted global section $0 \ne v \in H^0(L, m)$ with $Q(v) = 0$
  whenever $5 \le \dim_{\mathbb{F}_q(X)} V$ over a finite field $\mathbb{F}_q$.

## References

- G. D. Birkhoff, *A theorem on matrices of analytic functions*, Mathematische Annalen **74**
  (1913), 122–133, `doi:10.1007/bf01456756`.
- A. Grothendieck, *Sur la classification des fibrés holomorphes sur la sphère de Riemann*,
  American Journal of Mathematics **79** (1957), 121–138, `doi:10.2307/2372388`.
- R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics **52**, Springer-Verlag,
  New York–Heidelberg, 1977, `doi:10.1007/978-1-4757-3849-0`, ISBN 0-387-90244-9.
- D. Goss, *Basic Structures of Function Field Arithmetic*, Springer-Verlag, Berlin, 1996,
  `doi:10.1007/978-3-642-61480-4`.

## Tags

Birkhoff-Grothendieck, projective lattice, Riemann-Roch, Minkowski theorem, rational function field
-/

public section

section BirkhoffGrothendieckSplitting

open scoped Polynomial

namespace RatFunc.ProjectiveLatticePair

/- Fixed universe `u` on the ambient vector space `V : Type u` allows structural induction on
`r = Module.finrank (RatFunc F) V` in `exists_splitting_basis_of_finrank` to instantiate the
induction hypothesis at the hyperplane submodule `W : Submodule (RatFunc F) V`, which lives in the
same universe `Type u`. -/
universe u

variable {F : Type*} [Field F] [DecidableEq (RatFunc F)]

private lemma exists_basis_fin_fun_apply_zero_eq {K : Type*} [Field K] {r : ℕ}
    {e₀ : Fin (r + 1) → K} (he₀ : e₀ ≠ 0) :
    ∃ c : Module.Basis (Fin (r + 1)) K (Fin (r + 1) → K), c 0 = e₀ := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, e₀ i₀ ≠ 0 := Function.ne_iff.mp he₀
  let v : Fin (r + 1) → (Fin (r + 1) → K) :=
    Fin.cons e₀ (fun j : Fin r ↦ Pi.single (i₀.succAbove j) 1)
  have hli : LinearIndependent K v := Fintype.linearIndependent_iff.mpr fun g hg ↦ by
    have hg0 : g 0 = 0 := by
      have hval := congr_fun hg i₀
      rw [Finset.sum_apply, Pi.zero_apply, Fin.sum_univ_succ] at hval
      have htail : ∑ j : Fin r, (g j.succ • v j.succ) i₀ = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [v]
      rw [htail, add_zero, Pi.smul_apply, smul_eq_mul] at hval
      exact (mul_eq_zero.mp hval).resolve_right hi₀
    refine fun k ↦ Fin.cases hg0 (fun j ↦ ?_) k
    have hval := congr_fun hg (i₀.succAbove j)
    rw [Finset.sum_apply, Pi.zero_apply, Fin.sum_univ_succ, hg0, zero_smul, Pi.zero_apply,
      zero_add] at hval
    have hsum : ∑ l : Fin r, (g l.succ • v l.succ) (i₀.succAbove j) = g j.succ := by
      rw [Finset.sum_eq_single j]
      · simp [v]
      · intro l _ hlj; simp [v, hlj.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    exact hsum.symm.trans hval
  let c : Module.Basis (Fin (r + 1)) K (Fin (r + 1) → K) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  exact ⟨c, by simp [c, v]⟩

private lemma exists_basis_apply_zero_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {r : ℕ} (hr : Module.finrank K V = r + 1) {e₀ : V} (he₀ : e₀ ≠ 0) :
    ∃ c : Module.Basis (Fin (r + 1)) K V, c 0 = e₀ := by
  let b₀ : Module.Basis (Fin (r + 1)) K V := (Module.finBasis K V).reindex (finCongr hr)
  obtain ⟨c₀, hc₀⟩ := exists_basis_fin_fun_apply_zero_eq (b₀.equivFun.map_ne_zero_iff.mpr he₀)
  exact ⟨c₀.map b₀.equivFun.symm, by rw [Module.Basis.map_apply, hc₀, b₀.equivFun.symm_apply_apply]⟩

private lemma exists_min_twist_globalSection_ne_bot {V : Type*} [AddCommGroup V]
    [Module F V] [Module F[X] V] [Module (RatFunc F) V]
    [IsScalarTower F F[X] V] [IsScalarTower F[X] (RatFunc F) V] [IsScalarTower F (RatFunc F) V]
    {L : ProjectiveLatticePair F V} (hL : L.IsFullLattice)
    (hr : 0 < Module.finrank (RatFunc F) V) :
    ∃ (k₀ : ℤ) (e₀ : V),
      e₀ ≠ 0 ∧ e₀ ∈ L.globalSection (-k₀) ∧ ∀ m < -k₀, L.globalSection m = ⊥ := by
  classical
  obtain ⟨b, a, _, hle_lo, _⟩ := hL.exists_ofBasis_le_and_le
  obtain ⟨m₀, hm₀⟩ := hL.exists_globalSection_eq_bot
  have hne_a : L.globalSection (-a) ≠ ⊥ := fun hbot ↦ by
    have hbot_lo : (ofBasis (F := F) b (fun _ ↦ a)).globalSection (-a) = ⊥ :=
      eq_bot_iff.mpr ((globalSection_mono_left hle_lo (-a)).trans hbot.le)
    have hfr := finrank_globalSection_ofBasis b (fun _ ↦ a) (-a)
    rw [hbot_lo, finrank_bot, Nat.cast_zero, Finset.sum_const, Finset.card_fin] at hfr
    have hr' : (0 : ℤ) < Module.finrank (RatFunc F) V := Nat.cast_pos.mpr hr
    have hmax : max (0 : ℤ) (-a + a + 1) = 1 := by omega
    rw [hmax, nsmul_eq_mul, mul_one] at hfr; omega
  have hm₀_lt : m₀ < -a := by by_contra hle; exact hne_a (hm₀ (-a) (not_lt.mp hle))
  have hex : ∃ n : ℕ, L.globalSection (m₀ + 1 + (n : ℤ)) ≠ ⊥ := by
    refine ⟨(-a - m₀ - 1).toNat, ?_⟩
    have heq : m₀ + 1 + ((-a - m₀ - 1).toNat : ℤ) = -a := by omega
    rwa [heq]
  let n₀ := Nat.find hex
  let k₀ : ℤ := -(m₀ + 1 + (n₀ : ℤ))
  have hne : L.globalSection (-k₀) ≠ ⊥ := by
    have hk₀_eq : -k₀ = m₀ + 1 + (n₀ : ℤ) := by omega
    rw [hk₀_eq]; exact Nat.find_spec hex
  obtain ⟨e₀, he₀_mem, he₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨k₀, e₀, he₀_ne, he₀_mem, fun m hm ↦ ?_⟩
  by_cases hm_le : m ≤ m₀
  · exact hm₀ m hm_le
  · have hlt_n : (m - m₀ - 1).toNat < n₀ := by omega
    have hmin := not_not.mp (Nat.find_min hex hlt_n)
    have heq : m₀ + 1 + ((m - m₀ - 1).toNat : ℤ) = m := by omega
    rwa [heq] at hmin

private lemma mem_pos_of_smul_minimal_globalSection {V : Type*} [AddCommGroup V]
    [Module F V] [Module F[X] V] [Module (RatFunc F) V]
    [IsScalarTower F F[X] V] [IsScalarTower F[X] (RatFunc F) V] [IsScalarTower F (RatFunc F) V]
    {L : ProjectiveLatticePair F V} {k₀ : ℤ} {e₀ : V}
    (he₀_ne : e₀ ≠ 0) (he₀_mem : e₀ ∈ L.globalSection (-k₀))
    (hbot : L.globalSection (-k₀ - 1) = ⊥) {f : RatFunc F} (hf : f • e₀ ∈ L.pos) :
    ∃ p : F[X], f = algebraMap F[X] (RatFunc F) p := by
  have he₀_mem' := (mem_globalSection_iff L (-k₀) e₀).mp he₀_mem
  rw [neg_neg] at he₀_mem'
  obtain ⟨p, t, hpt⟩ := exists_eq_polynomial_add_X_inv_mul_inftyValuationSubring f
  let w : V := (f - algebraMap F[X] (RatFunc F) p) • e₀
  have hw_pos : w ∈ L.pos := by
    have hp_mem : (algebraMap F[X] (RatFunc F) p) • e₀ ∈ L.pos := by
      rw [IsScalarTower.algebraMap_smul]; exact L.pos.smul_mem p he₀_mem'.1
    simpa only [w, sub_smul] using L.pos.sub_mem hf hp_mem
  have hw_sec : w ∈ L.globalSection (-k₀ - 1) := by
    rw [mem_globalSection_iff]
    refine ⟨hw_pos, ?_⟩
    have hf_sub : f - algebraMap F[X] (RatFunc F) p =
        (RatFunc.X : RatFunc F)⁻¹ * (t : RatFunc F) := by linear_combination hpt
    have hrew : ((RatFunc.X : RatFunc F) ^ (-(-k₀ - 1))) • w =
        t • (((RatFunc.X : RatFunc F) ^ k₀) • e₀) := by
      have hexp : -(-k₀ - 1) = k₀ + 1 := by omega
      dsimp only [w]
      rw [smul_inftyValuationSubring_smul, smul_smul, hexp, hf_sub,
        zpow_add₀ (RatFunc.X_ne_zero (K := F)), zpow_one]
      congr 1
      have hx := mul_inv_cancel₀ (RatFunc.X_ne_zero (K := F))
      calc ((RatFunc.X : RatFunc F) ^ k₀ * (RatFunc.X : RatFunc F)) *
            ((RatFunc.X : RatFunc F)⁻¹ * (t : RatFunc F)) =
            (RatFunc.X : RatFunc F) ^ k₀ *
              ((RatFunc.X : RatFunc F) * (RatFunc.X : RatFunc F)⁻¹) * (t : RatFunc F) := by ring
        _ = (t : RatFunc F) * (RatFunc.X : RatFunc F) ^ k₀ := by rw [hx]; ring
    exact hrew ▸ L.neg.smul_mem t he₀_mem'.2
  rw [hbot, Submodule.mem_bot] at hw_sec
  exact ⟨p, sub_eq_zero.mp ((smul_eq_zero.mp hw_sec).resolve_right he₀_ne)⟩

private lemma mem_neg_of_smul_minimal_globalSection {V : Type*} [AddCommGroup V]
    [Module F V] [Module F[X] V] [Module (RatFunc F) V]
    [IsScalarTower F F[X] V] [IsScalarTower F[X] (RatFunc F) V] [IsScalarTower F (RatFunc F) V]
    {L : ProjectiveLatticePair F V} {k₀ : ℤ} {e₀ : V}
    (he₀_ne : e₀ ≠ 0) (he₀_mem : e₀ ∈ L.globalSection (-k₀))
    (hbot : L.globalSection (-k₀ - 1) = ⊥) {f : RatFunc F}
    (hf : (f * (RatFunc.X : RatFunc F) ^ k₀) • e₀ ∈ L.neg) :
    f ∈ (inftyValuation F).valuationSubring := by
  have he₀_mem' := (mem_globalSection_iff L (-k₀) e₀).mp he₀_mem
  rw [neg_neg] at he₀_mem'
  obtain ⟨p, t, hpt⟩ :=
    exists_eq_polynomial_add_X_inv_mul_inftyValuationSubring ((RatFunc.X : RatFunc F)⁻¹ * f)
  have hf_eq : f = (RatFunc.X : RatFunc F) * algebraMap F[X] (RatFunc F) p + (t : RatFunc F) := by
    have hx := congr_arg ((RatFunc.X : RatFunc F) * ·) hpt
    rwa [← mul_assoc, mul_inv_cancel₀ (RatFunc.X_ne_zero (K := F)), one_mul, mul_add,
      ← mul_assoc, mul_inv_cancel₀ (RatFunc.X_ne_zero (K := F)), one_mul] at hx
  let u : V := (algebraMap F[X] (RatFunc F) p) • e₀
  have hu_pos : u ∈ L.pos := by
    dsimp only [u]; rw [IsScalarTower.algebraMap_smul]; exact L.pos.smul_mem p he₀_mem'.1
  have hu_sec : u ∈ L.globalSection (-k₀ - 1) := by
    rw [mem_globalSection_iff]
    refine ⟨hu_pos, ?_⟩
    have hrew : ((RatFunc.X : RatFunc F) ^ (-(-k₀ - 1))) • u =
        (f * (RatFunc.X : RatFunc F) ^ k₀) • e₀ -
          t • (((RatFunc.X : RatFunc F) ^ k₀) • e₀) := by
      have hexp : -(-k₀ - 1) = k₀ + 1 := by omega
      dsimp only [u]
      rw [smul_inftyValuationSubring_smul, smul_smul, hexp,
        zpow_add₀ (RatFunc.X_ne_zero (K := F)), zpow_one, ← sub_smul]
      congr 1
      linear_combination -(RatFunc.X : RatFunc F) ^ k₀ * hf_eq
    exact hrew ▸ L.neg.sub_mem hf (L.neg.smul_mem t he₀_mem'.2)
  rw [hbot, Submodule.mem_bot] at hu_sec
  have hp0 : algebraMap F[X] (RatFunc F) p = 0 := (smul_eq_zero.mp hu_sec).resolve_right he₀_ne
  rw [hf_eq, hp0, mul_zero, zero_add]
  exact t.property

private lemma span_map_surjective_eq_top {K R V W : Type*} [Field K] [Semiring R]
    [AddCommMonoid V] [Module R V] [Module K V] [AddCommMonoid W] [Module R W] [Module K W]
    [LinearMap.CompatibleSMul V W R K] {π : V →ₗ[K] W} (hπ : Function.Surjective π)
    {M : Submodule R V} (hM : Submodule.span K (M : Set V) = ⊤) :
    Submodule.span K (M.map (π.restrictScalars R) : Set W) = ⊤ := by
  rw [eq_top_iff]
  intro w _
  obtain ⟨v, rfl⟩ := hπ w
  have hv : v ∈ Submodule.span K (M : Set V) := hM ▸ Submodule.mem_top
  exact Submodule.span_induction
    (fun x hx ↦ Submodule.subset_span ⟨x, hx, rfl⟩)
    (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
    (fun s _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ s ha) hv

private lemma exists_surjective_finrank_eq_and_isFullLattice_map {V : Type*} [AddCommGroup V]
    [Module F[X] V] [Module (RatFunc F) V] [IsScalarTower F[X] (RatFunc F) V]
    {L : ProjectiveLatticePair F V} (hL : L.IsFullLattice) {r : ℕ}
    (hr : Module.finrank (RatFunc F) V = r + 1) {e₀ : V} (he₀_ne : e₀ ≠ 0) :
    ∃ (W : Submodule (RatFunc F) V) (π : V →ₗ[RatFunc F] W),
      Module.finrank (RatFunc F) W = r ∧ π e₀ = 0 ∧
        (∀ {v : V}, π v = 0 → ∃ a : RatFunc F, v = a • e₀) ∧
        (ProjectiveLatticePair.mk (L.pos.map (π.restrictScalars F[X]))
          (L.neg.map (π.restrictScalars (inftyValuation F).valuationSubring))).IsFullLattice := by
  have hfd : FiniteDimensional (RatFunc F) V := hL.finiteDimensional
  obtain ⟨c, hc0⟩ := exists_basis_apply_zero_eq hr he₀_ne
  let W : Submodule (RatFunc F) V := LinearMap.ker (c.coord 0)
  let π : V →ₗ[RatFunc F] W :=
    { toFun := fun v ↦ ⟨v - (c.repr v 0) • c 0, by simp [W, LinearMap.mem_ker, c.coord_apply]⟩
      map_add' := fun x y ↦ Subtype.ext <| by
        simp only [Submodule.coe_add, map_add, add_apply, add_smul]; abel
      map_smul' := fun s x ↦ Subtype.ext <| by simp [smul_sub, mul_smul] }
  have hπ_coe (v : V) : (π v : V) = v - (c.repr v 0) • e₀ := by simp [π, hc0]
  have hπ_e₀ : π e₀ = 0 := Subtype.ext <| by
    rw [hπ_coe, Submodule.coe_zero, ← hc0, c.repr_self, Finsupp.single_eq_same, one_smul, sub_self]
  have hπ_surj : Function.Surjective π := fun w ↦
    ⟨w.val, Subtype.ext <| by rw [hπ_coe, show c.repr w.val 0 =
        0 from w.property, zero_smul, sub_zero]⟩
  have hπ_ker {v : V} (hv : π v = 0) : ∃ a : RatFunc F, v = a • e₀ := by
    have hv' := congr_arg Subtype.val hv
    rw [hπ_coe, Submodule.coe_zero] at hv'
    exact ⟨c.repr v 0, sub_eq_zero.mp hv'⟩
  have hW_finrank : Module.finrank (RatFunc F) W = r := by
    let wvec : Fin r → W := fun j ↦ ⟨c j.succ, by
      simp [W, LinearMap.mem_ker, c.coord_apply, Fin.succ_ne_zero j]⟩
    have hw_li : LinearIndependent (RatFunc F) wvec := Fintype.linearIndependent_iff.mpr fun g hg ↦
      fun j ↦ by
        have hgV := congr_arg Subtype.val hg
        rw [AddSubmonoidClass.coe_finsetSum, Submodule.coe_zero] at hgV
        simpa using Fintype.linearIndependent_iff.mp c.linearIndependent
          (Fin.cons (0 : RatFunc F) g)
          (by rw [Fin.sum_univ_succ, Fin.cons_zero, zero_smul, zero_add]; exact hgV) j.succ
    have hw_span : ⊤ ≤ Submodule.span (RatFunc F) (Set.range wvec) := by
      rintro ⟨v, hv⟩ _
      have hv0 : c.repr v 0 = 0 := hv
      have hsum : (⟨v, hv⟩ : W) = ∑ j : Fin r, c.repr v j.succ • wvec j := Subtype.ext <| by
        rw [AddSubmonoidClass.coe_finsetSum]; dsimp only [wvec]
        conv_lhs => rw [← c.sum_repr v]
        rw [Fin.sum_univ_succ, hv0, zero_smul, zero_add]; rfl
      exact hsum ▸ Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    rw [Module.finrank_eq_card_basis (Module.Basis.mk hw_li hw_span), Fintype.card_fin]
  exact ⟨W, π, hW_finrank, hπ_e₀, hπ_ker, hL.fg_pos.map _,
    span_map_surjective_eq_top hπ_surj hL.span_pos, hL.fg_neg.map _,
    span_map_surjective_eq_top hπ_surj hL.span_neg⟩

private lemma exists_lift_of_map_eq_ofBasis {V W : Type*} [AddCommGroup V]
    [Module F V] [Module F[X] V] [Module (RatFunc F) V]
    [IsScalarTower F F[X] V] [IsScalarTower F[X] (RatFunc F) V] [IsScalarTower F (RatFunc F) V]
    [AddCommGroup W] [Module F[X] W] [Module (RatFunc F) W] [IsScalarTower F[X] (RatFunc F) W]
    {L : ProjectiveLatticePair F V} {k₀ : ℤ} {e₀ : V}
    (he₀_mem : e₀ ∈ L.globalSection (-k₀)) (hbot : L.globalSection (-k₀ - 1) = ⊥)
    {π : V →ₗ[RatFunc F] W} (hπ_e₀ : π e₀ = 0)
    (hπ_ker : ∀ {v : V}, π v = 0 → ∃ a : RatFunc F, v = a • e₀)
    {r : ℕ} {bbar : Module.Basis (Fin r) (RatFunc F) W} {k' : Fin r → ℤ}
    (hLbar_eq : ProjectiveLatticePair.mk (L.pos.map (π.restrictScalars F[X]))
      (L.neg.map (π.restrictScalars (inftyValuation F).valuationSubring)) =
      ofBasis (F := F) bbar k') :
    ∃ u : Fin r → V,
      (∀ j, π (u j) = bbar j) ∧ (∀ j, u j ∈ L.pos) ∧
        (∀ j, ((RatFunc.X : RatFunc F) ^ (k' j)) • u j ∈ L.neg) ∧ (∀ j, k' j ≤ k₀) := by
  have he₀_mem' := (mem_globalSection_iff L (-k₀) e₀).mp he₀_mem
  rw [neg_neg] at he₀_mem'
  have hbbar_pos (j : Fin r) : ∃ v ∈ L.pos, π v = bbar j := by
    have h := congr_arg ProjectiveLatticePair.pos hLbar_eq
    have hmem : bbar j ∈ L.pos.map (π.restrictScalars F[X]) := by
      dsimp only at h; rw [h, ofBasis_pos]; exact Submodule.subset_span ⟨j, rfl⟩
    rcases Submodule.mem_map.mp hmem with ⟨v, hv, hπv⟩; exact ⟨v, hv, hπv⟩
  have hbbar_neg (j : Fin r) : ∃ w ∈ L.neg, π w = ((RatFunc.X : RatFunc F) ^ (k' j)) • bbar j := by
    have h := congr_arg ProjectiveLatticePair.neg hLbar_eq
    have hmem : ((RatFunc.X : RatFunc F) ^ (k' j)) • bbar j ∈
        L.neg.map (π.restrictScalars (inftyValuation F).valuationSubring) := by
      dsimp only at h; rw [h, ofBasis_neg]; exact Submodule.subset_span ⟨j, rfl⟩
    rcases Submodule.mem_map.mp hmem with ⟨w, hw, hπw⟩; exact ⟨w, hw, hπw⟩
  choose vplus hvplus_mem hvplus_pi using hbbar_pos
  choose wneg hwneg_mem hwneg_pi using hbbar_neg
  let vminus : Fin r → V := fun j ↦ ((RatFunc.X : RatFunc F) ^ (-k' j)) • wneg j
  have hvminus_pi (j) : π (vminus j) = bbar j := by
    simp only [vminus, map_smul, hwneg_pi, smul_smul,
      ← zpow_add₀ (RatFunc.X_ne_zero (K := F)), neg_add_cancel, zpow_zero, one_smul]
  choose f hdiff using fun j ↦
    hπ_ker (v := vplus j - vminus j) (by rw [map_sub, hvplus_pi, hvminus_pi, sub_self])
  choose p t hpt using fun j ↦ exists_eq_polynomial_add_X_inv_mul_inftyValuationSubring (f j)
  let u : Fin r → V := fun j ↦ vplus j - (algebraMap F[X] (RatFunc F) (p j)) • e₀
  have hu_pos (j) : u j ∈ L.pos := L.pos.sub_mem (hvplus_mem j)
    (by rw [IsScalarTower.algebraMap_smul]; exact L.pos.smul_mem (p j) he₀_mem'.1)
  have hu_pi (j) : π (u j) = bbar j := by
    rw [map_sub, hvplus_pi, map_smul, hπ_e₀, smul_zero, sub_zero]
  have hu_alt (j) : u j = vminus j + ((RatFunc.X : RatFunc F)⁻¹ * (t j : RatFunc F)) • e₀ := by
    have h1 : vplus j = f j • e₀ + vminus j := sub_eq_iff_eq_add.mp (hdiff j)
    calc u j = vminus j + (f j - algebraMap F[X] (RatFunc F) (p j)) • e₀ := by
          simp only [u, h1, sub_smul]; abel
      _ = vminus j + ((RatFunc.X : RatFunc F)⁻¹ * (t j : RatFunc F)) • e₀ := by
          congr 2; linear_combination hpt j
  have hu_zpow (j : Fin r) (d : ℤ) : ((RatFunc.X : RatFunc F) ^ d) • u j =
      ((RatFunc.X : RatFunc F) ^ (d - k' j)) • wneg j +
        (((RatFunc.X : RatFunc F) ^ (d - k₀ - 1) * (t j : RatFunc F)) •
          (((RatFunc.X : RatFunc F) ^ k₀) • e₀)) := by
    rw [hu_alt j, smul_add]; congr 1
    · dsimp only [vminus]
      rw [smul_smul, ← zpow_add₀ (RatFunc.X_ne_zero (K := F)), ← sub_eq_add_neg]
    · rw [smul_smul, smul_smul]; congr 1
      calc (RatFunc.X : RatFunc F) ^ d * ((RatFunc.X : RatFunc F)⁻¹ * (t j : RatFunc F)) =
            ((RatFunc.X : RatFunc F) ^ d * (RatFunc.X : RatFunc F) ^ (-1 : ℤ)) *
              (t j : RatFunc F) := by rw [zpow_neg_one]; ring
        _ = (RatFunc.X : RatFunc F) ^ (d - 1) * (t j : RatFunc F) := by
              rw [← zpow_add₀ (RatFunc.X_ne_zero (K := F)), ← sub_eq_add_neg]
        _ = ((RatFunc.X : RatFunc F) ^ (d - k₀ - 1) * (t j : RatFunc F)) *
              (RatFunc.X : RatFunc F) ^ k₀ := by
              rw [mul_right_comm, ← zpow_add₀ (RatFunc.X_ne_zero (K := F))]; congr 2; omega
  have hk₀_ge (j : Fin r) : k' j ≤ k₀ := by
    by_contra hlt
    have hle1 : k₀ + 1 - k' j ≤ 0 := by omega
    have hsec : u j ∈ L.globalSection (-k₀ - 1) := by
      rw [mem_globalSection_iff]; refine ⟨hu_pos j, ?_⟩
      have hexp : -(-k₀ - 1) = k₀ + 1 := by omega
      rw [hexp, hu_zpow j (k₀ + 1)]
      have hm1 : (⟨(RatFunc.X : RatFunc F) ^ (k₀ + 1 - k' j),
          X_zpow_mem_inftyValuationSubring_of_nonpos hle1⟩ :
          (inftyValuation F).valuationSubring) • wneg j ∈ L.neg :=
        L.neg.smul_mem _ (hwneg_mem j)
      have hexp2 : k₀ + 1 - k₀ - 1 = 0 := by omega
      rw [hexp2, zpow_zero, one_mul]
      exact L.neg.add_mem hm1 (L.neg.smul_mem (t j) he₀_mem'.2)
    rw [hbot, Submodule.mem_bot] at hsec
    exact bbar.ne_zero j (by rw [← hu_pi j, hsec, map_zero])
  have hu_neg (j : Fin r) : ((RatFunc.X : RatFunc F) ^ (k' j)) • u j ∈ L.neg := by
    rw [hu_zpow j (k' j), sub_self, zpow_zero, one_smul]
    have hle2 : k' j - k₀ - 1 ≤ 0 := by have := hk₀_ge j; omega
    have hcoef : (RatFunc.X : RatFunc F) ^ (k' j - k₀ - 1) * (t j : RatFunc F) ∈
        (inftyValuation F).valuationSubring :=
      mul_mem (X_zpow_mem_inftyValuationSubring_of_nonpos hle2) (t j).property
    exact L.neg.add_mem (hwneg_mem j) (L.neg.smul_mem ⟨_, hcoef⟩ he₀_mem'.2)
  exact ⟨u, hu_pi, hu_pos, hu_neg, hk₀_ge⟩

private lemma exists_splitting_basis_succ_of_lifts {V W : Type*} [AddCommGroup V]
    [Module F V] [Module F[X] V] [Module (RatFunc F) V]
    [IsScalarTower F F[X] V] [IsScalarTower F[X] (RatFunc F) V] [IsScalarTower F (RatFunc F) V]
    [AddCommGroup W] [Module F[X] W] [Module (RatFunc F) W] [IsScalarTower F[X] (RatFunc F) W]
    {L : ProjectiveLatticePair F V} {r : ℕ}
    (hr : Module.finrank (RatFunc F) V = r + 1) {k₀ : ℤ} {e₀ : V}
    (he₀_ne : e₀ ≠ 0) (he₀_mem : e₀ ∈ L.globalSection (-k₀))
    (hbot : L.globalSection (-k₀ - 1) = ⊥)
    {π : V →ₗ[RatFunc F] W} (hπ_e₀ : π e₀ = 0)
    (hπ_ker : ∀ {v : V}, π v = 0 → ∃ a : RatFunc F, v = a • e₀)
    {bbar : Module.Basis (Fin r) (RatFunc F) W} {k' : Fin r → ℤ} (hk'_anti : Antitone k')
    (hLbar_eq : ProjectiveLatticePair.mk (L.pos.map (π.restrictScalars F[X]))
      (L.neg.map (π.restrictScalars (inftyValuation F).valuationSubring)) =
      ofBasis (F := F) bbar k')
    {u : Fin r → V} (hu_pi : ∀ j, π (u j) = bbar j) (hu_pos : ∀ j, u j ∈ L.pos)
    (hu_neg : ∀ j, ((RatFunc.X : RatFunc F) ^ (k' j)) • u j ∈ L.neg)
    (hk₀_ge : ∀ j, k' j ≤ k₀) :
    ∃ (b : Module.Basis (Fin (r + 1)) (RatFunc F) V) (k : Fin (r + 1) → ℤ),
      Antitone k ∧ L = ofBasis (F := F) b k := by
  have he₀_mem' := (mem_globalSection_iff L (-k₀) e₀).mp he₀_mem
  rw [neg_neg] at he₀_mem'
  let b_vec : Fin (r + 1) → V := Fin.cons e₀ u
  let k : Fin (r + 1) → ℤ := Fin.cons k₀ k'
  have hk_anti : Antitone k := fun i₁ i₂ hle ↦ by
    rcases Fin.eq_zero_or_eq_succ i₁ with rfl | ⟨j₁, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ i₂ with rfl | ⟨j₂, rfl⟩
    · exact le_rfl
    · simpa [k] using hk₀_ge j₂
    · exact absurd hle (not_le_of_gt (Fin.succ_pos j₁))
    · simpa [k] using hk'_anti (Fin.succ_le_succ_iff.mp hle)
  have hli : LinearIndependent (RatFunc F) b_vec := Fintype.linearIndependent_iff.mpr fun g hg ↦ by
    have hg_succ (j : Fin r) : g j.succ = 0 := by
      have hπg := congr_arg π hg
      rw [map_sum, map_zero, Fin.sum_univ_succ] at hπg
      simp only [b_vec, Fin.cons_zero, Fin.cons_succ, map_smul, hπ_e₀, smul_zero, zero_add,
        hu_pi] at hπg
      exact Fintype.linearIndependent_iff.mp bbar.linearIndependent (fun j ↦ g j.succ) hπg j
    have hg0 : g 0 = 0 := by
      rw [Fin.sum_univ_succ] at hg
      have htail : ∑ j : Fin r, g j.succ • b_vec j.succ = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [hg_succ j, zero_smul]
      rw [htail, add_zero] at hg
      exact (smul_eq_zero.mp hg).resolve_right he₀_ne
    exact fun i ↦ Fin.cases hg0 hg_succ i
  let b : Module.Basis (Fin (r + 1)) (RatFunc F) V :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [hr])
  have hb_apply (i) : b i = b_vec i := by simp [b]
  refine ⟨b, k, hk_anti, ?_⟩
  ext v
  -- Step 1: Verify the positive `F[X]`-lattice component.
  · refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
    · have hπv : π v ∈ (ofBasis (F := F) bbar k').pos := by
        have h := congr_arg ProjectiveLatticePair.pos hLbar_eq; dsimp only at h
        rw [← h]; exact Submodule.mem_map_of_mem hv
      rw [mem_ofBasis_pos_iff] at hπv ⊢
      choose q hq using hπv
      let v₀ := v - ∑ j : Fin r, (algebraMap F[X] (RatFunc F) (q j)) • u j
      have hv₀_pos : v₀ ∈ L.pos := L.pos.sub_mem hv (Submodule.sum_mem _ fun j _ ↦ by
        rw [IsScalarTower.algebraMap_smul]; exact L.pos.smul_mem (q j) (hu_pos j))
      have hπv₀ : π v₀ = 0 := by
        simp only [v₀, map_sub, map_sum, map_smul, hu_pi]
        conv_lhs => rw [← bbar.sum_repr (π v)]
        exact sub_eq_zero.mpr (Finset.sum_congr rfl fun j _ ↦ by rw [hq j])
      obtain ⟨a₀, hv₀_eq⟩ := hπ_ker hπv₀
      rw [hv₀_eq] at hv₀_pos
      obtain ⟨q₀, hq₀⟩ := mem_pos_of_smul_minimal_globalSection he₀_ne he₀_mem hbot hv₀_pos
      let qfull : Fin (r + 1) → F[X] := Fin.cons q₀ q
      have hv_decomp : v = ∑ i : Fin (r + 1), (algebraMap F[X] (RatFunc F) (qfull i)) • b i := by
        rw [Fin.sum_univ_succ]
        simp only [qfull, hb_apply, b_vec, Fin.cons_zero, Fin.cons_succ, ← hq₀, ← hv₀_eq]
        simp [v₀]
      exact fun i ↦ ⟨qfull i, by rw [hv_decomp, b.repr_finset_sum_smul]⟩
    · rw [ofBasis_pos] at hv
      refine Submodule.span_le.mpr ?_ hv
      rintro _ ⟨i, rfl⟩; rw [hb_apply]; exact Fin.cases he₀_mem'.1 hu_pos i
  -- Step 2: Verify the negative `O_∞`-lattice component.
  · refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
    · have hπv : π v ∈ (ofBasis (F := F) bbar k').neg := by
        have h := congr_arg ProjectiveLatticePair.neg hLbar_eq; dsimp only at h
        rw [← h]; exact Submodule.mem_map_of_mem hv
      rw [mem_ofBasis_neg_iff] at hπv ⊢
      let s : Fin r → (inftyValuation F).valuationSubring := fun j ↦ ⟨_, hπv j⟩
      let v₀ := v - ∑ j : Fin r, s j • (((RatFunc.X : RatFunc F) ^ (k' j)) • u j)
      have hv₀_neg : v₀ ∈ L.neg :=
        L.neg.sub_mem hv (Submodule.sum_mem _ fun j _ ↦ L.neg.smul_mem (s j) (hu_neg j))
      have hπv₀ : π v₀ = 0 := by
        simp only [v₀, map_sub, map_sum]
        have hsum_eq : ∑ j : Fin r,
            π (s j • (((RatFunc.X : RatFunc F) ^ (k' j)) • u j)) = π v := by
          conv_rhs => rw [← bbar.sum_repr (π v)]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_inftyValuationSubring_smul, map_smul, hu_pi]; congr 1; dsimp only [s]
          rw [mul_comm _ (bbar.repr (π v) j), mul_assoc,
            ← zpow_add₀ (RatFunc.X_ne_zero (K := F)), neg_add_cancel, zpow_zero, mul_one]
        rw [hsum_eq, sub_self]
      obtain ⟨a₀, hv₀_eq⟩ := hπ_ker hπv₀
      have hv₀_neg' :
          (((RatFunc.X : RatFunc F) ^ (-k₀) * a₀) * (RatFunc.X : RatFunc F) ^ k₀) • e₀ ∈
            L.neg := by
        have heq : ((RatFunc.X : RatFunc F) ^ (-k₀) * a₀) * (RatFunc.X : RatFunc F) ^ k₀ = a₀ := by
          rw [mul_comm _ a₀, mul_assoc, ← zpow_add₀ (RatFunc.X_ne_zero (K := F)),
            neg_add_cancel, zpow_zero, mul_one]
        rwa [heq, ← hv₀_eq]
      have hs₀ : (RatFunc.X : RatFunc F) ^ (-k₀) * a₀ ∈ (inftyValuation F).valuationSubring :=
        mem_neg_of_smul_minimal_globalSection he₀_ne he₀_mem hbot hv₀_neg'
      let cfull : Fin (r + 1) → RatFunc F :=
        Fin.cons a₀ (fun j ↦ (s j : RatFunc F) * (RatFunc.X : RatFunc F) ^ (k' j))
      have hv_sum : v = ∑ i : Fin (r + 1), cfull i • b i := by
        rw [Fin.sum_univ_succ]
        simp only [cfull, hb_apply, b_vec, Fin.cons_zero, Fin.cons_succ, ← hv₀_eq]
        have h1 : ∑ j : Fin r, s j • (((RatFunc.X : RatFunc F) ^ (k' j)) • u j) =
            ∑ j : Fin r, ((s j : RatFunc F) * (RatFunc.X : RatFunc F) ^ (k' j)) • u j :=
          Finset.sum_congr rfl fun j _ ↦ smul_inftyValuationSubring_smul (s j) _ _
        rw [← h1]; simp [v₀]
      intro i
      rw [hv_sum, b.repr_finset_sum_smul]
      refine Fin.cases hs₀ (fun j ↦ ?_) i
      simp only [cfull, k, Fin.cons_succ, s]
      rw [← mul_assoc, mul_comm ((RatFunc.X : RatFunc F) ^ (-k' j)), mul_assoc,
        ← zpow_add₀ (RatFunc.X_ne_zero (K := F)), neg_add_cancel, zpow_zero, mul_one]
      exact hπv j
    · rw [ofBasis_neg] at hv
      refine Submodule.span_le.mpr ?_ hv
      rintro _ ⟨i, rfl⟩; dsimp only; rw [hb_apply]; exact Fin.cases he₀_mem'.2 hu_neg i

private lemma exists_splitting_basis_of_finrank :
    ∀ (r : ℕ) {V : Type u} [AddCommGroup V] [Module F V] [Module F[X] V] [Module (RatFunc F) V]
      [IsScalarTower F F[X] V] [IsScalarTower F[X] (RatFunc F) V] [IsScalarTower F (RatFunc F) V]
      {L : ProjectiveLatticePair F V}, L.IsFullLattice → Module.finrank (RatFunc F) V = r →
      ∃ (b : Module.Basis (Fin r) (RatFunc F) V) (k : Fin r → ℤ),
        Antitone k ∧ L = ofBasis (F := F) b k
  | 0, V, _, _, _, _, _, _, _, L, hL, hr => by
      have hfd : FiniteDimensional (RatFunc F) V := hL.finiteDimensional
      let b : Module.Basis (Fin 0) (RatFunc F) V :=
        (Module.finBasis (RatFunc F) V).reindex (finCongr hr)
      have hsub : Subsingleton V := b.equivFun.toEquiv.subsingleton
      refine ⟨b, Fin.elim0, fun i ↦ i.elim0, ?_⟩
      ext v <;> exact ⟨fun _ ↦ Subsingleton.elim v 0 ▸ zero_mem _,
        fun _ ↦ Subsingleton.elim v 0 ▸ zero_mem _⟩
  | r + 1, V, _, _, _, _, _, _, _, L, hL, hr => by
      obtain ⟨k₀, e₀, he₀_ne, he₀_mem, hmin⟩ :=
        exists_min_twist_globalSection_ne_bot hL (by omega)
      have hbot : L.globalSection (-k₀ - 1) = ⊥ := hmin (-k₀ - 1) (by omega)
      obtain ⟨W, π, hW_finrank, hπ_e₀, hπ_ker, hLbar⟩ :=
        exists_surjective_finrank_eq_and_isFullLattice_map hL hr he₀_ne
      obtain ⟨bbar, k', hk'_anti, hLbar_eq⟩ :=
        exists_splitting_basis_of_finrank r hLbar hW_finrank
      obtain ⟨u, hu_pi, hu_pos, hu_neg, hk₀_ge⟩ :=
        exists_lift_of_map_eq_ofBasis he₀_mem hbot hπ_e₀ hπ_ker hLbar_eq
      exact exists_splitting_basis_succ_of_lifts hr he₀_ne he₀_mem hbot hπ_e₀ hπ_ker hk'_anti
        hLbar_eq hu_pi hu_pos hu_neg hk₀_ge

/-- **Birkhoff–Grothendieck Diagonalization Theorem**: Every full-rank projective lattice pair $L$
in an $F(X)$-vector space $V$ admits a finite $F(X)$-basis $b$ of $V$ and an antitone integer slope
tuple $k_0 \ge k_1 \ge \dots \ge k_{r-1}$ decomposing $L$ as $\mathcal{O}_b(k)$. -/
theorem IsFullLattice.exists_splitting_basis {V : Type*} [AddCommGroup V]
    [Module F V] [Module F[X] V] [Module (RatFunc F) V]
    [IsScalarTower F F[X] V] [IsScalarTower F[X] (RatFunc F) V] [IsScalarTower F (RatFunc F) V]
    {L : ProjectiveLatticePair F V} (hL : L.IsFullLattice) :
    ∃ (b : Module.Basis (Fin (Module.finrank (RatFunc F) V)) (RatFunc F) V)
      (k : Fin (Module.finrank (RatFunc F) V) → ℤ),
      Antitone k ∧ L = ofBasis (F := F) b k :=
  exists_splitting_basis_of_finrank (Module.finrank (RatFunc F) V) hL rfl

end RatFunc.ProjectiveLatticePair

end BirkhoffGrothendieckSplitting

section SlopesEulerCharAndRiemannRoch

open scoped Polynomial

namespace RatFunc.ProjectiveLatticePair

private lemma max_zero_add_one_sub_max_zero (a : ℤ) :
    max (0 : ℤ) (a + 1) - max (0 : ℤ) a = if 0 ≤ a then 1 else 0 := by
  split_ifs <;> omega

private lemma le_of_antitone_of_card_filter_eq {r : ℕ} {k₁ k₂ : Fin r → ℤ}
    (hk₁ : Antitone k₁) (hk₂ : Antitone k₂)
    (hcard : ∀ t : ℤ,
      (Finset.univ.filter fun i : Fin r ↦ t ≤ k₁ i).card =
        (Finset.univ.filter fun i : Fin r ↦ t ≤ k₂ i).card)
    (i₀ : Fin r) : k₁ i₀ ≤ k₂ i₀ := by
  by_contra hlt
  let t := k₁ i₀
  have hsub1 : (Finset.univ.filter fun j : Fin r ↦ j ≤ i₀) ⊆
      Finset.univ.filter fun j : Fin r ↦ t ≤ k₁ j := fun j hj ↦ by
    rw [Finset.mem_filter] at hj ⊢; exact ⟨Finset.mem_univ j, hk₁ hj.2⟩
  have hsub2 : (Finset.univ.filter fun j : Fin r ↦ t ≤ k₂ j) ⊆
      Finset.univ.filter fun j : Fin r ↦ j < i₀ := fun j hj ↦ by
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ j, ?_⟩
    by_contra hge; have := hk₂ (not_lt.mp hge); omega
  have hssub : (Finset.univ.filter fun j : Fin r ↦ j < i₀) ⊂
      Finset.univ.filter fun j : Fin r ↦ j ≤ i₀ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun j hj ↦ ?_, fun heq ↦ ?_⟩
    · rw [Finset.mem_filter] at hj ⊢; exact ⟨Finset.mem_univ j, hj.2.le⟩
    · have hi₀_le : i₀ ∈ Finset.univ.filter fun j : Fin r ↦ j ≤ i₀ := by simp
      rw [← heq] at hi₀_le; simp at hi₀_le
  have hc1 := Finset.card_le_card hsub1
  have hc2 := Finset.card_le_card hsub2
  have hc3 := Finset.card_lt_card hssub
  have hceq := hcard t
  omega

/-- Two antitone integer tuples with identical twisted global section dimension sums at all twists
$m \in \mathbb{Z}$ are equal. -/
theorem eq_of_antitone_of_sum_max_eq {r : ℕ} {k₁ k₂ : Fin r → ℤ}
    (hk₁ : Antitone k₁) (hk₂ : Antitone k₂)
    (hsum : ∀ m : ℤ,
      ∑ i : Fin r, max (0 : ℤ) (m + k₁ i + 1) = ∑ i : Fin r, max (0 : ℤ) (m + k₂ i + 1)) :
    k₁ = k₂ := by
  classical
  have hcard (t : ℤ) : (Finset.univ.filter fun i : Fin r ↦ t ≤ k₁ i).card =
      (Finset.univ.filter fun i : Fin r ↦ t ≤ k₂ i).card := by
    have hdiff (k : Fin r → ℤ) :
        (∑ i : Fin r, max (0 : ℤ) (-t + k i + 1)) -
          (∑ i : Fin r, max (0 : ℤ) ((-t - 1) + k i + 1)) =
          ((Finset.univ.filter fun i : Fin r ↦ t ≤ k i).card : ℤ) := by
      rw [← Finset.sum_sub_distrib, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have heq : (-t - 1) + k i + 1 = -t + k i := by omega
      rw [heq, max_zero_add_one_sub_max_zero]; split_ifs <;> omega
    have h1 := hdiff k₁
    rw [hsum (-t), hsum (-t - 1)] at h1
    exact Nat.cast_injective (h1.symm.trans (hdiff k₂))
  funext i
  exact le_antisymm (le_of_antitone_of_card_filter_eq hk₁ hk₂ hcard i)
    (le_of_antitone_of_card_filter_eq hk₂ hk₁ (fun t ↦ (hcard t).symm) i)

variable {F V : Type*} [Field F] [DecidableEq (RatFunc F)]
  [AddCommGroup V] [Module F V] [Module F[X] V] [Module (RatFunc F) V]
  [IsScalarTower F F[X] V] [IsScalarTower F[X] (RatFunc F) V] [IsScalarTower F (RatFunc F) V]

/-- The canonical antitone Birkhoff–Grothendieck slope tuple
$k_0 \ge k_1 \ge \dots \ge k_{r-1}$ of a full-rank projective lattice pair $L$ in $V$ (defaulting
to $0$ when $L$ is not full-rank). -/
@[expose]
noncomputable def slopes (L : ProjectiveLatticePair F V) :
    Fin (Module.finrank (RatFunc F) V) → ℤ := by
  classical
  exact if hL : L.IsFullLattice then hL.exists_splitting_basis.choose_spec.choose else 0

/-- Definitional unfolding of the canonical Birkhoff–Grothendieck slope tuple `L.slopes`. -/
lemma slopes_def (L : ProjectiveLatticePair F V) :
    L.slopes = by
      classical
      exact if hL : L.IsFullLattice then hL.exists_splitting_basis.choose_spec.choose else 0 :=
  rfl

/-- The degree $\deg(L) = \sum_i k_i$ of a projective lattice pair $L$. -/
@[expose]
noncomputable def degree (L : ProjectiveLatticePair F V) : ℤ :=
  ∑ i : Fin (Module.finrank (RatFunc F) V), L.slopes i

/-- Definitional unfolding of the degree $\deg(L) = \sum_i k_i$. -/
lemma degree_def (L : ProjectiveLatticePair F V) :
    L.degree = ∑ i : Fin (Module.finrank (RatFunc F) V), L.slopes i := rfl

/-- The sheaf Euler characteristic $\chi(L) = \sum_i (k_i + 1) = \mathrm{rk}(L) + \deg(L)$ of a
projective lattice pair $L$ over $\mathbb{P}^1_F$. -/
@[expose]
noncomputable def eulerChar (L : ProjectiveLatticePair F V) : ℤ :=
  ∑ i : Fin (Module.finrank (RatFunc F) V), (L.slopes i + 1)

/-- Definitional unfolding of the sheaf Euler characteristic $\chi(L) = \sum_i (k_i + 1)$. -/
lemma eulerChar_def (L : ProjectiveLatticePair F V) :
    L.eulerChar = ∑ i : Fin (Module.finrank (RatFunc F) V), (L.slopes i + 1) := rfl

/-- Decomposition $\chi(L) = \mathrm{rk}(L) + \deg(L)$. -/
lemma eulerChar_eq_rank_add_degree (L : ProjectiveLatticePair F V) :
    L.eulerChar = Module.finrank (RatFunc F) V + L.degree := by
  simp only [eulerChar_def, degree_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, mul_one, add_comm]

/-- For a full-rank projective lattice pair $L$, its canonical Birkhoff–Grothendieck slope tuple is
antitone. -/
theorem IsFullLattice.antitone_slopes {L : ProjectiveLatticePair F V} (hL : L.IsFullLattice) :
    Antitone L.slopes := by
  simp only [slopes_def, hL, ↓reduceDIte]
  exact hL.exists_splitting_basis.choose_spec.choose_spec.1

/-- Every full-rank projective lattice pair $L$ splits diagonally with respect to its canonical
slope tuple for some $F(X)$-basis $b$ of $V$. -/
theorem IsFullLattice.exists_basis_ofBasis_slopes {L : ProjectiveLatticePair F V}
    (hL : L.IsFullLattice) :
    ∃ b : Module.Basis (Fin (Module.finrank (RatFunc F) V)) (RatFunc F) V,
      L = ofBasis (F := F) b L.slopes := by
  refine ⟨hL.exists_splitting_basis.choose, ?_⟩
  simp only [slopes_def, hL, ↓reduceDIte]
  exact hL.exists_splitting_basis.choose_spec.choose_spec.2

/-- **Exact Riemann–Roch Formula on $\mathbb{P}^1_F$**: For any full-rank projective lattice pair
$L$ and any twist $m \in \mathbb{Z}$,
$\dim_F H^0(L, m) = \sum_i \max(0, m + k_i + 1)$. -/
theorem IsFullLattice.finrank_globalSection {L : ProjectiveLatticePair F V}
    (hL : L.IsFullLattice) (m : ℤ) :
    (Module.finrank F (L.globalSection m) : ℤ) =
      ∑ i : Fin (Module.finrank (RatFunc F) V), max (0 : ℤ) (m + L.slopes i + 1) := by
  obtain ⟨b, hb⟩ := hL.exists_basis_ofBasis_slopes
  conv_lhs => rw [hb]
  exact finrank_globalSection_ofBasis b L.slopes m

/-- Uniqueness of sorted Birkhoff–Grothendieck slopes: if $L$ is the diagonal projective lattice
pair associated to an $F(X)$-basis $b$ and an antitone integer tuple $k$, then the canonical slope
tuple of $L$ equals $k$. -/
theorem slopes_ofBasis_eq_of_antitone
    (b : Module.Basis (Fin (Module.finrank (RatFunc F) V)) (RatFunc F) V)
    {k : Fin (Module.finrank (RatFunc F) V) → ℤ} (hk : Antitone k) :
    (ofBasis (F := F) b k).slopes = k := by
  have hfull : (ofBasis (F := F) b k).IsFullLattice := isFullLattice_ofBasis b k
  refine eq_of_antitone_of_sum_max_eq hfull.antitone_slopes hk fun m ↦ ?_
  rw [← hfull.finrank_globalSection m, finrank_globalSection_ofBasis]

/-- **Riemann–Roch Inequality**: For any full-rank projective lattice pair $L$ and any twist
$m \in \mathbb{Z}$, $\chi(L) + \mathrm{rk}(L) \cdot m \le \dim_F H^0(L, m)$. -/
theorem IsFullLattice.eulerChar_add_rank_mul_le_finrank_globalSection
    {L : ProjectiveLatticePair F V} (hL : L.IsFullLattice) (m : ℤ) :
    L.eulerChar + (Module.finrank (RatFunc F) V : ℤ) * m ≤
      (Module.finrank F (L.globalSection m) : ℤ) := by
  rw [hL.finrank_globalSection m]
  have hsum : L.eulerChar + (Module.finrank (RatFunc F) V : ℤ) * m =
      ∑ i : Fin (Module.finrank (RatFunc F) V), (m + L.slopes i + 1) := by
    simp only [eulerChar_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
    ring
  rw [hsum]
  exact Finset.sum_le_sum fun i _ ↦ le_max_right 0 (m + L.slopes i + 1)

/-- Explicit **Asymptotic Riemann–Roch Formula**: whenever $m \ge -k_i - 1$ for every slope $k_i$
of a full-rank projective lattice pair $L$,
$\dim_F H^0(L, m) = \mathrm{rk}(L) \cdot m + \chi(L)$. -/
theorem IsFullLattice.finrank_globalSection_eq_of_ge {L : ProjectiveLatticePair F V}
    (hL : L.IsFullLattice) {m : ℤ}
    (hm : ∀ i : Fin (Module.finrank (RatFunc F) V), -L.slopes i - 1 ≤ m) :
    (Module.finrank F (L.globalSection m) : ℤ) =
      (Module.finrank (RatFunc F) V : ℤ) * m + L.eulerChar := by
  rw [hL.finrank_globalSection m, eulerChar_def]
  have hmax (i : Fin (Module.finrank (RatFunc F) V)) :
      max (0 : ℤ) (m + L.slopes i + 1) = m + L.slopes i + 1 := by have := hm i; omega
  simp only [hmax, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

/-- **Asymptotic Riemann–Roch Theorem**: For any full-rank projective lattice pair $L$, there
exists an explicit threshold $m_0 \in \mathbb{Z}$ such that for all $m \ge m_0$,
$\dim_F H^0(L, m) = \mathrm{rk}(L) \cdot m + \chi(L)$. -/
theorem IsFullLattice.exists_finrank_globalSection_eq {L : ProjectiveLatticePair F V}
    (hL : L.IsFullLattice) :
    ∃ m₀ : ℤ, ∀ m ≥ m₀,
      (Module.finrank F (L.globalSection m) : ℤ) =
        (Module.finrank (RatFunc F) V : ℤ) * m + L.eulerChar := by
  let m₀ : ℤ := ∑ i : Fin (Module.finrank (RatFunc F) V), max (0 : ℤ) (-L.slopes i - 1)
  refine ⟨m₀, fun m hm ↦ hL.finrank_globalSection_eq_of_ge fun i ↦ ?_⟩
  have hle : max (0 : ℤ) (-L.slopes i - 1) ≤ m₀ :=
    Finset.single_le_sum (fun _ _ ↦ le_max_left (0 : ℤ) _) (Finset.mem_univ i)
  exact ((le_max_right (0 : ℤ) _).trans hle).trans hm

/-- **Minkowski's Nonzero Global Section Theorem (dimension form)**: If
$0 < \dim_F H^0(L, m)$, then there exists a nonzero vector $v \in H^0(L, m)$. -/
theorem exists_ne_zero_mem_globalSection_of_finrank_pos {W : Type*} [AddCommGroup W]
    [Module F W] [Module F[X] W] [Module (RatFunc F) W]
    [IsScalarTower F F[X] W] [IsScalarTower F (RatFunc F) W]
    {L : ProjectiveLatticePair F W} {m : ℤ}
    (hpos : 0 < Module.finrank F (L.globalSection m)) :
    ∃ v : W, v ≠ 0 ∧ v ∈ L.globalSection m := by
  have hne : L.globalSection m ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hpos; exact Nat.lt_irrefl 0 hpos
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨v, hv_ne, hv_mem⟩

/-- **Minkowski's Nonzero Global Section Theorem**: For any full-rank projective lattice pair $L$
and any twist $m \in \mathbb{Z}$ satisfying $\chi(L) + \mathrm{rk}(L) \cdot m > 0$, there exists a
nonzero global section $0 \ne v \in H^0(L, m)$. -/
theorem IsFullLattice.exists_ne_zero_mem_globalSection {L : ProjectiveLatticePair F V}
    (hL : L.IsFullLattice) {m : ℤ}
    (hchi : 0 < L.eulerChar + (Module.finrank (RatFunc F) V : ℤ) * m) :
    ∃ v : V, v ≠ 0 ∧ v ∈ L.globalSection m := by
  have hle := hL.eulerChar_add_rank_mul_le_finrank_globalSection m
  exact exists_ne_zero_mem_globalSection_of_finrank_pos (by omega)

/-- The Euler characteristic of any diagonal projective lattice pair $\mathcal{O}_b(k)$ (without
requiring $k$ to be sorted) equals $\sum_i (k_i + 1)$. -/
@[simp, grind =]
theorem eulerChar_ofBasis {ι : Type*} [Fintype ι] (b : Module.Basis ι (RatFunc F) V)
    (k : ι → ℤ) :
    (ofBasis (F := F) b k).eulerChar = ∑ i : ι, (k i + 1) := by
  have hfull : (ofBasis (F := F) b k).IsFullLattice := isFullLattice_ofBasis b k
  obtain ⟨m₁, hm₁⟩ := hfull.exists_finrank_globalSection_eq
  let m₂ : ℤ := ∑ i : ι, max (0 : ℤ) (-k i - 1)
  let m : ℤ := max m₁ m₂
  have hrr1 := hm₁ m (le_max_left m₁ m₂)
  have hrr2 := finrank_globalSection_ofBasis b k m
  have hmax (i : ι) : max (0 : ℤ) (m + k i + 1) = m + k i + 1 := by
    have hle1 : max (0 : ℤ) (-k i - 1) ≤ m₂ :=
      Finset.single_le_sum (fun _ _ ↦ le_max_left (0 : ℤ) _) (Finset.mem_univ i)
    have hle2 : -k i - 1 ≤ m := ((le_max_right (0 : ℤ) _).trans hle1).trans (le_max_right m₁ m₂)
    omega
  simp only [hmax, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hrr2
  have hcard : (Finset.univ : Finset ι).card = Module.finrank (RatFunc F) V := by
    rw [Finset.card_univ, Module.finrank_eq_card_basis b]
  rw [hcard] at hrr2
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
  linarith

/-- The degree of any diagonal projective lattice pair $\mathcal{O}_b(k)$ equals $\sum_i k_i$. -/
@[simp, grind =]
theorem degree_ofBasis {ι : Type*} [Fintype ι] (b : Module.Basis ι (RatFunc F) V) (k : ι → ℤ) :
    (ofBasis (F := F) b k).degree = ∑ i : ι, k i := by
  have h := eulerChar_eq_rank_add_degree (ofBasis (F := F) b k)
  rw [eulerChar_ofBasis, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Module.finrank_eq_card_basis b, nsmul_eq_mul, mul_one] at h
  linarith

/-- The Euler characteristic of the trivial projective lattice pair
$\mathcal{O}_b^{\mathrm{triv}}$ associated to a finite $F(X)$-basis $b$ equals $\mathrm{rk}(V)$. -/
@[simp, grind =]
theorem eulerChar_trivial {ι : Type*} [Finite ι] (b : Module.Basis ι (RatFunc F) V) :
    (trivial (F := F) b).eulerChar = Module.finrank (RatFunc F) V := by
  cases nonempty_fintype ι
  rw [trivial_def, eulerChar_ofBasis]
  simp [Module.finrank_eq_card_basis b]

/-- The degree of the trivial projective lattice pair $\mathcal{O}_b^{\mathrm{triv}}$ on a finite
$F(X)$-basis $b$ is $0$. -/
@[simp, grind =]
theorem degree_trivial {ι : Type*} [Finite ι] (b : Module.Basis ι (RatFunc F) V) :
    (trivial (F := F) b).degree = 0 := by
  have h := eulerChar_eq_rank_add_degree (trivial (F := F) b)
  rw [eulerChar_trivial] at h
  linarith

/-- Invariance of sorted Birkhoff–Grothendieck slopes under $F(X)$-linear isomorphisms. -/
theorem IsFullLattice.slopes_map {W : Type*} [AddCommGroup W] [Module F W] [Module F[X] W]
    [Module (RatFunc F) W] [IsScalarTower F F[X] W] [IsScalarTower F[X] (RatFunc F) W]
    [IsScalarTower F (RatFunc F) W] {L : ProjectiveLatticePair F V} (hL : L.IsFullLattice)
    (f : V ≃ₗ[RatFunc F] W) :
    (L.map f).slopes = L.slopes ∘ (finCongr (LinearEquiv.finrank_eq f)).symm := by
  have hmap : (L.map f).IsFullLattice := hL.map f
  refine eq_of_antitone_of_sum_max_eq hmap.antitone_slopes
    (fun i j hij ↦ hL.antitone_slopes hij) fun m ↦ ?_
  rw [← hmap.finrank_globalSection m, LinearEquiv.finrank_eq (globalSectionMapEquiv f L m).symm,
    hL.finrank_globalSection m]
  exact ((finCongr (LinearEquiv.finrank_eq f)).symm.sum_comp
    (fun i ↦ max (0 : ℤ) (m + L.slopes i + 1))).symm

/-- Canonical slopes of the trivial projective lattice pair $\mathcal{O}_b^{\mathrm{triv}}$ on a
finite $F(X)$-basis $b$ vanish identically. -/
@[simp, grind =]
theorem slopes_trivial {ι : Type*} [Finite ι] (b : Module.Basis ι (RatFunc F) V) :
    (trivial (F := F) b).slopes = 0 := by
  cases nonempty_fintype ι
  let e : ι ≃ Fin (Module.finrank (RatFunc F) V) :=
    Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm
  have hrg : Set.range (b.reindex e) = Set.range b := by
    ext x; simp only [Module.Basis.coe_reindex, Set.mem_range, Function.comp_apply]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨e.symm j, hj⟩, fun ⟨i, hi⟩ ↦ ⟨e i, by simpa using hi⟩⟩
  have htriv : trivial (F := F) b = trivial (F := F) (b.reindex e) :=
    ProjectiveLatticePair.ext (by rw [trivial_pos, trivial_pos, hrg])
      (by rw [trivial_neg, trivial_neg, hrg])
  rw [htriv, trivial_def]
  exact slopes_ofBasis_eq_of_antitone (b.reindex e) fun _ _ _ ↦ le_rfl

/-- Invariance of the sheaf Euler characteristic $\chi(L)$ under $F(X)$-linear isomorphisms. -/
theorem IsFullLattice.eulerChar_map {W : Type*} [AddCommGroup W] [Module F W] [Module F[X] W]
    [Module (RatFunc F) W] [IsScalarTower F F[X] W] [IsScalarTower F[X] (RatFunc F) W]
    [IsScalarTower F (RatFunc F) W] {L : ProjectiveLatticePair F V} (hL : L.IsFullLattice)
    (f : V ≃ₗ[RatFunc F] W) :
    (L.map f).eulerChar = L.eulerChar := by
  simp only [eulerChar_def, hL.slopes_map f, Function.comp_apply]
  exact (finCongr (LinearEquiv.finrank_eq f)).symm.sum_comp (fun i ↦ L.slopes i + 1)

/-- Invariance of the degree $\deg(L)$ under $F(X)$-linear isomorphisms. -/
theorem IsFullLattice.degree_map {W : Type*} [AddCommGroup W] [Module F W] [Module F[X] W]
    [Module (RatFunc F) W] [IsScalarTower F F[X] W] [IsScalarTower F[X] (RatFunc F) W]
    [IsScalarTower F (RatFunc F) W] {L : ProjectiveLatticePair F V} (hL : L.IsFullLattice)
    (f : V ≃ₗ[RatFunc F] W) :
    (L.map f).degree = L.degree := by
  simp only [degree_def, hL.slopes_map f, Function.comp_apply]
  exact (finCongr (LinearEquiv.finrank_eq f)).symm.sum_comp L.slopes

/-- Twisting $L$ at infinity by $t \in \mathbb{Z}$ shifts all slopes by $t$. -/
theorem IsFullLattice.slopes_twist {L : ProjectiveLatticePair F V} (hL : L.IsFullLattice)
    (t : ℤ) :
    (L.twist t).slopes = fun i ↦ L.slopes i + t := by
  have htw : (L.twist t).IsFullLattice := hL.twist t
  refine eq_of_antitone_of_sum_max_eq htw.antitone_slopes
    (fun i j hij ↦ by have := hL.antitone_slopes hij; omega) fun m ↦ ?_
  rw [← htw.finrank_globalSection m, globalSection_twist, hL.finrank_globalSection (m + t)]
  exact Finset.sum_congr rfl fun i _ ↦ by congr 2; ring

/-- Twisting $L$ at infinity by $t \in \mathbb{Z}$ shifts $\chi(L)$ by $\mathrm{rk}(V) \cdot t$. -/
theorem IsFullLattice.eulerChar_twist {L : ProjectiveLatticePair F V} (hL : L.IsFullLattice)
    (t : ℤ) :
    (L.twist t).eulerChar = L.eulerChar + (Module.finrank (RatFunc F) V : ℤ) * t := by
  simp only [eulerChar_def, hL.slopes_twist t]
  have hrew (i : Fin (Module.finrank (RatFunc F) V)) :
      L.slopes i + t + 1 = (L.slopes i + 1) + t := by ring
  simp only [hrew, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- Twisting $L$ at infinity by $t \in \mathbb{Z}$ shifts $\deg(L)$ by $\mathrm{rk}(V) \cdot t$. -/
theorem IsFullLattice.degree_twist {L : ProjectiveLatticePair F V} (hL : L.IsFullLattice)
    (t : ℤ) :
    (L.twist t).degree = L.degree + (Module.finrank (RatFunc F) V : ℤ) * t := by
  simp only [degree_def, hL.slopes_twist t, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul]

/-- Scaling $L^-$ by $a \in F(X)^\times$ shifts $\chi(L)$ by $\mathrm{rk}(V) \cdot \deg(a)$. -/
theorem IsFullLattice.eulerChar_scaleNeg {L : ProjectiveLatticePair F V} (hL : L.IsFullLattice)
    (a : (RatFunc F)ˣ) :
    (L.scaleNeg a).eulerChar =
      L.eulerChar + (Module.finrank (RatFunc F) V : ℤ) * (a : RatFunc F).intDegree := by
  rw [scaleNeg_eq_twist_intDegree, hL.eulerChar_twist]

/-- Scaling $L^+$ by $a \in F(X)^\times$ shifts $\chi(L)$ by $-\mathrm{rk}(V) \cdot \deg(a)$. -/
theorem IsFullLattice.eulerChar_scalePos {L : ProjectiveLatticePair F V} (hL : L.IsFullLattice)
    (a : (RatFunc F)ˣ) :
    (L.scalePos a).eulerChar =
      L.eulerChar - (Module.finrank (RatFunc F) V : ℤ) * (a : RatFunc F).intDegree := by
  have hsp : (L.scalePos a).IsFullLattice := (isFullLattice_scalePos_iff L a).mpr hL
  have hmap := hsp.eulerChar_map (DistribMulAction.toLinearEquiv (RatFunc F) V a⁻¹)
  rw [map_smul_scalePos_eq_scaleNeg, hL.eulerChar_scaleNeg] at hmap
  have hdeg : ((↑a⁻¹ : RatFunc F)).intDegree = -(a : RatFunc F).intDegree := by
    have hmul := intDegree_mul (Units.ne_zero a) (Units.ne_zero a⁻¹)
    rw [Units.mul_inv, intDegree_one] at hmul; omega
  rw [hdeg] at hmap
  linarith

end RatFunc.ProjectiveLatticePair

end SlopesEulerCharAndRiemannRoch

section ProjectiveLatticeIsotropicSections

open scoped Polynomial

namespace RatFunc.ProjectiveLatticePair

/-- **Isotropic Global Lattice Section Theorem**: Let $\mathbb{F}_q$ be a finite field, let $V$ be
an $\mathbb{F}_q(X)$-vector space with $5 \le \dim_{\mathbb{F}_q(X)} V$, let $L$ be a full-rank
projective lattice pair in $V$, and let $Q$ be a quadratic form on $V$. Then there exist a twist
$m \in \mathbb{Z}$ and a nonzero vector $v \in H^0(L, m)$ such that $Q(v) = 0$. -/
theorem IsFullLattice.exists_ne_zero_mem_globalSection_and_eq_zero {Fq V : Type*} [Field Fq]
    [Finite Fq] [DecidableEq (RatFunc Fq)] [AddCommGroup V] [Module Fq V] [Module Fq[X] V]
    [Module (RatFunc Fq) V] [IsScalarTower Fq Fq[X] V] [IsScalarTower Fq[X] (RatFunc Fq) V]
    [IsScalarTower Fq (RatFunc Fq) V] {L : ProjectiveLatticePair Fq V} (hL : L.IsFullLattice)
    (Q : QuadraticForm (RatFunc Fq) V) (hdim : 5 ≤ Module.finrank (RatFunc Fq) V) :
    ∃ (m : ℤ) (v : V), v ≠ 0 ∧ v ∈ L.globalSection m ∧ Q v = 0 := by
  obtain ⟨v₀, hv₀_ne, hv₀_zero⟩ :=
    QuadraticMap.exists_ne_zero_eq_zero_of_finrank_ge_five (Fq := Fq) Q hdim
  obtain ⟨b, hb⟩ := hL.exists_basis_ofBasis_slopes
  let D : Fq[X] := ∏ i : Fin (Module.finrank (RatFunc Fq) V), (b.repr v₀ i).denom
  have hD_rf : algebraMap Fq[X] (RatFunc Fq) D ≠ 0 :=
    RatFunc.algebraMap_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ RatFunc.denom_ne_zero _)
  let v : V := (algebraMap Fq[X] (RatFunc Fq) D) • v₀
  have hv_ne : v ≠ 0 := smul_ne_zero hD_rf hv₀_ne
  have hv_Q : Q v = 0 := by rw [QuadraticMap.map_smul, hv₀_zero, smul_zero]
  have hpoly (i : Fin (Module.finrank (RatFunc Fq) V)) :
      ∃ p : Fq[X], b.repr v i = algebraMap Fq[X] (RatFunc Fq) p := by
    have hdvd : (b.repr v₀ i).denom ∣ D :=
      Finset.dvd_prod_of_mem (fun j ↦ (b.repr v₀ j).denom) (Finset.mem_univ i)
    obtain ⟨p, hp⟩ := RatFunc.exists_algebraMap_mul_eq_of_denom_dvd hdvd
    exact ⟨p, by simp only [v, map_smul, smul_apply, smul_eq_mul, hp]⟩
  choose p hp using hpoly
  let m : ℤ := ∑ i : Fin (Module.finrank (RatFunc Fq) V),
    (max (0 : ℤ) (-L.slopes i) + ((p i).natDegree : ℤ))
  refine ⟨m, v, hv_ne, ?_, hv_Q⟩
  rw [hb, mem_globalSection_iff, mem_ofBasis_pos_iff, mem_ofBasis_neg_iff]
  refine ⟨fun i ↦ ⟨p i, hp i⟩, fun i ↦ ?_⟩
  rw [map_smul, smul_apply, hp i, smul_eq_mul, ← mul_assoc,
    ← zpow_add₀ (RatFunc.X_ne_zero (K := Fq))]
  have hexp : -L.slopes i + -m = -(m + L.slopes i) := by omega
  rw [hexp, polynomial_mem_inftySubring_iff_mem_degreeLT, Polynomial.mem_degreeLT]
  have hm_ge : max (0 : ℤ) (-L.slopes i) + ((p i).natDegree : ℤ) ≤ m :=
    Finset.single_le_sum
      (f := fun j : Fin (Module.finrank (RatFunc Fq) V) ↦
        max (0 : ℤ) (-L.slopes j) + ((p j).natDegree : ℤ))
      (fun _ _ ↦ add_nonneg (le_max_left (0 : ℤ) _) (Nat.cast_nonneg _)) (Finset.mem_univ i)
  have hbound : ((p i).natDegree : ℤ) < (m + L.slopes i + 1).toNat := by
    have := le_max_right (0 : ℤ) (-L.slopes i); omega
  exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast hbound)

end RatFunc.ProjectiveLatticePair

end ProjectiveLatticeIsotropicSections
