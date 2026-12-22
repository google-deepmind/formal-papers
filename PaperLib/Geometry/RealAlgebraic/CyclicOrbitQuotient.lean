/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.SemialgebraicTriangulation
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Topology.Covering.Quotient
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.EulerCharacteristic

/-!
# Polynomial Orbit Quotients and Free-Locus Covering Maps

Every compact semialgebraic subset of `ι → ℝ` (`[Finite ι]`) has `TauCeti.FiniteCWType`, and any
finite group `G` acting linearly on `ι → ℝ` admits an explicit polynomial orbit-quotient map
`TauCeti.polyOrbitMap ρ` whose restriction to the complement of the fixed-point locus
`fixedLocus ρ S` for a prime-order group `|G| = p` is a `p`-sheeted covering map onto its quotient
image.

## Main declarations

- `TauCeti.finiteCWType_of_isCompact_isSemialgebraic`: every compact semialgebraic subset of
  `ι → ℝ` (`[Finite ι]`) has `FiniteCWType`.
- `TauCeti.BoundedMonomial`, `TauCeti.orbitPoly`, `TauCeti.orbitPolyCoeffs`,
  `TauCeti.polyOrbitMap`: characteristic orbit polynomial and polynomial orbit-quotient map
  separating `G`-orbits.
- `TauCeti.orbitMap_eq_iff`, `TauCeti.isSemialgebraicMap_orbitMap`, `TauCeti.continuous_orbitMap`:
  orbit separation via `MvPolynomial.funext`, semialgebraicity, and continuity.
- `TauCeti.fixedLocus`, `TauCeti.isClosed_fixedLocus`, `TauCeti.isSemialgebraic_fixedLocus`,
  `TauCeti.isCoveringMap_orbitMap_free`: fixed-point locus and `p`-sheeted covering map.

## References

* Jaiung Jun, Alex Sistko, *Coefficient Quivers, $\mathbb{F}_1$-Representations, and Euler
  Characteristics of Quiver Grassmannians*, arXiv:2112.06291 (2021) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open Set Topology MvPolynomial TauCeti.SetLike

namespace TauCeti

/-! ## 1. `FiniteCWType` for Compact Semialgebraic Sets -/

section CompactSemialgebraicCW

/-- Every compact semialgebraic subset `S ⊆ (ι → ℝ)` (`[Finite ι]`) has `FiniteCWType`. -/
theorem finiteCWType_of_isCompact_isSemialgebraic {ι : Type} [Finite ι]
    {S : Set (ι → ℝ)} (hScomp : IsCompact S) (hSsa : IsSemialgebraic S) :
    FiniteCWType S := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let n : ℕ := Fintype.card ι
  let eIdx : ι ≃ Fin n := Fintype.equivFin ι
  let eHomeo : (Fin n → ℝ) ≃ₜ (ι → ℝ) := (Homeomorph.piCongrLeft (Y := fun _ ↦ ℝ) eIdx).symm
  let S₀ : Set (Fin n → ℝ) := eHomeo ⁻¹' S
  have hS₀comp : IsCompact S₀ := eHomeo.isCompact_preimage.mpr hScomp
  have hS₀sa : IsSemialgebraic S₀ := by
    have hpre : S₀ = (fun x : Fin n → ℝ ↦ x ∘ eIdx) ⁻¹' S := rfl
    rw [hpre]; exact hSsa.preimage_comp eIdx
  obtain ⟨m, K, Φ, _, _, _⟩ := AlgebraicGeometry.exists_triangulation_compact_semialgebraic
    hS₀comp hS₀sa (k := 0) (T := Fin.elim0) (fun j ↦ Fin.elim0 j) (fun j ↦ Fin.elim0 j)
    (fun j ↦ Fin.elim0 j)
  let eS : S₀ ≃ₜ S :=
    { toFun := fun x ↦ ⟨eHomeo x.val, x.property⟩
      invFun := fun y ↦ ⟨eHomeo.symm y.val, by
        change eHomeo (eHomeo.symm y.val) ∈ S
        rw [eHomeo.apply_symm_apply]; exact y.property⟩
      left_inv := fun x ↦ Subtype.ext (eHomeo.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (eHomeo.apply_symm_apply y.val)
      continuous_toFun := (eHomeo.continuous.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := (eHomeo.symm.continuous.comp continuous_subtypeVal).subtype_mk
        (fun y ↦ by
          change eHomeo (eHomeo.symm y.val) ∈ S
          rw [eHomeo.apply_symm_apply]; exact y.property) }
  exact (Φ.trans eS).symm.finiteCWType

end CompactSemialgebraicCW

/-! ## 2. Polynomial Orbit Quotient Map and Orbit Separation -/

section OrbitQuotient

/-- Monomial exponents of total degree at most `d` in variables `σ`. -/
abbrev BoundedMonomial (σ : Type) (d : ℕ) : Type :=
  { m : σ →₀ ℕ // m.sum (fun _ k ↦ k) ≤ d }

instance instFintypeBoundedMonomial (σ : Type) [Fintype σ] [DecidableEq σ] (d : ℕ) :
    Fintype (BoundedMonomial σ d) := by
  let f : BoundedMonomial σ d → (σ → Fin (d + 1)) := fun m i ↦
    ⟨m.val i, Nat.lt_succ_of_le <| by
      by_cases hi : i ∈ m.val.support
      · exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi).trans m.property
      · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _⟩
  have hf : Function.Injective f := fun m₁ m₂ h ↦ Subtype.ext <| Finsupp.ext fun i ↦
    congrArg Fin.val (congrFun h i)
  exact Fintype.ofInjective f hf

/-- Characteristic orbit polynomial `Q_x(T, u) = ∏_{g ∈ G} (T - ∑ i, u_i (ρ g x)_i)`. -/
def orbitPoly {ι G : Type} [Fintype ι] [Group G] [Fintype G]
    (ρ : G →* ((ι → ℝ) →ₗ[ℝ] (ι → ℝ))) (x : ι → ℝ) :
    MvPolynomial (Option ι) ℝ :=
  ∏ g : G, (X none - ∑ i : ι, C ((ρ g x) i) * X (some i))

theorem orbitPoly_totalDegree_le {ι G : Type} [Fintype ι] [Group G] [Fintype G]
    (ρ : G →* ((ι → ℝ) →ₗ[ℝ] (ι → ℝ))) (x : ι → ℝ) :
    (orbitPoly ρ x).totalDegree ≤ Fintype.card G := by
  refine (MvPolynomial.totalDegree_finsetProd (Finset.univ : Finset G)
    (fun g ↦ X none - ∑ i : ι, C ((ρ g x) i) * X (some i))).trans ?_
  have hterm : ∀ g : G, (X none - ∑ i : ι, C ((ρ g x) i) * X (some i)).totalDegree ≤ 1 := fun g ↦ by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    calc (C ((ρ g x) i) : MvPolynomial (Option ι) ℝ).totalDegree +
          (X (some i) : MvPolynomial (Option ι) ℝ).totalDegree
        ≤ 0 + 1 := add_le_add (by simp) (by simp)
      _ = 1 := zero_add 1
  calc ∑ g ∈ (Finset.univ : Finset G),
        ((X none - ∑ i : ι, C ((ρ g x) i) * X (some i) : MvPolynomial (Option ι) ℝ).totalDegree)
      ≤ ∑ _g ∈ (Finset.univ : Finset G), 1 := Finset.sum_le_sum fun g _ ↦ hterm g
    _ = Fintype.card G := by simp

theorem coeff_orbitPoly_eq_zero_of_not_le {ι G : Type} [Fintype ι] [Group G] [Fintype G]
    (ρ : G →* ((ι → ℝ) →ₗ[ℝ] (ι → ℝ))) (x : ι → ℝ) {m : Option ι →₀ ℕ}
    (hm : ¬ m.sum (fun _ k ↦ k) ≤ Fintype.card G) :
    (orbitPoly ρ x).coeff m = 0 := by
  by_contra hnz
  have hmem : m ∈ (orbitPoly ρ x).support := MvPolynomial.mem_support_iff.mpr hnz
  have hdeg : m.sum (fun _ k ↦ k) ≤ (orbitPoly ρ x).totalDegree :=
    Finset.le_sup (f := fun s : Option ι →₀ ℕ ↦ s.sum fun _ e ↦ e) hmem
  exact hm (hdeg.trans (orbitPoly_totalDegree_le ρ x))

/-- Explicit polynomial coefficients of the orbit-quotient map `polyOrbitMap ρ`. -/
def orbitPolyCoeffs {ι G : Type} [Fintype ι] [Group G] [Fintype G] [DecidableEq ι]
    (ρ : G →* ((ι → ℝ) →ₗ[ℝ] (ι → ℝ))) :
    BoundedMonomial (Option ι) (Fintype.card G) → MvPolynomial ι ℝ :=
  let Qtilde : MvPolynomial (Option ι) (MvPolynomial ι ℝ) :=
    ∏ g : G, (X none - ∑ i : ι, C (∑ j : ι, C ((ρ g (Pi.single j 1)) i) * X j) * X (some i))
  fun m ↦ Qtilde.coeff m.val

/-- Polynomial orbit-quotient map `π : (ι → ℝ) → (BoundedMonomial (Option ι) |G| → ℝ)`. -/
def polyOrbitMap {ι G : Type} [Fintype ι] [Group G] [Fintype G]
    (ρ : G →* ((ι → ℝ) →ₗ[ℝ] (ι → ℝ))) (x : ι → ℝ) :
    BoundedMonomial (Option ι) (Fintype.card G) → ℝ :=
  fun m ↦ (orbitPoly ρ x).coeff m.val

@[simp]
theorem orbitMap_apply {ι G : Type} [Fintype ι] [Group G] [Fintype G]
    (ρ : G →* ((ι → ℝ) →ₗ[ℝ] (ι → ℝ))) (x : ι → ℝ)
    (m : BoundedMonomial (Option ι) (Fintype.card G)) :
    polyOrbitMap ρ x m = (orbitPoly ρ x).coeff m.val := rfl

theorem orbitMap_eq_eval {ι G : Type} [Fintype ι] [Group G] [Fintype G] [DecidableEq ι]
    (ρ : G →* ((ι → ℝ) →ₗ[ℝ] (ι → ℝ))) (x : ι → ℝ)
    (m : BoundedMonomial (Option ι) (Fintype.card G)) :
    polyOrbitMap ρ x m = MvPolynomial.eval x (orbitPolyCoeffs ρ m) := by
  let Qtilde : MvPolynomial (Option ι) (MvPolynomial ι ℝ) :=
    ∏ g : G, (X none - ∑ i : ι, C (∑ j : ι, C ((ρ g (Pi.single j 1)) i) * X j) * X (some i))
  have hmap : MvPolynomial.map (MvPolynomial.eval x) Qtilde = orbitPoly ρ x := by
    dsimp only [Qtilde, orbitPoly]
    rw [map_prod]
    refine Finset.prod_congr rfl fun g _ ↦ ?_
    rw [map_sub, map_X, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_C, map_X, map_sum]
    congr 2
    have hx : x = ∑ j : ι, x j • Pi.single j (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    have hl : (ρ g x) i = ∑ j : ι, (ρ g (Pi.single j 1)) i * x j := by
      conv_lhs => rw [hx, map_sum]
      simp only [LinearMap.map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hl]
    exact Finset.sum_congr rfl fun j _ ↦ by simp
  change (orbitPoly ρ x).coeff m.val = MvPolynomial.eval x (Qtilde.coeff m.val)
  rw [← hmap, MvPolynomial.coeff_map]

theorem isSemialgebraicMap_orbitMap {ι G : Type} [Fintype ι] [Group G] [Fintype G]
    (ρ : G →* ((ι → ℝ) →ₗ[ℝ] (ι → ℝ))) :
    IsSemialgebraicMap (polyOrbitMap ρ) := by
  classical
  have heq : polyOrbitMap ρ = fun x m ↦ MvPolynomial.eval x (orbitPolyCoeffs ρ m) :=
    funext fun x ↦ funext fun m ↦ orbitMap_eq_eval ρ x m
  rw [heq]; exact isSemialgebraicMap_eval (orbitPolyCoeffs ρ)

@[continuity]
theorem continuous_orbitMap {ι G : Type} [Fintype ι] [Group G] [Fintype G]
    (ρ : G →* ((ι → ℝ) →ₗ[ℝ] (ι → ℝ))) : Continuous (polyOrbitMap ρ) := by
  classical
  have heq : polyOrbitMap ρ = fun x m ↦ MvPolynomial.eval x (orbitPolyCoeffs ρ m) :=
    funext fun x ↦ funext fun m ↦ orbitMap_eq_eval ρ x m
  rw [heq]; exact continuous_pi fun m ↦ MvPolynomial.continuous_eval _

theorem polyOrbitMap_smul {ι G : Type} [Fintype ι] [Group G] [Fintype G]
    (ρ : G →* ((ι → ℝ) →ₗ[ℝ] (ι → ℝ))) (g : G) (x : ι → ℝ) :
    polyOrbitMap ρ (ρ g x) = polyOrbitMap ρ x := by
  ext m; change (orbitPoly ρ (ρ g x)).coeff m.val = (orbitPoly ρ x).coeff m.val
  congr 2; dsimp only [orbitPoly]
  refine Fintype.prod_equiv (Equiv.mulRight g) _ _ fun h ↦ ?_
  simp [map_mul, mul_apply_eq_comp]

/-- The polynomial orbit quotient map `polyOrbitMap ρ` separates `G`-orbits. -/
theorem orbitMap_eq_iff {ι G : Type} [Fintype ι] [Group G] [Fintype G]
    (ρ : G →* ((ι → ℝ) →ₗ[ℝ] (ι → ℝ))) (x y : ι → ℝ) :
    polyOrbitMap ρ x = polyOrbitMap ρ y ↔ ∃ g : G, ρ g x = y := by
  classical
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hpoly : orbitPoly ρ x = orbitPoly ρ y := by
      ext m
      by_cases hm : m.sum (fun _ k ↦ k) ≤ Fintype.card G
      · exact congrFun heq ⟨m, hm⟩
      · rw [coeff_orbitPoly_eq_zero_of_not_le ρ x hm, coeff_orbitPoly_eq_zero_of_not_le ρ y hm]
    by_contra hnot; push Not at hnot
    let P : MvPolynomial ι ℝ := ∏ g : G, ∑ i : ι, C (y i - (ρ g x) i) * X i
    have hPne : P ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]; intro g _
      have hne : y - ρ g x ≠ 0 := sub_ne_zero.mpr (hnot g).symm
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
      intro h0
      have hc := congrArg (fun p : MvPolynomial ι ℝ ↦ p.coeff (Finsupp.single i₀ 1)) h0
      simp only [AddMonoidAlgebra.coeff_zero, coeff_sum, coeff_C_mul, MvPolynomial.coeff_X] at hc
      have hsum : (∑ i : ι, (y i - (ρ g x) i) *
          if Finsupp.single i₀ (1 : ℕ) = Finsupp.single i 1 then (1 : ℝ) else 0) =
          y i₀ - (ρ g x) i₀ := by
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro j _ hj
          have hneq : Finsupp.single i₀ (1 : ℕ) ≠ Finsupp.single j 1 := fun h ↦
            hj (Finsupp.single_left_injective one_ne_zero h.symm)
          simp [hneq]
        · intro hj; exact (hj (Finset.mem_univ _)).elim
      rw [hsum] at hc; exact hi₀ hc
    have hPzero : P = 0 := MvPolynomial.funext fun u ↦ by
      have heval := congrArg (MvPolynomial.eval (fun a : Option ι ↦
        a.elim (∑ i : ι, u i * y i) u)) hpoly
      simp only [orbitPoly, map_prod, map_sub, eval_X, map_sum, map_mul, eval_C,
        Option.elim_none, Option.elim_some] at heval
      have hrhs : (∏ g : G, (∑ i : ι, u i * y i - ∑ i : ι, (ρ g y) i * u i)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ (1 : G)) ?_
        simp [map_one, mul_comm, sub_self]
      rw [hrhs] at heval
      have hPval : MvPolynomial.eval u P =
          ∏ g : G, (∑ i : ι, u i * y i - ∑ i : ι, (ρ g x) i * u i) := by
        simp only [P, map_prod, map_sum, map_mul, eval_C, eval_X]
        refine Finset.prod_congr rfl fun g _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hPval, map_zero]
      exact heval
    exact hPne hPzero
  · rintro ⟨g, rfl⟩; exact (polyOrbitMap_smul ρ g x).symm

end OrbitQuotient

/-! ## 3. Prime-Order Free Locus Covering Map -/

section FreeLocusCovering

/-- Fixed-point locus `{x ∈ S | ∀ g : G, ρ g x = x}` inside a `G`-invariant subset `S`. -/
def fixedLocus {ι G : Type} [Group G] (ρ : G →* ((ι → ℝ) →ₗ[ℝ] (ι → ℝ))) (S : Set (ι → ℝ)) :
    Set (ι → ℝ) :=
  { x ∈ S | ∀ g : G, ρ g x = x }

@[simp]
theorem mem_fixedLocus {ι G : Type} [Group G] (ρ : G →* ((ι → ℝ) →ₗ[ℝ] (ι → ℝ)))
    (S : Set (ι → ℝ)) (x : ι → ℝ) :
    x ∈ fixedLocus ρ S ↔ x ∈ S ∧ ∀ g : G, ρ g x = x := Iff.rfl

theorem isClosed_fixedLocus {ι G : Type} [Finite ι] [Group G]
    (ρ : G →* ((ι → ℝ) →ₗ[ℝ] (ι → ℝ))) {S : Set (ι → ℝ)} (hS : IsClosed S) :
    IsClosed (fixedLocus ρ S) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have heq : fixedLocus ρ S = S ∩ ⋂ g : G, {x | ρ g x = x} := by ext x; simp [fixedLocus]
  rw [heq]
  exact hS.inter (isClosed_iInter fun g ↦
    isClosed_eq (LinearMap.continuous_of_finiteDimensional (ρ g)) continuous_id)

theorem isSemialgebraic_fixedLocus {ι G : Type} [Finite ι] [Group G] [Finite G]
    (ρ : G →* ((ι → ℝ) →ₗ[ℝ] (ι → ℝ))) {S : Set (ι → ℝ)} (hS : IsSemialgebraic S) :
    IsSemialgebraic (fixedLocus ρ S) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have heq : fixedLocus ρ S = S ∩ ⋂ g : G, ⋂ i : ι,
      {x : ι → ℝ | eval x (∑ j : ι, C ((ρ g (Pi.single j 1)) i) * X j - X i) = 0} := by
    ext x
    simp only [fixedLocus, mem_ofPred_eq, mem_inter_iff, mem_iInter, map_sub, map_sum, map_mul,
      eval_C, eval_X, sub_eq_zero, funext_iff]
    refine and_congr_right fun _ ↦ forall_congr' fun g ↦ forall_congr' fun i ↦ ?_
    have hx : x = ∑ j : ι, x j • Pi.single j (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    have hl : (ρ g x) i = ∑ j : ι, (ρ g (Pi.single j 1)) i * x j := by
      conv_lhs => rw [hx, map_sum]
      simp only [LinearMap.map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hl]
  rw [heq]
  exact hS.inter (IsSemialgebraic.iInter fun _ ↦ IsSemialgebraic.iInter fun _ ↦
    isSemialgebraic_eval_eq_zero _)

theorem orbit_injective_of_not_mem_fixedLocus {ι G : Type} [Group G] [Fintype G]
    {p : ℕ} [Fact p.Prime] (hp : Fintype.card G = p)
    (ρ : G →* ((ι → ℝ) →ₗ[ℝ] (ι → ℝ))) {S : Set (ι → ℝ)} {x : ι → ℝ}
    (hxS : x ∈ S) (hxF : x ∉ fixedLocus ρ S) :
    Function.Injective fun g : G ↦ ρ g x := by
  let H : Subgroup G :=
    { carrier := { g : G | ρ g x = x }
      mul_mem' := fun {a b} ha hb ↦ by
        simp only [mem_ofPred_eq] at ha hb ⊢
        rw [map_mul, mul_apply_eq_comp, hb, ha]
      one_mem' := by simp
      inv_mem' := fun {a} ha ↦ by
        simp only [mem_ofPred_eq] at ha ⊢
        have h := congrArg (ρ a⁻¹) ha
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] at h
        exact h.symm }
  have hcard : Nat.card H ∣ p :=
    hp ▸ (Nat.card_eq_fintype_card (α := G) ▸ Subgroup.card_subgroup_dvd_card H)
  have hne_top : H ≠ ⊤ := fun htop ↦ hxF ⟨hxS, fun g ↦ by
    change g ∈ H; rw [htop]; trivial⟩
  have hbot : H = ⊥ := by
    rcases (Nat.dvd_prime Fact.out).mp hcard with h1 | hp'
    · exact Subgroup.card_eq_one.mp h1
    · exfalso; apply hne_top
      have hGcard : Nat.card G = Nat.card H := by
        rw [Nat.card_eq_fintype_card, hp, hp']
      exact Subgroup.eq_top_of_card_eq H hGcard.symm
  intro g₁ g₂ heq
  dsimp only at heq
  have hmem : g₁⁻¹ * g₂ ∈ H := by
    change ρ (g₁⁻¹ * g₂) x = x
    rw [map_mul, mul_apply_eq_comp, ← heq, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel,
      map_one, one_apply_eq_self]
  rw [hbot, Subgroup.mem_bot] at hmem
  exact eq_of_inv_mul_eq_one hmem

private lemma isOpen_orbitImage_of_open_free {ι G : Type} [Fintype ι] [Group G] [Fintype G]
    (ρ : G →* ((ι → ℝ) →ₗ[ℝ] (ι → ℝ))) {S : Set (ι → ℝ)}
    (hScomp : IsCompact S) (hSinv : ∀ g : G, ∀ x ∈ S, ρ g x ∈ S)
    {O : Set (ι → ℝ)} (hO : IsOpen O) :
    let F := fixedLocus ρ S
    let π := polyOrbitMap ρ
    IsOpen {b : ↥(π '' S \ π '' F) | b.val ∈ π '' ((S \ F) ∩ O)} := by
  classical
  intro F π
  have hπ_cont : Continuous π := continuous_orbitMap ρ
  let W : Set (ι → ℝ) := (S \ F) ∩ O
  let U : Set (ι → ℝ) := ⋃ g : G, ρ g '' W
  have hF_inv : ∀ g : G, ∀ x ∈ F, ρ g x ∈ F := fun g x hx ↦
    ⟨hSinv g x hx.1, fun h ↦ by
      rw [← mul_apply_eq_comp, ← map_mul, hx.2 (h * g), hx.2 g]⟩
  have hU_eq : U = S ∩ (Fᶜ ∩ ⋃ g : G, ρ g ⁻¹' O) := by
    ext y; simp only [U, W, mem_iUnion, mem_image, mem_inter_iff, mem_sdiff, mem_compl_iff,
      mem_preimage]
    constructor
    · rintro ⟨g, x, ⟨⟨hxS, hxF⟩, hxO⟩, rfl⟩
      refine ⟨hSinv g x hxS, fun hgxF ↦ hxF ?_, g⁻¹, ?_⟩
      · have h1 := hF_inv g⁻¹ (ρ g x) hgxF
        rwa [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] at h1
      · rwa [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
    · rintro ⟨hyS, hyF, g, hyO⟩
      refine ⟨g⁻¹, ρ g y, ⟨⟨hSinv g y hyS, fun hyF' ↦ hyF ?_⟩, hyO⟩, ?_⟩
      · have h1 := hF_inv g⁻¹ (ρ g y) hyF'
        rwa [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] at h1
      · rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  have hOpen_in_S : IsOpen (Fᶜ ∩ ⋃ g : G, ρ g ⁻¹' O) :=
    (isClosed_fixedLocus ρ hScomp.isClosed).isOpen_compl.inter
      (isOpen_iUnion fun g ↦ hO.preimage (LinearMap.continuous_of_finiteDimensional (ρ g)))
  let K : Set (ι → ℝ) := S \ U
  have hK_eq : K = S ∩ (Fᶜ ∩ ⋃ g : G, ρ g ⁻¹' O)ᶜ := by
    rw [show K = S \ U from rfl, hU_eq]; ext y; simp; tauto
  have hK_closed : IsClosed K := by
    rw [hK_eq]; exact hScomp.isClosed.inter hOpen_in_S.isClosed_compl
  have hK_comp : IsCompact K := hScomp.of_isClosed_subset hK_closed sdiff_subset
  have hπK_closed : IsClosed (π '' K) := (hK_comp.image hπ_cont).isClosed
  have hset_eq : {b : ↥(π '' S \ π '' F) | b.val ∈ π '' W} =
      Subtype.val ⁻¹' (π '' K)ᶜ := by
    ext b; simp only [mem_ofPred_eq, mem_preimage, mem_compl_iff, mem_image, K]
    constructor
    · rintro ⟨w, hwW, hwb⟩ ⟨y, ⟨hyS, hyU⟩, hyb⟩
      obtain ⟨g, hgy⟩ := (orbitMap_eq_iff ρ w y).mp (hwb.trans hyb.symm)
      exact hyU (mem_iUnion.mpr ⟨g, w, hwW, hgy⟩)
    · intro hnot
      obtain ⟨x, hxS, hxb⟩ := b.property.1
      have hxU : x ∈ U := by
        by_contra hxK; exact hnot ⟨x, ⟨hxS, hxK⟩, hxb⟩
      obtain ⟨g, w, hwW, rfl⟩ := mem_iUnion.mp hxU
      exact ⟨w, hwW, (polyOrbitMap_smul ρ g w).symm.trans hxb⟩
  rw [hset_eq]; exact hπK_closed.isOpen_compl.preimage continuous_subtypeVal

/-- Over the free locus `π '' S \ π '' F`, `polyOrbitMap ρ` is a `p`-sheeted covering map
`S \ F → π '' S \ π '' F`. -/
theorem isCoveringMap_orbitMap_free {ι G : Type} [Fintype ι] [Group G] [Fintype G]
    {p : ℕ} [Fact p.Prime] (hp : Fintype.card G = p)
    (ρ : G →* ((ι → ℝ) →ₗ[ℝ] (ι → ℝ))) {S : Set (ι → ℝ)}
    (hScomp : IsCompact S) (hSinv : ∀ g : G, ∀ x ∈ S, ρ g x ∈ S) :
    let F := fixedLocus ρ S
    let π := polyOrbitMap ρ
    let q : ↥(S \ F) → ↥(π '' S \ π '' F) := fun x ↦ ⟨π x.val,
      ⟨x.val, x.property.1, rfl⟩, by
        rintro ⟨y, hyF, hyx⟩
        obtain ⟨g, hgy⟩ := (orbitMap_eq_iff ρ y x.val).mp hyx
        have hxy : y = x.val := by rw [← hgy, hyF.2 g]
        exact x.property.2 (hxy ▸ hyF)⟩
    IsCoveringMap q ∧ ∀ b : ↥(π '' S \ π '' F), Nat.card (q ⁻¹' {b}) = p := by
  classical
  intro F π q
  have hπ_cont : Continuous π := continuous_orbitMap ρ
  have hq_cont : Continuous q := (hπ_cont.comp continuous_subtypeVal).subtype_mk _
  have hF_inv : ∀ g : G, ∀ x ∈ F, ρ g x ∈ F := fun g x hx ↦
    ⟨hSinv g x hx.1, fun h ↦ by
      rw [← mul_apply_eq_comp, ← map_mul, hx.2 (h * g), hx.2 g]⟩
  have hg_free : ∀ g : G, ∀ x ∈ S \ F, ρ g x ∈ S \ F := fun g x hx ↦
    ⟨hSinv g x hx.1, fun hgx ↦ hx.2 (by
      have h1 := hF_inv g⁻¹ (ρ g x) hgx
      rwa [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] at h1)⟩
  have hq_surj : Function.Surjective q := fun b ↦ by
    obtain ⟨x₀, hx₀S, hxb⟩ := b.property.1
    have hx₀F : x₀ ∉ F := fun hF ↦ b.property.2 ⟨x₀, hF, hxb⟩
    exact ⟨⟨x₀, hx₀S, hx₀F⟩, Subtype.ext hxb⟩
  have hq_open : IsOpenMap q := fun U hU ↦ by
    obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.mp hU
    have himg : q '' (Subtype.val ⁻¹' O) =
        {b : ↥(π '' S \ π '' F) | b.val ∈ π '' ((S \ F) ∩ O)} := by
      ext b; simp only [mem_image, mem_preimage, mem_ofPred_eq, q]
      constructor
      · rintro ⟨x, hxO, rfl⟩; exact ⟨x.val, ⟨x.property, hxO⟩, rfl⟩
      · rintro ⟨x, ⟨hxSF, hxO⟩, hxb⟩; exact ⟨⟨x, hxSF⟩, hxO, Subtype.ext hxb⟩
    rw [himg]
    exact isOpen_orbitImage_of_open_free ρ hScomp hSinv hO
  have hq_quot : IsQuotientMap q :=
    ({ surjective := hq_surj, continuous := hq_cont, isOpenMap := hq_open } :
      IsOpenQuotientMap q).isQuotientMap
  let _ : MulAction G ↥(S \ F) :=
    { smul := fun g x ↦ ⟨ρ g x.val, hg_free g x.val x.property⟩
      one_smul := fun x ↦ Subtype.ext (by
        change ρ 1 x.val = x.val
        rw [map_one, one_apply_eq_self])
      mul_smul := fun g₁ g₂ x ↦ Subtype.ext (by
        change ρ (g₁ * g₂) x.val = ρ g₁ (ρ g₂ x.val)
        rw [map_mul, mul_apply_eq_comp]) }
  have _ : ContinuousConstSMul G ↥(S \ F) :=
    ⟨fun g ↦ ((LinearMap.continuous_of_finiteDimensional (ρ g)).comp
      continuous_subtypeVal).subtype_mk _⟩
  have hqG : ∀ {e₁ e₂ : ↥(S \ F)}, q e₁ = q e₂ ↔ e₁ ∈ MulAction.orbit G e₂ := by
    intro e₁ e₂
    rw [MulAction.mem_orbit_iff]
    refine ⟨fun h ↦ ?_, fun ⟨g, hg⟩ ↦ Subtype.ext ?_⟩
    · obtain ⟨g, hg⟩ := (orbitMap_eq_iff ρ e₂.val e₁.val).mp (congrArg Subtype.val h).symm
      exact ⟨g, Subtype.ext hg⟩
    · have hval : e₁.val = ρ g e₂.val := congrArg Subtype.val hg.symm
      change π e₁.val = π e₂.val
      rw [hval]; exact polyOrbitMap_smul ρ g e₂.val
  have hdisj : ∀ e : ↥(S \ F), ∃ U ∈ 𝓝 e, ∀ g : G, ((g • ·) '' U ∩ U).Nonempty → g • e = e := by
    intro e
    have hinj := orbit_injective_of_not_mem_fixedLocus hp ρ e.property.1 e.property.2
    have hsep : ∀ p : G × G, p.1 ≠ p.2 → ∃ U V : Set (ι → ℝ),
        IsOpen U ∧ IsOpen V ∧ ρ p.1 e.val ∈ U ∧ ρ p.2 e.val ∈ V ∧ Disjoint U V := by
      intro ⟨g₁, g₂⟩ hne
      obtain ⟨U, V, hUo, hVo, h1, h2, hd⟩ := t2_separation (hinj.ne hne)
      exact ⟨U, V, hUo, hVo, h1, h2, hd⟩
    choose U_sep V_sep hUo hVo h1o h2o hdisj_o using
      fun p : { p : G × G // p.1 ≠ p.2 } ↦ hsep p.val p.property
    let N (g : G) : Set (ι → ℝ) :=
      (⋂ p : { p : G × G // p.1 ≠ p.2 }, if p.val.1 = g then U_sep p else Set.univ) ∩
      (⋂ p : { p : G × G // p.1 ≠ p.2 }, if p.val.2 = g then V_sep p else Set.univ)
    have hN_open (g : G) : IsOpen (N g) :=
      (isOpen_iInter_of_finite fun p ↦ by split_ifs <;> [exact hUo p; exact isOpen_univ]).inter
        (isOpen_iInter_of_finite fun p ↦ by split_ifs <;> [exact hVo p; exact isOpen_univ])
    have hN_mem (g : G) : ρ g e.val ∈ N g := by
      refine ⟨mem_iInter.mpr fun p ↦ ?_, mem_iInter.mpr fun p ↦ ?_⟩
      · split_ifs with h
        · exact h ▸ h1o p
        · exact mem_univ _
      · split_ifs with h
        · exact h ▸ h2o p
        · exact mem_univ _
    have hN_disj {g₁ g₂ : G} (hne : g₁ ≠ g₂) : Disjoint (N g₁) (N g₂) := by
      refine disjoint_left.mpr fun y hy1 hy2 ↦ ?_
      let p : { p : G × G // p.1 ≠ p.2 } := ⟨(g₁, g₂), hne⟩
      exact disjoint_left.mp (hdisj_o p)
        (by simpa [p] using mem_iInter.mp hy1.1 p)
        (by simpa [p] using mem_iInter.mp hy2.2 p)
    let O₀ : Set (ι → ℝ) := ⋂ g : G, ρ g ⁻¹' N g
    have hO₀_open : IsOpen O₀ := isOpen_iInter_of_finite fun g ↦
      (hN_open g).preimage (LinearMap.continuous_of_finiteDimensional (ρ g))
    have heO₀ : e.val ∈ O₀ := mem_iInter.mpr fun g ↦ hN_mem g
    refine ⟨Subtype.val ⁻¹' O₀, (hO₀_open.preimage continuous_subtypeVal).mem_nhds heO₀, ?_⟩
    rintro g ⟨y, ⟨w, hwO, hwy⟩, hyO⟩
    by_cases hg1 : g = 1
    · rw [hg1, one_smul]
    · exfalso
      have hy_mem : ρ g w.val ∈ N 1 := by
        have h1 := mem_iInter.mp hyO 1
        simp only [mem_preimage, map_one, one_apply_eq_self] at h1
        change y.val ∈ N 1 at h1
        rwa [← hwy] at h1
      have hw_g : ρ g w.val ∈ N g := mem_iInter.mp hwO g
      exact disjoint_left.mp (hN_disj (Ne.symm hg1)) hy_mem hw_g
  have hstab_univ : q '' {e : ↥(S \ F) | MulAction.stabilizer G e = ⊥} = Set.univ := by
    refine Set.eq_univ_of_forall fun b ↦ ?_
    obtain ⟨e, he⟩ := hq_surj b
    refine ⟨e, ?_, he⟩
    change MulAction.stabilizer G e = ⊥
    rw [Subgroup.eq_bot_iff_forall]
    intro g hg
    have hinj := orbit_injective_of_not_mem_fixedLocus hp ρ e.property.1 e.property.2
    refine hinj ?_
    change ρ g e.val = ρ 1 e.val
    rw [map_one, one_apply_eq_self]
    exact congrArg Subtype.val hg
  have hcov : IsCoveringMap q :=
    isCoveringMap_iff_isCoveringMapOn_univ.mpr <| by
      rw [← hstab_univ]
      exact hq_quot.isCoveringMapOn_of_smul_disjoint hqG hdisj
  have hcard : ∀ b : ↥(π '' S \ π '' F), Nat.card (q ⁻¹' {b}) = p := fun b ↦ by
    obtain ⟨x₀, hx₀S, hxb⟩ := b.property.1
    have hx₀F : x₀ ∉ F := fun hF ↦ b.property.2 ⟨x₀, hF, hxb⟩
    have hinj := orbit_injective_of_not_mem_fixedLocus hp ρ hx₀S hx₀F
    let f : G → q ⁻¹' {b} := fun g ↦
      ⟨⟨ρ g x₀, hg_free g x₀ ⟨hx₀S, hx₀F⟩⟩, Subtype.ext ((polyOrbitMap_smul ρ g x₀).trans hxb)⟩
    have hbij : Function.Bijective f := by
      refine ⟨fun g₁ g₂ h ↦ hinj (congrArg (fun z : q ⁻¹' {b} ↦ z.val.val) h), fun y ↦ ?_⟩
      obtain ⟨g, hgy⟩ := (orbitMap_eq_iff ρ x₀ y.val.val).mp
        (hxb.trans (congrArg Subtype.val y.property).symm)
      exact ⟨g, Subtype.ext (Subtype.ext hgy)⟩
    exact (Nat.card_congr (Equiv.ofBijective f hbij).symm).trans
      (Nat.card_eq_fintype_card.trans hp)
  exact ⟨hcov, hcard⟩

end FreeLocusCovering

end TauCeti
