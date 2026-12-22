module

public import PaperLib.NumberTheory.SelbergZeta.Defs
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.EulerCharacteristic

import TauCeti.Analysis.Complex.Fuchsian.Elliptic.Polygon
import TauCeti.GroupTheory.Perm.OrbitCount.Basic

/-!
# Gauss–Bonnet Area and Genus Parity for Cocompact Torsion-Free Fuchsian Groups

This module proves the topological genus lower bound and Gauss–Bonnet area formula for every
cocompact torsion-free Fuchsian group `Γ ≤ PSL(2, ℝ)` under standard Lean axioms.

## Main results

Inside `namespace PaperLib.NumberTheory.SelbergZeta`:

- `ellipticOrbits_eq_empty_of_isCocompactTorsionFree`: a torsion-free cocompact Fuchsian group has
  no elliptic orbits.
- `even_eulerChar_orbitRel_quotient_of_isCocompactTorsionFree`: the Euler characteristic of the
  compact orientable hyperbolic surface `Γ \ ℍ` is even, proved via permutation-sign parity on the
  side pairing of a compact Dirichlet polygon.
- `two_le_surfaceGenus_of_isCocompactTorsionFree`: `2 ≤ surfaceGenus Γ`.
- `covolume_eq_four_pi_mul_surfaceGenus_sub_one`:
  `MeasureTheory.covolume Γ ℍ = ENNReal.ofReal (4 * Real.pi * ((surfaceGenus Γ : ℝ) - 1))`.

## References

- A. Beardon, *The Geometry of Discrete Groups*, Graduate Texts in Mathematics **91**,
  Springer (1983), Chapters 9–10, DOI `10.1007/978-1-4612-1146-4`.
- S. Katok, *Fuchsian Groups*, Chicago Lectures in Mathematics, University of Chicago Press
  (1992), Chapter 4, ISBN `978-0-226-42583-2`.
- P. Buser, *Geometry and Spectra of Compact Riemann Surfaces*, Birkhäuser (2010),
  DOI `10.1007/978-0-8176-4992-0`.
* Shin-ya Koyama, Nobushige Kurokawa, *Functional equations for Selberg zeta functions with Tate
  motives*, arXiv:2011.08429 (2020) (source licensed under CC BY 4.0).
-/

public section

open Equiv MeasureTheory MulAction Set TauCeti TauCeti.Fuchsian TauCeti.UpperHalfPlane
  UpperHalfPlane
open scoped MatrixGroups Pointwise Real

namespace PaperLib.NumberTheory.SelbergZeta

/-- A torsion-free Fuchsian group acts freely on `ℍ` and therefore has no elliptic orbits. -/
theorem ellipticOrbits_eq_empty_of_isCocompactTorsionFree (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] : Γ.ellipticOrbits = ∅ := by
  ext q
  simp only [mem_empty_iff_false, iff_false]
  obtain ⟨z, rfl⟩ := Quotient.exists_rep q
  rw [Subgroup.quotientMk_mem_ellipticOrbits_iff, mem_freeLocus, not_not,
    Subgroup.eq_bot_iff_forall]
  intro γ hγ
  exact IsCancelSMul.eq_one_of_smul (hγ : γ • z = z)

private theorem orbitCount_addRight_one {n : ℕ} [NeZero n] :
    orbitCount (Equiv.addRight (1 : Fin n)) = 1 := by
  refine orbitCount_eq_one_of_forall_sameCycle fun x y ↦ ?_
  refine ⟨((y - x : Fin n).val : ℤ), ?_⟩
  have hpow : ∀ k : ℕ, ((Equiv.addRight (1 : Fin n)) ^ k) x = x + Fin.ofNat n k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.coe_addRight, Fin.ofNat_eq_cast,
        add_assoc]
      congr 1
      apply Fin.ext
      simp [Fin.val_add, Nat.add_mod]
  rw [zpow_natCast, hpow, Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
  abel

private theorem orbitCount_sidePairing_pair {n : ℕ} [NeZero n] {P : ConvexPolygon n}
    (σ : P.SidePairing) : orbitCount σ.pair = Nat.card σ.SideRepresentative := by
  have hrel : ∀ i j : Fin n, σ.pair.SameCycle i j ↔ j = i ∨ j = σ.pair i := by
    intro i j
    constructor
    · rintro ⟨k, rfl⟩
      have hsq : σ.pair ^ (2 : ℤ) = 1 := by
        ext x
        simp only [zpow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, σ.pair_pair]
      have hdiv : k = 2 * (k / 2) + k % 2 := (Int.mul_ediv_add_emod k 2).symm
      rw [hdiv, zpow_add, zpow_mul, hsq, one_zpow, one_mul]
      have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hmod with h | h
      · rw [h, zpow_zero]; exact Or.inl rfl
      · rw [h, zpow_one]; exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact Equiv.Perm.SameCycle.refl _ _
      · exact ⟨1, by simp⟩
  let toRep : Quotient (Equiv.Perm.SameCycle.setoid σ.pair) → σ.SideRepresentative :=
    Quotient.lift
      (fun i : Fin n ↦ ⟨min i (σ.pair i), by
        rcases le_total i (σ.pair i) with h | h
        · simpa [min_eq_left h] using h
        · simpa [min_eq_right h, σ.pair_pair] using h⟩)
      fun i j hij ↦ by
        apply Subtype.ext
        rcases (hrel i j).mp hij with rfl | rfl
        · rfl
        · dsimp only
          rw [σ.pair_pair, min_comm]
  let ofRep : σ.SideRepresentative → Quotient (Equiv.Perm.SameCycle.setoid σ.pair) :=
    fun r ↦ Quotient.mk _ r.val
  have hleft : Function.LeftInverse ofRep toRep := fun q ↦ by
    refine Quotient.inductionOn q fun i ↦ Quotient.sound ?_
    change σ.pair.SameCycle (min i (σ.pair i)) i
    rw [hrel]
    rcases le_total i (σ.pair i) with h | h
    · exact Or.inl (by simp [min_eq_left h])
    · exact Or.inr (by simp [min_eq_right h, σ.pair_pair])
  have hright : Function.RightInverse ofRep toRep := fun r ↦ by
    apply Subtype.ext
    simpa [toRep, ofRep] using min_eq_left r.property
  rw [orbitCount_def]
  exact Nat.card_congr ⟨toRep, ofRep, hleft, hright⟩

private theorem orbitCount_sidePairing_next {n : ℕ} [NeZero n] {P : CompactConvexPolygon n}
    (σ : P.toConvexPolygon.SidePairing) :
    orbitCount σ.next = Nat.card σ.FiniteVertexCycle := by
  have hall : ∀ i : Fin n, (P.toConvexPolygon.vertex i).isLeft = true := fun i ↦ by
    simp [CompactConvexPolygon.vertex_toConvexPolygon]
  let eFin : Fin n ≃ {i : Fin n // (P.toConvexPolygon.vertex i).isLeft} :=
    { toFun := fun i ↦ ⟨i, hall i⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eQuot : Quotient (Equiv.Perm.SameCycle.setoid σ.next) ≃ σ.FiniteVertexCycle :=
    Quotient.congr eFin fun i j ↦ Iff.rfl
  rw [orbitCount_def]
  exact Nat.card_congr eQuot

/-- **Parity of the Euler characteristic of a compact hyperbolic surface.** For every cocompact
torsion-free Fuchsian group `Γ ≤ PSL(2, ℝ)`, the Euler characteristic of `Γ \ ℍ` is even. -/
theorem even_eulerChar_orbitRel_quotient_of_isCocompactTorsionFree (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] : Even (eulerChar (orbitRel.Quotient Γ ℍ)) := by
  obtain ⟨p, hp⟩ := Subgroup.freeLocus_nonempty Γ
  obtain ⟨n, hn, P, σ, hmap, hP⟩ := Γ.exists_sidePairing_of_compactSpace hp
  have hlf : LocallyFinite fun γ : Γ ↦ (γ : PSL(2, ℝ)) • P.toConvexPolygon.carrier :=
    hP ▸ locallyFinite_smul_dirichletDomain p
  have hcov : ⋃ γ : Γ, (γ : PSL(2, ℝ)) • P.toConvexPolygon.carrier = univ := by
    rw [hP]
    exact iUnion_smul_dirichletDomain p
  have hdisj : ∀ γ : Γ, γ ≠ 1 →
      Disjoint ((γ : PSL(2, ℝ)) • interior P.toConvexPolygon.carrier)
        (interior P.toConvexPolygon.carrier) :=
    ConvexPolygon.disjoint_smul_interior_carrier_of_carrier_eq_dirichletDomain hP hp
  have hell : Γ.ellipticOrbits = ∅ := ellipticOrbits_eq_empty_of_isCocompactTorsionFree Γ
  have hcard_ell : Nat.card Γ.ellipticOrbits = 0 := by rw [hell]; simp
  have hself_zero : Nat.card {i : Fin n // σ.pair i = i} = 0 := by
    have he := σ.natCard_ellipticOrbits hmap hcov hdisj
    omega
  have htwoE : 2 * Nat.card σ.SideRepresentative = n := by
    have h := σ.two_mul_natCard_sideRepresentative
    omega
  have hchi : eulerChar (orbitRel.Quotient Γ ℍ) =
      (Nat.card σ.FiniteVertexCycle : ℤ) - Nat.card σ.SideRepresentative + 1 := by
    have h := σ.eulerChar_orbitRel_quotient hmap hlf hdisj
    rw [hself_zero, Nat.cast_zero, add_zero] at h
    exact h
  have hnext_eq : σ.next = Equiv.addRight (1 : Fin n) * σ.pair := by
    ext i
    simp only [ConvexPolygon.SidePairing.next_apply, Equiv.Perm.mul_apply, Equiv.coe_addRight]
  have hsign : Equiv.Perm.sign σ.next *
      (Equiv.Perm.sign (Equiv.addRight (1 : Fin n)) * Equiv.Perm.sign σ.pair) = 1 := by
    rw [← Equiv.Perm.sign_mul, ← hnext_eq, ← sq, Int.units_sq]
  rw [Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount,
    Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount,
    Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount,
    Fintype.card_fin, orbitCount_sidePairing_next, orbitCount_addRight_one,
    orbitCount_sidePairing_pair, ← pow_add, ← pow_add] at hsign
  obtain ⟨k, hk⟩ := (neg_one_pow_eq_one_iff_even (R := ℤˣ) (by decide)).mp hsign
  have hV_le : Nat.card σ.FiniteVertexCycle ≤ n := by
    rw [← orbitCount_sidePairing_next]
    simpa using σ.next.orbitCount_le_card
  have h1_le : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hE_le : Nat.card σ.SideRepresentative ≤ n := by omega
  rw [hchi]
  refine ⟨(n : ℤ) - k, ?_⟩
  omega

/-- Every cocompact torsion-free Fuchsian group has hyperbolic covolume `4π(g - 1)` for some
integer `g ≥ 2`. -/
theorem exists_genus_covolume_of_isCocompactTorsionFree (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] :
    ∃ g : ℕ, 2 ≤ g ∧ MeasureTheory.covolume Γ ℍ = ENNReal.ofReal (4 * Real.pi * ((g : ℝ) - 1)) := by
  have hell : Γ.ellipticOrbits = ∅ := ellipticOrbits_eq_empty_of_isCocompactTorsionFree Γ
  have hcov : MeasureTheory.covolume Γ ℍ =
      ENNReal.ofReal (2 * Real.pi * -(eulerChar (orbitRel.Quotient Γ ℍ) : ℝ)) := by
    have h := Subgroup.covolume_eq_two_pi_mul_neg_eulerChar_add (Γ := Γ)
    rw [Subgroup.eulerChar_compactifiedQuotient_eq_eulerChar_orbitRel_quotient, hell] at h
    simpa using h
  have hlt : (eulerChar (orbitRel.Quotient Γ ℍ) : ℝ) < 0 := by
    have h := Subgroup.eulerChar_compactifiedQuotient_lt_finsum_mem_ellipticOrbits (Γ := Γ)
    rw [Subgroup.eulerChar_compactifiedQuotient_eq_eulerChar_orbitRel_quotient, hell] at h
    simpa using h
  have hlt_int : eulerChar (orbitRel.Quotient Γ ℍ) < 0 := by exact_mod_cast hlt
  obtain ⟨m, hm⟩ := even_eulerChar_orbitRel_quotient_of_isCocompactTorsionFree Γ
  have hm_neg : m < 0 := by omega
  refine ⟨(1 - m).toNat, by omega, ?_⟩
  rw [hcov]
  congr 1
  have hcast : ((1 - m).toNat : ℝ) = 1 - (m : ℝ) := by
    have h1 : ((1 - m).toNat : ℤ) = 1 - m := Int.toNat_of_nonneg (by omega)
    exact_mod_cast h1
  rw [hcast, hm]
  push_cast
  ring

/-- Every cocompact torsion-free Fuchsian group has canonical surface genus at least `2`. -/
theorem two_le_surfaceGenus_of_isCocompactTorsionFree (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] : 2 ≤ Fuchsian.surfaceGenus Γ := by
  obtain ⟨g, hg, hvol⟩ := exists_genus_covolume_of_isCocompactTorsionFree Γ
  rwa [surfaceGenus_eq_of_covolume hg hvol]

/-- Gauss–Bonnet covolume formula for every cocompact torsion-free Fuchsian group `Γ ≤ PSL(2, ℝ)`:
`covolume Γ ℍ = ENNReal.ofReal (4 * π * (surfaceGenus Γ - 1))`. -/
theorem covolume_eq_four_pi_mul_surfaceGenus_sub_one (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] :
    MeasureTheory.covolume Γ ℍ =
      ENNReal.ofReal (4 * Real.pi * ((Fuchsian.surfaceGenus Γ : ℝ) - 1)) := by
  obtain ⟨g, hg, hvol⟩ := exists_genus_covolume_of_isCocompactTorsionFree Γ
  rwa [surfaceGenus_eq_of_covolume hg hvol]

end PaperLib.NumberTheory.SelbergZeta
