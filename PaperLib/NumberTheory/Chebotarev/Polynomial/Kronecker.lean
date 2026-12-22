module

public import PaperLib.NumberTheory.Chebotarev.Polynomial.FrobeniusDensity

import Mathlib.Tactic.NormNum.IsSquare
import TauCeti.FieldTheory.GaloisGroups.Orbits
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Burnside Root Averages, Kronecker's Root-Density Theorem, and Modular Obstructions

Building on Frobenius's polynomial density theorem
(`PaperLib.NumberTheory.Chebotarev.Polynomial.FrobeniusDensity`), this module establishes
Burnside's weighted modular root-multiplicity formula, Kronecker's root-density sandwich bounds and
five-way linear characterization for irreducible integral polynomials, positive-density modular root
obstructions in degree $> 1$, and the reducible degree-six Legendre--Steinitz counterexample
$(X^2 + 1)(X^2 - 2)(X^2 + 2)$.

## Main declarations

- `Polynomial.sum_count_one_mul_fullCycleType_div_eq_natCard_factors`,
  `Polynomial.sum_count_one_mul_fullCycleType_splittingField_div`,
  `Polynomial.sum_count_one_mul_dirichletDensity_factorDegreesPrimeSet`,
  `Polynomial.sum_count_one_mul_of_hasDirichletDensity_factorDegreesPrimeSet`,
  `Polynomial.sum_count_one_mul_of_hasNaturalDensity_factorDegreesPrimeSet`,
  `Polynomial.sum_count_one_mul_dirichletDensity_of_irreducible`: Burnside's weighted modular
  root-multiplicity formula
  $\sum_{\mu \in \mathcal{M}_d} \mathrm{mult}_\mu(1)\,\delta_f(\mu) = k(f)$.
- `Polynomial.dirichletDensity_modRootPrimeSet_bounds_of_irreducible`,
  `Polynomial.modRootPrimeSet_density_bounds_of_hasDirichletDensity`,
  `Polynomial.modRootPrimeSet_density_bounds_of_hasNaturalDensity`: Kronecker--Jordan density
  sandwich $1 / d \le \delta(\mathcal{R}_f) \le 1 - (d - 1) / |G_f|$ for irreducible $f$.
- `Polynomial.kronecker_modRootPrimeSet_tfae`,
  `Polynomial.natDegree_eq_one_iff_exists_int_eval_eq_zero`,
  `Polynomial.natDegree_eq_one_iff_compl_modRootPrimeSet_finite`,
  `Polynomial.natDegree_eq_one_iff_hasNaturalDensity_modRootPrimeSet_one`,
  `Polynomial.natDegree_eq_one_iff_hasDirichletDensity_modRootPrimeSet_one`,
  `Polynomial.exists_int_eval_eq_zero_iff_hasNaturalDensity_modRootPrimeSet_one`,
  `Polynomial.exists_int_eval_eq_zero_iff_hasDirichletDensity_modRootPrimeSet_one`,
  `Polynomial.exists_hasNaturalDensity_compl_modRootPrimeSet_of_one_lt`,
  `Polynomial.infinite_compl_modRootPrimeSet_of_one_lt_natDegree`: Kronecker's five-way equivalence
  for $\delta(\mathcal{R}_f) = 1$ and positive-density modular obstruction for $d > 1$.
- `Polynomial.legendreSteinitzPoly`, `Polynomial.legendreSteinitzPoly_def`,
  `Polynomial.monic_legendreSteinitzPoly`, `Polynomial.natDegree_legendreSteinitzPoly`,
  `Polynomial.discr_legendreSteinitzPoly_ne_zero`,
  `Polynomial.not_irreducible_map_rat_legendreSteinitzPoly`,
  `Polynomial.eval₂_rat_legendreSteinitzPoly_ne_zero`,
  `Polynomial.eval_map_rat_legendreSteinitzPoly_ne_zero`,
  `Polynomial.eval_legendreSteinitzPoly_ne_zero`,
  `Polynomial.modRootPrimeSet_legendreSteinitzPoly`,
  `Polynomial.hasNaturalDensity_modRootPrimeSet_legendreSteinitzPoly`,
  `Polynomial.hasDirichletDensity_modRootPrimeSet_legendreSteinitzPoly`,
  `Polynomial.dirichletDensity_modRootPrimeSet_legendreSteinitzPoly`: the reducible degree-six
  polynomial $(X^2 + 1)(X^2 - 2)(X^2 + 2)$ having no rational root yet a root modulo every prime.

## References

* Bhawesh Mishra, *Almost No Finite Subset of Integers Contains a $q^{th}$ Power Modulo Almost
  Every Prime*, arXiv:2308.13167 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped NumberField

namespace Polynomial

/-! ### Burnside root-multiplicity formula and Kronecker's polynomial root-density theorem -/

section BurnsideKronecker

attribute [local instance] Gal.splits_ℚ_ℂ

private theorem fullCycleType_mem_posSumMultisets {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) : π.fullCycleType ∈ posSumMultisets (Fintype.card α) :=
  mem_posSumMultisets_iff.mpr
    ⟨fun _ hx ↦ Equiv.Perm.pos_of_mem_fullCycleType hx, Equiv.Perm.sum_fullCycleType π⟩

private theorem card_rootSet_map_rat_eq_natDegree {f : ℤ[X]} (hf : f.Monic) (hdisc : f.discr ≠ 0)
    (E : Type*) [Field E] [Algebra ℚ E]
    [Fact (((f.map (Int.castRingHom ℚ)).map (algebraMap ℚ E)).Splits)] :
    Fintype.card ((f.map (Int.castRingHom ℚ)).rootSet E) = f.natDegree := by
  have hsep : (f.map (Int.castRingHom ℚ)).Separable := by
    rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from Subsingleton.elim _ _]
    exact (hf.discr_ne_zero_iff_separable_map ℚ).mp hdisc
  rw [card_rootSet_eq_natDegree hsep Fact.out, hf.natDegree_map]

private theorem sum_count_one_mul_natCard_fullCycleType_eq {f : ℤ[X]} (hf : f.Monic)
    (hdisc : f.discr ≠ 0) (E : Type*) [Field E] [DecidableEq E] [Algebra ℚ E]
    [Fact (((f.map (Int.castRingHom ℚ)).map (algebraMap ℚ E)).Splits)] :
    (∑ μ ∈ posSumMultisets f.natDegree,
      μ.count 1 * Nat.card {σ : (f.map (Int.castRingHom ℚ)).Gal //
        (Gal.galActionHom (f.map (Int.castRingHom ℚ)) E σ).fullCycleType = μ}) =
      Nat.card (f.map (Int.castRingHom ℚ)).Factors *
        Nat.card (f.map (Int.castRingHom ℚ)).Gal := by
  classical
  set g := f.map (Int.castRingHom ℚ)
  have hcard_roots := card_rootSet_map_rat_eq_natDegree hf hdisc E
  have hmaps : ∀ σ ∈ (Finset.univ : Finset g.Gal),
      (Gal.galActionHom g E σ).fullCycleType ∈ posSumMultisets f.natDegree := fun σ _ ↦
    hcard_roots ▸ fullCycleType_mem_posSumMultisets (Gal.galActionHom g E σ)
  have hfiber : (∑ μ ∈ posSumMultisets f.natDegree,
      μ.count 1 * Nat.card {σ : g.Gal // (Gal.galActionHom g E σ).fullCycleType = μ}) =
      ∑ σ : g.Gal, ((Gal.galActionHom g E σ).fullCycleType).count 1 := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, mul_comm, ← smul_eq_mul,
      ← Finset.sum_const]
    exact Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]
  have hfix : ∀ σ : g.Gal, ((Gal.galActionHom g E σ).fullCycleType).count 1 =
      Fintype.card (MulAction.fixedBy (g.rootSet E) σ) := fun σ ↦ by
    rw [Equiv.Perm.count_one_fullCycleType_eq_card_filter, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl)
  rw [hfiber]
  simp_rw [hfix]
  rw [MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group g.Gal (g.rootSet E),
    ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, TauCeti.natCard_orbitQuotient g E]

/-- **Burnside modular root-multiplicity formula (explicit complex-root Galois proportions).**
For monic `f : ℤ[X]` with `f.discr ≠ 0`, weighting the natural/Dirichlet densities of
`f.factorDegreesPrimeSet μ` over `μ ∈ posSumMultisets f.natDegree` by `μ.count 1` yields the
number of monic irreducible factors of `f.map (Int.castRingHom ℚ)` over `ℚ`. -/
theorem sum_count_one_mul_fullCycleType_div_eq_natCard_factors {f : ℤ[X]} (hf : f.Monic)
    (hdisc : f.discr ≠ 0) :
    (∑ μ ∈ posSumMultisets f.natDegree, (μ.count 1 : ℝ) *
        ((Nat.card {σ : (f.map (Int.castRingHom ℚ)).Gal //
            (Gal.galActionHom (f.map (Int.castRingHom ℚ)) ℂ σ).fullCycleType = μ} : ℝ) /
          (Nat.card (f.map (Int.castRingHom ℚ)).Gal : ℝ))) =
      (Nat.card (f.map (Int.castRingHom ℚ)).Factors : ℝ) := by
  simp_rw [← mul_div_assoc, ← Finset.sum_div, ← Nat.cast_mul, ← Nat.cast_sum,
    sum_count_one_mul_natCard_fullCycleType_eq hf hdisc ℂ, Nat.cast_mul]
  exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

/-- **Burnside modular root-multiplicity formula (explicit splitting-field proportions).** -/
theorem sum_count_one_mul_fullCycleType_splittingField_div {f : ℤ[X]} (hf : f.Monic)
    (hdisc : f.discr ≠ 0) [DecidableEq (f.map (Int.castRingHom ℚ)).SplittingField] :
    (∑ μ ∈ posSumMultisets f.natDegree, (μ.count 1 : ℝ) *
        ((Nat.card {σ : (f.map (Int.castRingHom ℚ)).Gal //
            (MulAction.toPermHom _ ((f.map (Int.castRingHom ℚ)).rootSet
              (f.map (Int.castRingHom ℚ)).SplittingField) σ).fullCycleType = μ} : ℝ) /
          (Nat.card (f.map (Int.castRingHom ℚ)).Gal : ℝ))) =
      (Nat.card (f.map (Int.castRingHom ℚ)).Factors : ℝ) := by
  have hd := fun μ ↦
    (hasDirichletDensity_factorDegreesPrimeSet_splittingField hf hdisc μ).dirichletDensity_eq
  simp_rw [← hd, dirichletDensity_factorDegreesPrimeSet hf hdisc]
  exact sum_count_one_mul_fullCycleType_div_eq_natCard_factors hf hdisc

/-- **Burnside modular root-multiplicity formula (`dirichletDensity` form).** -/
theorem sum_count_one_mul_dirichletDensity_factorDegreesPrimeSet {f : ℤ[X]} (hf : f.Monic)
    (hdisc : f.discr ≠ 0) :
    (∑ μ ∈ posSumMultisets f.natDegree,
      (μ.count 1 : ℝ) * NumberField.Set.dirichletDensity (f.factorDegreesPrimeSet μ)) =
      (Nat.card (f.map (Int.castRingHom ℚ)).Factors : ℝ) := by
  simp_rw [dirichletDensity_factorDegreesPrimeSet hf hdisc]
  exact sum_count_one_mul_fullCycleType_div_eq_natCard_factors hf hdisc

/-- **Burnside modular root-multiplicity formula for any family of Dirichlet densities.** -/
theorem sum_count_one_mul_of_hasDirichletDensity_factorDegreesPrimeSet {f : ℤ[X]} (hf : f.Monic)
    (hdisc : f.discr ≠ 0) {δ : Multiset ℕ → ℝ}
    (hδ : ∀ μ ∈ posSumMultisets f.natDegree,
      NumberField.Set.HasDirichletDensity (f.factorDegreesPrimeSet μ) (δ μ)) :
    (∑ μ ∈ posSumMultisets f.natDegree, (μ.count 1 : ℝ) * δ μ) =
      (Nat.card (f.map (Int.castRingHom ℚ)).Factors : ℝ) := by
  rw [← sum_count_one_mul_dirichletDensity_factorDegreesPrimeSet hf hdisc]
  exact Finset.sum_congr rfl fun μ hμ ↦ by rw [(hδ μ hμ).dirichletDensity_eq]

/-- **Burnside modular root-multiplicity formula for any family of natural densities.** -/
theorem sum_count_one_mul_of_hasNaturalDensity_factorDegreesPrimeSet {f : ℤ[X]} (hf : f.Monic)
    (hdisc : f.discr ≠ 0) {δ : Multiset ℕ → ℝ}
    (hδ : ∀ μ ∈ posSumMultisets f.natDegree,
      NumberField.Set.HasNaturalDensity (f.factorDegreesPrimeSet μ) (δ μ)) :
    (∑ μ ∈ posSumMultisets f.natDegree, (μ.count 1 : ℝ) * δ μ) =
      (Nat.card (f.map (Int.castRingHom ℚ)).Factors : ℝ) :=
  sum_count_one_mul_of_hasDirichletDensity_factorDegreesPrimeSet hf hdisc fun μ hμ ↦
    NumberField.Set.hasDirichletDensity_of_hasNaturalDensity (hδ μ hμ)

private theorem natCard_factors_map_rat_of_irreducible {f : ℤ[X]} (hf : f.Monic)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) :
    Nat.card (f.map (Int.castRingHom ℚ)).Factors = 1 := by
  have : Unique (f.map (Int.castRingHom ℚ)).Factors :=
    ⟨⟨f.map (Int.castRingHom ℚ), hirr, hf.map _, dvd_rfl⟩, fun q ↦ Subtype.ext <|
      eq_of_monic_of_associated q.monic (hf.map _) (q.irreducible.associated_of_dvd hirr q.dvd)⟩
  exact Nat.card_unique

/-- **Burnside average modular root count for an irreducible polynomial.** If `f : ℤ[X]` is monic
with `f.discr ≠ 0` and `f.map (Int.castRingHom ℚ)` is irreducible in `ℚ[X]`, then the weighted
root-multiplicity sum equals `1`. -/
theorem sum_count_one_mul_dirichletDensity_of_irreducible {f : ℤ[X]} (hf : f.Monic)
    (hdisc : f.discr ≠ 0) (hirr : Irreducible (f.map (Int.castRingHom ℚ))) :
    (∑ μ ∈ posSumMultisets f.natDegree,
      (μ.count 1 : ℝ) * NumberField.Set.dirichletDensity (f.factorDegreesPrimeSet μ)) = 1 := by
  rw [sum_count_one_mul_dirichletDensity_factorDegreesPrimeSet hf hdisc,
    natCard_factors_map_rat_of_irreducible hf hirr, Nat.cast_one]

/-- **Kronecker--Jordan sandwich bounds for `dirichletDensity f.modRootPrimeSet`.**
For monic `f : ℤ[X]` with `f.discr ≠ 0` and `f.map (Int.castRingHom ℚ)` irreducible over `ℚ`,
the density `δ` of `f.modRootPrimeSet` satisfies
`1 / d ≤ δ ≤ 1 - (d - 1) / |Gal(f_ℚ / ℚ)|` with `d = f.natDegree`. -/
theorem dirichletDensity_modRootPrimeSet_bounds_of_irreducible {f : ℤ[X]} (hf : f.Monic)
    (hdisc : f.discr ≠ 0) (hirr : Irreducible (f.map (Int.castRingHom ℚ))) :
    1 / (f.natDegree : ℝ) ≤ NumberField.Set.dirichletDensity f.modRootPrimeSet ∧
      NumberField.Set.dirichletDensity f.modRootPrimeSet ≤
        1 - ((f.natDegree : ℝ) - 1) / (Nat.card (f.map (Int.castRingHom ℚ)).Gal : ℝ) := by
  classical
  set g := f.map (Int.castRingHom ℚ)
  set d := f.natDegree
  have hd_pos : 0 < d := by
    rw [show d = g.natDegree from (hf.natDegree_map (Int.castRingHom ℚ)).symm]
    exact hirr.natDegree_pos
  have hcard_roots : Fintype.card (g.rootSet ℂ) = d := card_rootSet_map_rat_eq_natDegree hf hdisc ℂ
  let c : g.Gal → ℕ := fun σ ↦ Fintype.card (MulAction.fixedBy (g.rootSet ℂ) σ)
  have hburnside : (∑ σ : g.Gal, c σ) = Fintype.card g.Gal := by
    dsimp only [c]
    rw [MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group g.Gal (g.rootSet ℂ),
      ← Nat.card_eq_fintype_card (α := MulAction.orbitRel.Quotient g.Gal (g.rootSet ℂ)),
      TauCeti.natCard_orbitQuotient g ℂ, natCard_factors_map_rat_of_irreducible hf hirr, one_mul]
  let F : Finset g.Gal :=
    Finset.univ.filter fun σ : g.Gal ↦ ∃ α : g.rootSet ℂ, Gal.galActionHom g ℂ σ α = α
  have hF_iff : ∀ σ : g.Gal, σ ∈ F ↔ 0 < c σ := fun σ ↦ by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, c, Fintype.card_pos_iff,
      nonempty_subtype]
    exact Iff.rfl
  have hsum_F : (∑ σ ∈ F, c σ) = Fintype.card g.Gal := by
    rw [← hburnside]
    exact Finset.sum_subset (Finset.subset_univ F) fun σ _ hnot ↦
      Nat.eq_zero_of_not_pos ((hF_iff σ).not.mp hnot)
  have hc_one : c 1 = d := by
    dsimp only [c]; rw [← hcard_roots]
    exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ ↦ by simp)
  have h1F : (1 : g.Gal) ∈ F := (hF_iff 1).mpr (hc_one.symm ▸ hd_pos)
  have hlow_nat : Fintype.card g.Gal ≤ F.card * d := by
    calc Fintype.card g.Gal = ∑ σ ∈ F, c σ := hsum_F.symm
      _ ≤ ∑ _σ ∈ F, d := Finset.sum_le_sum fun σ _ ↦
          hcard_roots ▸ Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      _ = F.card * d := by rw [Finset.sum_const, smul_eq_mul]
  have hupp_nat : F.card + d ≤ Fintype.card g.Gal + 1 := by
    have herase := Finset.add_sum_erase F c h1F
    rw [hsum_F, hc_one] at herase
    have hge_erase : (F.erase 1).card ≤ ∑ σ ∈ F.erase 1, c σ := by
      calc (F.erase 1).card = ∑ _σ ∈ F.erase 1, 1 := by simp
        _ ≤ ∑ σ ∈ F.erase 1, c σ :=
          Finset.sum_le_sum fun σ hσ ↦ (hF_iff σ).mp (Finset.mem_of_mem_erase hσ)
    have hcard_erase : (F.erase 1).card + 1 = F.card := Finset.card_erase_add_one h1F
    omega
  have hF_card : F.card =
      Nat.card {σ : g.Gal // ∃ α : g.rootSet ℂ, Gal.galActionHom g ℂ σ α = α} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hG_pos : (0 : ℝ) < (Nat.card g.Gal : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  rw [dirichletDensity_modRootPrimeSet hf hdisc, ← hF_card]
  have hG_eq : (Fintype.card g.Gal : ℝ) = (Nat.card g.Gal : ℝ) := by rw [Nat.card_eq_fintype_card]
  have hlow_real : (Nat.card g.Gal : ℝ) ≤ (F.card : ℝ) * (d : ℝ) :=
    hG_eq ▸ by exact_mod_cast hlow_nat
  have hupp_real : (F.card : ℝ) + (d : ℝ) ≤ (Nat.card g.Gal : ℝ) + 1 :=
    hG_eq ▸ by exact_mod_cast hupp_nat
  exact ⟨(div_le_div_iff₀ hd_real hG_pos).mpr (by linarith),
    by rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hG_pos, one_mul]; linarith⟩

/-- **Kronecker--Jordan sandwich bounds for any Dirichlet density `δ` of `f.modRootPrimeSet`.** -/
theorem modRootPrimeSet_density_bounds_of_hasDirichletDensity {f : ℤ[X]} (hf : f.Monic)
    (hdisc : f.discr ≠ 0) (hirr : Irreducible (f.map (Int.castRingHom ℚ))) {δ : ℝ}
    (hδ : NumberField.Set.HasDirichletDensity f.modRootPrimeSet δ) :
    1 / (f.natDegree : ℝ) ≤ δ ∧
      δ ≤ 1 - ((f.natDegree : ℝ) - 1) / (Nat.card (f.map (Int.castRingHom ℚ)).Gal : ℝ) :=
  hδ.dirichletDensity_eq ▸ dirichletDensity_modRootPrimeSet_bounds_of_irreducible hf hdisc hirr

/-- **Kronecker--Jordan sandwich bounds for any natural density `δ` of `f.modRootPrimeSet`.** -/
theorem modRootPrimeSet_density_bounds_of_hasNaturalDensity {f : ℤ[X]} (hf : f.Monic)
    (hdisc : f.discr ≠ 0) (hirr : Irreducible (f.map (Int.castRingHom ℚ))) {δ : ℝ}
    (hδ : NumberField.Set.HasNaturalDensity f.modRootPrimeSet δ) :
    1 / (f.natDegree : ℝ) ≤ δ ∧
      δ ≤ 1 - ((f.natDegree : ℝ) - 1) / (Nat.card (f.map (Int.castRingHom ℚ)).Gal : ℝ) :=
  modRootPrimeSet_density_bounds_of_hasDirichletDensity hf hdisc hirr
    (NumberField.Set.hasDirichletDensity_of_hasNaturalDensity hδ)

/-- **Kronecker's polynomial root-density theorem (five-way equivalence).**
For monic `f : ℤ[X]` with `f.discr ≠ 0` and `f.map (Int.castRingHom ℚ)` irreducible over `ℚ`,
the following are equivalent: (1) `f.natDegree = 1`; (2) `∃ n : ℤ, f.eval n = 0`;
(3) `f.modRootPrimeSetᶜ.Finite`; (4) `HasNaturalDensity f.modRootPrimeSet 1`;
(5) `HasDirichletDensity f.modRootPrimeSet 1`. -/
theorem kronecker_modRootPrimeSet_tfae {f : ℤ[X]} (hf : f.Monic) (hdisc : f.discr ≠ 0)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) :
    [f.natDegree = 1, ∃ n : ℤ, f.eval n = 0, f.modRootPrimeSetᶜ.Finite,
     NumberField.Set.HasNaturalDensity f.modRootPrimeSet 1,
     NumberField.Set.HasDirichletDensity f.modRootPrimeSet 1].TFAE := by
  tfae_have 1 → 2 := fun h1 ↦ ⟨-f.coeff 0, by conv_lhs => rw [hf.eq_X_add_C h1]; simp⟩
  tfae_have 2 → 3 := fun h2 ↦ by
    rw [modRootPrimeSet_eq_univ_of_exists_eval_eq_zero h2, Set.compl_univ]
    exact Set.finite_empty
  tfae_have 3 → 4 := fun h3 ↦ by
    simpa only [compl_compl, sub_zero] using (NumberField.Set.hasNaturalDensity_of_finite h3).compl
  tfae_have 4 → 5 := NumberField.Set.hasDirichletDensity_of_hasNaturalDensity
  tfae_have 5 → 1 := by
    intro h5
    have hupp := (modRootPrimeSet_density_bounds_of_hasDirichletDensity hf hdisc hirr h5).2
    have hG_pos : (0 : ℝ) < (Nat.card (f.map (Int.castRingHom ℚ)).Gal : ℝ) :=
      Nat.cast_pos.mpr Nat.card_pos
    have hsub_nonpos : (f.natDegree : ℝ) - 1 ≤ 0 := by
      by_contra hpos; push Not at hpos
      linarith [div_pos hpos hG_pos]
    have hle : f.natDegree ≤ 1 := by exact_mod_cast (by linarith : (f.natDegree : ℝ) ≤ 1)
    have hpos : 0 < f.natDegree := (hf.natDegree_map (Int.castRingHom ℚ)) ▸ hirr.natDegree_pos
    omega
  tfae_finish

/-- Equivalence between `f.natDegree = 1` and existence of an integer root for monic irreducible
`f`. -/
theorem natDegree_eq_one_iff_exists_int_eval_eq_zero {f : ℤ[X]} (hf : f.Monic)
    (hdisc : f.discr ≠ 0) (hirr : Irreducible (f.map (Int.castRingHom ℚ))) :
    f.natDegree = 1 ↔ ∃ n : ℤ, f.eval n = 0 :=
  (kronecker_modRootPrimeSet_tfae hf hdisc hirr).out 1 2

/-- Equivalence between `f.natDegree = 1` and finiteness of `f.modRootPrimeSetᶜ` for monic
irreducible `f`. -/
theorem natDegree_eq_one_iff_compl_modRootPrimeSet_finite {f : ℤ[X]} (hf : f.Monic)
    (hdisc : f.discr ≠ 0) (hirr : Irreducible (f.map (Int.castRingHom ℚ))) :
    f.natDegree = 1 ↔ f.modRootPrimeSetᶜ.Finite :=
  (kronecker_modRootPrimeSet_tfae hf hdisc hirr).out 1 3

/-- Equivalence between `f.natDegree = 1` and natural density `1` of `f.modRootPrimeSet` for monic
irreducible `f`. -/
theorem natDegree_eq_one_iff_hasNaturalDensity_modRootPrimeSet_one {f : ℤ[X]} (hf : f.Monic)
    (hdisc : f.discr ≠ 0) (hirr : Irreducible (f.map (Int.castRingHom ℚ))) :
    f.natDegree = 1 ↔ NumberField.Set.HasNaturalDensity f.modRootPrimeSet 1 :=
  (kronecker_modRootPrimeSet_tfae hf hdisc hirr).out 1 4

/-- Equivalence between `f.natDegree = 1` and Dirichlet density `1` of `f.modRootPrimeSet` for
monic irreducible `f`. -/
theorem natDegree_eq_one_iff_hasDirichletDensity_modRootPrimeSet_one {f : ℤ[X]} (hf : f.Monic)
    (hdisc : f.discr ≠ 0) (hirr : Irreducible (f.map (Int.castRingHom ℚ))) :
    f.natDegree = 1 ↔ NumberField.Set.HasDirichletDensity f.modRootPrimeSet 1 :=
  (kronecker_modRootPrimeSet_tfae hf hdisc hirr).out 1 5

/-- Equivalence between existence of an integer root and natural density `1` of `f.modRootPrimeSet`
for monic irreducible `f`. -/
theorem exists_int_eval_eq_zero_iff_hasNaturalDensity_modRootPrimeSet_one {f : ℤ[X]} (hf : f.Monic)
    (hdisc : f.discr ≠ 0) (hirr : Irreducible (f.map (Int.castRingHom ℚ))) :
    (∃ n : ℤ, f.eval n = 0) ↔ NumberField.Set.HasNaturalDensity f.modRootPrimeSet 1 :=
  (kronecker_modRootPrimeSet_tfae hf hdisc hirr).out 2 4

/-- Equivalence between existence of an integer root and Dirichlet density `1` of
`f.modRootPrimeSet` for monic irreducible `f`. -/
theorem exists_int_eval_eq_zero_iff_hasDirichletDensity_modRootPrimeSet_one {f : ℤ[X]}
    (hf : f.Monic) (hdisc : f.discr ≠ 0) (hirr : Irreducible (f.map (Int.castRingHom ℚ))) :
    (∃ n : ℤ, f.eval n = 0) ↔ NumberField.Set.HasDirichletDensity f.modRootPrimeSet 1 :=
  (kronecker_modRootPrimeSet_tfae hf hdisc hirr).out 2 5

/-- **Modular root obstruction of positive density for irreducible polynomials of degree `> 1`.** -/
theorem exists_hasNaturalDensity_compl_modRootPrimeSet_of_one_lt {f : ℤ[X]} (hf : f.Monic)
    (hdisc : f.discr ≠ 0) (hirr : Irreducible (f.map (Int.castRingHom ℚ)))
    (hd : 1 < f.natDegree) :
    ∃ δ : ℝ,
      ((f.natDegree : ℝ) - 1) / (Nat.card (f.map (Int.castRingHom ℚ)).Gal : ℝ) ≤ δ ∧ 0 < δ ∧
        NumberField.Set.HasNaturalDensity f.modRootPrimeSetᶜ δ ∧
        NumberField.Set.HasDirichletDensity f.modRootPrimeSetᶜ δ := by
  have hnat := hasNaturalDensity_modRootPrimeSet hf hdisc
  have hupp := (modRootPrimeSet_density_bounds_of_hasNaturalDensity hf hdisc hirr hnat).2
  have hcompl := hnat.compl
  have hlow : ((f.natDegree : ℝ) - 1) / (Nat.card (f.map (Int.castRingHom ℚ)).Gal : ℝ) ≤
      1 - (Nat.card {σ : (f.map (Int.castRingHom ℚ)).Gal //
        ∃ α : (f.map (Int.castRingHom ℚ)).rootSet ℂ,
          Gal.galActionHom (f.map (Int.castRingHom ℚ)) ℂ σ α = α} : ℝ) /
        (Nat.card (f.map (Int.castRingHom ℚ)).Gal : ℝ) := by linarith
  have hpos_bound : 0 < ((f.natDegree : ℝ) - 1) / (Nat.card (f.map (Int.castRingHom ℚ)).Gal : ℝ) :=
    div_pos (sub_pos.mpr (by exact_mod_cast hd)) (Nat.cast_pos.mpr Nat.card_pos)
  exact ⟨_, hlow, hpos_bound.trans_le hlow, hcompl,
    NumberField.Set.hasDirichletDensity_of_hasNaturalDensity hcompl⟩

/-- If `f : ℤ[X]` is monic with `f.discr ≠ 0`, `f.map (Int.castRingHom ℚ)` is irreducible over `ℚ`,
and `1 < f.natDegree`, then infinitely many primes admit no modular root of `f`. -/
theorem infinite_compl_modRootPrimeSet_of_one_lt_natDegree {f : ℤ[X]} (hf : f.Monic)
    (hdisc : f.discr ≠ 0) (hirr : Irreducible (f.map (Int.castRingHom ℚ)))
    (hd : 1 < f.natDegree) : f.modRootPrimeSetᶜ.Infinite :=
  let ⟨_, _, hpos, hnat, _⟩ :=
    exists_hasNaturalDensity_compl_modRootPrimeSet_of_one_lt hf hdisc hirr hd
  hnat.infinite hpos.ne'

end BurnsideKronecker

/-! ### The Legendre--Steinitz reducible local-global counterexample -/

private theorem exists_isRoot_map_zmod_congr {f : ℤ[X]} {p q : ℕ} (h : p = q) :
    (∃ x : ZMod p, (f.map (Int.castRingHom (ZMod p))).IsRoot x) ↔
      ∃ x : ZMod q, (f.map (Int.castRingHom (ZMod q))).IsRoot x := by subst h; rfl

/-- The *Legendre--Steinitz polynomial* $(X^2 + 1)(X^2 - 2)(X^2 + 2) \in \mathbb{Z}[X]$: a monic
separable polynomial of degree `6` with no rational root that nevertheless possesses a root modulo
every rational prime. -/
noncomputable def legendreSteinitzPoly : ℤ[X] := (X ^ 2 + 1) * (X ^ 2 - 2) * (X ^ 2 + 2)

/-- Definitional unfolding of `Polynomial.legendreSteinitzPoly`. -/
theorem legendreSteinitzPoly_def :
    legendreSteinitzPoly = (X ^ 2 + 1) * (X ^ 2 - 2) * (X ^ 2 + 2) := by
  rw [legendreSteinitzPoly]

private theorem monic_legendreSteinitz_factors :
    (X ^ 2 + 1 : ℤ[X]).Monic ∧ (X ^ 2 - 2 : ℤ[X]).Monic ∧ (X ^ 2 + 2 : ℤ[X]).Monic :=
  ⟨by simpa only [C_1] using monic_X_pow_add_C (1 : ℤ) (by decide : 2 ≠ 0),
   by simpa only [map_ofNat] using monic_X_pow_sub_C (2 : ℤ) (by decide : 2 ≠ 0),
   by simpa only [map_ofNat] using monic_X_pow_add_C (2 : ℤ) (by decide : 2 ≠ 0)⟩

/-- `Polynomial.legendreSteinitzPoly` is monic. -/
theorem monic_legendreSteinitzPoly : legendreSteinitzPoly.Monic := by
  rw [legendreSteinitzPoly_def]
  obtain ⟨h1, h2, h3⟩ := monic_legendreSteinitz_factors
  exact (h1.mul h2).mul h3

/-- `Polynomial.legendreSteinitzPoly` has natural degree `6`. -/
@[simp]
theorem natDegree_legendreSteinitzPoly : legendreSteinitzPoly.natDegree = 6 := by
  rw [legendreSteinitzPoly_def]
  obtain ⟨hm1, hm2, hm3⟩ := monic_legendreSteinitz_factors
  have hd1 : (X ^ 2 + 1 : ℤ[X]).natDegree = 2 := by
    simpa only [C_1] using natDegree_X_pow_add_C (n := 2) (r := (1 : ℤ))
  have hd2 : (X ^ 2 - 2 : ℤ[X]).natDegree = 2 := by
    simpa only [map_ofNat] using natDegree_X_pow_sub_C (n := 2) (a := (2 : ℤ))
  have hd3 : (X ^ 2 + 2 : ℤ[X]).natDegree = 2 := by
    simpa only [map_ofNat] using natDegree_X_pow_add_C (n := 2) (r := (2 : ℤ))
  rw [(hm1.mul hm2).natDegree_mul hm3, hm1.natDegree_mul hm2, hd1, hd2, hd3]

private theorem separable_X_sq_add_rat {a : ℚ} (ha : a ≠ 0) : (X ^ 2 + C a : ℚ[X]).Separable := by
  refine ⟨C a⁻¹, -C (a⁻¹ / 2) * X, ?_⟩
  have hder : (X ^ 2 + C a : ℚ[X]).derivative = C 2 * X := by
    rw [derivative_add, derivative_X_pow, derivative_C, add_zero]; simp [Nat.cast_ofNat]
  have h1 : C a⁻¹ * C a = (1 : ℚ[X]) := by rw [← C_mul, inv_mul_cancel₀ ha, C_1]
  have h2 : C (a⁻¹ / 2) * C (2 : ℚ) = C a⁻¹ := by rw [← C_mul, div_mul_cancel₀ _ two_ne_zero]
  rw [hder]
  calc C a⁻¹ * (X ^ 2 + C a) + -C (a⁻¹ / 2) * X * (C 2 * X)
      = C a⁻¹ * X ^ 2 + C a⁻¹ * C a - (C (a⁻¹ / 2) * C (2 : ℚ)) * X ^ 2 := by ring
    _ = 1 := by rw [h1, h2]; ring

private theorem isCoprime_X_sq_add_rat {a b : ℚ} (hab : a ≠ b) :
    IsCoprime (X ^ 2 + C a : ℚ[X]) (X ^ 2 + C b) := by
  refine ⟨C (a - b)⁻¹, -C (a - b)⁻¹, ?_⟩
  have h : C (a - b)⁻¹ * C (a - b) = (1 : ℚ[X]) := by
    rw [← C_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hab), C_1]
  calc C (a - b)⁻¹ * (X ^ 2 + C a) + -C (a - b)⁻¹ * (X ^ 2 + C b)
      = C (a - b)⁻¹ * (C a - C b) := by ring
    _ = C (a - b)⁻¹ * C (a - b) := by rw [← C_sub]
    _ = 1 := h

/-- `Polynomial.legendreSteinitzPoly` has nonzero discriminant. -/
theorem discr_legendreSteinitzPoly_ne_zero : legendreSteinitzPoly.discr ≠ 0 := by
  refine (monic_legendreSteinitzPoly.discr_ne_zero_iff_separable_map ℚ).mpr ?_
  have hmap : legendreSteinitzPoly.map (algebraMap ℤ ℚ) =
      (X ^ 2 + C (1 : ℚ)) * (X ^ 2 + C (-2 : ℚ)) * (X ^ 2 + C (2 : ℚ)) := by
    rw [legendreSteinitzPoly_def]
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat, C_1, map_neg, map_ofNat]
    ring
  rw [hmap]
  exact ((separable_X_sq_add_rat (by norm_num)).mul (separable_X_sq_add_rat (by norm_num))
    (isCoprime_X_sq_add_rat (by norm_num))).mul (separable_X_sq_add_rat (by norm_num))
    ((isCoprime_X_sq_add_rat (by norm_num)).mul_left (isCoprime_X_sq_add_rat (by norm_num)))

/-- `Polynomial.legendreSteinitzPoly` is reducible over `ℚ`. -/
theorem not_irreducible_map_rat_legendreSteinitzPoly :
    ¬ Irreducible (legendreSteinitzPoly.map (Int.castRingHom ℚ)) := by
  intro hirr
  have hfac : legendreSteinitzPoly.map (Int.castRingHom ℚ) =
      ((X ^ 2 + 1) * (X ^ 2 - 2)) * (X ^ 2 + 2) := by
    rw [legendreSteinitzPoly_def]; simp [Polynomial.map_mul]
  rcases hirr.isUnit_or_isUnit hfac with hu | hu
  · have hd : 0 < (X ^ 2 + 1 : ℚ[X]).natDegree := by
      simpa only [C_1] using (natDegree_X_pow_add_C (n := 2) (r := (1 : ℚ))).symm ▸
        (by decide : 0 < 2)
    exact not_isUnit_of_natDegree_pos _ hd (isUnit_of_mul_isUnit_left hu)
  · have hd : 0 < (X ^ 2 + 2 : ℚ[X]).natDegree := by
      simpa only [map_ofNat] using (natDegree_X_pow_add_C (n := 2) (r := (2 : ℚ))).symm ▸
        (by decide : 0 < 2)
    exact not_isUnit_of_natDegree_pos _ hd hu

/-- `Polynomial.legendreSteinitzPoly` has no root in `ℚ` (via `eval₂`). -/
theorem eval₂_rat_legendreSteinitzPoly_ne_zero (q : ℚ) :
    legendreSteinitzPoly.eval₂ (Int.castRingHom ℚ) q ≠ 0 := by
  rw [legendreSteinitzPoly_def]
  simp only [eval₂_mul, eval₂_add, eval₂_sub, eval₂_X_pow, eval₂_one, eval₂_ofNat]
  have h2 : q ^ 2 - 2 ≠ 0 := fun h ↦
    (by norm_num : ¬ IsSquare (2 : ℚ)) ⟨q, by linear_combination -h⟩
  exact mul_ne_zero (mul_ne_zero (by positivity) h2) (by positivity)

/-- `Polynomial.legendreSteinitzPoly` mapped to `ℚ[X]` has no rational root. -/
theorem eval_map_rat_legendreSteinitzPoly_ne_zero (q : ℚ) :
    (legendreSteinitzPoly.map (Int.castRingHom ℚ)).eval q ≠ 0 := by
  rw [eval_map]; exact eval₂_rat_legendreSteinitzPoly_ne_zero q

/-- `Polynomial.legendreSteinitzPoly` has no integer root. -/
theorem eval_legendreSteinitzPoly_ne_zero (n : ℤ) :
    legendreSteinitzPoly.eval n ≠ 0 := fun hn ↦
  eval₂_rat_legendreSteinitzPoly_ne_zero (n : ℚ) (by
    rw [show (n : ℚ) = Int.castRingHom ℚ n from rfl, eval₂_at_apply, hn, map_zero])

private theorem isSquare_mul_of_not_isSquare {F : Type*} [Field F] [Finite F]
    (hchar : ringChar F ≠ 2) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hna : ¬ IsSquare a) (hnb : ¬ IsSquare b) : IsSquare (a * b) := by
  let _ : Fintype F := Fintype.ofFinite F
  have half_eq_neg_one : ∀ {x : F}, x ≠ 0 → ¬ IsSquare x → x ^ (Fintype.card F / 2) = -1 := by
    intro x hx hnx
    have hsq : (x ^ (Fintype.card F / 2)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, Nat.two_mul_odd_div_two (FiniteField.odd_card_of_char_ne_two hchar)]
      exact FiniteField.pow_card_sub_one_eq_one x hx
    exact (sq_eq_one_iff.mp hsq).resolve_left ((FiniteField.isSquare_iff hchar hx).not.mp hnx)
  rw [FiniteField.isSquare_iff hchar (mul_ne_zero ha hb), mul_pow,
    half_eq_neg_one ha hna, half_eq_neg_one hb hnb, neg_one_mul, neg_neg]

/-- **Legendre--Steinitz modular root theorem.** Every prime ideal of `𝓞 ℚ` belongs to
`legendreSteinitzPoly.modRootPrimeSet`. -/
@[simp]
theorem modRootPrimeSet_legendreSteinitzPoly : legendreSteinitzPoly.modRootPrimeSet = Set.univ := by
  refine Set.eq_univ_of_forall fun 𝔭 ↦ ?_
  set p := Ideal.absNorm 𝔭.asIdeal
  have hp : p.Prime := Fact.out
  rcases hp.eq_two_or_odd' with hp2 | hodd
  · rw [mem_modRootPrimeSet_iff, exists_isRoot_map_zmod_congr hp2]
    refine ⟨1, ?_⟩
    rw [IsRoot.def, legendreSteinitzPoly_def]
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat, eval_mul, eval_add, eval_sub,
      eval_pow, eval_X, eval_one, eval_ofNat]
    decide
  · rw [mem_modRootPrimeSet_iff_eval_eq_zero]
    have hne2 : p ≠ 2 := fun h ↦ absurd (h ▸ hodd) (by decide)
    have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hne2
    have heval : ∀ x : ZMod p, (legendreSteinitzPoly.map (Int.castRingHom (ZMod p))).eval x =
        (x ^ 2 + 1) * (x ^ 2 - 2) * (x ^ 2 + 2) := fun x ↦ by
      rw [legendreSteinitzPoly_def]
      simp [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub]
    by_cases h1 : IsSquare (-1 : ZMod p)
    · obtain ⟨x, hx⟩ := h1; exact ⟨x, by rw [heval, sq, ← hx]; ring⟩
    · by_cases h2 : IsSquare (2 : ZMod p)
      · obtain ⟨x, hx⟩ := h2; exact ⟨x, by rw [heval, sq, ← hx]; ring⟩
      · have hneg1_ne : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
        have h2_ne : (2 : ZMod p) ≠ 0 := fun h20 ↦
          hne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
            ((ZMod.natCast_eq_zero_iff 2 p).mp h20))
        obtain ⟨x, hx⟩ := isSquare_mul_of_not_isSquare hchar hneg1_ne h2_ne h1 h2
        exact ⟨x, by rw [heval, show x ^ 2 = -2 by rw [sq, ← hx]; ring]; ring⟩

/-- `legendreSteinitzPoly.modRootPrimeSet` has natural density `1`. -/
theorem hasNaturalDensity_modRootPrimeSet_legendreSteinitzPoly :
    NumberField.Set.HasNaturalDensity legendreSteinitzPoly.modRootPrimeSet 1 := by
  rw [modRootPrimeSet_legendreSteinitzPoly]
  exact NumberField.Set.hasNaturalDensity_univ

/-- `legendreSteinitzPoly.modRootPrimeSet` has Dirichlet density `1`. -/
theorem hasDirichletDensity_modRootPrimeSet_legendreSteinitzPoly :
    NumberField.Set.HasDirichletDensity legendreSteinitzPoly.modRootPrimeSet 1 :=
  NumberField.Set.hasDirichletDensity_of_hasNaturalDensity
    hasNaturalDensity_modRootPrimeSet_legendreSteinitzPoly

/-- The Dirichlet density of `legendreSteinitzPoly.modRootPrimeSet` equals `1`. -/
theorem dirichletDensity_modRootPrimeSet_legendreSteinitzPoly :
    NumberField.Set.dirichletDensity legendreSteinitzPoly.modRootPrimeSet = 1 :=
  hasDirichletDensity_modRootPrimeSet_legendreSteinitzPoly.dirichletDensity_eq

end Polynomial
