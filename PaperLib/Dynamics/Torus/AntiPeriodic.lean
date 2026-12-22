module

public import PaperLib.Dynamics.Torus.KroneckerClosure
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.PSeries

/-!
# Unimodular Lattice Vectors, Anti-Periodic Functions, and Projected Gradients

This module develops four reusable components for lattice geometry, periodic/antiperiodic analysis,
and differential geometry of level sets:

1. **Unimodular integer vectors, gcd normalization, and orthogonal sublattices**: coordinate
   characterizations of `Module.IsUnimodular ℤ L` on finite-rank integer lattices `ι → ℤ` via
   `L ⬝ᵥ z = 1`, `Int.vecGcd L = 1`, and indivisibility; primitive normalization `Int.primVec`;
   orthogonal sublattices `Int.orthSubgroup L`, `(ι → ℤ) ⧸ Int.orthSubgroup L ≃+ ℤ`, unique
   factorization of integer functionals vanishing on `Int.orthSubgroup L`, and quotient index.
2. **Divergence of the inverse-cube lattice series**: divergence of `∑ ‖L‖⁻³` over primitive
   integer vectors `L ∈ ℤ³` with odd coordinate sum, and hence over all primitive `L ∈ ℤ³`.
3. **Antiperiodic level-set translation and derivative equivariance**: extending Mathlib's
   `Function.Periodic` and `Function.Antiperiodic` with algebraic closure, level/sublevel-set
   translation identities, orthogonal-sublattice parity dichotomies, and Fréchet derivative and
   gradient equivariance under periodic and antiperiodic shifts.
4. **Projected plane gradients and intrinsic outward/inward normal vectors**: orthogonal projection
   `Function.planeGradient H f x` of `gradient f x` onto `Hᗮ`, directional derivatives along
   `planeGradient`, and intrinsic one-sided normal predicates `Set.IsOutwardNormalAt` and
   `Set.IsInwardNormalAt` with translation invariance and sublevel/superlevel characterizations.

## Main declarations

- `Module.isUnimodular_int_pi_iff_exists_dotProduct_eq_one`,
  `Module.isUnimodular_int_pi_iff_vecGcd_eq_one`, `Module.isUnimodular_int_pi_iff_indivisible`
- `Int.vecGcd`, `Int.primVec`, `Int.vecGcd_smul_primVec`, `Int.isUnimodular_primVec_of_ne_zero`,
  `Int.eq_smul_primVec_unique`
- `Int.dotProductAddHom`, `Int.orthSubgroup`, `Int.surjective_dotProductAddHom`,
  `Int.quotOrthSubgroupEquivInt`, `Int.exists_eq_mul_dotProduct_of_orthSubgroup_le_ker`,
  `Int.range_eq_zmultiples_of_eq_mul_dotProduct`, `Int.quotRangeEquivZMod`,
  `Int.natCard_quot_range_mul_dotProduct`, `Int.finite_quot_range_mul_dotProduct`
- `Int.not_summable_norm_inv_cube_isUnimodular_odd_sum_fin3`,
  `Int.not_summable_norm_inv_cube_isUnimodular_fin3`
- `Function.Antiperiodic.neg_fun`, `Function.Antiperiodic.add_fun`,
  `Function.Antiperiodic.sub_fun`, `Function.Antiperiodic.levelSet_neg_eq_translate`,
  `Function.Antiperiodic.sublevel_gt_eq_translate_of_level`,
  `Function.Antiperiodic.sublevel_gt_eq_translate`,
  `Function.Antiperiodic.not_mem_of_isLatticePeriodic`,
  `Function.Antiperiodic.periodic_or_antiperiodic_of_orthSubgroup`,
  `Function.Periodic.fderiv_add`, `Function.Periodic.gradient_add`,
  `Function.Antiperiodic.fderiv_add`, `Function.Antiperiodic.gradient_add`
- `Function.planeGradient`, `Function.inner_planeGradient_eq_zero`,
  `Function.planeGradient_inner_eq_zero`, `Function.inner_gradient_planeGradient`,
  `Function.planeGradient_eq_zero_iff`, `Function.Periodic.planeGradient_add`,
  `Function.Antiperiodic.planeGradient_add`,
  `Function.hasDerivAt_comp_add_smul_of_differentiableAt`,
  `Function.hasDerivAt_comp_add_smul_planeGradient`
- `Set.IsOutwardNormalAt`, `Set.IsInwardNormalAt`,
  `Set.not_isOutwardNormalAt_and_isInwardNormalAt`, `Set.isOutwardNormalAt_translate_iff`,
  `Set.isInwardNormalAt_translate_iff`, `Set.isOutwardNormalAt_sublevel_of_hasDerivAt_pos`,
  `Set.isInwardNormalAt_superlevel_of_hasDerivAt_pos`,
  `Set.isOutwardNormalAt_sublevel_planeGradient`, `Set.isInwardNormalAt_superlevel_planeGradient`

## References

* Seongmin Kim, *Inhomogeneous Khintchine-Groshev theorem without monotonicity*,
  arXiv:2411.07932 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Section 1: Unimodular integer vectors, gcd normalization, and orthogonal sublattices -/

namespace Int

section VecGcd

variable {ι : Type*} [Fintype ι]

/-- Greatest common divisor of the absolute values of the coordinates of `v : ι → ℤ`. -/
def vecGcd (v : ι → ℤ) : ℕ := Finset.univ.gcd fun i ↦ (v i).natAbs

/-- Definitional formula for `Int.vecGcd`. -/
lemma vecGcd_def (v : ι → ℤ) : vecGcd v = Finset.univ.gcd fun i ↦ (v i).natAbs := rfl

@[simp, grind =] lemma vecGcd_zero : vecGcd (0 : ι → ℤ) = 0 :=
  Finset.gcd_eq_zero_iff.mpr fun _ _ ↦ rfl

@[simp] lemma vecGcd_eq_zero_iff {v : ι → ℤ} : vecGcd v = 0 ↔ v = 0 := by
  simp [vecGcd_def, Finset.gcd_eq_zero_iff, funext_iff]

@[simp] lemma vecGcd_pos_iff {v : ι → ℤ} : 0 < vecGcd v ↔ v ≠ 0 :=
  Nat.pos_iff_ne_zero.trans (not_congr vecGcd_eq_zero_iff)

@[simp] lemma vecGcd_neg (v : ι → ℤ) : vecGcd (-v) = vecGcd v := by simp [vecGcd_def]

/-- `Int.vecGcd v` divides `(v i).natAbs` for every coordinate `i`. -/
lemma vecGcd_dvd_natAbs (v : ι → ℤ) (i : ι) : vecGcd v ∣ (v i).natAbs :=
  Finset.gcd_dvd (Finset.mem_univ i)

/-- `(Int.vecGcd v : ℤ)` divides `v i` for every coordinate `i`. -/
lemma vecGcd_dvd_apply (v : ι → ℤ) (i : ι) : (vecGcd v : ℤ) ∣ v i :=
  Int.natCast_dvd.mpr (vecGcd_dvd_natAbs v i)

/-- Divisibility characterization of `Int.vecGcd v`. -/
lemma dvd_vecGcd_iff {d : ℕ} {v : ι → ℤ} : d ∣ vecGcd v ↔ ∀ i : ι, d ∣ (v i).natAbs := by
  simp [vecGcd_def, Finset.dvd_gcd_iff]

/-- Scaling by `k : ℕ` multiplies `Int.vecGcd` by `k`. -/
lemma vecGcd_smul_nat (k : ℕ) (v : ι → ℤ) : vecGcd (k • v) = k * vecGcd v := by
  have hfn : (fun i : ι ↦ ((k • v) i).natAbs) = fun i ↦ k * (v i).natAbs :=
    funext fun i ↦ by simp [Pi.smul_apply, Int.natAbs_mul]
  simpa only [vecGcd_def, hfn, normalize_eq] using
    Finset.gcd_mul_left (s := Finset.univ) (f := fun i ↦ (v i).natAbs) (a := k)

/-- Scaling by `c : ℤ` multiplies `Int.vecGcd` by `c.natAbs`. -/
lemma vecGcd_smul_int (c : ℤ) (v : ι → ℤ) : vecGcd (c • v) = c.natAbs * vecGcd v := by
  simpa only [vecGcd_def, Pi.smul_apply, smul_eq_mul, Int.natAbs_mul, normalize_eq] using
    Finset.gcd_mul_left (s := Finset.univ) (f := fun i ↦ (v i).natAbs) (a := c.natAbs)

/-- Primitive normalization of an integer vector `v : ι → ℤ`, dividing every coordinate by
`Int.vecGcd v` (returning `0` at `v = 0` via totalized integer division). -/
def primVec (v : ι → ℤ) : ι → ℤ := fun i ↦ v i / (vecGcd v : ℤ)

/-- Definitional formula for `Int.primVec`. -/
lemma primVec_def (v : ι → ℤ) : primVec v = fun i ↦ v i / (vecGcd v : ℤ) := rfl

@[simp, grind =] lemma primVec_apply (v : ι → ℤ) (i : ι) : primVec v i = v i / (vecGcd v : ℤ) := rfl

@[simp] lemma primVec_zero : primVec (0 : ι → ℤ) = 0 := by ext i; simp [primVec_apply]

/-- Multiplying `Int.primVec v` by `Int.vecGcd v` recovers `v` (including at `v = 0`). -/
theorem vecGcd_smul_primVec (v : ι → ℤ) : (vecGcd v : ℤ) • primVec v = v := by
  ext i; simp only [Pi.smul_apply, smul_eq_mul, primVec_apply]
  exact Int.mul_ediv_cancel' (vecGcd_dvd_apply v i)

end VecGcd

end Int

namespace Module

private lemma exists_finset_sum_eq_gcd {ι : Type*} (L : ι → ℤ) (s : Finset ι) :
    ∃ z : ι → ℤ, ∑ i ∈ s, L i * z i = ((s.gcd (fun i ↦ (L i).natAbs) : ℕ) : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    rcases ih with ⟨z', hz'⟩
    set d : ℕ := s.gcd fun i ↦ (L i).natAbs
    have hbez : ((Int.gcd (L a) (d : ℤ) : ℕ) : ℤ) =
        L a * Int.gcdA (L a) (d : ℤ) + (d : ℤ) * Int.gcdB (L a) (d : ℤ) :=
      Int.gcd_eq_gcd_ab (L a) (d : ℤ)
    refine ⟨fun i ↦ if i = a then Int.gcdA (L a) (d : ℤ) else Int.gcdB (L a) (d : ℤ) * z' i, ?_⟩
    rw [Finset.sum_insert ha]; simp only [↓reduceIte]
    have hsum_s : ∑ i ∈ s, L i * (if i = a then Int.gcdA (L a) (d : ℤ)
        else Int.gcdB (L a) (d : ℤ) * z' i) = Int.gcdB (L a) (d : ℤ) * (d : ℤ) := by
      rw [← hz', Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
      simp only [hne, ↓reduceIte]; ring
    rw [hsum_s, Finset.gcd_insert]
    have hgcd_eq : gcd (L a).natAbs d = Int.gcd (L a) (d : ℤ) := by
      simp only [Int.gcd, Int.natAbs_natCast]; rfl
    rw [hgcd_eq, hbez]; ring

section UnimodularIntPi

variable {ι : Type*} [Fintype ι]

/-- An integer vector `L : ι → ℤ` over a finite index type `ι` is `ℤ`-unimodular (primitive) if and
only if there exists `z : ι → ℤ` with `L ⬝ᵥ z = 1`. -/
theorem isUnimodular_int_pi_iff_exists_dotProduct_eq_one (L : ι → ℤ) :
    Module.IsUnimodular ℤ L ↔ ∃ z : ι → ℤ, L ⬝ᵥ z = 1 := by
  classical
  rw [Module.isUnimodular_int_iff]
  refine ⟨fun ⟨φ, hφ⟩ ↦ ⟨fun i ↦ φ (Pi.single i 1), ?_⟩, fun ⟨z, hz⟩ ↦
    ⟨AddMonoidHom.mk ⟨fun w ↦ w ⬝ᵥ z, zero_dotProduct z⟩ fun u v ↦ add_dotProduct u v z, hz⟩⟩
  have hL_eq : L = ∑ i : ι, L i • Pi.single i (1 : ℤ) := by ext j; simp [Pi.single_apply]
  have hφ_sum : φ L = ∑ i : ι, L i * φ (Pi.single i 1) := by
    conv_lhs => rw [hL_eq]
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_zsmul, smul_eq_mul]
  rw [dotProduct, ← hφ_sum, hφ]

/-- An integer vector `L : ι → ℤ` over a finite index type `ι` is `ℤ`-unimodular if and only if the
greatest common divisor of its coordinates is `1`. -/
theorem isUnimodular_int_pi_iff_vecGcd_eq_one (L : ι → ℤ) :
    Module.IsUnimodular ℤ L ↔ Int.vecGcd L = 1 := by
  rw [isUnimodular_int_pi_iff_exists_dotProduct_eq_one]
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun h1 ↦ ?_⟩
  · have hdvd : (Int.vecGcd L : ℤ) ∣ 1 := by
      rw [← hz]; exact Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_left (Int.vecGcd_dvd_apply L i) (z i)
    exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hdvd)
  · rcases exists_finset_sum_eq_gcd L Finset.univ with ⟨z, hz⟩
    exact ⟨z, by rw [dotProduct, hz, ← Int.vecGcd_def, h1, Nat.cast_one]⟩

end UnimodularIntPi

/-- An integer vector `L : ι → ℤ` over a finite index type `ι` is `ℤ`-unimodular if and only if it
is nonzero and not divisible by any integer `k > 1`. -/
theorem isUnimodular_int_pi_iff_indivisible {ι : Type*} [Finite ι] (L : ι → ℤ) :
    Module.IsUnimodular ℤ L ↔ L ≠ 0 ∧ ∀ (k : ℕ) (w : ι → ℤ), 1 < k → L ≠ k • w := by
  cases nonempty_fintype ι
  rw [isUnimodular_int_pi_iff_vecGcd_eq_one]
  refine ⟨fun h1 ↦ ⟨Int.vecGcd_pos_iff.mp (h1 ▸ Nat.zero_lt_one), fun k w hk hLw ↦ ?_⟩,
    fun ⟨hL0, hindiv⟩ ↦ ?_⟩
  · have hk1 : k = 1 := Nat.dvd_one.mp ⟨Int.vecGcd w, by rw [← h1, hLw, Int.vecGcd_smul_nat]⟩
    omega
  · have hpos : 0 < Int.vecGcd L := Int.vecGcd_pos_iff.mpr hL0
    by_contra hne
    exact hindiv (Int.vecGcd L) (Int.primVec L) (by omega)
      (by rw [← natCast_zsmul, Int.vecGcd_smul_primVec])

end Module

namespace Int

section PrimVecAndOrth

variable {ι : Type*} [Fintype ι]

/-- For every nonzero `v : ι → ℤ`, its primitive normalization `Int.primVec v` is `ℤ`-unimodular. -/
theorem isUnimodular_primVec_of_ne_zero {v : ι → ℤ} (hv : v ≠ 0) :
    Module.IsUnimodular ℤ (primVec v) := by
  rw [Module.isUnimodular_int_pi_iff_vecGcd_eq_one]
  have hmul : vecGcd v * vecGcd (primVec v) = vecGcd v * 1 := by
    calc vecGcd v * vecGcd (primVec v)
        = (vecGcd v : ℤ).natAbs * vecGcd (primVec v) := by simp
      _ = vecGcd ((vecGcd v : ℤ) • primVec v) := (vecGcd_smul_int _ _).symm
      _ = vecGcd v * 1 := by rw [vecGcd_smul_primVec, mul_one]
  exact Nat.eq_of_mul_eq_mul_left (vecGcd_pos_iff.mpr hv) hmul

/-- Uniqueness of primitive factorization: if `v = (k : ℤ) • u` with `0 < k` and `u` unimodular,
then `k = Int.vecGcd v` and `u = Int.primVec v`. -/
theorem eq_smul_primVec_unique {v u : ι → ℤ} {k : ℕ} (hk : 0 < k) (hu : Module.IsUnimodular ℤ u)
    (h : v = (k : ℤ) • u) : k = vecGcd v ∧ u = primVec v := by
  have hu1 : vecGcd u = 1 := (Module.isUnimodular_int_pi_iff_vecGcd_eq_one u).mp hu
  have hk_eq : k = vecGcd v := by rw [h, vecGcd_smul_int, Int.natAbs_natCast, hu1, mul_one]
  refine ⟨hk_eq, ?_⟩
  ext i
  refine mul_left_cancel₀ (Nat.cast_ne_zero.mpr hk.ne') ?_
  calc (k : ℤ) * u i = ((k : ℤ) • u) i := rfl
    _ = ((vecGcd v : ℤ) • primVec v) i := by rw [← h, vecGcd_smul_primVec]
    _ = (k : ℤ) * primVec v i := by rw [← hk_eq]; rfl

/-- The additive homomorphism `(ι → ℤ) →+ ℤ` given by dot product with `L : ι → ℤ`. -/
def dotProductAddHom (L : ι → ℤ) : (ι → ℤ) →+ ℤ where
  toFun z := L ⬝ᵥ z
  map_zero' := dotProduct_zero L
  map_add' u v := dotProduct_add L u v

/-- Underlying function of `Int.dotProductAddHom L`. -/
lemma coe_dotProductAddHom (L : ι → ℤ) : ⇑(dotProductAddHom L) = fun z ↦ L ⬝ᵥ z := rfl

@[simp, grind =] lemma dotProductAddHom_apply (L z : ι → ℤ) : dotProductAddHom L z = L ⬝ᵥ z := rfl

/-- The orthogonal sublattice `{z : ι → ℤ | L ⬝ᵥ z = 0}` as an additive subgroup of `ι → ℤ`. -/
def orthSubgroup (L : ι → ℤ) : AddSubgroup (ι → ℤ) where
  carrier := {z : ι → ℤ | L ⬝ᵥ z = 0}
  zero_mem' := dotProduct_zero L
  add_mem' {u v} hu hv := by change L ⬝ᵥ (u + v) = 0; rw [dotProduct_add, hu, hv, add_zero]
  neg_mem' {u} hu := by change L ⬝ᵥ (-u) = 0; rw [dotProduct_neg, hu, neg_zero]

/-- Definitional formula for the carrier of `Int.orthSubgroup L`. -/
lemma coe_orthSubgroup (L : ι → ℤ) :
    ((orthSubgroup L : AddSubgroup (ι → ℤ)) : Set (ι → ℤ)) = {z : ι → ℤ | L ⬝ᵥ z = 0} := rfl

@[simp, grind =] lemma mem_orthSubgroup_iff {L z : ι → ℤ} : z ∈ orthSubgroup L ↔ L ⬝ᵥ z = 0 :=
  Iff.rfl

/-- The kernel of `Int.dotProductAddHom L` equals `Int.orthSubgroup L`. -/
theorem ker_dotProductAddHom (L : ι → ℤ) : (dotProductAddHom L).ker = orthSubgroup L := by
  ext z; rfl

/-- If `L : ι → ℤ` is `ℤ`-unimodular, then `Int.dotProductAddHom L` is surjective. -/
theorem surjective_dotProductAddHom {L : ι → ℤ} (hL : Module.IsUnimodular ℤ L) :
    Function.Surjective (dotProductAddHom L) := by
  rcases (Module.isUnimodular_int_pi_iff_exists_dotProduct_eq_one L).mp hL with ⟨z₀, hz₀⟩
  exact fun m ↦ ⟨m • z₀, by rw [dotProductAddHom_apply, dotProduct_smul, hz₀, smul_eq_mul, mul_one]⟩

/-- For a `ℤ`-unimodular vector `L : ι → ℤ`, the quotient `(ι → ℤ) ⧸ Int.orthSubgroup L` is
additively isomorphic to `ℤ` via `z + orthSubgroup L ↦ L ⬝ᵥ z`. -/
noncomputable def quotOrthSubgroupEquivInt {L : ι → ℤ} (hL : Module.IsUnimodular ℤ L) :
    (ι → ℤ) ⧸ orthSubgroup L ≃+ ℤ :=
  (QuotientAddGroup.quotientAddEquivOfEq (ker_dotProductAddHom L).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (dotProductAddHom L)
      (surjective_dotProductAddHom hL))

@[simp] lemma quotOrthSubgroupEquivInt_mk {L : ι → ℤ} (hL : Module.IsUnimodular ℤ L) (z : ι → ℤ) :
    quotOrthSubgroupEquivInt hL (z : (ι → ℤ) ⧸ orthSubgroup L) = L ⬝ᵥ z := rfl

/-- Every additive homomorphism `φ : (ι → ℤ) →+ ℤ` vanishing on `Int.orthSubgroup L` (for
`ℤ`-unimodular `L`) factors uniquely as `z ↦ c * (L ⬝ᵥ z)`. -/
theorem exists_eq_mul_dotProduct_of_orthSubgroup_le_ker {L : ι → ℤ} (hL : Module.IsUnimodular ℤ L)
    {φ : (ι → ℤ) →+ ℤ} (hφ : orthSubgroup L ≤ φ.ker) :
    ∃! c : ℤ, ∀ z : ι → ℤ, φ z = c * (L ⬝ᵥ z) := by
  rcases (Module.isUnimodular_int_pi_iff_exists_dotProduct_eq_one L).mp hL with ⟨z₀, hz₀⟩
  refine ⟨φ z₀, fun z ↦ ?_, fun c hc ↦ by simpa [hz₀] using (hc z₀).symm⟩
  have hmem : z - (L ⬝ᵥ z) • z₀ ∈ orthSubgroup L := by
    rw [mem_orthSubgroup_iff, dotProduct_sub, dotProduct_smul, hz₀, smul_eq_mul, mul_one, sub_self]
  have hzero : φ (z - (L ⬝ᵥ z) • z₀) = 0 := hφ hmem
  rw [map_sub, map_zsmul, smul_eq_mul, sub_eq_zero] at hzero
  rw [hzero, mul_comm]

/-- For `ℤ`-unimodular `L` and `φ z = c * (L ⬝ᵥ z)`, `φ.range = AddSubgroup.zmultiples c`. -/
theorem range_eq_zmultiples_of_eq_mul_dotProduct {L : ι → ℤ} (hL : Module.IsUnimodular ℤ L)
    (c : ℤ) {φ : (ι → ℤ) →+ ℤ} (hφ : ∀ z : ι → ℤ, φ z = c * (L ⬝ᵥ z)) :
    φ.range = AddSubgroup.zmultiples c := by
  ext m
  simp only [AddMonoidHom.mem_range, AddSubgroup.mem_zmultiples_iff, smul_eq_mul]
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨L ⬝ᵥ z, by rw [← hz, hφ, mul_comm]⟩, fun ⟨k, hk⟩ ↦ ?_⟩
  rcases surjective_dotProductAddHom hL k with ⟨z, hz⟩
  exact ⟨z, by rw [hφ, dotProductAddHom_apply] at *; rw [hz, ← hk, mul_comm]⟩

/-- For `ℤ`-unimodular `L` and `φ z = c * (L ⬝ᵥ z)`, `ℤ ⧸ φ.range ≃+ ZMod c.natAbs`. -/
def quotRangeEquivZMod {L : ι → ℤ} (hL : Module.IsUnimodular ℤ L) (c : ℤ)
    {φ : (ι → ℤ) →+ ℤ} (hφ : ∀ z : ι → ℤ, φ z = c * (L ⬝ᵥ z)) :
    ℤ ⧸ φ.range ≃+ ZMod c.natAbs :=
  (QuotientAddGroup.quotientAddEquivOfEq
    (range_eq_zmultiples_of_eq_mul_dotProduct hL c hφ)).trans (Int.quotientZMultiplesEquivZMod c)

/-- For `ℤ`-unimodular `L` and `φ z = c * (L ⬝ᵥ z)`, `φ.range = AddSubgroup.zmultiples c` and
`Nat.card (ℤ ⧸ φ.range) = c.natAbs`. -/
theorem natCard_quot_range_mul_dotProduct {L : ι → ℤ} (hL : Module.IsUnimodular ℤ L) (c : ℤ)
    {φ : (ι → ℤ) →+ ℤ} (hφ : ∀ z : ι → ℤ, φ z = c * (L ⬝ᵥ z)) :
    φ.range = AddSubgroup.zmultiples c ∧ Nat.card (ℤ ⧸ φ.range) = c.natAbs :=
  ⟨range_eq_zmultiples_of_eq_mul_dotProduct hL c hφ, by
    rw [Nat.card_congr (quotRangeEquivZMod hL c hφ).toEquiv, Nat.card_zmod]⟩

/-- When `c ≠ 0`, `ℤ ⧸ φ.range` for `φ z = c * (L ⬝ᵥ z)` is finite (guarding `Nat.card`). -/
theorem finite_quot_range_mul_dotProduct {L : ι → ℤ} (hL : Module.IsUnimodular ℤ L) {c : ℤ}
    (hc : c ≠ 0) {φ : (ι → ℤ) →+ ℤ} (hφ : ∀ z : ι → ℤ, φ z = c * (L ⬝ᵥ z)) :
    Finite (ℤ ⧸ φ.range) := by
  have : NeZero c.natAbs := ⟨Int.natAbs_ne_zero.mpr hc⟩
  exact Finite.of_equiv (ZMod c.natAbs) (quotRangeEquivZMod hL c hφ).symm

/-- Positive witness in `ℤ³`: `![1, 0, 0]` is `ℤ`-unimodular. -/
theorem isUnimodular_fin3_e0 : Module.IsUnimodular ℤ (![1, 0, 0] : Fin 3 → ℤ) :=
  (Module.isUnimodular_int_pi_iff_exists_dotProduct_eq_one _).mpr ⟨![1, 0, 0], by decide⟩

/-- Negative witness in `ℤ³`: `![2, 0, 0]` is nonzero yet not `ℤ`-unimodular. -/
theorem not_isUnimodular_fin3_two_e0 : ¬ Module.IsUnimodular ℤ (![2, 0, 0] : Fin 3 → ℤ) := by
  rw [Module.isUnimodular_int_pi_iff_vecGcd_eq_one]; intro h
  have hdvd : (2 : ℕ) ∣ vecGcd (![2, 0, 0] : Fin 3 → ℤ) :=
    dvd_vecGcd_iff.mpr fun i ↦ by fin_cases i <;> decide
  rw [h] at hdvd; omega

/-- Positive witness for `Int.orthSubgroup`: `![0, 1, 0]` is orthogonal to `![1, 0, 0]`. -/
theorem mem_orthSubgroup_fin3_e0 :
    (![0, 1, 0] : Fin 3 → ℤ) ∈ orthSubgroup (![1, 0, 0] : Fin 3 → ℤ) := by
  rw [mem_orthSubgroup_iff]; decide

/-- Negative witness for `Int.orthSubgroup`: `![1, 0, 0]` is not orthogonal to `![1, 0, 0]`. -/
theorem notMem_orthSubgroup_fin3_e0 :
    (![1, 0, 0] : Fin 3 → ℤ) ∉ orthSubgroup (![1, 0, 0] : Fin 3 → ℤ) := by
  rw [mem_orthSubgroup_iff]; decide

end PrimVecAndOrth

/-! ### Section 2: Divergence of the inverse-cube sum over primitive lattice vectors in `ℤ³` -/

section PrimitiveInvCubeDivergence

private noncomputable def fin3InvCube (v : Fin 3 → ℤ) : ℝ :=
  ‖(WithLp.toLp 2 (fun i ↦ (v i : ℝ)) : EuclideanSpace ℝ (Fin 3))‖⁻¹ ^ 3

private lemma fin3InvCube_def (v : Fin 3 → ℤ) :
    fin3InvCube v = ‖(WithLp.toLp 2 (fun i ↦ (v i : ℝ)) : EuclideanSpace ℝ (Fin 3))‖⁻¹ ^ 3 := rfl

private lemma fin3InvCube_nonneg (v : Fin 3 → ℤ) : 0 ≤ fin3InvCube v := by
  rw [fin3InvCube_def]; positivity

private lemma fin3InvCube_smul_pnat (k : ℕ+) (u : Fin 3 → ℤ) :
    fin3InvCube ((k : ℤ) • u) = ((k : ℝ)⁻¹ ^ 3) * fin3InvCube u := by
  rw [fin3InvCube_def, fin3InvCube_def]
  have hvec : (WithLp.toLp 2 (fun i : Fin 3 ↦ (((k : ℤ) • u) i : ℝ)) : EuclideanSpace ℝ (Fin 3)) =
      (k : ℝ) • (WithLp.toLp 2 (fun i ↦ (u i : ℝ)) : EuclideanSpace ℝ (Fin 3)) := by
    ext i; simp [Pi.smul_apply]
  rw [hvec, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg k), mul_inv, mul_pow]

private def oddShellVec (m b c : ℕ) : Fin 3 → ℤ :=
  ![2 * (m : ℤ) + 1, 2 * (b : ℤ), 2 * (c : ℤ)]

private lemma odd_sum_oddShellVec (m b c : ℕ) : Odd (∑ i : Fin 3, oddShellVec m b c i) :=
  ⟨(m : ℤ) + b + c, by simp [oddShellVec, Fin.sum_univ_three]; ring⟩

private lemma oddShellVec_injective :
    Function.Injective (fun t :
        (Σ m : ℕ, Fin m × Fin m) ↦ oddShellVec t.1 t.2.1.val t.2.2.val) := by
  rintro ⟨m₁, ⟨b₁, _⟩, ⟨c₁, _⟩⟩ ⟨m₂, ⟨b₂, _⟩, ⟨c₂, _⟩⟩ h
  have h0 : 2 * (m₁ : ℤ) + 1 = 2 * (m₂ : ℤ) + 1 := congr_fun h 0
  have h1 : 2 * (b₁ : ℤ) = 2 * (b₂ : ℤ) := congr_fun h 1
  have h2 : 2 * (c₁ : ℤ) = 2 * (c₂ : ℤ) := congr_fun h 2
  have hm : m₁ = m₂ := by omega
  subst hm; simp [show b₁ = b₂ by omega, show c₁ = c₂ by omega]

private lemma fin3InvCube_oddShellVec_ge {m : ℕ} (b c : Fin m) :
    (1 / 125 : ℝ) * (m : ℝ)⁻¹ ^ 3 ≤ fin3InvCube (oddShellVec m b.val c.val) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos b).ne')
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Fin.pos b)
  have hb : (b.val : ℝ) ≤ m := by exact_mod_cast b.isLt.le
  have hc : (c.val : ℝ) ≤ m := by exact_mod_cast c.isLt.le
  set x : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 (fun i : Fin 3 ↦ (oddShellVec m b.val c.val i : ℝ))
  have hx_sq : ‖x‖ ^ 2 = (2 * (m : ℝ) + 1) ^ 2 + (2 * (b.val : ℝ)) ^ 2 + (2 * (c.val : ℝ)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [x, oddShellVec, Fin.sum_univ_three]
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr fun hx0 ↦ by
    have h0 : x 0 = 0 := congr_arg (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) hx0
    simp only [x, oddShellVec, Matrix.cons_val_zero] at h0; push_cast at h0; linarith
  have hx_le : ‖x‖ ≤ 5 * (m : ℝ) := by
    have hsq_le : ‖x‖ ^ 2 ≤ (5 * (m : ℝ)) ^ 2 := by rw [hx_sq]; nlinarith
    nlinarith [norm_nonneg x]
  have hpow_ge : ((5 * (m : ℝ))⁻¹) ^ 3 ≤ ‖x‖⁻¹ ^ 3 :=
    pow_le_pow_left₀ (by positivity) ((inv_le_inv₀ (by positivity) hx_pos).mpr hx_le) 3
  calc (1 / 125 : ℝ) * (m : ℝ)⁻¹ ^ 3 = ((5 * (m : ℝ))⁻¹) ^ 3 := by rw [mul_inv, mul_pow]; norm_num
    _ ≤ ‖x‖⁻¹ ^ 3 := hpow_ge
    _ = fin3InvCube (oddShellVec m b.val c.val) := rfl

private lemma not_summable_fin3InvCube_odd_sum :
    ¬ Summable (fun L : {L : Fin 3 → ℤ // Module.IsUnimodular ℤ L ∧ Odd (∑ i, L i)} ↦
      fin3InvCube L.val) := by
  intro hsum
  let Uodd := {L : Fin 3 → ℤ // Module.IsUnimodular ℤ L ∧ Odd (∑ i, L i)}
  have hk_sum : Summable (fun k : ℕ+ ↦ (k : ℝ)⁻¹ ^ 3) := by
    have hrpow : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (3 : ℝ))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by norm_num)
    have hnat : Summable (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 3) := hrpow.congr fun n ↦ by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]
    exact hnat.comp_injective PNat.coe_injective
  have hprod : Summable (fun p : ℕ+ × Uodd ↦ fin3InvCube ((p.1 : ℤ) • p.2.val)) := by
    have hmul : Summable (fun p : ℕ+ × Uodd ↦ ((p.1 : ℝ)⁻¹ ^ 3) * fin3InvCube p.2.val) := by
      refine (summable_prod_of_nonneg (fun p ↦ mul_nonneg (by positivity)
        (fin3InvCube_nonneg _))).mpr ⟨fun k ↦ hsum.mul_left ((k : ℝ)⁻¹ ^ 3), ?_⟩
      have hts : (fun k : ℕ+ ↦ ∑' u : Uodd, ((k : ℝ)⁻¹ ^ 3) * fin3InvCube u.val) =
          fun k : ℕ+ ↦ ((k : ℝ)⁻¹ ^ 3) * ∑' u : Uodd, fin3InvCube u.val :=
        funext fun _ ↦ tsum_mul_left
      rw [hts]; exact hk_sum.mul_right (∑' u : Uodd, fin3InvCube u.val)
    exact hmul.congr fun p ↦ (fin3InvCube_smul_pnat p.1 p.2.val).symm
  let Φ : ℕ+ × Uodd → (Fin 3 → ℤ) := fun p ↦ (p.1 : ℤ) • p.2.val
  have hmem_range : ∀ t : (Σ m : ℕ, Fin m × Fin m), ∃ p : ℕ+ × Uodd,
      Φ p = oddShellVec t.1 t.2.1.val t.2.2.val := fun t ↦ by
    set v := oddShellVec t.1 t.2.1.val t.2.2.val
    have hodd : Odd (∑ i : Fin 3, v i) := odd_sum_oddShellVec t.1 t.2.1.val t.2.2.val
    have hv0 : v ≠ 0 := by rintro hv; rw [hv] at hodd; simp at hodd
    have hodd_prim : Odd (∑ i : Fin 3, primVec v i) := by
      have hsum_eq : ∑ i : Fin 3, v i = (vecGcd v : ℤ) * ∑ i : Fin 3, primVec v i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          simpa [Pi.smul_apply] using (congr_fun (vecGcd_smul_primVec v) i).symm
      rw [hsum_eq] at hodd; exact (Int.odd_mul.mp hodd).2
    exact ⟨(⟨vecGcd v, vecGcd_pos_iff.mpr hv0⟩,
      ⟨primVec v, isUnimodular_primVec_of_ne_zero hv0, hodd_prim⟩), vecGcd_smul_primVec v⟩
  choose ψ hψ using hmem_range
  have hψ_inj : Function.Injective ψ := fun t₁ t₂ h ↦
    oddShellVec_injective (by dsimp only; rw [← hψ t₁, ← hψ t₂, h])
  have hsigma : Summable (fun t : (Σ m : ℕ, Fin m × Fin m) ↦
      fin3InvCube (oddShellVec t.1 t.2.1.val t.2.2.val)) :=
    (hprod.comp_injective hψ_inj).congr fun t ↦ by
      dsimp only [Function.comp_apply, Φ] at hψ ⊢; rw [hψ t]
  have hfib : Summable (fun m : ℕ ↦
      ∑ p : Fin m × Fin m, fin3InvCube (oddShellVec m p.1.val p.2.val)) :=
    (((summable_sigma_of_nonneg fun t ↦ fin3InvCube_nonneg _).mp hsigma).2).congr
      fun m ↦ tsum_fintype _
  have hharm_scaled : Summable (fun m : ℕ ↦ (1 / 125 : ℝ) * (m : ℝ)⁻¹) := by
    refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_) hfib
    rcases m with _ | m
    · simp
    · have hcard : (Fintype.card (Fin (m + 1) × Fin (m + 1)) : ℝ) = ((m + 1 : ℕ) : ℝ) ^ 2 := by
        simp [sq]
      calc (1 / 125 : ℝ) * ((m + 1 : ℕ) : ℝ)⁻¹
          = ((m + 1 : ℕ) : ℝ) ^ 2 * ((1 / 125 : ℝ) * ((m + 1 : ℕ) : ℝ)⁻¹ ^ 3) := by
              have hmne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
              field_simp [hmne]
        _ = ∑ _p : Fin (m + 1) × Fin (m + 1), (1 / 125 : ℝ) * ((m + 1 : ℕ) : ℝ)⁻¹ ^ 3 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
        _ ≤ ∑ p : Fin (m + 1) × Fin (m + 1), fin3InvCube (oddShellVec (m + 1) p.1.val p.2.val) :=
              Finset.sum_le_sum fun p _ ↦ fin3InvCube_oddShellVec_ge p.1 p.2
  exact Real.not_summable_natCast_inv (by simpa [mul_assoc] using hharm_scaled.mul_left (125 : ℝ))

private lemma not_summable_comp_subtype {α : Type*} {p q : α → Prop} (hpq : ∀ x, p x → q x)
    (f : α → ℝ) (hf : ¬ Summable (fun x : {x // p x} ↦ f x.val)) :
    ¬ Summable (fun x : {x // q x} ↦ f x.val) := fun hq ↦
  hf (hq.comp_injective (i := fun x : {x // p x} ↦ (⟨x.val, hpq x.val x.property⟩ : {x // q x}))
    fun _ _ h ↦ Subtype.ext (congr_arg (Subtype.val : {x // q x} → α) h))

/-- The inverse-cube series `∑ ‖L‖⁻³` diverges over primitive integer vectors `L ∈ ℤ³` whose
coordinate sum is odd. -/
theorem not_summable_norm_inv_cube_isUnimodular_odd_sum_fin3 :
    ¬ Summable (fun L : {L : Fin 3 → ℤ // Module.IsUnimodular ℤ L ∧ Odd (∑ i, L i)} ↦
      ‖(WithLp.toLp 2 (fun i ↦ (L.val i : ℝ)) : EuclideanSpace ℝ (Fin 3))‖⁻¹ ^ 3) := by
  simpa only [← fin3InvCube_def] using not_summable_fin3InvCube_odd_sum

/-- The inverse-cube series `∑ ‖L‖⁻³` diverges over all primitive integer vectors `L ∈ ℤ³`. -/
theorem not_summable_norm_inv_cube_isUnimodular_fin3 :
    ¬ Summable (fun L : {L : Fin 3 → ℤ // Module.IsUnimodular ℤ L} ↦
      ‖(WithLp.toLp 2 (fun i ↦ (L.val i : ℝ)) : EuclideanSpace ℝ (Fin 3))‖⁻¹ ^ 3) := by
  simpa only [← fin3InvCube_def] using
    not_summable_comp_subtype (p := fun L : Fin 3 → ℤ ↦ Module.IsUnimodular ℤ L ∧ Odd (∑ i, L i))
      (q := fun L : Fin 3 → ℤ ↦ Module.IsUnimodular ℤ L) (fun _ h ↦ h.1) fin3InvCube
      not_summable_fin3InvCube_odd_sum

end PrimitiveInvCubeDivergence

end Int

/-! ### Section 3: Antiperiodic level-set translation, lattice parity, and derivatives -/

namespace Function

section AntiperiodicAlgebraAndLevelSets

/-- Negating a `v`-antiperiodic function yields a `v`-antiperiodic function. -/
theorem Antiperiodic.neg_fun {α β : Type*} [Add α] [Neg β] {f : α → β} {v : α}
    (hf : f.Antiperiodic v) : (-f).Antiperiodic v := fun x ↦ by simp only [Pi.neg_apply, hf x]

/-- The pointwise sum of two `v`-antiperiodic functions is `v`-antiperiodic. -/
theorem Antiperiodic.add_fun {α β : Type*} [Add α] [SubtractionCommMonoid β] {f g : α → β} {v : α}
    (hf : f.Antiperiodic v) (hg : g.Antiperiodic v) : (f + g).Antiperiodic v := fun x ↦ by
  simp only [Pi.add_apply, hf x, hg x, neg_add]

/-- The pointwise difference of two `v`-antiperiodic functions is `v`-antiperiodic. -/
theorem Antiperiodic.sub_fun {α β : Type*} [Add α] [AddCommGroup β] {f g : α → β} {v : α}
    (hf : f.Antiperiodic v) (hg : g.Antiperiodic v) : (f - g).Antiperiodic v := fun x ↦ by
  simp only [Pi.sub_apply, hf x, hg x]; abel

/-- Translating the `r`-level set of a `v`-antiperiodic function by `+ v` yields the `(-r)`-level
set. -/
theorem Antiperiodic.levelSet_neg_eq_translate {α β : Type*} [AddGroup α] [InvolutiveNeg β]
    {f : α → β} {v : α} (hf : f.Antiperiodic v) (r : β) :
    {x : α | f x = -r} = (· + v) '' {x : α | f x = r} := by
  ext y
  refine ⟨fun hy ↦ ⟨y - v, ?_, sub_add_cancel y v⟩, fun ⟨x, hx, hxy⟩ ↦ ?_⟩
  · rw [Set.mem_ofPred_eq, hf.sub_eq y, hy, neg_neg]
  · rw [← hxy, Set.mem_ofPred_eq, hf x, hx]

/-- Translating `{x | f x < -r}` by `+ v` yields `{x | r < f x}` for a `v`-antiperiodic function
valued in an ordered additive group. -/
theorem Antiperiodic.sublevel_gt_eq_translate_of_level {α β : Type*} [AddGroup α] [AddCommGroup β]
    [PartialOrder β] [IsOrderedAddMonoid β] {f : α → β} {v : α} (hf : f.Antiperiodic v) (r : β) :
    {x : α | r < f x} = (· + v) '' {x : α | f x < -r} := by
  ext y
  refine ⟨fun hy ↦ ⟨y - v, ?_, sub_add_cancel y v⟩, fun ⟨x, hx, hxy⟩ ↦ ?_⟩
  · rw [Set.mem_ofPred_eq, hf.sub_eq y]; exact neg_lt_neg hy
  · rw [← hxy, Set.mem_ofPred_eq, hf x]; exact lt_neg.mp hx

/-- Translating `{x | f x < 0}` by `+ v` yields `{x | 0 < f x}` for a `v`-antiperiodic function
valued in an ordered additive group. -/
theorem Antiperiodic.sublevel_gt_eq_translate {α β : Type*} [AddGroup α] [AddCommGroup β]
    [PartialOrder β] [IsOrderedAddMonoid β] {f : α → β} {v : α} (hf : f.Antiperiodic v) :
    {x : α | 0 < f x} = (· + v) '' {x : α | f x < 0} := by
  simpa only [neg_zero] using hf.sublevel_gt_eq_translate_of_level 0

/-- An antiperiod `v` cannot belong to a periodicity lattice `Λ` whenever `f x ≠ -f x` at some
point `x`. -/
theorem Antiperiodic.not_mem_of_isLatticePeriodic {E β S : Type*} [Add E] [Neg β] [SetLike S E]
    {Λ : S} {f : E → β} {v : E} (hf : f.Antiperiodic v) (hΛ : ZLattice.IsLatticePeriodic Λ f)
    (hne : ∃ x : E, f x ≠ -f x) : v ∉ Λ := by
  rcases hne with ⟨x, hx⟩; exact fun hv ↦ hx ((hΛ x v hv).symm.trans (hf x))

/-- Lattice parity dichotomy for a covector `L : ι → ℤ`: if `f : (ι → ℝ) → β` is periodic along
`Int.orthSubgroup L` and antiperiodic along some `z₀` with `L ⬝ᵥ z₀ = 1`, then `f` is periodic
along every integer shift `z` with `Even (L ⬝ᵥ z)` and antiperiodic along every `z` with
`Odd (L ⬝ᵥ z)`. -/
theorem Antiperiodic.periodic_or_antiperiodic_of_orthSubgroup {ι β : Type*} [Fintype ι]
    [InvolutiveNeg β] {L z₀ : ι → ℤ} (hz₀ : L ⬝ᵥ z₀ = 1) {f : (ι → ℝ) → β}
    (horth : ∀ z ∈ Int.orthSubgroup L, f.Periodic fun i ↦ (z i : ℝ))
    (hanti : f.Antiperiodic fun i ↦ (z₀ i : ℝ)) (z : ι → ℤ) :
    (Even (L ⬝ᵥ z) → f.Periodic fun i ↦ (z i : ℝ)) ∧
    (Odd (L ⬝ᵥ z) → f.Antiperiodic fun i ↦ (z i : ℝ)) := by
  set w : ι → ℤ := z - (L ⬝ᵥ z) • z₀
  have hw_per : f.Periodic fun i ↦ (w i : ℝ) := horth w (by
    rw [Int.mem_orthSubgroup_iff, dotProduct_sub, dotProduct_smul, hz₀, smul_eq_mul, mul_one,
      sub_self])
  have hz_split : (fun i : ι ↦ (z i : ℝ)) =
      (fun i ↦ (w i : ℝ)) + (L ⬝ᵥ z) • (fun i ↦ (z₀ i : ℝ)) := by
    ext i; simp [w, Pi.add_apply, zsmul_eq_mul]
  rw [hz_split]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · rw [show L ⬝ᵥ z = 2 * k by omega]; exact hw_per.add_period (hanti.even_zsmul_periodic k)
  · rw [hk]; exact hw_per.add_antiperiod (hanti.odd_zsmul_antiperiodic k)

/-- Positive non-vacuity witness: `Real.sin` is `π`-antiperiodic on `ℝ`. -/
theorem exists_antiperiodic_real : ∃ f : ℝ → ℝ, f.Antiperiodic Real.pi :=
  ⟨Real.sin, Real.sin_antiperiodic⟩

/-- Negative witness: a constant function `fun _ ↦ c` with `c ≠ -c` is never antiperiodic. -/
theorem not_antiperiodic_const {α β : Type*} [Add α] [Nonempty α] [Neg β] {c : β} (hc : c ≠ -c)
    (v : α) : ¬ Antiperiodic (fun _ : α ↦ c) v := by
  intro h; rcases ‹Nonempty α› with ⟨x₀⟩; exact hc (h x₀)

end AntiperiodicAlgebraAndLevelSets

section DerivativeEquivariance

/-- Translation invariance of the Fréchet derivative of a `v`-periodic function. -/
theorem Periodic.fderiv_add {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} {v : E} (hf : f.Periodic v) (x : E) :
    fderiv 𝕜 f (x + v) = fderiv 𝕜 f x := by
  rw [← fderiv_comp_add_right v, hf.funext]

/-- Translation invariance of the gradient of a `v`-periodic function on a Hilbert space. -/
theorem Periodic.gradient_add {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] {f : E → 𝕜} {v : E} (hf : f.Periodic v) (x : E) :
    gradient f (x + v) = gradient f x := by
  simp only [gradient, hf.fderiv_add x]

/-- Sign reversal of the Fréchet derivative of a `v`-antiperiodic function. -/
theorem Antiperiodic.fderiv_add {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} {v : E} (hf : f.Antiperiodic v) (x : E) :
    fderiv 𝕜 f (x + v) = -fderiv 𝕜 f x := by
  rw [← fderiv_comp_add_right v, hf.funext, fderiv_neg]

/-- Sign reversal of the gradient of a `v`-antiperiodic function on a Hilbert space. -/
theorem Antiperiodic.gradient_add {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] {f : E → 𝕜} {v : E} (hf : f.Antiperiodic v) (x : E) :
    gradient f (x + v) = -gradient f x := by
  simp only [gradient, hf.fderiv_add x, map_neg]

end DerivativeEquivariance

/-! ### Section 4: Projected plane gradients and intrinsic outward/inward normal vectors -/

section PlaneGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Orthogonal projection of `gradient f x` onto the hyperplane orthogonal to `H` (exact
orthogonal projection when `‖H‖ = 1`). -/
noncomputable def planeGradient (H : E) (f : E → ℝ) (x : E) : E :=
  gradient f x - inner ℝ H (gradient f x) • H

/-- Definitional formula for `Function.planeGradient`. -/
lemma planeGradient_def (H : E) (f : E → ℝ) (x : E) :
    planeGradient H f x = gradient f x - inner ℝ H (gradient f x) • H := rfl

/-- When `‖H‖ = 1`, `planeGradient H f x` is orthogonal to `H` on the right. -/
theorem inner_planeGradient_eq_zero {H : E} (hH : ‖H‖ = 1) (f : E → ℝ) (x : E) :
    inner ℝ H (planeGradient H f x) = 0 := by
  rw [planeGradient_def, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hH]; ring

/-- When `‖H‖ = 1`, `planeGradient H f x` is orthogonal to `H` on the left. -/
theorem planeGradient_inner_eq_zero {H : E} (hH : ‖H‖ = 1) (f : E → ℝ) (x : E) :
    inner ℝ (planeGradient H f x) H = 0 := by
  rw [real_inner_comm, inner_planeGradient_eq_zero hH]

/-- When `‖H‖ = 1`, `⟪gradient f x, planeGradient H f x⟫ = ‖planeGradient H f x‖ ^ 2`. -/
theorem inner_gradient_planeGradient {H : E} (hH : ‖H‖ = 1) (f : E → ℝ) (x : E) :
    inner ℝ (gradient f x) (planeGradient H f x) = ‖planeGradient H f x‖ ^ 2 := by
  have hdecomp : gradient f x = planeGradient H f x + inner ℝ H (gradient f x) • H := by
    rw [planeGradient_def, sub_add_cancel]
  conv_lhs => rw [hdecomp]
  rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq,
    inner_planeGradient_eq_zero hH, mul_zero, add_zero]

/-- When `‖H‖ = 1`, `planeGradient H f x = 0` iff `gradient f x` is a scalar multiple of `H`. -/
theorem planeGradient_eq_zero_iff {H : E} (hH : ‖H‖ = 1) {f : E → ℝ} {x : E} :
    planeGradient H f x = 0 ↔ ∃ c : ℝ, gradient f x = c • H := by
  refine ⟨fun h0 ↦ ⟨inner ℝ H (gradient f x), ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  · rw [planeGradient_def, sub_eq_zero] at h0; exact h0
  · rw [planeGradient_def, hc, inner_smul_right, real_inner_self_eq_norm_sq, hH, one_pow, mul_one,
      sub_self]

/-- Translation invariance of `planeGradient H f` for a `v`-periodic function. -/
theorem Periodic.planeGradient_add (H : E) {f : E → ℝ} {v : E} (hf : f.Periodic v) (x : E) :
    planeGradient H f (x + v) = planeGradient H f x := by
  simp only [planeGradient_def, hf.gradient_add x]

/-- Sign reversal of `planeGradient H f` for a `v`-antiperiodic function. -/
theorem Antiperiodic.planeGradient_add (H : E) {f : E → ℝ} {v : E} (hf : f.Antiperiodic v) (x : E) :
    planeGradient H f (x + v) = -planeGradient H f x := by
  rw [planeGradient_def, planeGradient_def, hf.gradient_add x, inner_neg_right, neg_smul,
    sub_neg_eq_add, neg_sub, sub_eq_add_neg, add_comm]

/-- Directional derivative along `t ↦ x + t • u` at `t = 0` for a differentiable function on a
real Hilbert space. -/
theorem hasDerivAt_comp_add_smul_of_differentiableAt {f : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (u : E) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • u)) (inner ℝ (gradient f x) u) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • u) u 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add x
  have hf_at : HasFDerivAt f (InnerProductSpace.toDual ℝ E (gradient f x)) (x + (0 : ℝ) • u) := by
    simpa only [zero_smul, add_zero] using hf.hasGradientAt.hasFDerivAt
  simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
    hf_at.comp_hasDerivAt 0 hline

/-- When `‖H‖ = 1` and `f` is differentiable at `x`, the directional derivative of `f` along
`planeGradient H f x` at `t = 0` equals `‖planeGradient H f x‖ ^ 2`. -/
theorem hasDerivAt_comp_add_smul_planeGradient {H : E} (hH : ‖H‖ = 1) {f : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • planeGradient H f x)) (‖planeGradient H f x‖ ^ 2) 0 := by
  rw [← inner_gradient_planeGradient hH f x]
  exact hasDerivAt_comp_add_smul_of_differentiableAt hf (planeGradient H f x)

/-- Positive witness: on `EuclideanSpace ℝ (Fin 2)`, projecting the gradient of `x ↦ ⟪e₁, x⟫` onto
the hyperplane orthogonal to `e₀` yields `e₁ ≠ 0`. -/
theorem exists_planeGradient_ne_zero :
    ∃ (H : EuclideanSpace ℝ (Fin 2)) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (x : EuclideanSpace ℝ (Fin 2)), ‖H‖ = 1 ∧ planeGradient H f x ≠ 0 := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let L1 := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e1
  have hgrad : gradient ⇑L1 0 = e1 := by
    simpa [L1] using (L1.hasFDerivAt (x := 0)).hasGradientAt.gradient
  refine ⟨e0, ⇑L1, 0, by simp [e0], ?_⟩
  rw [planeGradient_def, hgrad, show inner ℝ e0 e1 = 0 by simp [e0, e1,
    EuclideanSpace.inner_single_left], zero_smul, sub_zero]
  intro h0; have h1 := congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) h0; simp [e1] at h1

/-- Zero-projection witness: on `EuclideanSpace ℝ (Fin 2)`, the gradient of `x ↦ ⟪e₀, x⟫` is
parallel to `e₀`, so its projected plane gradient vanishes. -/
theorem exists_planeGradient_eq_zero :
    ∃ (H : EuclideanSpace ℝ (Fin 2)) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (x : EuclideanSpace ℝ (Fin 2)), ‖H‖ = 1 ∧ gradient f x ≠ 0 ∧ planeGradient H f x = 0 := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let L0 := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e0
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have hgrad : gradient ⇑L0 0 = e0 := by
    simpa [L0] using (L0.hasFDerivAt (x := 0)).hasGradientAt.gradient
  refine ⟨e0, ⇑L0, 0, he0, ?_, (planeGradient_eq_zero_iff he0).mpr ⟨1, by simpa using hgrad⟩⟩
  rw [hgrad]; intro h0
  have h1 := congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) h0; simp [e0] at h1

end PlaneGradient

end Function

namespace Set

open Filter
open scoped Topology

section OutwardInwardNormal

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A vector `u` is an intrinsic *outward normal* to `R ⊆ E` at `x` if for all sufficiently small
`t > 0`, stepping backwards `x - t • u` enters `R` while stepping forwards `x + t • u` exits `R`. -/
def IsOutwardNormalAt (R : Set E) (x u : E) : Prop :=
  ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), x - t • u ∈ R ∧ x + t • u ∉ R

/-- A vector `u` is an intrinsic *inward normal* to `R ⊆ E` at `x` if `-u` is an outward normal to
`R` at `x`. -/
def IsInwardNormalAt (R : Set E) (x u : E) : Prop := IsOutwardNormalAt R x (-u)

/-- Definitional formula for `Set.IsOutwardNormalAt`. -/
lemma isOutwardNormalAt_def (R : Set E) (x u : E) :
    IsOutwardNormalAt R x u =
      (∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), x - t • u ∈ R ∧ x + t • u ∉ R) := rfl

/-- Definitional formula for `Set.IsInwardNormalAt`. -/
lemma isInwardNormalAt_def (R : Set E) (x u : E) :
    IsInwardNormalAt R x u = IsOutwardNormalAt R x (-u) := rfl

/-- Direct ray characterization of `Set.IsInwardNormalAt`. -/
lemma isInwardNormalAt_iff (R : Set E) (x u : E) :
    IsInwardNormalAt R x u ↔
      ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), x + t • u ∈ R ∧ x - t • u ∉ R := by
  simp only [isInwardNormalAt_def, isOutwardNormalAt_def, smul_neg, sub_neg_eq_add,
    ← sub_eq_add_neg]

@[simp] lemma isOutwardNormalAt_neg_iff (R : Set E) (x u : E) :
    IsOutwardNormalAt R x (-u) ↔ IsInwardNormalAt R x u := Iff.rfl

@[simp] lemma isInwardNormalAt_neg_iff (R : Set E) (x u : E) :
    IsInwardNormalAt R x (-u) ↔ IsOutwardNormalAt R x u := by simp [isInwardNormalAt_def]

/-- No vector `u` can be simultaneously an outward normal and an inward normal to `R` at `x`. -/
theorem not_isOutwardNormalAt_and_isInwardNormalAt (R : Set E) (x u : E) :
    ¬ (IsOutwardNormalAt R x u ∧ IsInwardNormalAt R x u) := by
  rintro ⟨hout, hin⟩
  rw [isOutwardNormalAt_def] at hout; rw [isInwardNormalAt_iff] at hin
  have hfalse : ∀ᶠ _t in nhdsWithin (0 : ℝ) (Set.Ioi 0), False := by
    filter_upwards [hout, hin] with t ht1 ht2; exact ht1.2 ht2.1
  rcases hfalse.exists with ⟨_, h⟩; exact h

/-- Translation invariance of `Set.IsOutwardNormalAt`. -/
theorem isOutwardNormalAt_translate_iff (R : Set E) (x u v : E) :
    IsOutwardNormalAt ((· + v) '' R) (x + v) u ↔ IsOutwardNormalAt R x u := by
  simp only [isOutwardNormalAt_def]
  have hmem : ∀ y : E, y + v ∈ (· + v) '' R ↔ y ∈ R := fun y ↦
    ⟨fun ⟨w, hw, hwy⟩ ↦ by rwa [add_right_cancel hwy] at hw, fun hy ↦ ⟨y, hy, rfl⟩⟩
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun t ↦ ?_)
  have hsub : x + v - t • u = (x - t • u) + v := by abel
  have hadd : x + v + t • u = (x + t • u) + v := by abel
  rw [hsub, hadd, hmem, hmem]

/-- Translation invariance of `Set.IsInwardNormalAt`. -/
theorem isInwardNormalAt_translate_iff (R : Set E) (x u v : E) :
    IsInwardNormalAt ((· + v) '' R) (x + v) u ↔ IsInwardNormalAt R x u :=
  isOutwardNormalAt_translate_iff R x (-u) v

/-- If `f x = r` and `t ↦ f (x + t • u)` has strictly positive derivative at `0`, then `u` is an
outward normal to the strict sublevel set `{y | f y < r}` at `x`. -/
theorem isOutwardNormalAt_sublevel_of_hasDerivAt_pos {f : E → ℝ} {x u : E} {r d : ℝ}
    (hfx : f x = r) (hd : 0 < d) (hderiv : HasDerivAt (fun t : ℝ ↦ f (x + t • u)) d 0) :
    IsOutwardNormalAt {y : E | f y < r} x u := by
  have hpos_ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < t⁻¹ * (f (x + t • u) - r) := by
    filter_upwards [(hasDerivAt_iff_tendsto_slope_zero.mp hderiv).eventually (Ioi_mem_nhds hd)]
      with t ht
    simpa only [zero_add, zero_smul, add_zero, hfx, smul_eq_mul] using ht
  have hpos_right : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ * (f (x + t • u) - r) :=
    nhdsWithin_mono (0 : ℝ) (fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht)) hpos_ev
  have hneg_tendsto : Tendsto (fun t : ℝ ↦ -t) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa only [neg_zero] using
        (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_pos : (0 : ℝ) < t := ht
      exact neg_ne_zero.mpr ht_pos.ne'
  rw [isOutwardNormalAt_def]
  filter_upwards [self_mem_nhdsWithin, hpos_right, hneg_tendsto.eventually hpos_ev]
    with t ht htr htl
  have ht_pos : 0 < t := ht
  refine ⟨?_, ?_⟩
  · rw [sub_eq_add_neg, ← neg_smul]
    have hinv_neg : (-t)⁻¹ < 0 := inv_lt_zero.mpr (neg_lt_zero.mpr ht_pos)
    have hdiff_neg : f (x + (-t) • u) - r < 0 := by
      by_contra! hge; exact not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hinv_neg.le hge) htl
    linarith
  · have hinv_pos : 0 < t⁻¹ := inv_pos.mpr ht_pos
    have hdiff_pos : 0 < f (x + t • u) - r := by
      by_contra! hle; exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hinv_pos.le hle) htr
    linarith

/-- If `f x = r` and `t ↦ f (x + t • u)` has strictly positive derivative at `0`, then `u` is an
inward normal to the strict superlevel set `{y | r < f y}` at `x`. -/
theorem isInwardNormalAt_superlevel_of_hasDerivAt_pos {f : E → ℝ} {x u : E} {r d : ℝ}
    (hfx : f x = r) (hd : 0 < d) (hderiv : HasDerivAt (fun t : ℝ ↦ f (x + t • u)) d 0) :
    IsInwardNormalAt {y : E | r < f y} x u := by
  have hderiv' : HasDerivAt (fun t : ℝ ↦ f (x + t • u)) d (-0) := by
    simpa only [neg_zero] using hderiv
  have hneg_deriv : HasDerivAt (fun t : ℝ ↦ (-f) (x + t • (-u))) d 0 := by
    refine (hderiv'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).neg.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by simp [smul_neg, neg_smul]) |>.congr_deriv (by ring)
  simpa only [isInwardNormalAt_def, Pi.neg_apply, neg_lt_neg_iff] using
    isOutwardNormalAt_sublevel_of_hasDerivAt_pos (f := -f) (u := -u) (r := -r)
      (by simp [hfx]) hd hneg_deriv

/-- On a real Hilbert space, if `‖H‖ = 1`, `f x = r`, `f` is differentiable at `x`, and
`Function.planeGradient H f x ≠ 0`, then `Function.planeGradient H f x` is an outward normal to
`{y | f y < r}` at `x`. -/
theorem isOutwardNormalAt_sublevel_planeGradient {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {H : F} (hH : ‖H‖ = 1) {f : F → ℝ} {x : F} {r : ℝ}
    (hfx : f x = r) (hf : DifferentiableAt ℝ f x) (hp : Function.planeGradient H f x ≠ 0) :
    IsOutwardNormalAt {y : F | f y < r} x (Function.planeGradient H f x) :=
  isOutwardNormalAt_sublevel_of_hasDerivAt_pos hfx (sq_pos_of_pos (norm_pos_iff.mpr hp))
    (Function.hasDerivAt_comp_add_smul_planeGradient hH hf)

/-- On a real Hilbert space, if `‖H‖ = 1`, `f x = r`, `f` is differentiable at `x`, and
`Function.planeGradient H f x ≠ 0`, then `Function.planeGradient H f x` is an inward normal to
`{y | r < f y}` at `x`. -/
theorem isInwardNormalAt_superlevel_planeGradient {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {H : F} (hH : ‖H‖ = 1) {f : F → ℝ} {x : F} {r : ℝ}
    (hfx : f x = r) (hf : DifferentiableAt ℝ f x) (hp : Function.planeGradient H f x ≠ 0) :
    IsInwardNormalAt {y : F | r < f y} x (Function.planeGradient H f x) :=
  isInwardNormalAt_superlevel_of_hasDerivAt_pos hfx (sq_pos_of_pos (norm_pos_iff.mpr hp))
    (Function.hasDerivAt_comp_add_smul_planeGradient hH hf)

/-- Positive outward-normal witness: `1` is an outward normal to `{x : ℝ | x < 0}` at `0`. -/
theorem isOutwardNormalAt_Iio_zero_one : IsOutwardNormalAt {x : ℝ | x < 0} (0 : ℝ) 1 := by
  rw [isOutwardNormalAt_def]
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht_pos : 0 < t := ht
  simp only [smul_eq_mul, mul_one, zero_sub, zero_add]
  exact ⟨neg_lt_zero.mpr ht_pos, not_lt_of_ge ht_pos.le⟩

/-- Negative inward-normal witness: `1` is not an inward normal to `{x : ℝ | x < 0}` at `0`. -/
theorem not_isInwardNormalAt_Iio_zero_one : ¬ IsInwardNormalAt {x : ℝ | x < 0} (0 : ℝ) 1 :=
  fun hin ↦ not_isOutwardNormalAt_and_isInwardNormalAt _ _ _ ⟨isOutwardNormalAt_Iio_zero_one, hin⟩

/-- Positive inward-normal witness: `1` is an inward normal to `{x : ℝ | 0 < x}` at `0`. -/
theorem isInwardNormalAt_Ioi_zero_one : IsInwardNormalAt {x : ℝ | 0 < x} (0 : ℝ) 1 := by
  rw [isInwardNormalAt_iff]
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht_pos : 0 < t := ht
  simp only [smul_eq_mul, mul_one, zero_sub, zero_add]
  exact ⟨ht_pos, not_lt_of_ge (neg_nonpos.mpr ht_pos.le)⟩

/-- Negative outward-normal witness: `1` is not an outward normal to `{x : ℝ | 0 < x}` at `0`. -/
theorem not_isOutwardNormalAt_Ioi_zero_one : ¬ IsOutwardNormalAt {x : ℝ | 0 < x} (0 : ℝ) 1 :=
  fun hout ↦ not_isOutwardNormalAt_and_isInwardNormalAt _ _ _ ⟨hout, isInwardNormalAt_Ioi_zero_one⟩

end OutwardInwardNormal

end Set
