module

public import PaperLib.Geometry.Convex.IntegerPointTransform.Tiling
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.RingTheory.MvPowerSeries.Inverse

/-!
# Weighted Integer-Point Transforms and Rational Generating Functions

This module develops the graded multivariate formal power series theory of integer-point transforms
for subsets of $\mathbb{Z}^d$ and rational half-open simplicial cones, culminating in the weighted
Beck–Sanyal rational generating-function identity (Beck–Sanyal Theorem 4.8.1), parity-filtered
generating functions, unweighted standard integer-point transforms, invertibility of cyclotomic-type
denominators $1 - c z^e$ in `MvPowerSeries`, and the univariate bridge
`MvPowerSeries (Fin 1) R ≃+* PowerSeries R`.

- **Exponent conversion (`toExp`)**: equivalence `Fin r → ℕ` to `Fin r →₀ ℕ` preserving `0`, `+`,
  and `ℕ`-scalar multiplication.
- **Weighted integer-point series (`weightedIntPointSeries`)** and finite degree fibers
  (`HasFiniteDegFibers`): for any subset $S \subseteq \mathbb{Z}^d$, grading
  $\mathrm{deg} : \mathbb{Z}^d \to \mathbb{N}^r$, and weight $\mathrm{wt} : \mathbb{Z}^d \to R$
  into a commutative ring $R$, the coefficient of $z^e$ is the finite sum of $\mathrm{wt}(m)$ over
  $\{m \in S \mid \mathrm{deg}(m) = e\}$. Set-algebra identities (empty, disjoint union,
  inclusion-exclusion, set difference, finite disjoint union, and coefficient ring homomorphisms)
  hold under `HasFiniteDegFibers`.
- **Beck–Sanyal Theorem 4.8.1 (`prod_one_sub_mul_weightedIntPointSeries_tiledSet`)**: for any
  subset $P \subseteq \Pi(C) \cap \mathbb{Z}^d$ of the fundamental parallelepiped lattice points
  with nonzero step degrees `stepDeg j ≠ 0`, additive grading, and multiplicative weights along ray
  shifts,
  \[
    \Bigl(\prod_{j=1}^k \bigl(1 - w_j z^{d_j}\bigr)\Bigr)\,
    \Phi_{C.\mathrm{tiledSet}(P)}(z)
    = \sum_{p \in P} \mathrm{wt}(p)\, z^{\mathrm{deg}(p)}.
  \]
  Specialized to the full cone (`prod_one_sub_mul_weightedIntPointSeries_cone`), even/odd parity
  slices (`prod_one_sub_mul_weightedIntPointSeries_even` / `_odd`), and the standard unweighted
  integer-point transform `intPointTransform` on `ℕ^d`-contained cones.
- **Unit & univariate bridge helpers**: `isUnit_one_sub_C_mul_monomial`, `isUnit_prod_one_sub`,
  and `mvPowerSeriesFinOneEquiv : MvPowerSeries (Fin 1) R ≃+* PowerSeries R`.

## Main declarations

- `Convex.toExp`, `Convex.HasFiniteDegFibers`, `Convex.weightedIntPointSeries`,
  `Convex.coeff_weightedIntPointSeries`, `Convex.weightedIntPointSeries_empty`,
  `Convex.weightedIntPointSeries_union_disjoint`, `Convex.weightedIntPointSeries_union_inter`,
  `Convex.weightedIntPointSeries_sdiff`, `Convex.weightedIntPointSeries_biUnion_finset_disjoint`,
  `Convex.weightedIntPointSeries_map_ringHom`.
- `Convex.HalfOpenSimplicialCone.hasFiniteDegFibers_tiledSet`,
  `Convex.HalfOpenSimplicialCone.hasFiniteDegFibers_latticePoints`,
  `Convex.HalfOpenSimplicialCone.prod_one_sub_mul_weightedIntPointSeries_tiledSet`,
  `Convex.HalfOpenSimplicialCone.prod_one_sub_mul_weightedIntPointSeries_cone`,
  `Convex.HalfOpenSimplicialCone.prod_one_sub_mul_weightedIntPointSeries_even`,
  `Convex.HalfOpenSimplicialCone.prod_one_sub_mul_weightedIntPointSeries_odd`.
- `Convex.intPointTransform`,
  `Convex.HalfOpenSimplicialCone.prod_one_sub_mul_intPointTransform_cone`.
- `Convex.isUnit_one_sub_C_mul_monomial`, `Convex.isUnit_prod_one_sub`,
  `Convex.mvPowerSeriesFinOneEquiv`.

## References

* Matthias Beck, Mitsuki Hanada, Max Hlavacek, John Lentfer, Andrés R. Vindas-Meléndez, et al.,
  *Polyhedral geometry of refined $q,t$-Catalan numbers*, arXiv:2407.21226 (2024) (source
  licensed under CC BY 4.0).
-/

public section

namespace Convex

/-! ### 1. Exponent tuples `Fin r → ℕ` and `Fin r →₀ ℕ` -/

/-- Canonical conversion from an exponent tuple `e : Fin r → ℕ` to a finitely supported exponent
`Fin r →₀ ℕ`. -/
@[expose]
noncomputable def toExp {r : ℕ} (e : Fin r → ℕ) : Fin r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm e

/-- Definitional unfolding of `toExp`. -/
theorem toExp_def {r : ℕ} (e : Fin r → ℕ) :
    toExp e = Finsupp.equivFunOnFinite.symm e := rfl

@[simp, grind =]
theorem toExp_apply {r : ℕ} (e : Fin r → ℕ) (i : Fin r) : toExp e i = e i := rfl

@[simp, grind =]
theorem toExp_zero {r : ℕ} : toExp (0 : Fin r → ℕ) = 0 := by ext i; rfl

@[simp, grind =]
theorem toExp_add {r : ℕ} (e₁ e₂ : Fin r → ℕ) :
    toExp (e₁ + e₂) = toExp e₁ + toExp e₂ := by ext i; rfl

@[grind =]
theorem toExp_smul {r : ℕ} (n : ℕ) (e : Fin r → ℕ) :
    toExp (n • e) = n • toExp e := by ext i; rfl

@[simp, grind =]
theorem toExp_sum {r : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin r → ℕ) :
    toExp (∑ j ∈ s, f j) = ∑ j ∈ s, toExp (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Injectivity of `toExp`. -/
theorem toExp_injective {r : ℕ} : Function.Injective (@toExp r) :=
  Finsupp.equivFunOnFinite.symm.injective

@[simp, grind =]
theorem toExp_inj {r : ℕ} {e₁ e₂ : Fin r → ℕ} : toExp e₁ = toExp e₂ ↔ e₁ = e₂ :=
  toExp_injective.eq_iff

@[simp, grind =]
theorem toExp_eq_zero_iff {r : ℕ} {e : Fin r → ℕ} : toExp e = 0 ↔ e = 0 := by
  rw [← toExp_zero, toExp_inj]

@[simp]
theorem toExp_coe {r : ℕ} (e : Fin r →₀ ℕ) : toExp (fun i ↦ e i) = e :=
  Finsupp.equivFunOnFinite.symm_apply_apply e

/-! ### 2. Weighted graded integer-point series and set algebra -/

section WeightedSeries

variable {d r : ℕ} {R : Type*} [CommRing R]

/-- Finiteness of every degree fiber `{m ∈ S | deg m = e}` of a grading
`deg : (Fin d → ℤ) → (Fin r → ℕ)` on a subset `S ⊆ ℤ^d`. -/
@[expose]
def HasFiniteDegFibers (S : Set (Fin d → ℤ)) (deg : (Fin d → ℤ) → (Fin r → ℕ)) : Prop :=
  ∀ e : Fin r → ℕ, ({m ∈ S | deg m = e}).Finite

/-- Definitional unfolding of `HasFiniteDegFibers`. -/
theorem hasFiniteDegFibers_def (S : Set (Fin d → ℤ)) (deg : (Fin d → ℤ) → (Fin r → ℕ)) :
    HasFiniteDegFibers S deg = ∀ e : Fin r → ℕ, ({m ∈ S | deg m = e}).Finite := rfl

/-- Equivalence characterization of `HasFiniteDegFibers`. -/
theorem hasFiniteDegFibers_iff {S : Set (Fin d → ℤ)} {deg : (Fin d → ℤ) → (Fin r → ℕ)} :
    HasFiniteDegFibers S deg ↔ ∀ e : Fin r → ℕ, ({m ∈ S | deg m = e}).Finite := Iff.rfl

/-- `HasFiniteDegFibers` is inherited by subsets. -/
theorem HasFiniteDegFibers.subset {S₁ S₂ : Set (Fin d → ℤ)} {deg : (Fin d → ℤ) → (Fin r → ℕ)}
    (h : HasFiniteDegFibers S₂ deg) (hsub : S₁ ⊆ S₂) : HasFiniteDegFibers S₁ deg :=
  fun e ↦ (h e).subset fun _ ⟨hm, hd⟩ ↦ ⟨hsub hm, hd⟩

/-- `HasFiniteDegFibers` is closed under binary union. -/
theorem HasFiniteDegFibers.union {S₁ S₂ : Set (Fin d → ℤ)} {deg : (Fin d → ℤ) → (Fin r → ℕ)}
    (h₁ : HasFiniteDegFibers S₁ deg) (h₂ : HasFiniteDegFibers S₂ deg) :
    HasFiniteDegFibers (S₁ ∪ S₂) deg := by
  intro e
  have heq : {m ∈ S₁ ∪ S₂ | deg m = e} = {m ∈ S₁ | deg m = e} ∪ {m ∈ S₂ | deg m = e} := by
    ext m; simp [and_or_right]
  rw [heq]
  exact (h₁ e).union (h₂ e)

/-- The empty set has finite degree fibers for every grading. -/
theorem hasFiniteDegFibers_empty (deg : (Fin d → ℤ) → (Fin r → ℕ)) :
    HasFiniteDegFibers (∅ : Set (Fin d → ℤ)) deg := fun e ↦ by
  simp

/-- The **weighted graded integer-point formal power series** of a lattice set `S ⊆ ℤ^d` with
grading `deg : (Fin d → ℤ) → (Fin r → ℕ)` and weight `wt : (Fin d → ℤ) → R`: the coefficient of
`z^e` is the finite-support sum `∑ᶠ m ∈ {m ∈ S | deg m = e}, wt m`. -/
@[expose]
noncomputable def weightedIntPointSeries (S : Set (Fin d → ℤ))
    (deg : (Fin d → ℤ) → (Fin r → ℕ)) (wt : (Fin d → ℤ) → R) : MvPowerSeries (Fin r) R :=
  fun e ↦ ∑ᶠ m ∈ {m ∈ S | deg m = fun i ↦ e i}, wt m

/-- Definitional unfolding of `weightedIntPointSeries`. -/
theorem weightedIntPointSeries_def (S : Set (Fin d → ℤ))
    (deg : (Fin d → ℤ) → (Fin r → ℕ)) (wt : (Fin d → ℤ) → R) :
    weightedIntPointSeries S deg wt =
      fun e ↦ ∑ᶠ m ∈ {m ∈ S | deg m = fun i ↦ e i}, wt m := rfl

/-- Coefficient extraction for `weightedIntPointSeries` under `HasFiniteDegFibers`:
the coefficient of `z^{toExp e}` is the finite sum of `wt m` over `(hfin e).toFinset`. -/
theorem coeff_weightedIntPointSeries {S : Set (Fin d → ℤ)} {deg : (Fin d → ℤ) → (Fin r → ℕ)}
    (wt : (Fin d → ℤ) → R) (hfin : HasFiniteDegFibers S deg) (e : Fin r → ℕ) :
    MvPowerSeries.coeff (toExp e) (weightedIntPointSeries S deg wt) =
      ∑ m ∈ (hfin e).toFinset, wt m := by
  change (∑ᶠ m ∈ {m ∈ S | deg m = fun i ↦ toExp e i}, wt m) = _
  have hset : {m ∈ S | deg m = fun i ↦ toExp e i} = {m ∈ S | deg m = e} := by
    ext m; simp [toExp_apply]
  rw [hset, finsum_mem_eq_finite_toFinset_sum wt (hfin e)]

/-- General coefficient extraction at `e : Fin r →₀ ℕ`. -/
theorem coeff_weightedIntPointSeries_finsupp {S : Set (Fin d → ℤ)}
    {deg : (Fin d → ℤ) → (Fin r → ℕ)} (wt : (Fin d → ℤ) → R)
    (hfin : HasFiniteDegFibers S deg) (e : Fin r →₀ ℕ) :
    MvPowerSeries.coeff e (weightedIntPointSeries S deg wt) =
      ∑ m ∈ (hfin fun i ↦ e i).toFinset, wt m := by
  simpa [toExp_coe] using coeff_weightedIntPointSeries wt hfin (fun i ↦ e i)

/-- The weighted integer-point series of the empty set is `0`. -/
@[simp]
theorem weightedIntPointSeries_empty (deg : (Fin d → ℤ) → (Fin r → ℕ)) (wt : (Fin d → ℤ) → R) :
    weightedIntPointSeries (∅ : Set (Fin d → ℤ)) deg wt = 0 := by
  ext e; rw [coeff_weightedIntPointSeries_finsupp wt (hasFiniteDegFibers_empty deg) e]; simp

/-- **Inclusion-exclusion** for weighted integer-point series:
`Φ (S₁ ∪ S₂) + Φ (S₁ ∩ S₂) = Φ S₁ + Φ S₂`. -/
theorem weightedIntPointSeries_union_inter {S₁ S₂ : Set (Fin d → ℤ)}
    {deg : (Fin d → ℤ) → (Fin r → ℕ)} (wt : (Fin d → ℤ) → R)
    (h₁ : HasFiniteDegFibers S₁ deg) (h₂ : HasFiniteDegFibers S₂ deg) :
    weightedIntPointSeries (S₁ ∪ S₂) deg wt + weightedIntPointSeries (S₁ ∩ S₂) deg wt =
      weightedIntPointSeries S₁ deg wt + weightedIntPointSeries S₂ deg wt := by
  ext e
  have h12 : HasFiniteDegFibers (S₁ ∩ S₂) deg := h₁.subset Set.inter_subset_left
  simp only [map_add, coeff_weightedIntPointSeries_finsupp wt (h₁.union h₂) e,
    coeff_weightedIntPointSeries_finsupp wt h12 e,
    coeff_weightedIntPointSeries_finsupp wt h₁ e,
    coeff_weightedIntPointSeries_finsupp wt h₂ e]
  classical
  have hunion : ((h₁.union h₂) fun i ↦ e i).toFinset =
      (h₁ fun i ↦ e i).toFinset ∪ (h₂ fun i ↦ e i).toFinset := by
    ext m; simp [and_or_right]
  have hinter : (h12 fun i ↦ e i).toFinset =
      (h₁ fun i ↦ e i).toFinset ∩ (h₂ fun i ↦ e i).toFinset := by
    ext m; simp [and_assoc, and_left_comm, and_comm]
  rw [hunion, hinter]
  exact Finset.sum_union_inter

/-- Disjoint union additivity for weighted integer-point series. -/
theorem weightedIntPointSeries_union_disjoint {S₁ S₂ : Set (Fin d → ℤ)}
    {deg : (Fin d → ℤ) → (Fin r → ℕ)} (wt : (Fin d → ℤ) → R)
    (hdisj : Disjoint S₁ S₂)
    (h₁ : HasFiniteDegFibers S₁ deg) (h₂ : HasFiniteDegFibers S₂ deg) :
    weightedIntPointSeries (S₁ ∪ S₂) deg wt =
      weightedIntPointSeries S₁ deg wt + weightedIntPointSeries S₂ deg wt := by
  have h := weightedIntPointSeries_union_inter wt h₁ h₂
  rw [hdisj.inter_eq, weightedIntPointSeries_empty, add_zero] at h
  exact h

/-- Set-difference subtraction for weighted integer-point series:
if `S₂ ⊆ S₁`, then `Φ (S₁ \ S₂) = Φ S₁ - Φ S₂`. -/
theorem weightedIntPointSeries_sdiff {S₁ S₂ : Set (Fin d → ℤ)}
    {deg : (Fin d → ℤ) → (Fin r → ℕ)} (wt : (Fin d → ℤ) → R)
    (hsub : S₂ ⊆ S₁) (h₁ : HasFiniteDegFibers S₁ deg) :
    weightedIntPointSeries (S₁ \ S₂) deg wt =
      weightedIntPointSeries S₁ deg wt - weightedIntPointSeries S₂ deg wt := by
  have h₂ : HasFiniteDegFibers S₂ deg := h₁.subset hsub
  have hd : HasFiniteDegFibers (S₁ \ S₂) deg := h₁.subset Set.sdiff_subset
  have hunion : (S₁ \ S₂) ∪ S₂ = S₁ := Set.sdiff_union_of_subset hsub
  have hadd := weightedIntPointSeries_union_disjoint wt disjoint_sdiff_self_left hd h₂
  rw [hunion] at hadd
  exact eq_sub_of_add_eq hadd.symm

/-- Finite disjoint union additivity over a `Finset`. -/
theorem weightedIntPointSeries_biUnion_finset_disjoint {ι : Type*}
    (I : Finset ι) (S : ι → Set (Fin d → ℤ))
    {deg : (Fin d → ℤ) → (Fin r → ℕ)} (wt : (Fin d → ℤ) → R)
    (hdisj : (I : Set ι).PairwiseDisjoint S)
    (hfin : ∀ i ∈ I, HasFiniteDegFibers (S i) deg) :
    weightedIntPointSeries (⋃ i ∈ I, S i) deg wt =
      ∑ i ∈ I, weightedIntPointSeries (S i) deg wt := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hdisj_s : (s : Set ι).PairwiseDisjoint S :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s))
    have hfin_s : ∀ i ∈ s, HasFiniteDegFibers (S i) deg :=
      fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)
    have hfin_union : HasFiniteDegFibers (⋃ i ∈ s, S i) deg := by
      intro e
      have heq : {m ∈ ⋃ i ∈ s, S i | deg m = e} = ⋃ i ∈ s, {m ∈ S i | deg m = e} := by
        ext m; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
        exact ⟨fun ⟨⟨i, his, hmi⟩, hde⟩ ↦ ⟨i, his, hmi, hde⟩,
          fun ⟨i, his, hmi, hde⟩ ↦ ⟨⟨i, his, hmi⟩, hde⟩⟩
      rw [heq]
      exact s.finite_toSet.biUnion fun i hi ↦ hfin_s i hi e
    have hdisj_a : Disjoint (S a) (⋃ i ∈ s, S i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (fun h ↦ ha (h ▸ hi))
    have hunion : (⋃ i ∈ insert a s, S i) = S a ∪ (⋃ i ∈ s, S i) := by
      ext m; simp
    rw [hunion, weightedIntPointSeries_union_disjoint wt hdisj_a
      (hfin a (Finset.mem_insert_self a s)) hfin_union,
      Finset.sum_insert ha, ih hdisj_s hfin_s]

/-- Ring homomorphisms commute with `weightedIntPointSeries`:
`MvPowerSeries.map f (weightedIntPointSeries S deg wt) = weightedIntPointSeries S deg (f ∘ wt)`. -/
theorem weightedIntPointSeries_map_ringHom {R' : Type*} [CommRing R'] (f : R →+* R')
    {S : Set (Fin d → ℤ)} {deg : (Fin d → ℤ) → (Fin r → ℕ)} (wt : (Fin d → ℤ) → R)
    (hfin : HasFiniteDegFibers S deg) :
    MvPowerSeries.map f (weightedIntPointSeries S deg wt) =
      weightedIntPointSeries S deg (f ∘ wt) := by
  ext e; rw [MvPowerSeries.coeff_map, coeff_weightedIntPointSeries_finsupp wt hfin e,
    coeff_weightedIntPointSeries_finsupp (f ∘ wt) hfin e, map_sum]; rfl

/-- For a finite set `P ⊆ ℤ^d`, its weighted integer-point series is the finite sum of monomials
`∑ p ∈ hP.toFinset, C (wt p) * monomial (toExp (deg p)) 1`. -/
theorem weightedIntPointSeries_of_finite {P : Set (Fin d → ℤ)} (hP : P.Finite)
    (deg : (Fin d → ℤ) → (Fin r → ℕ)) (wt : (Fin d → ℤ) → R) :
    weightedIntPointSeries P deg wt =
      ∑ p ∈ hP.toFinset, MvPowerSeries.C (wt p) * MvPowerSeries.monomial (toExp (deg p)) 1 := by
  have hfin : HasFiniteDegFibers P deg := fun e ↦ hP.subset fun _ h ↦ h.1
  ext e
  classical
  rw [coeff_weightedIntPointSeries_finsupp wt hfin e, map_sum]
  have hterm : ∀ p : Fin d → ℤ,
      MvPowerSeries.coeff e (MvPowerSeries.C (wt p) * MvPowerSeries.monomial (toExp (deg p)) 1) =
        if deg p = fun i ↦ e i then wt p else 0 := by
    intro p
    rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial]
    have hiff : e = toExp (deg p) ↔ deg p = fun i ↦ e i := by
      constructor
      · intro h; ext i; have := DFunLike.congr_fun h i; simpa [toExp_apply] using this.symm
      · intro h; ext i; simpa [toExp_apply] using (congrFun h i).symm
    by_cases h1 : e = toExp (deg p)
    · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1), mul_one]
    · have h2 : deg p ≠ fun i ↦ e i := fun h ↦ h1 (hiff.mpr h)
      rw [ite_eq_right h1, ite_eq_right h2, mul_zero]
  simp_rw [hterm, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext p
  simp [hP.mem_toFinset]

end WeightedSeries

/-! ### 3. Beck–Sanyal Theorem 4.8.1: Weighted graded rational generating functions -/

namespace HalfOpenSimplicialCone

section RationalGF

variable {d k r : ℕ} {R : Type*} [CommRing R]

private lemma finite_stepDeg_preimage (stepDeg : Fin k → Fin r → ℕ)
    (hpos : ∀ j, stepDeg j ≠ 0) (b : Fin r → ℕ) :
    {n : Fin k → ℕ | ∑ j, n j • stepDeg j ≤ b}.Finite := by
  have hcoord : ∀ j : Fin k, ∃ i : Fin r, 0 < stepDeg j i := by
    intro j
    by_contra h
    push Not at h
    apply hpos j
    ext i
    exact Nat.le_zero.mp (h i)
  choose idx hidx using hcoord
  have hsub : {n : Fin k → ℕ | ∑ j, n j • stepDeg j ≤ b} ⊆
      Set.pi Set.univ fun j ↦ Set.Iic (b (idx j)) := by
    intro n hn j _
    have hle := hn (idx j)
    rw [Finset.sum_apply] at hle
    have hsingle : n j * stepDeg j (idx j) ≤ ∑ l : Fin k, (n l • stepDeg l) (idx j) := by
      have := Finset.single_le_sum (f := fun l : Fin k ↦ (n l • stepDeg l) (idx j))
        (fun l _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      simpa [Pi.smul_apply, smul_eq_mul] using this
    have hmul : n j ≤ n j * stepDeg j (idx j) := Nat.le_mul_of_pos_right (n j) (hidx j)
    exact hmul.trans (hsingle.trans hle)
  exact (Set.Finite.pi fun j ↦ Set.finite_Iic (b (idx j))).subset hsub

/-- **Finiteness of degree fibers on a tiled subset**: if `P ⊆ C.parLatticePoints`, every ray step
has nonzero degree `stepDeg j ≠ 0`, and `deg` is additive along ray shifts from `P`, then
`C.tiledSet P` has finite degree fibers. -/
theorem hasFiniteDegFibers_tiledSet (C : HalfOpenSimplicialCone d k) {P : Set (Fin d → ℤ)}
    (hP : P ⊆ C.parLatticePoints)
    {deg : (Fin d → ℤ) → (Fin r → ℕ)} {stepDeg : Fin k → Fin r → ℕ}
    (hstep : ∀ j, stepDeg j ≠ 0)
    (hdeg : ∀ p ∈ P, ∀ n : Fin k → ℕ,
      deg (p + ∑ j, (n j : ℤ) • C.gens j) = deg p + ∑ j, n j • stepDeg j) :
    HasFiniteDegFibers (C.tiledSet P) deg := by
  intro e
  have hPfin : P.Finite := C.finite_parLatticePoints.subset hP
  have hNfin : {n : Fin k → ℕ | ∑ j, n j • stepDeg j ≤ e}.Finite :=
    finite_stepDeg_preimage stepDeg hstep e
  have hsub : {m ∈ C.tiledSet P | deg m = e} ⊆
      (fun pair : (Fin d → ℤ) × (Fin k → ℕ) ↦ pair.1 + ∑ j, (pair.2 j : ℤ) • C.gens j) ''
        (P ×ˢ {n : Fin k → ℕ | ∑ j, n j • stepDeg j ≤ e}) := by
    rintro m ⟨⟨p, hp, n, rfl⟩, hde⟩
    refine ⟨(p, n), ⟨hp, ?_⟩, rfl⟩
    rw [hdeg p hp n] at hde
    intro i
    have hi : deg p i + (∑ j, n j • stepDeg j) i = e i := congrFun hde i
    exact Nat.le.intro (add_comm (deg p i) _ ▸ hi)
  exact (hPfin.prod hNfin).image _ |>.subset hsub

/-- **Finiteness of degree fibers on the full cone**: if every ray step has nonzero degree and
`deg` is additive along ray shifts from `C.parLatticePoints`, then `C.latticePoints` has finite
degree fibers. -/
theorem hasFiniteDegFibers_latticePoints (C : HalfOpenSimplicialCone d k)
    {deg : (Fin d → ℤ) → (Fin r → ℕ)} {stepDeg : Fin k → Fin r → ℕ}
    (hstep : ∀ j, stepDeg j ≠ 0)
    (hdeg : ∀ p ∈ C.parLatticePoints, ∀ n : Fin k → ℕ,
      deg (p + ∑ j, (n j : ℤ) • C.gens j) = deg p + ∑ j, n j • stepDeg j) :
    HasFiniteDegFibers C.latticePoints deg := by
  rw [← C.tiledSet_parLatticePoints]
  exact C.hasFiniteDegFibers_tiledSet Set.Subset.rfl hstep hdeg

private lemma one_sub_mul_geometric_series
    (w : R) (step : Fin r → ℕ) (hstep : step ≠ 0) :
    let geom : MvPowerSeries (Fin r) R :=
      fun e ↦ ∑ᶠ n ∈ {n : ℕ | n • step = fun i ↦ e i}, w ^ n
    (1 - MvPowerSeries.C w * MvPowerSeries.monomial (toExp step) 1) * geom = 1 := by
  intro geom
  have hfin_fib : ∀ e : Fin r → ℕ, ({n : ℕ | n • step = e}).Finite := fun e ↦ by
    have hex : ∃ i : Fin r, 0 < step i := by
      by_contra h; push Not at h; exact hstep (funext fun i ↦ Nat.le_zero.mp (h i))
    obtain ⟨i, hi⟩ := hex
    exact (Set.finite_Iic (e i)).subset fun n hn ↦
      (Nat.le_mul_of_pos_right n hi).trans (congrFun hn i).le
  have hcoeff : ∀ e : Fin r →₀ ℕ,
      MvPowerSeries.coeff e geom = ∑ n ∈ (hfin_fib fun i ↦ e i).toFinset, w ^ n := fun e ↦
    finsum_mem_eq_finite_toFinset_sum (fun n ↦ w ^ n) (hfin_fib fun i ↦ e i)
  have hfib_zero : {n : ℕ | n • step = 0} = {0} := by
    ext n; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun h ↦ by_contra fun hn ↦ hstep (funext fun i ↦
      (Nat.mul_eq_zero.mp (congrFun h i)).resolve_left hn), fun h ↦ by simp [h]⟩
  have hfib_add : ∀ e : Fin r → ℕ, (∀ i, step i ≤ e i) →
      {n : ℕ | n • step = e} = Nat.succ '' {n : ℕ | n • step = fun i ↦ e i - step i} := by
    intro e hle; ext m; simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro hm; cases m with
      | zero =>
        refine absurd (funext fun i ↦ ?_) hstep
        have hi : 0 = e i := by simpa using congrFun hm i
        exact Nat.le_zero.mp ((hle i).trans hi.symm.le)
      | succ n =>
        refine ⟨n, funext fun i ↦ ?_, rfl⟩
        have hi : (n + 1) * step i = e i := congrFun hm i
        simp only [Pi.smul_apply, smul_eq_mul]
        have hadd : n * step i + step i = e i := by rw [← hi, Nat.succ_mul]
        omega
    · rintro ⟨n, hn, rfl⟩; ext i
      have hi : n * step i = e i - step i := congrFun hn i
      have hlei : step i ≤ e i := hle i
      simp only [Pi.smul_apply, smul_eq_mul, Nat.succ_mul, hi]
      exact Nat.sub_add_cancel hlei
  have hfib_not_le : ∀ e : Fin r → ℕ,
      e ≠ 0 → ¬ (∀ i, step i ≤ e i) → {n : ℕ | n • step = e} = ∅ := by
    intro e he hnot; ext m; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hm; cases m with
    | zero => exact he (by simpa using hm.symm)
    | succ n =>
      exact hnot fun i ↦
        (Nat.le_mul_of_pos_left (step i) (Nat.succ_pos n)).trans (congrFun hm i).le
  ext e
  classical
  rw [sub_mul, one_mul, map_sub, mul_assoc, MvPowerSeries.coeff_C_mul,
    MvPowerSeries.coeff_monomial_mul, MvPowerSeries.coeff_one]
  by_cases he0 : e = 0
  · subst he0
    have hnotle : ¬ (toExp step ≤ (0 : Fin r →₀ ℕ)) := fun h ↦
      hstep (toExp_eq_zero_iff.mp (le_antisymm h bot_le))
    rw [ite_eq_right hnotle, ite_eq_left rfl, mul_zero, sub_zero, hcoeff 0]
    have hset : (hfin_fib fun i ↦ (0 : Fin r →₀ ℕ) i).toFinset = {0} := by
      ext n
      simp only [Set.Finite.mem_toFinset, Finset.mem_singleton]
      have : (fun i : Fin r ↦ (0 : Fin r →₀ ℕ) i) = 0 := rfl
      rw [this]
      exact Set.ext_iff.mp hfib_zero n
    rw [hset]
    simp
  · rw [ite_eq_right he0]
    by_cases hle : toExp step ≤ e
    · rw [ite_eq_left hle, one_mul, hcoeff e, hcoeff (e - toExp step)]
      have hle' : ∀ i, step i ≤ e i := fun i ↦ hle i
      have himg : (hfin_fib fun i ↦ e i).toFinset =
          (hfin_fib fun i ↦ (e - toExp step) i).toFinset.image Nat.succ := by
        ext m
        simp only [Set.Finite.mem_toFinset, Finset.mem_image]
        have heq : (fun i : Fin r ↦ (e - toExp step) i) = fun i ↦ e i - step i := by
          ext i; simp [Finsupp.tsub_apply, toExp_apply]
        rw [heq]
        exact Set.ext_iff.mp (hfib_add (fun i ↦ e i) hle') m
      rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h), Finset.mul_sum]
      have hsum_eq : ∑ n ∈ (hfin_fib fun i ↦ (e - toExp step) i).toFinset, w ^ (n + 1) =
          ∑ n ∈ (hfin_fib fun i ↦ (e - toExp step) i).toFinset, w * w ^ n :=
        Finset.sum_congr rfl fun n _ ↦ pow_succ' w n
      rw [hsum_eq, sub_self]
    · rw [ite_eq_right hle, mul_zero, sub_zero, hcoeff e]
      have hne' : (fun i ↦ e i) ≠ 0 := fun h ↦ he0 (by ext i; exact congrFun h i)
      have hnot' : ¬ ∀ i, step i ≤ e i := fun h ↦ hle fun i ↦ h i
      have hempty : (hfin_fib fun i ↦ e i).toFinset = ∅ := by
        ext n
        simp only [Set.Finite.mem_toFinset, Finset.notMem_empty, iff_false]
        exact fun hn ↦ (Set.ext_iff.mp (hfib_not_le (fun i ↦ e i) hne' hnot') n).mp hn
      rw [hempty, Finset.sum_empty]

private lemma weightedIntPointSeries_tiledSet_eq_mul_prod
    (C : HalfOpenSimplicialCone d k) {P : Set (Fin d → ℤ)}
    (hP : P ⊆ C.parLatticePoints)
    {deg : (Fin d → ℤ) → (Fin r → ℕ)} {wt : (Fin d → ℤ) → R}
    {stepDeg : Fin k → Fin r → ℕ} {stepWt : Fin k → R}
    (hstep : ∀ j, stepDeg j ≠ 0)
    (hdeg : ∀ p ∈ P, ∀ n : Fin k → ℕ,
      deg (p + ∑ j, (n j : ℤ) • C.gens j) = deg p + ∑ j, n j • stepDeg j)
    (hwt : ∀ p ∈ P, ∀ n : Fin k → ℕ,
      wt (p + ∑ j, (n j : ℤ) • C.gens j) = wt p * ∏ j, stepWt j ^ n j) :
    let geom : Fin k → MvPowerSeries (Fin r) R :=
      fun j e ↦ ∑ᶠ n ∈ {n : ℕ | n • stepDeg j = fun i ↦ e i}, stepWt j ^ n
    weightedIntPointSeries (C.tiledSet P) deg wt =
      weightedIntPointSeries P deg wt * ∏ j : Fin k, geom j := by
  intro geom
  have hPfin : P.Finite := C.finite_parLatticePoints.subset hP
  have hTfin : HasFiniteDegFibers (C.tiledSet P) deg :=
    C.hasFiniteDegFibers_tiledSet hP hstep hdeg
  -- Prove by induction on a `Finset (Fin k)` that the product of `geom j` over `s`
  -- has coefficient at `e` equal to the sum over `n : Fin k → ℕ` supported in `s`.
  have hprod_coeff : ∀ (s : Finset (Fin k)) (e : Fin r →₀ ℕ),
      MvPowerSeries.coeff e (∏ j ∈ s, geom j) =
        ∑ᶠ n ∈ {n : Fin k → ℕ | (∀ j ∉ s, n j = 0) ∧
          (∑ j ∈ s, n j • stepDeg j) = fun i ↦ e i}, ∏ j ∈ s, stepWt j ^ n j := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro e; rw [Finset.prod_empty, MvPowerSeries.coeff_one]
      by_cases he : e = 0
      · subst he; rw [ite_eq_left rfl]
        have hset : {n : Fin k → ℕ | (∀ j ∉ (∅ : Finset (Fin k)), n j = 0) ∧
            (∑ j ∈ (∅ : Finset (Fin k)), n j • stepDeg j) = fun i ↦ (0 : Fin r →₀ ℕ) i} =
            {0} := by
          ext n; simp only [Finset.notMem_empty, not_false_eq_true, forall_const, Finset.sum_empty,
            Set.mem_ofPred_eq, Set.mem_singleton_iff]
          exact ⟨fun h ↦ funext h.1, fun h ↦ by subst h; exact ⟨fun _ ↦ rfl, rfl⟩⟩
        rw [hset]; simp
      · rw [ite_eq_right he]
        have hset : {n : Fin k → ℕ | (∀ j ∉ (∅ : Finset (Fin k)), n j = 0) ∧
            (∑ j ∈ (∅ : Finset (Fin k)), n j • stepDeg j) = fun i ↦ e i} = ∅ := by
          ext n; simp only [Finset.notMem_empty, not_false_eq_true, forall_const, Finset.sum_empty,
            Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact fun ⟨_, h0⟩ ↦ he (DFunLike.ext _ _ fun i ↦ (congrFun h0 i).symm)
        rw [hset]; simp
    | @insert a s ha ih =>
      intro e
      rw [Finset.prod_insert ha, MvPowerSeries.coeff_mul]
      have hfin_a : ∀ e₁ : Fin r →₀ ℕ,
          ({m : ℕ | m • stepDeg a = fun i ↦ e₁ i}).Finite := fun e₁ ↦ by
        have hcoord : ∃ i : Fin r, 0 < stepDeg a i := by
          by_contra h; push Not at h; exact hstep a (funext fun i ↦ Nat.le_zero.mp (h i))
        obtain ⟨i, hi⟩ := hcoord
        exact (Set.finite_Iic (e₁ i)).subset fun m hm ↦
          (Nat.le_mul_of_pos_right m hi).trans (congrFun hm i).le
      have hfin_s : ∀ e₂ : Fin r →₀ ℕ,
          ({n : Fin k → ℕ | (∀ j ∉ s, n j = 0) ∧
            (∑ j ∈ s, n j • stepDeg j) = fun i ↦ e₂ i}).Finite := by
        intro e₂
        refine (finite_stepDeg_preimage stepDeg hstep (fun i ↦ e₂ i)).subset ?_
        rintro n ⟨hsupp, hsum⟩
        have hfull : ∑ j : Fin k, n j • stepDeg j = ∑ j ∈ s, n j • stepDeg j := by
          refine (Finset.sum_subset (Finset.subset_univ s) fun j _ hj ↦ ?_).symm
          rw [hsupp j hj, zero_smul]
        exact (hfull.trans hsum).le
      have hfin_ins :
          ({n : Fin k → ℕ | (∀ j ∉ insert a s, n j = 0) ∧
            (∑ j ∈ insert a s, n j • stepDeg j) = fun i ↦ e i}).Finite := by
        refine (finite_stepDeg_preimage stepDeg hstep (fun i ↦ e i)).subset ?_
        rintro n ⟨hsupp, hsum⟩
        have hfull : ∑ j : Fin k, n j • stepDeg j = ∑ j ∈ insert a s, n j • stepDeg j := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
          rw [hsupp j hj, zero_smul]
        exact (hfull.trans hsum).le
      rw [finsum_mem_eq_finite_toFinset_sum _ hfin_ins]
      have hcoeff_a : ∀ e₁ : Fin r →₀ ℕ,
          MvPowerSeries.coeff e₁ (geom a) =
            ∑ m ∈ (hfin_a e₁).toFinset, stepWt a ^ m := fun e₁ ↦
        finsum_mem_eq_finite_toFinset_sum _ (hfin_a e₁)
      have hcoeff_s : ∀ e₂ : Fin r →₀ ℕ,
          MvPowerSeries.coeff e₂ (∏ j ∈ s, geom j) =
            ∑ n ∈ (hfin_s e₂).toFinset, ∏ j ∈ s, stepWt j ^ n j := fun e₂ ↦ by
        rw [ih e₂, finsum_mem_eq_finite_toFinset_sum _ (hfin_s e₂)]
      simp_rw [hcoeff_a, hcoeff_s, Finset.sum_mul, Finset.mul_sum]
      let S_lhs : Finset ((_ : (Fin r →₀ ℕ) × (Fin r →₀ ℕ)) × ℕ × (Fin k → ℕ)) :=
        (Finset.antidiagonal e).sigma fun p ↦ (hfin_a p.1).toFinset ×ˢ (hfin_s p.2).toFinset
      have hlhs :
          (∑ x ∈ Finset.antidiagonal e,
            ∑ m ∈ (hfin_a x.1).toFinset,
              ∑ n ∈ (hfin_s x.2).toFinset,
                stepWt a ^ m * ∏ j ∈ s, stepWt j ^ n j) =
          ∑ z ∈ S_lhs, stepWt a ^ z.2.1 * ∏ j ∈ s, stepWt j ^ z.2.2 j := by
        simp only [S_lhs, Finset.sum_sigma, Finset.sum_product]
      rw [hlhs]
      refine Finset.sum_bij
        (fun z _ ↦ Function.update z.2.2 a z.2.1)
        (fun z hz ↦ ?_) (fun z₁ hz₁ z₂ hz₂ hEq ↦ ?_) (fun n hn ↦ ?_) (fun z hz ↦ ?_)
      · simp only [S_lhs, Finset.mem_sigma, Finset.mem_antidiagonal,
          Finset.mem_product, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz
        obtain ⟨hp, hm, hn_supp, hn_sum⟩ := hz
        rw [Set.Finite.mem_toFinset]
        refine ⟨fun j hj ↦ ?_, ?_⟩
        · have hja : j ≠ a := fun h ↦ hj (h ▸ Finset.mem_insert_self a s)
          have hjs : j ∉ s := fun h ↦ hj (Finset.mem_insert_of_mem h)
          rw [Function.update_of_ne hja, hn_supp j hjs]
        · rw [Finset.sum_insert ha, Function.update_self]
          have hrest : ∑ j ∈ s, Function.update z.2.2 a z.2.1 j • stepDeg j =
              ∑ j ∈ s, z.2.2 j • stepDeg j :=
            Finset.sum_congr rfl fun j hj ↦ by
              have hja : j ≠ a := fun h ↦ ha (h ▸ hj)
              rw [Function.update_of_ne hja]
          rw [hrest, hm, hn_sum]
          ext i
          simpa using DFunLike.congr_fun hp i
      · simp only [S_lhs, Finset.mem_sigma, Finset.mem_antidiagonal,
          Finset.mem_product, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz₁ hz₂
        obtain ⟨hp₁, hm₁, hn₁_supp, hn₁_sum⟩ := hz₁
        obtain ⟨hp₂, hm₂, hn₂_supp, hn₂_sum⟩ := hz₂
        have hm_eq : z₁.2.1 = z₂.2.1 := by simpa using congrFun hEq a
        have hn_eq : z₁.2.2 = z₂.2.2 := funext fun j ↦ by
          by_cases hja : j = a
          · subst hja; rw [hn₁_supp j ha, hn₂_supp j ha]
          · simpa [Function.update_of_ne hja] using congrFun hEq j
        have hp_eq : z₁.1 = z₂.1 := Prod.ext
          (DFunLike.ext _ _ fun i ↦ by rw [← congrFun hm₁ i, ← congrFun hm₂ i, hm_eq])
          (DFunLike.ext _ _ fun i ↦ by rw [← congrFun hn₁_sum i, ← congrFun hn₂_sum i, hn_eq])
        exact Sigma.ext hp_eq (heq_of_eq (Prod.ext hm_eq hn_eq))
      · rw [Set.Finite.mem_toFinset] at hn
        rcases hn with ⟨hsupp, hsum⟩
        let e₁ : Fin r →₀ ℕ := toExp (n a • stepDeg a)
        let e₂ : Fin r →₀ ℕ := toExp (∑ j ∈ s, n j • stepDeg j)
        let n' : Fin k → ℕ := Function.update n a 0
        have he12 : e₁ + e₂ = e := DFunLike.ext _ _ fun i ↦ by
          have hsi := congrFun hsum i
          rw [Finset.sum_insert ha] at hsi
          simpa [e₁, e₂, toExp_apply] using hsi
        refine ⟨⟨(e₁, e₂), (n a, n')⟩, ?_, ?_⟩
        · simp only [S_lhs, Finset.mem_sigma, Finset.mem_antidiagonal,
            Finset.mem_product, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
          refine ⟨he12, by ext i; rfl, ?_, ?_⟩
          · intro j hj
            by_cases hja : j = a
            · subst hja; simp [n']
            · simp [n', Function.update_of_ne hja, hsupp j (by simp [hja, hj])]
          · ext i
            have hrest : ∑ j ∈ s, n' j • stepDeg j = ∑ j ∈ s, n j • stepDeg j :=
              Finset.sum_congr rfl fun j hj ↦ by
                have hja : j ≠ a := fun h ↦ ha (h ▸ hj)
                simp [n', Function.update_of_ne hja]
            rw [hrest]; rfl
        · ext j
          by_cases hja : j = a
          · subst hja; simp
          · simp [n', Function.update_of_ne hja]
      · rcases hz with _
        rw [Finset.prod_insert ha, Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hja : j ≠ a := fun h ↦ ha (h ▸ hj)
        rw [Function.update_of_ne hja]
  ext e
  classical
  rw [coeff_weightedIntPointSeries_finsupp wt hTfin e, MvPowerSeries.coeff_mul]
  have hPfib : HasFiniteDegFibers P deg := fun e' ↦ hPfin.subset fun _ h ↦ h.1
  have hNfib : ∀ e₂ : Fin r →₀ ℕ,
      ({n : Fin k → ℕ | (∑ j : Fin k, n j • stepDeg j) = fun i ↦ e₂ i}).Finite := fun e₂ ↦
    (finite_stepDeg_preimage stepDeg hstep (fun i ↦ e₂ i)).subset fun n hn ↦
      (hn : ∑ j : Fin k, n j • stepDeg j = fun i ↦ e₂ i).le
  have hprod_univ : ∀ e₂ : Fin r →₀ ℕ,
      MvPowerSeries.coeff e₂ (∏ j : Fin k, geom j) =
        ∑ n ∈ (hNfib e₂).toFinset, ∏ j : Fin k, stepWt j ^ n j := fun e₂ ↦ by
    rw [hprod_coeff Finset.univ e₂]
    have hset : {n : Fin k → ℕ | (∀ j ∉ (Finset.univ : Finset (Fin k)), n j = 0) ∧
        (∑ j ∈ (Finset.univ : Finset (Fin k)), n j • stepDeg j) = fun i ↦ e₂ i} =
        {n : Fin k → ℕ | (∑ j : Fin k, n j • stepDeg j) = fun i ↦ e₂ i} := by ext n; simp
    rw [hset, finsum_mem_eq_finite_toFinset_sum _ (hNfib e₂)]
  simp_rw [coeff_weightedIntPointSeries_finsupp wt hPfib, hprod_univ, Finset.sum_mul,
    Finset.mul_sum]
  let S_rhs : Finset ((_ : (Fin r →₀ ℕ) × (Fin r →₀ ℕ)) × (Fin d → ℤ) × (Fin k → ℕ)) :=
    (Finset.antidiagonal e).sigma fun q ↦
      (hPfib fun i ↦ q.1 i).toFinset ×ˢ (hNfib q.2).toFinset
  have hrhs :
      (∑ x ∈ Finset.antidiagonal e,
        ∑ p ∈ (hPfib fun i ↦ x.1 i).toFinset,
          ∑ n ∈ (hNfib x.2).toFinset,
            wt p * ∏ j : Fin k, stepWt j ^ n j) =
      ∑ z ∈ S_rhs, wt z.2.1 * ∏ j : Fin k, stepWt j ^ z.2.2 j := by
    simp only [S_rhs, Finset.sum_sigma, Finset.sum_product]
  rw [hrhs]
  symm
  refine Finset.sum_bij
    (fun z _ ↦ z.2.1 + ∑ j, (z.2.2 j : ℤ) • C.gens j)
    (fun z hz ↦ ?_) (fun z₁ hz₁ z₂ hz₂ hEq ↦ ?_) (fun m hm ↦ ?_) (fun z hz ↦ ?_)
  · simp only [S_rhs, Finset.mem_sigma, Finset.mem_antidiagonal,
      Finset.mem_product, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz
    obtain ⟨hq, ⟨hpP, hpdeg⟩, hn⟩ := hz
    rw [Set.Finite.mem_toFinset]
    refine ⟨⟨z.2.1, hpP, z.2.2, rfl⟩, ?_⟩
    rw [hdeg z.2.1 hpP z.2.2, hpdeg, hn]
    ext i
    simpa using DFunLike.congr_fun hq i
  · simp only [S_rhs, Finset.mem_sigma, Finset.mem_antidiagonal,
      Finset.mem_product, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz₁ hz₂
    obtain ⟨hq₁, ⟨hp₁P, hp₁deg⟩, hn₁⟩ := hz₁
    obtain ⟨hq₂, ⟨hp₂P, hp₂deg⟩, hn₂⟩ := hz₂
    have hm : C.tilingMap ⟨z₂.2.1, hP hp₂P⟩ z₂.2.2 ∈ C.latticePoints :=
      C.tilingMap_mem ⟨z₂.2.1, hP hp₂P⟩ z₂.2.2
    have hu := C.existsUnique_tiling hm
    have heq_pair : ((⟨z₁.2.1, hP hp₁P⟩ : C.parLatticePoints), z₁.2.2) =
        (⟨z₂.2.1, hP hp₂P⟩, z₂.2.2) :=
      hu.unique hEq rfl
    have hp_eq : z₁.2.1 = z₂.2.1 := congrArg (fun x ↦ x.1.val) heq_pair
    have hn_eq : z₁.2.2 = z₂.2.2 := congrArg (fun x ↦ x.2) heq_pair
    have hq_eq : z₁.1 = z₂.1 := Prod.ext
      (DFunLike.ext _ _ fun i ↦ by rw [← congrFun hp₁deg i, ← congrFun hp₂deg i, hp_eq])
      (DFunLike.ext _ _ fun i ↦ by rw [← congrFun hn₁ i, ← congrFun hn₂ i, hn_eq])
    exact Sigma.ext hq_eq (heq_of_eq (Prod.ext hp_eq hn_eq))
  · rw [Set.Finite.mem_toFinset] at hm
    rcases hm with ⟨⟨p, hpP, n, rfl⟩, hde⟩
    let e₁ : Fin r →₀ ℕ := toExp (deg p)
    let e₂ : Fin r →₀ ℕ := toExp (∑ j : Fin k, n j • stepDeg j)
    have he12 : e₁ + e₂ = e := DFunLike.ext _ _ fun i ↦ by
      have hdi := congrFun hde i; rw [hdeg p hpP n] at hdi; simpa [e₁, e₂, toExp_apply] using hdi
    refine ⟨⟨(e₁, e₂), (p, n)⟩, ?_, rfl⟩
    simp only [S_rhs, Finset.mem_sigma, Finset.mem_antidiagonal,
      Finset.mem_product, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨he12, ⟨hpP, by ext i; rfl⟩, by ext i; rfl⟩
  · simp only [S_rhs, Finset.mem_sigma, Finset.mem_antidiagonal,
      Finset.mem_product, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz
    obtain ⟨_, ⟨hpP, _⟩, _⟩ := hz
    exact (hwt z.2.1 hpP z.2.2).symm

/-- **Beck–Sanyal Theorem 4.8.1 (Weighted Graded Rational Generating Function for Tiled Subsets)**:
for any subset `P ⊆ C.parLatticePoints` (with finiteness proof `hPfin`), nonzero ray step degrees
`stepDeg j ≠ 0`, additive grading `deg`, and multiplicative weights `wt`, multiplying
`weightedIntPointSeries (C.tiledSet P) deg wt` by
`∏ j, (1 - C (stepWt j) * monomial (toExp (stepDeg j)) 1)` yields
`∑ p ∈ hPfin.toFinset, C (wt p) * monomial (toExp (deg p)) 1`. -/
theorem prod_one_sub_mul_weightedIntPointSeries_tiledSet
    (C : HalfOpenSimplicialCone d k) {P : Set (Fin d → ℤ)}
    (hP : P ⊆ C.parLatticePoints)
    (hPfin : P.Finite := C.finite_parLatticePoints.subset hP)
    {deg : (Fin d → ℤ) → (Fin r → ℕ)} {wt : (Fin d → ℤ) → R}
    {stepDeg : Fin k → Fin r → ℕ} {stepWt : Fin k → R}
    (hstep : ∀ j, stepDeg j ≠ 0)
    (hdeg : ∀ p ∈ P, ∀ n : Fin k → ℕ,
      deg (p + ∑ j, (n j : ℤ) • C.gens j) = deg p + ∑ j, n j • stepDeg j)
    (hwt : ∀ p ∈ P, ∀ n : Fin k → ℕ,
      wt (p + ∑ j, (n j : ℤ) • C.gens j) = wt p * ∏ j, stepWt j ^ n j) :
    (∏ j : Fin k,
        (1 - MvPowerSeries.C (stepWt j) * MvPowerSeries.monomial (toExp (stepDeg j)) 1)) *
      weightedIntPointSeries (C.tiledSet P) deg wt =
    ∑ p ∈ hPfin.toFinset,
      MvPowerSeries.C (wt p) * MvPowerSeries.monomial (toExp (deg p)) 1 := by
  let geom : Fin k → MvPowerSeries (Fin r) R :=
    fun j e ↦ ∑ᶠ n ∈ {n : ℕ | n • stepDeg j = fun i ↦ e i}, stepWt j ^ n
  have hfac := weightedIntPointSeries_tiledSet_eq_mul_prod C hP hstep hdeg hwt
  have hprod_one :
      (∏ j : Fin k,
        (1 - MvPowerSeries.C (stepWt j) * MvPowerSeries.monomial (toExp (stepDeg j)) 1) *
          geom j) = 1 :=
    Finset.prod_eq_one fun j _ ↦ one_sub_mul_geometric_series (stepWt j) (stepDeg j) (hstep j)
  calc (∏ j : Fin k,
          (1 - MvPowerSeries.C (stepWt j) * MvPowerSeries.monomial (toExp (stepDeg j)) 1)) *
        weightedIntPointSeries (C.tiledSet P) deg wt
      = weightedIntPointSeries P deg wt *
          ((∏ j : Fin k,
              (1 - MvPowerSeries.C (stepWt j) * MvPowerSeries.monomial (toExp (stepDeg j)) 1)) *
            ∏ j : Fin k, geom j) := by
          rw [hfac]; ring
    _ = weightedIntPointSeries P deg wt := by
          rw [← Finset.prod_mul_distrib, hprod_one, mul_one]
    _ = ∑ p ∈ hPfin.toFinset,
          MvPowerSeries.C (wt p) * MvPowerSeries.monomial (toExp (deg p)) 1 :=
          weightedIntPointSeries_of_finite hPfin deg wt

/-- **Beck–Sanyal Theorem 4.8.1 for the full half-open simplicial cone**: multiplying
`weightedIntPointSeries C.latticePoints deg wt` by
`∏ j, (1 - C (stepWt j) * monomial (toExp (stepDeg j)) 1)` yields the finite sum over
`C.parLatticeFinset`. -/
theorem prod_one_sub_mul_weightedIntPointSeries_cone
    (C : HalfOpenSimplicialCone d k)
    {deg : (Fin d → ℤ) → (Fin r → ℕ)} {wt : (Fin d → ℤ) → R}
    {stepDeg : Fin k → Fin r → ℕ} {stepWt : Fin k → R}
    (hstep : ∀ j, stepDeg j ≠ 0)
    (hdeg : ∀ p ∈ C.parLatticePoints, ∀ n : Fin k → ℕ,
      deg (p + ∑ j, (n j : ℤ) • C.gens j) = deg p + ∑ j, n j • stepDeg j)
    (hwt : ∀ p ∈ C.parLatticePoints, ∀ n : Fin k → ℕ,
      wt (p + ∑ j, (n j : ℤ) • C.gens j) = wt p * ∏ j, stepWt j ^ n j) :
    (∏ j : Fin k,
        (1 - MvPowerSeries.C (stepWt j) * MvPowerSeries.monomial (toExp (stepDeg j)) 1)) *
      weightedIntPointSeries C.latticePoints deg wt =
    ∑ p ∈ C.parLatticeFinset,
      MvPowerSeries.C (wt p) * MvPowerSeries.monomial (toExp (deg p)) 1 := by
  rw [← C.tiledSet_parLatticePoints]
  exact C.prod_one_sub_mul_weightedIntPointSeries_tiledSet Set.Subset.rfl
    C.finite_parLatticePoints hstep hdeg hwt

/-- **Even parity-filtered rational generating function**: when every generator of `C` has even
`i`-th coordinate, multiplying the weighted integer-point series of
`{m ∈ C.latticePoints | Even (m i)}` by `∏ j, (1 - stepWt j * z^{stepDeg j})` yields the sum over
the even fundamental parallelepiped lattice points. -/
theorem prod_one_sub_mul_weightedIntPointSeries_even
    (C : HalfOpenSimplicialCone d k) {i : Fin d}
    (heven : ∀ j, Even (C.gens j i))
    {deg : (Fin d → ℤ) → (Fin r → ℕ)} {wt : (Fin d → ℤ) → R}
    {stepDeg : Fin k → Fin r → ℕ} {stepWt : Fin k → R}
    (hstep : ∀ j, stepDeg j ≠ 0)
    (hdeg : ∀ p ∈ C.parLatticePoints, ∀ n : Fin k → ℕ,
      deg (p + ∑ j, (n j : ℤ) • C.gens j) = deg p + ∑ j, n j • stepDeg j)
    (hwt : ∀ p ∈ C.parLatticePoints, ∀ n : Fin k → ℕ,
      wt (p + ∑ j, (n j : ℤ) • C.gens j) = wt p * ∏ j, stepWt j ^ n j) :
    let hPfin : ({p ∈ C.parLatticePoints | Even (p i)}).Finite :=
      C.finite_parLatticePoints.subset fun _ h ↦ h.1
    (∏ j : Fin k,
        (1 - MvPowerSeries.C (stepWt j) * MvPowerSeries.monomial (toExp (stepDeg j)) 1)) *
      weightedIntPointSeries {m ∈ C.latticePoints | Even (m i)} deg wt =
    ∑ p ∈ hPfin.toFinset,
      MvPowerSeries.C (wt p) * MvPowerSeries.monomial (toExp (deg p)) 1 := by
  intro hPfin
  rw [C.latticePoints_even_eq_tiledSet heven]
  exact C.prod_one_sub_mul_weightedIntPointSeries_tiledSet
    (P := {p ∈ C.parLatticePoints | Even (p i)}) (fun _ h ↦ h.1) hPfin hstep
    (fun p hp n ↦ hdeg p hp.1 n) (fun p hp n ↦ hwt p hp.1 n)

/-- **Odd parity-filtered rational generating function**: when every generator of `C` has even
`i`-th coordinate, multiplying the weighted integer-point series of
`{m ∈ C.latticePoints | Odd (m i)}` by `∏ j, (1 - stepWt j * z^{stepDeg j})` yields the sum over
the odd fundamental parallelepiped lattice points. -/
theorem prod_one_sub_mul_weightedIntPointSeries_odd
    (C : HalfOpenSimplicialCone d k) {i : Fin d}
    (heven : ∀ j, Even (C.gens j i))
    {deg : (Fin d → ℤ) → (Fin r → ℕ)} {wt : (Fin d → ℤ) → R}
    {stepDeg : Fin k → Fin r → ℕ} {stepWt : Fin k → R}
    (hstep : ∀ j, stepDeg j ≠ 0)
    (hdeg : ∀ p ∈ C.parLatticePoints, ∀ n : Fin k → ℕ,
      deg (p + ∑ j, (n j : ℤ) • C.gens j) = deg p + ∑ j, n j • stepDeg j)
    (hwt : ∀ p ∈ C.parLatticePoints, ∀ n : Fin k → ℕ,
      wt (p + ∑ j, (n j : ℤ) • C.gens j) = wt p * ∏ j, stepWt j ^ n j) :
    let hPfin : ({p ∈ C.parLatticePoints | Odd (p i)}).Finite :=
      C.finite_parLatticePoints.subset fun _ h ↦ h.1
    (∏ j : Fin k,
        (1 - MvPowerSeries.C (stepWt j) * MvPowerSeries.monomial (toExp (stepDeg j)) 1)) *
      weightedIntPointSeries {m ∈ C.latticePoints | Odd (m i)} deg wt =
    ∑ p ∈ hPfin.toFinset,
      MvPowerSeries.C (wt p) * MvPowerSeries.monomial (toExp (deg p)) 1 := by
  intro hPfin
  rw [C.latticePoints_odd_eq_tiledSet heven]
  exact C.prod_one_sub_mul_weightedIntPointSeries_tiledSet
    (P := {p ∈ C.parLatticePoints | Odd (p i)}) (fun _ h ↦ h.1) hPfin hstep
    (fun p hp n ↦ hdeg p hp.1 n) (fun p hp n ↦ hwt p hp.1 n)

end RationalGF

end HalfOpenSimplicialCone

/-! ### 4. Standard unweighted integer-point transform on `ℕ^d` -/

section UnweightedIPT

variable {d k : ℕ} {R : Type*} [CommRing R]

/-- The **standard unweighted integer-point transform** `σ_S(z) = ∑_{m ∈ S} z^m` in
`MvPowerSeries (Fin d) R` for a subset `S ⊆ ℤ^d` (interpreting coordinates via `Int.toNat`, which
is faithful whenever `∀ m ∈ S, ∀ i, 0 ≤ m i`). -/
@[expose]
noncomputable def intPointTransform (S : Set (Fin d → ℤ)) : MvPowerSeries (Fin d) R :=
  weightedIntPointSeries S (fun m i ↦ (m i).toNat) (fun _ ↦ (1 : R))

/-- Definitional unfolding of `intPointTransform`. -/
theorem intPointTransform_def (S : Set (Fin d → ℤ)) :
    (intPointTransform S : MvPowerSeries (Fin d) R) =
      weightedIntPointSeries S (fun m i ↦ (m i).toNat) (fun _ ↦ (1 : R)) := rfl

/-- **Standard unweighted Beck–Sanyal rational identity** `σ_C(z) * ∏ (1 - z^{v_j}) = σ_{Π(C)}(z)`
for a half-open simplicial cone whose fundamental parallelepiped lattice points and ray generators
lie in the nonnegative orthant `ℕ^d` (with nonzero generators). -/
theorem HalfOpenSimplicialCone.prod_one_sub_mul_intPointTransform_cone
    (C : HalfOpenSimplicialCone d k)
    (hpar : ∀ p ∈ C.parLatticePoints, ∀ i, 0 ≤ p i)
    (hgen : ∀ j i, 0 ≤ C.gens j i) :
    (∏ j : Fin k,
        (1 - MvPowerSeries.monomial (toExp fun i ↦ (C.gens j i).toNat) (1 : R))) *
      intPointTransform C.latticePoints =
    intPointTransform C.parLatticePoints := by
  have hstep : ∀ j : Fin k, (fun i ↦ (C.gens j i).toNat) ≠ 0 := by
    intro j h0
    have hgen0 : C.genReal j = 0 := by
      ext i
      have hi : (C.gens j i).toNat = 0 := congrFun h0 i
      have hge : 0 ≤ C.gens j i := hgen j i
      have hzi : C.gens j i = 0 := by omega
      simp [genReal_apply, hzi]
    exact C.linearIndependent_genReal.ne_zero j hgen0
  have hdeg : ∀ p ∈ C.parLatticePoints, ∀ n : Fin k → ℕ,
      (fun i ↦ ((p + ∑ j, (n j : ℤ) • C.gens j) i).toNat) =
        (fun i ↦ (p i).toNat) + ∑ j, n j • fun i ↦ (C.gens j i).toNat := by
    intro p hp n
    ext i
    have hsum_nn : 0 ≤ (∑ j : Fin k, (n j : ℤ) • C.gens j) i := by
      rw [Finset.sum_apply]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hgen j i)
    have hcast : (((p + ∑ j, (n j : ℤ) • C.gens j) i).toNat : ℤ) =
        ((p i).toNat : ℤ) + ((∑ j : Fin k, n j • fun i' ↦ (C.gens j i').toNat) i : ℤ) := by
      simp only [Pi.add_apply]
      rw [Int.toNat_of_nonneg (add_nonneg (hpar p hp i) hsum_nn),
        Int.toNat_of_nonneg (hpar p hp i)]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_sum, Nat.cast_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Int.toNat_of_nonneg (hgen j i)]
    exact_mod_cast hcast
  have hmain := C.prod_one_sub_mul_weightedIntPointSeries_cone (R := R)
    (deg := fun m i ↦ (m i).toNat) (wt := fun _ ↦ (1 : R))
    (stepDeg := fun j i ↦ (C.gens j i).toNat) (stepWt := fun _ ↦ (1 : R))
    hstep hdeg (fun _ _ _ ↦ by simp)
  simp only [map_one, one_mul] at hmain
  rw [intPointTransform_def, intPointTransform_def, hmain,
    weightedIntPointSeries_of_finite C.finite_parLatticePoints]
  simp [parLatticeFinset_def]

end UnweightedIPT

/-! ### 5. Unit helpers and univariate `MvPowerSeries (Fin 1) R ≃+* PowerSeries R` bridge -/

section UnitsAndUnivariate

variable {σ R : Type*} [CommRing R]

/-- For any nonzero exponent `e : σ →₀ ℕ` and scalar `c : R`, the series
`1 - C c * monomial e 1` is a unit in `MvPowerSeries σ R` (its constant coefficient is `1`). -/
theorem isUnit_one_sub_C_mul_monomial {e : σ →₀ ℕ} (he : e ≠ 0) (c : R) :
    IsUnit (1 - MvPowerSeries.C c * MvPowerSeries.monomial e (1 : R)) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, map_mul,
    MvPowerSeries.constantCoeff_C, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    MvPowerSeries.coeff_monomial_ne he.symm, mul_zero, sub_zero]
  exact isUnit_one

/-- Any finite product of factors `1 - C (c j) * monomial (e j) 1` with nonzero exponents `e j ≠ 0`
is a unit in `MvPowerSeries σ R`. -/
theorem isUnit_prod_one_sub {ι : Type*} (s : Finset ι) (c : ι → R) (e : ι → σ →₀ ℕ)
    (he : ∀ j ∈ s, e j ≠ 0) :
    IsUnit (∏ j ∈ s, (1 - MvPowerSeries.C (c j) * MvPowerSeries.monomial (e j) (1 : R))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    exact (isUnit_one_sub_C_mul_monomial (he a (Finset.mem_insert_self a t)) (c a)).mul
      (ih fun j hj ↦ he j (Finset.mem_insert_of_mem hj))

variable (R) in
/-- Canonical ring isomorphism `MvPowerSeries (Fin 1) R ≃+* PowerSeries R` induced by the unique
bijection `Fin 1 ≃ Unit`. -/
@[expose]
noncomputable def mvPowerSeriesFinOneEquiv :
    MvPowerSeries (Fin 1) R ≃+* PowerSeries R :=
  (MvPowerSeries.renameEquiv R (Equiv.ofUnique (Fin 1) Unit)).toRingEquiv

@[simp]
theorem coeff_mvPowerSeriesFinOneEquiv (f : MvPowerSeries (Fin 1) R) (n : ℕ) :
    PowerSeries.coeff n (mvPowerSeriesFinOneEquiv R f) =
      MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) n) f := by
  classical
  change MvPowerSeries.coeff (Finsupp.single () n)
      (MvPowerSeries.rename (Equiv.ofUnique (Fin 1) Unit) f) = _
  rw [MvPowerSeries.coeff_rename]
  have hsingle : Finsupp.mapDomain (Equiv.ofUnique (Fin 1) Unit)
      (Finsupp.single (0 : Fin 1) n) = Finsupp.single () n :=
    Finsupp.mapDomain_single
  refine Finset.sum_eq_single_of_mem (Finsupp.single (0 : Fin 1) n)
    (by simp [hsingle]) (fun x hx hne ↦ absurd
      (Finsupp.mapDomain_injective (Equiv.ofUnique (Fin 1) Unit).injective
        ((by simpa using hx : Finsupp.mapDomain _ x = _).trans hsingle.symm)) hne)

@[simp]
theorem mvPowerSeriesFinOneEquiv_monomial (n : ℕ) (a : R) :
    mvPowerSeriesFinOneEquiv R (MvPowerSeries.monomial (Finsupp.single (0 : Fin 1) n) a) =
      PowerSeries.monomial n a := by
  ext m
  rw [coeff_mvPowerSeriesFinOneEquiv, MvPowerSeries.coeff_monomial, PowerSeries.coeff_monomial]
  have hiff : Finsupp.single (0 : Fin 1) m = Finsupp.single (0 : Fin 1) n ↔ m = n :=
    ⟨fun h ↦ by simpa using DFunLike.congr_fun h 0, fun h ↦ by rw [h]⟩
  simp [hiff]

@[simp]
theorem mvPowerSeriesFinOneEquiv_C (a : R) :
    mvPowerSeriesFinOneEquiv R (MvPowerSeries.C a) = PowerSeries.C a := by
  ext m; rw [coeff_mvPowerSeriesFinOneEquiv, MvPowerSeries.coeff_C, PowerSeries.coeff_C]
  have hiff : Finsupp.single (0 : Fin 1) m = 0 ↔ m = 0 :=
    ⟨fun h ↦ by simpa using DFunLike.congr_fun h 0, fun h ↦ by simp [h]⟩
  simp [hiff]

end UnitsAndUnivariate

end Convex
