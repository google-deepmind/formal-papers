module

public import PaperLib.LinearAlgebra.CliffordAlgebra.BerezinIntegral
public import PaperLib.LinearAlgebra.Determinant.Pfaffian
public import PaperLib.LinearAlgebra.ExteriorAlgebra.KunnethIntegration
public import Mathlib.Data.Finset.NoncommProd
public import TauCeti.Data.Fin.Sum
public import TauCeti.LinearAlgebra.ExteriorPower.Basic

import PaperLib.LinearAlgebra.ExteriorAlgebra.EulerDerivation
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Basis.Prod
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Berezin Gaussian Integrals: Pfaffian and Determinant Laws

Over an arbitrary commutative ring `R` and `R`-module `M`, this module develops characteristic-free
and rational Grassmann/Berezin Gaussian integral identities evaluating quadratic exterior and
Clifford exponentials to Pfaffians and determinants.

## Main declarations

- `ExteriorAlgebra.pairBilinElement`, `ExteriorAlgebra.exteriorPairExp`,
  `ExteriorAlgebra.exteriorPairExp_add`, `ExteriorAlgebra.isUnit_exteriorPairExp`,
  `ExteriorAlgebra.topIntegral_exteriorPairExp_eq_pfaffian`
- `ExteriorAlgebra.truncExp`, `ExteriorAlgebra.truncExp_sum_eq_noncommProd`,
  `ExteriorAlgebra.topIntegral_truncExp_pairBilin_eq_pfaffian`,
  `ExteriorAlgebra.topIntegral_truncExp_half_pairBilin_eq_pfaffian`,
  `ExteriorAlgebra.topIntegral_truncExp_neg_half_pairBilin_eq_pfaffian_neg`,
  `ExteriorAlgebra.topIntegral_truncExp_pairBilin_eq_zero_of_odd`
- `CliffordAlgebra.berezinIntegral_truncExp_pairBilin_eq_pfaffian`,
  `CliffordAlgebra.berezinIntegral_truncExp_pairBilin_eq_zero_of_odd`
- `ExteriorAlgebra.interleavedProdBasis`, `ExteriorAlgebra.bivariateBilinElement`,
  `ExteriorAlgebra.topIntegral_noncommProd_bivariate_eq_det`,
  `ExteriorAlgebra.topIntegral_bivariateExp_eq_det`,
  `ExteriorAlgebra.topIntegral_truncExp_smul_bivariate_eq_det`,
  `ExteriorAlgebra.topIntegral_truncExp_bivariate_eq_det`,
  `ExteriorAlgebra.topIntegral_truncExp_neg_bivariate_eq_det`
- `ExteriorAlgebra.exists_topIntegral_exteriorPairExp_fin_four_ne_zero`,
  `ExteriorAlgebra.exists_topIntegral_truncExp_pairBilin_fin_three_eq_zero`,
  `ExteriorAlgebra.exists_singular_bivariate_topIntegral_eq_zero`

All declarations use standard Lean axioms.

## References

* Masoud Khalkhali, Nathan Pagliaroli, Luuk S. Verhoeven, *Large N limit of fuzzy geometries
  coupled to fermions*, arXiv:2405.05056 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace ExteriorAlgebra

section AlternatingPairExp

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private lemma commute_of_mem_two (x y : ExteriorAlgebra R M) (hx : x ∈ ⋀[R]^2 M) :
    Commute x y :=
  commute_of_mem_exteriorPower_even (by decide : Even 2) hx y

/-- Pairwise commutation of `1 + f i` whenever every `f i` has exterior degree `2`. -/
theorem pairwise_commute_one_add_of_mem_exteriorPower_two {ι : Type*}
    (f : ι → ExteriorAlgebra R M) (hf : ∀ i, f i ∈ ⋀[R]^2 M) :
    (Set.univ : Set ι).Pairwise (Function.onFun Commute fun i ↦ 1 + f i) :=
  fun i _ _ _ _ ↦ (Commute.one_left _).add_left (commute_of_mem_two (f i) _ (hf i))

/-- Pairwise commutation of `f i` whenever every `f i` has exterior degree `2`. -/
theorem pairwise_commute_of_mem_exteriorPower_two {ι : Type*}
    (f : ι → ExteriorAlgebra R M) (hf : ∀ i, f i ∈ ⋀[R]^2 M) :
    (Set.univ : Set ι).Pairwise (Function.onFun Commute f) :=
  fun i _ j _ _ ↦ commute_of_mem_two (f i) (f j) (hf i)

/-- The **bilinear Grassmann quadratic element** attached to a finite ordered basis
`b : Module.Basis (Fin n) R M` and an `n × n` matrix `A : Matrix (Fin n) (Fin n) R`,
defined by `∑ i, ∑ j, A i j • (ι R (b i) * ι R (b j))`. -/
noncomputable def pairBilinElement {n : ℕ} (b : Module.Basis (Fin n) R M)
    (A : Matrix (Fin n) (Fin n) R) : ExteriorAlgebra R M :=
  ∑ i : Fin n, ∑ j : Fin n, A i j • (ι R (b i) * ι R (b j))

/-- Definitional unfolding of `ExteriorAlgebra.pairBilinElement`. -/
theorem pairBilinElement_def {n : ℕ} (b : Module.Basis (Fin n) R M)
    (A : Matrix (Fin n) (Fin n) R) :
    pairBilinElement b A =
      ∑ i : Fin n, ∑ j : Fin n, A i j • (ι R (b i) * ι R (b j)) := by
  rfl

/-- `pairBilinElement b 0 = 0`. -/
@[simp, grind =]
theorem pairBilinElement_zero {n : ℕ} (b : Module.Basis (Fin n) R M) :
    pairBilinElement b (0 : Matrix (Fin n) (Fin n) R) = 0 := by
  simp [pairBilinElement_def]

/-- Additivity of `pairBilinElement` in the matrix argument. -/
theorem pairBilinElement_add {n : ℕ} (b : Module.Basis (Fin n) R M)
    (A B : Matrix (Fin n) (Fin n) R) :
    pairBilinElement b (A + B) = pairBilinElement b A + pairBilinElement b B := by
  simp only [pairBilinElement_def, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `pairBilinElement` in the matrix argument. -/
@[simp, grind =]
theorem pairBilinElement_smul {n : ℕ} (b : Module.Basis (Fin n) R M)
    (c : R) (A : Matrix (Fin n) (Fin n) R) :
    pairBilinElement b (c • A) = c • pairBilinElement b A := by
  simp only [pairBilinElement_def, Matrix.smul_apply, smul_eq_mul, ← smul_smul,
    ← Finset.smul_sum]

/-- `pairBilinElement b A` is homogeneous of exterior degree `2`. -/
theorem pairBilinElement_mem_exteriorPower_two {n : ℕ} (b : Module.Basis (Fin n) R M)
    (A : Matrix (Fin n) (Fin n) R) :
    pairBilinElement b A ∈ ⋀[R]^2 M :=
  Submodule.sum_mem _ fun _ _ ↦ Submodule.sum_mem _ fun _ _ ↦
    Submodule.smul_mem _ _ (TauCeti.ExteriorAlgebra.ι_mul_ι_mem_exteriorPower_two _ _)

/-- Functoriality of `pairBilinElement` under a linear map sending basis `b₁` to `b₂`. -/
theorem map_pairBilinElement {N : Type*} [AddCommGroup N] [Module R N] {n : ℕ}
    (b₁ : Module.Basis (Fin n) R M) (b₂ : Module.Basis (Fin n) R N)
    (f : M →ₗ[R] N) (hf : ∀ i, f (b₁ i) = b₂ i) (A : Matrix (Fin n) (Fin n) R) :
    map f (pairBilinElement b₁ A) = pairBilinElement b₂ A := by
  simp only [pairBilinElement_def, map_sum, map_smul, map_mul, map_apply_ι, hf]

/-- For every alternating matrix `A`, `pairBilinElement b A` equals twice the strict
upper-triangular sum `∑ p : {p : Fin n × Fin n // p.1 < p.2}, A p.1.1 p.1.2 • ...`. -/
theorem pairBilinElement_eq_two_smul_sum_of_isAlternating {n : ℕ}
    (b : Module.Basis (Fin n) R M) {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsAlternating) :
    pairBilinElement b A =
      (2 : R) • ∑ p : {p : Fin n × Fin n // p.1 < p.2},
        A p.val.1 p.val.2 • (ι R (b p.val.1) * ι R (b p.val.2)) := by
  classical
  have hsplit :
      (∑ i : Fin n, ∑ j : Fin n, A i j • (ι R (b i) * ι R (b j))) =
        (∑ p : Fin n × Fin n with p.1 < p.2,
          A p.1 p.2 • (ι R (b p.1) * ι R (b p.2))) +
        (∑ p : Fin n × Fin n with p.2 < p.1,
          A p.1 p.2 • (ι R (b p.1) * ι R (b p.2))) := by
    rw [← Fintype.sum_prod_type']
    have hdisj :
        Disjoint (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2))
          (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1)) := by
      rw [Finset.disjoint_filter]
      intro ⟨i, j⟩ _ h1 h2
      exact lt_asymm h1 h2
    rw [← Finset.sum_union hdisj]
    refine (Finset.sum_subset (Finset.subset_univ _) fun ⟨i, j⟩ _ hnot ↦ ?_).symm
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
      not_lt] at hnot
    obtain rfl : i = j := le_antisymm hnot.2 hnot.1
    rw [ι_sq_zero, smul_zero]
  have hlow :
      (∑ p : Fin n × Fin n with p.2 < p.1,
        A p.1 p.2 • (ι R (b p.1) * ι R (b p.2))) =
      ∑ p : Fin n × Fin n with p.1 < p.2,
        A p.1 p.2 • (ι R (b p.1) * ι R (b p.2)) := by
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) (fun _ hp ↦ by simpa using hp)
      (fun _ _ _ _ h ↦ by ext <;> simp_all [Prod.ext_iff])
      (fun q hq ↦ ⟨(q.2, q.1), by simpa using hq, by ext <;> rfl⟩) fun ⟨i, j⟩ _ ↦ ?_
    have hskew : A i j = -A j i := by
      have h := congrFun (congrFun hA.transpose_eq_neg j) i
      simpa [Matrix.transpose_apply] using h
    have hswap : ι R (b i) * ι R (b j) = -(ι R (b j) * ι R (b i)) :=
      eq_neg_of_add_eq_zero_left (ι_add_mul_swap (b i) (b j))
    rw [hskew, hswap, neg_smul, smul_neg, neg_neg]
  rw [pairBilinElement_def, hsplit, hlow, ← two_smul R]
  congr 1
  refine Finset.sum_bij (fun p hp ↦ ⟨p, (Finset.mem_filter.mp hp).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun p _ ↦ ⟨p.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.property⟩, rfl⟩)
    (fun _ _ ↦ rfl)

/-- The **characteristic-free Grassmann exponential** `∏_{i < j} (1 + A_{i,j} θ_i θ_j)` of an
`n × n` matrix `A` with respect to a finite ordered basis `b : Module.Basis (Fin n) R M`. -/
noncomputable def exteriorPairExp {n : ℕ} (b : Module.Basis (Fin n) R M)
    (A : Matrix (Fin n) (Fin n) R) : ExteriorAlgebra R M :=
  (Finset.univ : Finset {p : Fin n × Fin n // p.1 < p.2}).noncommProd
    (fun p ↦ 1 + A p.val.1 p.val.2 • (ι R (b p.val.1) * ι R (b p.val.2)))
    ((pairwise_commute_one_add_of_mem_exteriorPower_two
      (fun p : {p : Fin n × Fin n // p.1 < p.2} ↦
        A p.val.1 p.val.2 • (ι R (b p.val.1) * ι R (b p.val.2)))
      fun _p ↦ Submodule.smul_mem _ _
        (TauCeti.ExteriorAlgebra.ι_mul_ι_mem_exteriorPower_two _ _)).mono
      (Set.subset_univ _))

/-- Definitional unfolding of `ExteriorAlgebra.exteriorPairExp`. -/
theorem exteriorPairExp_def {n : ℕ} (b : Module.Basis (Fin n) R M)
    (A : Matrix (Fin n) (Fin n) R) :
    exteriorPairExp b A =
      (Finset.univ : Finset {p : Fin n × Fin n // p.1 < p.2}).noncommProd
        (fun p ↦ 1 + A p.val.1 p.val.2 • (ι R (b p.val.1) * ι R (b p.val.2)))
        ((pairwise_commute_one_add_of_mem_exteriorPower_two
          (fun p : {p : Fin n × Fin n // p.1 < p.2} ↦
            A p.val.1 p.val.2 • (ι R (b p.val.1) * ι R (b p.val.2)))
          fun _p ↦ Submodule.smul_mem _ _
            (TauCeti.ExteriorAlgebra.ι_mul_ι_mem_exteriorPower_two _ _)).mono
          (Set.subset_univ _)) := by
  rfl

/-- `exteriorPairExp b 0 = 1`. -/
@[simp, grind =]
theorem exteriorPairExp_zero {n : ℕ} (b : Module.Basis (Fin n) R M) :
    exteriorPairExp b (0 : Matrix (Fin n) (Fin n) R) = 1 := by
  rw [exteriorPairExp_def]
  have hconst : ∀ p ∈ (Finset.univ : Finset {p : Fin n × Fin n // p.1 < p.2}),
      (1 : ExteriorAlgebra R M) +
        (0 : Matrix (Fin n) (Fin n) R) p.val.1 p.val.2 • (ι R (b p.val.1) * ι R (b p.val.2)) =
            1 := by
    intro p _; simp
  rw [Finset.noncommProd_eq_pow_card _ _ _ 1 hconst, one_pow]

/-- `exteriorPairExp b A` has even Clifford/exterior parity (`∈ evenOdd 0 0`). -/
theorem exteriorPairExp_mem_evenOdd_zero {n : ℕ} (b : Module.Basis (Fin n) R M)
    (A : Matrix (Fin n) (Fin n) R) :
    exteriorPairExp b A ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) 0 := by
  rw [exteriorPairExp_def]
  refine Finset.noncommProd_induction _ _ _ _ (fun _ _ ha hb ↦ ?_)
    (SetLike.one_mem_graded _) (fun p _ ↦ ?_)
  · simpa only [zero_add] using
      CliffordAlgebra.evenOdd_mul_le (0 : QuadraticForm R M) 0 0 (Submodule.mul_mem_mul ha hb)
  · refine add_mem (SetLike.one_mem_graded _) (Submodule.smul_mem _ _ ?_)
    have h1 : ι R (b p.val.1) ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) 1 :=
      CliffordAlgebra.ι_mem_evenOdd_one (0 : QuadraticForm R M) (b p.val.1)
    have h2 : ι R (b p.val.2) ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) 1 :=
      CliffordAlgebra.ι_mem_evenOdd_one (0 : QuadraticForm R M) (b p.val.2)
    have hm : ι R (b p.val.1) * ι R (b p.val.2) ∈
        CliffordAlgebra.evenOdd (0 : QuadraticForm R M) (1 + 1) :=
      CliffordAlgebra.evenOdd_mul_le (0 : QuadraticForm R M) 1 1 (Submodule.mul_mem_mul h1 h2)
    have h11 : (1 + 1 : ZMod 2) = 0 := by decide
    rwa [h11] at hm

/-- Exponential multiplication law
`exteriorPairExp b (A + B) = exteriorPairExp b A * exteriorPairExp b B`
over any commutative ring `R`. -/
theorem exteriorPairExp_add {n : ℕ} (b : Module.Basis (Fin n) R M)
    (A B : Matrix (Fin n) (Fin n) R) :
    exteriorPairExp b (A + B) = exteriorPairExp b A * exteriorPairExp b B := by
  rw [exteriorPairExp_def, exteriorPairExp_def, exteriorPairExp_def]
  let f : {p : Fin n × Fin n // p.1 < p.2} → ExteriorAlgebra R M :=
    fun p ↦ 1 + A p.val.1 p.val.2 • (ι R (b p.val.1) * ι R (b p.val.2))
  let g : {p : Fin n × Fin n // p.1 < p.2} → ExteriorAlgebra R M :=
    fun p ↦ 1 + B p.val.1 p.val.2 • (ι R (b p.val.1) * ι R (b p.val.2))
  have hfg : ∀ p, (1 + (A + B) p.val.1 p.val.2 • (ι R (b p.val.1) * ι R (b p.val.2))) =
      f p * g p := by
    intro p
    dsimp only [f, g]
    have hsq :
        (A p.val.1 p.val.2 • (ι R (b p.val.1) * ι R (b p.val.2))) *
          (B p.val.1 p.val.2 • (ι R (b p.val.1) * ι R (b p.val.2))) = 0 := by
      rw [smul_mul_smul_comm, TauCeti.ExteriorAlgebra.ι_mul_ι_mul_self_eq_zero, smul_zero]
    rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hsq, add_zero, add_assoc]
    congr 1
    rw [Matrix.add_apply, add_smul, add_comm]
  have hc_ff : (↑(Finset.univ : Finset {p : Fin n × Fin n // p.1 < p.2}) :
      Set {p : Fin n × Fin n // p.1 < p.2}).Pairwise (Function.onFun Commute f) :=
    (pairwise_commute_one_add_of_mem_exteriorPower_two _ fun _ ↦ Submodule.smul_mem _ _
      (TauCeti.ExteriorAlgebra.ι_mul_ι_mem_exteriorPower_two _ _)).mono (Set.subset_univ _)
  have hc_gg : (↑(Finset.univ : Finset {p : Fin n × Fin n // p.1 < p.2}) :
      Set {p : Fin n × Fin n // p.1 < p.2}).Pairwise (Function.onFun Commute g) :=
    (pairwise_commute_one_add_of_mem_exteriorPower_two _ fun _ ↦ Submodule.smul_mem _ _
      (TauCeti.ExteriorAlgebra.ι_mul_ι_mem_exteriorPower_two _ _)).mono (Set.subset_univ _)
  have hc_gf : (↑(Finset.univ : Finset {p : Fin n × Fin n // p.1 < p.2}) :
      Set {p : Fin n × Fin n // p.1 < p.2}).Pairwise (fun x y ↦ Commute (g x) (f y)) :=
    fun x _ _ _ _ ↦ (Commute.one_left _).add_left
      (commute_of_mem_two _ _ (Submodule.smul_mem _ _
        (TauCeti.ExteriorAlgebra.ι_mul_ι_mem_exteriorPower_two _ _)))
  rw [Finset.noncommProd_congr rfl (fun p _ ↦ hfg p)]
  exact Finset.noncommProd_mul_distrib f g hc_ff hc_gg hc_gf

/-- `exteriorPairExp b A` is always a unit in `ExteriorAlgebra R M`, with explicit inverse
`exteriorPairExp b (-A)`. -/
theorem isUnit_exteriorPairExp {n : ℕ} (b : Module.Basis (Fin n) R M)
    (A : Matrix (Fin n) (Fin n) R) :
    IsUnit (exteriorPairExp b A) := by
  refine ⟨⟨exteriorPairExp b A, exteriorPairExp b (-A), ?_, ?_⟩, rfl⟩
  · rw [← exteriorPairExp_add, add_neg_cancel, exteriorPairExp_zero]
  · rw [← exteriorPairExp_add, neg_add_cancel, exteriorPairExp_zero]

/-- Functoriality of `exteriorPairExp` under a linear map sending basis `b₁` to `b₂`. -/
theorem map_exteriorPairExp {N : Type*} [AddCommGroup N] [Module R N] {n : ℕ}
    (b₁ : Module.Basis (Fin n) R M) (b₂ : Module.Basis (Fin n) R N)
    (f : M →ₗ[R] N) (hf : ∀ i, f (b₁ i) = b₂ i) (A : Matrix (Fin n) (Fin n) R) :
    map f (exteriorPairExp b₁ A) = exteriorPairExp b₂ A := by
  rw [exteriorPairExp_def, exteriorPairExp_def, Finset.map_noncommProd]
  refine Finset.noncommProd_congr rfl (fun p _ ↦ ?_) _
  simp only [map_add, map_one, map_smul, map_mul, map_apply_ι, hf]

private lemma basis_exteriorAlgebra_univ {n : ℕ} (b : Module.Basis (Fin n) R M) :
    b.ExteriorAlgebra Finset.univ = (List.ofFn fun i : Fin n ↦ ι R (b i)).prod := by
  rw [b.exteriorAlgebra_eq_prod_map_sort, Fin.sort_univ, List.map_map, ← List.ofFn_eq_map]
  rfl

private lemma topIntegral_map_of_basis_eq {N : Type*} [AddCommGroup N] [Module R N] {n : ℕ}
    (b₁ : Module.Basis (Fin n) R M) (b₂ : Module.Basis (Fin n) R N)
    (f : M →ₗ[R] N) (hf : ∀ i, f (b₁ i) = b₂ i) (ω : ExteriorAlgebra R M) :
    b₂.topIntegral (map f ω) = b₁.topIntegral ω := by
  change (b₂.topIntegral ∘ₗ (map f).toLinearMap) ω = b₁.topIntegral ω
  refine LinearMap.congr_fun (b₁.ExteriorAlgebra.ext fun s ↦ ?_) ω
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  by_cases hs : s = Finset.univ
  · subst hs
    have hmap_top :
        map f (b₁.ExteriorAlgebra Finset.univ) = b₂.ExteriorAlgebra Finset.univ := by
      rw [basis_exteriorAlgebra_univ b₁, basis_exteriorAlgebra_univ b₂, map_list_prod,
        List.map_ofFn]
      congr 1; ext i; simp [hf]
    rw [hmap_top, b₂.topIntegral_basis_univ, b₁.topIntegral_basis_univ]
  · have hcard : s.card < n := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hs)
    let sc : Set.powersetCard (Fin n) s.card := Set.powersetCard.ofCard rfl
    have hsc : (sc : Finset (Fin n)) = s := rfl
    have hmem₂ : map f (b₁.ExteriorAlgebra s) ∈ ⋀[R]^s.card N := by
      rw [← hsc, basis_eq_coe_basis b₁ sc, ← exteriorPower.coe_map f]
      exact (exteriorPower.map s.card f (b₁.exteriorPower s.card sc)).property
    rw [b₂.topIntegral_eq_zero_of_mem_exteriorPower_lt hmem₂
        (by simpa only [Fintype.card_fin] using hcard),
      b₁.topIntegral_basis_of_ne hs]

private lemma noncommProd_one_add_of_mul_eq_zero {α : Type*}
    (s : Finset α) (f : α → ExteriorAlgebra R M)
    (hcomm : (s : Set α).Pairwise (Function.onFun Commute fun i ↦ 1 + f i))
    (hmul : ∀ i ∈ s, ∀ j ∈ s, f i * f j = 0) :
    s.noncommProd (fun i ↦ 1 + f i) hcomm = 1 + ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
    have ih' := ih (hcomm.mono (Finset.coe_subset.2 (Finset.subset_insert a t)))
      (fun i hi j hj ↦ hmul i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
    rw [ih', add_mul, one_mul, mul_add, mul_one, Finset.mul_sum]
    have hzero : ∑ i ∈ t, f a * f i = 0 :=
      Finset.sum_eq_zero fun i hi ↦
        hmul a (Finset.mem_insert_self a t) i (Finset.mem_insert_of_mem hi)
    rw [hzero, add_zero, Finset.sum_insert ha]
    abel

private lemma topIntegral_tail_incl {m : ℕ}
    (ω : ExteriorAlgebra R (Fin (2 * m) → R)) :
    let e := Pi.basisFun R (Fin (2 * (m + 1)))
    let e_sub := Pi.basisFun R (Fin (2 * m))
    let incl : (Fin (2 * m) → R) →ₗ[R] (Fin (2 * (m + 1)) → R) :=
      e_sub.constr ℕ fun j ↦ e j.succ.succ
    e.topIntegral (ι R (e 0) * ι R (e 1) * map incl ω) = e_sub.topIntegral ω := by
  intro e e_sub incl
  let F : ExteriorAlgebra R (Fin (2 * m) → R) →ₗ[R] R :=
    e.topIntegral ∘ₗ (LinearMap.mulLeft R (ι R (e 0) * ι R (e 1))) ∘ₗ (map incl).toLinearMap
  change F ω = e_sub.topIntegral ω
  refine LinearMap.congr_fun (e_sub.ExteriorAlgebra.ext fun s ↦ ?_) ω
  simp only [F, LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply]
  by_cases hs : s = Finset.univ
  · subst hs
    have hmap : map incl (e_sub.ExteriorAlgebra Finset.univ) =
        (List.ofFn fun j : Fin (2 * m) ↦ ι R (e j.succ.succ)).prod := by
      rw [basis_exteriorAlgebra_univ e_sub, map_list_prod, List.map_ofFn]
      congr 1
      exact congrArg List.ofFn (funext fun j ↦ by
        dsimp only [incl, Function.comp_apply]
        rw [map_apply_ι, Module.Basis.constr_basis])
    have hprod :
        ι R (e 0) * ι R (e 1) *
          (List.ofFn fun j : Fin (2 * m) ↦ ι R (e j.succ.succ)).prod =
          e.ExteriorAlgebra Finset.univ := by
      rw [basis_exteriorAlgebra_univ e, List.ofFn_succ, List.prod_cons, List.ofFn_succ,
        List.prod_cons, ← mul_assoc]
      rfl
    rw [hmap, hprod, e.topIntegral_basis_univ, e_sub.topIntegral_basis_univ]
  · have hcard : s.card < 2 * m := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hs)
    let sc : Set.powersetCard (Fin (2 * m)) s.card := Set.powersetCard.ofCard rfl
    have hsc : (sc : Finset (Fin (2 * m))) = s := rfl
    have hmem_map : map incl (e_sub.ExteriorAlgebra s) ∈
        ⋀[R]^s.card (Fin (2 * (m + 1)) → R) := by
      rw [← hsc, basis_eq_coe_basis e_sub sc, ← exteriorPower.coe_map incl]
      exact (exteriorPower.map s.card incl (e_sub.exteriorPower s.card sc)).property
    have hmem_tot : ι R (e 0) * ι R (e 1) * map incl (e_sub.ExteriorAlgebra s) ∈
        ⋀[R]^(s.card + 2) (Fin (2 * (m + 1)) → R) := by
      rw [mul_assoc]
      exact TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower (e 0)
        (TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower (e 1) hmem_map)
    rw [e.topIntegral_eq_zero_of_mem_exteriorPower_lt hmem_tot
        (by simpa only [Fintype.card_fin] using by omega),
      e_sub.topIntegral_basis_of_ne hs]

private lemma noncommProd_bij_eq {α β γ : Type*} [Monoid γ]
    (s : Finset α) (t : Finset β) (f : α → γ) (g : β → γ)
    (hf : (s : Set α).Pairwise (Function.onFun Commute f))
    (hg : (t : Set β).Pairwise (Function.onFun Commute g))
    (i : α → β) (hi : ∀ a ∈ s, i a ∈ t)
    (inj : ∀ a₁ ∈ s, ∀ a₂ ∈ s, i a₁ = i a₂ → a₁ = a₂)
    (surj : ∀ b ∈ t, ∃ a ∈ s, i a = b)
    (hfg : ∀ a ∈ s, f a = g (i a)) :
    s.noncommProd f hf = t.noncommProd g hg := by
  classical
  have ht_eq : s.image i = t := by
    ext b; simp only [Finset.mem_image]
    exact ⟨fun ⟨a, ha, hab⟩ ↦ hab ▸ hi a ha, fun hb ↦ surj b hb⟩
  have h_img : ∀ (s : Finset α) (hf' : (s : Set α).Pairwise (Function.onFun Commute f))
      (hg' : ((s.image i : Finset β) : Set β).Pairwise (Function.onFun Commute g)),
      (∀ a₁ ∈ s, ∀ a₂ ∈ s, i a₁ = i a₂ → a₁ = a₂) →
      (∀ a ∈ s, f a = g (i a)) →
      s.noncommProd f hf' = (s.image i).noncommProd g hg' := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro hf' hg' _ _
      exact (Finset.noncommProd_empty _ _).trans
        ((Finset.noncommProd_congr (Finset.image_empty i) (fun _ _ ↦ rfl) hg').trans
          (Finset.noncommProd_empty _ _)).symm
    | @insert a s ha ih =>
      intro hf' hg' hinj' hh'
      have hia : i a ∉ s.image i := fun h ↦ by
        obtain ⟨a', ha', ha'i⟩ := Finset.mem_image.mp h
        exact ha (hinj' a' (Finset.mem_insert_of_mem ha') a (Finset.mem_insert_self a s)
          ha'i ▸ ha')
      have h_ins : (insert a s).image i = insert (i a) (s.image i) := Finset.image_insert i a s
      have hc_ins :
          (↑(insert (i a) (s.image i)) : Set β).Pairwise (Function.onFun Commute g) :=
        h_ins ▸ hg'
      calc
        (insert a s).noncommProd f hf'
            = f a * s.noncommProd f
                (hf'.mono (Finset.coe_subset.2 (Finset.subset_insert a s))) :=
              Finset.noncommProd_insert_of_notMem _ _ _ _ ha
        _ = g (i a) * (s.image i).noncommProd g
              (hc_ins.mono (Finset.coe_subset.2 (Finset.subset_insert (i a) (s.image i)))) := by
              rw [hh' a (Finset.mem_insert_self a s), ih _ _
                (fun x hx y hy ↦ hinj' x (Finset.mem_insert_of_mem hx) y
                  (Finset.mem_insert_of_mem hy))
                (fun x hx ↦ hh' x (Finset.mem_insert_of_mem hx))]
        _ = (insert (i a) (s.image i)).noncommProd g hc_ins :=
              (Finset.noncommProd_insert_of_notMem _ _ _ _ hia).symm
        _ = ((insert a s).image i).noncommProd g hg' :=
              Finset.noncommProd_congr h_ins.symm (fun _ _ ↦ rfl) _
  exact (h_img s hf (ht_eq.symm ▸ hg) inj hfg).trans
    (Finset.noncommProd_congr ht_eq (fun _ _ ↦ rfl) _)

private lemma topIntegral_exteriorPairExp_term {m : ℕ}
    (A : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R) (k : Fin (2 * m + 1)) :
    let e := Pi.basisFun R (Fin (2 * (m + 1)))
    let e_sub := Pi.basisFun R (Fin (2 * m))
    let Pair := {p : Fin (2 * (m + 1)) × Fin (2 * (m + 1)) // p.1 < p.2}
    let u : Pair → ExteriorAlgebra R (Fin (2 * (m + 1)) → R) :=
      fun p ↦ 1 + A p.val.1 p.val.2 • (ι R (e p.val.1) * ι R (e p.val.2))
    let hu : (Set.univ : Set Pair).Pairwise (Function.onFun Commute u) :=
      pairwise_commute_one_add_of_mem_exteriorPower_two _ fun _ ↦
        Submodule.smul_mem _ _ (TauCeti.ExteriorAlgebra.ι_mul_ι_mem_exteriorPower_two _ _)
    let Sp : Finset Pair := Finset.univ.filter (fun p ↦ 0 < p.val.1)
    let fk : Fin (2 * m) → Fin (2 * (m + 1)) := fun j ↦ (k.succAbove j).succ
    e.topIntegral (ι R (e 0) * ι R (e k.succ) * Sp.noncommProd u (hu.mono (Set.subset_univ _))) =
      (-1 : R) ^ (k : ℕ) *
        e_sub.topIntegral (exteriorPairExp e_sub (A.submatrix fk fk)) := by
  intro e e_sub Pair u hu Sp fk
  let Sh : Finset Pair := Sp.filter (fun p ↦ p.val.1 = k.succ ∨ p.val.2 = k.succ)
  let Sm : Finset Pair := Sp.filter (fun p ↦ p.val.1 ≠ k.succ ∧ p.val.2 ≠ k.succ)
  have hdisj_k : Disjoint Sh Sm := by
    rw [Finset.disjoint_filter]
    intro p _ hh hm; rcases hh with h1 | h2 <;> [exact hm.1 h1; exact hm.2 h2]
  have hunion_k : Sh ∪ Sm = Sp := by
    ext p; simp only [Sh, Sm, Finset.mem_union, Finset.mem_filter]; tauto
  have hPplus_k :
      Sp.noncommProd u (hu.mono (Set.subset_univ _)) =
        Sh.noncommProd u (hu.mono (Set.subset_univ _)) *
          Sm.noncommProd u (hu.mono (Set.subset_univ _)) := by
    rw [← hunion_k]; exact Finset.noncommProd_union_of_disjoint hdisj_k u _
  have hkill_Sh :
      ∀ (t : Finset Pair), t ⊆ Sh →
        ι R (e k.succ) * t.noncommProd u (hu.mono (Set.subset_univ _)) = ι R (e k.succ) := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => simp
    | @insert p t hp iht =>
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hp, ← mul_assoc]
      have hpk : p.val.1 = k.succ ∨ p.val.2 = k.succ :=
        (Finset.mem_filter.mp (ht (Finset.mem_insert_self p t))).2
      have hιp : ι R (e k.succ) * u p = ι R (e k.succ) := by
        dsimp only [u]
        rw [mul_add (ι R (e k.succ)), mul_one, mul_smul_comm]
        have hvan : ι R (e k.succ) * (ι R (e p.val.1) * ι R (e p.val.2)) = 0 := by
          rcases hpk with h1 | h2
          · rw [h1, ← mul_assoc, ι_sq_zero, zero_mul]
          · have hswap : ι R (e p.val.1) * ι R (e p.val.2) = -(ι R (e p.val.2) * ι R (e p.val.1)) :=
              eq_neg_of_add_eq_zero_left (ι_add_mul_swap _ _)
            rw [hswap, mul_neg, ← mul_assoc, h2, ι_sq_zero, zero_mul, neg_zero]
        rw [hvan, smul_zero, add_zero]
      rw [hιp]
      exact iht (Finset.Subset.trans (Finset.subset_insert p t) ht)
  have hprod_k :
      ι R (e 0) * ι R (e k.succ) * Sp.noncommProd u (hu.mono (Set.subset_univ _)) =
        ι R (e 0) * ι R (e k.succ) * Sm.noncommProd u (hu.mono (Set.subset_univ _)) := by
    calc
      ι R (e 0) * ι R (e k.succ) * Sp.noncommProd u (hu.mono (Set.subset_univ _))
          = ι R (e 0) * (ι R (e k.succ) * (Sh.noncommProd u _ * Sm.noncommProd u _)) := by
              rw [hPplus_k, mul_assoc]
      _ = ι R (e 0) * ((ι R (e k.succ) * Sh.noncommProd u _) * Sm.noncommProd u _) := by
              rw [mul_assoc (ι R (e k.succ))]
      _ = ι R (e 0) * ι R (e k.succ) * Sm.noncommProd u _ := by
              rw [hkill_Sh Sh Finset.Subset.rfl, mul_assoc]
  let σ : Equiv.Perm (Fin (2 * (m + 1))) := Equiv.Perm.decomposeFin'Symm 0 k.cycleRange.symm
  let Tk : (Fin (2 * (m + 1)) → R) →ₗ[R] (Fin (2 * (m + 1)) → R) :=
    e.constr ℕ (fun i ↦ e (σ i))
  have hσ0 : σ 0 = 0 := Equiv.Perm.decomposeFin'Symm_zero 0 k.cycleRange.symm
  have hσ1 : σ 1 = k.succ := by
    change σ (0 : Fin (2 * m + 1)).succ = k.succ
    dsimp only [σ]
    rw [Equiv.Perm.decomposeFin'Symm_succ, Fin.cycleRange_symm_zero, Fin.succAbove_zero]
  have hσ_succ : ∀ j : Fin (2 * m), σ j.succ.succ = fk j := by
    intro j
    dsimp only [σ, fk]
    rw [Equiv.Perm.decomposeFin'Symm_succ, Fin.cycleRange_symm_succ, Fin.succAbove_zero]
  have hdet_Tk : LinearMap.det Tk = (-1 : R) ^ (k : ℕ) := by
    have h1 : LinearMap.det Tk = e.det (Tk ∘ e) := by rw [e.det_comp, e.det_self, mul_one]
    rw [h1, e.det_apply]
    have hmat : e.toMatrix (Tk ∘ e) =
        (1 : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R).submatrix id σ := by
      ext i j
      simp only [Module.Basis.toMatrix_apply, Function.comp_apply, Tk,
        Module.Basis.constr_basis, Module.Basis.repr_self, Finsupp.single_apply,
        Matrix.submatrix_apply, id_eq, Matrix.one_apply]
    rw [hmat, Matrix.det_permute', Matrix.det_one, mul_one]
    have hsign : σ.sign = (-1 : ℤˣ) ^ (k : ℕ) := by
      dsimp only [σ]
      rw [Equiv.Perm.sign_decomposeFin'Symm, Fin.val_zero, pow_zero, one_mul,
        ← Equiv.Perm.inv_def, Equiv.Perm.sign_inv, Fin.sign_cycleRange]
    rw [hsign]
    simp
  let incl : (Fin (2 * m) → R) →ₗ[R] (Fin (2 * (m + 1)) → R) :=
    e_sub.constr ℕ fun j ↦ e j.succ.succ
  have hfk_strict : StrictMono fk := fun _ _ hab ↦
    Fin.succ_lt_succ_iff.mpr (Fin.succAbove_lt_succAbove_iff.mpr hab)
  have hT0 : Tk (e 0) = e 0 := by dsimp only [Tk]; rw [Module.Basis.constr_basis, hσ0]
  have hT1 : Tk (e 1) = e k.succ := by dsimp only [Tk]; rw [Module.Basis.constr_basis, hσ1]
  have hT_sub : ∀ j : Fin (2 * m), Tk (incl (e_sub j)) = e (fk j) := fun j ↦ by
    dsimp only [incl, Tk]
    rw [Module.Basis.constr_basis, Module.Basis.constr_basis, hσ_succ]
  have hmap_incl :
      map incl (exteriorPairExp e_sub (A.submatrix fk fk)) =
        (Finset.univ : Finset {p : Fin (2 * m) × Fin (2 * m) // p.1 < p.2}).noncommProd
          (fun p : {p : Fin (2 * m) × Fin (2 * m) // p.1 < p.2} ↦
            1 + (A.submatrix fk fk) p.val.1 p.val.2 •
              (ι R (incl (e_sub p.val.1)) * ι R (incl (e_sub p.val.2))))
          ((pairwise_commute_one_add_of_mem_exteriorPower_two _ fun _ ↦
            Submodule.smul_mem _ _
              (TauCeti.ExteriorAlgebra.ι_mul_ι_mem_exteriorPower_two _ _)).mono
            (Set.subset_univ _)) := by
    rw [exteriorPairExp_def, Finset.map_noncommProd]
    refine Finset.noncommProd_congr rfl (fun p _ ↦ ?_) _
    simp only [map_add, map_one, map_smul, map_mul, map_apply_ι]
  have hmap_Tk :
      map Tk (ι R (e 0) * ι R (e 1) * map incl (exteriorPairExp e_sub (A.submatrix fk fk))) =
        ι R (e 0) * ι R (e k.succ) * Sm.noncommProd u (hu.mono (Set.subset_univ _)) := by
    rw [map_mul, map_mul, map_apply_ι, map_apply_ι, hT0, hT1]
    congr 1
    rw [hmap_incl, Finset.map_noncommProd]
    refine noncommProd_bij_eq Finset.univ Sm _ u _ _
      (fun p ↦ ⟨(fk p.val.1, fk p.val.2), hfk_strict p.property⟩) ?_ ?_ ?_ ?_
    · intro p _
      have hne : ∀ j : Fin (2 * m), fk j ≠ k.succ := fun j hj ↦
        Fin.succAbove_ne k j (Fin.succ_inj.mp hj)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_pos _⟩,
        hne p.val.1, hne p.val.2⟩
    · intro p₁ _ p₂ _ h
      have h1 := congrArg (fun q : Pair ↦ q.val.1) h
      have h2 := congrArg (fun q : Pair ↦ q.val.2) h
      exact Subtype.ext (Prod.ext (hfk_strict.injective h1) (hfk_strict.injective h2))
    · intro q hq
      simp only [Sm, Sp, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rcases hq with ⟨hq_pos, hq1, hq2⟩
      have lift_idx : ∀ i : Fin (2 * (m + 1)), 0 < i → i ≠ k.succ →
          ∃ j : Fin (2 * m), fk j = i := by
        intro i hi0 hik
        obtain ⟨i', rfl⟩ := Fin.eq_succ_of_ne_zero (ne_of_gt hi0)
        obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (fun h ↦ hik (congrArg Fin.succ h))
        exact ⟨j, congrArg Fin.succ hj⟩
      obtain ⟨j1, hj1⟩ := lift_idx q.val.1 hq_pos hq1
      obtain ⟨j2, hj2⟩ := lift_idx q.val.2 (lt_trans hq_pos q.property) hq2
      have hj12 : j1 < j2 := hfk_strict.lt_iff_lt.mp (by rw [hj1, hj2]; exact q.property)
      exact ⟨⟨(j1, j2), hj12⟩, Finset.mem_univ _, by apply Subtype.ext; ext <;> simp [hj1, hj2]⟩
    · intro p _
      dsimp only [u]
      simp only [Matrix.submatrix_apply, map_add, map_one, map_smul, map_mul, map_apply_ι]
      rw [hT_sub, hT_sub]
  rw [hprod_k, ← hmap_Tk, e.topIntegral_map, hdet_Tk, topIntegral_tail_incl]

private lemma topIntegral_exteriorPairExp_piBasisFun (m : ℕ) :
    ∀ {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hA : A.IsAlternating),
      (Pi.basisFun R (Fin (2 * m))).topIntegral
          (exteriorPairExp (Pi.basisFun R (Fin (2 * m))) A) =
        hA.pfaffian := by
  induction m with
  | zero =>
    intro A hA
    rw [hA.pfaffian_zero]
    have hempty : IsEmpty {p : Fin (2 * 0) × Fin (2 * 0) // p.1 < p.2} :=
      ⟨fun p ↦ Fin.elim0 p.val.1⟩
    rw [exteriorPairExp_def, Finset.univ_eq_empty, Finset.noncommProd_empty]
    have huniv : (Finset.univ : Finset (Fin (2 * 0))) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun x ↦ Fin.elim0 x
    have h1 : (Pi.basisFun R (Fin (2 * 0))).ExteriorAlgebra Finset.univ = 1 := by
      rw [basis_exteriorAlgebra_univ, List.ofFn_zero, List.prod_nil]
    rw [← h1, (Pi.basisFun R (Fin (2 * 0))).topIntegral_basis_univ]
  | succ m ih =>
    intro A hA
    let e := Pi.basisFun R (Fin (2 * (m + 1)))
    let Pair := {p : Fin (2 * (m + 1)) × Fin (2 * (m + 1)) // p.1 < p.2}
    let u : Pair → ExteriorAlgebra R (Fin (2 * (m + 1)) → R) :=
      fun p ↦ 1 + A p.val.1 p.val.2 • (ι R (e p.val.1) * ι R (e p.val.2))
    have hu_comm : (Set.univ : Set Pair).Pairwise (Function.onFun Commute u) :=
      pairwise_commute_one_add_of_mem_exteriorPower_two _ fun _ ↦ Submodule.smul_mem _ _
        (TauCeti.ExteriorAlgebra.ι_mul_ι_mem_exteriorPower_two _ _)
    let S0 : Finset Pair := Finset.univ.filter (fun p ↦ p.val.1 = 0)
    let Sp : Finset Pair := Finset.univ.filter (fun p ↦ 0 < p.val.1)
    have hdisj : Disjoint S0 Sp := by
      rw [Finset.disjoint_filter]
      intro p _ h0 hp; exact absurd (h0 ▸ hp) (lt_irrefl 0)
    have hunion : S0 ∪ Sp = Finset.univ := by
      ext p
      simp only [S0, Sp, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun _ ↦ trivial, fun _ ↦ (eq_or_lt_of_le (Fin.zero_le p.val.1)).imp_left Eq.symm⟩
    have hexp_split :
        exteriorPairExp e A =
          S0.noncommProd u (hu_comm.mono (Set.subset_univ _)) *
            Sp.noncommProd u (hu_comm.mono (Set.subset_univ _)) := by
      rw [exteriorPairExp_def, ← hunion]; exact Finset.noncommProd_union_of_disjoint hdisj u _
    have hS0_eq :
        S0.noncommProd u (hu_comm.mono (Set.subset_univ _)) =
          1 + ∑ k : Fin (2 * m + 1), A 0 k.succ • (ι R (e 0) * ι R (e k.succ)) := by
      let f0 : Pair → ExteriorAlgebra R (Fin (2 * (m + 1)) → R) :=
        fun p ↦ A p.val.1 p.val.2 • (ι R (e p.val.1) * ι R (e p.val.2))
      have hmul0 : ∀ p ∈ S0, ∀ q ∈ S0, f0 p * f0 q = 0 := by
        intro p hp q hq
        have hp0 : p.val.1 = 0 := (Finset.mem_filter.mp hp).2
        have hq0 : q.val.1 = 0 := (Finset.mem_filter.mp hq).2
        dsimp only [f0]
        rw [hp0, hq0, smul_mul_smul_comm]
        have hswap : ι R (e p.val.2) * ι R (e 0) = -(ι R (e 0) * ι R (e p.val.2)) :=
          eq_neg_of_add_eq_zero_left (ι_add_mul_swap _ _)
        rw [mul_assoc (ι R (e 0)), ← mul_assoc (ι R (e p.val.2)), hswap, neg_mul, mul_neg,
          ← mul_assoc, ← mul_assoc, ι_sq_zero, zero_mul, zero_mul, neg_zero, smul_zero]
      rw [noncommProd_one_add_of_mul_eq_zero S0 f0 _ hmul0]
      congr 1
      refine (Finset.sum_bij (fun k _ ↦ ⟨(0, k.succ), Fin.succ_pos k⟩)
        (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        (fun k₁ _ k₂ _ h ↦ Fin.succ_inj.mp (congrArg (fun p : Pair ↦ p.val.2) h))
        (fun p hp ↦ ?_) (fun _ _ ↦ rfl)).symm
      have hp0 : p.val.1 = 0 := (Finset.mem_filter.mp hp).2
      obtain ⟨k, hk⟩ := Fin.eq_succ_of_ne_zero (ne_of_gt (hp0 ▸ p.property))
      exact ⟨k, Finset.mem_univ _, Subtype.ext (Prod.ext hp0.symm hk.symm)⟩
    let Pplus := Sp.noncommProd u (hu_comm.mono (Set.subset_univ _))
    have hPplus_zero : e.topIntegral Pplus = 0 := by
      let p0 : (Fin (2 * (m + 1)) → R) →ₗ[R] (Fin (2 * (m + 1)) → R) :=
        e.constr ℕ (fun i ↦ if i = 0 then 0 else e i)
      have hp0_det : LinearMap.det p0 = 0 := by
        rw [← mul_one (LinearMap.det p0), ← e.det_self, ← e.det_comp]
        exact e.det.map_coord_zero (i := 0) (by
          dsimp only [Function.comp_apply, p0]; rw [Module.Basis.constr_basis]; simp)
      have hp0_fix : map p0 Pplus = Pplus := by
        dsimp only [Pplus]
        rw [Finset.map_noncommProd]
        refine Finset.noncommProd_congr rfl (fun p hp ↦ ?_) _
        have hp_pos : 0 < p.val.1 := (Finset.mem_filter.mp hp).2
        have h1 : p0 (e p.val.1) = e p.val.1 := by
          dsimp only [p0]
          rw [Module.Basis.constr_basis, ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_of_gt hp_pos))]
        have h2 : p0 (e p.val.2) = e p.val.2 := by
          dsimp only [p0]
          rw [Module.Basis.constr_basis,
            ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_of_gt (lt_trans hp_pos p.property)))]
        simp only [u, map_add, map_one, map_smul, map_mul, map_apply_ι, h1, h2]
      rw [← hp0_fix, e.topIntegral_map p0 Pplus, hp0_det, zero_mul]
    rw [hexp_split, hS0_eq, add_mul, one_mul, Finset.sum_mul, map_add, hPplus_zero, zero_add,
      map_sum, hA.pfaffian_succ]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfk_pf :
        (hA.submatrix (fun j : Fin (2 * m) ↦ (k.succAbove j).succ)).pfaffian =
          (hA.submatrix (fun j : Fin (2 * m) ↦
            Fin.cast (by omega) (k.succAbove j).succ)).pfaffian :=
      (hA.submatrix _).pfaffian_eq_of_eq (hA.submatrix _) rfl fun _ _ ↦ rfl
    have hk_cast : A 0 k.succ = A 0 (Fin.cast (by omega) k.succ) :=
      congrArg (A 0) (Fin.ext rfl)
    rw [smul_mul_assoc, map_smul, smul_eq_mul, topIntegral_exteriorPairExp_term A k,
      ih (hA.submatrix _), hfk_pf, hk_cast]
    ring

/-- **Characteristic-free Pfaffian Berezin Gaussian integral**: for any finite ordered basis
`b : Module.Basis (Fin (2 * m)) R M` over an arbitrary commutative ring `R` and any alternating
matrix `A : Matrix (Fin (2 * m)) (Fin (2 * m)) R`, the top-degree Grassmann integral of
`exteriorPairExp b A` equals the universal divided-power Pfaffian `hA.pfaffian`. -/
theorem topIntegral_exteriorPairExp_eq_pfaffian {m : ℕ}
    (b : Module.Basis (Fin (2 * m)) R M)
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hA : A.IsAlternating) :
    b.topIntegral (exteriorPairExp b A) = hA.pfaffian := by
  let e := Pi.basisFun R (Fin (2 * m))
  let φ : (Fin (2 * m) → R) →ₗ[R] M := b.equivFun.symm.toLinearMap
  have hφ : ∀ i : Fin (2 * m), φ (e i) = b i := fun i ↦ by simp [φ, e]
  rw [← map_exteriorPairExp e b φ hφ A, topIntegral_map_of_basis_eq e b φ hφ,
    topIntegral_exteriorPairExp_piBasisFun m hA]

end AlternatingPairExp

section TruncatedExponential

variable {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]

/-- The **degree-`n` truncated Grassmann exponential**
`exp_≤n(x) = ∑_{k=0}^n (k!)⁻¹ • x^k` in `ExteriorAlgebra R M` over a `ℚ`-algebra `R`. -/
noncomputable def truncExp (n : ℕ) (x : ExteriorAlgebra R M) : ExteriorAlgebra R M :=
  ∑ k ∈ Finset.range (n + 1), algebraMap ℚ R ((k.factorial : ℚ)⁻¹) • x ^ k

/-- Definitional unfolding of `ExteriorAlgebra.truncExp`. -/
theorem truncExp_def (n : ℕ) (x : ExteriorAlgebra R M) :
    truncExp n x =
      ∑ k ∈ Finset.range (n + 1), algebraMap ℚ R ((k.factorial : ℚ)⁻¹) • x ^ k := by
  rfl

/-- `truncExp n 0 = 1`. -/
@[simp, grind =]
theorem truncExp_zero (n : ℕ) : truncExp n (0 : ExteriorAlgebra R M) = 1 := by
  rw [truncExp_def, Finset.sum_range_succ']; simp

/-- `truncExp 0 x = 1`. -/
@[simp, grind =]
theorem truncExp_zero_deg (x : ExteriorAlgebra R M) : truncExp 0 x = 1 := by
  simp [truncExp_def]

/-- Inductive step formula for `ExteriorAlgebra.truncExp`. -/
theorem truncExp_succ (n : ℕ) (x : ExteriorAlgebra R M) :
    truncExp (n + 1) x =
      truncExp n x + algebraMap ℚ R (((n + 1).factorial : ℚ)⁻¹) • x ^ (n + 1) := by
  rw [truncExp_def, truncExp_def, Finset.sum_range_succ]

/-- Functoriality of `truncExp` under `ExteriorAlgebra.map f`. -/
theorem map_truncExp {N : Type*} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)
    (n : ℕ) (x : ExteriorAlgebra R M) :
    map f (truncExp n x) = truncExp n (map f x) := by
  simp only [truncExp_def, map_sum, map_smul, map_pow]

omit [Algebra ℚ R] in
private lemma sum_pow_card_add_one_eq_zero {ι : Type*} (s : Finset ι)
    (f : ι → ExteriorAlgebra R M)
    (hcomm : (s : Set ι).Pairwise (Function.onFun Commute f))
    (hsq : ∀ i ∈ s, f i * f i = 0) :
    (∑ i ∈ s, f i) ^ (s.card + 1) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hc : Commute (f a) (∑ i ∈ t, f i) :=
      Commute.sum_right _ _ _ fun i hi ↦
        hcomm (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hi)
          (fun h ↦ ha (h ▸ hi))
    have ha2 : f a ^ 2 = 0 := by simpa only [sq] using hsq a (Finset.mem_insert_self a t)
    have iht : (∑ i ∈ t, f i) ^ (t.card + 1) = 0 :=
      ih (hcomm.mono (Finset.coe_subset.2 (Finset.subset_insert a t)))
        (fun i hi ↦ hsq i (Finset.mem_insert_of_mem hi))
    rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha, hc.add_pow]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm_le : m ≤ t.card + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rcases le_or_gt 2 m with hm2 | hm2
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm2
      rw [pow_add, ha2]
      simp only [mul_zero, zero_mul]
    · have hexp : t.card + 1 ≤ t.card + 2 - m := by omega
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hexp
      rw [hr, pow_add, iht]
      simp only [mul_zero, zero_mul]

omit [Algebra ℚ R] in
private lemma add_pow_succ_of_sq_zero {a b : ExteriorAlgebra R M}
    (hc : Commute a b) (ha : a * a = 0) (j : ℕ) :
    (a + b) ^ (j + 1) = b ^ (j + 1) + (j + 1) • (a * b ^ j) := by
  rw [hc.add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, nsmul_eq_mul, Nat.cast_one,
    mul_one]
  rw [Finset.sum_range_succ']
  have htail :
      ∑ k ∈ Finset.range j,
        a ^ (k + 2) * b ^ (j + 1 - (k + 2)) * ((j + 1).choose (k + 2) : ExteriorAlgebra R M) =
          0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [pow_add a k 2, sq, ha, mul_zero, zero_mul, zero_mul]
  rw [htail, zero_add, pow_one, Nat.add_sub_cancel, Nat.choose_one_right, add_comm _ (b ^ (j + 1))]
  congr 1
  exact (nsmul_eq_mul' (a * b ^ j) (j + 1)).symm

/-- **Truncated exponential factorization**: for any finite set `s` of pairwise commuting,
square-zero elements in `ExteriorAlgebra R M`, `truncExp N (∑ i ∈ s, f i)` coincides with the
finite product `∏_{i ∈ s} (1 + f i)` whenever `s.card ≤ N`. -/
theorem truncExp_sum_eq_noncommProd {ι : Type*} (s : Finset ι)
    (f : ι → ExteriorAlgebra R M)
    (hcomm : (s : Set ι).Pairwise (Function.onFun Commute f))
    (hsq : ∀ i ∈ s, f i * f i = 0)
    (hcomm1 : (s : Set ι).Pairwise (Function.onFun Commute fun i ↦ 1 + f i))
    {N : ℕ} (hsN : s.card ≤ N) :
    truncExp N (∑ i ∈ s, f i) = s.noncommProd (fun i ↦ 1 + f i) hcomm1 := by
  classical
  induction s using Finset.induction_on generalizing N with
  | empty => simp
  | @insert a t ha ih =>
    have hN_pos : 1 ≤ N := by
      have : t.card + 1 ≤ N := by simpa only [Finset.card_insert_of_notMem ha] using hsN
      omega
    obtain ⟨N', rfl⟩ := Nat.exists_eq_add_of_le' hN_pos
    have htN' : t.card ≤ N' := by
      have : t.card + 1 ≤ N' + 1 := by simpa only [Finset.card_insert_of_notMem ha] using hsN
      omega
    have hcomm_t := hcomm.mono (Finset.coe_subset.2 (Finset.subset_insert a t))
    have hsq_t : ∀ i ∈ t, f i * f i = 0 := fun i hi ↦ hsq i (Finset.mem_insert_of_mem hi)
    have hcomm1_t := hcomm1.mono (Finset.coe_subset.2 (Finset.subset_insert a t))
    let b : ExteriorAlgebra R M := ∑ i ∈ t, f i
    have hc : Commute (f a) b :=
      Commute.sum_right _ _ _ fun i hi ↦
        hcomm (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hi)
          (fun h ↦ ha (h ▸ hi))
    have ha2 : f a * f a = 0 := hsq a (Finset.mem_insert_self a t)
    have hb_pow : b ^ (N' + 1) = 0 := by
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' (Nat.add_le_add_right htN' 1)
      rw [hr, pow_add, sum_pow_card_add_one_eq_zero t f hcomm_t hsq_t, mul_zero]
    have hstep : truncExp (N' + 1) (f a + b) = (1 + f a) * truncExp N' b := by
      rw [truncExp_def, Finset.sum_range_succ']
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, map_one, one_smul]
      have hterm :
          ∑ k ∈ Finset.range (N' + 1),
            algebraMap ℚ R (((k + 1).factorial : ℚ)⁻¹) • (f a + b) ^ (k + 1) =
          (∑ k ∈ Finset.range (N' + 1),
            algebraMap ℚ R (((k + 1).factorial : ℚ)⁻¹) • b ^ (k + 1)) +
          f a * ∑ k ∈ Finset.range (N' + 1),
            algebraMap ℚ R ((k.factorial : ℚ)⁻¹) • b ^ k := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [add_pow_succ_of_sq_zero hc ha2 k, smul_add]
        congr 1
        have hq : ((k + 1 : ℕ) : ℚ) * (((k + 1).factorial : ℕ) : ℚ)⁻¹ =
            ((k.factorial : ℕ) : ℚ)⁻¹ := by
          rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
          have hne : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
          field_simp [hne]
        rw [smul_comm (algebraMap ℚ R (((k + 1).factorial : ℚ)⁻¹)) (k + 1),
          ← Nat.cast_smul_eq_nsmul R, smul_smul, ← map_natCast (algebraMap ℚ R), ← map_mul, hq,
          mul_smul_comm]
      have hb_eq :
          1 + ∑ k ∈ Finset.range (N' + 1),
            algebraMap ℚ R (((k + 1).factorial : ℚ)⁻¹) • b ^ (k + 1) = truncExp N' b := by
        have hb_succ : truncExp (N' + 1) b = truncExp N' b := by
          rw [truncExp_succ, hb_pow, smul_zero, add_zero]
        rw [← hb_succ, truncExp_def, Finset.sum_range_succ' _ (N' + 1)]
        simp [add_comm]
      rw [hterm, add_comm _ 1, ← add_assoc, hb_eq, ← truncExp_def, add_mul, one_mul]
    rw [Finset.sum_insert ha, Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
    change truncExp (N' + 1) (f a + b) = (1 + f a) * t.noncommProd (fun i ↦ 1 + f i) hcomm1_t
    rw [hstep, ih hcomm_t hsq_t hcomm1_t htN']

omit [Algebra ℚ R] in
private lemma pow_mem_exteriorPower_two_mul {k : ℕ} {x : ExteriorAlgebra R M}
    (hx : x ∈ ⋀[R]^2 M) :
    x ^ k ∈ ⋀[R]^(2 * k) M := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Nat.mul_succ, Nat.add_comm (2 * k) 2]
    exact SetLike.mul_mem_graded hx ih

/-- Degree-cutoff invariance of `b.topIntegral (truncExp K x)` for any homogeneous degree-`2`
element `x ∈ ⋀[R]^2 M` in even dimension `2 * m`. -/
theorem topIntegral_truncExp_eq_of_mem_exteriorPower_two {m K₁ K₂ : ℕ}
    (b : Module.Basis (Fin (2 * m)) R M) {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^2 M)
    (hK₁ : m ≤ K₁) (hK₂ : m ≤ K₂) :
    b.topIntegral (truncExp K₁ x) = b.topIntegral (truncExp K₂ x) := by
  have hsingle : ∀ K, m ≤ K →
      b.topIntegral (truncExp K x) =
        algebraMap ℚ R ((m.factorial : ℚ)⁻¹) * b.topIntegral (x ^ m) := by
    intro K hmK
    rw [truncExp_def, map_sum, Finset.sum_eq_single m]
    · simp
    · intro k _ hkm
      rw [map_smul, smul_eq_mul,
        b.topIntegral_eq_zero_of_mem_exteriorPower_ne (pow_mem_exteriorPower_two_mul hx)
          (by simpa only [Fintype.card_fin] using fun h ↦ hkm (by omega)),
        mul_zero]
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hmK)) hnot
  rw [hsingle K₁ hK₁, hsingle K₂ hK₂]

/-- In odd dimension `2 * m + 1`, `b.topIntegral (truncExp K x) = 0` for every degree-`2` element
`x ∈ ⋀[R]^2 M` and every truncation bound `K : ℕ`. -/
theorem topIntegral_truncExp_eq_zero_of_mem_exteriorPower_two_of_odd {m K : ℕ}
    (b : Module.Basis (Fin (2 * m + 1)) R M) {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^2 M) :
    b.topIntegral (truncExp K x) = 0 := by
  rw [truncExp_def, map_sum]
  refine Finset.sum_eq_zero fun _ _ ↦ ?_
  rw [map_smul, smul_eq_mul,
    b.topIntegral_eq_zero_of_mem_exteriorPower_ne (pow_mem_exteriorPower_two_mul hx)
      (by simpa only [Fintype.card_fin] using by omega),
    mul_zero]

/-- For an alternating matrix `A` and sufficiently large truncation bound `N`, `truncExp N` of
`c • pairBilinElement b A` equals the characteristic-free Grassmann exponential
`exteriorPairExp b ((2 * c) • A)`. -/
theorem truncExp_smul_pairBilinElement_eq_exteriorPairExp {n N : ℕ}
    (b : Module.Basis (Fin n) R M) {A : Matrix (Fin n) (Fin n) R} (hA : A.IsAlternating)
    (c : R) (hN : Fintype.card {p : Fin n × Fin n // p.1 < p.2} ≤ N) :
    truncExp N (c • pairBilinElement b A) = exteriorPairExp b ((2 * c) • A) := by
  rw [pairBilinElement_eq_two_smul_sum_of_isAlternating b hA, smul_comm c (2 : R),
    smul_smul, Finset.smul_sum]
  let f : {p : Fin n × Fin n // p.1 < p.2} → ExteriorAlgebra R M :=
    fun p ↦ ((2 * c) • A) p.val.1 p.val.2 • (ι R (b p.val.1) * ι R (b p.val.2))
  have hf_sum :
      (∑ p : {p : Fin n × Fin n // p.1 < p.2},
        (2 * c) • (A p.val.1 p.val.2 • (ι R (b p.val.1) * ι R (b p.val.2)))) = ∑ p, f p := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_; simp [f, smul_smul]
  have hcomm := pairwise_commute_of_mem_exteriorPower_two f fun _ ↦
    Submodule.smul_mem _ _ (TauCeti.ExteriorAlgebra.ι_mul_ι_mem_exteriorPower_two _ _)
  have hsq : ∀ p ∈ (Finset.univ : Finset {p : Fin n × Fin n // p.1 < p.2}), f p * f p = 0 := by
    intro p _; dsimp only [f]
    rw [smul_mul_smul_comm, TauCeti.ExteriorAlgebra.ι_mul_ι_mul_self_eq_zero, smul_zero]
  have hcomm1 := pairwise_commute_one_add_of_mem_exteriorPower_two f fun _ ↦
    Submodule.smul_mem _ _ (TauCeti.ExteriorAlgebra.ι_mul_ι_mem_exteriorPower_two _ _)
  rw [hf_sum, truncExp_sum_eq_noncommProd Finset.univ f (hcomm.mono (Set.subset_univ _)) hsq
    (hcomm1.mono (Set.subset_univ _)) (by simpa only [Finset.card_univ] using hN),
    exteriorPairExp_def]

/-- **Rational Berezin–Pfaffian Gaussian integral**: for any `ℚ`-algebra `R`, basis
`b : Module.Basis (Fin (2 * m)) R M`, alternating matrix `A`, scalar `c : R`, and truncation
bound `K ≥ m`, `b.topIntegral (truncExp K (c • pairBilinElement b A)) = (2 * c) ^ m * hA.pfaffian`.
-/
theorem topIntegral_truncExp_pairBilin_eq_pfaffian {m K : ℕ}
    (b : Module.Basis (Fin (2 * m)) R M)
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hA : A.IsAlternating)
    (c : R) (hmK : m ≤ K) :
    b.topIntegral (truncExp K (c • pairBilinElement b A)) = (2 * c) ^ m * hA.pfaffian := by
  let N := max K (Fintype.card {p : Fin (2 * m) × Fin (2 * m) // p.1 < p.2})
  have hmem : c • pairBilinElement b A ∈ ⋀[R]^2 M :=
    Submodule.smul_mem _ _ (pairBilinElement_mem_exteriorPower_two b A)
  rw [topIntegral_truncExp_eq_of_mem_exteriorPower_two b hmem hmK (le_trans hmK (le_max_left K _)),
    truncExp_smul_pairBilinElement_eq_exteriorPairExp b hA c (le_max_right K _),
    topIntegral_exteriorPairExp_eq_pfaffian b (hA.smul (2 * c)), hA.pfaffian_smul (2 * c)]

/-- Normalized Berezin–Pfaffian Gaussian integral at `c = 1 / 2`. -/
theorem topIntegral_truncExp_half_pairBilin_eq_pfaffian {m K : ℕ}
    (b : Module.Basis (Fin (2 * m)) R M)
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hA : A.IsAlternating) (hmK : m ≤ K) :
    b.topIntegral (truncExp K (algebraMap ℚ R (1 / 2) • pairBilinElement b A)) =
      hA.pfaffian := by
  have h2 : (2 : R) * algebraMap ℚ R (1 / 2) = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  rw [topIntegral_truncExp_pairBilin_eq_pfaffian b hA _ hmK, h2, one_pow, one_mul]

/-- Negated-exponent Berezin–Pfaffian Gaussian integral at `c = -1 / 2`. -/
theorem topIntegral_truncExp_neg_half_pairBilin_eq_pfaffian_neg {m K : ℕ}
    (b : Module.Basis (Fin (2 * m)) R M)
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hA : A.IsAlternating) (hmK : m ≤ K) :
    b.topIntegral (truncExp K (algebraMap ℚ R (-1 / 2) • pairBilinElement b A)) =
      hA.neg.pfaffian := by
  have h2 : (2 : R) * algebraMap ℚ R (-1 / 2) = -1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  rw [topIntegral_truncExp_pairBilin_eq_pfaffian b hA _ hmK, h2, hA.pfaffian_neg]

/-- **Odd-dimensional vanishing of the Berezin–Pfaffian Gaussian integral**: for any
`b : Module.Basis (Fin (2 * m + 1)) R M` and any `(2m + 1) × (2m + 1)` matrix `A`, the top
integral of `truncExp K (c • pairBilinElement b A)` vanishes identically. -/
theorem topIntegral_truncExp_pairBilin_eq_zero_of_odd {m K : ℕ}
    (b : Module.Basis (Fin (2 * m + 1)) R M)
    (A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) R) (c : R) :
    b.topIntegral (truncExp K (c • pairBilinElement b A)) = 0 :=
  topIntegral_truncExp_eq_zero_of_mem_exteriorPower_two_of_odd b
    (Submodule.smul_mem _ _ (pairBilinElement_mem_exteriorPower_two b A))

end TruncatedExponential

end ExteriorAlgebra

namespace CliffordAlgebra

section BerezinGaussianClifford

variable {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]

omit [Algebra ℚ R] in
private lemma equivExterior_zero_apply [Invertible (2 : R)] (x : ExteriorAlgebra R M) :
    equivExterior (0 : QuadraticForm R M) x = x := by
  have h0 : QuadraticMap.associated (-(0 : QuadraticForm R M)) = 0 := by ext; simp
  have hgen : ∀ (B : LinearMap.BilinForm R M)
      (hB : B.toQuadraticMap = (0 : QuadraticForm R M) - 0),
      B = 0 → changeForm hB x = x := by
    rintro B hB rfl; exact changeForm_self_apply x
  exact hgen _ changeForm.associated_neg_proof h0

@[instance_reducible]
private def algebraInvertibleTwo : Invertible (2 : R) :=
  ⟨algebraMap ℚ R (1 / 2), by rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num,
    by rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num⟩

/-- **Berezin–Clifford Pfaffian Gaussian integral**: via
`CliffordAlgebra.topIntegral_equivExterior`, the Berezin integral for `Q = 0` evaluates
`ExteriorAlgebra.truncExp K (c • pairBilinElement b A)` to `(2 * c) ^ m * hA.pfaffian` whenever
`m ≤ K`. -/
theorem berezinIntegral_truncExp_pairBilin_eq_pfaffian {m K : ℕ}
    (b : Module.Basis (Fin (2 * m)) R M)
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hA : A.IsAlternating)
    (c : R) (hmK : m ≤ K) :
    berezinIntegral (0 : QuadraticForm R M) b
        (ExteriorAlgebra.truncExp K (c • ExteriorAlgebra.pairBilinElement b A)) =
      (2 * c) ^ m * hA.pfaffian := by
  let inv2 : Invertible (2 : R) := algebraInvertibleTwo
  have htop :=
    @topIntegral_equivExterior R M _ _ _ inv2 (2 * m) (0 : QuadraticForm R M) b
      (ExteriorAlgebra.truncExp K (c • ExteriorAlgebra.pairBilinElement b A))
  rw [← htop, equivExterior_zero_apply]
  exact ExteriorAlgebra.topIntegral_truncExp_pairBilin_eq_pfaffian b hA c hmK

/-- Odd-dimensional vanishing of `CliffordAlgebra.berezinIntegral (0 : QuadraticForm R M) b` on
`truncExp K (c • pairBilinElement b A)`. -/
theorem berezinIntegral_truncExp_pairBilin_eq_zero_of_odd {m K : ℕ}
    (b : Module.Basis (Fin (2 * m + 1)) R M)
    (A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) R) (c : R) :
    berezinIntegral (0 : QuadraticForm R M) b
        (ExteriorAlgebra.truncExp K (c • ExteriorAlgebra.pairBilinElement b A)) = 0 := by
  let inv2 : Invertible (2 : R) := algebraInvertibleTwo
  have htop :=
    @topIntegral_equivExterior R M _ _ _ inv2 (2 * m + 1) (0 : QuadraticForm R M) b
      (ExteriorAlgebra.truncExp K (c • ExteriorAlgebra.pairBilinElement b A))
  rw [← htop, equivExterior_zero_apply]
  exact ExteriorAlgebra.topIntegral_truncExp_pairBilin_eq_zero_of_odd b A c

end BerezinGaussianClifford

end CliffordAlgebra

namespace ExteriorAlgebra

section BivariateGaussian

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The **interleaved product basis** `Fin (2 * n) → M × M` attached to a basis
`b : Module.Basis (Fin n) R M`, mapping `2 * i ↦ (b i, 0)` and `2 * i + 1 ↦ (0, b i)`. -/
noncomputable def interleavedProdBasis {n : ℕ} (b : Module.Basis (Fin n) R M) :
    Module.Basis (Fin (2 * n)) R (M × M) :=
  (b.prod b).reindex (TauCeti.finSumFinInterleaveEquiv n)

/-- Definitional unfolding of `ExteriorAlgebra.interleavedProdBasis`. -/
theorem interleavedProdBasis_def {n : ℕ} (b : Module.Basis (Fin n) R M) :
    interleavedProdBasis b = (b.prod b).reindex (TauCeti.finSumFinInterleaveEquiv n) := by
  rfl

/-- Evaluation of `interleavedProdBasis b` at an even index `2 * i`. -/
@[simp, grind =]
theorem interleavedProdBasis_two_mul {n : ℕ} (b : Module.Basis (Fin n) R M) (i : Fin n) :
    interleavedProdBasis b ⟨2 * i.val, by omega⟩ = (b i, 0) := by
  have heq : (TauCeti.finSumFinInterleaveEquiv n).symm ⟨2 * i.val, by omega⟩ = .inl i := by
    rw [Equiv.symm_apply_eq]
    exact (Fin.ext (TauCeti.val_finSumFinInterleaveEquiv_inl i)).symm
  rw [interleavedProdBasis_def, Module.Basis.reindex_apply, heq, Module.Basis.prod_apply]
  rfl

/-- Evaluation of `interleavedProdBasis b` at an odd index `2 * i + 1`. -/
@[simp, grind =]
theorem interleavedProdBasis_two_mul_add_one {n : ℕ} (b : Module.Basis (Fin n) R M) (i : Fin n) :
    interleavedProdBasis b ⟨2 * i.val + 1, by omega⟩ = (0, b i) := by
  have heq : (TauCeti.finSumFinInterleaveEquiv n).symm ⟨2 * i.val + 1, by omega⟩ = .inr i := by
    rw [Equiv.symm_apply_eq]
    exact (Fin.ext (TauCeti.val_finSumFinInterleaveEquiv_inr i)).symm
  rw [interleavedProdBasis_def, Module.Basis.reindex_apply, heq, Module.Basis.prod_apply]
  rfl

/-- The **bivariate Grassmann quadratic element** attached to a basis `b : Module.Basis (Fin n) R M`
and matrix `A : Matrix (Fin n) (Fin n) R`, given by
`∑ i, ∑ j, A i j • (ι R (b i, 0) * ι R (0, b j))`. -/
noncomputable def bivariateBilinElement {n : ℕ} (b : Module.Basis (Fin n) R M)
    (A : Matrix (Fin n) (Fin n) R) : ExteriorAlgebra R (M × M) :=
  ∑ i : Fin n, ∑ j : Fin n, A i j • (ι R (b i, (0 : M)) * ι R ((0 : M), b j))

/-- Definitional unfolding of `ExteriorAlgebra.bivariateBilinElement`. -/
theorem bivariateBilinElement_def {n : ℕ} (b : Module.Basis (Fin n) R M)
    (A : Matrix (Fin n) (Fin n) R) :
    bivariateBilinElement b A =
      ∑ i : Fin n, ∑ j : Fin n, A i j • (ι R (b i, (0 : M)) * ι R ((0 : M), b j)) := by
  rfl

/-- `bivariateBilinElement b 0 = 0`. -/
@[simp, grind =]
theorem bivariateBilinElement_zero {n : ℕ} (b : Module.Basis (Fin n) R M) :
    bivariateBilinElement b (0 : Matrix (Fin n) (Fin n) R) = 0 := by
  simp [bivariateBilinElement_def]

/-- Additivity of `bivariateBilinElement` in the matrix argument. -/
theorem bivariateBilinElement_add {n : ℕ} (b : Module.Basis (Fin n) R M)
    (A B : Matrix (Fin n) (Fin n) R) :
    bivariateBilinElement b (A + B) =
      bivariateBilinElement b A + bivariateBilinElement b B := by
  simp only [bivariateBilinElement_def, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `bivariateBilinElement` in the matrix argument. -/
@[simp, grind =]
theorem bivariateBilinElement_smul {n : ℕ} (b : Module.Basis (Fin n) R M)
    (c : R) (A : Matrix (Fin n) (Fin n) R) :
    bivariateBilinElement b (c • A) = c • bivariateBilinElement b A := by
  simp only [bivariateBilinElement_def, Matrix.smul_apply, smul_eq_mul, ← smul_smul,
    ← Finset.smul_sum]

/-- `bivariateBilinElement b A` is homogeneous of exterior degree `2`. -/
theorem bivariateBilinElement_mem_exteriorPower_two {n : ℕ} (b : Module.Basis (Fin n) R M)
    (A : Matrix (Fin n) (Fin n) R) :
    bivariateBilinElement b A ∈ ⋀[R]^2 (M × M) :=
  Submodule.sum_mem _ fun _ _ ↦ Submodule.sum_mem _ fun _ _ ↦
    Submodule.smul_mem _ _ (TauCeti.ExteriorAlgebra.ι_mul_ι_mem_exteriorPower_two _ _)

private lemma bivariateBilinElement_eq_sum {n : ℕ} (b : Module.Basis (Fin n) R M)
    (A : Matrix (Fin n) (Fin n) R) :
    bivariateBilinElement b A =
      ∑ i : Fin n, ι R (b i, (0 : M)) * ∑ j : Fin n, A i j • ι R ((0 : M), b j) := by
  rw [bivariateBilinElement_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_smul_comm]

private lemma bivariate_factor_mem_two {n : ℕ} (b : Module.Basis (Fin n) R M)
    (A : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    ι R (b i, (0 : M)) * ∑ j : Fin n, A i j • ι R ((0 : M), b j) ∈ ⋀[R]^2 (M × M) := by
  rw [Finset.mul_sum]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [mul_smul_comm]
  exact Submodule.smul_mem _ _ (TauCeti.ExteriorAlgebra.ι_mul_ι_mem_exteriorPower_two _ _)

private lemma bivariate_factor_sq_zero {n : ℕ} (b : Module.Basis (Fin n) R M)
    (A : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    (ι R (b i, (0 : M)) * ∑ j : Fin n, A i j • ι R ((0 : M), b j)) *
      (ι R (b i, (0 : M)) * ∑ j : Fin n, A i j • ι R ((0 : M), b j)) = 0 := by
  have hy : (∑ j : Fin n, A i j • ι R ((0 : M), b j)) =
      ι R ((0 : M), ∑ j : Fin n, A i j • b j) := by
    have hmk : ((0 : M), ∑ j : Fin n, A i j • b j) =
        ∑ j : Fin n, A i j • ((0 : M), b j) := by
      change LinearMap.inr R M M (∑ j : Fin n, A i j • b j) =
        ∑ j : Fin n, A i j • LinearMap.inr R M M (b j)
      simp only [map_sum, map_smul]
    rw [hmk, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul]
  rw [hy]
  exact TauCeti.ExteriorAlgebra.ι_mul_ι_mul_self_eq_zero _ _

private lemma list_ofFn_two_mul_prod {G : Type*} [Monoid G] :
    ∀ {n : ℕ} (g : Fin (2 * n) → G),
      (List.ofFn g).prod =
        (List.ofFn fun i : Fin n ↦
          g ⟨2 * i.val, by omega⟩ * g ⟨2 * i.val + 1, by omega⟩).prod
  | 0, _ => by simp
  | n + 1, g => by
    have hcast :
        (List.ofFn g).prod =
          (List.ofFn fun i : Fin (2 * n + 2) ↦ g (Fin.cast rfl i)).prod := rfl
    rw [hcast, List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons,
      List.ofFn_succ, List.prod_cons, ← mul_assoc]
    congr 1
    rw [list_ofFn_two_mul_prod (fun k : Fin (2 * n) ↦ g (Fin.cast rfl k.succ.succ))]
    congr 1

private lemma interleavedProdBasis_exteriorAlgebra_univ {n : ℕ}
    (b : Module.Basis (Fin n) R M) :
    (interleavedProdBasis b).ExteriorAlgebra Finset.univ =
      (List.ofFn fun i : Fin n ↦ ι R (b i, (0 : M)) * ι R ((0 : M), b i)).prod := by
  rw [basis_exteriorAlgebra_univ (interleavedProdBasis b),
    list_ofFn_two_mul_prod (fun k : Fin (2 * n) ↦ ι R (interleavedProdBasis b k))]
  congr 1
  ext i
  simp [interleavedProdBasis_two_mul, interleavedProdBasis_two_mul_add_one]

private lemma noncommProd_one_add_eq_sum_powerset {α : Type*}
    (s : Finset α) (f : α → ExteriorAlgebra R M)
    (hcommf : ∀ i j, Commute (f i) (f j))
    (hcomm1 : (s : Set α).Pairwise (Function.onFun Commute fun i ↦ 1 + f i)) :
    s.noncommProd (fun i ↦ 1 + f i) hcomm1 =
      ∑ t ∈ s.powerset, t.noncommProd f (fun i _ j _ _ ↦ hcommf i j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.noncommProd_empty, Finset.powerset_empty, Finset.sum_singleton]
    exact (Finset.noncommProd_empty _ _).symm
  | @insert a s ha ih =>
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro t ht himg
      obtain ⟨t', _, rfl⟩ := Finset.mem_image.mp himg
      exact ha (Finset.mem_powerset.mp ht (Finset.mem_insert_self a t'))
    have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset α)) := by
      intro t₁ ht₁ t₂ ht₂ heq
      have h1 : a ∉ t₁ := fun h ↦ ha (Finset.mem_powerset.mp ht₁ h)
      have h2 : a ∉ t₂ := fun h ↦ ha (Finset.mem_powerset.mp ht₂ h)
      have := congrArg (fun u ↦ u.erase a) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha,
      ih (hcomm1.mono (Finset.coe_subset.2 (Finset.subset_insert a s))),
      add_mul, one_mul, Finset.mul_sum, Finset.powerset_insert, Finset.sum_union hdisj,
      Finset.sum_image hinj]
    congr 1
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hat : a ∉ t := fun h ↦ ha (Finset.mem_powerset.mp ht h)
    exact (Finset.noncommProd_insert_of_notMem t a f _ hat).symm

private lemma noncommProd_mem_exteriorPower_two_mul {α : Type*}
    (t : Finset α) (f : α → ExteriorAlgebra R M) (hf : ∀ i, f i ∈ ⋀[R]^2 M)
    (hcomm : (t : Set α).Pairwise (Function.onFun Commute f)) :
    t.noncommProd f hcomm ∈ ⋀[R]^(2 * t.card) M := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, Finset.card_insert_of_notMem ha,
      Nat.mul_succ, Nat.add_comm (2 * t.card) 2]
    exact SetLike.mul_mem_graded (hf a)
      (ih (hcomm.mono (Finset.coe_subset.2 (Finset.subset_insert a t))))

private lemma noncommProd_univ_fin_eq_list_ofFn {G : Type*} [Monoid G] {n : ℕ}
    (f : Fin n → G)
    (hcomm : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).Pairwise
      (Function.onFun Commute f)) :
    (Finset.univ : Finset (Fin n)).noncommProd f hcomm = (List.ofFn f).prod :=
  (Finset.noncommProd_congr (List.toFinset_finRange n).symm (fun _ _ ↦ rfl) hcomm).trans
    ((Finset.noncommProd_toFinset (List.finRange n) f _ (List.nodup_finRange n)).trans
      (congrArg List.prod (List.ofFn_eq_map (f := f)).symm))

/-- **Characteristic-free bivariate Berezin determinant integral (`noncommProd` form)**:
over any commutative ring `R`, integrating `∏_{i=0}^{n-1} (1 + θ_i (A η)_i)` in the interleaved
product basis yields `A.det`. -/
theorem topIntegral_noncommProd_bivariate_eq_det {n : ℕ} (b : Module.Basis (Fin n) R M)
    (A : Matrix (Fin n) (Fin n) R)
    (hcomm : (Set.univ : Set (Fin n)).Pairwise
      (Function.onFun Commute fun i : Fin n ↦
        1 + ι R (b i, (0 : M)) * ∑ j : Fin n, A i j • ι R ((0 : M), b j))) :
    (interleavedProdBasis b).topIntegral
        (Finset.univ.noncommProd
          (fun i : Fin n ↦
            1 + ι R (b i, (0 : M)) * ∑ j : Fin n, A i j • ι R ((0 : M), b j))
          (hcomm.mono (Set.subset_univ _))) =
      A.det := by
  let g : Fin n → ExteriorAlgebra R (M × M) :=
    fun i ↦ ι R (b i, (0 : M)) * ∑ j : Fin n, A i j • ι R ((0 : M), b j)
  have hg_mem : ∀ i, g i ∈ ⋀[R]^2 (M × M) := bivariate_factor_mem_two b A
  have hg_comm : ∀ i j, Commute (g i) (g j) := fun i j ↦
    commute_of_mem_two (g i) (g j) (hg_mem i)
  rw [noncommProd_one_add_eq_sum_powerset Finset.univ g hg_comm (hcomm.mono (Set.subset_univ _)),
    map_sum, Finset.sum_eq_single Finset.univ]
  · have hlist :
        Finset.univ.noncommProd g (fun i _ j _ _ ↦ hg_comm i j) = (List.ofFn g).prod :=
      noncommProd_univ_fin_eq_list_ofFn g _
    let T : (M × M) →ₗ[R] (M × M) :=
      LinearMap.prodMap LinearMap.id (Matrix.toLin b b A.transpose)
    have hmap_top :
        map T ((interleavedProdBasis b).ExteriorAlgebra Finset.univ) = (List.ofFn g).prod := by
      rw [interleavedProdBasis_exteriorAlgebra_univ, map_list_prod, List.map_ofFn]
      congr 1
      refine congrArg List.ofFn (funext fun i ↦ ?_)
      have hT1 : T (b i, (0 : M)) = (b i, (0 : M)) := by simp [T]
      have hT2 : T ((0 : M), b i) = ((0 : M), ∑ j : Fin n, A i j • b j) := by
        simp [T, Matrix.toLin_self]
      have hsum_ι :
          ι R ((0 : M), ∑ j : Fin n, A i j • b j) =
            ∑ j : Fin n, A i j • ι R ((0 : M), b j) := by
        have hmk : ((0 : M), ∑ j : Fin n, A i j • b j) =
            ∑ j : Fin n, A i j • ((0 : M), b j) := by
          change LinearMap.inr R M M (∑ j : Fin n, A i j • b j) =
            ∑ j : Fin n, A i j • LinearMap.inr R M M (b j)
          simp only [map_sum, map_smul]
        rw [hmk, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul]
      rw [Function.comp_apply, map_mul, map_apply_ι, map_apply_ι, hT1, hT2, hsum_ι]
    have : Module.Free R M := Module.Free.of_basis b
    have : Module.Finite R M := Module.Finite.of_basis b
    have hdetT : LinearMap.det T = A.det := by
      dsimp only [T]
      rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul, LinearMap.det_toLin,
        Matrix.det_transpose]
    rw [hlist, ← hmap_top, (interleavedProdBasis b).topIntegral_map, hdetT,
      (interleavedProdBasis b).topIntegral_basis_univ, mul_one]
  · intro t _ hne
    have hcard : t.card < n := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)
    exact (interleavedProdBasis b).topIntegral_eq_zero_of_mem_exteriorPower_lt
      (noncommProd_mem_exteriorPower_two_mul t g hg_mem _)
      (by simpa only [Fintype.card_fin] using by omega)
  · exact fun hnot ↦ absurd (Finset.mem_powerset.mpr (Finset.Subset.refl _)) hnot

/-- **Characteristic-free bivariate Berezin determinant integral**: over any commutative ring
`R`, `(interleavedProdBasis b).topIntegral (∏_{i=0}^{n-1} (1 + θ_i (A η)_i)) = A.det`. -/
theorem topIntegral_bivariateExp_eq_det {n : ℕ} (b : Module.Basis (Fin n) R M)
    (A : Matrix (Fin n) (Fin n) R) :
    (interleavedProdBasis b).topIntegral
        (List.ofFn fun i : Fin n ↦
          1 + ι R (b i, (0 : M)) * ∑ j : Fin n, A i j • ι R ((0 : M), b j)).prod =
      A.det := by
  let f : Fin n → ExteriorAlgebra R (M × M) :=
    fun i ↦ 1 + ι R (b i, (0 : M)) * ∑ j : Fin n, A i j • ι R ((0 : M), b j)
  have hcomm : (Set.univ : Set (Fin n)).Pairwise (Function.onFun Commute f) :=
    pairwise_commute_one_add_of_mem_exteriorPower_two _ (bivariate_factor_mem_two b A)
  rw [← noncommProd_univ_fin_eq_list_ofFn f (hcomm.mono (Set.subset_univ _))]
  exact topIntegral_noncommProd_bivariate_eq_det b A hcomm

section RationalBivariate

variable [Algebra ℚ R]

/-- **Scaled bivariate Berezin Gaussian determinant integral**: for any `ℚ`-algebra `R`,
scalar `c : R`, and `K ≥ n`,
`(interleavedProdBasis b).topIntegral (truncExp K (c • bivariateBilinElement b A)) = c ^ n * A.det`.
-/
theorem topIntegral_truncExp_smul_bivariate_eq_det {n K : ℕ}
    (b : Module.Basis (Fin n) R M) (A : Matrix (Fin n) (Fin n) R) (c : R) (hnK : n ≤ K) :
    (interleavedProdBasis b).topIntegral (truncExp K (c • bivariateBilinElement b A)) =
      c ^ n * A.det := by
  let g : Fin n → ExteriorAlgebra R (M × M) :=
    fun i ↦ ι R (b i, (0 : M)) * ∑ j : Fin n, (c • A) i j • ι R ((0 : M), b j)
  have hsum : c • bivariateBilinElement b A = ∑ i : Fin n, g i := by
    rw [← bivariateBilinElement_smul, bivariateBilinElement_eq_sum]
  have hcomm := pairwise_commute_of_mem_exteriorPower_two g (bivariate_factor_mem_two b (c • A))
  have hsq : ∀ i ∈ (Finset.univ : Finset (Fin n)), g i * g i = 0 := fun i _ ↦
    bivariate_factor_sq_zero b (c • A) i
  have hcomm1 := pairwise_commute_one_add_of_mem_exteriorPower_two g
    (bivariate_factor_mem_two b (c • A))
  rw [hsum, truncExp_sum_eq_noncommProd Finset.univ g (hcomm.mono (Set.subset_univ _)) hsq
      (hcomm1.mono (Set.subset_univ _))
      (by simpa only [Finset.card_univ, Fintype.card_fin] using hnK),
    topIntegral_noncommProd_bivariate_eq_det b (c • A) hcomm1, Matrix.det_smul,
    Fintype.card_fin]

/-- **Bivariate Berezin Gaussian determinant integral**: for any `ℚ`-algebra `R` and `K ≥ n`,
`(interleavedProdBasis b).topIntegral (truncExp K (bivariateBilinElement b A)) = A.det`. -/
theorem topIntegral_truncExp_bivariate_eq_det {n K : ℕ}
    (b : Module.Basis (Fin n) R M) (A : Matrix (Fin n) (Fin n) R) (hnK : n ≤ K) :
    (interleavedProdBasis b).topIntegral (truncExp K (bivariateBilinElement b A)) = A.det := by
  simpa only [one_smul, one_pow, one_mul] using
    topIntegral_truncExp_smul_bivariate_eq_det b A (1 : R) hnK

/-- **Negated-exponent bivariate Berezin Gaussian determinant integral**: for `K ≥ n`,
`(interleavedProdBasis b).topIntegral (truncExp K (-bivariateBilinElement b A)) = (-1) ^ n * A.det`.
-/
theorem topIntegral_truncExp_neg_bivariate_eq_det {n K : ℕ}
    (b : Module.Basis (Fin n) R M) (A : Matrix (Fin n) (Fin n) R) (hnK : n ≤ K) :
    (interleavedProdBasis b).topIntegral (truncExp K (-bivariateBilinElement b A)) =
      (-1 : R) ^ n * A.det := by
  simpa only [neg_one_smul] using
    topIntegral_truncExp_smul_bivariate_eq_det b A (-1 : R) hnK

end RationalBivariate

end BivariateGaussian

section Witnesses

/-- **Non-degenerate `4 × 4` Pfaffian witness**: over every nontrivial commutative ring `R`, there
exists a non-block-diagonal alternating `4 × 4` matrix `A` whose characteristic-free Berezin
Gaussian integral `exteriorPairExp` equals `1 ≠ 0` (and whose entries `A 0 2 = 1`, `A 1 3 = 1` are
nonzero). -/
theorem exists_topIntegral_exteriorPairExp_fin_four_ne_zero (R : Type*) [CommRing R]
    [Nontrivial R] :
    ∃ A : Matrix (Fin (2 * 2)) (Fin (2 * 2)) R, A.IsAlternating ∧
      A 0 2 = 1 ∧ A 1 3 = 1 ∧
        (Pi.basisFun R (Fin (2 * 2))).topIntegral
          (exteriorPairExp (Pi.basisFun R (Fin (2 * 2))) A) = 1 ∧
        (Pi.basisFun R (Fin (2 * 2))).topIntegral
          (exteriorPairExp (Pi.basisFun R (Fin (2 * 2))) A) ≠ 0 := by
  let u : {p : Fin (2 * 2) × Fin (2 * 2) // p.1 < p.2} → R := fun p ↦
    if p.val = (0, 1) ∨ p.val = (0, 2) ∨ p.val = (1, 3) then 1
    else if p.val = (2, 3) then 2
    else 0
  let A : Matrix (Fin (2 * 2)) (Fin (2 * 2)) R := Matrix.ofStrictUpper u
  have hA : A.IsAlternating := Matrix.isAlternating_ofStrictUpper u
  have hpf : hA.pfaffian = 1 := by
    rw [hA.pfaffian_two]
    simp [A, Matrix.ofStrictUpper_apply, u]
    ring
  refine ⟨A, hA, ?_, ?_, ?_, ?_⟩
  · simp [A, Matrix.ofStrictUpper_apply, u]
  · simp [A, Matrix.ofStrictUpper_apply, u]
  · rw [topIntegral_exteriorPairExp_eq_pfaffian (Pi.basisFun R (Fin (2 * 2))) hA, hpf]
  · rw [topIntegral_exteriorPairExp_eq_pfaffian (Pi.basisFun R (Fin (2 * 2))) hA, hpf]
    exact one_ne_zero

/-- **Odd-dimensional `3 × 3` vanishing witness**: over every nontrivial `ℚ`-algebra `R`, there
exists a nonzero alternating `3 × 3` matrix `A ≠ 0` whose truncated Berezin Gaussian integral
vanishes identically for all scalars `c : R` and truncation orders `K : ℕ`. -/
theorem exists_topIntegral_truncExp_pairBilin_fin_three_eq_zero (R : Type*) [CommRing R]
    [Algebra ℚ R] [Nontrivial R] :
    ∃ A : Matrix (Fin 3) (Fin 3) R,
      A.IsAlternating ∧ A ≠ 0 ∧
        ∀ (c : R) (K : ℕ),
          (Pi.basisFun R (Fin 3)).topIntegral
            (truncExp K (c • pairBilinElement (Pi.basisFun R (Fin 3)) A)) = 0 := by
  let u : {p : Fin 3 × Fin 3 // p.1 < p.2} → R := fun p ↦ if p.val = (0, 1) then 1 else 0
  let A : Matrix (Fin 3) (Fin 3) R := Matrix.ofStrictUpper u
  have hne : A ≠ 0 := by
    intro h
    have h01 : A 0 1 = 1 := by simp [A, Matrix.ofStrictUpper_apply, u]
    rw [h, Matrix.zero_apply] at h01
    exact zero_ne_one h01
  exact ⟨A, Matrix.isAlternating_ofStrictUpper u, hne, fun c K ↦
    topIntegral_truncExp_pairBilin_eq_zero_of_odd (m := 1) (K := K)
      (Pi.basisFun R (Fin 3)) A c⟩

/-- **Singular `2 × 2` Berezin Gaussian witness**: over every nontrivial commutative ring `R`,
there exists a nonzero `2 × 2` matrix `A ≠ 0` whose bivariate Berezin Gaussian integral equals `0`,
contrasting with `1 : Matrix (Fin 2) (Fin 2) R` whose integral equals `1 ≠ 0`. -/
theorem exists_singular_bivariate_topIntegral_eq_zero (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ A : Matrix (Fin 2) (Fin 2) R,
      A ≠ 0 ∧
        (interleavedProdBasis (Pi.basisFun R (Fin 2))).topIntegral
          (List.ofFn fun i : Fin 2 ↦
            1 + ι R ((Pi.basisFun R (Fin 2)) i, (0 : Fin 2 → R)) *
              ∑ j : Fin 2, A i j • ι R ((0 : Fin 2 → R), (Pi.basisFun R (Fin 2)) j)).prod = 0 ∧
        (interleavedProdBasis (Pi.basisFun R (Fin 2))).topIntegral
          (List.ofFn fun i : Fin 2 ↦
            1 + ι R ((Pi.basisFun R (Fin 2)) i, (0 : Fin 2 → R)) *
              ∑ j : Fin 2, (1 : Matrix (Fin 2) (Fin 2) R) i j •
                ι R ((0 : Fin 2 → R), (Pi.basisFun R (Fin 2)) j)).prod = 1 := by
  let A : Matrix (Fin 2) (Fin 2) R := Matrix.of fun _ _ ↦ (1 : R)
  have hne : A ≠ 0 := by
    intro h
    have h00 : A 0 0 = 1 := rfl
    rw [h, Matrix.zero_apply] at h00
    exact zero_ne_one h00
  refine ⟨A, hne, ?_, ?_⟩
  · rw [topIntegral_bivariateExp_eq_det, Matrix.det_fin_two]; simp [A]
  · rw [topIntegral_bivariateExp_eq_det, Matrix.det_one]

end Witnesses

end ExteriorAlgebra
