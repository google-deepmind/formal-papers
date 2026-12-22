module

public import PaperLib.Combinatorics.Derangements.Excedance
public import PaperLib.Combinatorics.OrderPolytope.Basic
public import PaperLib.Order.Extension.LinearExtension
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Ehrhart Series, $h^*$-Polynomials, and Stanley's $P$-Partition Theorem for Order Polytopes

This module develops natural labelings, the Jordan–Hölder set $\mathcal{L}(P, \omega)$, the
$(P, \omega)$-Eulerian polynomial $W_{P, \omega}(t)$, the Ehrhart series and intrinsic
$h^*$-polynomial $h^*(\mathcal{O}(P); t)$ of the order polytope of a finite poset, and proves
Stanley's $P$-partition triangulation theorem identifying $h^*(\mathcal{O}(P); t)$ with
$W_{P, \omega}(t)$ for every natural labeling $\omega$.

## Main declarations

- `Order.IsNaturalLabeling`, `Order.isNaturalLabeling_iff_isLinearExtension_symm`,
  `Order.naturalLabeling`, `Order.isNaturalLabeling_naturalLabeling`,
  `Order.exists_isNaturalLabeling`: natural labelings of a poset and existence via
  `Equiv.exists_isLinearExtension`.
- `Order.jordanHolderSet`, `Order.mem_jordanHolderSet`,
  `Order.mem_jordanHolderSet_iff_isNaturalLabeling`, `Order.mem_jordanHolderSet_iff_oneLine`,
  `Order.one_mem_jordanHolderSet_of_isNaturalLabeling`: the Jordan–Hölder set
  $\mathcal{L}(P, \omega)$ of permutations whose inverses yield linear extensions.
- `Order.posetEulerianPolyNat`, `Order.posetEulerianPoly`, `Order.canonicalPosetEulerianPolyNat`,
  `Order.canonicalPosetEulerianPoly`: the $(P, \omega)$-Eulerian polynomial $W_{P, \omega}(t)$
  over $\mathbb{N}[X]$ and $\mathbb{R}[X]$, its coefficient and degree API, and the canonical
  $P$-Eulerian polynomial $W_P(t)$.
- `Order.orderPolytopeEhrhartSeries`, `Order.orderPolytopeHStarPoly`: the Ehrhart formal power
  series of $\mathcal{O}(P)$ and its intrinsic $h^*$-polynomial
  $h^*(\mathcal{O}(P); t) = [(1 - t)^{|P| + 1} \mathrm{Ehr}_{\mathcal{O}(P)}(t)]_{\le |P|}$.
- `Order.IsSigmaCompatible`, `Order.orderPolytopeLatticeCount_eq_sum_jordanHolderSet_choose`,
  `Order.one_sub_X_pow_mul_orderPolytopeEhrhartSeries_eq_posetEulerianPoly`,
  `Order.orderPolytopeHStarPoly_eq_posetEulerianPoly`,
  `Order.posetEulerianPoly_eq_of_isNaturalLabeling`,
  `Order.orderPolytopeHStarPoly_eq_canonicalPosetEulerianPoly`,
  `Order.posetEulerianPoly_eq_canonicalPosetEulerianPoly`,
  `Order.one_sub_X_pow_mul_orderPolytopeEhrhartSeries`,
  `Order.coeff_orderPolytopeHStarPoly_nonneg`: Stanley's $P$-partition decomposition via stable
  sorting, the Ehrhart–Eulerian identity $h^*(\mathcal{O}(P); t) = W_{P, \omega}(t)$, independence
  of natural labeling, rationality of the Ehrhart series, and nonnegativity of $h^*$-coefficients.

## References

* Alexander Lazar, Svante Linusson, *Set-Valued Catalan Combinatorics*, arXiv:2410.04860 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Polynomial

namespace Order

/-! ### Natural labelings and Jordan–Hölder sets -/

section NaturalLabeling

/-- A bijection $\omega : P \simeq \mathrm{Fin}\, n$ is a natural labeling of a type $P$ equipped
with `<` if $i < j$ implies $\omega(i) < \omega(j)$ for all $i, j \in P$. -/
def IsNaturalLabeling {P : Type*} [LT P] {n : ℕ} (ω : P ≃ Fin n) : Prop :=
  ∀ ⦃i j : P⦄, i < j → ω i < ω j

/-- Definitional characterization of `Order.IsNaturalLabeling`. -/
theorem isNaturalLabeling_def {P : Type*} [LT P] {n : ℕ} (ω : P ≃ Fin n) :
    IsNaturalLabeling ω = ∀ ⦃i j : P⦄, i < j → ω i < ω j := rfl

@[simp, grind =] lemma isNaturalLabeling_iff {P : Type*} [LT P] {n : ℕ} {ω : P ≃ Fin n} :
    IsNaturalLabeling ω ↔ ∀ ⦃i j : P⦄, i < j → ω i < ω j := Iff.rfl

/-- For a partial order $P$, a bijection $\omega : P \simeq \mathrm{Fin}\, n$ is a natural labeling
if and only if its inverse $\omega^{-1} : \mathrm{Fin}\, n \simeq P$ is a linear extension. -/
theorem isNaturalLabeling_iff_isLinearExtension_symm {P : Type*} [PartialOrder P] {n : ℕ}
    {ω : P ≃ Fin n} : IsNaturalLabeling ω ↔ ω.symm.IsLinearExtension := by
  rw [Equiv.isLinearExtension_iff_strictMono_symm, Equiv.symm_symm]
  rfl

/-- Every natural labeling of a partial order is monotone. -/
theorem IsNaturalLabeling.monotone {P : Type*} [PartialOrder P] {n : ℕ} {ω : P ≃ Fin n}
    (hω : IsNaturalLabeling ω) : Monotone ω := by
  have hle : ω.symm.IsLinearExtension := isNaturalLabeling_iff_isLinearExtension_symm.mp hω
  simpa only [Equiv.symm_symm] using Equiv.isLinearExtension_iff_monotone_symm.mp hle

/-- A chosen natural labeling $\omega : P \simeq \mathrm{Fin}\, |P|$ of a finite partial order $P$,
extracted from `Equiv.exists_isLinearExtension`. -/
noncomputable def naturalLabeling (P : Type*) [PartialOrder P] [Fintype P] :
    P ≃ Fin (Fintype.card P) :=
  (Equiv.exists_isLinearExtension P).choose.symm

/-- The chosen labeling `Order.naturalLabeling P` is a natural labeling of $P$. -/
theorem isNaturalLabeling_naturalLabeling (P : Type*) [PartialOrder P] [Fintype P] :
    IsNaturalLabeling (naturalLabeling P) := by
  rw [isNaturalLabeling_iff_isLinearExtension_symm]
  simpa only [naturalLabeling, Equiv.symm_symm] using
    (Equiv.exists_isLinearExtension P).choose_spec

/-- Every finite partial order $P$ admits a natural labeling $P \simeq \mathrm{Fin}\, |P|$. -/
theorem exists_isNaturalLabeling (P : Type*) [PartialOrder P] [Fintype P] :
    ∃ ω : P ≃ Fin (Fintype.card P), IsNaturalLabeling ω :=
  ⟨naturalLabeling P, isNaturalLabeling_naturalLabeling P⟩

/-- The Jordan–Hölder set $\mathcal{L}(P, \omega)$ of a labeling
$\omega : P \simeq \mathrm{Fin}\, n$ on a type $P$ with `<`: the finset of permutations
$\sigma \in \mathfrak{S}_n$ such that $i < j$ in $P$ implies
$\sigma^{-1}(\omega(i)) < \sigma^{-1}(\omega(j))$. -/
noncomputable def jordanHolderSet (P : Type*) [LT P] {n : ℕ} (ω : P ≃ Fin n) :
    Finset (Equiv.Perm (Fin n)) := by
  classical
  exact Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
    ∀ ⦃i j : P⦄, i < j → σ.symm (ω i) < σ.symm (ω j)

@[simp, grind =] lemma mem_jordanHolderSet {P : Type*} [LT P] {n : ℕ} {ω : P ≃ Fin n}
    {σ : Equiv.Perm (Fin n)} :
    σ ∈ jordanHolderSet P ω ↔ ∀ ⦃i j : P⦄, i < j → σ.symm (ω i) < σ.symm (ω j) := by
  classical
  simp [jordanHolderSet]

/-- A permutation $\sigma$ lies in `Order.jordanHolderSet P ω` if and only if
$\sigma^{-1} \circ \omega$ is a natural labeling of $P$. -/
theorem mem_jordanHolderSet_iff_isNaturalLabeling {P : Type*} [LT P] {n : ℕ} {ω : P ≃ Fin n}
    {σ : Equiv.Perm (Fin n)} :
    σ ∈ jordanHolderSet P ω ↔ IsNaturalLabeling (ω.trans σ.symm) :=
  mem_jordanHolderSet

/-- One-line characterization of `Order.jordanHolderSet P ω`: $\sigma \in \mathcal{L}(P, \omega)$
if and only if whenever $\omega^{-1}(\sigma(a)) < \omega^{-1}(\sigma(b))$ in $P$, we have
$a < b$. -/
theorem mem_jordanHolderSet_iff_oneLine {P : Type*} [LT P] {n : ℕ} {ω : P ≃ Fin n}
    {σ : Equiv.Perm (Fin n)} :
    σ ∈ jordanHolderSet P ω ↔ ∀ ⦃a b : Fin n⦄, ω.symm (σ a) < ω.symm (σ b) → a < b := by
  rw [mem_jordanHolderSet]
  refine ⟨fun h a b hab ↦ ?_, fun h i j hij ↦ ?_⟩
  · simpa only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] using h hab
  · refine h ?_
    simpa only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] using hij

/-- If $\omega$ is a natural labeling of $P$, then the identity permutation lies in
`Order.jordanHolderSet P ω`. -/
theorem one_mem_jordanHolderSet_of_isNaturalLabeling {P : Type*} [LT P] {n : ℕ} {ω : P ≃ Fin n}
    (hω : IsNaturalLabeling ω) : (1 : Equiv.Perm (Fin n)) ∈ jordanHolderSet P ω :=
  mem_jordanHolderSet.mpr fun _ _ hij ↦ hω hij

/-- Non-vacuity witness on the nontrivial chain `Fin 2`: the identity bijection is a natural
labeling. -/
theorem isNaturalLabeling_refl_fin_two : IsNaturalLabeling (Equiv.refl (Fin 2)) :=
  fun _ _ hij ↦ hij

/-- Non-tautology witness on the nontrivial chain `Fin 2`: swapping `0` and `1` is not a natural
labeling. -/
theorem not_isNaturalLabeling_swap_fin_two : ¬ IsNaturalLabeling (Equiv.swap (0 : Fin 2) 1) := by
  intro h
  have hlt := h (show (0 : Fin 2) < 1 by decide)
  exact absurd hlt (by decide)

/-- Non-vacuity witness on `Fin 2`: the identity permutation belongs to the Jordan–Hölder set of
`Fin 2` with its identity labeling. -/
theorem one_mem_jordanHolderSet_fin_two :
    (1 : Equiv.Perm (Fin 2)) ∈ jordanHolderSet (Fin 2) (Equiv.refl (Fin 2)) :=
  one_mem_jordanHolderSet_of_isNaturalLabeling isNaturalLabeling_refl_fin_two

/-- Non-tautology witness on `Fin 2`: swapping `0` and `1` does not belong to the Jordan–Hölder
set of `Fin 2` with its identity labeling. -/
theorem swap_not_mem_jordanHolderSet_fin_two :
    Equiv.swap (0 : Fin 2) 1 ∉ jordanHolderSet (Fin 2) (Equiv.refl (Fin 2)) := by
  rw [mem_jordanHolderSet]
  intro h
  have hlt := h (show (0 : Fin 2) < 1 by decide)
  exact absurd hlt (by decide)

end NaturalLabeling

/-! ### $(P, \omega)$-Eulerian polynomials -/

section PosetEulerianPoly

variable (P : Type*) [LT P] {n : ℕ} (ω : P ≃ Fin n)

/-- The $(P, \omega)$-Eulerian polynomial
$W_{P, \omega}(t) = \sum_{\sigma \in \mathcal{L}(P, \omega)} t^{\mathrm{des}(\sigma)}$
over $\mathbb{N}[X]$. -/
noncomputable def posetEulerianPolyNat : ℕ[X] :=
  ∑ σ ∈ jordanHolderSet P ω, Polynomial.X ^ σ.descentCount

/-- Definitional characterization of `Order.posetEulerianPolyNat`. -/
theorem posetEulerianPolyNat_def :
    posetEulerianPolyNat P ω = ∑ σ ∈ jordanHolderSet P ω, Polynomial.X ^ σ.descentCount := rfl

/-- The $(P, \omega)$-Eulerian polynomial
$W_{P, \omega}(t) = \sum_{\sigma \in \mathcal{L}(P, \omega)} t^{\mathrm{des}(\sigma)}$
over $\mathbb{R}[X]$. -/
noncomputable def posetEulerianPoly : ℝ[X] :=
  ∑ σ ∈ jordanHolderSet P ω, Polynomial.X ^ σ.descentCount

/-- Definitional characterization of `Order.posetEulerianPoly`. -/
theorem posetEulerianPoly_def :
    posetEulerianPoly P ω = ∑ σ ∈ jordanHolderSet P ω, Polynomial.X ^ σ.descentCount := rfl

/-- The real $(P, \omega)$-Eulerian polynomial is the image of `Order.posetEulerianPolyNat P ω`
under the canonical ring homomorphism `ℕ →+* ℝ`. -/
theorem posetEulerianPoly_eq_map_natCast :
    posetEulerianPoly P ω = (posetEulerianPolyNat P ω).map (Nat.castRingHom ℝ) := by
  rw [posetEulerianPoly_def, posetEulerianPolyNat_def, Polynomial.map_sum]
  exact Finset.sum_congr rfl fun σ _ ↦ by simp

/-- The coefficient of $X^j$ in `Order.posetEulerianPolyNat P ω` counts permutations in
`Order.jordanHolderSet P ω` with exactly $j$ descents. -/
theorem coeff_posetEulerianPolyNat (j : ℕ) :
    (posetEulerianPolyNat P ω).coeff j =
      ((jordanHolderSet P ω).filter fun σ ↦ σ.descentCount = j).card := by
  rw [posetEulerianPolyNat_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_X_pow]
  rw [Finset.sum_boole, Nat.cast_id]
  exact congrArg Finset.card (Finset.ext fun σ ↦ by simp [eq_comm])

/-- The coefficient of $X^j$ in `Order.posetEulerianPoly P ω` is the real cast of the number of
permutations in `Order.jordanHolderSet P ω` with exactly $j$ descents. -/
theorem coeff_posetEulerianPoly (j : ℕ) :
    (posetEulerianPoly P ω).coeff j =
      (((jordanHolderSet P ω).filter fun σ ↦ σ.descentCount = j).card : ℝ) := by
  rw [posetEulerianPoly_eq_map_natCast, Polynomial.coeff_map, coeff_posetEulerianPolyNat]
  rfl

/-- The natural degree of `Order.posetEulerianPolyNat P ω` is at most $n - 1$. -/
theorem natDegree_posetEulerianPolyNat_le : (posetEulerianPolyNat P ω).natDegree ≤ n - 1 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
  rw [coeff_posetEulerianPolyNat, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun σ _ hdes ↦ absurd (hdes ▸ σ.descentCount_le_pred) (not_le_of_gt hj)

/-- The natural degree of `Order.posetEulerianPoly P ω` is at most $n - 1$. -/
theorem natDegree_posetEulerianPoly_le : (posetEulerianPoly P ω).natDegree ≤ n - 1 := by
  rw [posetEulerianPoly_eq_map_natCast]
  exact Polynomial.natDegree_map_le.trans (natDegree_posetEulerianPolyNat_le P ω)

end PosetEulerianPoly

section CanonicalPosetEulerianPoly

variable (P : Type*) [PartialOrder P] [Fintype P]

/-- The canonical $P$-Eulerian polynomial $W_P(t) \in \mathbb{N}[X]$, evaluated at
`Order.naturalLabeling P`. -/
noncomputable def canonicalPosetEulerianPolyNat : ℕ[X] :=
  posetEulerianPolyNat P (naturalLabeling P)

/-- Definitional characterization of `Order.canonicalPosetEulerianPolyNat`. -/
theorem canonicalPosetEulerianPolyNat_def :
    canonicalPosetEulerianPolyNat P = posetEulerianPolyNat P (naturalLabeling P) := rfl

/-- The canonical $P$-Eulerian polynomial $W_P(t) \in \mathbb{R}[X]$, evaluated at
`Order.naturalLabeling P`. -/
noncomputable def canonicalPosetEulerianPoly : ℝ[X] :=
  posetEulerianPoly P (naturalLabeling P)

/-- Definitional characterization of `Order.canonicalPosetEulerianPoly`. -/
theorem canonicalPosetEulerianPoly_def :
    canonicalPosetEulerianPoly P = posetEulerianPoly P (naturalLabeling P) := rfl

/-- `Order.canonicalPosetEulerianPoly P` is the image of `Order.canonicalPosetEulerianPolyNat P`
under `Nat.castRingHom ℝ`. -/
theorem canonicalPosetEulerianPoly_eq_map_natCast :
    canonicalPosetEulerianPoly P = (canonicalPosetEulerianPolyNat P).map (Nat.castRingHom ℝ) :=
  posetEulerianPoly_eq_map_natCast P (naturalLabeling P)

end CanonicalPosetEulerianPoly

/-! ### Ehrhart series and intrinsic $h^*$-polynomial -/

section EhrhartSeries

/-- The Ehrhart formal power series $\sum_{k \ge 0} |k \mathcal{O}(P) \cap \mathbb{Z}^P| X^k$ of
the order polytope $\mathcal{O}(P)$. -/
noncomputable def orderPolytopeEhrhartSeries (P : Type*) [LE P] : PowerSeries ℝ :=
  PowerSeries.mk fun k ↦ (orderPolytopeLatticeCount P k : ℝ)

/-- Definitional characterization of `Order.orderPolytopeEhrhartSeries`. -/
theorem orderPolytopeEhrhartSeries_def (P : Type*) [LE P] :
    orderPolytopeEhrhartSeries P = PowerSeries.mk fun k ↦ (orderPolytopeLatticeCount P k : ℝ) := rfl

@[simp, grind =] lemma coeff_orderPolytopeEhrhartSeries (P : Type*) [LE P] (k : ℕ) :
    PowerSeries.coeff k (orderPolytopeEhrhartSeries P) = (orderPolytopeLatticeCount P k : ℝ) := by
  rw [orderPolytopeEhrhartSeries_def, PowerSeries.coeff_mk]

/-- The intrinsic $h^*$-polynomial of the order polytope $\mathcal{O}(P)$ of a finite type with
`≤`, defined as the degree-$\le |P|$ truncation of
$(1 - X)^{|P| + 1} \mathrm{Ehr}_{\mathcal{O}(P)}(X)$. -/
noncomputable def orderPolytopeHStarPoly (P : Type*) [LE P] [Fintype P] : ℝ[X] :=
  ∑ j ∈ Finset.range (Fintype.card P + 1),
    Polynomial.C
      (PowerSeries.coeff j
        ((1 - PowerSeries.X) ^ (Fintype.card P + 1) * orderPolytopeEhrhartSeries P)) *
      Polynomial.X ^ j

/-- Definitional characterization of `Order.orderPolytopeHStarPoly`. -/
theorem orderPolytopeHStarPoly_def (P : Type*) [LE P] [Fintype P] :
    orderPolytopeHStarPoly P =
      ∑ j ∈ Finset.range (Fintype.card P + 1),
        Polynomial.C
          (PowerSeries.coeff j
            ((1 - PowerSeries.X) ^ (Fintype.card P + 1) * orderPolytopeEhrhartSeries P)) *
          Polynomial.X ^ j := rfl

/-- For $j \le |P|$, the $j$-th coefficient of `Order.orderPolytopeHStarPoly P` equals the $j$-th
coefficient of $(1 - X)^{|P| + 1} \mathrm{Ehr}_{\mathcal{O}(P)}(X)$. -/
theorem coeff_orderPolytopeHStarPoly_of_le (P : Type*) [LE P] [Fintype P] {j : ℕ}
    (hj : j ≤ Fintype.card P) :
    (orderPolytopeHStarPoly P).coeff j =
      PowerSeries.coeff j
        ((1 - PowerSeries.X) ^ (Fintype.card P + 1) * orderPolytopeEhrhartSeries P) := by
  rw [orderPolytopeHStarPoly_def, Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [hij.symm]
  · exact fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hmem

/-- For $j > |P|$, the $j$-th coefficient of `Order.orderPolytopeHStarPoly P` vanishes. -/
theorem coeff_orderPolytopeHStarPoly_of_gt (P : Type*) [LE P] [Fintype P] {j : ℕ}
    (hj : Fintype.card P < j) :
    (orderPolytopeHStarPoly P).coeff j = 0 := by
  rw [orderPolytopeHStarPoly_def, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi' : i < Fintype.card P + 1 := Finset.mem_range.mp hi
  simp [show j ≠ i by omega]

/-- The natural degree of `Order.orderPolytopeHStarPoly P` is at most $|P|$. -/
theorem natDegree_orderPolytopeHStarPoly_le (P : Type*) [LE P] [Fintype P] :
    (orderPolytopeHStarPoly P).natDegree ≤ Fintype.card P :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hj ↦ coeff_orderPolytopeHStarPoly_of_gt P hj

end EhrhartSeries

/-! ### $\sigma$-compatible sequences and Stanley's $P$-partition theorem -/

section StanleyPPartition

attribute [local instance] Equiv.Perm.instDecidablePredIsDescentAt

/-- A sequence $h : \mathrm{Fin}\, n \to \mathrm{Fin}\, (k + 1)$ is compatible with a permutation
$\sigma \in \mathfrak{S}_n$ if $h$ is weakly increasing and strictly increases at every descent of
$\sigma$. -/
def IsSigmaCompatible {n k : ℕ} (σ : Equiv.Perm (Fin n)) (h : Fin n → Fin (k + 1)) : Prop :=
  Monotone h ∧
    ∀ (i : Fin n) (hi : (i : ℕ) + 1 < n), σ.IsDescentAt i → h i < h ⟨(i : ℕ) + 1, hi⟩

/-- Definitional characterization of `Order.IsSigmaCompatible`. -/
theorem isSigmaCompatible_def {n k : ℕ} (σ : Equiv.Perm (Fin n)) (h : Fin n → Fin (k + 1)) :
    IsSigmaCompatible σ h =
      (Monotone h ∧
        ∀ (i : Fin n) (hi : (i : ℕ) + 1 < n), σ.IsDescentAt i → h i < h ⟨(i : ℕ) + 1, hi⟩) := rfl

@[simp, grind =] lemma isSigmaCompatible_iff {n k : ℕ} {σ : Equiv.Perm (Fin n)}
    {h : Fin n → Fin (k + 1)} :
    IsSigmaCompatible σ h ↔
      Monotone h ∧
        ∀ (i : Fin n) (hi : (i : ℕ) + 1 < n), σ.IsDescentAt i → h i < h ⟨(i : ℕ) + 1, hi⟩ :=
  Iff.rfl

/-- Non-vacuity witness on `Fin 2`: the strictly increasing identity sequence `Fin 2 → Fin 2` is
compatible with `Equiv.swap 0 1`. -/
theorem isSigmaCompatible_swap_fin_two :
    IsSigmaCompatible (Equiv.swap (0 : Fin 2) 1) (id : Fin 2 → Fin 2) := by
  refine ⟨monotone_id, fun i hi _ ↦ ?_⟩
  exact Fin.lt_def.mpr (Nat.lt_succ_self (i : ℕ))

/-- Non-tautology witness on `Fin 2`: the constant zero sequence `Fin 2 → Fin 2` is not compatible
with `Equiv.swap 0 1`, since `0` is a descent of the swap. -/
theorem not_isSigmaCompatible_swap_fin_two :
    ¬ IsSigmaCompatible (Equiv.swap (0 : Fin 2) 1) (fun _ : Fin 2 ↦ (0 : Fin 2)) := by
  intro h
  have hdes : (Equiv.swap (0 : Fin 2) 1).IsDescentAt 0 := ⟨by decide, by decide⟩
  have hlt := h.2 0 (by decide) hdes
  exact lt_irrefl _ hlt

private lemma monotone_of_le_succ {n : ℕ} {α : Type*} [Preorder α] {f : Fin n → α}
    (hstep : ∀ (i : Fin n) (hi : (i : ℕ) + 1 < n), f i ≤ f ⟨(i : ℕ) + 1, hi⟩) : Monotone f := by
  rcases n with _ | m
  · exact Subsingleton.monotone f
  · exact Fin.monotone_iff_le_succ.mpr fun i ↦ hstep i.castSucc (Nat.succ_lt_succ i.isLt)

private lemma strictMono_of_lt_succ {n : ℕ} {α : Type*} [Preorder α] {f : Fin n → α}
    (hstep : ∀ (i : Fin n) (hi : (i : ℕ) + 1 < n), f i < f ⟨(i : ℕ) + 1, hi⟩) : StrictMono f := by
  rcases n with _ | m
  · exact Subsingleton.strictMono f
  · exact Fin.strictMono_iff_lt_succ.mpr fun i ↦ hstep i.castSucc (Nat.succ_lt_succ i.isLt)

private lemma orderEmbedding_add_sub_le {n m : ℕ} (e : Fin n ↪o Fin m) {a b : Fin n}
    (hab : a ≤ b) : (e a : ℕ) + ((b : ℕ) - (a : ℕ)) ≤ (e b : ℕ) := by
  have haux : ∀ d (j : Fin n), (j : ℕ) = (a : ℕ) + d → (e a : ℕ) + d ≤ (e j : ℕ) := by
    intro d
    induction d with
    | zero => intro j hj; exact (Fin.ext (by omega) : j = a) ▸ le_rfl
    | succ d ih =>
      intro j hj
      let prev : Fin n := ⟨(a : ℕ) + d, by omega⟩
      have h1 := ih prev rfl
      have h2 : (e prev : ℕ) < (e j : ℕ) :=
        Fin.lt_def.mp (e.strictMono (Fin.lt_def.mpr (by simp [prev]; omega)))
      omega
  exact haux ((b : ℕ) - (a : ℕ)) b (by omega)

private lemma orderEmbedding_val_ge {n m : ℕ} (e : Fin n ↪o Fin m) (i : Fin n) :
    (i : ℕ) ≤ (e i : ℕ) := by
  let z : Fin n := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
  have hz := orderEmbedding_add_sub_le e (a := z) (b := i) (Fin.le_def.mpr (by simp [z]))
  simp only [z, Nat.sub_zero] at hz
  omega

private def descentPrefixCount {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  (σ.descentSet.filter (· < i)).card

private def ascentPrefixCount {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  (i : ℕ) - descentPrefixCount σ i

private lemma descentPrefixCount_le_val {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    descentPrefixCount σ i ≤ (i : ℕ) := by
  have hsub : (σ.descentSet.filter (· < i)).image Fin.val ⊆ Finset.range (i : ℕ) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
    exact Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hj).2)
  calc
    descentPrefixCount σ i = ((σ.descentSet.filter (· < i)).image Fin.val).card :=
      (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ (Finset.range (i : ℕ)).card := Finset.card_le_card hsub
    _ = (i : ℕ) := Finset.card_range _

private lemma descentPrefixCount_le_descentCount {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    descentPrefixCount σ i ≤ σ.descentCount := by
  rw [descentPrefixCount, Equiv.Perm.descentCount_def]
  exact Finset.card_filter_le _ _

private lemma descentPrefixCount_succ {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n)
    (hi : (i : ℕ) + 1 < n) :
    descentPrefixCount σ ⟨(i : ℕ) + 1, hi⟩ =
      descentPrefixCount σ i + if σ.IsDescentAt i then 1 else 0 := by
  let i' : Fin n := ⟨(i : ℕ) + 1, hi⟩
  have hlt : ∀ j : Fin n, j < i' ↔ j < i ∨ j = i := fun j ↦ by
    simp only [Fin.lt_def, Fin.ext_iff, i']; omega
  change (σ.descentSet.filter (· < i')).card = _
  by_cases hdes : σ.IsDescentAt i
  · have hset : σ.descentSet.filter (· < i') = insert i (σ.descentSet.filter (· < i)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_insert, hlt]
      exact ⟨fun ⟨hj, hji⟩ ↦ hji.elim (fun h ↦ Or.inr ⟨hj, h⟩) Or.inl,
        fun h ↦ h.elim (fun heq ↦ ⟨heq ▸ (Equiv.Perm.mem_descentSet_iff σ i).mpr hdes, Or.inr heq⟩)
          fun ⟨hj, hji⟩ ↦ ⟨hj, Or.inl hji⟩⟩
    rw [hset, Finset.card_insert_of_notMem (by simp), ite_eq_left hdes]; rfl
  · have hset : σ.descentSet.filter (· < i') = σ.descentSet.filter (· < i) := by
      ext j; simp only [Finset.mem_filter, hlt]
      exact ⟨fun ⟨hj, hji⟩ ↦ ⟨hj, hji.resolve_right fun h ↦
          hdes (h ▸ (Equiv.Perm.mem_descentSet_iff σ j).mp hj)⟩,
        fun ⟨hj, hji⟩ ↦ ⟨hj, Or.inl hji⟩⟩
    rw [hset, ite_eq_right hdes, add_zero]; rfl

private lemma ascentPrefixCount_succ {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n)
    (hi : (i : ℕ) + 1 < n) :
    ascentPrefixCount σ ⟨(i : ℕ) + 1, hi⟩ =
      ascentPrefixCount σ i + if σ.IsDescentAt i then 0 else 1 := by
  have hle := descentPrefixCount_le_val σ i
  have hsucc := descentPrefixCount_succ σ i hi
  simp only [ascentPrefixCount] at hle ⊢
  split_ifs at hsucc ⊢ <;> omega

private lemma ascentPrefixCount_add_descentCount_le {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ascentPrefixCount σ i + σ.descentCount ≤ n - 1 := by
  have hsplit : descentPrefixCount σ i + (σ.descentSet.filter fun j ↦ ¬ j < i).card =
      σ.descentCount := by
    rw [descentPrefixCount, Equiv.Perm.descentCount_def]
    exact Finset.card_filter_add_card_filter_not _
  have hsub : (σ.descentSet.filter fun j ↦ ¬ j < i).image Fin.val ⊆ Finset.Ico (i : ℕ) (n - 1) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
    have hj' := Finset.mem_filter.mp hj
    rcases (Equiv.Perm.isDescentAt_iff σ j).mp
      ((Equiv.Perm.mem_descentSet_iff σ j).mp hj'.1) with ⟨hjlt, _⟩
    have : ¬ (j : ℕ) < (i : ℕ) := hj'.2
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have htail : (σ.descentSet.filter fun j ↦ ¬ j < i).card ≤ (n - 1) - (i : ℕ) := by
    calc
      (σ.descentSet.filter fun j ↦ ¬ j < i).card =
          ((σ.descentSet.filter fun j ↦ ¬ j < i).image Fin.val).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ ≤ (Finset.Ico (i : ℕ) (n - 1)).card := Finset.card_le_card hsub
      _ = (n - 1) - (i : ℕ) := Nat.card_Ico _ _
  have hle := descentPrefixCount_le_val σ i
  have hi : (i : ℕ) < n := i.isLt
  simp only [ascentPrefixCount]
  omega

private def sigmaCompatibleEquivOrderEmbedding {n k : ℕ} (σ : Equiv.Perm (Fin n)) :
    {h : Fin n → Fin (k + 1) // IsSigmaCompatible σ h} ≃
      (Fin n ↪o Fin (k + n - σ.descentCount)) where
  toFun h :=
    OrderEmbedding.ofStrictMono
      (fun i ↦ ⟨(h.val i : ℕ) + ascentPrefixCount σ i, by
        have h1 : (h.val i : ℕ) ≤ k := Nat.le_of_lt_succ (h.val i).isLt
        have h2 := ascentPrefixCount_add_descentCount_le σ i
        have hi : (i : ℕ) < n := i.isLt
        omega⟩)
      (strictMono_of_lt_succ fun i hi ↦ by
        simp only [Fin.lt_def]
        rw [ascentPrefixCount_succ σ i hi]
        by_cases hdes : σ.IsDescentAt i
        · have hlt : (h.val i : ℕ) < (h.val ⟨(i : ℕ) + 1, hi⟩ : ℕ) := h.property.2 i hi hdes
          simp only [hdes, ↓reduceIte, add_zero]; omega
        · have hle : (h.val i : ℕ) ≤ (h.val ⟨(i : ℕ) + 1, hi⟩ : ℕ) :=
            h.property.1 (Fin.le_def.mpr (Nat.le_succ (i : ℕ)))
          simp only [hdes, ↓reduceIte]; omega)
  invFun e :=
    ⟨fun i ↦ ⟨(e i : ℕ) - ascentPrefixCount σ i, by
      have hi : (i : ℕ) < n := i.isLt
      let last : Fin n := ⟨n - 1, by omega⟩
      have hlast : (e i : ℕ) + ((n - 1) - (i : ℕ)) ≤ (e last : ℕ) := by
        simpa only [last] using
          orderEmbedding_add_sub_le e (a := i) (b := last) (Fin.le_def.mpr (by simp [last]; omega))
      have hlt : (e last : ℕ) < k + n - σ.descentCount := (e last).isLt
      have hdes_le : σ.descentCount ≤ n - 1 := σ.descentCount_le_pred
      have hpref_le := descentPrefixCount_le_descentCount σ i
      have hval_le := descentPrefixCount_le_val σ i
      simp only [ascentPrefixCount]
      omega⟩,
      ⟨monotone_of_le_succ fun i hi ↦ by
        simp only [Fin.le_def]
        rw [ascentPrefixCount_succ σ i hi]
        have hlt : (e i : ℕ) < (e ⟨(i : ℕ) + 1, hi⟩ : ℕ) :=
          e.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self (i : ℕ)))
        split_ifs <;> omega,
      fun i hi hdes ↦ by
        simp only [Fin.lt_def]
        rw [ascentPrefixCount_succ σ i hi]
        simp only [hdes, ↓reduceIte, add_zero]
        have hlt : (e i : ℕ) < (e ⟨(i : ℕ) + 1, hi⟩ : ℕ) :=
          e.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self (i : ℕ)))
        have h0 := orderEmbedding_val_ge e i
        have ha : ascentPrefixCount σ i ≤ (i : ℕ) := Nat.sub_le _ _
        omega⟩⟩
  left_inv h := by ext i; simp
  right_inv e := by
    ext i
    simp only [OrderEmbedding.coe_ofStrictMono]
    have h0 := orderEmbedding_val_ge e i
    have ha : ascentPrefixCount σ i ≤ (i : ℕ) := Nat.sub_le _ _
    omega

private def orderEmbeddingFinEquivPowersetCard (n m : ℕ) :
    (Fin n ↪o Fin m) ≃ {s : Finset (Fin m) // s ∈ (Finset.univ : Finset (Fin m)).powersetCard n}
  where
  toFun e :=
    ⟨Finset.univ.map e.toEmbedding, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp⟩⟩
  invFun s := s.val.orderEmbOfFin (Finset.mem_powersetCard.mp s.property).2
  left_inv e :=
    (Finset.orderEmbOfFin_unique' _ fun i ↦ Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩).symm
  right_inv s := by ext x; simp [Finset.map_orderEmbOfFin_univ]

private lemma natCard_sigmaCompatible {n k : ℕ} (σ : Equiv.Perm (Fin n)) :
    Nat.card {h : Fin n → Fin (k + 1) // IsSigmaCompatible σ h} =
      (k + n - σ.descentCount).choose n := by
  have heq := (sigmaCompatibleEquivOrderEmbedding (k := k) σ).trans
    (orderEmbeddingFinEquivPowersetCard n (k + n - σ.descentCount))
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

private lemma sort_mem_jordanHolderSet {P : Type*} [PartialOrder P] {n k : ℕ}
    {ω : P ≃ Fin n} (hω : IsNaturalLabeling ω) (f : P →o Fin (k + 1)) :
    Tuple.sort (f ∘ ω.symm) ∈ jordanHolderSet P ω := by
  rw [mem_jordanHolderSet]
  intro i j hij
  set g : Fin n → Fin (k + 1) := f ∘ ω.symm
  set σ : Equiv.Perm (Fin n) := Tuple.sort g
  have hωij : ω i < ω j := hω hij
  have hgij : g (ω i) ≤ g (ω j) := by
    simpa only [g, Function.comp_apply, Equiv.symm_apply_apply] using f.monotone hij.le
  rcases eq_or_lt_of_le hgij with heq | hlt
  · have hle : σ.symm (ω i) ≤ σ.symm (ω j) :=
      ((Tuple.isStable_iff g σ).mp (Tuple.isStable_sort g) heq).mp hωij.le
    exact lt_of_le_of_ne hle fun h ↦ hωij.ne (σ.symm.injective h)
  · by_contra hge
    have hmono : (g ∘ σ) (σ.symm (ω j)) ≤ (g ∘ σ) (σ.symm (ω i)) :=
      Tuple.monotone_sort g (le_of_not_gt hge)
    have hge' : g (ω j) ≤ g (ω i) := by
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hmono
    exact not_lt_of_ge hge' hlt

private lemma isSigmaCompatible_comp_sort {n k : ℕ} (g : Fin n → Fin (k + 1)) :
    IsSigmaCompatible (Tuple.sort g) (g ∘ Tuple.sort g) := by
  refine ⟨Tuple.monotone_sort g, fun i hi hdes ↦ ?_⟩
  rcases (Equiv.Perm.isDescentAt_iff (Tuple.sort g) i).mp hdes with ⟨_, hlt⟩
  have hle : (g ∘ Tuple.sort g) i ≤ (g ∘ Tuple.sort g) ⟨(i : ℕ) + 1, hi⟩ :=
    Tuple.monotone_sort g (Fin.le_def.mpr (Nat.le_succ (i : ℕ)))
  refine lt_of_le_of_ne hle fun heq ↦
    not_lt_of_ge (Tuple.isStable_sort g (Fin.le_def.mpr (Nat.le_succ (i : ℕ))) heq) hlt

private lemma isStable_of_isSigmaCompatible {n k : ℕ} {σ : Equiv.Perm (Fin n)}
    {h : Fin n → Fin (k + 1)} (hcompat : IsSigmaCompatible σ h) :
    IsStable (h ∘ σ.symm) σ := by
  intro a b hab heq
  have hEq : h a = h b := by
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using heq
  have haux : ∀ d (j : Fin n), (j : ℕ) = (a : ℕ) + d → j ≤ b → σ a ≤ σ j := by
    intro d
    induction d with
    | zero => intro j hj _; exact (Fin.ext (by omega) : j = a) ▸ le_rfl
    | succ d ih =>
      intro j hj hjb
      let prev : Fin n := ⟨(a : ℕ) + d, by omega⟩
      have h1 : σ a ≤ σ prev := ih prev rfl (Fin.le_def.mpr (by simp [prev]; omega))
      have hval_eq : h prev = h j := le_antisymm
        (hcompat.1 (Fin.le_def.mpr (by simp [prev]; omega)))
        ((hcompat.1 hjb).trans (hEq.symm.le.trans (hcompat.1 (Fin.le_def.mpr (by simp [prev])))))
      have h2 : σ prev ≤ σ j := by
        by_contra hgt
        have hprev_lt : (prev : ℕ) + 1 < n := by simp [prev]; omega
        have hj' : j = ⟨(prev : ℕ) + 1, hprev_lt⟩ := Fin.ext (by simp [prev]; omega)
        have hdes : σ.IsDescentAt prev := ⟨hprev_lt, hj' ▸ lt_of_not_ge hgt⟩
        exact (hj' ▸ hcompat.2 prev hprev_lt hdes).ne hval_eq
      exact h1.trans h2
  exact haux ((b : ℕ) - (a : ℕ)) b (by omega) le_rfl

private def orderHomEquivSigmaCompatible {P : Type*} [PartialOrder P] {n k : ℕ}
    {ω : P ≃ Fin n} (hω : IsNaturalLabeling ω) :
    (P →o Fin (k + 1)) ≃
      Σ σ : jordanHolderSet P ω, {h : Fin n → Fin (k + 1) // IsSigmaCompatible σ.val h} where
  toFun f :=
    ⟨⟨Tuple.sort (f ∘ ω.symm), sort_mem_jordanHolderSet hω f⟩,
      ⟨(f ∘ ω.symm) ∘ Tuple.sort (f ∘ ω.symm), isSigmaCompatible_comp_sort (f ∘ ω.symm)⟩⟩
  invFun p :=
    { toFun := fun x ↦ p.2.val (p.1.val.symm (ω x))
      monotone' := fun x y hxy ↦
        (eq_or_lt_of_le hxy).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
          p.2.property.1 (mem_jordanHolderSet.mp p.1.property hlt).le }
  left_inv f := DFunLike.ext _ _ fun x ↦ by simp
  right_inv p := by
    rcases p with ⟨⟨σ, hσ⟩, ⟨h, hcompat⟩⟩
    have hcomp : (fun x ↦ h (σ.symm (ω x))) ∘ ω.symm = h ∘ σ.symm := funext fun _ ↦ by simp
    have hsort : Tuple.sort (h ∘ σ.symm) = σ := by
      symm
      refine Tuple.eq_sort_iff.mpr ⟨?_, isStable_of_isSigmaCompatible hcompat⟩
      simpa only [show (h ∘ σ.symm) ∘ σ = h from funext fun _ ↦ by simp] using hcompat.1
    have hmk : ∀ (τ : Equiv.Perm (Fin n)) (hτ : τ ∈ jordanHolderSet P ω)
        (f' : Fin n → Fin (k + 1)) (hf' : IsSigmaCompatible τ f'), τ = σ → f' = h →
        (⟨⟨τ, hτ⟩, ⟨f', hf'⟩⟩ :
          Σ s : jordanHolderSet P ω, {h : Fin n → Fin (k + 1) // IsSigmaCompatible s.val h}) =
          ⟨⟨σ, hσ⟩, ⟨h, hcompat⟩⟩ := by
      rintro _ _ _ _ rfl rfl; rfl
    refine hmk _ _ _ _
      (by change Tuple.sort ((fun x ↦ h (σ.symm (ω x))) ∘ ω.symm) = σ; rw [hcomp, hsort])
      (funext fun i ↦ by
        change ((fun x ↦ h (σ.symm (ω x))) ∘ ω.symm)
          (Tuple.sort ((fun x ↦ h (σ.symm (ω x))) ∘ ω.symm) i) = h i
        rw [hcomp, hsort]; simp)

/-- Stanley's $P$-partition lattice-point identity: for any finite partial order $P$ and any
natural labeling $\omega : P \simeq \mathrm{Fin}\, n$, the number of lattice points in
$k \mathcal{O}(P)$ equals
$\sum_{\sigma \in \mathcal{L}(P, \omega)} \binom{k + n - \mathrm{des}(\sigma)}{n}$. -/
theorem orderPolytopeLatticeCount_eq_sum_jordanHolderSet_choose {P : Type*} [PartialOrder P]
    {n : ℕ} {ω : P ≃ Fin n} (hω : IsNaturalLabeling ω) (k : ℕ) :
    orderPolytopeLatticeCount P k =
      ∑ σ ∈ jordanHolderSet P ω, (k + n - σ.descentCount).choose n := by
  classical
  rw [orderPolytopeLatticeCount_eq_card_orderHom,
    Nat.card_congr (orderHomEquivSigmaCompatible (k := k) hω), Nat.card_eq_fintype_card,
    Fintype.card_sigma, Finset.univ_eq_attach,
    ← Finset.sum_attach (jordanHolderSet P ω) (fun σ ↦ (k + n - σ.descentCount).choose n)]
  exact Finset.sum_congr rfl fun σ _ ↦ by rw [← Nat.card_eq_fintype_card, natCard_sigmaCompatible]

private lemma one_sub_X_mul_choose_series (n : ℕ) :
    (1 - PowerSeries.X) * PowerSeries.mk (fun k ↦ ((k + (n + 1)).choose (n + 1) : ℝ)) =
      PowerSeries.mk (fun k ↦ ((k + n).choose n : ℝ)) := by
  ext k
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  rcases k with _ | k
  · simp [Nat.choose_self]
  · rw [← pow_one PowerSeries.X, PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_mk]
    have hpas : (k + 1 + (n + 1)).choose (n + 1) =
        (k + (n + 1)).choose n + (k + (n + 1)).choose (n + 1) := by
      rw [show k + 1 + (n + 1) = (k + (n + 1)) + 1 by omega, Nat.choose_succ_succ]
    have hcast : ((k + 1 + (n + 1)).choose (n + 1) : ℝ) =
        ((k + (n + 1)).choose n : ℝ) + ((k + (n + 1)).choose (n + 1) : ℝ) := by exact_mod_cast hpas
    rw [show k + 1 + n = k + (n + 1) by omega, hcast, add_sub_cancel_right]

private lemma one_sub_X_pow_mul_choose_series (n : ℕ) :
    (1 - PowerSeries.X) ^ (n + 1) * PowerSeries.mk (fun k ↦ ((k + n).choose n : ℝ)) = 1 := by
  induction n with
  | zero =>
    ext k; rw [pow_one, sub_mul, one_mul, map_sub]
    rcases k with _ | k
    · simp
    · rw [← pow_one PowerSeries.X, PowerSeries.coeff_X_pow_mul]; simp
  | succ n ih => rw [pow_succ, mul_assoc, one_sub_X_mul_choose_series, ih]

private lemma one_sub_X_pow_mul_shifted_choose_series {n d : ℕ} (hd : d ≤ n) :
    (1 - PowerSeries.X) ^ (n + 1) * PowerSeries.mk (fun k ↦ ((k + n - d).choose n : ℝ)) =
      PowerSeries.X ^ d := by
  have hshift : PowerSeries.mk (fun k ↦ ((k + n - d).choose n : ℝ)) =
      PowerSeries.X ^ d * PowerSeries.mk (fun k ↦ ((k + n).choose n : ℝ)) := by
    ext k; rw [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul']
    split_ifs with hdk
    · rw [PowerSeries.coeff_mk, show k - d + n = k + n - d by omega]
    · simp [Nat.choose_eq_zero_of_lt (show k + n - d < n by omega)]
  rw [hshift, ← mul_assoc, mul_comm ((1 - PowerSeries.X) ^ (n + 1)) (PowerSeries.X ^ d),
    mul_assoc, one_sub_X_pow_mul_choose_series, mul_one]

/-- For every natural labeling $\omega : P \simeq \mathrm{Fin}\, n$ of a finite partial order $P$,
multiplying the Ehrhart series of $\mathcal{O}(P)$ by $(1 - X)^{|P| + 1}$ produces the
$(P, \omega)$-Eulerian polynomial $W_{P, \omega}(X)$. -/
theorem one_sub_X_pow_mul_orderPolytopeEhrhartSeries_eq_posetEulerianPoly {P : Type*}
    [PartialOrder P] [Fintype P] {n : ℕ} {ω : P ≃ Fin n} (hω : IsNaturalLabeling ω) :
    (1 - PowerSeries.X) ^ (Fintype.card P + 1) * orderPolytopeEhrhartSeries P =
      (posetEulerianPoly P ω : PowerSeries ℝ) := by
  have hn : Fintype.card P = n := (Fintype.card_congr ω).trans (Fintype.card_fin n)
  rw [hn]
  have hehr : orderPolytopeEhrhartSeries P =
      ∑ σ ∈ jordanHolderSet P ω,
        PowerSeries.mk (fun k ↦ ((k + n - σ.descentCount).choose n : ℝ)) := by
    ext k
    rw [coeff_orderPolytopeEhrhartSeries,
      orderPolytopeLatticeCount_eq_sum_jordanHolderSet_choose hω, map_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [PowerSeries.coeff_mk]
  have hpoly : (posetEulerianPoly P ω : PowerSeries ℝ) =
      ∑ σ ∈ jordanHolderSet P ω, PowerSeries.X ^ σ.descentCount := by
    ext j
    rw [Polynomial.coeff_coe, posetEulerianPoly_def, Polynomial.finsetSum_coeff, map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Polynomial.coeff_X_pow, PowerSeries.coeff_X_pow]
  rw [hehr, Finset.mul_sum, hpoly]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  exact one_sub_X_pow_mul_shifted_choose_series (σ.descentCount_le_pred.trans (Nat.sub_le n 1))

/-- Stanley's theorem for order polytopes: for every natural labeling
$\omega : P \simeq \mathrm{Fin}\, n$ of a finite partial order $P$, the intrinsic $h^*$-polynomial
of $\mathcal{O}(P)$ equals the $(P, \omega)$-Eulerian polynomial $W_{P, \omega}$. -/
theorem orderPolytopeHStarPoly_eq_posetEulerianPoly {P : Type*} [PartialOrder P] [Fintype P]
    {n : ℕ} {ω : P ≃ Fin n} (hω : IsNaturalLabeling ω) :
    orderPolytopeHStarPoly P = posetEulerianPoly P ω := by
  have hn : Fintype.card P = n := (Fintype.card_congr ω).trans (Fintype.card_fin n)
  ext j
  by_cases hj : j ≤ Fintype.card P
  · rw [coeff_orderPolytopeHStarPoly_of_le P hj,
      one_sub_X_pow_mul_orderPolytopeEhrhartSeries_eq_posetEulerianPoly hω,
      Polynomial.coeff_coe]
  · have hgt : Fintype.card P < j := Nat.lt_of_not_ge hj
    rw [coeff_orderPolytopeHStarPoly_of_gt P hgt]
    have hdeg : (posetEulerianPoly P ω).natDegree < j :=
      lt_of_le_of_lt ((natDegree_posetEulerianPoly_le P ω).trans (Nat.sub_le n 1)) (hn ▸ hgt)
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt hdeg).symm

/-- The real $(P, \omega)$-Eulerian polynomial $W_{P, \omega}$ is independent of the choice of
natural labeling $\omega$. -/
theorem posetEulerianPoly_eq_of_isNaturalLabeling {P : Type*} [PartialOrder P] {n₁ n₂ : ℕ}
    {ω₁ : P ≃ Fin n₁} {ω₂ : P ≃ Fin n₂} (hω₁ : IsNaturalLabeling ω₁)
    (hω₂ : IsNaturalLabeling ω₂) :
    posetEulerianPoly P ω₁ = posetEulerianPoly P ω₂ := by
  have : Fintype P := Fintype.ofEquiv (Fin n₁) ω₁.symm
  rw [← orderPolytopeHStarPoly_eq_posetEulerianPoly hω₁,
    ← orderPolytopeHStarPoly_eq_posetEulerianPoly hω₂]

/-- The natural-coefficient $(P, \omega)$-Eulerian polynomial $W_{P, \omega} \in \mathbb{N}[X]$ is
independent of the choice of natural labeling $\omega$. -/
theorem posetEulerianPolyNat_eq_of_isNaturalLabeling {P : Type*} [PartialOrder P] {n₁ n₂ : ℕ}
    {ω₁ : P ≃ Fin n₁} {ω₂ : P ≃ Fin n₂} (hω₁ : IsNaturalLabeling ω₁)
    (hω₂ : IsNaturalLabeling ω₂) :
    posetEulerianPolyNat P ω₁ = posetEulerianPolyNat P ω₂ := by
  have hreal := posetEulerianPoly_eq_of_isNaturalLabeling hω₁ hω₂
  rw [posetEulerianPoly_eq_map_natCast, posetEulerianPoly_eq_map_natCast] at hreal
  exact Polynomial.map_injective (Nat.castRingHom ℝ) Nat.cast_injective hreal

/-- Stanley's theorem for the canonical $P$-Eulerian polynomial:
$h^*(\mathcal{O}(P); t) = W_P(t)$ for every finite partial order $P$. -/
theorem orderPolytopeHStarPoly_eq_canonicalPosetEulerianPoly (P : Type*) [PartialOrder P]
    [Fintype P] :
    orderPolytopeHStarPoly P = canonicalPosetEulerianPoly P :=
  orderPolytopeHStarPoly_eq_posetEulerianPoly (isNaturalLabeling_naturalLabeling P)

/-- Every natural labeling $\omega$ of a finite partial order $P$ yields the canonical
$P$-Eulerian polynomial `Order.canonicalPosetEulerianPoly P`. -/
theorem posetEulerianPoly_eq_canonicalPosetEulerianPoly {P : Type*} [PartialOrder P] [Fintype P]
    {n : ℕ} {ω : P ≃ Fin n} (hω : IsNaturalLabeling ω) :
    posetEulerianPoly P ω = canonicalPosetEulerianPoly P :=
  posetEulerianPoly_eq_of_isNaturalLabeling hω (isNaturalLabeling_naturalLabeling P)

/-- Every natural labeling $\omega$ of a finite partial order $P$ yields the canonical
$\mathbb{N}[X]$-valued $P$-Eulerian polynomial `Order.canonicalPosetEulerianPolyNat P`. -/
theorem posetEulerianPolyNat_eq_canonicalPosetEulerianPoly {P : Type*} [PartialOrder P]
    [Fintype P] {n : ℕ} {ω : P ≃ Fin n} (hω : IsNaturalLabeling ω) :
    posetEulerianPolyNat P ω = canonicalPosetEulerianPolyNat P :=
  posetEulerianPolyNat_eq_of_isNaturalLabeling hω (isNaturalLabeling_naturalLabeling P)

/-- Rationality of the Ehrhart series of $\mathcal{O}(P)$: for every finite partial order $P$,
$(1 - X)^{|P| + 1} \mathrm{Ehr}_{\mathcal{O}(P)}(X) = h^*(\mathcal{O}(P); X)$ in
$\mathbb{R}\llbracket X \rrbracket$. -/
theorem one_sub_X_pow_mul_orderPolytopeEhrhartSeries (P : Type*) [PartialOrder P] [Fintype P] :
    (1 - PowerSeries.X) ^ (Fintype.card P + 1) * orderPolytopeEhrhartSeries P =
      (orderPolytopeHStarPoly P : PowerSeries ℝ) := by
  rw [orderPolytopeHStarPoly_eq_canonicalPosetEulerianPoly, canonicalPosetEulerianPoly_def]
  exact one_sub_X_pow_mul_orderPolytopeEhrhartSeries_eq_posetEulerianPoly
    (isNaturalLabeling_naturalLabeling P)

/-- Stanley nonnegativity for order polytopes: every coefficient of `Order.orderPolytopeHStarPoly P`
is nonnegative. -/
theorem coeff_orderPolytopeHStarPoly_nonneg (P : Type*) [PartialOrder P] [Fintype P] (j : ℕ) :
    0 ≤ (orderPolytopeHStarPoly P).coeff j := by
  rw [orderPolytopeHStarPoly_eq_canonicalPosetEulerianPoly, canonicalPosetEulerianPoly_def,
    coeff_posetEulerianPoly]
  exact Nat.cast_nonneg _

end StanleyPPartition

end Order
