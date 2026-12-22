module

public import PaperLib.Combinatorics.Derangements.Excedance
public import PaperLib.Combinatorics.Derangements.Rencontre

import PaperLib.Combinatorics.Derangements.CycleClassification

/-!
# The Homogeneous Derangement Polynomial and Eulerian Binomial Convolution

This module studies the restriction of the excedance statistic from the symmetric group
`Equiv.Perm (Fin n)` to the subset `derangements (Fin n)` of fixed-point-free permutations, defines
the homogeneous bivariate `(q, t)`-derangement polynomial `Equiv.Perm.derangementPoly`, and relates
it to the homogeneous `(q, t)`-Eulerian polynomial `Equiv.Perm.eulerianPoly` via order-preserving
complement restriction:

1. **Position trichotomy and inversion complementation**: On `Fin n`, every permutation decomposes
   `Finset.univ` into the pairwise disjoint union of `σ.excedanceSet`, `σ.fixedPointFinset`, and
   `σ.deficiencySet`, with `σ.weakExcedanceSet = σ.excedanceSet ∪ σ.fixedPointFinset`. Fixed-point
   freeness (`σ ∈ derangements (Fin n)`) is characterized by `σ.weakExcedanceSet = σ.excedanceSet`
   and by `σ.weakExcedanceCount = σ.excedanceCount`. Under group inversion,
   `σ⁻¹.excedanceCount + σ.excedanceCount + σ.fixedPointCount = n`, specializing on derangements to
   `σ⁻¹.excedanceCount = n - σ.excedanceCount`.
2. **Homogeneous bivariate derangement polynomial, symmetry, and excedance positivity**: Over any
   commutative semiring `R`, `Equiv.Perm.derangementPoly q t n` sums
   `q ^ σ.excedanceCount * t ^ (n - σ.excedanceCount)` over `derangements (Fin n)`. We evaluate
   small degrees `0 ≤ n ≤ 3`, specialize at `(1, 1)` to `numDerangements n`, prove `(q, t)`-symmetry
   via inversion, establish `1 ≤ σ.excedanceCount` for derangements when `1 ≤ n`, and exhibit
   sharpness at both endpoints `1` and `n - 1` for `2 ≤ n` via `finRotate n` and `(finRotate n)⁻¹`.
3. **Order-preserving complement restriction and Eulerian binomial convolution**: Conjugating
   `Equiv.Perm.fixedPointFinsetEquivDerangements s` by the unique order isomorphism
   `Equiv.Perm.complOrderIsoFin s : Fin (n - s.card) ≃o {x : Fin n // x ∉ s}` yields the canonical
   excedance-preserving equivalence `Equiv.Perm.fixedPointOrderEquivDerangements s` onto
   `derangements (Fin (n - s.card))`. Partitioning `Perm (Fin n)` by fixed-point sets deduces the
   joint fixed-point and excedance fiber count, the bivariate binomial convolution
   `∑ p ∈ Finset.range (n + 1), (n.choose p : R) * t ^ p * derangementPoly q t (n - p)` (equal to
   `t * eulerianPoly q t n` for `1 ≤ n`), and its univariate `t = 1` specialization for all `n : ℕ`.

## Main declarations

- `Equiv.Perm.disjoint_excedanceSet_fixedPointFinset`,
  `Equiv.Perm.disjoint_excedanceSet_deficiencySet`,
  `Equiv.Perm.disjoint_fixedPointFinset_deficiencySet`,
  `Equiv.Perm.weakExcedanceSet_eq_excedanceSet_union_fixedPointFinset`,
  `Equiv.Perm.excedanceSet_union_fixedPointFinset_union_deficiencySet`,
  `Equiv.Perm.weakExcedanceCount_eq_excedanceCount_add_fixedPointCount`,
  `Equiv.Perm.excedanceCount_add_fixedPointCount_add_deficiencyCount`: pairwise disjoint position
  trichotomy on `Fin n` and cardinality identities.
- `Equiv.Perm.mem_derangements_iff_weakExcedanceSet_eq_excedanceSet`,
  `Equiv.Perm.mem_derangements_iff_weakExcedanceCount_eq_excedanceCount`,
  `Equiv.Perm.excedanceCount_inv_add_excedanceCount_add_fixedPointCount`,
  `Equiv.Perm.deficiencySet_eq_compl_excedanceSet_of_mem_derangements`,
  `Equiv.Perm.excedanceSet_inv_of_mem_derangements`,
  `Equiv.Perm.excedanceCount_inv_of_mem_derangements`: weak-excedance characterizations of
  derangements and inversion complementation.
- `Equiv.Perm.derangementPoly`, `Equiv.Perm.derangementPoly_one_one`,
  `Equiv.Perm.derangementPoly_comm`, `Equiv.Perm.zero_mem_excedanceSet_of_mem_derangements`,
  `Equiv.Perm.one_le_excedanceCount_of_mem_derangements`, `Equiv.Perm.finRotate_mem_derangements`,
  `Equiv.Perm.excedanceCount_finRotate`, `Equiv.Perm.excedanceCount_inv_finRotate`: homogeneous
  bivariate derangement polynomial, `(1, 1)` specialization, `(q, t)`-symmetry, excedance
  positivity, and endpoint sharpness witnesses.
- `Equiv.Perm.complOrderIsoFin`, `Equiv.Perm.fixedPointOrderEquivDerangements`,
  `Equiv.Perm.excedanceCount_fixedPointOrderEquivDerangements`,
  `Equiv.Perm.card_filter_fixedPointCount_and_excedanceCount`: order-preserving complement
  bijection, excedance preservation, and joint fixed-point/excedance fiber enumeration.
- `Equiv.Perm.sum_perm_excedanceCount_eq_sum_choose_derangementPoly`,
  `Equiv.Perm.mul_eulerianPoly_eq_sum_choose_derangementPoly`,
  `Equiv.Perm.eulerianPoly_one_right_eq_sum_choose_derangementPoly`: bivariate and univariate
  binomial convolutions relating `derangementPoly` and `eulerianPoly`.
-/

namespace Equiv.Perm

/-! ### Position trichotomy and inversion complementation -/

section Trichotomy

variable {n : ℕ}

/-- For any permutation $\sigma \in \mathfrak{S}_n$, its strict excedance finset and fixed-point
finset are disjoint. -/
public theorem disjoint_excedanceSet_fixedPointFinset (σ : Perm (Fin n)) :
    _root_.Disjoint σ.excedanceSet σ.fixedPointFinset := by
  rw [Finset.disjoint_left]
  intro i hi hfix
  rw [mem_excedanceSet_iff] at hi
  rw [mem_fixedPointFinset_iff] at hfix
  exact hi.ne' hfix

/-- For any permutation $\sigma \in \mathfrak{S}_n$, its strict excedance finset and deficiency
finset are disjoint. -/
public theorem disjoint_excedanceSet_deficiencySet (σ : Perm (Fin n)) :
    _root_.Disjoint σ.excedanceSet σ.deficiencySet := by
  rw [Finset.disjoint_left]
  intro i hi hdef
  rw [mem_excedanceSet_iff] at hi
  rw [mem_deficiencySet_iff] at hdef
  exact lt_asymm hi hdef

/-- For any permutation $\sigma \in \mathfrak{S}_n$, its fixed-point finset and deficiency finset
are disjoint. -/
public theorem disjoint_fixedPointFinset_deficiencySet (σ : Perm (Fin n)) :
    _root_.Disjoint σ.fixedPointFinset σ.deficiencySet := by
  rw [Finset.disjoint_left]
  intro i hfix hdef
  rw [mem_fixedPointFinset_iff] at hfix
  rw [mem_deficiencySet_iff] at hdef
  exact hdef.ne hfix

/-- The weak excedance finset $\mathrm{WExc}(\sigma)$ equals the union of the strict excedance
finset $\mathrm{Exc}(\sigma)$ and the fixed-point finset $\mathrm{Fix}(\sigma)$. -/
public theorem weakExcedanceSet_eq_excedanceSet_union_fixedPointFinset (σ : Perm (Fin n)) :
    σ.weakExcedanceSet = σ.excedanceSet ∪ σ.fixedPointFinset := by
  ext i
  rw [mem_weakExcedanceSet_iff, Finset.mem_union, mem_excedanceSet_iff, mem_fixedPointFinset_iff,
    le_iff_lt_or_eq, eq_comm (a := i)]

/-- Position trichotomy on $\mathrm{Fin}\ n$: every index belongs to $\mathrm{Exc}(\sigma)$,
$\mathrm{Fix}(\sigma)$, or $\mathrm{Def}(\sigma)$. -/
public theorem excedanceSet_union_fixedPointFinset_union_deficiencySet (σ : Perm (Fin n)) :
    σ.excedanceSet ∪ σ.fixedPointFinset ∪ σ.deficiencySet = Finset.univ := by
  ext i
  simp only [Finset.mem_union, mem_excedanceSet_iff, mem_fixedPointFinset_iff,
    mem_deficiencySet_iff, Finset.mem_univ, iff_true]
  rcases lt_trichotomy i (σ i) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · exact Or.inl (Or.inr heq.symm)
  · exact Or.inr hgt

/-- For every $\sigma \in \mathfrak{S}_n$, the weak excedance count decomposes as
$\mathrm{wexc}(\sigma) = \mathrm{exc}(\sigma) + \mathrm{fix}(\sigma)$. -/
public theorem weakExcedanceCount_eq_excedanceCount_add_fixedPointCount (σ : Perm (Fin n)) :
    σ.weakExcedanceCount = σ.excedanceCount + σ.fixedPointCount := by
  rw [weakExcedanceCount_def, weakExcedanceSet_eq_excedanceSet_union_fixedPointFinset,
    Finset.card_union_of_disjoint (disjoint_excedanceSet_fixedPointFinset σ),
    ← excedanceCount_def, ← fixedPointCount_def]

/-- For every $\sigma \in \mathfrak{S}_n$, the strict excedance, fixed-point, and deficiency counts
satisfy $\mathrm{exc}(\sigma) + \mathrm{fix}(\sigma) + \mathrm{def}(\sigma) = n$. -/
public theorem excedanceCount_add_fixedPointCount_add_deficiencyCount (σ : Perm (Fin n)) :
    σ.excedanceCount + σ.fixedPointCount + σ.deficiencyCount = n := by
  have hdisj : _root_.Disjoint (σ.excedanceSet ∪ σ.fixedPointFinset) σ.deficiencySet :=
    Finset.disjoint_union_left.mpr
      ⟨disjoint_excedanceSet_deficiencySet σ, disjoint_fixedPointFinset_deficiencySet σ⟩
  have huniv := congrArg Finset.card (excedanceSet_union_fixedPointFinset_union_deficiencySet σ)
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_union_of_disjoint (disjoint_excedanceSet_fixedPointFinset σ),
    Finset.card_univ, Fintype.card_fin, ← excedanceCount_def, ← fixedPointCount_def,
    ← deficiencyCount_def] at huniv
  exact huniv

/-- A permutation $\sigma \in \mathfrak{S}_n$ is a derangement if and only if its weak excedance
finset coincides with its strict excedance finset. -/
public theorem mem_derangements_iff_weakExcedanceSet_eq_excedanceSet {σ : Perm (Fin n)} :
    σ ∈ derangements (Fin n) ↔ σ.weakExcedanceSet = σ.excedanceSet := by
  rw [mem_derangements_iff_fixedPointFinset_eq_empty,
    weakExcedanceSet_eq_excedanceSet_union_fixedPointFinset]
  refine ⟨fun h ↦ by rw [h, Finset.union_empty], fun h ↦ ?_⟩
  rw [Finset.eq_empty_iff_forall_notMem]
  intro i hi
  have himem : i ∈ σ.excedanceSet := h ▸ Finset.mem_union_right _ hi
  exact Finset.disjoint_left.mp (disjoint_excedanceSet_fixedPointFinset σ) himem hi

/-- A permutation $\sigma \in \mathfrak{S}_n$ is a derangement if and only if its weak excedance
count equals its strict excedance count. -/
public theorem mem_derangements_iff_weakExcedanceCount_eq_excedanceCount {σ : Perm (Fin n)} :
    σ ∈ derangements (Fin n) ↔ σ.weakExcedanceCount = σ.excedanceCount := by
  rw [mem_derangements_iff_fixedPointCount_eq_zero,
    weakExcedanceCount_eq_excedanceCount_add_fixedPointCount]
  omega

/-- Inversion complementation on $\mathfrak{S}_n$: for every $\sigma \in \mathfrak{S}_n$,
$\mathrm{exc}(\sigma^{-1}) + \mathrm{exc}(\sigma) + \mathrm{fix}(\sigma) = n$. -/
public theorem excedanceCount_inv_add_excedanceCount_add_fixedPointCount (σ : Perm (Fin n)) :
    σ⁻¹.excedanceCount + σ.excedanceCount + σ.fixedPointCount = n := by
  have h := excedanceCount_add_fixedPointCount_add_deficiencyCount σ
  rw [excedanceCount_inv]
  omega

/-- For any derangement $\sigma \in \mathcal{D}(\mathrm{Fin}\ n)$, the deficiency finset is the
exact complement of the strict excedance finset. -/
public theorem deficiencySet_eq_compl_excedanceSet_of_mem_derangements {σ : Perm (Fin n)}
    (hσ : σ ∈ derangements (Fin n)) : σ.deficiencySet = σ.excedanceSetᶜ := by
  have hfix : σ.fixedPointFinset = ∅ := mem_derangements_iff_fixedPointFinset_eq_empty.mp hσ
  have huniv := excedanceSet_union_fixedPointFinset_union_deficiencySet σ
  rw [hfix, Finset.union_empty] at huniv
  ext i
  rw [Finset.mem_compl]
  exact ⟨fun hi hexc ↦ Finset.disjoint_left.mp (disjoint_excedanceSet_deficiencySet σ) hexc hi,
    fun hnot ↦ (Finset.mem_union.mp (huniv.symm ▸ Finset.mem_univ i)).resolve_left hnot⟩

/-- For any derangement $\sigma \in \mathcal{D}(\mathrm{Fin}\ n)$, the excedance finset of
$\sigma^{-1}$ is the image under $\sigma$ of the complement of $\mathrm{Exc}(\sigma)$. -/
public theorem excedanceSet_inv_of_mem_derangements {σ : Perm (Fin n)}
    (hσ : σ ∈ derangements (Fin n)) : σ⁻¹.excedanceSet = σ.excedanceSetᶜ.map σ.toEmbedding := by
  rw [excedanceSet_inv_eq_map_deficiencySet,
    deficiencySet_eq_compl_excedanceSet_of_mem_derangements hσ]

/-- For any derangement $\sigma \in \mathcal{D}(\mathrm{Fin}\ n)$, inversion complements the
excedance count: $\mathrm{exc}(\sigma^{-1}) = n - \mathrm{exc}(\sigma)$. -/
public theorem excedanceCount_inv_of_mem_derangements {σ : Perm (Fin n)}
    (hσ : σ ∈ derangements (Fin n)) : σ⁻¹.excedanceCount = n - σ.excedanceCount := by
  have h := excedanceCount_inv_add_excedanceCount_add_fixedPointCount σ
  rw [mem_derangements_iff_fixedPointCount_eq_zero.mp hσ, add_zero] at h
  omega

end Trichotomy

/-! ### Homogeneous bivariate derangement polynomial, symmetry, and excedance bounds -/

section DerangementPoly

variable {R : Type*} [CommSemiring R]

/-- The homogeneous bivariate $(q, t)$-derangement polynomial
$\mathcal{D}_n(q, t) = \sum_{\sigma \in \mathcal{D}(\mathrm{Fin}\ n)}
q^{\mathrm{exc}(\sigma)} t^{n - \mathrm{exc}(\sigma)}$ of degree $n$ over a commutative semiring
$R$. -/
@[expose] public def derangementPoly (q t : R) (n : ℕ) : R :=
  ∑ σ ∈ (derangements (Fin n)).toFinset, q ^ σ.excedanceCount * t ^ (n - σ.excedanceCount)

/-- Definitional expansion of `Equiv.Perm.derangementPoly`. -/
public theorem derangementPoly_def (q t : R) (n : ℕ) :
    derangementPoly q t n =
      ∑ σ ∈ (derangements (Fin n)).toFinset,
        q ^ σ.excedanceCount * t ^ (n - σ.excedanceCount) :=
  rfl

/-- At degree $n = 0$, the $(q, t)$-derangement polynomial evaluates to $1$. -/
@[simp, grind =]
public theorem derangementPoly_zero (q t : R) : derangementPoly q t 0 = 1 := by
  rw [derangementPoly_def, toFinset_derangements_zero, Finset.sum_singleton, excedanceCount_zero]
  simp

/-- At degree $n = 1$, the $(q, t)$-derangement polynomial evaluates to $0$. -/
@[simp, grind =]
public theorem derangementPoly_one (q t : R) : derangementPoly q t 1 = 0 := by
  rw [derangementPoly_def, toFinset_derangements_one, Finset.sum_empty]

/-- At degree $n = 2$, the $(q, t)$-derangement polynomial evaluates to $q t$. -/
public theorem derangementPoly_two (q t : R) : derangementPoly q t 2 = q * t := by
  have hexc : (Equiv.swap (0 : Fin 2) 1).excedanceCount = 1 := by
    rw [excedanceCount_eq_card_filter]; decide
  rw [derangementPoly_def, toFinset_derangements_two, Finset.sum_singleton, hexc]
  simp

/-- At degree $n = 3$, the $(q, t)$-derangement polynomial evaluates to $q^2 t + q t^2$. -/
public theorem derangementPoly_three (q t : R) :
    derangementPoly q t 3 = q ^ 2 * t + q * t ^ 2 := by
  have hne : finRotate 3 ≠ (finRotate 3)⁻¹ := by decide
  have hexc1 : (finRotate 3).excedanceCount = 2 := by
    rw [excedanceCount_eq_card_filter]; decide
  have hexc2 : (finRotate 3)⁻¹.excedanceCount = 1 := by
    rw [excedanceCount_eq_card_filter]; decide
  rw [derangementPoly_def, toFinset_derangements_three, Finset.sum_pair hne, hexc1, hexc2]
  simp

/-- Evaluating `derangementPoly` at $(q, t) = (1, 1)$ recovers `numDerangements n` in $R$. -/
@[simp, grind =]
public theorem derangementPoly_one_one (n : ℕ) :
    derangementPoly (1 : R) 1 n = numDerangements n := by
  rw [derangementPoly_def]
  simp only [one_pow, mul_one, Finset.sum_const, card_toFinset_derangements_fin, nsmul_eq_mul]

/-- Parameter symmetry of the homogeneous $(q, t)$-derangement polynomial:
$\mathcal{D}_n(q, t) = \mathcal{D}_n(t, q)$ for all $n \in \mathbb{N}$. -/
public theorem derangementPoly_comm (q t : R) (n : ℕ) :
    derangementPoly q t n = derangementPoly t q n := by
  rw [derangementPoly_def, derangementPoly_def]
  refine Finset.sum_bij (fun σ _ ↦ σ⁻¹) ?_ ?_ ?_ ?_
  · intro σ hσ
    exact Set.mem_toFinset.mpr ((inv_mem_derangements_iff σ).mpr (Set.mem_toFinset.mp hσ))
  · intro _ _ _ _ h
    exact inv_injective h
  · intro τ hτ
    exact ⟨τ⁻¹,
      Set.mem_toFinset.mpr ((inv_mem_derangements_iff τ).mpr (Set.mem_toFinset.mp hτ)),
      inv_inv τ⟩
  · intro σ hσ
    have hmem : σ ∈ derangements (Fin n) := Set.mem_toFinset.mp hσ
    have hle : σ.excedanceCount ≤ n := (excedanceCount_le_pred σ).trans (Nat.sub_le n 1)
    rw [excedanceCount_inv_of_mem_derangements hmem, Nat.sub_sub_self hle, mul_comm]

end DerangementPoly

section DerangementExcedanceBounds

/-- Every derangement on $\mathrm{Fin}(n + 1)$ has a strict excedance at the minimum index $0$. -/
public theorem zero_mem_excedanceSet_of_mem_derangements {n : ℕ} {σ : Perm (Fin (n + 1))}
    (hσ : σ ∈ derangements (Fin (n + 1))) : (0 : Fin (n + 1)) ∈ σ.excedanceSet := by
  rw [mem_excedanceSet_iff]
  exact lt_of_le_of_ne (Fin.zero_le _) (mem_derangements.mp hσ 0).symm

/-- For $1 \le n$, every derangement $\sigma \in \mathcal{D}(\mathrm{Fin}\ n)$ has at least one
strict excedance (together with `Equiv.Perm.excedanceCount_le_pred`, this yields
$1 \le \mathrm{exc}(\sigma) \le n - 1$). -/
public theorem one_le_excedanceCount_of_mem_derangements {n : ℕ} (hn : 1 ≤ n) {σ : Perm (Fin n)}
    (hσ : σ ∈ derangements (Fin n)) : 1 ≤ σ.excedanceCount := by
  rcases n with _ | m
  · omega
  · rw [excedanceCount_def, Finset.one_le_card]
    exact ⟨0, zero_mem_excedanceSet_of_mem_derangements hσ⟩

/-- For $2 \le n$, the cyclic shift `finRotate n` is a derangement of $\mathrm{Fin}\ n$. -/
public theorem finRotate_mem_derangements {n : ℕ} (hn : 2 ≤ n) :
    finRotate n ∈ derangements (Fin n) :=
  mem_derangements_iff_support_eq_univ.mpr (supportFinset_finRotate_of_le hn)

/-- On $\mathrm{Fin}(n + 1)$, the strict excedance finset of `finRotate (n + 1)` consists of all
indices except `Fin.last n`. -/
public theorem excedanceSet_finRotate_succ (n : ℕ) :
    (finRotate (n + 1)).excedanceSet = Finset.univ.erase (Fin.last n) := by
  ext i
  rw [mem_excedanceSet_iff, Finset.mem_erase, and_iff_left (Finset.mem_univ i)]
  by_cases hi : i = Fin.last n
  · subst hi
    simp [not_lt_of_ge (Fin.le_last _)]
  · rw [iff_true_right hi, Fin.lt_def, coe_finRotate_of_ne_last hi]
    exact Nat.lt_succ_self _

/-- For every $n \in \mathbb{N}$, the cyclic shift `finRotate n` has excedance count $n - 1$
(attaining the upper bound $\mathrm{exc}(\sigma) \le n - 1$ on derangements when $2 \le n$). -/
@[simp, grind =]
public theorem excedanceCount_finRotate (n : ℕ) :
    (finRotate n).excedanceCount = n - 1 := by
  rcases n with _ | m
  · exact excedanceCount_zero _
  · rw [excedanceCount_def, excedanceSet_finRotate_succ,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- For $2 \le n$, the inverse cyclic shift `(finRotate n)⁻¹` is a derangement attaining the lower
bound $\mathrm{exc}(\sigma) = 1$. -/
public theorem excedanceCount_inv_finRotate {n : ℕ} (hn : 2 ≤ n) :
    (finRotate n)⁻¹.excedanceCount = 1 := by
  rw [excedanceCount_inv_of_mem_derangements (finRotate_mem_derangements hn),
    excedanceCount_finRotate]
  omega

end DerangementExcedanceBounds

/-! ### Order-preserving complement restriction and Eulerian binomial convolution -/

section ComplementRestriction

variable {n : ℕ}

/-- The unique order isomorphism $\phi_s : \mathrm{Fin}(n - |s|) \simeq_o \{x : \mathrm{Fin}\ n \mid
x \notin s\}$ parametrizing the complement of $s \subseteq \mathrm{Fin}\ n$ in strictly increasing
order. -/
@[expose] public def complOrderIsoFin (s : Finset (Fin n)) :
    Fin (n - s.card) ≃o {x : Fin n // x ∉ s} :=
  (sᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin])).trans
    { toFun := fun x ↦ ⟨x.val, Finset.mem_compl.mp x.property⟩
      invFun := fun x ↦ ⟨x.val, Finset.mem_compl.mpr x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }

/-- Definitional characterization of `Equiv.Perm.complOrderIsoFin` via `Finset.orderIsoOfFin`. -/
public theorem complOrderIsoFin_def (s : Finset (Fin n)) :
    complOrderIsoFin s =
      (sᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin])).trans
        { toFun := fun x ↦ ⟨x.val, Finset.mem_compl.mp x.property⟩
          invFun := fun x ↦ ⟨x.val, Finset.mem_compl.mpr x.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := Iff.rfl } :=
  rfl

/-- Coercing `complOrderIsoFin s j` to `Fin n` agrees with `Finset.orderEmbOfFin` on `sᶜ`. -/
public theorem coe_complOrderIsoFin_apply (s : Finset (Fin n)) (j : Fin (n - s.card)) :
    ((complOrderIsoFin s j : {x : Fin n // x ∉ s}) : Fin n) =
      sᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]) j :=
  rfl

/-- Every image `complOrderIsoFin s j` lies outside $s$. -/
public theorem complOrderIsoFin_notMem (s : Finset (Fin n)) (j : Fin (n - s.card)) :
    ((complOrderIsoFin s j : {x : Fin n // x ∉ s}) : Fin n) ∉ s :=
  (complOrderIsoFin s j).property

/-- The underlying map `Fin (n - s.card) → Fin n` of `complOrderIsoFin s` is strictly monotone. -/
public theorem strictMono_coe_complOrderIsoFin (s : Finset (Fin n)) :
    StrictMono (fun j : Fin (n - s.card) ↦
      ((complOrderIsoFin s j : {x : Fin n // x ∉ s}) : Fin n)) :=
  fun _ _ h ↦ (complOrderIsoFin s).strictMono h

/-- Order-preservation of `complOrderIsoFin s` after coercing to `Fin n`. -/
public theorem coe_complOrderIsoFin_lt_iff (s : Finset (Fin n)) (i j : Fin (n - s.card)) :
    ((complOrderIsoFin s i : {x : Fin n // x ∉ s}) : Fin n) <
      ((complOrderIsoFin s j : {x : Fin n // x ∉ s}) : Fin n) ↔ i < j :=
  Subtype.coe_lt_coe.trans (complOrderIsoFin s).lt_iff_lt

/-- Canonical equivalence between permutations in $\mathfrak{S}_n$ with fixed-point finset $s$ and
derangements of $\mathrm{Fin}(n - |s|)$, obtained by conjugating
`Equiv.Perm.fixedPointFinsetEquivDerangements s` by `Equiv.Perm.complOrderIsoFin s`. -/
@[expose] public def fixedPointOrderEquivDerangements (s : Finset (Fin n)) :
    {σ : Perm (Fin n) // σ.fixedPointFinset = s} ≃ derangements (Fin (n - s.card)) :=
  (fixedPointFinsetEquivDerangements s).trans
    (Equiv.derangementsCongr (complOrderIsoFin s).toEquiv.symm)

/-- Definitional characterization of `Equiv.Perm.fixedPointOrderEquivDerangements`. -/
public theorem fixedPointOrderEquivDerangements_def (s : Finset (Fin n)) :
    fixedPointOrderEquivDerangements s =
      (fixedPointFinsetEquivDerangements s).trans
        (Equiv.derangementsCongr (complOrderIsoFin s).toEquiv.symm) :=
  rfl

/-- Intertwining identity $\phi_s(\Phi_s(\sigma)(j)) = \sigma(\phi_s(j))$ for
`Equiv.Perm.fixedPointOrderEquivDerangements`. -/
@[simp, grind =]
public theorem complOrderIsoFin_apply_fixedPointOrderEquivDerangements (s : Finset (Fin n))
    (σ : {σ : Perm (Fin n) // σ.fixedPointFinset = s}) (j : Fin (n - s.card)) :
    ((complOrderIsoFin s
      ((fixedPointOrderEquivDerangements s σ : Perm (Fin (n - s.card))) j)) : Fin n) =
      (σ : Perm (Fin n)) (complOrderIsoFin s j) := by
  have happ :
      ((fixedPointOrderEquivDerangements s σ : Perm (Fin (n - s.card))) j) =
        (complOrderIsoFin s).symm
          ((fixedPointFinsetEquivDerangements s σ : Perm {x : Fin n // x ∉ s})
            (complOrderIsoFin s j)) :=
    rfl
  rw [happ, OrderIso.apply_symm_apply, fixedPointFinsetEquivDerangements_apply_coe]

/-- On the complement $\phi_s(j)$, the inverse of `fixedPointOrderEquivDerangements s` conjugates
$\tau \in \mathcal{D}(\mathrm{Fin}(n - |s|))$ by `complOrderIsoFin s`. -/
@[simp, grind =]
public theorem fixedPointOrderEquivDerangements_symm_apply_complOrderIsoFin (s : Finset (Fin n))
    (τ : derangements (Fin (n - s.card))) (j : Fin (n - s.card)) :
    (((fixedPointOrderEquivDerangements s).symm τ : Perm (Fin n)) (complOrderIsoFin s j)) =
      ((complOrderIsoFin s ((τ : Perm (Fin (n - s.card))) j)) : Fin n) := by
  have h := complOrderIsoFin_apply_fixedPointOrderEquivDerangements s
    ((fixedPointOrderEquivDerangements s).symm τ) j
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- On $s$, the inverse of `fixedPointOrderEquivDerangements s` fixes every element $x \in s$. -/
public theorem fixedPointOrderEquivDerangements_symm_apply_of_mem (s : Finset (Fin n))
    (τ : derangements (Fin (n - s.card))) {x : Fin n} (hx : x ∈ s) :
    (((fixedPointOrderEquivDerangements s).symm τ : Perm (Fin n)) x) = x := by
  have hfix : ((fixedPointOrderEquivDerangements s).symm τ : Perm (Fin n)).fixedPointFinset = s :=
    ((fixedPointOrderEquivDerangements s).symm τ).property
  exact mem_fixedPointFinset_iff.mp (hfix.symm ▸ hx)

/-- Under `fixedPointOrderEquivDerangements s`, an index $j \in \mathrm{Fin}(n - |s|)$ is an
excedance of $\Phi_s(\sigma)$ if and only if $\phi_s(j)$ is an excedance of $\sigma$. -/
public theorem mem_excedanceSet_fixedPointOrderEquivDerangements_iff (s : Finset (Fin n))
    (σ : {σ : Perm (Fin n) // σ.fixedPointFinset = s}) (j : Fin (n - s.card)) :
    j ∈ (fixedPointOrderEquivDerangements s σ : Perm (Fin (n - s.card))).excedanceSet ↔
      ((complOrderIsoFin s j : {x : Fin n // x ∉ s}) : Fin n) ∈
        (σ : Perm (Fin n)).excedanceSet := by
  rw [mem_excedanceSet_iff, mem_excedanceSet_iff, ← coe_complOrderIsoFin_lt_iff s,
    complOrderIsoFin_apply_fixedPointOrderEquivDerangements]

/-- Order-preserving complement restriction preserves the strict excedance count identically:
$\mathrm{exc}(\Phi_s(\sigma)) = \mathrm{exc}(\sigma)$. -/
@[simp, grind =]
public theorem excedanceCount_fixedPointOrderEquivDerangements (s : Finset (Fin n))
    (σ : {σ : Perm (Fin n) // σ.fixedPointFinset = s}) :
    (fixedPointOrderEquivDerangements s σ : Perm (Fin (n - s.card))).excedanceCount =
      (σ : Perm (Fin n)).excedanceCount := by
  let emb : Fin (n - s.card) ↪ Fin n :=
    ((complOrderIsoFin s).toOrderEmbedding.trans (OrderEmbedding.subtype (· ∉ s))).toEmbedding
  have hmap :
      (σ : Perm (Fin n)).excedanceSet =
        (fixedPointOrderEquivDerangements s σ : Perm (Fin (n - s.card))).excedanceSet.map emb := by
    ext x
    rw [Finset.mem_map]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · have hx_notMem : x ∉ s := by
        rw [← σ.property]
        exact Finset.disjoint_left.mp (disjoint_excedanceSet_fixedPointFinset (σ : Perm (Fin n))) hx
      refine ⟨(complOrderIsoFin s).symm ⟨x, hx_notMem⟩, ?_, ?_⟩
      · rw [mem_excedanceSet_fixedPointOrderEquivDerangements_iff, OrderIso.apply_symm_apply]
        exact hx
      · simp [emb]
    · rintro ⟨j, hj, rfl⟩
      exact (mem_excedanceSet_fixedPointOrderEquivDerangements_iff s σ j).mp hj
  rw [excedanceCount_def, excedanceCount_def, hmap, Finset.card_map]

/-- For any fixed subset $s \subseteq \mathrm{Fin}\ n$ and $k \in \mathbb{N}$, the number of
permutations $\sigma \in \mathfrak{S}_n$ with $\mathrm{Fix}(\sigma) = s$ and
$\mathrm{exc}(\sigma) = k$ equals the number of derangements of $\mathrm{Fin}(n - |s|)$ with $k$
excedances. -/
public theorem card_filter_fixedPointFinset_eq_and_excedanceCount (s : Finset (Fin n)) (k : ℕ) :
    (Finset.univ.filter fun σ : Perm (Fin n) ↦
      σ.fixedPointFinset = s ∧ σ.excedanceCount = k).card =
      ((derangements (Fin (n - s.card))).toFinset.filter fun τ ↦ τ.excedanceCount = k).card := by
  refine Finset.card_bij
    (fun σ hσ ↦
      (fixedPointOrderEquivDerangements s ⟨σ, (Finset.mem_filter.mp hσ).2.1⟩ :
        Perm (Fin (n - s.card))))
    ?_ ?_ ?_
  · intro σ hσ
    obtain ⟨hfix, hexc⟩ := (Finset.mem_filter.mp hσ).2
    refine Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr
      (fixedPointOrderEquivDerangements s ⟨σ, hfix⟩).property, ?_⟩
    rw [excedanceCount_fixedPointOrderEquivDerangements, hexc]
  · intro σ₁ hσ₁ σ₂ hσ₂ h
    have hsub :
        fixedPointOrderEquivDerangements s ⟨σ₁, (Finset.mem_filter.mp hσ₁).2.1⟩ =
          fixedPointOrderEquivDerangements s ⟨σ₂, (Finset.mem_filter.mp hσ₂).2.1⟩ :=
      Subtype.ext h
    exact congrArg Subtype.val ((fixedPointOrderEquivDerangements s).injective hsub)
  · intro τ hτ
    obtain ⟨hτ_der, hτ_exc⟩ := Finset.mem_filter.mp hτ
    let σ' := (fixedPointOrderEquivDerangements s).symm ⟨τ, Set.mem_toFinset.mp hτ_der⟩
    refine ⟨σ'.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ'.property, ?_⟩, ?_⟩
    · have hexc := excedanceCount_fixedPointOrderEquivDerangements s σ'
      rw [Equiv.apply_symm_apply] at hexc
      exact hexc.symm.trans hτ_exc
    · change ((fixedPointOrderEquivDerangements s σ' : derangements _) : Perm _) = τ
      rw [Equiv.apply_symm_apply]

end ComplementRestriction

section BinomialConvolution

/-- For all $n, p, k \in \mathbb{N}$, the number of permutations in $\mathfrak{S}_n$ with $p$ fixed
points and $k$ excedances equals $\binom{n}{p}$ times the number of derangements of
$\mathrm{Fin}(n - p)$ with $k$ excedances. -/
public theorem card_filter_fixedPointCount_and_excedanceCount (n p k : ℕ) :
    (Finset.univ.filter fun σ : Perm (Fin n) ↦
      σ.fixedPointCount = p ∧ σ.excedanceCount = k).card =
      n.choose p *
        ((derangements (Fin (n - p))).toFinset.filter fun τ ↦ τ.excedanceCount = k).card := by
  let F := Finset.univ.filter fun σ : Perm (Fin n) ↦ σ.fixedPointCount = p ∧ σ.excedanceCount = k
  have hmap :
      Set.MapsTo (fun σ : Perm (Fin n) ↦ σ.fixedPointFinset)
        F (Finset.powersetCard p (Finset.univ : Finset (Fin n))) := by
    intro σ hσ
    have hp : σ.fixedPointFinset.card = p := by
      rw [← fixedPointCount_def]
      exact (Finset.mem_filter.mp hσ).2.1
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hp⟩
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  have hfib :
      ∀ s ∈ Finset.powersetCard p (Finset.univ : Finset (Fin n)),
        (F.filter fun σ : Perm (Fin n) ↦ σ.fixedPointFinset = s).card =
          ((derangements (Fin (n - p))).toFinset.filter fun τ ↦ τ.excedanceCount = k).card := by
    intro s hs
    have hscard : s.card = p := (Finset.mem_powersetCard.mp hs).2
    have heq :
        (F.filter fun σ : Perm (Fin n) ↦ σ.fixedPointFinset = s) =
          Finset.univ.filter fun σ : Perm (Fin n) ↦
            σ.fixedPointFinset = s ∧ σ.excedanceCount = k := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, F]
      refine ⟨fun ⟨⟨_, hexc⟩, hfix⟩ ↦ ⟨hfix, hexc⟩, fun ⟨hfix, hexc⟩ ↦ ⟨⟨?_, hexc⟩, hfix⟩⟩
      rw [fixedPointCount_def, hfix, hscard]
    rw [heq, card_filter_fixedPointFinset_eq_and_excedanceCount]
    cases hscard
    rfl
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

section Semiring

variable {R : Type*} [CommSemiring R]

private lemma sum_filter_fixedPointFinset_eq_derangementPoly (q t : R) {n : ℕ}
    (s : Finset (Fin n)) :
    (∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin n) ↦ σ.fixedPointFinset = s),
        q ^ σ.excedanceCount * t ^ (n - σ.excedanceCount)) =
      t ^ s.card * derangementPoly q t (n - s.card) := by
  rw [derangementPoly_def, Finset.mul_sum]
  refine Finset.sum_bij
    (fun σ hσ ↦
      (fixedPointOrderEquivDerangements s ⟨σ, (Finset.mem_filter.mp hσ).2⟩ :
        Perm (Fin (n - s.card))))
    ?_ ?_ ?_ ?_
  · intro σ hσ
    exact Set.mem_toFinset.mpr
      (fixedPointOrderEquivDerangements s ⟨σ, (Finset.mem_filter.mp hσ).2⟩).property
  · intro σ₁ hσ₁ σ₂ hσ₂ h
    have hsub :
        fixedPointOrderEquivDerangements s ⟨σ₁, (Finset.mem_filter.mp hσ₁).2⟩ =
          fixedPointOrderEquivDerangements s ⟨σ₂, (Finset.mem_filter.mp hσ₂).2⟩ :=
      Subtype.ext h
    exact congrArg Subtype.val ((fixedPointOrderEquivDerangements s).injective hsub)
  · intro τ hτ
    let σ' := (fixedPointOrderEquivDerangements s).symm ⟨τ, Set.mem_toFinset.mp hτ⟩
    refine ⟨σ'.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ'.property⟩, ?_⟩
    change ((fixedPointOrderEquivDerangements s σ' : derangements _) : Perm _) = τ
    rw [Equiv.apply_symm_apply]
  · intro σ hσ
    have hfix : σ.fixedPointFinset = s := (Finset.mem_filter.mp hσ).2
    let σ' : {σ : Perm (Fin n) // σ.fixedPointFinset = s} := ⟨σ, hfix⟩
    have hsum := excedanceCount_add_fixedPointCount_add_deficiencyCount σ
    rw [fixedPointCount_def, hfix] at hsum
    have hsub : n - σ.excedanceCount = s.card + (n - s.card - σ.excedanceCount) := by omega
    rw [excedanceCount_fixedPointOrderEquivDerangements s σ', hsub, pow_add, mul_left_comm]

/-- Homogeneous excedance generating-sum decomposition over $\mathfrak{S}_n$: for every commutative
semiring $R$, $q, t \in R$, and $n \in \mathbb{N}$,
$\sum_{\sigma \in \mathfrak{S}_n} q^{\mathrm{exc}(\sigma)} t^{n - \mathrm{exc}(\sigma)} =
\sum_{p=0}^n \binom{n}{p} t^p \mathcal{D}_{n - p}(q, t)$. -/
public theorem sum_perm_excedanceCount_eq_sum_choose_derangementPoly (q t : R) (n : ℕ) :
    (∑ σ : Perm (Fin n), q ^ σ.excedanceCount * t ^ (n - σ.excedanceCount)) =
      ∑ p ∈ Finset.range (n + 1), (n.choose p : R) * t ^ p * derangementPoly q t (n - p) := by
  have hmap1 :
      ∀ σ ∈ (Finset.univ : Finset (Perm (Fin n))), σ.fixedPointCount ∈ Finset.range (n + 1) := by
    intro σ _
    exact Finset.mem_range_succ_iff.mpr (by simpa using fixedPointCount_le_card σ)
  rw [← Finset.sum_fiberwise_of_maps_to hmap1]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  let Fp := Finset.univ.filter fun σ : Perm (Fin n) ↦ σ.fixedPointCount = p
  have hmap2 :
      ∀ σ ∈ Fp, σ.fixedPointFinset ∈ Finset.powersetCard p (Finset.univ : Finset (Fin n)) := by
    intro σ hσ
    have hp : σ.fixedPointFinset.card = p := by
      rw [← fixedPointCount_def]
      exact (Finset.mem_filter.mp hσ).2
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hp⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap2]
  have hfib :
      ∀ s ∈ Finset.powersetCard p (Finset.univ : Finset (Fin n)),
        (∑ σ ∈ Fp.filter (fun σ : Perm (Fin n) ↦ σ.fixedPointFinset = s),
            q ^ σ.excedanceCount * t ^ (n - σ.excedanceCount)) =
          t ^ p * derangementPoly q t (n - p) := by
    intro s hs
    have hscard : s.card = p := (Finset.mem_powersetCard.mp hs).2
    have heq :
        Fp.filter (fun σ : Perm (Fin n) ↦ σ.fixedPointFinset = s) =
          Finset.univ.filter (fun σ : Perm (Fin n) ↦ σ.fixedPointFinset = s) := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp, Fp]
      intro hfix
      rw [fixedPointCount_def, hfix, hscard]
    rw [heq, sum_filter_fixedPointFinset_eq_derangementPoly]
    cases hscard
    rfl
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- **Eulerian–derangement bivariate binomial convolution**: for $1 \le n$,
$t \cdot A_n(q, t) = \sum_{p=0}^n \binom{n}{p} t^p \mathcal{D}_{n - p}(q, t)$. -/
public theorem mul_eulerianPoly_eq_sum_choose_derangementPoly (q t : R) {n : ℕ} (hn : 1 ≤ n) :
    t * eulerianPoly q t n =
      ∑ p ∈ Finset.range (n + 1), (n.choose p : R) * t ^ p * derangementPoly q t (n - p) := by
  rw [← sum_perm_excedanceCount_eq_eulerianPoly, Finset.mul_sum,
    ← sum_perm_excedanceCount_eq_sum_choose_derangementPoly]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hle : σ.excedanceCount ≤ n - 1 := excedanceCount_le_pred σ
  have hsub : n - σ.excedanceCount = (n - 1 - σ.excedanceCount) + 1 := by omega
  rw [hsub, pow_succ', ← mul_left_comm]

/-- Univariate Eulerian–derangement binomial convolution at $t = 1$: for every $n \in \mathbb{N}$
(including $n = 0$), $A_n(q, 1) = \sum_{p=0}^n \binom{n}{p} \mathcal{D}_{n - p}(q, 1)$. -/
public theorem eulerianPoly_one_right_eq_sum_choose_derangementPoly (q : R) (n : ℕ) :
    eulerianPoly q 1 n =
      ∑ p ∈ Finset.range (n + 1), (n.choose p : R) * derangementPoly q 1 (n - p) := by
  calc eulerianPoly q 1 n
      = ∑ σ : Perm (Fin n), q ^ σ.excedanceCount * (1 : R) ^ (n - 1 - σ.excedanceCount) :=
        (sum_perm_excedanceCount_eq_eulerianPoly q 1 n).symm
    _ = ∑ σ : Perm (Fin n), q ^ σ.excedanceCount * (1 : R) ^ (n - σ.excedanceCount) := by
        simp only [one_pow]
    _ = ∑ p ∈ Finset.range (n + 1), (n.choose p : R) * 1 ^ p * derangementPoly q 1 (n - p) :=
        sum_perm_excedanceCount_eq_sum_choose_derangementPoly q 1 n
    _ = ∑ p ∈ Finset.range (n + 1), (n.choose p : R) * derangementPoly q 1 (n - p) := by
        simp only [one_pow, mul_one]

end Semiring

end BinomialConvolution

end Equiv.Perm
