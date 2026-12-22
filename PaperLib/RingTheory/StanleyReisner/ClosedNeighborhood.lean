module

public import PaperLib.RingTheory.MvPolynomial.MonomialIdeal
public import PaperLib.Combinatorics.Domination.Basic

import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Closed Neighborhood Ideals of Simple Graphs

This module develops the closed neighborhood ideal `SimpleGraph.closedNeighborhoodIdeal` of a simple
graph `G : SimpleGraph V` on a finite vertex type `V`, its monomial and squarefree monomial
structure, exponent upper-set criteria for `NI(G)` and `NI(G) ^ 2`, combinatorial criteria for
squarefree monomial and variable-multiplied squarefree monomial membership in `NI(G) ^ 2`, the
colon-ideal characterization `(NI(G) ^ 2 : x_U) = idealOfVars V R`, graph isomorphism invariance of
`NI(G)` and of the associated-prime condition `idealOfVars V k ∈ Ass(S / NI(G)^t)`, and explicit
separation witnesses on `Fin 2` and `Fin 3`.

## Main declarations

- `SimpleGraph.colon_singleton_eq_idealOfVars_iff`,
  `SimpleGraph.colon_singleton_monomial_eq_idealOfVars_iff`: colon-ideal characterizations for
  attaining `MvPolynomial.idealOfVars V R`.
- `SimpleGraph.closedNeighborhoodIdeal`, `SimpleGraph.closedNeighborhoodIdeal_def`,
  `SimpleGraph.closedNeighborhoodIdeal_eq_span_closedNeighborFinset`,
  `SimpleGraph.isSquarefreeMonomialIdeal_closedNeighborhoodIdeal`,
  `SimpleGraph.isMonomialIdeal_closedNeighborhoodIdeal`,
  `SimpleGraph.closedNeighborhoodIdeal_bot`, `SimpleGraph.closedNeighborhoodIdeal_top`,
  `SimpleGraph.closedNeighborhoodIdeal_ne_top`, `SimpleGraph.closedNeighborhoodIdeal_ne_bot`:
  closed neighborhood ideal, squarefree/monomial properties, extreme graph evaluations, and
  properness/non-zeroness.
- `SimpleGraph.mem_monomialUpperSet_closedNeighborhoodIdeal_iff`,
  `SimpleGraph.mem_monomialUpperSet_closedNeighborhoodIdeal_sq_iff`,
  `SimpleGraph.squarefreeMonomial_mem_closedNeighborhoodIdeal_sq_iff`,
  `SimpleGraph.X_mul_squarefreeMonomial_mem_closedNeighborhoodIdeal_sq_iff_of_notMem`,
  `SimpleGraph.X_mul_squarefreeMonomial_mem_closedNeighborhoodIdeal_sq_iff_of_mem`,
  `SimpleGraph.colon_singleton_squarefreeMonomial_eq_idealOfVars_iff`:
  exponent upper-set, squarefree-monomial membership, and maximal-variable-ideal colon criteria
  for `closedNeighborhoodIdeal` and its square.
- `SimpleGraph.Iso.map_closedNeighborhoodIdeal`,
  `SimpleGraph.Iso.isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_pow_iff`:
  graph isomorphism invariance of `closedNeighborhoodIdeal` and of maximal homogeneous associated
  primes of quotient powers.
- `SimpleGraph.mem_associatedPrimes_closedNeighborhoodIdeal_bot_sq_fin_two`,
  `SimpleGraph.notMem_associatedPrimes_closedNeighborhoodIdeal_top_sq_fin_three`,
  `SimpleGraph.exists_mem_associatedPrimes_closedNeighborhoodIdeal_sq_fin_two`,
  `SimpleGraph.exists_notMem_associatedPrimes_closedNeighborhoodIdeal_sq_fin_three`:
  explicit separation witnesses over `ℚ` on `Fin 2` and `Fin 3`.

## References

* Ha Thi Thu Hien, Thanh Vu, *Associated primes of the second power of closed neighborhood
  ideals of graphs*, arXiv:2507.08777 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Monomial Colon Criterion for `idealOfVars` -/

section ColonIdealOfVars

variable {V R : Type*}

private lemma idealOfVars_ne_top_of_nontrivial (V R : Type*) [CommSemiring R] [Nontrivial R] :
    MvPolynomial.idealOfVars V R ≠ ⊤ := by
  intro htop
  have h1 : (MvPolynomial.C (1 : R) : MvPolynomial V R) ∈ MvPolynomial.idealOfVars V R ^ 1 := by
    rw [pow_one, MvPolynomial.C_1, htop]
    exact Submodule.mem_top
  rcases (MvPolynomial.C_mem_pow_idealOfVars_iff (σ := V) 1 (1 : R)).mp h1 with h10 | h10
  · exact one_ne_zero h10
  · omega

private lemma idealOfVars_le_colon_singleton_iff [CommSemiring R]
    {I : Ideal (MvPolynomial V R)} {f : MvPolynomial V R} :
    MvPolynomial.idealOfVars V R ≤ I.colon ({f} : Set (MvPolynomial V R)) ↔
      ∀ v : V, MvPolynomial.X v * f ∈ I := by
  rw [MvPolynomial.idealOfVars, Ideal.span_le, Set.range_subset_iff]
  refine forall_congr' fun v ↦ ?_
  rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul]

private lemma mem_idealOfVars_of_coeff_zero_eq_zero [CommSemiring R] {g : MvPolynomial V R}
    (hg0 : g.coeff 0 = 0) : g ∈ MvPolynomial.idealOfVars V R := by
  have hpow : g ∈ MvPolynomial.idealOfVars V R ^ 1 := by
    rw [MvPolynomial.mem_pow_idealOfVars_iff]
    intro m hm
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact MvPolynomial.mem_support_iff.mp hm hg0
    obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hm0
    have hpos : 1 ≤ m v := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
    have hle : m v ≤ m.degree := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hv
    omega
  rwa [pow_one] at hpow

/-- Over an integral domain `R`, for any monomial ideal `I` of `MvPolynomial V R` and any
polynomial `f : MvPolynomial V R`, the colon ideal `I.colon {f}` equals
`MvPolynomial.idealOfVars V R` if and only if `f ∉ I` and `X v * f ∈ I` for every `v : V`. -/
theorem colon_singleton_eq_idealOfVars_iff [CommRing R] [IsDomain R]
    {I : Ideal (MvPolynomial V R)} (hI : MvPolynomial.IsMonomialIdeal I) {f : MvPolynomial V R} :
    I.colon ({f} : Set (MvPolynomial V R)) = MvPolynomial.idealOfVars V R ↔
      f ∉ I ∧ ∀ v : V, MvPolynomial.X v * f ∈ I := by
  refine ⟨fun heq ↦ ⟨fun hfI ↦ idealOfVars_ne_top_of_nontrivial V R ?_,
      idealOfVars_le_colon_singleton_iff.mp heq.symm.le⟩,
    fun ⟨hfnot, hX⟩ ↦ le_antisymm ?_ (idealOfVars_le_colon_singleton_iff.mpr hX)⟩
  · rw [← heq, Ideal.eq_top_iff_one, Submodule.mem_colon_singleton, one_smul]
    exact hfI
  · intro g hg
    rw [Submodule.mem_colon_singleton, smul_eq_mul] at hg
    have hsub_mem : g - MvPolynomial.C (g.coeff 0) ∈ MvPolynomial.idealOfVars V R :=
      mem_idealOfVars_of_coeff_zero_eq_zero (by simp)
    have hsub_mul : (g - MvPolynomial.C (g.coeff 0)) * f ∈ I := by
      have hcol := (idealOfVars_le_colon_singleton_iff.mpr hX) hsub_mem
      rwa [Submodule.mem_colon_singleton, smul_eq_mul] at hcol
    have hC_mul : MvPolynomial.C (g.coeff 0) * f ∈ I := by
      have hdiff := I.sub_mem hg hsub_mul
      rwa [sub_mul, sub_sub_cancel] at hdiff
    have hc0 : g.coeff 0 = 0 := by
      by_contra hc
      apply hfnot
      rw [hI.mem_iff]
      intro m hm
      have hm_supp : m ∈ (MvPolynomial.C (g.coeff 0) * f).support := by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul]
        exact mul_ne_zero hc (MvPolynomial.mem_support_iff.mp hm)
      exact hI.mem_iff.mp hC_mul m hm_supp
    have hg_eq : g = g - MvPolynomial.C (g.coeff 0) := by simp [hc0]
    exact hg_eq ▸ hsub_mem

/-- Over any nontrivial commutative semiring `R`, for any monomial ideal `I` of `MvPolynomial V R`
and exponent `γ : V →₀ ℕ`, `I.colon {monomial γ 1} = MvPolynomial.idealOfVars V R` if and only if
`monomial γ 1 ∉ I` and `X v * monomial γ 1 ∈ I` for every `v : V`. -/
theorem colon_singleton_monomial_eq_idealOfVars_iff [CommSemiring R] [Nontrivial R]
    {I : Ideal (MvPolynomial V R)} (hI : MvPolynomial.IsMonomialIdeal I) {γ : V →₀ ℕ} :
    I.colon ({MvPolynomial.monomial γ (1 : R)} : Set (MvPolynomial V R)) =
        MvPolynomial.idealOfVars V R ↔
      MvPolynomial.monomial γ (1 : R) ∉ I ∧
        ∀ v : V, MvPolynomial.X v * MvPolynomial.monomial γ (1 : R) ∈ I := by
  refine ⟨fun heq ↦ ⟨fun hmem ↦ idealOfVars_ne_top_of_nontrivial V R ?_,
      idealOfVars_le_colon_singleton_iff.mp heq.symm.le⟩,
    fun ⟨hnot, hX⟩ ↦ le_antisymm ?_ (idealOfVars_le_colon_singleton_iff.mpr hX)⟩
  · rw [← heq, Ideal.eq_top_iff_one, Submodule.mem_colon_singleton, one_smul]
    exact hmem
  · rw [(hI.isMonomialIdeal_colon_singleton_monomial γ).eq_span_monomial, Ideal.span_le]
    rintro _ ⟨m, hm, rfl⟩
    rw [Set.mem_ofPred_eq, Submodule.mem_colon_singleton, smul_eq_mul,
      MvPolynomial.monomial_mul_monomial, one_mul] at hm
    change MvPolynomial.monomial m (1 : R) ∈ MvPolynomial.idealOfVars V R
    refine mem_idealOfVars_of_coeff_zero_eq_zero ?_
    classical
    rw [MvPolynomial.coeff_monomial]
    refine ite_eq_right fun h0m ↦ hnot ?_
    rwa [← h0m, zero_add] at hm

end ColonIdealOfVars

/-! ### 2. Closed Neighborhood Ideal and Basic Properties -/

section ClosedNeighborhoodIdeal

variable {V : Type*}

/-- The **closed neighborhood ideal** $NI(G) = (x_{N_G[v]} \mid v \in V)$ of a simple graph
`G : SimpleGraph V` on a finite vertex type `V` over a commutative semiring `R`. -/
noncomputable def closedNeighborhoodIdeal (R : Type*) [CommSemiring R] [Finite V]
    (G : SimpleGraph V) : Ideal (MvPolynomial V R) :=
  Ideal.span (Set.range fun v : V ↦
    MvPolynomial.squarefreeMonomial R (G.closedNeighborSet v).toFinite.toFinset)

/-- Definitional formula for `SimpleGraph.closedNeighborhoodIdeal`. -/
lemma closedNeighborhoodIdeal_def (R : Type*) [CommSemiring R] [Finite V]
    (G : SimpleGraph V) :
    G.closedNeighborhoodIdeal R =
      Ideal.span (Set.range fun v : V ↦
        MvPolynomial.squarefreeMonomial R (G.closedNeighborSet v).toFinite.toFinset) := rfl

/-- Over `[Fintype V] [DecidableEq V]`, `G.closedNeighborhoodIdeal R` equals the span of
`MvPolynomial.squarefreeMonomial R (G.closedNeighborFinset v)` over `v : V`. -/
theorem closedNeighborhoodIdeal_eq_span_closedNeighborFinset (R : Type*) [CommSemiring R]
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    G.closedNeighborhoodIdeal R =
      Ideal.span (Set.range fun v : V ↦
        MvPolynomial.squarefreeMonomial R (G.closedNeighborFinset v)) := by
  rw [closedNeighborhoodIdeal_def]
  congr 1; ext p; simp only [Set.mem_range]
  refine exists_congr fun v ↦ ?_
  have hfin : (G.closedNeighborSet v).toFinite.toFinset = G.closedNeighborFinset v := by
    rw [← Finset.coe_inj, Set.Finite.coe_toFinset, coe_closedNeighborFinset]
  rw [hfin]

/-- For every vertex `v : V`, the squarefree monomial of `(G.closedNeighborSet v).toFinite.toFinset`
belongs to `G.closedNeighborhoodIdeal R`. -/
theorem squarefreeMonomial_closedNeighborSet_mem_closedNeighborhoodIdeal
    (R : Type*) [CommSemiring R] [Finite V] (G : SimpleGraph V) (v : V) :
    MvPolynomial.squarefreeMonomial R (G.closedNeighborSet v).toFinite.toFinset ∈
      G.closedNeighborhoodIdeal R :=
  Ideal.subset_span ⟨v, rfl⟩

/-- Over `[Fintype V] [DecidableEq V]`, for every vertex `v : V`,
`MvPolynomial.squarefreeMonomial R (G.closedNeighborFinset v)` belongs to
`G.closedNeighborhoodIdeal R`. -/
theorem squarefreeMonomial_closedNeighborFinset_mem_closedNeighborhoodIdeal
    (R : Type*) [CommSemiring R] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V) :
    MvPolynomial.squarefreeMonomial R (G.closedNeighborFinset v) ∈ G.closedNeighborhoodIdeal R := by
  rw [closedNeighborhoodIdeal_eq_span_closedNeighborFinset]
  exact Ideal.subset_span ⟨v, rfl⟩

/-- `G.closedNeighborhoodIdeal R` is a squarefree monomial ideal. -/
theorem isSquarefreeMonomialIdeal_closedNeighborhoodIdeal (R : Type*) [CommSemiring R] [Finite V]
    (G : SimpleGraph V) : MvPolynomial.IsSquarefreeMonomialIdeal (G.closedNeighborhoodIdeal R) := by
  rw [MvPolynomial.isSquarefreeMonomialIdeal_iff]
  refine ⟨Set.range fun v : V ↦ (G.closedNeighborSet v).toFinite.toFinset, ?_⟩
  rw [closedNeighborhoodIdeal_def, ← Set.range_comp]
  rfl

/-- `G.closedNeighborhoodIdeal R` is a monomial ideal. -/
theorem isMonomialIdeal_closedNeighborhoodIdeal (R : Type*) [CommSemiring R] [Finite V]
    (G : SimpleGraph V) : MvPolynomial.IsMonomialIdeal (G.closedNeighborhoodIdeal R) :=
  (G.isSquarefreeMonomialIdeal_closedNeighborhoodIdeal R).isMonomialIdeal

/-- The closed neighborhood ideal of the edgeless graph `⊥` is `MvPolynomial.idealOfVars V R`. -/
@[simp, grind =] theorem closedNeighborhoodIdeal_bot (R : Type*) [CommSemiring R] [Finite V] :
    (⊥ : SimpleGraph V).closedNeighborhoodIdeal R = MvPolynomial.idealOfVars V R := by
  rw [closedNeighborhoodIdeal_def, MvPolynomial.idealOfVars]
  congr 1; ext p; simp only [Set.mem_range]
  refine exists_congr fun v ↦ ?_
  have hfin : ((⊥ : SimpleGraph V).closedNeighborSet v).toFinite.toFinset = {v} := by
    rw [← Finset.coe_inj, Set.Finite.coe_toFinset, closedNeighborSet_bot, Finset.coe_singleton]
  rw [hfin, MvPolynomial.squarefreeMonomial_singleton]

/-- Over `[Nonempty V] [Fintype V]`, the closed neighborhood ideal of the complete graph `⊤` is
generated by the single full-product monomial `MvPolynomial.squarefreeMonomial R Finset.univ`. -/
@[simp, grind =] theorem closedNeighborhoodIdeal_top (R : Type*) [CommSemiring R]
    [Nonempty V] [Fintype V] :
    (⊤ : SimpleGraph V).closedNeighborhoodIdeal R =
      Ideal.span {MvPolynomial.squarefreeMonomial R (Finset.univ : Finset V)} := by
  rw [closedNeighborhoodIdeal_def]
  congr 1; ext p; simp only [Set.mem_range, Set.mem_singleton_iff]
  have hfin : ∀ v : V,
      ((⊤ : SimpleGraph V).closedNeighborSet v).toFinite.toFinset = Finset.univ := fun v ↦ by
    rw [← Finset.coe_inj, Set.Finite.coe_toFinset, closedNeighborSet_top, Finset.coe_univ]
  refine ⟨fun ⟨v, hv⟩ ↦ by rw [← hv, hfin v], fun hp ↦ ?_⟩
  obtain ⟨v₀⟩ := ‹Nonempty V›
  exact ⟨v₀, by rw [hp, hfin v₀]⟩

private lemma closedNeighborhoodIdeal_eq_span_monomial (R : Type*) [CommSemiring R] [Finite V]
    (G : SimpleGraph V) :
    G.closedNeighborhoodIdeal R =
      Ideal.span ((fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : R)) ''
        Set.range (fun v : V ↦ ((G.closedNeighborSet v).toFinite.toFinset).sum
          fun w ↦ Finsupp.single w 1)) := by
  rw [closedNeighborhoodIdeal_def, ← Set.range_comp]
  congr 1; ext p; simp [Set.mem_range, MvPolynomial.squarefreeMonomial_eq_monomial]

/-- Over `[Nontrivial R] [Finite V]`, an exponent `α : V →₀ ℕ` belongs to
`MvPolynomial.monomialUpperSet (G.closedNeighborhoodIdeal R)` if and only if there exists `v : V`
such that `1 ≤ α w` for all `w ∈ G.closedNeighborSet v`. -/
@[grind =] theorem mem_monomialUpperSet_closedNeighborhoodIdeal_iff {R : Type*} [CommSemiring R]
    [Nontrivial R] [Finite V] {G : SimpleGraph V} {α : V →₀ ℕ} :
    α ∈ MvPolynomial.monomialUpperSet (G.closedNeighborhoodIdeal R) ↔
      ∃ v : V, ∀ w ∈ G.closedNeighborSet v, 1 ≤ α w := by
  classical
  rw [MvPolynomial.mem_monomialUpperSet_iff, closedNeighborhoodIdeal_eq_span_monomial,
    MvPolynomial.mem_ideal_span_monomial_image]
  have hsupp : (MvPolynomial.monomial α (1 : R)).support = {α} := by
    rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
  rw [hsupp]
  simp only [Finset.mem_singleton, forall_eq, Set.mem_range, exists_exists_eq_and,
    MvPolynomial.finset_sum_single_one_le_iff, Set.Finite.coe_toFinset, Set.subset_def,
    Finset.mem_coe, Finsupp.mem_support_iff, Nat.one_le_iff_ne_zero]

/-- Over `[Nontrivial R] [Finite V]`, `G.closedNeighborhoodIdeal R` is a proper ideal (`≠ ⊤`). -/
theorem closedNeighborhoodIdeal_ne_top (R : Type*) [CommSemiring R] [Nontrivial R] [Finite V]
    (G : SimpleGraph V) : G.closedNeighborhoodIdeal R ≠ ⊤ := by
  intro htop
  have h0 : (0 : V →₀ ℕ) ∈ MvPolynomial.monomialUpperSet (G.closedNeighborhoodIdeal R) :=
    MvPolynomial.mem_monomialUpperSet_iff.mpr (htop ▸ Submodule.mem_top)
  obtain ⟨v, hv⟩ := mem_monomialUpperSet_closedNeighborhoodIdeal_iff.mp h0
  have h1 := hv v (G.self_mem_closedNeighborSet v)
  simp at h1

/-- Over `[Nontrivial R] [Nonempty V] [Finite V]`, `G.closedNeighborhoodIdeal R` is nonzero
(`≠ ⊥`). -/
theorem closedNeighborhoodIdeal_ne_bot (R : Type*) [CommSemiring R] [Nontrivial R]
    [Nonempty V] [Finite V] (G : SimpleGraph V) : G.closedNeighborhoodIdeal R ≠ ⊥ := by
  intro hbot
  obtain ⟨v⟩ := ‹Nonempty V›
  let α : V →₀ ℕ := ((G.closedNeighborSet v).toFinite.toFinset).sum fun w ↦ Finsupp.single w 1
  have hmem : α ∈ MvPolynomial.monomialUpperSet (G.closedNeighborhoodIdeal R) := by
    rw [MvPolynomial.mem_monomialUpperSet_iff, ← MvPolynomial.squarefreeMonomial_eq_monomial]
    exact G.squarefreeMonomial_closedNeighborSet_mem_closedNeighborhoodIdeal R v
  rw [hbot, MvPolynomial.monomialUpperSet_bot] at hmem
  exact UpperSet.notMem_top hmem

end ClosedNeighborhoodIdeal

/-! ### 3. Second Power `closedNeighborhoodIdeal ^ 2` and Monomial Colon Characterization -/

section SecondPowerAndColon

variable {V : Type*}

private lemma indicator_closedNeighborSet_apply [Finite V] (G : SimpleGraph V) (u w : V)
    [DecidablePred (· ∈ G.closedNeighborSet u)] :
    (((G.closedNeighborSet u).toFinite.toFinset).sum fun z ↦ Finsupp.single z (1 : ℕ)) w =
      if w ∈ G.closedNeighborSet u then 1 else 0 := by
  classical
  rw [sum_apply]
  by_cases hw : w ∈ G.closedNeighborSet u
  · have hmem : w ∈ (G.closedNeighborSet u).toFinite.toFinset :=
      (Set.Finite.mem_toFinset _).mpr hw
    rw [Finset.sum_eq_single w (fun z _ hzw ↦ Finsupp.single_eq_of_ne hzw.symm)
      (fun hnot ↦ False.elim (hnot hmem)), Finsupp.single_eq_same, ite_eq_left hw]
  · rw [Finset.sum_eq_zero fun z hz ↦ Finsupp.single_eq_of_ne fun hwz : w = z ↦
      hw (hwz ▸ (Set.Finite.mem_toFinset _).mp hz), ite_eq_right hw]

private lemma finset_indicator_apply [DecidableEq V] (U : Finset V) (w : V) :
    (U.sum fun z ↦ Finsupp.single z (1 : ℕ)) w = if w ∈ U then 1 else 0 := by
  rw [sum_apply]
  by_cases hw : w ∈ U
  · rw [Finset.sum_eq_single w (fun z _ hzw ↦ Finsupp.single_eq_of_ne hzw.symm)
      (fun hnot ↦ False.elim (hnot hw)), Finsupp.single_eq_same, ite_eq_left hw]
  · rw [Finset.sum_eq_zero fun z hz ↦ Finsupp.single_eq_of_ne fun hwz : w = z ↦
      hw (hwz ▸ hz), ite_eq_right hw]

/-- Over `[Nontrivial R] [Finite V]`, an exponent `α : V →₀ ℕ` belongs to
`MvPolynomial.monomialUpperSet (G.closedNeighborhoodIdeal R ^ 2)` if and only if there exist
vertices `u, v : V` such that for every `w : V`, the sum of closed-neighborhood indicators of
`u` and `v` at `w` is at most `α w`. -/
theorem mem_monomialUpperSet_closedNeighborhoodIdeal_sq_iff {R : Type*} [CommSemiring R]
    [Nontrivial R] [Finite V] {G : SimpleGraph V} {α : V →₀ ℕ} :
    α ∈ MvPolynomial.monomialUpperSet (G.closedNeighborhoodIdeal R ^ 2) ↔
      ∃ u v : V, ∀ w : V,
        (@ite _ (w ∈ G.closedNeighborSet u) (Classical.propDecidable _) 1 0) +
          (@ite _ (w ∈ G.closedNeighborSet v) (Classical.propDecidable _) 1 0) ≤ α w := by
  classical
  have hmon := G.isMonomialIdeal_closedNeighborhoodIdeal R
  rw [sq, hmon.mem_monomialUpperSet_mul_iff hmon]
  refine ⟨?_, ?_⟩
  · rintro ⟨β₁, hβ₁, β₂, hβ₂, hle⟩
    obtain ⟨u, hu⟩ := mem_monomialUpperSet_closedNeighborhoodIdeal_iff.mp hβ₁
    obtain ⟨v, hv⟩ := mem_monomialUpperSet_closedNeighborhoodIdeal_iff.mp hβ₂
    refine ⟨u, v, fun w ↦ ?_⟩
    have hwle := hle w
    rw [add_apply] at hwle
    have h1 : (if w ∈ G.closedNeighborSet u then 1 else 0) ≤ β₁ w := by
      split_ifs with hwu
      · exact hu w hwu
      · exact Nat.zero_le _
    have h2 : (if w ∈ G.closedNeighborSet v then 1 else 0) ≤ β₂ w := by
      split_ifs with hwv
      · exact hv w hwv
      · exact Nat.zero_le _
    omega
  · rintro ⟨u, v, huv⟩
    let γ₁ : V →₀ ℕ := ((G.closedNeighborSet u).toFinite.toFinset).sum fun z ↦ Finsupp.single z 1
    let γ₂ : V →₀ ℕ := ((G.closedNeighborSet v).toFinite.toFinset).sum fun z ↦ Finsupp.single z 1
    have hγ₁ : γ₁ ∈ MvPolynomial.monomialUpperSet (G.closedNeighborhoodIdeal R) := by
      rw [MvPolynomial.mem_monomialUpperSet_iff, ← MvPolynomial.squarefreeMonomial_eq_monomial]
      exact G.squarefreeMonomial_closedNeighborSet_mem_closedNeighborhoodIdeal R u
    have hγ₂ : γ₂ ∈ MvPolynomial.monomialUpperSet (G.closedNeighborhoodIdeal R) := by
      rw [MvPolynomial.mem_monomialUpperSet_iff, ← MvPolynomial.squarefreeMonomial_eq_monomial]
      exact G.squarefreeMonomial_closedNeighborSet_mem_closedNeighborhoodIdeal R v
    refine ⟨γ₁, hγ₁, γ₂, hγ₂, fun w ↦ ?_⟩
    rw [add_apply]
    have heq1 : γ₁ w = if w ∈ G.closedNeighborSet u then 1 else 0 := by
      have hc := indicator_closedNeighborSet_apply G u w
      convert hc
    have heq2 : γ₂ w = if w ∈ G.closedNeighborSet v then 1 else 0 := by
      have hc := indicator_closedNeighborSet_apply G v w
      convert hc
    rw [heq1, heq2]
    convert huv w

/-- Over `[Nontrivial R] [Finite V]`, for any `U : Finset V`, `squarefreeMonomial R U` belongs to
`G.closedNeighborhoodIdeal R ^ 2` if and only if there exist `u, v : V` with disjoint closed
neighborhoods whose union is contained in `U`. -/
theorem squarefreeMonomial_mem_closedNeighborhoodIdeal_sq_iff {R : Type*} [CommSemiring R]
    [Nontrivial R] [Finite V] {G : SimpleGraph V} {U : Finset V} :
    MvPolynomial.squarefreeMonomial R U ∈ G.closedNeighborhoodIdeal R ^ 2 ↔
      ∃ u v : V, Disjoint (G.closedNeighborSet u) (G.closedNeighborSet v) ∧
        G.closedNeighborSet u ∪ G.closedNeighborSet v ⊆ (U : Set V) := by
  classical
  rw [MvPolynomial.squarefreeMonomial_eq_monomial, ← MvPolynomial.mem_monomialUpperSet_iff,
    mem_monomialUpperSet_closedNeighborhoodIdeal_sq_iff]
  refine exists_congr fun u ↦ exists_congr fun v ↦ ?_
  rw [Set.disjoint_left, Set.union_subset_iff, Set.subset_def, Set.subset_def]
  refine ⟨fun h ↦ ⟨fun w hwu hwv ↦ ?_, fun w hwu ↦ ?_, fun w hwv ↦ ?_⟩,
    fun ⟨hdisj, hsubu, hsubv⟩ w ↦ ?_⟩
  · have hw := h w
    rw [finset_indicator_apply, ite_eq_left hwu, ite_eq_left hwv] at hw
    split_ifs at hw <;> omega
  · have hw := h w
    rw [finset_indicator_apply, ite_eq_left hwu] at hw
    rw [Finset.mem_coe]
    by_contra hwU
    rw [ite_eq_right hwU] at hw
    omega
  · have hw := h w
    rw [finset_indicator_apply, ite_eq_left hwv] at hw
    rw [Finset.mem_coe]
    by_contra hwU
    rw [ite_eq_right hwU] at hw
    omega
  · rw [finset_indicator_apply]
    by_cases hwu : w ∈ G.closedNeighborSet u
    · have hwv : w ∉ G.closedNeighborSet v := hdisj hwu
      have hwU : w ∈ U := Finset.mem_coe.mp (hsubu w hwu)
      simp [hwu, hwv, hwU]
    · by_cases hwv : w ∈ G.closedNeighborSet v
      · have hwU : w ∈ U := Finset.mem_coe.mp (hsubv w hwv)
        simp [hwu, hwv, hwU]
      · simp [hwu, hwv]

/-- Over `[Nontrivial R] [Finite V]`, for `U : Finset V` and `j ∉ U`,
`X j * squarefreeMonomial R U ∈ G.closedNeighborhoodIdeal R ^ 2` iff there exist `u, v : V` with
disjoint closed neighborhoods whose union is contained in `insert j (U : Set V)`. -/
theorem X_mul_squarefreeMonomial_mem_closedNeighborhoodIdeal_sq_iff_of_notMem
    {R : Type*} [CommSemiring R] [Nontrivial R] [Finite V] {G : SimpleGraph V} {U : Finset V}
    {j : V} (hj : j ∉ U) :
    MvPolynomial.X j * MvPolynomial.squarefreeMonomial R U ∈ G.closedNeighborhoodIdeal R ^ 2 ↔
      ∃ u v : V, Disjoint (G.closedNeighborSet u) (G.closedNeighborSet v) ∧
        G.closedNeighborSet u ∪ G.closedNeighborSet v ⊆ insert j (U : Set V) := by
  classical
  rw [← MvPolynomial.squarefreeMonomial_insert R hj,
    squarefreeMonomial_mem_closedNeighborhoodIdeal_sq_iff, Finset.coe_insert]

/-- Over `[Nontrivial R] [Finite V]`, for `U : Finset V` and `i ∈ U` with
`squarefreeMonomial R U ∉ G.closedNeighborhoodIdeal R ^ 2`, one has
`X i * squarefreeMonomial R U ∈ G.closedNeighborhoodIdeal R ^ 2` if and only if there exist
`u, v : V` such that `G.closedNeighborSet u ∩ G.closedNeighborSet v = {i}` and
`G.closedNeighborSet u ∪ G.closedNeighborSet v ⊆ (U : Set V)`. -/
theorem X_mul_squarefreeMonomial_mem_closedNeighborhoodIdeal_sq_iff_of_mem
    {R : Type*} [CommSemiring R] [Nontrivial R] [Finite V] {G : SimpleGraph V} {U : Finset V}
    {i : V} (hi : i ∈ U)
    (hnot : MvPolynomial.squarefreeMonomial R U ∉ G.closedNeighborhoodIdeal R ^ 2) :
    MvPolynomial.X i * MvPolynomial.squarefreeMonomial R U ∈ G.closedNeighborhoodIdeal R ^ 2 ↔
      ∃ u v : V, G.closedNeighborSet u ∩ G.closedNeighborSet v = {i} ∧
        G.closedNeighborSet u ∪ G.closedNeighborSet v ⊆ (U : Set V) := by
  classical
  have hmul_mon : MvPolynomial.X i * MvPolynomial.squarefreeMonomial R U =
      MvPolynomial.monomial (Finsupp.single i 1 + U.sum fun z ↦ Finsupp.single z 1) 1 := by
    rw [MvPolynomial.squarefreeMonomial_eq_monomial, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]
  rw [hmul_mon, ← MvPolynomial.mem_monomialUpperSet_iff,
    mem_monomialUpperSet_closedNeighborhoodIdeal_sq_iff]
  rw [squarefreeMonomial_mem_closedNeighborhoodIdeal_sq_iff] at hnot
  push Not at hnot
  refine ⟨?_, ?_⟩
  · rintro ⟨u, v, huv⟩
    have hsub : G.closedNeighborSet u ∪ G.closedNeighborSet v ⊆ (U : Set V) := by
      rw [Set.union_subset_iff, Set.subset_def, Set.subset_def]
      refine ⟨fun w hwu ↦ ?_, fun w hwv ↦ ?_⟩
      · rw [Finset.mem_coe]
        by_cases hwi : w = i
        · exact hwi ▸ hi
        · have hw := huv w
          rw [add_apply, Finsupp.single_eq_of_ne hwi, zero_add,
            finset_indicator_apply, ite_eq_left hwu] at hw
          by_contra hwU
          rw [ite_eq_right hwU] at hw
          omega
      · rw [Finset.mem_coe]
        by_cases hwi : w = i
        · exact hwi ▸ hi
        · have hw := huv w
          rw [add_apply, Finsupp.single_eq_of_ne hwi, zero_add,
            finset_indicator_apply, ite_eq_left hwv] at hw
          by_contra hwU
          rw [ite_eq_right hwU] at hw
          omega
    have hnot_disj : ¬ Disjoint (G.closedNeighborSet u) (G.closedNeighborSet v) :=
      fun hd ↦ hnot u v hd hsub
    rw [Set.not_disjoint_iff] at hnot_disj
    obtain ⟨w₀, hw₀u, hw₀v⟩ := hnot_disj
    refine ⟨u, v, Set.Subset.antisymm (fun w ⟨hwu, hwv⟩ ↦ ?_) ?_, hsub⟩
    · rw [Set.mem_singleton_iff]
      by_contra hwi
      have hw := huv w
      rw [add_apply, Finsupp.single_eq_of_ne hwi, zero_add,
        finset_indicator_apply, ite_eq_left hwu, ite_eq_left hwv] at hw
      split_ifs at hw <;> omega
    · rw [Set.singleton_subset_iff]
      have hw₀i : w₀ = i := by
        by_contra hwi
        have hw := huv w₀
        rw [add_apply, Finsupp.single_eq_of_ne hwi, zero_add,
          finset_indicator_apply, ite_eq_left hw₀u, ite_eq_left hw₀v] at hw
        split_ifs at hw <;> omega
      exact hw₀i ▸ ⟨hw₀u, hw₀v⟩
  · rintro ⟨u, v, hint, hsub⟩
    refine ⟨u, v, fun w ↦ ?_⟩
    rw [add_apply, finset_indicator_apply]
    by_cases hwi : w = i
    · subst hwi
      rw [Finsupp.single_eq_same, ite_eq_left hi]
      split_ifs <;> omega
    · rw [Finsupp.single_eq_of_ne hwi, zero_add]
      by_cases hwu : w ∈ G.closedNeighborSet u
      · have hwv : w ∉ G.closedNeighborSet v := fun hwv ↦
          hwi (Set.mem_singleton_iff.mp (hint ▸ ⟨hwu, hwv⟩))
        have hwU : w ∈ U := Finset.mem_coe.mp (hsub (Or.inl hwu))
        simp [hwu, hwv, hwU]
      · by_cases hwv : w ∈ G.closedNeighborSet v
        · have hwU : w ∈ U := Finset.mem_coe.mp (hsub (Or.inr hwv))
          simp [hwu, hwv, hwU]
        · simp [hwu, hwv]

/-- **Colon-ideal criterion for `(NI(G)^2 : x_U) = idealOfVars V R`.** Over any nontrivial
commutative semiring (or ring) `R` and `[Finite V]`, for any `U : Finset V`,
`(G.closedNeighborhoodIdeal R ^ 2).colon {squarefreeMonomial R U} = MvPolynomial.idealOfVars V R`
if and only if:
1. no pair `u, v : V` with disjoint closed neighborhoods satisfies
   `G.closedNeighborSet u ∪ G.closedNeighborSet v ⊆ U`;
2. for every `i ∈ U`, there exist `u, v : V` with
   `G.closedNeighborSet u ∩ G.closedNeighborSet v = {i}` and
   `G.closedNeighborSet u ∪ G.closedNeighborSet v ⊆ U`;
3. for every `j ∉ U`, there exist `u, v : V` with disjoint closed neighborhoods and
   `G.closedNeighborSet u ∪ G.closedNeighborSet v ⊆ insert j U`. -/
theorem colon_singleton_squarefreeMonomial_eq_idealOfVars_iff {R : Type*} [CommSemiring R]
    [Nontrivial R] [Finite V] {G : SimpleGraph V} {U : Finset V} :
    (G.closedNeighborhoodIdeal R ^ 2).colon
        ({MvPolynomial.squarefreeMonomial R U} : Set (MvPolynomial V R)) =
      MvPolynomial.idealOfVars V R ↔
      (∀ u v : V, Disjoint (G.closedNeighborSet u) (G.closedNeighborSet v) →
        ¬ G.closedNeighborSet u ∪ G.closedNeighborSet v ⊆ (U : Set V)) ∧
      (∀ i ∈ U, ∃ u v : V, G.closedNeighborSet u ∩ G.closedNeighborSet v = {i} ∧
        G.closedNeighborSet u ∪ G.closedNeighborSet v ⊆ (U : Set V)) ∧
      (∀ j, j ∉ U → ∃ u v : V, Disjoint (G.closedNeighborSet u) (G.closedNeighborSet v) ∧
        G.closedNeighborSet u ∪ G.closedNeighborSet v ⊆ insert j (U : Set V)) := by
  have hmon_sq : MvPolynomial.IsMonomialIdeal (G.closedNeighborhoodIdeal R ^ 2) :=
    (G.isMonomialIdeal_closedNeighborhoodIdeal R).pow 2
  have hcol_iff :
      (G.closedNeighborhoodIdeal R ^ 2).colon
          ({MvPolynomial.squarefreeMonomial R U} : Set (MvPolynomial V R)) =
        MvPolynomial.idealOfVars V R ↔
      MvPolynomial.squarefreeMonomial R U ∉ G.closedNeighborhoodIdeal R ^ 2 ∧
        ∀ v : V, MvPolynomial.X v * MvPolynomial.squarefreeMonomial R U ∈
          G.closedNeighborhoodIdeal R ^ 2 := by
    rw [MvPolynomial.squarefreeMonomial_eq_monomial]
    exact colon_singleton_monomial_eq_idealOfVars_iff hmon_sq
  rw [hcol_iff]
  refine ⟨fun ⟨hnot, hX⟩ ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ ?_⟩
  · refine ⟨fun u v hd hsub ↦ hnot
      (squarefreeMonomial_mem_closedNeighborhoodIdeal_sq_iff.mpr ⟨u, v, hd, hsub⟩),
      fun i hi ↦ (X_mul_squarefreeMonomial_mem_closedNeighborhoodIdeal_sq_iff_of_mem hi hnot).mp
        (hX i),
      fun j hj ↦ (X_mul_squarefreeMonomial_mem_closedNeighborhoodIdeal_sq_iff_of_notMem hj).mp
        (hX j)⟩
  · have hnot : MvPolynomial.squarefreeMonomial R U ∉ G.closedNeighborhoodIdeal R ^ 2 := by
      rw [squarefreeMonomial_mem_closedNeighborhoodIdeal_sq_iff]
      rintro ⟨u, v, hd, hsub⟩
      exact h1 u v hd hsub
    refine ⟨hnot, fun w ↦ ?_⟩
    classical
    by_cases hw : w ∈ U
    · exact (X_mul_squarefreeMonomial_mem_closedNeighborhoodIdeal_sq_iff_of_mem hw hnot).mpr
        (h2 w hw)
    · exact (X_mul_squarefreeMonomial_mem_closedNeighborhoodIdeal_sq_iff_of_notMem hw).mpr
        (h3 w hw)

end SecondPowerAndColon

/-! ### 4. Graph Isomorphism Invariance -/

section GraphIsoInvariance

variable {V W : Type*}

private lemma map_renameEquiv_idealOfVars (R : Type*) [CommSemiring R] (e : V ≃ W) :
    (MvPolynomial.idealOfVars V R).map (MvPolynomial.renameEquiv R e).toRingHom =
      MvPolynomial.idealOfVars W R := by
  rw [MvPolynomial.idealOfVars, MvPolynomial.idealOfVars, Ideal.map_span]
  congr 1; ext p; simp only [Set.mem_image, Set.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨e v, by simp⟩
  · rintro ⟨w, rfl⟩
    exact ⟨MvPolynomial.X (e.symm w), ⟨e.symm w, rfl⟩, by simp⟩

/-- A graph isomorphism `e : G ≃g H` transports `G.closedNeighborhoodIdeal R` onto
`H.closedNeighborhoodIdeal R` along `MvPolynomial.renameEquiv R e.toEquiv`. -/
theorem Iso.map_closedNeighborhoodIdeal (R : Type*) [CommSemiring R] [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    (G.closedNeighborhoodIdeal R).map (MvPolynomial.renameEquiv R e.toEquiv).toRingHom =
      H.closedNeighborhoodIdeal R := by
  rw [closedNeighborhoodIdeal_def, closedNeighborhoodIdeal_def, Ideal.map_span]
  congr 1; ext p; simp only [Set.mem_image, Set.mem_range]
  have hmap_nbhd : ∀ v : V,
      (MvPolynomial.renameEquiv R e.toEquiv).toRingHom
          (MvPolynomial.squarefreeMonomial R (G.closedNeighborSet v).toFinite.toFinset) =
        MvPolynomial.squarefreeMonomial R (H.closedNeighborSet (e v)).toFinite.toFinset := by
    intro v
    change MvPolynomial.renameEquiv R e.toEquiv
        (MvPolynomial.squarefreeMonomial R (G.closedNeighborSet v).toFinite.toFinset) = _
    have hfin :
        (G.closedNeighborSet v).toFinite.toFinset.map e.toEquiv.toEmbedding =
          (H.closedNeighborSet (e v)).toFinite.toFinset := by
      rw [← Finset.coe_inj, Finset.coe_map, Set.Finite.coe_toFinset, Set.Finite.coe_toFinset]
      exact e.image_closedNeighborSet v
    rw [← hfin, MvPolynomial.squarefreeMonomial_def, MvPolynomial.squarefreeMonomial_def,
      Finset.prod_map, map_prod]
    exact Finset.prod_congr rfl fun u _ ↦ by simp
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨e v, (hmap_nbhd v).symm⟩
  · rintro ⟨w, rfl⟩
    refine ⟨_, ⟨e.symm w, rfl⟩, ?_⟩
    have hw : e (e.symm w) = w := e.apply_symm_apply w
    simpa only [hw] using hmap_nbhd (e.symm w)

private lemma map_ringEquiv_eq_comap_symm {A B : Type*} [CommSemiring A] [CommSemiring B]
    (φ : A ≃+* B) (J : Ideal A) : J.map φ.toRingHom = J.comap φ.symm.toRingHom :=
  (Ideal.comap_symm φ).symm

private lemma map_ringEquiv_mem_associatedPrimes_iff {A B : Type*} [CommRing A] [CommRing B]
    (φ : A ≃+* B) {I : Ideal A} {P : Ideal A} :
    P.map φ.toRingHom ∈ associatedPrimes B (B ⧸ I.map φ.toRingHom) ↔
      P ∈ associatedPrimes A (A ⧸ I) := by
  rw [← Ideal.ideal_associatedPrimes_eq_quotient, ← Ideal.ideal_associatedPrimes_eq_quotient]
  change (I.map φ.toRingHom).IsAssociatedPrime (P.map φ.toRingHom) ↔ I.IsAssociatedPrime P
  rw [Submodule.isAssociatedPrime_def, Submodule.isAssociatedPrime_def]
  have hp_iff : (P.map φ.toRingHom).IsPrime ↔ P.IsPrime := by
    rw [map_ringEquiv_eq_comap_symm φ P]
    exact ⟨fun h ↦ by simpa [Ideal.comap_comap] using h.comap φ.toRingHom,
      fun h ↦ h.comap φ.symm.toRingHom⟩
  refine and_congr hp_iff ⟨?_, ?_⟩
  · rintro ⟨y, hy⟩
    refine ⟨φ.symm y, ?_⟩
    have hcol : (I.map φ.toRingHom).colon {y} = (I.colon {φ.symm y}).map φ.toRingHom := by
      conv_lhs => rw [← φ.apply_symm_apply y, ← Ideal.colon_span (S := {φ (φ.symm y)})]
      rw [← Ideal.colon_span (S := {φ.symm y}),
        Ideal.map_ringEquiv_colon_set φ I (Ideal.span {φ.symm y}), Ideal.map_span,
        Set.image_singleton]
      rfl
    have hrad : ((I.colon {φ.symm y}).map φ.toRingHom).radical =
        (I.colon {φ.symm y}).radical.map φ.toRingHom := by
      rw [map_ringEquiv_eq_comap_symm φ, map_ringEquiv_eq_comap_symm φ, Ideal.comap_radical]
    rw [hcol, hrad] at hy
    have hinj := congrArg (Ideal.map φ.symm.toRingHom) hy
    simpa only [RingEquiv.toRingHom_eq_coe, Ideal.map_map, RingEquiv.symm_comp,
      Ideal.map_id] using hinj
  · rintro ⟨x, rfl⟩
    refine ⟨φ x, ?_⟩
    have hcol : (I.map φ.toRingHom).colon {φ x} = (I.colon {x}).map φ.toRingHom := by
      rw [← Ideal.colon_span (S := {φ x}), ← Ideal.colon_span (S := {x}),
        Ideal.map_ringEquiv_colon_set φ I (Ideal.span {x}), Ideal.map_span, Set.image_singleton]
      rfl
    rw [hcol, map_ringEquiv_eq_comap_symm φ, map_ringEquiv_eq_comap_symm φ, Ideal.comap_radical]

/-- **Graph isomorphism invariance of maximal homogeneous associated primes of `NI(G)^t`.**
Over any field `k` and finite vertex types `V, W`, a graph isomorphism `e : G ≃g H` preserves and
reflects membership of `idealOfVars` in `associatedPrimes` of
`MvPolynomial _ k ⧸ closedNeighborhoodIdeal k ^ t`. -/
theorem Iso.isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_pow_iff
    (k : Type*) [Field k] [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (t : ℕ) :
    MvPolynomial.idealOfVars V k ∈
        associatedPrimes (MvPolynomial V k)
          (MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ t) ↔
      MvPolynomial.idealOfVars W k ∈
        associatedPrimes (MvPolynomial W k)
          (MvPolynomial W k ⧸ H.closedNeighborhoodIdeal k ^ t) := by
  let φ : MvPolynomial V k ≃+* MvPolynomial W k :=
    (MvPolynomial.renameEquiv k e.toEquiv).toRingEquiv
  have hI : (G.closedNeighborhoodIdeal k ^ t).map φ.toRingHom =
      H.closedNeighborhoodIdeal k ^ t := by
    rw [Ideal.map_pow]
    exact congrArg (· ^ t) (e.map_closedNeighborhoodIdeal k)
  have hP : (MvPolynomial.idealOfVars V k).map φ.toRingHom = MvPolynomial.idealOfVars W k :=
    map_renameEquiv_idealOfVars k e.toEquiv
  rw [← hI, ← hP]
  exact (map_ringEquiv_mem_associatedPrimes_iff φ).symm

end GraphIsoInvariance

/-! ### 5. Concrete Separation Witnesses on `Fin 2` and `Fin 3` -/

section Witnesses

/-- Positive witness on `Fin 2`: for the edgeless graph `⊥ : SimpleGraph (Fin 2)`, the maximal
homogeneous ideal `MvPolynomial.idealOfVars (Fin 2) ℚ` is an associated prime of
`MvPolynomial (Fin 2) ℚ ⧸ (⊥ : SimpleGraph (Fin 2)).closedNeighborhoodIdeal ℚ ^ 2`, witnessed by
the variable `X 0`. -/
theorem mem_associatedPrimes_closedNeighborhoodIdeal_bot_sq_fin_two :
    MvPolynomial.idealOfVars (Fin 2) ℚ ∈
      associatedPrimes (MvPolynomial (Fin 2) ℚ)
        (MvPolynomial (Fin 2) ℚ ⧸
          (⊥ : SimpleGraph (Fin 2)).closedNeighborhoodIdeal ℚ ^ 2) := by
  rw [← Ideal.ideal_associatedPrimes_eq_quotient]
  change ((⊥ : SimpleGraph (Fin 2)).closedNeighborhoodIdeal ℚ ^ 2).IsAssociatedPrime
    (MvPolynomial.idealOfVars (Fin 2) ℚ)
  rw [Submodule.isAssociatedPrime_def]
  have hprime := MvPolynomial.isPrime_idealOfVars (Fin 2) ℚ
  refine ⟨hprime, MvPolynomial.squarefreeMonomial ℚ ({0} : Finset (Fin 2)), ?_⟩
  have hcol :
      ((⊥ : SimpleGraph (Fin 2)).closedNeighborhoodIdeal ℚ ^ 2).colon
          ({MvPolynomial.squarefreeMonomial ℚ ({0} : Finset (Fin 2))} :
            Set (MvPolynomial (Fin 2) ℚ)) =
        MvPolynomial.idealOfVars (Fin 2) ℚ := by
    rw [colon_singleton_squarefreeMonomial_eq_idealOfVars_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro u v hdisj hsub
      have hu : u = 0 := by
        have := hsub (Or.inl ((⊥ : SimpleGraph (Fin 2)).self_mem_closedNeighborSet u))
        simpa using this
      have hv : v = 0 := by
        have := hsub (Or.inr ((⊥ : SimpleGraph (Fin 2)).self_mem_closedNeighborSet v))
        simpa using this
      subst hu hv
      exact Set.disjoint_left.mp hdisj ((⊥ : SimpleGraph (Fin 2)).self_mem_closedNeighborSet 0)
        ((⊥ : SimpleGraph (Fin 2)).self_mem_closedNeighborSet 0)
    · intro i hi
      rw [Finset.mem_singleton] at hi
      subst hi
      exact ⟨0, 0, by simp, by simp⟩
    · intro j hj
      have hj1 : j = 1 := by fin_cases j <;> simp_all
      subst hj1
      refine ⟨0, 1, ?_, ?_⟩
      · rw [closedNeighborSet_bot, closedNeighborSet_bot]
        simp
      · rw [closedNeighborSet_bot, closedNeighborSet_bot]
        intro w hw
        rcases hw with rfl | rfl <;> simp
  rw [hcol, hprime.radical]

/-- Negative witness on `Fin 3`: for the complete graph `⊤ : SimpleGraph (Fin 3)` ($K_3$),
`MvPolynomial.idealOfVars (Fin 3) ℚ` is NOT an associated prime of
`MvPolynomial (Fin 3) ℚ ⧸ (⊤ : SimpleGraph (Fin 3)).closedNeighborhoodIdeal ℚ ^ 2`. -/
theorem notMem_associatedPrimes_closedNeighborhoodIdeal_top_sq_fin_three :
    MvPolynomial.idealOfVars (Fin 3) ℚ ∉
      associatedPrimes (MvPolynomial (Fin 3) ℚ)
        (MvPolynomial (Fin 3) ℚ ⧸
          (⊤ : SimpleGraph (Fin 3)).closedNeighborhoodIdeal ℚ ^ 2) := by
  rw [← Ideal.ideal_associatedPrimes_eq_quotient]
  change ¬ ((⊤ : SimpleGraph (Fin 3)).closedNeighborhoodIdeal ℚ ^ 2).IsAssociatedPrime
    (MvPolynomial.idealOfVars (Fin 3) ℚ)
  rw [Submodule.isAssociatedPrime_def]
  rintro ⟨_, f, hf⟩
  have hmon_sq :
      MvPolynomial.IsMonomialIdeal ((⊤ : SimpleGraph (Fin 3)).closedNeighborhoodIdeal ℚ ^ 2) :=
    ((⊤ : SimpleGraph (Fin 3)).isMonomialIdeal_closedNeighborhoodIdeal ℚ).pow 2
  have hfnot : f ∉ (⊤ : SimpleGraph (Fin 3)).closedNeighborhoodIdeal ℚ ^ 2 := by
    intro hfmem
    apply idealOfVars_ne_top_of_nontrivial (Fin 3) ℚ
    rw [hf, Ideal.radical_eq_top, Ideal.eq_top_iff_one, Submodule.mem_colon_singleton, one_smul]
    exact hfmem
  rw [hmon_sq.mem_iff] at hfnot
  push Not at hfnot
  obtain ⟨m, hm, hmnot⟩ := hfnot
  have hmem_sq_iff : ∀ β : Fin 3 →₀ ℕ,
      MvPolynomial.monomial β (1 : ℚ) ∈
        (⊤ : SimpleGraph (Fin 3)).closedNeighborhoodIdeal ℚ ^ 2 ↔
      ∀ w : Fin 3, 2 ≤ β w := by
    intro β
    classical
    rw [← MvPolynomial.mem_monomialUpperSet_iff,
      mem_monomialUpperSet_closedNeighborhoodIdeal_sq_iff]
    simp only [closedNeighborSet_top, Set.mem_univ, ite_true]
    exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨0, 0, h⟩⟩
  rw [hmem_sq_iff] at hmnot
  push Not at hmnot
  obtain ⟨w, hw⟩ := hmnot
  let j : Fin 3 := w + 1
  have hjw : j ≠ w := by fin_cases w <;> decide
  have hXj_mem : MvPolynomial.X j ∈ MvPolynomial.idealOfVars (Fin 3) ℚ :=
    Ideal.subset_span ⟨j, rfl⟩
  rw [hf, Ideal.mem_radical_iff] at hXj_mem
  obtain ⟨k, hXjk⟩ := hXj_mem
  rw [Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.X_pow_eq_monomial] at hXjk
  have hsupp : Finsupp.single j k + m ∈
      (MvPolynomial.monomial (Finsupp.single j k) (1 : ℚ) * f).support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial_mul, one_mul]
    exact MvPolynomial.mem_support_iff.mp hm
  have hmon_mem := hmon_sq.mem_iff.mp hXjk (Finsupp.single j k + m) hsupp
  have h2le := (hmem_sq_iff (Finsupp.single j k + m)).mp hmon_mem w
  rw [add_apply, Finsupp.single_eq_of_ne hjw.symm, zero_add] at h2le
  omega

/-- Existential positive witness on `Fin 2`: there exists a simple graph `G` on `Fin 2` such that
`MvPolynomial.idealOfVars (Fin 2) ℚ` is an associated prime of
`MvPolynomial (Fin 2) ℚ ⧸ G.closedNeighborhoodIdeal ℚ ^ 2`. -/
theorem exists_mem_associatedPrimes_closedNeighborhoodIdeal_sq_fin_two :
    ∃ G : SimpleGraph (Fin 2),
      MvPolynomial.idealOfVars (Fin 2) ℚ ∈
        associatedPrimes (MvPolynomial (Fin 2) ℚ)
          (MvPolynomial (Fin 2) ℚ ⧸ G.closedNeighborhoodIdeal ℚ ^ 2) :=
  ⟨⊥, mem_associatedPrimes_closedNeighborhoodIdeal_bot_sq_fin_two⟩

/-- Existential negative witness on `Fin 3`: there exists a simple graph `G` on `Fin 3` such that
`MvPolynomial.idealOfVars (Fin 3) ℚ` is not an associated prime of
`MvPolynomial (Fin 3) ℚ ⧸ G.closedNeighborhoodIdeal ℚ ^ 2`. -/
theorem exists_notMem_associatedPrimes_closedNeighborhoodIdeal_sq_fin_three :
    ∃ G : SimpleGraph (Fin 3),
      MvPolynomial.idealOfVars (Fin 3) ℚ ∉
        associatedPrimes (MvPolynomial (Fin 3) ℚ)
          (MvPolynomial (Fin 3) ℚ ⧸ G.closedNeighborhoodIdeal ℚ ^ 2) :=
  ⟨⊤, notMem_associatedPrimes_closedNeighborhoodIdeal_top_sq_fin_three⟩

end Witnesses

end SimpleGraph
