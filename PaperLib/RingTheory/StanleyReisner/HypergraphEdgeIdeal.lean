module

public import PaperLib.Combinatorics.Hypergraph.EdgeInduced
public import PaperLib.RingTheory.StanleyReisner.Defs
public import TauCeti.RingTheory.PowerSeries.Expand

import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.PowerSeries.ProdOneSubXPow

/-!
# Hypergraph Edge Ideals and Multigraded / Weighted Hilbert Series

Edge ideals of arbitrary hypergraphs `H : Hypergraph V` over arbitrary vertex types `V` and
commutative semirings or rings `R`, together with their multigraded formal Hilbert series
`Hypergraph.multigradedHilbertSeries` in `MvPowerSeries V R` and locally finite weighted univariate
Hilbert series `Hypergraph.weightedHilbertSeries` in `PowerSeries R`.

The central algebraic-combinatorial identities express both the multivariable Hilbert series and
its weighted univariate specialization via the edge-induced subhypergraph counting series
`Hypergraph.edgeInducedSeries` and `Hypergraph.weightedEdgeInducedSeries` evaluated at `y = -1`:

- `H.multigradedHilbertSeries R =
    H.edgeInducedSeries (-1 : R) * (⊥ : Hypergraph V).multigradedHilbertSeries R`
  (unconditionally for arbitrary `V`, `H`, and `[CommRing R]`);
- `H.multigradedHilbertSeries R * (∏ v : V, (1 - MvPowerSeries.X v)) =
    H.edgeInducedSeries (-1 : R)` (for `[Fintype V]`);
- `H.weightedHilbertSeries R w hw_pos hw_fin *
    (∏' v : V, (1 - PowerSeries.X ^ (w v) : R⟦X⟧)) =
    H.weightedEdgeInducedSeries w hw_fin (-1 : R)`
  (in `PowerSeries.WithPiTopology` over `[CommRing R] [TopologicalSpace R] [T2Space R]`).

## Main declarations

- `Hypergraph.edgeIdeal`, `Hypergraph.edgeIdeal_def`,
  `Hypergraph.isSquarefreeMonomialIdeal_edgeIdeal`, `Hypergraph.isMonomialIdeal_edgeIdeal`,
  `Hypergraph.monomial_mem_edgeIdeal_iff`, `Hypergraph.mem_edgeIdeal_iff`,
  `Hypergraph.edgeIdeal_bot`, `Hypergraph.edgeIdeal_mono`, `Hypergraph.isRadical_edgeIdeal`:
  edge ideals of hypergraphs, monomial support criteria, monotonicity, and radicality over reduced
  rings.
- `Hypergraph.multigradedHilbertSeries`, `Hypergraph.multigradedHilbertSeries_def`,
  `Hypergraph.coeff_multigradedHilbertSeries`,
  `Hypergraph.coeff_multigradedHilbertSeries_eq_ite_notMem_edgeIdeal`,
  `Hypergraph.multigradedHilbertSeries_bot`,
  `Hypergraph.multigradedHilbertSeries_eq_edgeInducedSeries_mul_bot`,
  `Hypergraph.multigradedHilbertSeries_bot_mul_prod_one_sub_X`,
  `Hypergraph.multigradedHilbertSeries_mul_prod_one_sub_X`: multigraded Hilbert series, the
  arbitrary-vertex edge-induced factorization identity, and the finite-`V` denominator product.
- `Hypergraph.weightedStandardMonomials`, `Hypergraph.weightedHilbertSeries`,
  `Hypergraph.weightedHilbertSeries_def`, `Hypergraph.coeff_weightedHilbertSeries`,
  `Hypergraph.weightedHilbertSeries_eq_weightedEdgeInducedSeries_mul_bot`,
  `Hypergraph.multipliable_one_sub_X_pow_weight`,
  `Hypergraph.isUnit_tprod_one_sub_X_pow_weight`,
  `Hypergraph.weightedHilbertSeries_bot_mul_tprod_one_sub_X_pow`,
  `Hypergraph.weightedHilbertSeries_mul_tprod_one_sub_X_pow`: weighted univariate Hilbert series,
  Euler-product convergence and invertibility, and the edge-induced numerator identity.
- `Hypergraph.edgeIdeal_fin3_witness`, `Hypergraph.multigradedHilbertSeries_fin3_witness`,
  `Hypergraph.weightedHilbertSeries_fin3_witness`: concrete `[Nontrivial]` witnesses on `Fin 3`.

## References

* Pooneh Afsharijoo, Hussein Mourtada, *Neighborly partitions, hypergraphs and Gordon's
  identities*, arXiv:2309.13334 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset PowerSeries

namespace Hypergraph

section EdgeIdeal

variable {V : Type*}

/-- The edge ideal of a hypergraph `H : Hypergraph V` over a commutative semiring `R`, generated
by the squarefree monomials `MvPolynomial.squarefreeMonomial R s` for finite hyperedges
`s : Finset V` with `(s : Set V) ∈ E(H)`. -/
noncomputable def edgeIdeal (R : Type*) [CommSemiring R] (H : Hypergraph V) :
    Ideal (MvPolynomial V R) :=
  Ideal.span ((fun s : Finset V ↦ MvPolynomial.squarefreeMonomial R s) ''
    {s : Finset V | (s : Set V) ∈ E(H)})

/-- Definitional unfolding of `Hypergraph.edgeIdeal`. -/
lemma edgeIdeal_def (R : Type*) [CommSemiring R] (H : Hypergraph V) :
    H.edgeIdeal R =
      Ideal.span ((fun s : Finset V ↦ MvPolynomial.squarefreeMonomial R s) ''
        {s : Finset V | (s : Set V) ∈ E(H)}) := rfl

/-- Every hypergraph edge ideal `H.edgeIdeal R` is a squarefree monomial ideal. -/
theorem isSquarefreeMonomialIdeal_edgeIdeal (R : Type*) [CommSemiring R] (H : Hypergraph V) :
    MvPolynomial.IsSquarefreeMonomialIdeal (H.edgeIdeal R) :=
  MvPolynomial.isSquarefreeMonomialIdeal_span_image _

/-- Every hypergraph edge ideal `H.edgeIdeal R` is a monomial ideal. -/
theorem isMonomialIdeal_edgeIdeal (R : Type*) [CommSemiring R] (H : Hypergraph V) :
    MvPolynomial.IsMonomialIdeal (H.edgeIdeal R) :=
  (isSquarefreeMonomialIdeal_edgeIdeal R H).isMonomialIdeal

private lemma edgeIdeal_eq_span_monomial (R : Type*) [CommSemiring R] (H : Hypergraph V) :
    H.edgeIdeal R =
      Ideal.span ((fun m : V →₀ ℕ ↦ MvPolynomial.monomial m (1 : R)) ''
        ((fun s : Finset V ↦ s.sum fun v ↦ Finsupp.single v 1) ''
          {s : Finset V | (s : Set V) ∈ E(H)})) := by
  rw [edgeIdeal_def]
  congr 1
  ext p
  simp [Set.mem_image, MvPolynomial.squarefreeMonomial_eq_monomial]

/-- Monomial support criterion for membership in `H.edgeIdeal R`: a polynomial `f` belongs to
`H.edgeIdeal R` if and only if the support of every exponent `d ∈ f.support` contains a finite
hyperedge of `H`. -/
@[grind =]
theorem mem_edgeIdeal_iff {R : Type*} [CommSemiring R] {H : Hypergraph V}
    {f : MvPolynomial V R} :
    f ∈ H.edgeIdeal R ↔ ∀ d ∈ f.support, ∃ s : Finset V, (s : Set V) ∈ E(H) ∧ s ⊆ d.support := by
  rw [edgeIdeal_eq_span_monomial, MvPolynomial.mem_ideal_span_monomial_image]
  refine forall₂_congr fun d _ ↦ ?_
  simp only [Set.mem_image, Set.mem_ofPred_eq, exists_exists_and_eq_and]
  refine exists_congr fun s ↦ and_congr_right fun _ ↦ ?_
  rw [MvPolynomial.finset_sum_single_one_le_iff, Finset.coe_subset]

/-- Over `[Nontrivial R]`, a monic monomial `MvPolynomial.monomial d 1` belongs to `H.edgeIdeal R`
if and only if `d.support` contains a finite hyperedge `s` of `H`. -/
@[simp, grind =]
theorem monomial_mem_edgeIdeal_iff {R : Type*} [CommSemiring R] [Nontrivial R] {H : Hypergraph V}
    {d : V →₀ ℕ} :
    MvPolynomial.monomial d (1 : R) ∈ H.edgeIdeal R ↔
      ∃ s : Finset V, (s : Set V) ∈ E(H) ∧ s ⊆ d.support := by
  classical
  rw [mem_edgeIdeal_iff, MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
  simp

/-- The edge ideal of the empty hypergraph `⊥` is the zero ideal `⊥`. -/
@[simp, grind =]
theorem edgeIdeal_bot (R : Type*) [CommSemiring R] :
    (⊥ : Hypergraph V).edgeIdeal R = ⊥ := by
  rw [edgeIdeal_def]
  have hemp : {s : Finset V | (s : Set V) ∈ E((⊥ : Hypergraph V))} = ∅ := by ext s; simp
  rw [hemp, Set.image_empty, Ideal.span_empty]

/-- Monotonicity of `Hypergraph.edgeIdeal` with respect to edge-set inclusion `E(H₁) ⊆ E(H₂)`. -/
theorem edgeIdeal_mono (R : Type*) [CommSemiring R] {H₁ H₂ : Hypergraph V}
    (hE : E(H₁) ⊆ E(H₂)) : H₁.edgeIdeal R ≤ H₂.edgeIdeal R :=
  Ideal.span_mono <| Set.image_mono fun _ hs ↦ hE hs

/-- Over any reduced commutative ring `R`, every hypergraph edge ideal `H.edgeIdeal R` is radical.
-/
theorem isRadical_edgeIdeal (R : Type*) [CommRing R] [IsReduced R] (H : Hypergraph V) :
    (H.edgeIdeal R).IsRadical :=
  (isSquarefreeMonomialIdeal_edgeIdeal R H).isRadical

end EdgeIdeal

section MultigradedHilbertSeries

variable {V : Type*}

/-- The multigraded formal Hilbert series of the quotient by `H.edgeIdeal R`, defined over any
commutative semiring `R` as the indicator formal power series in `MvPowerSeries V R` supported on
exponents `d : V →₀ ℕ` whose support contains no finite hyperedge of `H`. -/
noncomputable def multigradedHilbertSeries (R : Type*) [CommSemiring R] (H : Hypergraph V) :
    MvPowerSeries V R :=
  fun d ↦ @ite R (¬ ∃ s : Finset V, (s : Set V) ∈ E(H) ∧ s ⊆ d.support)
    (Classical.propDecidable _) 1 0

/-- Definitional unfolding of `Hypergraph.multigradedHilbertSeries`. -/
lemma multigradedHilbertSeries_def (R : Type*) [CommSemiring R] (H : Hypergraph V) :
    H.multigradedHilbertSeries R =
      fun d ↦ @ite R (¬ ∃ s : Finset V, (s : Set V) ∈ E(H) ∧ s ⊆ d.support)
        (Classical.propDecidable _) 1 0 := rfl

/-- Exact coefficient formula for `Hypergraph.multigradedHilbertSeries`. -/
@[simp, grind =]
theorem coeff_multigradedHilbertSeries (R : Type*) [CommSemiring R] (H : Hypergraph V)
    (d : V →₀ ℕ) :
    MvPowerSeries.coeff d (H.multigradedHilbertSeries R) =
      @ite R (¬ ∃ s : Finset V, (s : Set V) ∈ E(H) ∧ s ⊆ d.support)
        (Classical.propDecidable _) 1 0 := rfl

/-- Over `[Nontrivial R]`, the `d`-th coefficient of `H.multigradedHilbertSeries R` is `1` if
`MvPolynomial.monomial d 1 ∉ H.edgeIdeal R` and `0` otherwise. -/
theorem coeff_multigradedHilbertSeries_eq_ite_notMem_edgeIdeal (R : Type*) [CommSemiring R]
    [Nontrivial R] (H : Hypergraph V) (d : V →₀ ℕ) :
    MvPowerSeries.coeff d (H.multigradedHilbertSeries R) =
      @ite R (MvPolynomial.monomial d (1 : R) ∉ H.edgeIdeal R) (Classical.propDecidable _) 1 0 := by
  classical
  rw [coeff_multigradedHilbertSeries]
  by_cases h : ∃ s : Finset V, (s : Set V) ∈ E(H) ∧ s ⊆ d.support
  · rw [ite_eq_right (not_not.mpr h), ite_eq_right (not_not.mpr (monomial_mem_edgeIdeal_iff.mpr h))]
  · rw [ite_eq_left h, ite_eq_left (mt monomial_mem_edgeIdeal_iff.mp h)]

/-- The multigraded Hilbert series of the empty hypergraph `⊥` has every coefficient equal to `1`.
-/
theorem multigradedHilbertSeries_bot (R : Type*) [CommSemiring R] :
    (⊥ : Hypergraph V).multigradedHilbertSeries R = fun _ ↦ 1 := by
  ext d
  change MvPowerSeries.coeff d ((⊥ : Hypergraph V).multigradedHilbertSeries R) = 1
  rw [coeff_multigradedHilbertSeries]
  exact ite_eq_left (by simp)

/-- Every coefficient of `(⊥ : Hypergraph V).multigradedHilbertSeries R` equals `1`. -/
theorem coeff_multigradedHilbertSeries_bot (R : Type*) [CommSemiring R] (d : V →₀ ℕ) :
    MvPowerSeries.coeff d ((⊥ : Hypergraph V).multigradedHilbertSeries R) = 1 := by
  rw [multigradedHilbertSeries_bot]; rfl

private lemma sum_powerset_neg_one_pow_card_ring {α R : Type*} [DecidableEq α] [CommRing R]
    (s : Finset α) :
    (∑ m ∈ s.powerset, (-1 : R) ^ m.card) = if s = ∅ then 1 else 0 := by
  have hz : (∑ m ∈ s.powerset, (-1 : ℤ) ^ m.card) = if s = ∅ then 1 else 0 :=
    Finset.sum_powerset_neg_one_pow_card
  have hc := congrArg (Int.cast (R := R)) hz
  simpa only [Int.cast_sum, Int.cast_pow, Int.cast_neg, Int.cast_one, apply_ite Int.cast,
    Int.cast_zero] using hc

private lemma finiteEdgesOn_eq_empty_iff (H : Hypergraph V) (U : Finset V) :
    H.finiteEdgesOn U = ∅ ↔ ¬ ∃ s : Finset V, (s : Set V) ∈ E(H) ∧ s ⊆ U := by
  rw [Finset.eq_empty_iff_forall_notMem]
  simp only [mem_finiteEdgesOn_iff, Finset.coe_subset, not_and, not_exists]
  exact ⟨fun h s hsE hsU ↦ h s hsU hsE, fun h s hsU hsE ↦ h s hsE hsU⟩

private lemma sum_powerset_spanningEdgeFamilies {R : Type*} [CommRing R] (H : Hypergraph V)
    (W : Finset V) :
    ∑ U ∈ W.powerset, ∑ F ∈ H.spanningEdgeFamilies U, (-1 : R) ^ F.card =
      @ite R (¬ ∃ s : Finset V, (s : Set V) ∈ E(H) ∧ s ⊆ W) (Classical.propDecidable _) 1 0 := by
  classical
  have hpart :
      (∑ U ∈ W.powerset, ∑ F ∈ H.spanningEdgeFamilies U, (-1 : R) ^ F.card) =
        ∑ F ∈ (H.finiteEdgesOn W).powerset, (-1 : R) ^ F.card := by
    rw [← Finset.sum_sigma (s := W.powerset) (t := H.spanningEdgeFamilies)
      (f := fun p ↦ (-1 : R) ^ p.2.card)]
    refine Finset.sum_bij (fun p _ ↦ p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨U, F⟩ hp
      rw [Finset.mem_sigma, Finset.mem_powerset, mem_spanningEdgeFamilies_iff] at hp
      rw [Finset.mem_powerset]
      intro s hs
      obtain ⟨hsub, hsE⟩ := mem_finiteEdgesOn_iff.mp (hp.2.1 hs)
      exact mem_finiteEdgesOn_iff.mpr ⟨hsub.trans (Finset.coe_subset.mpr hp.1), hsE⟩
    · rintro ⟨U₁, F₁⟩ hp₁ ⟨U₂, F₂⟩ hp₂ hF
      dsimp only at hF
      rw [Finset.mem_sigma, mem_spanningEdgeFamilies_iff] at hp₁ hp₂
      dsimp only at hp₁ hp₂
      have hU : U₁ = U₂ := by rw [← hp₁.2.2, ← hp₂.2.2, hF]
      subst hU; subst hF; rfl
    · intro F hF
      rw [Finset.mem_powerset] at hF
      let U : Finset V := F.biUnion id
      have hUW : U ⊆ W := by
        intro v hv
        obtain ⟨s, hsF, hvs⟩ := Finset.mem_biUnion.mp hv
        exact Finset.coe_subset.mp (mem_finiteEdgesOn_iff.mp (hF hsF)).1 hvs
      refine ⟨⟨U, F⟩, ?_, rfl⟩
      rw [Finset.mem_sigma, Finset.mem_powerset, mem_spanningEdgeFamilies_iff]
      refine ⟨hUW, fun s hsF ↦ ?_, rfl⟩
      refine mem_finiteEdgesOn_iff.mpr ⟨fun v hv ↦ ?_, (mem_finiteEdgesOn_iff.mp (hF hsF)).2⟩
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨s, hsF, hv⟩)
  rw [hpart, sum_powerset_neg_one_pow_card_ring]
  by_cases h : H.finiteEdgesOn W = ∅
  · rw [ite_eq_left h, ite_eq_left ((finiteEdgesOn_eq_empty_iff H W).mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt (finiteEdgesOn_eq_empty_iff H W).mpr h)]

/-- **Multigraded Hilbert series via edge-induced subhypergraphs.** For any vertex type `V`, any
hypergraph `H : Hypergraph V`, and any commutative ring `R`,
`H.multigradedHilbertSeries R =
  H.edgeInducedSeries (-1 : R) * (⊥ : Hypergraph V).multigradedHilbertSeries R`. -/
theorem multigradedHilbertSeries_eq_edgeInducedSeries_mul_bot {R : Type*} [CommRing R]
    (H : Hypergraph V) :
    H.multigradedHilbertSeries R =
      H.edgeInducedSeries (-1 : R) * (⊥ : Hypergraph V).multigradedHilbertSeries R := by
  classical
  ext d
  rw [coeff_multigradedHilbertSeries, MvPowerSeries.coeff_mul]
  have hmul :
      (∑ p ∈ Finset.antidiagonal d,
          MvPowerSeries.coeff p.1 (H.edgeInducedSeries (-1 : R)) *
            MvPowerSeries.coeff p.2 ((⊥ : Hypergraph V).multigradedHilbertSeries R)) =
        ∑ p ∈ (Finset.antidiagonal d).filter (fun p ↦ ∀ v, p.1 v ≤ 1),
          ∑ F ∈ H.spanningEdgeFamilies p.1.support, (-1 : R) ^ F.card := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [coeff_multigradedHilbertSeries_bot, mul_one, coeff_edgeInducedSeries]
  rw [hmul]
  have hbij :
      (∑ p ∈ (Finset.antidiagonal d).filter (fun p ↦ ∀ v, p.1 v ≤ 1),
          ∑ F ∈ H.spanningEdgeFamilies p.1.support, (-1 : R) ^ F.card) =
        ∑ U ∈ d.support.powerset, ∑ F ∈ H.spanningEdgeFamilies U, (-1 : R) ^ F.card := by
    refine Finset.sum_bij (fun p _ ↦ p.1.support) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at hp
      rw [Finset.mem_powerset]
      intro v hv
      have hle : p.1 v ≤ d v := by rw [← hp.1]; exact Nat.le_add_right _ _
      exact Finsupp.mem_support_iff.mpr fun hd0 ↦
        Finsupp.mem_support_iff.mp hv (Nat.le_zero.mp (hd0 ▸ hle))
    · intro p₁ hp₁ p₂ hp₂ hsupp
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at hp₁ hp₂
      have hp1eq : p₁.1 = p₂.1 := by
        ext v
        by_cases hv : v ∈ p₁.1.support
        · have hv2 : v ∈ p₂.1.support := hsupp ▸ hv
          have h1 := Finsupp.mem_support_iff.mp hv
          have h2 := Finsupp.mem_support_iff.mp hv2
          have hle1 := hp₁.2 v; have hle2 := hp₂.2 v; omega
        · have hv2 : v ∉ p₂.1.support := hsupp ▸ hv
          rw [Finsupp.notMem_support_iff.mp hv, Finsupp.notMem_support_iff.mp hv2]
      have hp2eq : p₁.2 = p₂.2 := add_left_cancel (hp₁.1.trans (hp1eq ▸ hp₂.1.symm))
      exact Prod.ext hp1eq hp2eq
    · intro U hU
      rw [Finset.mem_powerset] at hU
      let a : V →₀ ℕ := Finsupp.indicator U (fun _ _ ↦ 1)
      have ha_le : a ≤ d := fun v ↦ by
        by_cases hv : v ∈ U
        · rw [Finsupp.indicator_of_mem hv]
          exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (hU hv))
        · rw [Finsupp.indicator_of_notMem hv]; exact Nat.zero_le _
      have ha_sq : ∀ v, a v ≤ 1 := fun v ↦ by
        by_cases hv : v ∈ U <;> simp [a, Finsupp.indicator_apply, hv]
      have ha_supp : a.support = U := by
        ext v; simp [a, Finsupp.mem_support_iff, Finsupp.indicator_apply]
      refine ⟨(a, d - a), ?_, ha_supp⟩
      rw [Finset.mem_filter, Finset.mem_antidiagonal]
      exact ⟨add_tsub_cancel_of_le ha_le, ha_sq⟩
  rw [hbij, sum_powerset_spanningEdgeFamilies]

/-- On a finite vertex type `V`, `(⊥ : Hypergraph V).multigradedHilbertSeries R` is the inverse of
`∏ v : V, (1 - MvPowerSeries.X v)` in `MvPowerSeries V R`. -/
theorem multigradedHilbertSeries_bot_mul_prod_one_sub_X [Fintype V] {R : Type*} [CommRing R] :
    (⊥ : Hypergraph V).multigradedHilbertSeries R * (∏ v : V, (1 - MvPowerSeries.X v)) = 1 := by
  classical
  have hprod :
      (∏ v : V, (1 - MvPowerSeries.X v : MvPowerSeries V R)) =
        ∑ U ∈ (Finset.univ : Finset V).powerset,
          MvPowerSeries.monomial (Finsupp.indicator U (fun _ _ ↦ 1)) ((-1 : R) ^ U.card) := by
    have hsub : ∀ v : V, (1 - MvPowerSeries.X v : MvPowerSeries V R) =
        1 + (-MvPowerSeries.X v) := fun v ↦ sub_eq_add_neg _ _
    simp_rw [hsub]
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    have hneg : ∀ v ∈ U, (-MvPowerSeries.X v : MvPowerSeries V R) =
        MvPowerSeries.monomial (Finsupp.single v 1) (-1 : R) := fun v _ ↦ by
      rw [MvPowerSeries.X, ← map_neg]
    rw [Finset.prod_congr rfl hneg, MvPowerSeries.prod_monomial, Finset.prod_const]
    have hexp : (∑ x ∈ U, Finsupp.single x (1 : ℕ)) = Finsupp.indicator U (fun _ _ ↦ 1) := by
      ext v
      rw [sum_apply]
      by_cases hv : v ∈ U
      · rw [Finsupp.indicator_of_mem hv, Finset.sum_eq_single v]
        · simp
        · intro b _ hbv; simp [hbv]
        · intro hnv; exact False.elim (hnv hv)
      · rw [Finsupp.indicator_of_notMem hv, Finset.sum_eq_zero]
        intro b hb; simp [show b ≠ v from fun h ↦ hv (h ▸ hb)]
    rw [hexp]
  ext d
  rw [hprod, Finset.mul_sum, map_sum, MvPowerSeries.coeff_one]
  have hterm : ∀ U ∈ (Finset.univ : Finset V).powerset,
      MvPowerSeries.coeff d
          ((⊥ : Hypergraph V).multigradedHilbertSeries R *
            MvPowerSeries.monomial (Finsupp.indicator U (fun _ _ ↦ 1)) ((-1 : R) ^ U.card)) =
        if U ⊆ d.support then (-1 : R) ^ U.card else 0 := by
    intro U _
    rw [MvPowerSeries.coeff_mul_monomial]
    have hle_iff : Finsupp.indicator U (fun _ _ ↦ (1 : ℕ)) ≤ d ↔ U ⊆ d.support := by
      refine ⟨fun h v hv ↦ Finsupp.mem_support_iff.mpr fun hd0 ↦ ?_, fun h v ↦ ?_⟩
      · have := h v; rw [Finsupp.indicator_of_mem hv, hd0] at this; omega
      · by_cases hv : v ∈ U
        · rw [Finsupp.indicator_of_mem hv]
          exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (h hv))
        · rw [Finsupp.indicator_of_notMem hv]; exact Nat.zero_le _
    by_cases hU : U ⊆ d.support
    · rw [ite_eq_left (hle_iff.mpr hU), ite_eq_left hU, coeff_multigradedHilbertSeries_bot, one_mul]
    · rw [ite_eq_right (mt hle_iff.mp hU), ite_eq_right hU]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  have hfilt : (Finset.univ : Finset V).powerset.filter (fun U ↦ U ⊆ d.support) =
      d.support.powerset := by
    ext U; simp
  rw [hfilt, sum_powerset_neg_one_pow_card_ring]
  by_cases hd : d = 0
  · subst hd; simp
  · have hne : d.support ≠ ∅ := by simpa [Finsupp.support_eq_empty] using hd
    rw [ite_eq_right hne, ite_eq_right hd]

/-- **Finite-vertex denominator formula for the multigraded Hilbert series.** When `[Fintype V]`,
multiplying `H.multigradedHilbertSeries R` by `∏ v : V, (1 - MvPowerSeries.X v)` yields the
edge-induced counting series `H.edgeInducedSeries (-1 : R)`. -/
theorem multigradedHilbertSeries_mul_prod_one_sub_X [Fintype V] {R : Type*} [CommRing R]
    (H : Hypergraph V) :
    H.multigradedHilbertSeries R * (∏ v : V, (1 - MvPowerSeries.X v)) =
      H.edgeInducedSeries (-1 : R) := by
  rw [multigradedHilbertSeries_eq_edgeInducedSeries_mul_bot, mul_assoc,
    multigradedHilbertSeries_bot_mul_prod_one_sub_X, mul_one]

end MultigradedHilbertSeries

section WeightedHilbertSeries

variable {V : Type*}

/-- The finite set of standard monomials of weighted degree `n` for a hypergraph `H : Hypergraph V`
with positive locally finite vertex weights `w : V → ℕ`: exponents `d : V →₀ ℕ` of weighted degree
`d.sum (fun v k ↦ k * w v) = n` whose support contains no finite hyperedge of `H`. -/
noncomputable def weightedStandardMonomials (H : Hypergraph V) (w : V → ℕ)
    (hw_pos : ∀ v, 1 ≤ w v) (hw_fin : ∀ n, {v : V | w v ≤ n}.Finite) (n : ℕ) :
    Finset (V →₀ ℕ) :=
  @Finset.filter (V →₀ ℕ)
    (fun d ↦ ¬ ∃ s : Finset V, (s : Set V) ∈ E(H) ∧ s ⊆ d.support)
    (Classical.decPred _)
    ((hw_fin n).toFinset.weightedFinsuppAntidiag
      (fun v ↦ (⟨w v, Nat.pos_of_ne_zero (by have := hw_pos v; omega)⟩ : ℕ+)) n)

/-- Definitional unfolding of `Hypergraph.weightedStandardMonomials`. -/
lemma weightedStandardMonomials_def (H : Hypergraph V) (w : V → ℕ)
    (hw_pos : ∀ v, 1 ≤ w v) (hw_fin : ∀ n, {v : V | w v ≤ n}.Finite) (n : ℕ) :
    H.weightedStandardMonomials w hw_pos hw_fin n =
      @Finset.filter (V →₀ ℕ)
        (fun d ↦ ¬ ∃ s : Finset V, (s : Set V) ∈ E(H) ∧ s ⊆ d.support)
        (Classical.decPred _)
        ((hw_fin n).toFinset.weightedFinsuppAntidiag
          (fun v ↦ (⟨w v, Nat.pos_of_ne_zero (by have := hw_pos v; omega)⟩ : ℕ+)) n) := rfl

private lemma weighted_sum_eq_sum_on_finset (w : V → ℕ) {s : Finset V} {d : V →₀ ℕ}
    (hs : d.support ⊆ s) :
    d.sum (fun v k ↦ k * w v) = ∑ v ∈ s, w v * d v := by
  rw [Finsupp.sum, Finset.sum_subset hs (fun v _ hv ↦ by simp [Finsupp.notMem_support_iff.mp hv])]
  exact Finset.sum_congr rfl fun v _ ↦ mul_comm _ _

/-- Membership characterization for `Hypergraph.weightedStandardMonomials`: `d` belongs to
`H.weightedStandardMonomials w hw_pos hw_fin n` iff `d.sum (fun v k ↦ k * w v) = n` and
`d.support` contains no finite hyperedge of `H`. -/
@[simp, grind =]
theorem mem_weightedStandardMonomials_iff {H : Hypergraph V} {w : V → ℕ}
    {hw_pos : ∀ v, 1 ≤ w v} {hw_fin : ∀ n, {v : V | w v ≤ n}.Finite} {n : ℕ} {d : V →₀ ℕ} :
    d ∈ H.weightedStandardMonomials w hw_pos hw_fin n ↔
      d.sum (fun v k ↦ k * w v) = n ∧ ¬ ∃ s : Finset V, (s : Set V) ∈ E(H) ∧ s ⊆ d.support := by
  classical
  rw [weightedStandardMonomials_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  refine and_congr_left fun _ ↦ ?_
  let m : V → ℕ+ := fun v ↦ ⟨w v, Nat.pos_of_ne_zero (by have := hw_pos v; omega)⟩
  change d ∈ (hw_fin n).toFinset.weightedFinsuppAntidiag m n ↔ _
  rw [Finset.mem_weightedFinsuppAntidiag]
  refine ⟨fun ⟨hsupp, hsum⟩ ↦ ?_, fun hsum ↦ ?_⟩
  · rw [weighted_sum_eq_sum_on_finset w hsupp]; exact hsum
  · have hsupp : d.support ⊆ (hw_fin n).toFinset := fun v hv ↦ by
      rw [Set.Finite.mem_toFinset]
      have hdv : 1 ≤ d v := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
      have hle : d v * w v ≤ d.sum (fun u k ↦ k * w u) :=
        Finset.single_le_sum (f := fun u ↦ d u * w u) (fun _ _ ↦ Nat.zero_le _) hv
      have hwle : w v ≤ d v * w v := Nat.le_mul_of_pos_left (w v) hdv
      exact hwle.trans (hle.trans_eq hsum)
    exact ⟨hsupp, (weighted_sum_eq_sum_on_finset w hsupp).symm.trans hsum⟩

/-- For the empty hypergraph `⊥`, `weightedStandardMonomials` is the full weighted antidiagonal
`(hw_fin n).toFinset.weightedFinsuppAntidiag`. -/
theorem weightedStandardMonomials_bot (w : V → ℕ) (hw_pos : ∀ v, 1 ≤ w v)
    (hw_fin : ∀ n, {v : V | w v ≤ n}.Finite) (n : ℕ) :
    (⊥ : Hypergraph V).weightedStandardMonomials w hw_pos hw_fin n =
      (hw_fin n).toFinset.weightedFinsuppAntidiag
        (fun v ↦ (⟨w v, Nat.pos_of_ne_zero (by have := hw_pos v; omega)⟩ : ℕ+)) n := by
  ext d
  rw [weightedStandardMonomials_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  simp

/-- The weighted univariate Hilbert series of a hypergraph `H : Hypergraph V` for positive locally
finite vertex weights `w : V → ℕ` over a commutative semiring `R`: the formal power series in
`PowerSeries R` whose `n`-th coefficient is `(H.weightedStandardMonomials w hw_pos hw_fin n).card`
cast to `R`. -/
noncomputable def weightedHilbertSeries (R : Type*) [CommSemiring R] (H : Hypergraph V)
    (w : V → ℕ) (hw_pos : ∀ v, 1 ≤ w v) (hw_fin : ∀ n, {v : V | w v ≤ n}.Finite) :
    PowerSeries R :=
  PowerSeries.mk fun n ↦ ((H.weightedStandardMonomials w hw_pos hw_fin n).card : R)

/-- Definitional unfolding of `Hypergraph.weightedHilbertSeries`. -/
lemma weightedHilbertSeries_def (R : Type*) [CommSemiring R] (H : Hypergraph V)
    (w : V → ℕ) (hw_pos : ∀ v, 1 ≤ w v) (hw_fin : ∀ n, {v : V | w v ≤ n}.Finite) :
    H.weightedHilbertSeries R w hw_pos hw_fin =
      PowerSeries.mk fun n ↦ ((H.weightedStandardMonomials w hw_pos hw_fin n).card : R) := rfl

/-- Exact `n`-th coefficient formula for `Hypergraph.weightedHilbertSeries`. -/
@[simp, grind =]
theorem coeff_weightedHilbertSeries (R : Type*) [CommSemiring R] (H : Hypergraph V)
    (w : V → ℕ) (hw_pos : ∀ v, 1 ≤ w v) (hw_fin : ∀ n, {v : V | w v ≤ n}.Finite) (n : ℕ) :
    PowerSeries.coeff n (H.weightedHilbertSeries R w hw_pos hw_fin) =
      ((H.weightedStandardMonomials w hw_pos hw_fin n).card : R) := by
  rw [weightedHilbertSeries_def, PowerSeries.coeff_mk]

private lemma weighted_sum_add (w : V → ℕ) (a b : V →₀ ℕ) :
    (a + b).sum (fun v k ↦ k * w v) =
      a.sum (fun v k ↦ k * w v) + b.sum (fun v k ↦ k * w v) :=
  Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

private lemma weighted_sum_indicator_one (w : V → ℕ) (U : Finset V) :
    (Finsupp.indicator U (fun _ _ ↦ (1 : ℕ))).sum (fun v k ↦ k * w v) = ∑ v ∈ U, w v := by
  classical
  rw [Finsupp.sum]
  have hsupp : (Finsupp.indicator U (fun _ _ ↦ (1 : ℕ))).support = U := by
    ext v; simp [Finsupp.mem_support_iff, Finsupp.indicator_apply]
  rw [hsupp]
  exact Finset.sum_congr rfl fun v hv ↦ by rw [Finsupp.indicator_of_mem hv, one_mul]

/-- **Weighted univariate Hilbert series via edge-induced subhypergraphs.** For any vertex type `V`,
hypergraph `H : Hypergraph V`, positive locally finite weights `w : V → ℕ`, and commutative ring
`R`, `H.weightedHilbertSeries R w hw_pos hw_fin` equals
`H.weightedEdgeInducedSeries w hw_fin (-1 : R) * (⊥ : Hypergraph V).weightedHilbertSeries ...`. -/
theorem weightedHilbertSeries_eq_weightedEdgeInducedSeries_mul_bot {R : Type*} [CommRing R]
    (H : Hypergraph V) (w : V → ℕ) (hw_pos : ∀ v, 1 ≤ w v)
    (hw_fin : ∀ n, {v : V | w v ≤ n}.Finite) :
    H.weightedHilbertSeries R w hw_pos hw_fin =
      H.weightedEdgeInducedSeries w hw_fin (-1 : R) *
        (⊥ : Hypergraph V).weightedHilbertSeries R w hw_pos hw_fin := by
  classical
  ext n
  rw [coeff_weightedHilbertSeries, PowerSeries.coeff_mul]
  let D : Finset (V →₀ ℕ) := (⊥ : Hypergraph V).weightedStandardMonomials w hw_pos hw_fin n
  have hLHS : ((H.weightedStandardMonomials w hw_pos hw_fin n).card : R) =
      ∑ d ∈ D, ∑ U ∈ d.support.powerset, ∑ F ∈ H.spanningEdgeFamilies U, (-1 : R) ^ F.card := by
    have hcard : ((H.weightedStandardMonomials w hw_pos hw_fin n).card : R) =
        ∑ d ∈ D, @ite R (¬ ∃ s : Finset V, (s : Set V) ∈ E(H) ∧ s ⊆ d.support)
          (Classical.propDecidable _) 1 0 := by
      have hite :
          (∑ d ∈ D, @ite R (¬ ∃ s : Finset V, (s : Set V) ∈ E(H) ∧ s ⊆ d.support)
              (Classical.propDecidable _) 1 0) =
            ((D.filter (fun d ↦ ¬ ∃ s : Finset V, (s : Set V) ∈ E(H) ∧ s ⊆ d.support)).card :
              R) := by
        convert Finset.sum_boole (s := D)
          (p := fun d : V →₀ ℕ ↦ ¬ ∃ s : Finset V, (s : Set V) ∈ E(H) ∧ s ⊆ d.support) (R := R)
      rw [hite]
      congr 2
      ext d
      simp [D, mem_weightedStandardMonomials_iff]
    rw [hcard]
    exact Finset.sum_congr rfl fun d _ ↦ (sum_powerset_spanningEdgeFamilies H d.support).symm
  rw [hLHS]
  let S : Finset (Σ _ : ℕ × ℕ, Finset V × (V →₀ ℕ)) :=
    (Finset.antidiagonal n).sigma fun p ↦
      ((hw_fin p.1).toFinset.powerset.filter (fun U ↦ ∑ v ∈ U, w v = p.1)) ×ˢ
        ((⊥ : Hypergraph V).weightedStandardMonomials w hw_pos hw_fin p.2)
  have hRHS :
      (∑ p ∈ Finset.antidiagonal n,
          PowerSeries.coeff p.1 (H.weightedEdgeInducedSeries w hw_fin (-1 : R)) *
            PowerSeries.coeff p.2 ((⊥ : Hypergraph V).weightedHilbertSeries R w hw_pos hw_fin)) =
        ∑ x ∈ S, ∑ F ∈ H.spanningEdgeFamilies x.2.1, (-1 : R) ^ F.card := by
    rw [Finset.sum_sigma (s := Finset.antidiagonal n)
      (t := fun p ↦ ((hw_fin p.1).toFinset.powerset.filter (fun U ↦ ∑ v ∈ U, w v = p.1)) ×ˢ
        ((⊥ : Hypergraph V).weightedStandardMonomials w hw_pos hw_fin p.2))
      (f := fun x ↦ ∑ F ∈ H.spanningEdgeFamilies x.2.1, (-1 : R) ^ F.card)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_product, coeff_weightedEdgeInducedSeries, coeff_weightedHilbertSeries]
    dsimp only
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hRHS,
    ← Finset.sum_sigma (s := D) (t := fun d ↦ d.support.powerset)
      (f := fun q ↦ ∑ F ∈ H.spanningEdgeFamilies q.2, (-1 : R) ^ F.card)]
  refine Finset.sum_bij
    (fun (q : Σ _ : V →₀ ℕ, Finset V) _ ↦
      (⟨(∑ v ∈ q.2, w v, (q.1 - Finsupp.indicator q.2 (fun _ _ ↦ 1)).sum (fun v k ↦ k * w v)),
        (q.2, q.1 - Finsupp.indicator q.2 (fun _ _ ↦ 1))⟩ : Σ _ : ℕ × ℕ, Finset V × (V →₀ ℕ)))
    ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨d, U⟩ hq
    rw [Finset.mem_sigma, Finset.mem_powerset] at hq
    obtain ⟨hdD, hUd⟩ := hq
    have hdw : d.sum (fun v k ↦ k * w v) = n := (mem_weightedStandardMonomials_iff.mp hdD).1
    let a : V →₀ ℕ := Finsupp.indicator U (fun _ _ ↦ 1)
    have ha_le : a ≤ d := fun v ↦ by
      by_cases hv : v ∈ U
      · rw [Finsupp.indicator_of_mem hv]
        exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (hUd hv))
      · rw [Finsupp.indicator_of_notMem hv]; exact Nat.zero_le _
    have hadd : (∑ v ∈ U, w v) + (d - a).sum (fun v k ↦ k * w v) = n := by
      rw [← weighted_sum_indicator_one w U, ← weighted_sum_add, add_tsub_cancel_of_le ha_le, hdw]
    simp only [S, Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product, Finset.mem_filter,
      Finset.mem_powerset, mem_weightedStandardMonomials_iff]
    refine ⟨hadd, ⟨⟨fun v hv ↦ (Set.Finite.mem_toFinset _).mpr
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hv), trivial⟩, ⟨trivial, by simp⟩⟩⟩
  · rintro ⟨d₁, U₁⟩ hq₁ ⟨d₂, U₂⟩ hq₂ hEq
    rw [Finset.mem_sigma, Finset.mem_powerset] at hq₁ hq₂
    have hU : U₁ = U₂ := congrArg (fun x ↦ x.2.1) hEq
    have hb : d₁ - Finsupp.indicator U₁ (fun _ _ ↦ 1) =
        d₂ - Finsupp.indicator U₂ (fun _ _ ↦ 1) := congrArg (fun x ↦ x.2.2) hEq
    subst hU
    have hle1 : Finsupp.indicator U₁ (fun _ _ ↦ 1) ≤ d₁ := fun v ↦ by
      by_cases hv : v ∈ U₁
      · rw [Finsupp.indicator_of_mem hv]
        exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (hq₁.2 hv))
      · rw [Finsupp.indicator_of_notMem hv]; exact Nat.zero_le _
    have hle2 : Finsupp.indicator U₁ (fun _ _ ↦ 1) ≤ d₂ := fun v ↦ by
      by_cases hv : v ∈ U₁
      · rw [Finsupp.indicator_of_mem hv]
        exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (hq₂.2 hv))
      · rw [Finsupp.indicator_of_notMem hv]; exact Nat.zero_le _
    have hd : d₁ = d₂ := by
      rw [← add_tsub_cancel_of_le hle1, ← add_tsub_cancel_of_le hle2, hb]
    subst hd; rfl
  · rintro ⟨⟨k, m⟩, ⟨U, b⟩⟩ hx
    simp only [S, Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product, Finset.mem_filter,
      Finset.mem_powerset, mem_weightedStandardMonomials_iff] at hx
    obtain ⟨hkm, ⟨⟨_, hUk⟩, ⟨hbm, _⟩⟩⟩ := hx
    let a : V →₀ ℕ := Finsupp.indicator U (fun _ _ ↦ 1)
    let d : V →₀ ℕ := a + b
    have hUd : U ⊆ d.support := fun v hv ↦ by
      rw [Finsupp.mem_support_iff, add_apply, Finsupp.indicator_of_mem hv]; omega
    have hdw : d.sum (fun v c ↦ c * w v) = n := by
      rw [weighted_sum_add, weighted_sum_indicator_one, hUk, hbm, hkm]
    refine ⟨⟨d, U⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma, Finset.mem_powerset]
      exact ⟨mem_weightedStandardMonomials_iff.mpr ⟨hdw, by simp⟩, hUd⟩
    · have hsub : d - a = b := add_tsub_cancel_left a b
      exact Sigma.ext (Prod.ext hUk (by rw [hsub, hbm]))
        (heq_of_eq (Prod.ext rfl hsub))

section TopologicalProduct

open scoped PowerSeries.WithPiTopology

/-- For locally finite vertex weights `w : V → ℕ`, the family `v ↦ 1 - X ^ (w v)` has infinite
product in `PowerSeries.WithPiTopology` whose `n`-th coefficient is given by the finite cutoff
`{v | w v ≤ n}`. -/
private theorem hasProd_one_sub_X_pow_weight {R : Type*} [CommRing R] [TopologicalSpace R]
    (w : V → ℕ) (hw_fin : ∀ n, {v : V | w v ≤ n}.Finite) :
    HasProd (fun v : V ↦ (1 - PowerSeries.X ^ (w v) : R⟦X⟧))
      (PowerSeries.mk fun n ↦
        PowerSeries.coeff n (∏ v ∈ (hw_fin n).toFinset, (1 - PowerSeries.X ^ (w v) : R⟦X⟧))) := by
  refine PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun n ↦ (hw_fin n).toFinset) ?_
  intro n v hv
  have hlt : n + 1 ≤ w v := by
    have hnot : ¬ w v ≤ n := by simpa using hv
    omega
  refine (pow_dvd_pow (PowerSeries.X : R⟦X⟧) hlt).trans ?_
  exact ⟨-1, by ring⟩

/-- For locally finite vertex weights `w : V → ℕ`, the family `v ↦ 1 - X ^ (w v)` is multipliable
in `R⟦X⟧` with the coefficientwise topology `PowerSeries.WithPiTopology`. -/
theorem multipliable_one_sub_X_pow_weight {R : Type*} [CommRing R] [TopologicalSpace R]
    (w : V → ℕ) (hw_fin : ∀ n, {v : V | w v ≤ n}.Finite) :
    Multipliable (fun v : V ↦ (1 - PowerSeries.X ^ (w v) : R⟦X⟧)) :=
  (hasProd_one_sub_X_pow_weight w hw_fin).multipliable

/-- For positive locally finite vertex weights `w : V → ℕ` over `[T2Space R]`, the Euler product
`∏' v : V, (1 - PowerSeries.X ^ (w v))` is a unit in `R⟦X⟧` (its constant coefficient is `1`). -/
theorem isUnit_tprod_one_sub_X_pow_weight {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (w : V → ℕ) (hw_pos : ∀ v, 1 ≤ w v) (hw_fin : ∀ n, {v : V | w v ≤ n}.Finite) :
    IsUnit (∏' v : V, (1 - PowerSeries.X ^ (w v) : R⟦X⟧)) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
    (hasProd_one_sub_X_pow_weight w hw_fin).tprod_eq, PowerSeries.coeff_mk]
  have hemp : (hw_fin 0).toFinset = ∅ := by
    ext v; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.notMem_empty, iff_false]
    have := hw_pos v; omega
  rw [hemp, Finset.prod_empty, PowerSeries.coeff_zero_eq_constantCoeff, map_one]
  exact isUnit_one

/-- **Infinite weighted denominator identity for the empty hypergraph `⊥`.** For positive locally
finite vertex weights `w : V → ℕ` over `[CommRing R] [TopologicalSpace R] [T2Space R]`,
`(⊥ : Hypergraph V).weightedHilbertSeries R w hw_pos hw_fin` is the inverse of the Euler product
`∏' v : V, (1 - PowerSeries.X ^ (w v))` in `R⟦X⟧`. -/
theorem weightedHilbertSeries_bot_mul_tprod_one_sub_X_pow {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] (w : V → ℕ) (hw_pos : ∀ v, 1 ≤ w v)
    (hw_fin : ∀ n, {v : V | w v ≤ n}.Finite) :
    (⊥ : Hypergraph V).weightedHilbertSeries R w hw_pos hw_fin *
        (∏' v : V, (1 - PowerSeries.X ^ (w v) : R⟦X⟧)) = 1 := by
  classical
  have htprod :
      (∏' v : V, (1 - PowerSeries.X ^ (w v) : R⟦X⟧)) =
        PowerSeries.mk fun n ↦
          PowerSeries.coeff n (∏ v ∈ (hw_fin n).toFinset, (1 - PowerSeries.X ^ (w v) : R⟦X⟧)) :=
    (hasProd_one_sub_X_pow_weight w hw_fin).tprod_eq
  ext n
  let s : Finset V := (hw_fin n).toFinset
  let m : V → ℕ+ := fun v ↦ ⟨w v, Nat.pos_of_ne_zero (by have := hw_pos v; omega)⟩
  have hprod_fin :
      (∏ v ∈ s, PowerSeries.expand (m v) (m v).ne_zero (PowerSeries.mk 1 : R⟦X⟧)) *
        (∏ v ∈ s, (1 - PowerSeries.X ^ (w v) : R⟦X⟧)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun v _ ↦
      PowerSeries.expand_mk_one_mul_one_sub_X_pow (m v) (m v).ne_zero
  have hcoeff_bot : ∀ k ≤ n,
      PowerSeries.coeff k ((⊥ : Hypergraph V).weightedHilbertSeries R w hw_pos hw_fin) =
        PowerSeries.coeff k
          (∏ v ∈ s, PowerSeries.expand (m v) (m v).ne_zero (PowerSeries.mk 1 : R⟦X⟧)) := by
    intro k hkn
    rw [coeff_weightedHilbertSeries, PowerSeries.coeff_prod_expand_mk_one]
    congr 1
    have hset : (⊥ : Hypergraph V).weightedStandardMonomials w hw_pos hw_fin k =
        s.weightedFinsuppAntidiag m k := by
      ext d
      rw [mem_weightedStandardMonomials_iff, Finset.mem_weightedFinsuppAntidiag]
      refine ⟨fun ⟨hsum, _⟩ ↦ ?_, fun ⟨hsupp, hsum⟩ ↦ ⟨?_, by simp⟩⟩
      · have hsupp : d.support ⊆ s := fun v hv ↦ by
          rw [Set.Finite.mem_toFinset]
          have hdv : 1 ≤ d v := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
          have hle : d v * w v ≤ d.sum (fun u c ↦ c * w u) :=
            Finset.single_le_sum (f := fun u ↦ d u * w u) (fun _ _ ↦ Nat.zero_le _) hv
          have hwle : w v ≤ d v * w v := Nat.le_mul_of_pos_left (w v) hdv
          exact hwle.trans ((hle.trans_eq hsum).trans hkn)
        exact ⟨hsupp, (weighted_sum_eq_sum_on_finset w hsupp).symm.trans hsum⟩
      · rw [weighted_sum_eq_sum_on_finset w hsupp]; exact hsum
    rw [hset]
  have hcoeff_prod : ∀ k ≤ n,
      PowerSeries.coeff k (∏' v : V, (1 - PowerSeries.X ^ (w v) : R⟦X⟧)) =
        PowerSeries.coeff k (∏ v ∈ s, (1 - PowerSeries.X ^ (w v) : R⟦X⟧)) := by
    intro k hkn
    rw [htprod, PowerSeries.coeff_mk]
    have hsub : (hw_fin k).toFinset ⊆ s := fun v hv ↦ by
      rw [Set.Finite.mem_toFinset] at hv ⊢; exact hv.trans hkn
    refine (PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one hsub fun v hv ↦ ?_).symm
    have hnot : ¬ w v ≤ k := by simpa using (Finset.mem_sdiff.mp hv).2
    have hlt : k + 1 ≤ w v := by omega
    exact (pow_dvd_pow (PowerSeries.X : R⟦X⟧) hlt).trans ⟨-1, by ring⟩
  calc
    PowerSeries.coeff n
        ((⊥ : Hypergraph V).weightedHilbertSeries R w hw_pos hw_fin *
          ∏' v : V, (1 - PowerSeries.X ^ (w v) : R⟦X⟧))
      = ∑ p ∈ Finset.antidiagonal n,
          PowerSeries.coeff p.1 ((⊥ : Hypergraph V).weightedHilbertSeries R w hw_pos hw_fin) *
            PowerSeries.coeff p.2 (∏' v : V, (1 - PowerSeries.X ^ (w v) : R⟦X⟧)) :=
        PowerSeries.coeff_mul _ _ _
    _ = ∑ p ∈ Finset.antidiagonal n,
          PowerSeries.coeff p.1
              (∏ v ∈ s, PowerSeries.expand (m v) (m v).ne_zero (PowerSeries.mk 1 : R⟦X⟧)) *
            PowerSeries.coeff p.2 (∏ v ∈ s, (1 - PowerSeries.X ^ (w v) : R⟦X⟧)) := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hp1 : p.1 ≤ n := by rw [← Finset.mem_antidiagonal.mp hp]; exact Nat.le_add_right _ _
        have hp2 : p.2 ≤ n := by rw [← Finset.mem_antidiagonal.mp hp]; exact Nat.le_add_left _ _
        rw [hcoeff_bot p.1 hp1, hcoeff_prod p.2 hp2]
    _ = PowerSeries.coeff n
          ((∏ v ∈ s, PowerSeries.expand (m v) (m v).ne_zero (PowerSeries.mk 1 : R⟦X⟧)) *
            (∏ v ∈ s, (1 - PowerSeries.X ^ (w v) : R⟦X⟧))) :=
        (PowerSeries.coeff_mul _ _ _).symm
    _ = PowerSeries.coeff n (1 : R⟦X⟧) := by rw [hprod_fin]

/-- **Weighted Hilbert series edge-induced numerator theorem.** For any vertex type `V`, any
hypergraph `H : Hypergraph V`, any positive locally finite weight function `w : V → ℕ`, and any
commutative ring `R` equipped with a `T2Space` topology,
`H.weightedHilbertSeries R w hw_pos hw_fin * (∏' v : V, (1 - PowerSeries.X ^ (w v) : R⟦X⟧))`
equals `H.weightedEdgeInducedSeries w hw_fin (-1 : R)`. -/
theorem weightedHilbertSeries_mul_tprod_one_sub_X_pow {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] (H : Hypergraph V) (w : V → ℕ) (hw_pos : ∀ v, 1 ≤ w v)
    (hw_fin : ∀ n, {v : V | w v ≤ n}.Finite) :
    H.weightedHilbertSeries R w hw_pos hw_fin *
        (∏' v : V, (1 - PowerSeries.X ^ (w v) : R⟦X⟧)) =
      H.weightedEdgeInducedSeries w hw_fin (-1 : R) := by
  rw [weightedHilbertSeries_eq_weightedEdgeInducedSeries_mul_bot, mul_assoc,
    weightedHilbertSeries_bot_mul_tprod_one_sub_X_pow, mul_one]

end TopologicalProduct

end WeightedHilbertSeries

section Witnesses

/-- Concrete `Fin 3` hypergraph with two overlapping edges `{0, 1}` and `{1, 2}` (path `P_3`). -/
private def pathFin3Hypergraph : Hypergraph (Fin 3) where
  vertexSet := Set.univ
  edgeSet := {{(0 : Fin 3), 1}, {(1 : Fin 3), 2}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

private lemma mem_edgeSet_pathFin3_iff (s : Finset (Fin 3)) :
    (s : Set (Fin 3)) ∈ E(pathFin3Hypergraph) ↔ s = {0, 1} ∨ s = {1, 2} := by
  change (s : Set (Fin 3)) = {0, 1} ∨ (s : Set (Fin 3)) = {1, 2} ↔ s = {0, 1} ∨ s = {1, 2}
  rw [show ({(0 : Fin 3), 1} : Set (Fin 3)) = (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) by simp,
    show ({(1 : Fin 3), 2} : Set (Fin 3)) = (({1, 2} : Finset (Fin 3)) : Set (Fin 3)) by simp,
    Finset.coe_inj, Finset.coe_inj]

private lemma not_exists_edge_subset_of_notMem_one {U : Finset (Fin 3)} (h1 : (1 : Fin 3) ∉ U) :
    ¬ ∃ s : Finset (Fin 3), (s : Set (Fin 3)) ∈ E(pathFin3Hypergraph) ∧ s ⊆ U := by
  rintro ⟨s, hsE, hsSub⟩
  rcases (mem_edgeSet_pathFin3_iff s).mp hsE with rfl | rfl
  · exact h1 (hsSub (by decide : (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3))))
  · exact h1 (hsSub (by decide : (1 : Fin 3) ∈ ({1, 2} : Finset (Fin 3))))

/-- Concrete `[Nontrivial R]` witness for `Hypergraph.edgeIdeal` on `Fin 3`: the hypergraph with
edges `{0, 1}` and `{1, 2}` has a nonzero proper radical edge ideal containing `X 0 * X 1` while
excluding `X 0 * X 2`. -/
theorem edgeIdeal_fin3_witness (R : Type*) [CommRing R] [Nontrivial R] [IsReduced R] :
    ∃ H : Hypergraph (Fin 3),
      MvPolynomial.IsSquarefreeMonomialIdeal (H.edgeIdeal R) ∧
      (H.edgeIdeal R).IsRadical ∧
      MvPolynomial.X 0 * MvPolynomial.X 1 ∈ H.edgeIdeal R ∧
      MvPolynomial.X 0 * MvPolynomial.X 2 ∉ H.edgeIdeal R := by
  refine ⟨pathFin3Hypergraph, isSquarefreeMonomialIdeal_edgeIdeal R pathFin3Hypergraph,
    isRadical_edgeIdeal R pathFin3Hypergraph, ?_, ?_⟩
  · have hmul : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 3) R) =
        MvPolynomial.squarefreeMonomial R ({0, 1} : Finset (Fin 3)) := by
      rw [MvPolynomial.squarefreeMonomial_def, Finset.prod_pair (by decide)]
    rw [hmul, edgeIdeal_def]
    exact Ideal.subset_span ⟨{0, 1}, (mem_edgeSet_pathFin3_iff _).mpr (Or.inl rfl), rfl⟩
  · intro hmem
    have hmul : (MvPolynomial.X 0 * MvPolynomial.X 2 : MvPolynomial (Fin 3) R) =
        MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 2 1) (1 : R) := by
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
    rw [hmul, monomial_mem_edgeIdeal_iff] at hmem
    exact not_exists_edge_subset_of_notMem_one (by simp [Finsupp.mem_support_iff]) hmem

/-- Concrete `[Nontrivial R]` witness for `Hypergraph.multigradedHilbertSeries` on `Fin 3`:
for the 2-edge path hypergraph `{{0, 1}, {1, 2}}`, the coefficient at `e_0 + e_2` is `1`, the
coefficient at `e_0 + e_1` is `0` (distinct from `1`), and multiplying by `∏ v, (1 - X v)` recovers
`H.edgeInducedSeries (-1 : R)`. -/
theorem multigradedHilbertSeries_fin3_witness (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ H : Hypergraph (Fin 3),
      MvPowerSeries.coeff (Finsupp.single 0 1 + Finsupp.single 2 1)
          (H.multigradedHilbertSeries R) = 1 ∧
      MvPowerSeries.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
          (H.multigradedHilbertSeries R) = 0 ∧
      (1 : R) ≠ 0 ∧
      H.multigradedHilbertSeries R * (∏ v : Fin 3, (1 - MvPowerSeries.X v)) =
        H.edgeInducedSeries (-1 : R) := by
  refine ⟨pathFin3Hypergraph, ?_, ?_, one_ne_zero,
    multigradedHilbertSeries_mul_prod_one_sub_X pathFin3Hypergraph⟩
  · rw [coeff_multigradedHilbertSeries]
    exact ite_eq_left (not_exists_edge_subset_of_notMem_one (by simp [Finsupp.mem_support_iff]))
  · rw [coeff_multigradedHilbertSeries]
    refine ite_eq_right (not_not.mpr ⟨{0, 1}, (mem_edgeSet_pathFin3_iff _).mpr (Or.inl rfl), ?_⟩)
    intro i hi; fin_cases i <;> simp_all [Finsupp.mem_support_iff]

private lemma spanningEdgeFamilies_pathFin3_singleton_pair {a b : Fin 3}
    (hfe : pathFin3Hypergraph.finiteEdgesOn ({a, b} : Finset (Fin 3)) = {{a, b}}) :
    pathFin3Hypergraph.spanningEdgeFamilies ({a, b} : Finset (Fin 3)) = {{{a, b}}} := by
  classical
  ext F
  rw [mem_spanningEdgeFamilies_iff, hfe, Finset.subset_singleton_iff, Finset.mem_singleton]
  refine ⟨?_, by rintro rfl; exact ⟨Or.inr rfl, by simp⟩⟩
  rintro ⟨rfl | rfl, hbi⟩
  · have hemp : (@Finset.biUnion (Finset (Fin 3)) (Fin 3) (Classical.decEq _) ∅ id) = ∅ := by simp
    rw [hemp] at hbi
    have ha : a ∈ (∅ : Finset (Fin 3)) := by rw [hbi]; simp
    exact absurd ha (Finset.notMem_empty _)
  · rfl

private lemma spanningEdgeFamilies_pathFin3_pair01 :
    pathFin3Hypergraph.spanningEdgeFamilies ({0, 1} : Finset (Fin 3)) = {{{0, 1}}} :=
  spanningEdgeFamilies_pathFin3_singleton_pair <| by
    ext s
    rw [mem_finiteEdgesOn_iff, Finset.coe_subset, mem_edgeSet_pathFin3_iff, Finset.mem_singleton]
    refine ⟨?_, by rintro rfl; exact ⟨Finset.Subset.rfl, Or.inl rfl⟩⟩
    rintro ⟨hsub, rfl | rfl⟩
    · rfl
    · exact absurd (hsub (by decide : (2 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)))) (by decide)

private lemma spanningEdgeFamilies_pathFin3_pair02 :
    pathFin3Hypergraph.spanningEdgeFamilies ({0, 2} : Finset (Fin 3)) = ∅ := by
  classical
  have hfe : pathFin3Hypergraph.finiteEdgesOn ({0, 2} : Finset (Fin 3)) = ∅ := by
    rw [finiteEdgesOn_eq_empty_iff]
    exact not_exists_edge_subset_of_notMem_one (by decide)
  ext F
  rw [mem_spanningEdgeFamilies_iff, hfe, Finset.subset_empty]
  simp only [Finset.notMem_empty, iff_false, not_and]
  rintro rfl hbi
  have hemp : (@Finset.biUnion (Finset (Fin 3)) (Fin 3) (Classical.decEq _) ∅ id) = ∅ := by simp
  rw [hemp] at hbi
  have h0 : (0 : Fin 3) ∈ (∅ : Finset (Fin 3)) := by rw [hbi]; decide
  exact absurd h0 (Finset.notMem_empty _)

private lemma spanningEdgeFamilies_pathFin3_pair12 :
    pathFin3Hypergraph.spanningEdgeFamilies ({1, 2} : Finset (Fin 3)) = {{{1, 2}}} :=
  spanningEdgeFamilies_pathFin3_singleton_pair <| by
    ext s
    rw [mem_finiteEdgesOn_iff, Finset.coe_subset, mem_edgeSet_pathFin3_iff, Finset.mem_singleton]
    refine ⟨?_, by rintro rfl; exact ⟨Finset.Subset.rfl, Or.inr rfl⟩⟩
    rintro ⟨hsub, rfl | rfl⟩
    · exact absurd (hsub (by decide : (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)))) (by decide)
    · rfl

private lemma spanningEdgeFamilies_pathFin3_univ :
    pathFin3Hypergraph.spanningEdgeFamilies (Finset.univ : Finset (Fin 3)) =
      {{{0, 1}, {1, 2}}} := by
  classical
  have hfe : pathFin3Hypergraph.finiteEdgesOn (Finset.univ : Finset (Fin 3)) =
      {{0, 1}, {1, 2}} := by
    ext s; rw [mem_finiteEdgesOn_iff, Finset.coe_subset, mem_edgeSet_pathFin3_iff]; simp
  ext F
  rw [mem_spanningEdgeFamilies_iff, hfe, Finset.mem_singleton]
  refine ⟨?_, by rintro rfl; exact ⟨Finset.Subset.rfl, by ext x; fin_cases x <;> simp⟩⟩
  rintro ⟨hsub, hbi⟩
  have h0 : (0 : Fin 3) ∈ @Finset.biUnion (Finset (Fin 3)) (Fin 3) (Classical.decEq _) F id := by
    have h0u : (0 : Fin 3) ∈ (Finset.univ : Finset (Fin 3)) := Finset.mem_univ 0
    rwa [← hbi] at h0u
  have h2 : (2 : Fin 3) ∈ @Finset.biUnion (Finset (Fin 3)) (Fin 3) (Classical.decEq _) F id := by
    have h2u : (2 : Fin 3) ∈ (Finset.univ : Finset (Fin 3)) := Finset.mem_univ 2
    rwa [← hbi] at h2u
  obtain ⟨s0, hs0F, h0s⟩ : ∃ s ∈ F, (0 : Fin 3) ∈ s := by simpa [Finset.mem_biUnion] using h0
  obtain ⟨s2, hs2F, h2s⟩ : ∃ s ∈ F, (2 : Fin 3) ∈ s := by simpa [Finset.mem_biUnion] using h2
  have h01_mem : ({0, 1} : Finset (Fin 3)) ∈ F := by
    rcases Finset.mem_insert.mp (hsub hs0F) with rfl | hs0'
    · exact hs0F
    · rw [Finset.mem_singleton.mp hs0'] at h0s; exact absurd h0s (by decide)
  have h12_mem : ({1, 2} : Finset (Fin 3)) ∈ F := by
    rcases Finset.mem_insert.mp (hsub hs2F) with hs2' | hs2'
    · rw [hs2'] at h2s; exact absurd h2s (by decide)
    · exact Finset.mem_singleton.mp hs2' ▸ hs2F
  exact Finset.Subset.antisymm hsub
    (Finset.insert_subset_iff.mpr ⟨h01_mem, Finset.singleton_subset_iff.mpr h12_mem⟩)

/-- Concrete witness for `Hypergraph.weightedHilbertSeries` on `Fin 3` with constant unit weights
`w v = 1`: for the 2-edge path hypergraph `{{0, 1}, {1, 2}}` over `ℤ`, the degree-`0` and
degree-`1` Hilbert coefficients are `1` and `3`, while `S_H(q^1, -1)` has `coeff 2 = -2` and
`coeff 3 = 1`. -/
theorem weightedHilbertSeries_fin3_witness :
    let w : Fin 3 → ℕ := fun _ ↦ 1
    let hw_pos : ∀ v : Fin 3, 1 ≤ w v := fun _ ↦ le_rfl
    let hw_fin : ∀ n : ℕ, {v : Fin 3 | w v ≤ n}.Finite := fun _ ↦ Set.toFinite _
    ∃ H : Hypergraph (Fin 3),
      PowerSeries.coeff 0 (H.weightedHilbertSeries ℤ w hw_pos hw_fin) = 1 ∧
      PowerSeries.coeff 1 (H.weightedHilbertSeries ℤ w hw_pos hw_fin) = 3 ∧
      PowerSeries.coeff 2 (H.weightedEdgeInducedSeries w hw_fin (-1 : ℤ)) = -2 ∧
      PowerSeries.coeff 3 (H.weightedEdgeInducedSeries w hw_fin (-1 : ℤ)) = 1 := by
  classical
  let w : Fin 3 → ℕ := fun _ ↦ 1
  let hw_pos : ∀ v : Fin 3, 1 ≤ w v := fun _ ↦ le_rfl
  let hw_fin : ∀ n : ℕ, {v : Fin 3 | w v ≤ n}.Finite := fun _ ↦ Set.toFinite _
  refine ⟨pathFin3Hypergraph, ?_, ?_, ?_, ?_⟩
  · rw [coeff_weightedHilbertSeries]
    have h0 : pathFin3Hypergraph.weightedStandardMonomials w hw_pos hw_fin 0 = {0} := by
      ext d; simp only [mem_weightedStandardMonomials_iff, Finset.mem_singleton]
      refine ⟨fun ⟨hsum, _⟩ ↦ Finsupp.ext fun v ↦ ?_,
        by rintro rfl; exact ⟨by simp, not_exists_edge_subset_of_notMem_one (by simp)⟩⟩
      have hle : d v * 1 ≤ d.sum (fun u k ↦ k * 1) := by
        by_cases hv : v ∈ d.support
        · exact Finset.single_le_sum (f := fun u ↦ d u * 1) (fun _ _ ↦ Nat.zero_le _) hv
        · simp [Finsupp.notMem_support_iff.mp hv]
      have hdv0 : d v = 0 := by have : d v * 1 ≤ 0 := hle.trans_eq hsum; omega
      rw [hdv0, FunLike.coe_zero, Pi.zero_apply]
    rw [h0, Finset.card_singleton]; rfl
  · rw [coeff_weightedHilbertSeries]
    have h1 : pathFin3Hypergraph.weightedStandardMonomials w hw_pos hw_fin 1 =
        {Finsupp.single 0 1, Finsupp.single 1 1, Finsupp.single 2 1} := by
      ext d
      simp only [mem_weightedStandardMonomials_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hsum, _⟩
        have hsum' : d 0 + d 1 + d 2 = 1 := by
          have hs : d.sum (fun v k ↦ k * 1) = ∑ v : Fin 3, d v := by
            rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
            exact Finset.sum_congr rfl fun _ _ ↦ mul_one _
          rw [Fin.sum_univ_three] at hs; exact hs.symm.trans hsum
        rcases (by omega :
            (d 0 = 1 ∧ d 1 = 0 ∧ d 2 = 0) ∨ (d 0 = 0 ∧ d 1 = 1 ∧ d 2 = 0) ∨
            (d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 1)) with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
        · left; ext i; fin_cases i <;> simp [h0, h1, h2]
        · right; left; ext i; fin_cases i <;> simp [h0, h1, h2]
        · right; right; ext i; fin_cases i <;> simp [h0, h1, h2]
      · rintro (rfl | rfl | rfl)
        · exact ⟨by simp [w], not_exists_edge_subset_of_notMem_one (by simp)⟩
        · refine ⟨by simp [w], fun ⟨s, hsE, hsSub⟩ ↦ ?_⟩
          rw [Finsupp.support_single 1 one_ne_zero] at hsSub
          rcases (mem_edgeSet_pathFin3_iff s).mp hsE with rfl | rfl
          · exact absurd (hsSub (by decide : (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)))) (by decide)
          · exact absurd (hsSub (by decide : (2 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)))) (by decide)
        · exact ⟨by simp [w], not_exists_edge_subset_of_notMem_one (by simp)⟩
    rw [h1]
    have h01 : Finsupp.single (0 : Fin 3) (1 : ℕ) ≠ Finsupp.single 1 1 := fun h ↦ by
      have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h; simp at this
    have h02 : Finsupp.single (0 : Fin 3) (1 : ℕ) ≠ Finsupp.single 2 1 := fun h ↦ by
      have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h; simp at this
    have h12 : Finsupp.single (1 : Fin 3) (1 : ℕ) ≠ Finsupp.single 2 1 := fun h ↦ by
      have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h; simp at this
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]; rfl
  · rw [coeff_weightedEdgeInducedSeries]; dsimp only
    rw [show (hw_fin 2).toFinset = Finset.univ by ext v; simp [w]]
    have hfilt : (Finset.univ : Finset (Fin 3)).powerset.filter (fun U ↦ ∑ v ∈ U, w v = 2) =
        {{0, 1}, {0, 2}, {1, 2}} := by
      ext U
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, w, Finset.sum_const, smul_eq_mul, mul_one]
      refine ⟨fun hcard ↦ ?_, by rintro (rfl | rfl | rfl) <;> decide⟩
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
      fin_cases a <;> fin_cases b
      · exact absurd rfl hab
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Finset.pair_comm 1 0)
      · exact absurd rfl hab
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl (Finset.pair_comm 2 0))
      · exact Or.inr (Or.inr (Finset.pair_comm 2 1))
      · exact absurd rfl hab
    rw [hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      spanningEdgeFamilies_pathFin3_pair01, spanningEdgeFamilies_pathFin3_pair02,
      spanningEdgeFamilies_pathFin3_pair12]
    norm_num
  · rw [coeff_weightedEdgeInducedSeries]; dsimp only
    rw [show (hw_fin 3).toFinset = Finset.univ by ext v; simp [w]]
    have hfilt : (Finset.univ : Finset (Fin 3)).powerset.filter (fun U ↦ ∑ v ∈ U, w v = 3) =
        {Finset.univ} := by
      ext U
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
        Finset.mem_singleton, w, Finset.sum_const, smul_eq_mul, mul_one]
      exact ⟨fun h ↦ Finset.eq_univ_of_card U (h.trans (by decide)),
        fun h ↦ h ▸ (by decide : (Finset.univ : Finset (Fin 3)).card = 3)⟩
    rw [hfilt, Finset.sum_singleton, spanningEdgeFamilies_pathFin3_univ, Finset.sum_singleton]
    have hcard : ({({0, 1} : Finset (Fin 3)), {1, 2}} : Finset (Finset (Fin 3))).card = 2 := by
      rw [Finset.card_pair]; intro h
      have h0 : (0 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)) :=
        h ▸ (by decide : (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)))
      exact absurd h0 (by decide)
    rw [hcard]; norm_num

end Witnesses

end Hypergraph
