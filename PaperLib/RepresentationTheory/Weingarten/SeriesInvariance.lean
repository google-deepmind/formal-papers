module

public import PaperLib.RepresentationTheory.Symmetric.JucysMurphy
public import PaperLib.RepresentationTheory.Weingarten.MonotoneWalk
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic

import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Expand
import TauCeti.RingTheory.MvPolynomial.Homogeneous.LinearForm
import TauCeti.RingTheory.MvPolynomial.Homogeneous.PDeriv
import TauCeti.RingTheory.MvPolynomial.Homogeneous.ProjectiveNullstellensatz
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Saturation

/-!
# Jucys--Murphy Complete Homogeneous Expansion, Cycle-Type Invariance, and Walk Convergence

This module establishes the algebraic bridge from Jucys--Murphy elements in the symmetric group
algebra to Stanley--Biane monotone transposition walks on $\Gamma_d$, proving conjugation and
cycle-type invariance as well as analytic convergence of the monotone-walk generating series:

1. **Jucys--Murphy commutativity, Coxeter braiding, and symmetric centrality**: pairwise
   commutativity of `Equiv.Perm.jucysMurphy`, explicit left-to-right Coxeter generator braiding
   identity $s_k J_k = J_{k+1} s_k - 1$ complementing `TauCeti.swap_mul_jucysMurphy_succ`, and
   centrality of symmetric-polynomial evaluations `TauCeti.jucysMurphyEval_mem_center`.
2. **Complete homogeneous Jucys--Murphy expansion and partition-indexed series**:
   $\mathrm{ev}_J(h_r) = \sum_{\sigma \in S_d} m^r(\mathrm{id}, \sigma)\, \sigma \in Z(R[S_d])$,
   conjugation and partition invariance descending to `Nat.Partition.monotoneWalkCount`,
   `Nat.Partition.monotoneWalkPowerSeries`, and `Nat.Partition.monotoneWalkSeries`, total walk count
   $\sum_{\sigma \in S_d} m^r(\mathrm{id}, \sigma) = h_r(0, \dots, d - 1)$, and absolute
   convergence on $|x|(d - 1) < 1$ bounded by $\prod_{k=0}^{d-1} (1 - k|x|)^{-1}$.
3. **Concrete $S_3$ conjugacy invariance and non-centrality**: evaluations
   $m^3(\mathrm{id}, \tau) = 5$ for all three transpositions $\tau \in \mathcal{T}_3$, total
   $\sum_{\sigma \in S_3} m^3(\mathrm{id}, \sigma) = 15$, and $J_1^3 \notin Z(\mathbb{Z}[S_3])$.

## Main declarations

- `Equiv.Perm.swap_mul_jucysMurphy_cast`: companion Coxeter braiding $s_k J_k = J_{k+1} s_k - 1$.
- `Equiv.Perm.jucysMurphyEval_hsymm`, `Equiv.Perm.jucysMurphyEval_hsymm_mem_center`: complete
  homogeneous Jucys--Murphy expansion and group-algebra centrality.
- `Equiv.Perm.monotoneWalkCount_one_conj`, `Equiv.Perm.monotoneWalkCount_eq_of_partition_eq`,
  `Equiv.Perm.sum_monotoneWalkCount_one`: conjugation invariance, cycle-type invariance, and total
  monotone walk count $h_r(0, \dots, d - 1)$.
- `Nat.Partition.exists_perm_partition_eq`, `Nat.Partition.monotoneWalkCount`,
  `Nat.Partition.monotoneWalkPowerSeries`, `Nat.Partition.monotoneWalkSeries`: partition-indexed
  monotone walk counts and generating series with `@[simp, grind =]` bridges.
- `Nat.Partition.summable_monotoneWalkCount_mul_abs_pow`,
  `Nat.Partition.tsum_monotoneWalkCount_mul_abs_pow_le`,
  `Nat.Partition.summable_monotoneWalkCount_mul_pow`,
  `Nat.Partition.summable_complex_monotoneWalkCount_mul_pow`: real and complex convergence bounds.
- `Equiv.Perm.monotoneWalkCount_three_swap_01`, `Equiv.Perm.monotoneWalkCount_three_swap_12`,
  `Equiv.Perm.monotoneWalkCount_three_swap_02`, `Equiv.Perm.sum_monotoneWalkCount_three_fin_three`,
  `Equiv.Perm.jucysMurphy_one_pow_three_notMem_center`: concrete $S_3$ evaluations.

## References

* Maciej Dołęga, Jonathan Novak, *Procesi's Conjecture on the Formanek-Weingarten Function is
  False*, arXiv:2203.08714 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace Equiv.Perm

/-- Companion Coxeter braiding $s_k J_k = J_{k+1} s_k - 1$ in $R[S_n]$ (`k + 1 < n`). -/
theorem swap_mul_jucysMurphy_cast (R : Type*) [Ring R] {n : ℕ} (k : ℕ) (hk : k + 1 < n) :
    MonoidAlgebra.of R (Equiv.Perm (Fin n)) (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩) *
        jucysMurphy R ⟨k, by omega⟩ =
      jucysMurphy R ⟨k + 1, hk⟩ *
        MonoidAlgebra.of R (Equiv.Perm (Fin n)) (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩) - 1 :=
  eq_sub_of_add_eq (TauCeti.jucysMurphy_succ_mul_swap R k hk).symm

/-! ### Complete homogeneous Jucys--Murphy expansion and conjugation invariance -/

private def monotoneTupleEquivSym (d r : ℕ) :
    {j : Fin r → Fin d // Monotone j} ≃ Sym (Fin d) r where
  toFun j := ⟨↑(List.ofFn j.val), by simp⟩
  invFun s :=
    let L := (s : Multiset (Fin d)).sort (· ≤ ·)
    have hlen : L.length = r := (Multiset.length_sort _).trans s.property
    ⟨fun u ↦ L[u.val]'(u.isLt.trans_eq hlen.symm), fun a b hab ↦ by
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact List.pairwise_iff_getElem.mp (Multiset.pairwise_sort _ _) a.val b.val _ _ hlt⟩
  left_inv j := by
    apply Subtype.ext; funext u
    have hsort : (↑(List.ofFn j.val) : Multiset (Fin d)).sort (· ≤ ·) = List.ofFn j.val :=
      (Multiset.coe_eq_coe.mp (Multiset.sort_eq _ (· ≤ ·))).eq_of_pairwise'
        (Multiset.pairwise_sort _ _) (List.pairwise_ofFn.mpr fun {a b} hab ↦ j.property hab.le)
    simp [hsort]
  right_inv s := by
    apply Sym.ext
    have hlen : ((s : Multiset (Fin d)).sort (· ≤ ·)).length = r :=
      (Multiset.length_sort _).trans s.property
    have hofFn : (List.ofFn fun u : Fin r ↦
        ((s : Multiset (Fin d)).sort (· ≤ ·))[u.val]'(u.isLt.trans_eq hlen.symm)) =
        (s : Multiset (Fin d)).sort (· ≤ ·) :=
      List.ext_getElem (by simp [hlen]) fun _ _ _ ↦ by simp
    change (↑(List.ofFn fun u : Fin r ↦
      ((s : Multiset (Fin d)).sort (· ≤ ·))[u.val]'(u.isLt.trans_eq hlen.symm)) :
        Multiset (Fin d)) = (s : Multiset (Fin d))
    rw [hofFn, Multiset.sort_eq]

private lemma listProd_ofFn_sum {A : Type*} [Semiring A] :
    ∀ (r : ℕ) {ι : Fin r → Type*} [∀ u, Fintype (ι u)] (f : ∀ u : Fin r, ι u → A),
      (List.ofFn fun u : Fin r ↦ ∑ x : ι u, f u x).prod =
        ∑ g : (∀ u : Fin r, ι u), (List.ofFn fun u : Fin r ↦ f u (g u)).prod
  | 0, ι, _, f => by
    have : Unique (∀ u : Fin 0, ι u) :=
      { default := fun u ↦ u.elim0, uniq := fun _ ↦ funext fun u ↦ u.elim0 }
    rw [Fintype.sum_unique]; simp
  | r + 1, ι, _, f => by
    rw [List.ofFn_succ, List.prod_cons, listProd_ofFn_sum r (fun u ↦ f u.succ), Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    let e : (ι 0 × ∀ u : Fin r, ι u.succ) ≃ ∀ u : Fin (r + 1), ι u :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun g ↦ (g 0, fun u ↦ g u.succ)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun g ↦ funext fun u ↦ Fin.cases rfl (fun _ ↦ rfl) u }
    rw [← Fintype.sum_prod_type', ← e.sum_comp]
    refine Finset.sum_congr rfl fun ⟨_, _⟩ _ ↦ ?_
    simp [e, List.ofFn_succ]

private lemma listProd_monoidAlgebra_single (R : Type*) [Semiring R] {G : Type*} [Monoid G]
    (L : List G) :
    (L.map fun g ↦ MonoidAlgebra.single g (1 : R)).prod = MonoidAlgebra.single L.prod (1 : R) := by
  induction L with
  | nil => exact MonoidAlgebra.one_def
  | cons g L ih => simp [MonoidAlgebra.single_mul_single, ih]

private def monotonePairsEquivSwaps (d r : ℕ) :
    {p : (Fin r → Fin d) × (Fin r → Fin d) // Monotone p.1 ∧ ∀ u, p.2 u < p.1 u} ≃
      {f : Fin r → {τ : Equiv.Perm (Fin d) // τ ∈ transpositionSet d} //
        Monotone (fun u : Fin r ↦ stanleyBianeLabel (f u).val)} where
  toFun p :=
    ⟨fun u ↦ ⟨Equiv.swap (p.val.2 u) (p.val.1 u), swap_mem_transpositionSet (p.property.2 u).ne⟩,
      fun a b hab ↦ by
        dsimp only
        rw [stanleyBianeLabel_swap_of_lt (p.property.2 a), stanleyBianeLabel_swap_of_lt
            (p.property.2 b)]
        exact Fin.le_iff_val_le_val.mp (p.property.1 hab)⟩
  invFun f :=
    let p : Fin r → transpositionPairs d := fun u ↦ (transpositionPairsEquiv d).symm (f.val u)
    ⟨(fun u ↦ (p u).val.2, fun u ↦ (p u).val.1),
      fun a b hab ↦ Fin.le_iff_val_le_val.mpr (by simpa [p] using f.property hab),
      fun u ↦ mem_transpositionPairs_iff.mp (p u).property⟩
  left_inv p := by
    rcases p with ⟨⟨j, i⟩, hj, hi⟩
    have hsymm : ∀ u : Fin r,
        (transpositionPairsEquiv d).symm
          ⟨Equiv.swap (i u) (j u), swap_mem_transpositionSet (hi u).ne⟩ =
          ⟨(i u, j u), mem_transpositionPairs_iff.mpr (hi u)⟩ := fun u ↦ by
      have happ : transpositionPairsEquiv d ⟨(i u, j u), mem_transpositionPairs_iff.mpr (hi u)⟩ =
          ⟨Equiv.swap (i u) (j u), swap_mem_transpositionSet (hi u).ne⟩ :=
        Subtype.ext (coe_transpositionPairsEquiv_apply _)
      rw [← happ, Equiv.symm_apply_apply]
    apply Subtype.ext; apply Prod.ext <;> funext u
    · exact congrArg (fun q : transpositionPairs d ↦ q.val.2) (hsymm u)
    · exact congrArg (fun q : transpositionPairs d ↦ q.val.1) (hsymm u)
  right_inv f := by
    apply Subtype.ext; funext u; apply Subtype.ext
    exact (coe_transpositionPairsEquiv_apply _).symm.trans <|
      congrArg Subtype.val ((transpositionPairsEquiv d).apply_symm_apply (f.val u))

/-- Ordered upper/lower index-tuple characterization of `monotoneWalkCount r 1 σ`. -/
theorem monotoneWalkCount_one_eq_card_orderedPairs {d : ℕ} (r : ℕ) (σ : Equiv.Perm (Fin d)) :
    monotoneWalkCount r 1 σ =
      Fintype.card {p : (Fin r → Fin d) × (Fin r → Fin d) //
        Monotone p.1 ∧ (∀ u, p.2 u < p.1 u) ∧
          (List.ofFn fun u : Fin r ↦ Equiv.swap (p.2 u) (p.1 u)).prod = σ} := by
  rw [monotoneWalkCount_eq_card_tuple]; symm
  refine Fintype.card_congr
    { toFun := fun p ↦
        let q := monotonePairsEquivSwaps d r ⟨p.val, p.property.1, p.property.2.1⟩
        ⟨q.val, q.property, by simpa [q, monotonePairsEquivSwaps] using p.property.2.2⟩
      invFun := fun f ↦
        let q := (monotonePairsEquivSwaps d r).symm ⟨f.val, f.property.1⟩
        ⟨q.val, q.property.1, q.property.2, by
          have hq := (monotonePairsEquivSwaps d r).apply_symm_apply ⟨f.val, f.property.1⟩
          have hfn : (fun u : Fin r ↦ Equiv.swap (q.val.2 u) (q.val.1 u)) =
              fun u : Fin r ↦ (f.val u).val := funext fun u ↦
            congrArg (fun g : {g : Fin r → {τ : Equiv.Perm (Fin d) //
              τ ∈ transpositionSet d} // _} ↦ (g.val u).val) hq
          simpa [hfn] using f.property.2⟩
      left_inv := fun p ↦ by
        apply Subtype.ext; dsimp only
        exact congrArg Subtype.val
          ((monotonePairsEquivSwaps d r).symm_apply_apply ⟨p.val, p.property.1, p.property.2.1⟩)
      right_inv := fun f ↦ by
        apply Subtype.ext; dsimp only
        exact congrArg Subtype.val
            ((monotonePairsEquivSwaps d r).apply_symm_apply ⟨f.val, f.property.1⟩) }

/-- **Jucys--Murphy evaluation of the complete homogeneous symmetric polynomial:** for any
commutative semiring $R$ and $d, r \in \mathbb{N}$,
$\mathrm{ev}_J(h_r) = \sum_{\sigma \in S_d} m^r(1, \sigma)\, \sigma \in R[S_d]$. -/
theorem jucysMurphyEval_hsymm (R : Type*) [CommSemiring R] (d r : ℕ) :
    TauCeti.jucysMurphyEval R d (MvPolynomial.hsymm (Fin d) R r) =
      ∑ σ : Equiv.Perm (Fin d), MonoidAlgebra.single σ (monotoneWalkCount r 1 σ : R) := by
  let φ := TauCeti.jucysMurphyEval R d
  have hterm : ∀ j : {j : Fin r → Fin d // Monotone j},
      φ ((((monotoneTupleEquivSym d r j : Sym (Fin d) r) : Multiset (Fin d)).map
          MvPolynomial.X).prod) =
        (List.ofFn fun u : Fin r ↦ jucysMurphy R (j.val u)).prod := fun j ↦ by
    change φ (((↑(List.ofFn j.val) : Multiset (Fin d)).map MvPolynomial.X).prod) = _
    rw [Multiset.map_coe, Multiset.prod_coe, map_list_prod, List.map_map, List.map_ofFn]
    simp [φ, Function.comp_def]
  have h1 : φ (MvPolynomial.hsymm (Fin d) R r) =
      ∑ j : {j : Fin r → Fin d // Monotone j},
        (List.ofFn fun u : Fin r ↦ jucysMurphy R (j.val u)).prod := by
    refine (congrArg φ (rfl : MvPolynomial.hsymm (Fin d) R r = _)).trans ?_
    exact (map_sum φ _ _).trans <| ((monotoneTupleEquivSym d r).sum_comp _).symm.trans <|
      Finset.sum_congr rfl fun j _ ↦ hterm j
  rw [h1]
  have hj : ∀ k : Fin d, jucysMurphy R k =
      ∑ i : ↥(Finset.univ.filter (· < k)), MonoidAlgebra.single (Equiv.swap i.val k) (1 : R) :=
    fun k ↦ (jucysMurphy_def R k).trans (Finset.sum_coe_sort _ _).symm
  let sigEquiv : (Σ j : {j : Fin r → Fin d // Monotone j},
      ∀ u : Fin r, ↥(Finset.univ.filter (· < j.val u))) ≃
      {p : (Fin r → Fin d) × (Fin r → Fin d) // Monotone p.1 ∧ ∀ u, p.2 u < p.1 u} :=
    { toFun := fun p ↦ ⟨(p.1.val, fun u ↦ (p.2 u).val), p.1.property,
        fun u ↦ (Finset.mem_filter.mp (p.2 u).property).2⟩
      invFun := fun p ↦ ⟨⟨p.val.1, p.property.1⟩,
        fun u ↦ ⟨p.val.2 u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.property.2 u⟩⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl }
  have hexp : ∑ j : {j : Fin r → Fin d // Monotone j},
        (List.ofFn fun u : Fin r ↦ jucysMurphy R (j.val u)).prod =
      ∑ f : {f : Fin r → {τ : Equiv.Perm (Fin d) // τ ∈ transpositionSet d} //
        Monotone (fun u : Fin r ↦ stanleyBianeLabel (f u).val)},
        MonoidAlgebra.single (List.ofFn fun u : Fin r ↦ (f.val u).val).prod (1 : R) := by
    simp_rw [hj, listProd_ofFn_sum]
    rw [← Fintype.sum_sigma (f := fun p :
        Σ j : {j : Fin r → Fin d // Monotone j}, ∀ u : Fin r, ↥(Finset.univ.filter (· < j.val u)) ↦
          (List.ofFn fun u : Fin r ↦
            MonoidAlgebra.single (Equiv.swap (p.2 u).val (p.1.val u)) (1 : R)).prod),
      ← (sigEquiv.trans (monotonePairsEquivSwaps d r)).sum_comp]
    refine Finset.sum_congr rfl fun ⟨j, i⟩ _ ↦ ?_
    have hL : (List.ofFn fun u : Fin r ↦
          MonoidAlgebra.single (Equiv.swap (i u).val (j.val u)) (1 : R)) =
        (List.ofFn fun u : Fin r ↦ Equiv.swap (i u).val (j.val u)).map
          (fun g ↦ MonoidAlgebra.single g (1 : R)) := by rw [List.map_ofFn]; rfl
    rw [hL, listProd_monoidAlgebra_single]; rfl
  let M := {f : Fin r → {τ : Equiv.Perm (Fin d) // τ ∈ transpositionSet d} //
    Monotone (fun u : Fin r ↦ stanleyBianeLabel (f u).val)}
  rw [hexp, ← Finset.sum_fiberwise_of_maps_to
    (g := fun f : M ↦ (List.ofFn fun u : Fin r ↦ (f.val u).val).prod) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hconst : ∑ f ∈ Finset.univ.filter
      (fun f : M ↦ (List.ofFn fun u : Fin r ↦ (f.val u).val).prod = σ),
        MonoidAlgebra.single (List.ofFn fun u : Fin r ↦ (f.val u).val).prod (1 : R) =
      ∑ _f ∈ Finset.univ.filter (fun f : M ↦ (List.ofFn fun u : Fin r ↦ (f.val u).val).prod = σ),
        MonoidAlgebra.single σ (1 : R) :=
    Finset.sum_congr rfl fun _ hf ↦ by rw [(Finset.mem_filter.mp hf).2]
  have hcard : (Finset.univ.filter
      (fun f : M ↦ (List.ofFn fun u : Fin r ↦ (f.val u).val).prod = σ)).card =
      monotoneWalkCount r 1 σ := by
    rw [monotoneWalkCount_eq_card_tuple, ← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun f ↦ ⟨f.val.val, f.val.property, by simpa using
          (Finset.mem_filter.mp f.property).2⟩
        invFun := fun f ↦
          ⟨⟨f.val, f.property.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using
              f.property.2⟩⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [hconst, Finset.sum_const, MonoidAlgebra.smul_single, nsmul_one, hcard]

/-- **Centrality of the monotone-walk sum:** $\mathrm{ev}_J(h_r)$ lies in the center
$Z(R[S_d])$. -/
theorem jucysMurphyEval_hsymm_mem_center (R : Type*) [CommRing R] (d r : ℕ) :
    TauCeti.jucysMurphyEval R d (MvPolynomial.hsymm (Fin d) R r) ∈
      Subalgebra.center R (MonoidAlgebra R (Equiv.Perm (Fin d))) :=
  TauCeti.jucysMurphyEval_mem_center R (MvPolynomial.hsymm_isSymmetric (Fin d) R r)

/-- **Conjugation invariance of monotone walk counts:** $m^r(1, \pi\sigma\pi^{-1}) = m^r(1, \sigma)$
for all $\pi, \sigma \in S_d$. -/
@[simp, grind =]
theorem monotoneWalkCount_one_conj {d : ℕ} (r : ℕ) (π σ : Equiv.Perm (Fin d)) :
    monotoneWalkCount r 1 (π * σ * π⁻¹) = monotoneWalkCount r 1 σ := by
  let z := TauCeti.jucysMurphyEval ℤ d (MvPolynomial.hsymm (Fin d) ℤ r)
  have hcomm : z * MonoidAlgebra.single π (1 : ℤ) = MonoidAlgebra.single π 1 * z :=
    (Subalgebra.mem_center_iff.mp (jucysMurphyEval_hsymm_mem_center ℤ d r) _).symm
  have hcoeff := congrArg (fun x : MonoidAlgebra ℤ (Equiv.Perm (Fin d)) ↦ x.coeff (π * σ)) hcomm
  have hz : ∀ g : Equiv.Perm (Fin d), z.coeff g = (monotoneWalkCount r 1 g : ℤ) := fun g ↦ by
    rw [show z = _ from jucysMurphyEval_hsymm ℤ d r, MonoidAlgebra.coeff_sum,
      sum_apply, Finset.sum_eq_single g]
    · simp
    · intro c _ hcg; simp [MonoidAlgebra.coeff_single, hcg]
    · intro hg; exact absurd (Finset.mem_univ g) hg
  simp only [MonoidAlgebra.coeff_mul_single_apply, MonoidAlgebra.coeff_single_mul_apply,
    mul_one, one_mul, inv_mul_cancel_left, hz] at hcoeff
  exact Int.ofNat.inj hcoeff

/-- Two conjugate permutations in $S_d$ have the same number of $r$-step monotone walks from `1`. -/
theorem monotoneWalkCount_eq_of_isConj {d : ℕ} (r : ℕ) {σ₁ σ₂ : Equiv.Perm (Fin d)}
    (h : IsConj σ₁ σ₂) :
    monotoneWalkCount r 1 σ₁ = monotoneWalkCount r 1 σ₂ := by
  obtain ⟨π, hπ⟩ := isConj_iff.mp h.symm
  rw [← hπ, monotoneWalkCount_one_conj]

/-- **Cycle-type invariance of monotone walk counts:** if $\sigma_1, \sigma_2 \in S_d$ have the
same cycle partition (`σ₁.partition = σ₂.partition`), then $m^r(1, \sigma_1) = m^r(1, \sigma_2)$. -/
theorem monotoneWalkCount_eq_of_partition_eq {d : ℕ} (r : ℕ) {σ₁ σ₂ : Equiv.Perm (Fin d)}
    (h : σ₁.partition = σ₂.partition) :
    monotoneWalkCount r 1 σ₁ = monotoneWalkCount r 1 σ₂ :=
  monotoneWalkCount_eq_of_isConj r (Equiv.Perm.partition_eq_of_isConj.mpr h)

/-- Cycle-parts invariance across equal-cardinality `Fin` types. -/
theorem monotoneWalkCount_eq_of_parts_partition_eq {d₁ d₂ : ℕ} (r : ℕ)
    {σ₁ : Equiv.Perm (Fin d₁)} {σ₂ : Equiv.Perm (Fin d₂)}
    (h : σ₁.partition.parts = σ₂.partition.parts) :
    monotoneWalkCount r 1 σ₁ = monotoneWalkCount r 1 σ₂ := by
  have hd : d₁ = d₂ := by
    calc d₁ = Fintype.card (Fin d₁) := (Fintype.card_fin d₁).symm
      _ = σ₁.partition.parts.sum := σ₁.partition.parts_sum.symm
      _ = σ₂.partition.parts.sum := by rw [h]
      _ = Fintype.card (Fin d₂) := σ₂.partition.parts_sum
      _ = d₂ := Fintype.card_fin d₂
  subst hd
  exact monotoneWalkCount_eq_of_partition_eq r (Nat.Partition.ext h)

end Equiv.Perm

/-! ### Partition-indexed monotone walk counts, generating series, and convergence -/

namespace Nat.Partition

/-- Every integer partition `α : d.Partition` is realized as the cycle partition of a permutation
`σ : Equiv.Perm (Fin d)` (`σ.partition.parts = α.parts`). -/
theorem exists_perm_partition_eq {d : ℕ} (α : d.Partition) :
    ∃ σ : Equiv.Perm (Fin d), σ.partition.parts = α.parts := by
  let α' : (Fintype.card (Fin d)).Partition :=
    ⟨α.parts, α.parts_pos, by rw [Fintype.card_fin]; exact α.parts_sum⟩
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_partition_eq α'
  exact ⟨σ, congrArg Nat.Partition.parts hσ⟩

/-- Number $m^r(\alpha) \in \mathbb{N}$ of $r$-step Stanley--Biane monotone walks from `1` to any
permutation of cycle type `α : d.Partition`. -/
noncomputable def monotoneWalkCount {d : ℕ} (α : d.Partition) (r : ℕ) : ℕ :=
  Equiv.Perm.monotoneWalkCount r 1 (Classical.choose (exists_perm_partition_eq α))

/-- Explicit representative formula for `Nat.Partition.monotoneWalkCount`. -/
theorem monotoneWalkCount_def {d : ℕ} (α : d.Partition) (r : ℕ) :
    α.monotoneWalkCount r =
      Equiv.Perm.monotoneWalkCount r 1 (Classical.choose (exists_perm_partition_eq α)) := (rfl)

/-- `Nat.Partition.monotoneWalkCount` agrees with `Equiv.Perm.monotoneWalkCount r 1 σ` on every
permutation `σ` realizing `α`. -/
theorem monotoneWalkCount_eq_of_parts_eq {d₁ d₂ : ℕ} {α : d₁.Partition}
    {σ : Equiv.Perm (Fin d₂)} (h : σ.partition.parts = α.parts) (r : ℕ) :
    α.monotoneWalkCount r = Equiv.Perm.monotoneWalkCount r 1 σ :=
  Equiv.Perm.monotoneWalkCount_eq_of_parts_partition_eq r
    ((Classical.choose_spec (exists_perm_partition_eq α)).trans h.symm)

@[simp, grind =]
theorem monotoneWalkCount_partition {d : ℕ} (σ : Equiv.Perm (Fin d)) (r : ℕ) :
    σ.partition.monotoneWalkCount r = Equiv.Perm.monotoneWalkCount r 1 σ :=
  monotoneWalkCount_eq_of_parts_eq rfl r

/-- Formal monotone-walk generating power series
$M(\alpha; x) = \sum_{r=0}^\infty m^r(\alpha)\, x^r \in R[[x]]$ indexed by `α : d.Partition`. -/
noncomputable def monotoneWalkPowerSeries (R : Type*) [Semiring R] {d : ℕ}
    (α : d.Partition) : PowerSeries R :=
  PowerSeries.mk fun r ↦ (α.monotoneWalkCount r : R)

/-- Explicit `PowerSeries.mk` formula for `Nat.Partition.monotoneWalkPowerSeries`. -/
theorem monotoneWalkPowerSeries_def (R : Type*) [Semiring R] {d : ℕ} (α : d.Partition) :
    α.monotoneWalkPowerSeries R = PowerSeries.mk fun r ↦ (α.monotoneWalkCount r : R) := (rfl)

@[simp, grind =]
theorem coeff_monotoneWalkPowerSeries (R : Type*) [Semiring R] {d : ℕ}
    (α : d.Partition) (r : ℕ) :
    PowerSeries.coeff r (α.monotoneWalkPowerSeries R) = (α.monotoneWalkCount r : R) := by
  simp [monotoneWalkPowerSeries_def]

/-- Real monotone-walk generating series
$M(\alpha; x) = \sum_{r=0}^\infty m^r(\alpha)\, x^r \in \mathbb{R}$ indexed by `α : d.Partition`. -/
noncomputable def monotoneWalkSeries {d : ℕ} (α : d.Partition) (x : ℝ) : ℝ :=
  ∑' r : ℕ, (α.monotoneWalkCount r : ℝ) * x ^ r

/-- Explicit `tsum` formula for `Nat.Partition.monotoneWalkSeries`. -/
theorem monotoneWalkSeries_def {d : ℕ} (α : d.Partition) (x : ℝ) :
    α.monotoneWalkSeries x = ∑' r : ℕ, (α.monotoneWalkCount r : ℝ) * x ^ r := (rfl)

end Nat.Partition

namespace Equiv.Perm

/-- Partition-invariance bridge `monotoneWalkCount r 1 σ = σ.partition.monotoneWalkCount r`. -/
@[grind =]
theorem monotoneWalkCount_one_eq_partition {d : ℕ} (r : ℕ) (σ : Equiv.Perm (Fin d)) :
    monotoneWalkCount r 1 σ = σ.partition.monotoneWalkCount r :=
  (Nat.Partition.monotoneWalkCount_partition σ r).symm

/-- Partition bridge `monotoneWalkCount r ρ σ = (ρ⁻¹ * σ).partition.monotoneWalkCount r`. -/
@[grind =]
theorem monotoneWalkCount_eq_partition {d : ℕ} (r : ℕ) (ρ σ : Equiv.Perm (Fin d)) :
    monotoneWalkCount r ρ σ = (ρ⁻¹ * σ).partition.monotoneWalkCount r := by
  rw [monotoneWalkCount_eq_one_mul_inv, monotoneWalkCount_one_eq_partition]

/-- Partition-invariance bridge for `Equiv.Perm.monotoneWalkPowerSeries`. -/
@[grind =]
theorem monotoneWalkPowerSeries_eq_partition (R : Type*) [Semiring R] {d : ℕ}
    (σ : Equiv.Perm (Fin d)) :
    monotoneWalkPowerSeries R σ = σ.partition.monotoneWalkPowerSeries R := by
  ext r; simp

/-- Partition-invariance bridge for `Equiv.Perm.monotoneWalkSeries`. -/
@[grind =]
theorem monotoneWalkSeries_eq_partition {d : ℕ} (σ : Equiv.Perm (Fin d)) (x : ℝ) :
    monotoneWalkSeries σ x = σ.partition.monotoneWalkSeries x := by
  simp [monotoneWalkSeries_def, Nat.Partition.monotoneWalkSeries_def]

/-- **Total monotone walk count:** summing $m^r(1, \sigma)$ over all $\sigma \in S_d$ evaluates the
complete homogeneous symmetric polynomial $h_r$ at $(0, 1, \dots, d - 1)$. -/
theorem sum_monotoneWalkCount_one (d r : ℕ) :
    ∑ σ : Equiv.Perm (Fin d), monotoneWalkCount r 1 σ =
      MvPolynomial.eval Fin.val (MvPolynomial.hsymm (Fin d) ℕ r) := by
  let aug : MonoidAlgebra ℕ (Equiv.Perm (Fin d)) →+* ℕ :=
    MonoidAlgebra.liftNCRingHom (RingHom.id ℕ) 1 (fun _ _ ↦ Commute.all _ _)
  have haug_jm : ∀ k : Fin d, aug (jucysMurphy ℕ k) = k.val := fun k ↦ by
    have hIio : Finset.univ.filter (· < k) = Finset.Iio k := by ext x; simp
    simp [aug, jucysMurphy_def, hIio, Fin.card_Iio, MonoidAlgebra.liftNCRingHom_single]
  have hcomp : aug.comp (TauCeti.jucysMurphyEval ℕ d).toRingHom = MvPolynomial.eval Fin.val := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.eval_C,
        ← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
        map_nsmul, map_one, smul_eq_mul, mul_one]
    · intro k
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.eval_X,
        TauCeti.jucysMurphyEval_X, haug_jm]
  have heq := congrArg aug (jucysMurphyEval_hsymm ℕ d r)
  have hlhs : aug (TauCeti.jucysMurphyEval ℕ d (MvPolynomial.hsymm (Fin d) ℕ r)) =
      MvPolynomial.eval Fin.val (MvPolynomial.hsymm (Fin d) ℕ r) :=
    congrArg (fun f : MvPolynomial (Fin d) ℕ →+* ℕ ↦ f (MvPolynomial.hsymm (Fin d) ℕ r)) hcomp
  have hrhs : aug (∑ σ : Equiv.Perm (Fin d),
      MonoidAlgebra.single σ (monotoneWalkCount r 1 σ)) =
      ∑ σ : Equiv.Perm (Fin d), monotoneWalkCount r 1 σ := by
    simp [aug, MonoidAlgebra.liftNCRingHom_single]
  exact hrhs.symm.trans (heq.symm.trans hlhs)

end Equiv.Perm

namespace Nat.Partition

/-- Pointwise bound $m^r(\alpha) \le h_r(0, 1, \dots, d - 1)$ for every partition `α` of `d`. -/
theorem monotoneWalkCount_le_eval_hsymm {d : ℕ} (α : d.Partition) (r : ℕ) :
    α.monotoneWalkCount r ≤ MvPolynomial.eval Fin.val (MvPolynomial.hsymm (Fin d) ℕ r) := by
  obtain ⟨σ, hσ⟩ := exists_perm_partition_eq α
  rw [monotoneWalkCount_eq_of_parts_eq hσ, ← Equiv.Perm.sum_monotoneWalkCount_one d r]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ σ)

private lemma summable_and_tsum_prod_powerSeries {ι : Type*} (s : Finset ι)
    (F : ι → PowerSeries ℝ) (hnn : ∀ i ∈ s, ∀ n, 0 ≤ PowerSeries.coeff n (F i))
    (hsum : ∀ i ∈ s, Summable fun n ↦ PowerSeries.coeff n (F i)) :
    (∀ n, 0 ≤ PowerSeries.coeff n (∏ i ∈ s, F i)) ∧
      Summable (fun n ↦ PowerSeries.coeff n (∏ i ∈ s, F i)) ∧
      (∑' n, PowerSeries.coeff n (∏ i ∈ s, F i)) = ∏ i ∈ s, ∑' n, PowerSeries.coeff n (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun n ↦ ?_, ?_, ?_⟩
    · rw [Finset.prod_empty, PowerSeries.coeff_one]; split_ifs <;> norm_num
    · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
      rw [Finset.prod_empty, PowerSeries.coeff_one, ite_eq_right_iff]
      exact fun h0 ↦ absurd (Finset.mem_singleton.mpr h0) hn
    · rw [Finset.prod_empty, Finset.prod_empty, tsum_eq_single 0]
      · simp
      · intro n hn; simp [PowerSeries.coeff_one, hn]
  | @insert a s ha ih =>
    obtain ⟨hnn_s, hsum_s, htsum_s⟩ := ih (fun i hi ↦ hnn i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hsum i (Finset.mem_insert_of_mem hi))
    let f : ℕ → ℝ := fun n ↦ PowerSeries.coeff n (F a)
    let g : ℕ → ℝ := fun n ↦ PowerSeries.coeff n (∏ i ∈ s, F i)
    have hnn_a : ∀ n, 0 ≤ f n := hnn a (Finset.mem_insert_self a s)
    have hsum_a : Summable f := hsum a (Finset.mem_insert_self a s)
    have hnorm_a : Summable fun n ↦ ‖f n‖ := by
      simpa [f, Real.norm_of_nonneg (hnn_a _)] using hsum_a
    have hnorm_s : Summable fun n ↦ ‖g n‖ := by
      simpa [g, Real.norm_of_nonneg (hnn_s _)] using hsum_s
    have hfn : (fun n ↦ PowerSeries.coeff n (∏ i ∈ insert a s, F i)) =
        fun n ↦ ∑ p ∈ Finset.antidiagonal n, f p.1 * g p.2 := by
      funext n; rw [Finset.prod_insert ha, PowerSeries.coeff_mul]
    have hcauchy : (∑' n, ∑ p ∈ Finset.antidiagonal n, f p.1 * g p.2) = (∑' n, f n) * ∑' n, g n :=
      (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hnorm_a hnorm_s).symm
    refine ⟨fun n ↦ ?_, ?_, ?_⟩
    · rw [congrFun hfn n]; exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (hnn_a p.1) (hnn_s p.2)
    · rw [hfn]; exact summable_sum_mul_antidiagonal_of_summable_norm' hnorm_a hsum_a hnorm_s hsum_s
    · rw [hfn, hcauchy, Finset.prod_insert ha, htsum_s]

private lemma summable_and_tsum_eval_hsymm {d : ℕ} {y : ℝ} (hy0 : 0 ≤ y)
    (hy : y * ((d : ℝ) - 1) < 1) :
    Summable (fun r : ℕ ↦
        (MvPolynomial.eval Fin.val (MvPolynomial.hsymm (Fin d) ℕ r) : ℝ) * y ^ r) ∧
      (∑' r : ℕ, (MvPolynomial.eval Fin.val (MvPolynomial.hsymm (Fin d) ℕ r) : ℝ) * y ^ r) =
        ∏ k : Fin d, (1 - (k : ℝ) * y)⁻¹ := by
  have hk_lt : ∀ k : Fin d, (k : ℝ) * y < 1 := fun k ↦ by
    have : (k.val : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast k.isLt
    nlinarith
  let F : Fin d → PowerSeries ℝ := fun k ↦ PowerSeries.mk fun n ↦ ((k : ℝ) * y) ^ n
  have hprod : ∏ k : Fin d, F k = PowerSeries.mk fun r ↦
      MvPolynomial.aeval (fun k : Fin d ↦ (k : ℝ) * y) (MvPolynomial.hsymm (Fin d) ℝ r) :=
    (TauCeti.mk_aeval_hsymm_eq_prod_mk_pow (R := ℝ) (fun k : Fin d ↦ (k : ℝ) * y)).symm
  have hcoeff : ∀ r : ℕ, PowerSeries.coeff r (∏ k : Fin d, F k) =
      (MvPolynomial.eval Fin.val (MvPolynomial.hsymm (Fin d) ℕ r) : ℝ) * y ^ r := fun r ↦ by
    rw [hprod, PowerSeries.coeff_mk, MvPolynomial.aeval_def]
    have hhom := (MvPolynomial.isHomogeneous_hsymm (σ := Fin d) (R := ℝ) r).eval₂_const_mul
      (algebraMap ℝ ℝ) (fun k : Fin d ↦ (k : ℝ)) y
    have hscal : (fun i : Fin d ↦ y * (i : ℝ)) = (fun k : Fin d ↦ (k : ℝ) * y) := by
      funext k; ring
    rw [← hscal, hhom, mul_comm (y ^ r), Algebra.algebraMap_self]
    change (MvPolynomial.eval (fun k : Fin d ↦ (k : ℝ)) (MvPolynomial.hsymm (Fin d) ℝ r)) *
      y ^ r = _
    congr 1
    rw [TauCeti.eval_hsymm, TauCeti.eval_hsymm, Nat.cast_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Nat.cast_multiset_prod, Multiset.map_map]; rfl
  have hfn_F : ∀ k : Fin d, (fun n ↦ PowerSeries.coeff n (F k)) = fun n ↦ ((k : ℝ) * y) ^ n :=
    fun k ↦ funext fun n ↦ PowerSeries.coeff_mk n _
  obtain ⟨-, hsum, htsum⟩ := summable_and_tsum_prod_powerSeries (Finset.univ : Finset (Fin d)) F
    (fun k _ n ↦ by rw [congrFun (hfn_F k) n]; positivity)
    (fun k _ ↦ by rw [hfn_F k]; exact summable_geometric_of_lt_one (by positivity) (hk_lt k))
  have hfn_prod : (fun r ↦ PowerSeries.coeff r (∏ k : Fin d, F k)) =
      fun r ↦ (MvPolynomial.eval Fin.val (MvPolynomial.hsymm (Fin d) ℕ r) : ℝ) * y ^ r :=
    funext hcoeff
  rw [hfn_prod] at hsum htsum
  refine ⟨hsum, htsum.trans <| Finset.prod_congr rfl fun k _ ↦ ?_⟩
  rw [hfn_F k]; exact tsum_geometric_of_lt_one (by positivity) (hk_lt k)

/-- **Absolute summability of `Nat.Partition.monotoneWalkSeries`:** for `|x| * (d - 1) < 1`,
`∑_{r ≥ 0} m^r(α) |x|^r` converges. -/
theorem summable_monotoneWalkCount_mul_abs_pow {d : ℕ} (α : d.Partition) {x : ℝ}
    (hx : |x| * ((d : ℝ) - 1) < 1) :
    Summable fun r : ℕ ↦ (α.monotoneWalkCount r : ℝ) * |x| ^ r :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun r ↦ mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (α.monotoneWalkCount_le_eval_hsymm r)) (by positivity))
    (summable_and_tsum_eval_hsymm (abs_nonneg x) hx).1

/-- **Product generating-series bound:** for `|x| * (d - 1) < 1`,
$\sum_{r=0}^\infty m^r(\alpha)\, |x|^r \le \prod_{k=0}^{d-1} (1 - k|x|)^{-1}$. -/
theorem tsum_monotoneWalkCount_mul_abs_pow_le {d : ℕ} (α : d.Partition) {x : ℝ}
    (hx : |x| * ((d : ℝ) - 1) < 1) :
    (∑' r : ℕ, (α.monotoneWalkCount r : ℝ) * |x| ^ r) ≤ ∏ k : Fin d, (1 - (k : ℝ) * |x|)⁻¹ := by
  obtain ⟨hsum_maj, htsum_maj⟩ := summable_and_tsum_eval_hsymm (abs_nonneg x) hx
  exact htsum_maj ▸ (α.summable_monotoneWalkCount_mul_abs_pow hx).tsum_le_tsum
    (fun r ↦ mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (α.monotoneWalkCount_le_eval_hsymm r)) (by positivity)) hsum_maj

/-- Real summability of `Nat.Partition.monotoneWalkSeries` on `|x| * (d - 1) < 1`. -/
theorem summable_monotoneWalkCount_mul_pow {d : ℕ} (α : d.Partition) {x : ℝ}
    (hx : |x| * ((d : ℝ) - 1) < 1) :
    Summable fun r : ℕ ↦ (α.monotoneWalkCount r : ℝ) * x ^ r := by
  refine Summable.of_norm ?_
  have h : (fun r ↦ ‖(α.monotoneWalkCount r : ℝ) * x ^ r‖) =
      fun r ↦ (α.monotoneWalkCount r : ℝ) * |x| ^ r := funext fun r ↦ by
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact h ▸ α.summable_monotoneWalkCount_mul_abs_pow hx

/-- Complex summability of $\sum_{r \ge 0} m^r(\alpha)\, z^r$ on open disk `‖z‖ * (d - 1) < 1`. -/
theorem summable_complex_monotoneWalkCount_mul_pow {d : ℕ} (α : d.Partition) {z : ℂ}
    (hz : ‖z‖ * ((d : ℝ) - 1) < 1) :
    Summable fun r : ℕ ↦ (α.monotoneWalkCount r : ℂ) * z ^ r := by
  refine Summable.of_norm ?_
  have h : (fun r ↦ ‖(α.monotoneWalkCount r : ℂ) * z ^ r‖) =
      fun r ↦ (α.monotoneWalkCount r : ℝ) * |‖z‖| ^ r := funext fun r ↦ by
    rw [norm_mul, norm_pow, Complex.norm_natCast, abs_norm]
  exact h ▸ α.summable_monotoneWalkCount_mul_abs_pow (by rwa [abs_norm])

end Nat.Partition

/-! ### Concrete $S_3$ conjugacy invariance and non-centrality of $J_1^3$ -/

namespace Equiv.Perm

/-- On $S_3$, there are `5` monotone `3`-step walks from `1` to `(0 1)`. -/
theorem monotoneWalkCount_three_swap_01 :
    monotoneWalkCount 3 1 (Equiv.swap (0 : Fin 3) 1) = 5 := by
  rw [monotoneWalkCount_one_eq_card_orderedPairs]; decide

/-- On $S_3$, there are `5` monotone `3`-step walks from `1` to `(1 2)`. -/
theorem monotoneWalkCount_three_swap_12 :
    monotoneWalkCount 3 1 (Equiv.swap (1 : Fin 3) 2) = 5 := by
  rw [show Equiv.swap (1 : Fin 3) 2 = Equiv.swap 0 2 * Equiv.swap 0 1 * (Equiv.swap 0 2)⁻¹ by
      decide, monotoneWalkCount_one_conj, monotoneWalkCount_three_swap_01]

/-- On $S_3$, there are `5` monotone `3`-step walks from `1` to `(0 2)`. -/
theorem monotoneWalkCount_three_swap_02 :
    monotoneWalkCount 3 1 (Equiv.swap (0 : Fin 3) 2) = 5 := by
  rw [show Equiv.swap (0 : Fin 3) 2 = Equiv.swap 1 2 * Equiv.swap 0 1 * (Equiv.swap 1 2)⁻¹ by
      decide, monotoneWalkCount_one_conj, monotoneWalkCount_three_swap_01]

/-- On $S_3$, the total number of `3`-step monotone walks starting at `1` is `15 = h_3(0, 1, 2)`. -/
theorem sum_monotoneWalkCount_three_fin_three :
    ∑ σ : Equiv.Perm (Fin 3), monotoneWalkCount 3 1 σ = 15 := by
  rw [sum_monotoneWalkCount_one, TauCeti.eval_hsymm]; decide

/-- Unlike $\mathrm{ev}_J(h_3) \in Z(\mathbb{Z}[S_3])$, the individual cube $J_1^3 = (0 \; 1)$ is
not central in $\mathbb{Z}[S_3]$. -/
theorem jucysMurphy_one_pow_three_notMem_center :
    jucysMurphy ℤ (1 : Fin 3) ^ 3 ∉
      Subalgebra.center ℤ (MonoidAlgebra ℤ (Equiv.Perm (Fin 3))) := by
  intro hmem
  have hJ1 : jucysMurphy ℤ (1 : Fin 3) = MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) 1 := by
    rw [jucysMurphy_def, show (Finset.univ.filter (· < (1 : Fin 3))) = {0} by decide,
      Finset.sum_singleton]
  have hcube : jucysMurphy ℤ (1 : Fin 3) ^ 3 =
      MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) 1 := by
    rw [hJ1, pow_three, MonoidAlgebra.single_mul_single, Equiv.swap_mul_self, mul_one,
      MonoidAlgebra.single_mul_single, one_mul, mul_one]
  have hcomm := Subalgebra.mem_center_iff.mp hmem
    (MonoidAlgebra.single (Equiv.swap (1 : Fin 3) 2) 1)
  rw [hcube, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul] at hcomm
  have hcoeff := congrArg (fun x : MonoidAlgebra ℤ (Equiv.Perm (Fin 3)) ↦
    x.coeff (Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1)) hcomm
  have hne : Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 ≠
      Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 := by decide
  simp [hne] at hcoeff

end Equiv.Perm
