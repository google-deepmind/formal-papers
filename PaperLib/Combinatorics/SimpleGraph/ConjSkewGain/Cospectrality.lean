/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.ConjSkewGain.Sachs
public import PaperLib.Combinatorics.SkewSpectrum.MatchingSachs
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Hermitian Cospectrality, Balance Rigidity, and Acyclicity

This module develops the spectral cospectrality and rigidity theory of finite conjugate skew gain
graphs `(G, φ)`:

1. **Walk-power expansion**: the `(u, v)`-entry of `H(G, φ) ^ m` equals the sum of walk gains
   `walkGain φ p` over all length-`m` walks from `u` to `v`, and `tr(H(G, φ) ^ m)` sums closed-walk
   gains over all vertices.
2. **Switching cospectrality**: switching-equivalent gains yield unitarily conjugate Hermitian
   adjacency matrices `H(G, ψ) = Uᴴ * H(G, φ) * U` and hence identical characteristic polynomials.
3. **Spectral characterization of balance**: `H(G, φ)` and `H(G, |φ|)` are cospectral if and only
   if `φ` is balanced, proved via Newton's trace-power identities and closed-walk gain domination.
4. **Forest characterization via pairwise cospectrality**: for any positive edge-weight function
   `w`, all conjugate skew gains of edge modulus `w` are pairwise cospectral if and only if `G` is
   acyclic, in which case `a_k(G, φ)` vanishes for odd `k` and equals
   `(-1) ^ (k / 2) ∑_{M ∈ kMatchings k} ∏_{e ∈ M} w(e)^2` for even `k`.
5. **Spectral-radius rigidity on connected graphs**: on a connected graph `G`,
   `ρ(H(G, φ)) ≤ ρ(H(G, |φ|))`, with equality if and only if `φ` or `-φ` is balanced, proved via
   Perron–Frobenius irreducibility of `G.absAdjMatrix φ`, subinvariance, and phase alignment.
6. **Concrete witnesses on `K₃` and `K₂`**: verification of all four parts on
   `SimpleGraph.witnessBalancedFinThree`, `SimpleGraph.witnessUnbalancedFinThree`, and
   `SimpleGraph.witnessGainFinTwo`.

## Main declarations

* `SimpleGraph.hermitianAdjMatrix_pow_apply`, `SimpleGraph.trace_hermitianAdjMatrix_pow`:
  walk-power and closed-walk trace formulas for powers of `H(G, φ)`.
* `SimpleGraph.IsConjSkewSwitchingEquiv.hermitianAdjMatrix_unitary_conj`,
  `SimpleGraph.IsConjSkewSwitchingEquiv.charpoly_hermitianAdjMatrix_eq`:
  unitary similarity and cospectrality under switching equivalence.
* `SimpleGraph.IsConjSkewGain.charpoly_hermitianAdjMatrix_eq_abs_iff`:
  cospectrality with `H(G, conjSkewAbs φ)` characterizes balance.
* `SimpleGraph.IsAcyclic.skewCharpolyCoeff_hermitianAdjMatrix_of_odd`,
  `SimpleGraph.IsAcyclic.skewCharpolyCoeff_hermitianAdjMatrix_of_even`,
  `SimpleGraph.isAcyclic_iff_forall_charpoly_hermitianAdjMatrix_eq`:
  vanishing of odd coefficients, matching-polynomial formula on forests, and pairwise cospectrality
  characterization of acyclicity.
* `SimpleGraph.absAdjMatrix`, `SimpleGraph.absAdjMatrix_def`,
  `SimpleGraph.absAdjMatrix_apply_of_adj`, `SimpleGraph.absAdjMatrix_apply_of_not_adj`,
  `SimpleGraph.absAdjMatrix_nonneg`, `SimpleGraph.absAdjMatrix_apply_eq_norm`,
  `SimpleGraph.map_absAdjMatrix`, `SimpleGraph.IsConjSkewGain.neg`,
  `SimpleGraph.IsConjSkewGain.isIrreducible_absAdjMatrix`,
  `SimpleGraph.IsConjSkewGain.spectralRadius_hermitianAdjMatrix_le_abs`,
  `SimpleGraph.IsConjSkewGain.spectralRadius_hermitianAdjMatrix_eq_abs_iff`:
  real modulus matrix, irreducibility on connected nontrivial graphs, spectral-radius domination,
  and rigidity characterization `IsConjSkewBalanced φ ∨ IsConjSkewBalanced (-φ)`.

## References

* Shahul Hameed K, Ramakrishnan K O, Biju K, *Distance Matrices for Conjugate Skew Gain Graphs*,
  arXiv:2307.05718 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Matrix Polynomial
open scoped ComplexOrder Finset

namespace SimpleGraph

private lemma complex_eq_norm_of_re_eq_norm {z : ℂ} (h : z.re = ‖z‖) : z = (‖z‖ : ℂ) := by
  have hz : 0 ≤ z := Complex.re_eq_norm.mp h
  exact Complex.ext (by simp [h]) (by simp [(Complex.nonneg_iff.mp hz).2])

/-! ### Walk-Power Expansion -/

section WalkPower

variable {V : Type*}

/-- Entry `(u, v)` of the `m`-th power of `G.hermitianAdjMatrix φ` equals the sum of walk gains
`walkGain φ p` over all length-`m` walks `p` from `u` to `v`. -/
theorem hermitianAdjMatrix_pow_apply [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [G.LocallyFinite] (φ : G.Dart → ℂ) (m : ℕ) (u v : V) :
    ((G.hermitianAdjMatrix φ) ^ m) u v = ∑ p ∈ G.finsetWalkLength m u v, walkGain φ p := by
  classical
  induction m generalizing u with
  | zero =>
    rw [pow_zero]
    rcases eq_or_ne u v with rfl | huv
    · simp [finsetWalkLength]
    · simp [finsetWalkLength, huv, Matrix.one_apply_ne huv]
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp only [finsetWalkLength]
    rw [Finset.sum_biUnion]
    · have hmap : ∀ x : G.neighborSet u,
          ∑ p ∈ (G.finsetWalkLength m x.val v).map
              ⟨fun p ↦ Walk.cons x.property p, fun _ _ h ↦ (Walk.cons.inj h).2 |> eq_of_heq⟩,
              walkGain φ p =
            ∑ p ∈ G.finsetWalkLength m x.val v, φ ⟨(u, x.val), x.property⟩ * walkGain φ p :=
        fun x ↦ by
          rw [Finset.sum_map]
          rfl
      rw [Finset.sum_congr rfl fun x _ ↦ hmap x]
      have hsub :
          (∑ x : G.neighborSet u,
              ∑ p ∈ G.finsetWalkLength m x.val v, φ ⟨(u, x.val), x.property⟩ * walkGain φ p) =
            ∑ w ∈ Finset.univ.filter (fun w ↦ G.Adj u w),
              G.hermitianAdjMatrix φ u w * ((G.hermitianAdjMatrix φ) ^ m) w v := by
        refine Finset.sum_nbij (fun x : G.neighborSet u ↦ x.val)
          (fun x _ ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩))
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun w hw ↦ ⟨⟨w, (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2⟩,
            Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩)
          (fun x _ ↦ ?_)
        rw [G.hermitianAdjMatrix_apply_of_adj φ x.property, ih x.val, Finset.mul_sum]
      rw [hsub]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun w _ hnot ↦ ?_
      have hn : ¬ G.Adj u w := by simpa [Finset.mem_filter] using hnot
      rw [G.hermitianAdjMatrix_apply_of_not_adj φ hn, zero_mul]
    · rintro ⟨x, hx⟩ _ ⟨y, hy⟩ _ hxy
      refine Finset.disjoint_left.mpr fun p hpx hpy ↦ ?_
      obtain ⟨px, _, rfl⟩ := Finset.mem_map.mp hpx
      obtain ⟨py, _, hpeq⟩ := Finset.mem_map.mp hpy
      cases hpeq
      exact hxy rfl

/-- The trace of the `m`-th power of `G.hermitianAdjMatrix φ` equals the sum of closed-walk gains
`walkGain φ p` over all base vertices `u` and length-`m` closed walks `p` at `u`. -/
theorem trace_hermitianAdjMatrix_pow [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [G.LocallyFinite] (φ : G.Dart → ℂ) (m : ℕ) :
    ((G.hermitianAdjMatrix φ) ^ m).trace =
      ∑ u : V, ∑ p ∈ G.finsetWalkLength m u u, walkGain φ p := by
  simp only [Matrix.trace, Matrix.diag]
  exact Finset.sum_congr rfl fun u _ ↦ G.hermitianAdjMatrix_pow_apply φ m u u

end WalkPower

/-! ### Part (1): Switching Cospectrality -/

section SwitchingCospectrality

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Switching-equivalent dart functions have unitarily conjugate Hermitian adjacency matrices:
`H(G, ψ) = Uᴴ * H(G, φ) * U` for a unitary matrix `U : Matrix.unitaryGroup V ℂ`. -/
theorem IsConjSkewSwitchingEquiv.hermitianAdjMatrix_unitary_conj
    {G : SimpleGraph V} {φ ψ : G.Dart → ℂ} (h : G.IsConjSkewSwitchingEquiv φ ψ) :
    ∃ U : Matrix.unitaryGroup V ℂ,
      G.hermitianAdjMatrix ψ =
        (U : Matrix V V ℂ)ᴴ * G.hermitianAdjMatrix φ * (U : Matrix V V ℂ) := by
  obtain ⟨ζ, rfl⟩ := isConjSkewSwitchingEquiv_iff.mp h
  let D : Matrix V V ℂ := diagonal fun v ↦ (ζ v : ℂ)
  have hD : D ∈ Matrix.unitaryGroup V ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    exact diagonal_circle_mul_conjTranspose ζ
  exact ⟨⟨D, hD⟩, G.hermitianAdjMatrix_conjSkewSwitch φ ζ⟩

/-- Switching-equivalent dart functions have equal characteristic polynomials. -/
theorem IsConjSkewSwitchingEquiv.charpoly_hermitianAdjMatrix_eq
    {G : SimpleGraph V} {φ ψ : G.Dart → ℂ} (h : G.IsConjSkewSwitchingEquiv φ ψ) :
    (G.hermitianAdjMatrix φ).charpoly = (G.hermitianAdjMatrix ψ).charpoly := by
  obtain ⟨ζ, rfl⟩ := isConjSkewSwitchingEquiv_iff.mp h
  exact (G.charpoly_hermitianAdjMatrix_conjSkewSwitch φ ζ).symm

end SwitchingCospectrality

/-! ### Part (2): Spectral Characterization of Balance -/

section BalanceCospectrality

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A conjugate skew gain `φ` is balanced if and only if `H(G, φ)` and `H(G, conjSkewAbs φ)`
have the same characteristic polynomial. -/
theorem IsConjSkewGain.charpoly_hermitianAdjMatrix_eq_abs_iff
    {G : SimpleGraph V} {φ : G.Dart → ℂ} (hφ : G.IsConjSkewGain φ) :
    (G.hermitianAdjMatrix φ).charpoly =
        (G.hermitianAdjMatrix (SimpleGraph.conjSkewAbs φ)).charpoly ↔
      G.IsConjSkewBalanced φ := by
  refine ⟨fun hchar ↦ ?_, fun hbal ↦ ?_⟩
  · classical
    have htr := (Matrix.charpoly_eq_iff_trace_pow_eq (R := ℂ) rfl).mp hchar
    rw [isConjSkewBalanced_iff]
    intro u c hc
    have hpos : 0 < c.length := Walk.not_nil_iff_lt_length.mp hc.not_nil
    have htr_m := htr c.length hpos
    rw [G.trace_hermitianAdjMatrix_pow φ c.length,
      G.trace_hermitianAdjMatrix_pow (SimpleGraph.conjSkewAbs φ) c.length] at htr_m
    have hre := congrArg Complex.re htr_m
    simp only [Complex.re_sum] at hre
    have hle_walk : ∀ (x : V) (p : G.Walk x x),
        (walkGain φ p).re ≤ (walkGain (SimpleGraph.conjSkewAbs φ) p).re := fun x p ↦ by
      rw [hφ.walkGain_conjSkewAbs p, Complex.ofReal_re]
      exact Complex.re_le_norm (walkGain φ p)
    have hle_vert : ∀ x ∈ (Finset.univ : Finset V),
        ∑ p ∈ G.finsetWalkLength c.length x x, (walkGain φ p).re ≤
          ∑ p ∈ G.finsetWalkLength c.length x x,
            (walkGain (SimpleGraph.conjSkewAbs φ) p).re :=
      fun x _ ↦ Finset.sum_le_sum fun p _ ↦ hle_walk x p
    have hu_sum :
        ∑ p ∈ G.finsetWalkLength c.length u u, (walkGain φ p).re =
          ∑ p ∈ G.finsetWalkLength c.length u u,
            (walkGain (SimpleGraph.conjSkewAbs φ) p).re :=
      (Finset.sum_eq_sum_iff_of_le hle_vert).mp hre u (Finset.mem_univ u)
    have hc_mem : c ∈ G.finsetWalkLength c.length u u := mem_finsetWalkLength_iff.mpr rfl
    have hc_re : (walkGain φ c).re = (walkGain (SimpleGraph.conjSkewAbs φ) c).re :=
      (Finset.sum_eq_sum_iff_of_le fun p _ ↦ hle_walk u p).mp hu_sum c hc_mem
    rw [hφ.walkGain_conjSkewAbs c, Complex.ofReal_re] at hc_re
    exact complex_eq_norm_of_re_eq_norm hc_re
  · exact (hφ.isConjSkewBalanced_iff_isConjSkewSwitchingEquiv_abs.mp
      hbal).charpoly_hermitianAdjMatrix_eq

end BalanceCospectrality

/-! ### Part (3): Acyclicity and Matching Coefficient Formula -/

section Acyclicity

private theorem isConjSkewDicycle_exists_isCycle {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {c : Equiv.Perm V} (hc : G.IsConjSkewDicycle c) :
    ∃ (u : V) (w : G.Walk u u), w.IsCycle := by
  have h3 : 3 ≤ #c.supportFinset := hc.three_le_card_support
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < #c.supportFinset)
  let m : ℕ := #c.supportFinset - 3
  have hm : m + 3 = #c.supportFinset := by omega
  have hord : orderOf c = m + 3 := hc.isCycle.orderOf.trans hm.symm
  have hpow : c ^ (m + 3) = 1 := hord ▸ pow_orderOf_eq_one c
  let f : Fin (m + 3) → V := fun i ↦ (c ^ i.val) u
  have hf_inj : Function.Injective f := by
    intro i j hij
    wlog hle : i.val ≤ j.val generalizing i j
    · exact (this hij.symm (le_of_not_ge hle)).symm
    have hpow_eq : c ^ (i.val + (j.val - i.val)) = c ^ j.val := by rw [Nat.add_sub_of_le hle]
    have hdiff : (c ^ (j.val - i.val)) u = u := (c ^ i.val).injective <| by
      have hij' : (c ^ j.val) u = (c ^ i.val) u := hij.symm
      rw [← hpow_eq, pow_add, Equiv.Perm.mul_apply] at hij'
      exact hij'
    have hdvd : orderOf c ∣ j.val - i.val := orderOf_dvd_of_pow_eq_one
      ((hc.isCycle.pow_eq_one_iff' (Equiv.Perm.mem_supportFinset_iff.mp hu)).mpr hdiff)
    have hzero : j.val - i.val = 0 := Nat.eq_zero_of_dvd_of_lt (hord ▸ hdvd) (by omega)
    exact Fin.ext (by omega)
  have hf_succ : ∀ i : Fin (m + 3), G.Adj (f i) (f (i + 1)) := fun i ↦ by
    have hmem : f i ∈ c.supportFinset := Equiv.Perm.pow_apply_mem_supportFinset.mpr hu
    have hadj := hc.adj_apply hmem
    have hnext : f (i + 1) = c (f i) := by
      dsimp [f]
      have hval : (i + 1 : Fin (m + 3)).val = (i.val + 1) % (m + 3) := by
        rw [Fin.val_add, Fin.val_one]
      rw [hval]
      by_cases hlt : i.val + 1 < m + 3
      · rw [Nat.mod_eq_of_lt hlt, pow_succ', Equiv.Perm.coe_mul, Function.comp_apply]
      · have hi : i.val + 1 = m + 3 := by omega
        rw [hi, Nat.mod_self, pow_zero, Equiv.Perm.coe_one, id_eq]
        conv_rhs =>
          rw [← Function.comp_apply (f := c), ← Equiv.Perm.coe_mul, ← pow_succ', hi, hpow,
            Equiv.Perm.coe_one, id_eq]
    rwa [hnext]
  let g : cycleGraph (m + 3) →g G :=
    ⟨f, fun {i j} hij ↦ by
      rcases cycleGraph_adj.mp hij with h | h
      · rw [sub_eq_iff_eq_add] at h
        rw [h, add_comm]
        exact (hf_succ j).symm
      · rw [sub_eq_iff_eq_add] at h
        rw [h, add_comm]
        exact hf_succ i⟩
  exact ⟨g 0, (cycleGraph.cycle m).map g, cycleGraph.isCycle_cycle.map hf_inj⟩

private theorem acyclic_conjSkewElemSubgraphs_cycles_empty {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) {k : ℕ} {U : ConjSkewElemSubgraph V}
    (hU : U ∈ G.conjSkewElemSubgraphs k) : U.cycles = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro C hC
  obtain ⟨c, hc, _⟩ :=
    (isConjSkewElemSubgraph_iff.mp (mem_conjSkewElemSubgraphs_iff.mp hU)).2.1 C hC
  obtain ⟨_, w, hw⟩ := isConjSkewDicycle_exists_isCycle hc
  exact hG w hw

/-- On a finite acyclic graph `G`, every odd-indexed coefficient `a_k(G, φ)` of
`det(X I - H(G, φ))` vanishes. -/
theorem IsAcyclic.skewCharpolyCoeff_hermitianAdjMatrix_of_odd
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    {φ : G.Dart → ℂ} (hφ : G.IsConjSkewGain φ) {k : ℕ} (hk : Odd k) :
    (G.hermitianAdjMatrix φ).skewCharpolyCoeff k = 0 := by
  rw [hφ.skewCharpolyCoeff_hermitianAdjMatrix k]
  refine Finset.sum_eq_zero fun U hU ↦ False.elim ?_
  have hU' := isConjSkewElemSubgraph_iff.mp (mem_conjSkewElemSubgraphs_iff.mp hU)
  have hcyc := acyclic_conjSkewElemSubgraphs_cycles_empty hG hU
  have hM : G.IsKMatching k U.edges :=
    isKMatching_iff.mpr ⟨hU'.1, hU'.2.2.1, by simpa [hcyc] using hU'.2.2.2.2.2⟩
  exact Nat.not_even_iff_odd.mpr hk hM.even

/-- On a finite acyclic graph `G`, for every conjugate skew gain `φ` of edge modulus `w` and every
even `k`, the coefficient `a_k(G, φ)` of `X ^ (|V| - k)` in `det(X I - H(G, φ))` equals
`(-1) ^ (k / 2) * ∑ M ∈ G.kMatchings k, ∏ e ∈ M, (w e : ℂ) ^ 2`. -/
theorem IsAcyclic.skewCharpolyCoeff_hermitianAdjMatrix_of_even
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    {φ : G.Dart → ℂ} (hφ : G.IsConjSkewGain φ) {w : Sym2 V → ℝ}
    (hw : ∀ d : G.Dart, ‖φ d‖ = w d.edge) {k : ℕ} (hk : Even k) :
    (G.hermitianAdjMatrix φ).skewCharpolyCoeff k =
      (-1 : ℂ) ^ (k / 2) * ∑ M ∈ G.kMatchings k, ∏ e ∈ M, (w e : ℂ) ^ 2 := by
  obtain ⟨m, rfl⟩ := hk
  have hhalf : (m + m) / 2 = m := by omega
  rw [hhalf, hφ.skewCharpolyCoeff_hermitianAdjMatrix (m + m), Finset.mul_sum]
  refine Finset.sum_nbij (fun U : ConjSkewElemSubgraph V ↦ U.edges)
    (fun U hU ↦ ?_) (fun U₁ h₁ U₂ h₂ hEq ↦ ?_) (fun M hM ↦ ?_) (fun U hU ↦ ?_)
  · have hU' := isConjSkewElemSubgraph_iff.mp (mem_conjSkewElemSubgraphs_iff.mp hU)
    have hcyc := acyclic_conjSkewElemSubgraphs_cycles_empty hG hU
    exact mem_kMatchings_iff.mpr
      ⟨hU'.1, hU'.2.2.1, by simpa [hcyc] using hU'.2.2.2.2.2⟩
  · exact ConjSkewElemSubgraph.ext hEq
      ((acyclic_conjSkewElemSubgraphs_cycles_empty hG h₁).trans
        (acyclic_conjSkewElemSubgraphs_cycles_empty hG h₂).symm)
  · have hM' := isKMatching_iff.mp (mem_kMatchings_iff.mp (Finset.mem_coe.mp hM))
    refine ⟨⟨M, ∅⟩, Finset.mem_coe.mpr (mem_conjSkewElemSubgraphs_iff.mpr
      (isConjSkewElemSubgraph_iff.mpr ⟨hM'.1, fun _ h ↦ (Finset.notMem_empty _ h).elim, hM'.2.1,
       fun _ h ↦ (Finset.notMem_empty _ h).elim,
       fun _ _ _ h ↦ (Finset.notMem_empty _ h).elim, by simpa using hM'.2.2⟩)), rfl⟩
  · have hU' := isConjSkewElemSubgraph_iff.mp (mem_conjSkewElemSubgraphs_iff.mp hU)
    have hcyc := acyclic_conjSkewElemSubgraphs_cycles_empty hG hU
    have hcnt : U.cycleCount = 0 := by
      rw [ConjSkewElemSubgraph.cycleCount_def, hcyc, Finset.card_empty]
    have hM : G.IsKMatching (m + m) U.edges :=
      isKMatching_iff.mpr ⟨hU'.1, hU'.2.2.1, by simpa [hcyc] using hU'.2.2.2.2.2⟩
    have hcard : #U.edges = m := by linarith [hM.two_mul_card_eq]
    rw [hcyc, hcnt, add_zero, hcard, pow_zero, mul_one, Finset.prod_empty, mul_one]
    congr 1
    refine Finset.prod_congr rfl fun e he ↦ ?_
    have he_edge : e ∈ G.edgeSet := hU'.1 e he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := he_edge
      rw [hφ.edgeGainNormSq_mk hadj, hw ⟨(u, v), hadj⟩]
      push_cast
      rfl

/-- Given any positive edge-weight function `w` on `G`, all conjugate skew gains on `G` with dart
modulus `w` are pairwise cospectral if and only if `G` is acyclic. -/
theorem isAcyclic_iff_forall_charpoly_hermitianAdjMatrix_eq
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet, 0 < w e) :
    G.IsAcyclic ↔
      ∀ (φ ψ : G.Dart → ℂ), G.IsConjSkewGain φ → G.IsConjSkewGain ψ →
        (∀ d : G.Dart, ‖φ d‖ = w d.edge) →
        (∀ d : G.Dart, ‖ψ d‖ = w d.edge) →
        (G.hermitianAdjMatrix φ).charpoly = (G.hermitianAdjMatrix ψ).charpoly := by
  refine ⟨fun hG φ ψ hφ hψ hwφ hwψ ↦ ?_, fun hall ↦ ?_⟩
  · rw [Matrix.charpoly_eq_iff_skewCharpolyCoeff_eq]
    intro k
    rcases Nat.even_or_odd k with hk | hk
    · rw [hG.skewCharpolyCoeff_hermitianAdjMatrix_of_even hφ hwφ hk,
        hG.skewCharpolyCoeff_hermitianAdjMatrix_of_even hψ hwψ hk]
    · rw [hG.skewCharpolyCoeff_hermitianAdjMatrix_of_odd hφ hk,
        hG.skewCharpolyCoeff_hermitianAdjMatrix_of_odd hψ hk]
  · by_contra hnot
    obtain ⟨u, c, hc⟩ := not_isAcyclic_iff_exists_isCycle.mp hnot
    cases c with
    | nil => exact hc.ne_nil rfl
    | @cons _ v _ hadj q =>
      let e₀ : Sym2 V := s(u, v)
      let φ₀ : G.Dart → ℂ := fun d ↦ (w d.edge : ℂ)
      let φ : G.Dart → ℂ := fun d ↦ if d.edge = e₀ then -(w d.edge : ℂ) else (w d.edge : ℂ)
      have hw_pos : ∀ d : G.Dart, 0 < w d.edge := fun d ↦ hw d.edge (G.mem_edgeSet.mpr d.adj)
      have hφ₀ : G.IsConjSkewGain φ₀ := isConjSkewGain_iff.mpr
        ⟨fun d ↦ Complex.ofReal_ne_zero.mpr (hw_pos d).ne',
         fun d ↦ by simp [φ₀, Dart.edge_symm]⟩
      have hφ : G.IsConjSkewGain φ := isConjSkewGain_iff.mpr
        ⟨fun d ↦ by
          dsimp only [φ]
          split_ifs
          · exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (hw_pos d).ne')
          · exact Complex.ofReal_ne_zero.mpr (hw_pos d).ne',
         fun d ↦ by
          dsimp only [φ]
          rw [Dart.edge_symm]
          split_ifs <;> simp⟩
      have hwφ₀ : ∀ d : G.Dart, ‖φ₀ d‖ = w d.edge := fun d ↦ by
        simp [φ₀, abs_of_pos (hw_pos d)]
      have hwφ : ∀ d : G.Dart, ‖φ d‖ = w d.edge := fun d ↦ by
        dsimp only [φ]
        split_ifs <;> simp [abs_of_pos (hw_pos d)]
      have hchar := hall φ φ₀ hφ hφ₀ hwφ hwφ₀
      have habs_eq : conjSkewAbs φ = φ₀ := by
        ext d
        rw [conjSkewAbs_apply, hwφ d]
      rw [← habs_eq] at hchar
      have hbal := hφ.charpoly_hermitianAdjMatrix_eq_abs_iff.mp hchar
      have hcyc_gain := isConjSkewBalanced_iff.mp hbal u (Walk.cons hadj q) hc
      have hq_edges : e₀ ∉ q.edges := ((Walk.isTrail_cons hadj q).mp hc.isTrail).2
      have hq_gain : walkGain φ q = ((q.darts.map fun d ↦ w d.edge).prod : ℂ) := by
        rw [walkGain_def]
        have hmap : q.darts.map φ = q.darts.map fun d ↦ (w d.edge : ℂ) := by
          refine List.map_congr_left fun d hd ↦ ?_
          have hmem : d.edge ∈ q.edges := Walk.edge_mem_edges_of_mem_darts hd
          have hne : d.edge ≠ e₀ := fun hEq ↦ hq_edges (hEq ▸ hmem)
          simp [φ, hne]
        have hcomp :
            q.darts.map (fun d ↦ (w d.edge : ℂ)) =
              (q.darts.map fun d ↦ w d.edge).map Complex.ofRealHom := by
          rw [List.map_map]
          rfl
        rw [hmap, hcomp, ← map_list_prod Complex.ofRealHom]
        rfl
      have h0_gain : φ ⟨(u, v), hadj⟩ = -(w e₀ : ℂ) := by
        dsimp only [φ]
        have hed : (⟨(u, v), hadj⟩ : G.Dart).edge = e₀ := rfl
        rw [hed]
        simp only [↓reduceIte]
      let R : ℝ := w e₀ * (q.darts.map fun d ↦ w d.edge).prod
      have hR_pos : 0 < R := mul_pos (hw_pos ⟨(u, v), hadj⟩) (List.prod_pos fun r hr ↦ by
        obtain ⟨d, _, rfl⟩ := List.mem_map.mp hr
        exact hw_pos d)
      have hgain_eq : walkGain φ (Walk.cons hadj q) = -(R : ℂ) := by
        rw [walkGain_cons, h0_gain, hq_gain]
        push_cast [R]
        ring
      rw [hgain_eq, norm_neg, Complex.norm_real, Real.norm_of_nonneg hR_pos.le] at hcyc_gain
      have hre := congrArg Complex.re hcyc_gain
      simp only [Complex.neg_re, Complex.ofReal_re] at hre
      linarith

end Acyclicity

/-! ### Part (4): Spectral-Radius Rigidity on Connected Graphs -/

section SpectralRadiusRigidity

variable {V : Type*}

/-- The real entrywise modulus adjacency matrix `|H(G, φ)| : Matrix V V ℝ` of a dart function
`φ : G.Dart → ℂ`, assigning `‖φ ⟨(u, v), h⟩‖` on adjacent pairs and `0` otherwise. -/
noncomputable def absAdjMatrix (G : SimpleGraph V) (φ : G.Dart → ℂ) : Matrix V V ℝ := by
  classical
  exact Matrix.of fun u v ↦ if h : G.Adj u v then ‖φ ⟨(u, v), h⟩‖ else 0

/-- Definitional unfolding of `SimpleGraph.absAdjMatrix`. -/
theorem absAdjMatrix_def (G : SimpleGraph V) (φ : G.Dart → ℂ) :
    G.absAdjMatrix φ =
      @Matrix.of V V ℝ (fun u v ↦ @dite ℝ (G.Adj u v) (Classical.propDecidable _)
        (fun h ↦ ‖φ ⟨(u, v), h⟩‖) (fun _ ↦ 0)) :=
  rfl

/-- Evaluation of `SimpleGraph.absAdjMatrix` on an adjacent pair of vertices. -/
@[simp]
theorem absAdjMatrix_apply_of_adj (G : SimpleGraph V) (φ : G.Dart → ℂ)
    {u v : V} (h : G.Adj u v) :
    G.absAdjMatrix φ u v = ‖φ ⟨(u, v), h⟩‖ := by
  classical
  simp [absAdjMatrix, h]

/-- Evaluation of `SimpleGraph.absAdjMatrix` on a non-adjacent pair of vertices. -/
@[simp]
theorem absAdjMatrix_apply_of_not_adj (G : SimpleGraph V) (φ : G.Dart → ℂ)
    {u v : V} (h : ¬ G.Adj u v) :
    G.absAdjMatrix φ u v = 0 := by
  classical
  simp [absAdjMatrix, h]

/-- Every entry of `G.absAdjMatrix φ` is nonnegative. -/
theorem absAdjMatrix_nonneg (G : SimpleGraph V) (φ : G.Dart → ℂ) (u v : V) :
    0 ≤ G.absAdjMatrix φ u v := by
  by_cases h : G.Adj u v
  · simp [h]
  · simp [h]

/-- Entrywise, `G.absAdjMatrix φ u v` equals `‖G.hermitianAdjMatrix φ u v‖`. -/
theorem absAdjMatrix_apply_eq_norm (G : SimpleGraph V) (φ : G.Dart → ℂ) (u v : V) :
    G.absAdjMatrix φ u v = ‖G.hermitianAdjMatrix φ u v‖ := by
  by_cases h : G.Adj u v
  · simp [h]
  · simp [h]

/-- Mapping `G.absAdjMatrix φ` into `ℂ` yields `G.hermitianAdjMatrix (conjSkewAbs φ)`. -/
@[simp]
theorem map_absAdjMatrix (G : SimpleGraph V) (φ : G.Dart → ℂ) :
    ((G.absAdjMatrix φ).map (↑) : Matrix V V ℂ) = G.hermitianAdjMatrix (conjSkewAbs φ) := by
  ext u v
  by_cases h : G.Adj u v
  · simp [h]
  · simp [h]

/-- Negating a conjugate skew gain preserves the conjugate skew gain property. -/
theorem IsConjSkewGain.neg {G : SimpleGraph V} {φ : G.Dart → ℂ} (hφ : G.IsConjSkewGain φ) :
    G.IsConjSkewGain (-φ) :=
  isConjSkewGain_iff.mpr
    ⟨fun d ↦ neg_ne_zero.mpr (hφ.ne_zero d),
     fun d ↦ by simp [hφ.map_symm d]⟩

private theorem absAdjMatrix_neg (G : SimpleGraph V) (φ : G.Dart → ℂ) :
    G.absAdjMatrix (-φ) = G.absAdjMatrix φ := by
  ext u v
  by_cases h : G.Adj u v
  · simp [h]
  · simp [h]

private theorem hermitianAdjMatrix_neg (G : SimpleGraph V) (φ : G.Dart → ℂ) :
    G.hermitianAdjMatrix (-φ) = -G.hermitianAdjMatrix φ := by
  ext u v
  by_cases h : G.Adj u v
  · simp [h]
  · simp [h]

private theorem conjSkewAbs_neg (G : SimpleGraph V) (φ : G.Dart → ℂ) :
    conjSkewAbs (-φ) = conjSkewAbs φ := by
  ext d
  simp

private noncomputable def walkToAbsQuiverPath {G : SimpleGraph V} {φ : G.Dart → ℂ}
    (hφ : G.IsConjSkewGain φ) :
    ∀ {u v : V}, G.Walk u v → @Quiver.Path V (G.absAdjMatrix φ).toQuiver u v
  | _, _, .nil => @Quiver.Path.nil V (G.absAdjMatrix φ).toQuiver _
  | _, _, .cons hadj w =>
    let _ : Quiver V := (G.absAdjMatrix φ).toQuiver
    have hpos : (0 : ℝ) < (G.absAdjMatrix φ) _ _ := by
      rw [G.absAdjMatrix_apply_of_adj φ hadj]
      exact hφ.norm_pos _
    (Quiver.Hom.toPath (PLift.up hpos)).comp (walkToAbsQuiverPath hφ w)

private lemma walkToAbsQuiverPath_length {G : SimpleGraph V} {φ : G.Dart → ℂ}
    (hφ : G.IsConjSkewGain φ) :
    ∀ {u v : V} (w : G.Walk u v),
      @Quiver.Path.length V (G.absAdjMatrix φ).toQuiver _ _ (walkToAbsQuiverPath hφ w) = w.length
  | _, _, .nil => rfl
  | _, _, .cons _ w => by
    let _ : Quiver V := (G.absAdjMatrix φ).toQuiver
    dsimp only [walkToAbsQuiverPath]
    rw [@Quiver.Path.length_comp V (G.absAdjMatrix φ).toQuiver,
      @Quiver.Path.length_toPath V (G.absAdjMatrix φ).toQuiver,
      walkToAbsQuiverPath_length hφ w, Walk.length_cons, Nat.add_comm]

/-- For a conjugate skew gain `φ` on a connected simple graph over a nontrivial vertex type,
the real modulus matrix `G.absAdjMatrix φ` is irreducible. -/
theorem IsConjSkewGain.isIrreducible_absAdjMatrix {G : SimpleGraph V} {φ : G.Dart → ℂ}
    (hφ : G.IsConjSkewGain φ) (hconn : G.Connected) [Nontrivial V] :
    (G.absAdjMatrix φ).IsIrreducible := by
  refine ⟨fun i j ↦ G.absAdjMatrix_nonneg φ i j, fun i j ↦ ?_⟩
  obtain ⟨k, hki⟩ := exists_ne i
  obtain ⟨w₁⟩ := hconn i k
  obtain ⟨w₂⟩ := hconn k j
  have hw₁_pos : 0 < w₁.length := by
    rw [Nat.pos_iff_ne_zero]
    intro hlen
    exact hki.symm (Walk.eq_of_length_eq_zero hlen)
  let w : G.Walk i j := w₁.append w₂
  refine ⟨walkToAbsQuiverPath hφ w, ?_⟩
  rw [walkToAbsQuiverPath_length hφ w, Walk.length_append]
  exact lt_of_lt_of_le hw₁_pos (Nat.le_add_right _ _)

private theorem hermitianAdjMatrix_eq_zero_of_subsingleton [Subsingleton V]
    (G : SimpleGraph V) (φ : G.Dart → ℂ) :
    G.hermitianAdjMatrix φ = 0 := by
  ext u v
  rw [Subsingleton.elim u v, G.diag_hermitianAdjMatrix φ v, Matrix.zero_apply]

private theorem norm_smul_le_absAdjMatrix_mulVec_norm [Fintype V]
    (G : SimpleGraph V) (φ : G.Dart → ℂ) {μ : ℂ} {z : V → ℂ}
    (hHz : G.hermitianAdjMatrix φ *ᵥ z = μ • z) :
    ‖μ‖ • (fun i ↦ ‖z i‖) ≤ G.absAdjMatrix φ *ᵥ fun i ↦ ‖z i‖ := fun i ↦ by
  calc
    ‖μ‖ * ‖z i‖ = ‖(μ • z) i‖ := by simp
    _ = ‖(G.hermitianAdjMatrix φ *ᵥ z) i‖ := by rw [hHz]
    _ = ‖∑ j : V, G.hermitianAdjMatrix φ i j * z j‖ := rfl
    _ ≤ ∑ j : V, ‖G.hermitianAdjMatrix φ i j * z j‖ := norm_sum_le _ _
    _ = (G.absAdjMatrix φ *ᵥ fun j ↦ ‖z j‖) i := by
      simp [Matrix.mulVec, dotProduct, G.absAdjMatrix_apply_eq_norm φ]

private theorem spectralRadius_neg_eq [Fintype V] (A : Matrix V V ℂ) :
    spectralRadius ℂ (-A) = spectralRadius ℂ A := by
  classical
  have hspec (μ : ℂ) : μ ∈ spectrum ℂ (-A) ↔ -μ ∈ spectrum ℂ A := by
    simp only [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul, Matrix.neg_mulVec, neg_smul,
      neg_eq_iff_eq_neg]
  simp only [spectralRadius_eq_of_unital]
  refine le_antisymm (iSup₂_le fun μ hμ ↦ ?_) (iSup₂_le fun μ hμ ↦ ?_)
  · exact (le_iSup₂_of_le (-μ) ((hspec μ).mp hμ) le_rfl).trans_eq' (by simp)
  · refine (le_iSup₂_of_le (-μ) ?_ le_rfl).trans_eq' (by simp)
    exact (hspec (-μ)).mpr (by simpa only [neg_neg] using hμ)

private theorem isConjSkewBalanced_of_eigenvector_pos_spectralRadius
    [Fintype V] {G : SimpleGraph V} {ψ : G.Dart → ℂ}
    (hψ : G.IsConjSkewGain ψ) (hA : (G.absAdjMatrix ψ).IsIrreducible)
    {r : ℝ} {v : V → ℝ} (hv : ∀ i, 0 < v i) (hAv : G.absAdjMatrix ψ *ᵥ v = r • v)
    {z : V → ℂ} (hz : z ≠ 0) (hHz : G.hermitianAdjMatrix ψ *ᵥ z = (r : ℂ) • z) :
    G.IsConjSkewBalanced ψ := by
  obtain ⟨i₀, _⟩ := Function.ne_iff.mp hz
  have : Nonempty V := ⟨i₀⟩
  let A := G.absAdjMatrix ψ
  let H := G.hermitianAdjMatrix ψ
  let y : V → ℝ := fun i ↦ ‖z i‖
  have hy_nonneg : 0 ≤ y := fun _ ↦ norm_nonneg _
  have hy_ne : y ≠ 0 := fun h ↦ hz (funext fun i ↦ norm_eq_zero.mp (congrFun h i))
  have hle_ray : r • y ≤ A *ᵥ y := by
    have hnorm_le := norm_smul_le_absAdjMatrix_mulVec_norm G ψ hHz
    have hr_nonneg : 0 ≤ r := by
      have h0 : 0 ≤ (A *ᵥ v) i₀ :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (G.absAdjMatrix_nonneg ψ i₀ j) (hv j).le
      rw [hAv, Pi.smul_apply, smul_eq_mul] at h0
      exact nonneg_of_mul_nonneg_left h0 (hv i₀)
    simpa [y, Complex.norm_real, Real.norm_of_nonneg hr_nonneg] using hnorm_le
  have hAy : A *ᵥ y = r • y := hA.mulVec_eq_smul_of_smul_le_mulVec hv hAv hle_ray
  have hy_pos : ∀ i, 0 < y i := fun i ↦ hA.pos_of_mulVec_eq_smul hy_nonneg hy_ne hAy i
  let ζ : V → Circle := fun i ↦ show Submonoid.unitSphere ℂ from
    ⟨z i / (y i : ℂ), mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hy_pos i).le,
        div_self (hy_pos i).ne'])⟩
  have hζ_mul : ∀ i, (y i : ℂ) * (ζ i : ℂ) = z i := fun i ↦
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hy_pos i).ne')
  have hζ_star_self : ∀ i, star (ζ i : ℂ) * (ζ i : ℂ) = 1 := fun i ↦ by
    rw [Complex.star_def, Complex.conj_mul', Circle.norm_coe, Complex.ofReal_one, one_pow]
  refine hψ.isConjSkewBalanced_iff_isConjSkewSwitchingEquiv_abs.mpr ⟨ζ, ?_⟩
  ext d
  let i := d.fst
  let j := d.snd
  have hrow_C :
      ∑ k : V, (star (ζ i : ℂ) * H i k * (ζ k : ℂ)) * (y k : ℂ) = ((r * y i : ℝ) : ℂ) := by
    calc
      ∑ k : V, (star (ζ i : ℂ) * H i k * (ζ k : ℂ)) * (y k : ℂ)
        = star (ζ i : ℂ) * ∑ k : V, H i k * ((y k : ℂ) * (ζ k : ℂ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            ring
      _ = star (ζ i : ℂ) * (H *ᵥ z) i := by
            congr 1
            exact Finset.sum_congr rfl fun k _ ↦ by rw [hζ_mul k]
      _ = star (ζ i : ℂ) * ((r : ℂ) * ((y i : ℂ) * (ζ i : ℂ))) := by
            rw [hHz, Pi.smul_apply, smul_eq_mul, hζ_mul i]
      _ = ((r * y i : ℝ) : ℂ) := by
            calc
              star (ζ i : ℂ) * ((r : ℂ) * ((y i : ℂ) * (ζ i : ℂ)))
                = (r : ℂ) * (y i : ℂ) * (star (ζ i : ℂ) * (ζ i : ℂ)) := by ring
              _ = ((r * y i : ℝ) : ℂ) := by rw [hζ_star_self i, mul_one, Complex.ofReal_mul]
  have hrow_re :
      ∑ k : V, (star (ζ i : ℂ) * H i k * (ζ k : ℂ)).re * y k = r * y i := by
    have h := congrArg Complex.re hrow_C
    simpa [Complex.re_sum] using h
  have hAy_i : ∑ k : V, A i k * y k = r * y i := by
    have h := congrFun hAy i
    simpa [Matrix.mulVec, dotProduct] using h
  have hnorm_term : ∀ k : V, ‖star (ζ i : ℂ) * H i k * (ζ k : ℂ)‖ = A i k := fun k ↦ by
    dsimp only [A, H]
    rw [norm_mul, norm_mul, norm_star, Circle.norm_coe, Circle.norm_coe, one_mul, mul_one,
      G.absAdjMatrix_apply_eq_norm ψ]
  have hle_term : ∀ k ∈ (Finset.univ : Finset V),
      (star (ζ i : ℂ) * H i k * (ζ k : ℂ)).re * y k ≤ A i k * y k := fun k _ ↦
    mul_le_mul_of_nonneg_right ((hnorm_term k) ▸ Complex.re_le_norm _) (hy_pos k).le
  have hj_re_eq :
      (star (ζ i : ℂ) * H i j * (ζ j : ℂ)).re * y j = A i j * y j :=
    (Finset.sum_eq_sum_iff_of_le hle_term).mp (hrow_re.trans hAy_i.symm) j (Finset.mem_univ j)
  have hj_re : (star (ζ i : ℂ) * H i j * (ζ j : ℂ)).re =
      ‖star (ζ i : ℂ) * H i j * (ζ j : ℂ)‖ :=
    (mul_right_cancel₀ (hy_pos j).ne' hj_re_eq).trans (hnorm_term j).symm
  have hj_eq : star (ζ i : ℂ) * H i j * (ζ j : ℂ) = (A i j : ℂ) := by
    have htmp := complex_eq_norm_of_re_eq_norm hj_re
    rwa [hnorm_term j] at htmp
  rw [SimpleGraph.conjSkewAbs_apply, conjSkewSwitch_apply]
  have hH_ij : H i j = ψ d := by
    dsimp only [H, i, j]
    exact G.hermitianAdjMatrix_apply_of_adj ψ d.adj
  have hA_ij : A i j = ‖ψ d‖ := by
    dsimp only [A, i, j]
    exact G.absAdjMatrix_apply_of_adj ψ d.adj
  rw [hA_ij] at hj_eq
  rw [hH_ij] at hj_eq
  exact hj_eq.symm

/-- On a connected finite graph `G`, the spectral radius of `H(G, φ)` is bounded above by the
spectral radius of `H(G, conjSkewAbs φ)`. -/
theorem IsConjSkewGain.spectralRadius_hermitianAdjMatrix_le_abs
    [Fintype V] {G : SimpleGraph V} {φ : G.Dart → ℂ}
    (hφ : G.IsConjSkewGain φ) (hconn : G.Connected) :
    spectralRadius ℂ (G.hermitianAdjMatrix φ) ≤
      spectralRadius ℂ (G.hermitianAdjMatrix (SimpleGraph.conjSkewAbs φ)) := by
  classical
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · rw [G.hermitianAdjMatrix_eq_zero_of_subsingleton φ,
      G.hermitianAdjMatrix_eq_zero_of_subsingleton (SimpleGraph.conjSkewAbs φ)]
  · have : Nonempty V := hconn.nonempty
    have hA : (G.absAdjMatrix φ).IsIrreducible := hφ.isIrreducible_absAdjMatrix hconn
    obtain ⟨r, _, v, hv, hAv⟩ := hA.exists_mulVec_eq_smul
    have hρ_abs :
        spectralRadius ℂ (G.hermitianAdjMatrix (SimpleGraph.conjSkewAbs φ)) =
          ENNReal.ofReal r := by
      rw [← G.map_absAdjMatrix φ]
      exact Matrix.spectralRadius_eq_of_mulVec_eq_smul (G.absAdjMatrix_nonneg φ) hv hAv
    rw [hρ_abs, spectralRadius_eq_of_unital]
    refine iSup₂_le fun μ hμ ↦ ?_
    obtain ⟨z, hz, hHz⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
    have hy_nonneg : 0 ≤ fun i ↦ ‖z i‖ := fun _ ↦ norm_nonneg _
    have hy_ne : (fun i ↦ ‖z i‖) ≠ 0 :=
      fun h ↦ hz (funext fun i ↦ norm_eq_zero.mp (congrFun h i))
    have hle : ‖μ‖ ≤ r := Matrix.le_of_smul_le_mulVec (G.absAdjMatrix_nonneg φ) hv hAv.le
      hy_nonneg hy_ne (norm_smul_le_absAdjMatrix_mulVec_norm G φ hHz)
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hle

/-- On a connected finite graph `G`, equality `ρ(H(G, φ)) = ρ(H(G, conjSkewAbs φ))` holds if and
only if either `φ` or `-φ` is balanced. -/
theorem IsConjSkewGain.spectralRadius_hermitianAdjMatrix_eq_abs_iff
    [Fintype V] {G : SimpleGraph V} {φ : G.Dart → ℂ}
    (hφ : G.IsConjSkewGain φ) (hconn : G.Connected) :
    spectralRadius ℂ (G.hermitianAdjMatrix φ) =
        spectralRadius ℂ (G.hermitianAdjMatrix (SimpleGraph.conjSkewAbs φ)) ↔
      G.IsConjSkewBalanced φ ∨ G.IsConjSkewBalanced (-φ) := by
  classical
  refine ⟨fun heq ↦ ?_, fun hbal ↦ ?_⟩
  · rcases subsingleton_or_nontrivial V with hsub | hnt
    · exact Or.inl (IsConjSkewBalanced.of_isAcyclic IsAcyclic.of_subsingleton φ)
    · have : Nonempty V := hconn.nonempty
      have hA : (G.absAdjMatrix φ).IsIrreducible := hφ.isIrreducible_absAdjMatrix hconn
      obtain ⟨r, hr, v, hv, hAv⟩ := hA.exists_mulVec_eq_smul
      have hρ_abs :
          spectralRadius ℂ (G.hermitianAdjMatrix (SimpleGraph.conjSkewAbs φ)) =
            ENNReal.ofReal r := by
        rw [← G.map_absAdjMatrix φ]
        exact Matrix.spectralRadius_eq_of_mulVec_eq_smul (G.absAdjMatrix_nonneg φ) hv hAv
      have hρ_H : spectralRadius ℂ (G.hermitianAdjMatrix φ) = ENNReal.ofReal r := heq.trans hρ_abs
      have hH : (G.hermitianAdjMatrix φ).IsHermitian := hφ.isHermitian_hermitianAdjMatrix
      obtain ⟨i₀, _, hi₀⟩ :=
        Finset.exists_max_image (Finset.univ : Finset V) (fun i ↦ |hH.eigenvalues i|)
          Finset.univ_nonempty
      let μ₀ : ℝ := hH.eigenvalues i₀
      have hρ_max :
          spectralRadius ℂ (G.hermitianAdjMatrix φ) = ENNReal.ofReal |μ₀| := by
        rw [spectralRadius_eq_of_unital]
        refine le_antisymm (iSup₂_le fun μ hμ ↦ ?_) ?_
        · rw [hH.spectrum_eq_image_range] at hμ
          obtain ⟨_, ⟨j, rfl⟩, rfl⟩ := hμ
          rw [← ofReal_norm, RCLike.norm_ofReal]
          exact ENNReal.ofReal_le_ofReal (hi₀ j (Finset.mem_univ j))
        · have hmem : (μ₀ : ℂ) ∈ spectrum ℂ (G.hermitianAdjMatrix φ) := by
            rw [hH.spectrum_eq_image_range]
            exact ⟨μ₀, ⟨i₀, rfl⟩, rfl⟩
          refine le_iSup₂_of_le (μ₀ : ℂ) hmem ?_
          rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
      have habs_eq : |μ₀| = r := by
        have hof : ENNReal.ofReal |μ₀| = ENNReal.ofReal r := hρ_max.symm.trans hρ_H
        exact (ENNReal.ofReal_eq_ofReal_iff (abs_nonneg μ₀) hr.le).mp hof
      let z : V → ℂ := ⇑(hH.eigenvectorBasis i₀)
      have hz_ne : z ≠ 0 :=
        (WithLp.ofLp_eq_zero 2).ne.mpr (hH.eigenvectorBasis.orthonormal.ne_zero i₀)
      have hHz : G.hermitianAdjMatrix φ *ᵥ z = (μ₀ : ℂ) • z := by
        dsimp only [z, μ₀]
        have heig := hH.mulVec_eigenvectorBasis i₀
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ)] at heig
        exact heig
      rcases abs_eq hr.le |>.mp habs_eq with hpos | hneg
      · rw [hpos] at hHz
        exact Or.inl (isConjSkewBalanced_of_eigenvector_pos_spectralRadius hφ hA hv hAv hz_ne hHz)
      · refine Or.inr (isConjSkewBalanced_of_eigenvector_pos_spectralRadius hφ.neg
          (by rwa [absAdjMatrix_neg]) hv (by rwa [absAdjMatrix_neg]) hz_ne ?_)
        rw [hermitianAdjMatrix_neg, Matrix.neg_mulVec, hHz, hneg]
        simp
  · rcases hbal with hbal | hbal
    · have hchar := hφ.charpoly_hermitianAdjMatrix_eq_abs_iff.mpr hbal
      simp only [spectralRadius_eq_of_unital, Matrix.mem_spectrum_iff_isRoot_charpoly, hchar]
    · have hchar := hφ.neg.charpoly_hermitianAdjMatrix_eq_abs_iff.mpr hbal
      rw [hermitianAdjMatrix_neg, conjSkewAbs_neg] at hchar
      rw [← spectralRadius_neg_eq (G.hermitianAdjMatrix φ)]
      simp only [spectralRadius_eq_of_unital, Matrix.mem_spectrum_iff_isRoot_charpoly, hchar]

end SpectralRadiusRigidity

/-! ### Concrete Witnesses on `K₃` and `K₂` -/

section Witnesses

/-- Part (1) witness on `K₃`: `witnessBalancedFinThree` and `conjSkewAbs witnessBalancedFinThree`
have equal characteristic polynomials by switching equivalence. -/
theorem charpoly_hermitianAdjMatrix_witnessBalancedFinThree :
    ((completeGraph (Fin 3)).hermitianAdjMatrix witnessBalancedFinThree).charpoly =
      ((completeGraph (Fin 3)).hermitianAdjMatrix (conjSkewAbs witnessBalancedFinThree)).charpoly :=
  isConjSkewGain_witnessBalancedFinThree.charpoly_hermitianAdjMatrix_eq_abs_iff.mpr
    isConjSkewBalanced_witnessBalancedFinThree

/-- Explicit characteristic polynomial of `H(K₃, witnessBalancedFinThree)`: `X ^ 3 - 12 X - 16`. -/
theorem charpoly_hermitianAdjMatrix_witnessBalancedFinThree_eq :
    ((completeGraph (Fin 3)).hermitianAdjMatrix witnessBalancedFinThree).charpoly =
      Polynomial.X ^ 3 - Polynomial.C (12 : ℂ) * Polynomial.X - Polynomial.C (16 : ℂ) := by
  rw [Matrix.charpoly_eq_sum_skewCharpolyCoeff, Fintype.card_fin]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add]
  rw [isConjSkewGain_witnessBalancedFinThree.skewCharpolyCoeff_hermitianAdjMatrix_zero,
    isConjSkewGain_witnessBalancedFinThree.skewCharpolyCoeff_hermitianAdjMatrix_one,
    skewCharpolyCoeff_two_witnessBalancedFinThree,
    skewCharpolyCoeff_three_witnessBalancedFinThree]
  norm_num
  ring

/-- Part (2) negative witness on `K₃`: the unbalanced gain `witnessUnbalancedFinThree` is not
cospectral with its modulus gain `conjSkewAbs witnessUnbalancedFinThree`. -/
theorem charpoly_hermitianAdjMatrix_witnessUnbalancedFinThree_ne_abs :
    ((completeGraph (Fin 3)).hermitianAdjMatrix witnessUnbalancedFinThree).charpoly ≠
      ((completeGraph (Fin 3)).hermitianAdjMatrix
        (conjSkewAbs witnessUnbalancedFinThree)).charpoly :=
  mt isConjSkewGain_witnessUnbalancedFinThree.charpoly_hermitianAdjMatrix_eq_abs_iff.mp
    not_isConjSkewBalanced_witnessUnbalancedFinThree

/-- Part (3) positive witness on `K₂`: every two conjugate skew gains on `K₂` with constant dart
modulus `2` (for instance `witnessGainFinTwo` and `conjSkewAbs witnessGainFinTwo`) are
cospectral. -/
theorem charpoly_hermitianAdjMatrix_witnessGainFinTwo_eq_abs :
    ((completeGraph (Fin 2)).hermitianAdjMatrix witnessGainFinTwo).charpoly =
      ((completeGraph (Fin 2)).hermitianAdjMatrix (conjSkewAbs witnessGainFinTwo)).charpoly :=
  ((isAcyclic_iff_forall_charpoly_hermitianAdjMatrix_eq (completeGraph (Fin 2)) (fun _ ↦ 2)
    (fun _ _ ↦ by norm_num)).mp (IsAcyclic.of_card_le_two (by simp)))
    witnessGainFinTwo (conjSkewAbs witnessGainFinTwo)
    isConjSkewGain_witnessGainFinTwo isConjSkewGain_witnessGainFinTwo.conjSkewAbs
    norm_witnessGainFinTwo (fun d ↦ by simp [norm_witnessGainFinTwo d])

/-- On `K₃`, `witnessUnbalancedFinThree` has constant dart norm `2`. -/
theorem norm_witnessUnbalancedFinThree (d : (completeGraph (Fin 3)).Dart) :
    ‖witnessUnbalancedFinThree d‖ = 2 := by
  rw [witnessUnbalancedFinThree_def]
  split_ifs <;> simp

/-- Part (3) negative witness on `K₃`: `witnessBalancedFinThree` and `witnessUnbalancedFinThree`
both have constant dart modulus `2`, yet are non-cospectral, witnessing
`¬ (completeGraph (Fin 3)).IsAcyclic`. -/
theorem charpoly_hermitianAdjMatrix_witnessBalanced_ne_witnessUnbalanced_fin_three :
    ((completeGraph (Fin 3)).hermitianAdjMatrix witnessBalancedFinThree).charpoly ≠
      ((completeGraph (Fin 3)).hermitianAdjMatrix witnessUnbalancedFinThree).charpoly := by
  intro h
  have h3 := (Matrix.charpoly_eq_iff_skewCharpolyCoeff_eq _ _).mp h 3
  rw [skewCharpolyCoeff_three_witnessBalancedFinThree,
    skewCharpolyCoeff_three_witnessUnbalancedFinThree] at h3
  norm_num at h3

/-- Part (3) consequence on `K₃`: pairwise non-cospectrality at constant modulus `2` witnesses that
`completeGraph (Fin 3)` is not acyclic. -/
theorem not_isAcyclic_completeGraph_fin_three : ¬ (completeGraph (Fin 3)).IsAcyclic := by
  intro hacyc
  exact charpoly_hermitianAdjMatrix_witnessBalanced_ne_witnessUnbalanced_fin_three
    (((isAcyclic_iff_forall_charpoly_hermitianAdjMatrix_eq (completeGraph (Fin 3)) (fun _ ↦ 2)
      (fun _ _ ↦ by norm_num)).mp hacyc)
      witnessBalancedFinThree witnessUnbalancedFinThree
      isConjSkewGain_witnessBalancedFinThree isConjSkewGain_witnessUnbalancedFinThree
      norm_witnessBalancedFinThree norm_witnessUnbalancedFinThree)

/-- Part (4) modulus spectral radius on `K₃`: `H(K₃, conjSkewAbs witnessBalancedFinThree)` has
spectral radius `4`. -/
theorem spectralRadius_hermitianAdjMatrix_abs_witnessBalancedFinThree :
    spectralRadius ℂ
        ((completeGraph (Fin 3)).hermitianAdjMatrix (conjSkewAbs witnessBalancedFinThree)) =
      4 := by
  let v : Fin 3 → ℝ := fun _ ↦ 1
  have hv : ∀ i, 0 < v i := fun _ ↦ zero_lt_one
  have hAv : (completeGraph (Fin 3)).absAdjMatrix witnessBalancedFinThree *ᵥ v = (4 : ℝ) • v := by
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, norm_witnessBalancedFinThree, v] <;>
      norm_num
  rw [← (completeGraph (Fin 3)).map_absAdjMatrix witnessBalancedFinThree,
    Matrix.spectralRadius_eq_of_mulVec_eq_smul
      ((completeGraph (Fin 3)).absAdjMatrix_nonneg witnessBalancedFinThree) hv hAv]
  norm_num

/-- Part (4) positive rigidity witness on `K₃`: `witnessBalancedFinThree` attains the modulus
spectral radius `4`. -/
theorem spectralRadius_hermitianAdjMatrix_witnessBalancedFinThree :
    spectralRadius ℂ ((completeGraph (Fin 3)).hermitianAdjMatrix witnessBalancedFinThree) =
      spectralRadius ℂ
        ((completeGraph (Fin 3)).hermitianAdjMatrix (conjSkewAbs witnessBalancedFinThree)) :=
  (isConjSkewGain_witnessBalancedFinThree.spectralRadius_hermitianAdjMatrix_eq_abs_iff
    (connected_top (V := Fin 3))).mpr (Or.inl isConjSkewBalanced_witnessBalancedFinThree)

private theorem walkGain_neg {V : Type*} {G : SimpleGraph V} (φ : G.Dart → ℂ) {u v : V}
    (p : G.Walk u v) : walkGain (-φ) p = (-1 : ℂ) ^ p.length * walkGain φ p := by
  induction p with
  | nil => simp
  | cons _ _ ih =>
    rw [walkGain_cons, walkGain_cons, Pi.neg_apply, ih, Walk.length_cons, pow_succ']
    ring

/-- The negated unbalanced gain `-witnessUnbalancedFinThree` is also unbalanced on `K₃`. -/
theorem not_isConjSkewBalanced_neg_witnessUnbalancedFinThree :
    ¬ (completeGraph (Fin 3)).IsConjSkewBalanced (-witnessUnbalancedFinThree) := by
  intro hbal
  have h := isConjSkewBalanced_iff.mp hbal 0 cycleFinThree isCycle_cycleFinThree
  have hle : cycleFinThree.length ≤ 3 := by
    have hnodup := isCycle_cycleFinThree.support_nodup
    have hlen : cycleFinThree.support.tail.length = cycleFinThree.length := by
      simp [Walk.length_support]
    simpa [hlen] using hnodup.length_le_card
  have h3 : cycleFinThree.length = 3 :=
    le_antisymm hle isCycle_cycleFinThree.three_le_length
  rw [walkGain_neg, h3, walkGain_witnessUnbalancedFinThree_cycleFinThree] at h
  have hnorm : ‖(-1 : ℂ) ^ 3 * (8 * Complex.I)‖ = 8 := by norm_num
  rw [hnorm] at h
  have him := congrArg Complex.im h
  norm_num at him

/-- Part (4) strict spectral-radius gap on `K₃`: `witnessUnbalancedFinThree` has strictly smaller
spectral radius than its modulus gain `conjSkewAbs witnessUnbalancedFinThree`. -/
theorem spectralRadius_hermitianAdjMatrix_witnessUnbalancedFinThree_lt_abs :
    spectralRadius ℂ ((completeGraph (Fin 3)).hermitianAdjMatrix witnessUnbalancedFinThree) <
      spectralRadius ℂ
        ((completeGraph (Fin 3)).hermitianAdjMatrix (conjSkewAbs witnessUnbalancedFinThree)) :=
  (isConjSkewGain_witnessUnbalancedFinThree.spectralRadius_hermitianAdjMatrix_le_abs
    (connected_top (V := Fin 3))).lt_of_ne
    (mt (isConjSkewGain_witnessUnbalancedFinThree.spectralRadius_hermitianAdjMatrix_eq_abs_iff
      (connected_top (V := Fin 3))).mp
      (not_or.mpr ⟨not_isConjSkewBalanced_witnessUnbalancedFinThree,
        not_isConjSkewBalanced_neg_witnessUnbalancedFinThree⟩))

end Witnesses

end SimpleGraph
