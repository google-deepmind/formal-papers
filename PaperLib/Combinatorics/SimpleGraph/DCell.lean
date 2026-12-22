module

public import PaperLib.Combinatorics.SimpleGraph.Fragment
public import Mathlib.Basic.Real.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# DCell Interconnection Networks: Structure, Regularity, and Vertex Connectivity

This module formalizes the recursively defined DCell interconnection network $D_{m, n}$
(Guo et al. 2008; Hao--Yang 2019), its order recurrence and doubly exponential lower bound,
its mixed-radix vertex identifier bijection, its subcell decomposition and unique cross-subcell
edges, its $(m + n - 1)$-regularity, and its exact vertex connectivity
$\kappa(D_{m, n}) = m + n - 1$ for all $m \in \mathbb{N}$ and $n \ge 2$.

All results in this module are proved under standard Lean axioms.

## Main declarations

* `SimpleGraph.dcellOrder`: recursive vertex count $t_{0, n} = n$,
  $t_{m + 1, n} = t_{m, n}(t_{m, n} + 1)$, with monotonicity and the doubly exponential bound
  `SimpleGraph.dcellOrder_ge_pow_two_pow`.
* `SimpleGraph.DCellVertex`, `SimpleGraph.card_dcellVertex`, `SimpleGraph.dcellUid`,
  `SimpleGraph.dcellZero`, `SimpleGraph.dcellSubcell`: recursive vertex carrier, exact cardinality,
  mixed-radix unique identifier bijection, canonical zero vertex, and level-$m$ subcells.
* `SimpleGraph.dcellGraph`, `SimpleGraph.dcellSubcellIso`,
  `SimpleGraph.dcellOutsideNeighbor`, `SimpleGraph.existsUnique_crossEdge_dcellGraph`,
  `SimpleGraph.dcellOutsideNeighbor_inj_fst_on_subcell`: the DCell graph $D_{m, n}$, subcell
  isomorphism $D_{m + 1, n}[D^i_{m, n}] \simeq_g D_{m, n}$, outside-neighbor involution, and
  unique cross-edge structure.
* `SimpleGraph.degree_dcellGraph`, `SimpleGraph.isRegularOfDegree_dcellGraph`:
  $(m + n - 1)$-regularity of $D_{m, n}$ for $n \ge 1$.
* `SimpleGraph.isVertexConnected_dcellGraph`, `SimpleGraph.vertexConnectivity_dcellGraph`,
  `SimpleGraph.connected_dcellGraph`: exact vertex connectivity $\kappa(D_{m, n}) = m + n - 1$
  for $n \ge 2$.
* `SimpleGraph.dcellGraph_zero_three_witness`, `SimpleGraph.dcellGraph_one_two_witness`:
  concrete non-vacuity witnesses for $D_{0, 3}$ and $D_{1, 2}$.

## References

* Lina Ba, Heping Zhang, *The structure connectivity of Data Center Networks*, arXiv:2212.13003
  (2022) (source licensed under CC BY 4.0).
-/

public section

open Finset Function

namespace SimpleGraph

/-! ### 1. Order Recurrence and Bounds -/

section Order

/-- Number of vertices $t_{m, n}$ of the level-$m$ DCell graph $D_{m, n}$ with base parameter $n$:
$t_{0, n} = n$ and $t_{m + 1, n} = t_{m, n} (t_{m, n} + 1)$. -/
@[expose] def dcellOrder : ℕ → ℕ → ℕ
  | 0, n => n
  | m + 1, n => dcellOrder m n * (dcellOrder m n + 1)

/-- Base case of the DCell order recurrence: $t_{0, n} = n$. -/
@[simp] theorem dcellOrder_zero (n : ℕ) : dcellOrder 0 n = n := rfl

/-- Recursive step of the DCell order recurrence: $t_{m + 1, n} = t_{m, n}(t_{m, n} + 1)$. -/
@[simp] theorem dcellOrder_succ (m n : ℕ) :
    dcellOrder (m + 1) n = dcellOrder m n * (dcellOrder m n + 1) := rfl

/-- The DCell order $t_{m, n}$ is positive whenever $n \ge 1$. -/
theorem dcellOrder_pos {m n : ℕ} (hn : 1 ≤ n) : 0 < dcellOrder m n := by
  induction m with
  | zero => exact hn
  | succ m ih =>
    rw [dcellOrder_succ]
    exact Nat.mul_pos ih (Nat.succ_pos _)

/-- The DCell order $t_{m, n}$ is at least $2$ whenever $n \ge 2$. -/
theorem dcellOrder_ge_two {m n : ℕ} (hn : 2 ≤ n) : 2 ≤ dcellOrder m n := by
  induction m with
  | zero => exact hn
  | succ m ih =>
    rw [dcellOrder_succ]
    have h1 : 2 * 3 ≤ dcellOrder m n * (dcellOrder m n + 1) :=
      Nat.mul_le_mul ih (Nat.succ_le_succ ih)
    omega

/-- Monotonicity of $t_{m, n}$ in both parameters $m$ and $n$. -/
theorem dcellOrder_mono {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) :
    dcellOrder m₁ n₁ ≤ dcellOrder m₂ n₂ := by
  have h_n : ∀ m, dcellOrder m n₁ ≤ dcellOrder m n₂ := by
    intro m
    induction m with
    | zero => exact hn
    | succ m ih =>
      rw [dcellOrder_succ, dcellOrder_succ]
      exact Nat.mul_le_mul ih (Nat.succ_le_succ ih)
  have h_m : ∀ k, dcellOrder m₁ n₂ ≤ dcellOrder (m₁ + k) n₂ := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [← Nat.add_assoc, dcellOrder_succ]
      exact le_trans ih (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact le_trans (h_n m₁) (h_m k)

/-- Linear lower bound $m + n \le t_{m, n}$ whenever $n \ge 2$. -/
theorem add_le_dcellOrder {m n : ℕ} (hn : 2 ≤ n) : m + n ≤ dcellOrder m n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [dcellOrder_succ]
    have h2 : 2 ≤ dcellOrder m n := dcellOrder_ge_two hn
    have hmul : 2 * (dcellOrder m n + 1) ≤ dcellOrder m n * (dcellOrder m n + 1) :=
      Nat.mul_le_mul_right _ h2
    omega

/-- Doubly exponential lower bound on the DCell order:
$(n + 1/2)^{2^m} - 1/2 \le t_{m, n}$ for all $m \in \mathbb{N}$ and $n \ge 2$. -/
theorem dcellOrder_ge_pow_two_pow {m n : ℕ} (hn : 2 ≤ n) :
    ((n : ℝ) + 1 / 2) ^ (2 ^ m) - 1 / 2 ≤ (dcellOrder m n : ℝ) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hbase_nonneg : (0 : ℝ) ≤ ((n : ℝ) + 1 / 2) ^ (2 ^ m) := by
      apply pow_nonneg
      linarith
    have hle : ((n : ℝ) + 1 / 2) ^ (2 ^ m) ≤ (dcellOrder m n : ℝ) + 1 / 2 := by
      linarith
    have hsq : (((n : ℝ) + 1 / 2) ^ (2 ^ m)) ^ 2 ≤ ((dcellOrder m n : ℝ) + 1 / 2) ^ 2 := by
      nlinarith
    have hpow : ((n : ℝ) + 1 / 2) ^ (2 ^ (m + 1)) = (((n : ℝ) + 1 / 2) ^ (2 ^ m)) ^ 2 := by
      rw [pow_succ, pow_mul]
    have hcast : (dcellOrder (m + 1) n : ℝ) =
        (dcellOrder m n : ℝ) * ((dcellOrder m n : ℝ) + 1) := by
      rw [dcellOrder_succ]
      push_cast
      ring
    rw [hpow, hcast]
    nlinarith

end Order

/-! ### 2. Vertex Carrier, Mixed-Radix UID, and Subcells -/

section Vertices

/-- Recursive vertex set of the level-$m$ DCell graph $D_{m, n}$:
`DCellVertex 0 n = Fin n` and
`DCellVertex (m + 1) n = Fin (dcellOrder m n + 1) × DCellVertex m n`. -/
abbrev DCellVertex : ℕ → ℕ → Type
  | 0, n => Fin n
  | m + 1, n => Fin (dcellOrder m n + 1) × DCellVertex m n

/-- `Fintype` instance on `DCellVertex m n`. -/
instance instFintypeDCellVertex : (m n : ℕ) → Fintype (DCellVertex m n)
  | 0, n => inferInstanceAs (Fintype (Fin n))
  | m + 1, n => @instFintypeProd _ _ _ (instFintypeDCellVertex m n)

/-- `DecidableEq` instance on `DCellVertex m n`. -/
instance instDecidableEqDCellVertex : (m n : ℕ) → DecidableEq (DCellVertex m n)
  | 0, n => inferInstanceAs (DecidableEq (Fin n))
  | m + 1, n => @instDecidableEqProd _ _ _ (instDecidableEqDCellVertex m n)

/-- Exact vertex cardinality $|V(D_{m, n})| = t_{m, n}$. -/
@[simp] theorem card_dcellVertex (m n : ℕ) :
    Fintype.card (DCellVertex m n) = dcellOrder m n := by
  induction m with
  | zero => exact Fintype.card_fin n
  | succ m ih =>
    change Fintype.card (Fin (dcellOrder m n + 1) × DCellVertex m n) =
      dcellOrder m n * (dcellOrder m n + 1)
    rw [Fintype.card_prod, Fintype.card_fin, ih, Nat.mul_comm]

/-- `Nat.card` of `DCellVertex m n`. -/
theorem natCard_dcellVertex (m n : ℕ) :
    Nat.card (DCellVertex m n) = dcellOrder m n := by
  rw [Nat.card_eq_fintype_card, card_dcellVertex]

/-- `ENat.card` of `DCellVertex m n`. -/
theorem enatCard_dcellVertex (m n : ℕ) :
    ENat.card (DCellVertex m n) = dcellOrder m n := by
  rw [ENat.card_eq_coe_fintype_card, card_dcellVertex]

/-- `DCellVertex m n` is nonempty whenever $n \ge 1$. -/
theorem nonempty_dcellVertex {m n : ℕ} (hn : 1 ≤ n) : Nonempty (DCellVertex m n) := by
  rw [← Fintype.card_pos_iff, card_dcellVertex]
  exact dcellOrder_pos hn

/-- `DCellVertex m n` is nontrivial whenever $n \ge 2$. -/
theorem nontrivial_dcellVertex {m n : ℕ} (hn : 2 ≤ n) : Nontrivial (DCellVertex m n) := by
  rw [← Fintype.one_lt_card_iff_nontrivial, card_dcellVertex]
  exact Nat.lt_of_lt_of_le Nat.one_lt_two (dcellOrder_ge_two hn)

/-- Canonical mixed-radix unique identifier bijection
`dcellUid m n : DCellVertex m n ≃ Fin (dcellOrder m n)`. -/
def dcellUid : (m n : ℕ) → DCellVertex m n ≃ Fin (dcellOrder m n)
  | 0, n => Equiv.refl (Fin n)
  | m + 1, n =>
    let e := dcellUid m n
    { toFun := fun u =>
        ⟨(e u.2).val + u.1.val * dcellOrder m n, by
          have h1 : (e u.2).val < dcellOrder m n := (e u.2).isLt
          have h2 : u.1.val ≤ dcellOrder m n := Nat.le_of_lt_succ u.1.isLt
          have h3 : u.1.val * dcellOrder m n ≤ dcellOrder m n * dcellOrder m n :=
            Nat.mul_le_mul_right _ h2
          rw [dcellOrder_succ]
          nlinarith⟩
      invFun := fun k =>
        have hk : k.val < dcellOrder m n * (dcellOrder m n + 1) := k.isLt
        have hpos : 0 < dcellOrder m n := by
          by_contra h0
          have hze : dcellOrder m n = 0 := Nat.eq_zero_of_not_pos h0
          rw [hze] at hk
          omega
        (⟨k.val / dcellOrder m n, Nat.div_lt_of_lt_mul hk⟩,
         e.symm ⟨k.val % dcellOrder m n, Nat.mod_lt k.val hpos⟩)
      left_inv := fun u => by
        have h1 : (e u.2).val < dcellOrder m n := (e u.2).isLt
        have hpos : 0 < dcellOrder m n := Nat.zero_lt_of_lt h1
        apply Prod.ext
        · apply Fin.ext
          simp only [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt h1, Nat.zero_add]
        · simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1, Fin.eta,
            Equiv.symm_apply_apply]
      right_inv := fun k => by
        have hk : k.val < dcellOrder m n * (dcellOrder m n + 1) := k.isLt
        have hpos : 0 < dcellOrder m n := by
          by_contra h0
          have hze : dcellOrder m n = 0 := Nat.eq_zero_of_not_pos h0
          rw [hze] at hk
          omega
        apply Fin.ext
        simp only [Equiv.apply_symm_apply]
        rw [Nat.mul_comm, Nat.mod_add_div] }

/-- At level $0$, `dcellUid 0 n` is the identity on `Fin n`. -/
theorem dcellUid_zero (n : ℕ) (u : DCellVertex 0 n) :
    dcellUid 0 n u = u := by rfl

/-- Mixed-radix formula for `dcellUid` at level $m + 1$. -/
theorem dcellUid_succ (m n : ℕ) (i : Fin (dcellOrder m n + 1))
    (u' : DCellVertex m n) :
    (dcellUid (m + 1) n (i, u')).val =
      (dcellUid m n u').val + i.val * dcellOrder m n := by rfl

/-- Canonical all-zero vertex in `DCellVertex m n` for $n \ge 1$. -/
def dcellZero : (m n : ℕ) → (hn : 1 ≤ n) → DCellVertex m n
  | 0, _, hn => ⟨0, hn⟩
  | m + 1, n, hn => (0, dcellZero m n hn)

/-- Base case of `dcellZero`. -/
@[simp] theorem dcellZero_zero (n : ℕ) (hn : 1 ≤ n) :
    dcellZero 0 n hn = ⟨0, hn⟩ := by rfl

/-- Recursive step of `dcellZero`. -/
@[simp] theorem dcellZero_succ (m n : ℕ) (hn : 1 ≤ n) :
    dcellZero (m + 1) n hn = (0, dcellZero m n hn) := by rfl

/-- The all-zero vertex has unique identifier $0$. -/
@[simp] theorem dcellUid_dcellZero (m n : ℕ) (hn : 1 ≤ n) :
    (dcellUid m n (dcellZero m n hn)).val = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [dcellZero_succ, dcellUid_succ, ih]
    simp

/-- The $i$-th level-$m$ subcell $D^i_{m, n} = \{u \in V(D_{m + 1, n}) : u_m = i\}$. -/
def dcellSubcell (m n : ℕ) (i : Fin (dcellOrder m n + 1)) :
    Set (DCellVertex (m + 1) n) :=
  {u | u.1 = i}

/-- Definitional formula for `dcellSubcell`. -/
theorem dcellSubcell_def (m n : ℕ) (i : Fin (dcellOrder m n + 1)) :
    dcellSubcell m n i = {u | u.1 = i} := by rfl

/-- Membership criterion for a level-$m$ subcell. -/
theorem mem_dcellSubcell {m n : ℕ} {i : Fin (dcellOrder m n + 1)}
    {u : DCellVertex (m + 1) n} :
    u ∈ dcellSubcell m n i ↔ u.1 = i := by rfl

/-- Distinct level-$m$ subcells are disjoint. -/
theorem dcellSubcell_disjoint {m n : ℕ} {i j : Fin (dcellOrder m n + 1)} (hij : i ≠ j) :
    Disjoint (dcellSubcell m n i) (dcellSubcell m n j) := by
  rw [Set.disjoint_left]
  intro u hu hv
  rw [mem_dcellSubcell] at hu hv
  exact hij (hu.symm.trans hv)

/-- Each level-$m$ subcell has cardinality $t_{m, n}$. -/
theorem ncard_dcellSubcell (m n : ℕ) (i : Fin (dcellOrder m n + 1)) :
    (dcellSubcell m n i).ncard = dcellOrder m n := by
  have heq : dcellSubcell m n i = Set.range (fun u' : DCellVertex m n => (i, u')) := by
    ext ⟨j, u'⟩
    simp only [Set.mem_range, Prod.mk.injEq]
    constructor
    · intro h
      exact ⟨u', h.symm, rfl⟩
    · rintro ⟨w, h1, _⟩
      exact h1.symm
  rw [heq, Set.ncard_range_of_injective (fun _ _ h => (Prod.mk.inj h).2), natCard_dcellVertex]

/-- Each level-$m$ subcell has extended cardinality $t_{m, n}$. -/
theorem encard_dcellSubcell (m n : ℕ) (i : Fin (dcellOrder m n + 1)) :
    (dcellSubcell m n i).encard = dcellOrder m n := by
  rw [← Set.Finite.cast_ncard_eq (Set.toFinite _), ncard_dcellSubcell]

end Vertices

/-! ### 3. Graph Definition, Outside-Neighbor Involution, and Regularity -/

section Graph

/-- The level-$m$ DCell graph $D_{m, n}$ on `DCellVertex m n`.
At level $0$, $D_{0, n} = K_n$. At level $m + 1$, two vertices $(u_m, u')$ and $(v_m, v')$ are
adjacent iff either $u_m = v_m$ and $u' \sim_{D_{m, n}} v'$, or $u_m < v_m$ with
$u_m = \mathrm{uid}(v')$ and $v_m = \mathrm{uid}(u') + 1$, or symmetrically $v_m < u_m$ with
$v_m = \mathrm{uid}(u')$ and $u_m = \mathrm{uid}(v') + 1$. -/
def dcellGraph : (m n : ℕ) → SimpleGraph (DCellVertex m n)
  | 0, _ => ⊤
  | m + 1, n =>
    { Adj := fun u v =>
        (u.1 = v.1 ∧ (dcellGraph m n).Adj u.2 v.2) ∨
        (u.1 < v.1 ∧ u.1.val = (dcellUid m n v.2).val ∧ v.1.val = (dcellUid m n u.2).val + 1) ∨
        (v.1 < u.1 ∧ v.1.val = (dcellUid m n u.2).val ∧ u.1.val = (dcellUid m n v.2).val + 1)
      symm := ⟨fun _ _ h => by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · exact Or.inl ⟨h1.symm, h2.symm⟩
        · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
        · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)⟩
      loopless := ⟨fun u h => by
        rcases h with ⟨_, h2⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
        · exact (dcellGraph m n).loopless.irrefl u.2 h2
        · exact lt_irrefl _ h1
        · exact lt_irrefl _ h1⟩ }

/-- At level $0$, `dcellGraph 0 n` is the complete graph $K_n$. -/
@[simp] theorem dcellGraph_zero (n : ℕ) : dcellGraph 0 n = ⊤ := by rfl

/-- Adjacency characterization in `dcellGraph (m + 1) n`. -/
theorem dcellGraph_succ_adj {m n : ℕ} {u v : DCellVertex (m + 1) n} :
    (dcellGraph (m + 1) n).Adj u v ↔
      (u.1 = v.1 ∧ (dcellGraph m n).Adj u.2 v.2) ∨
      (u.1 < v.1 ∧ u.1.val = (dcellUid m n v.2).val ∧ v.1.val = (dcellUid m n u.2).val + 1) ∨
      (v.1 < u.1 ∧ v.1.val = (dcellUid m n u.2).val ∧ u.1.val = (dcellUid m n v.2).val + 1) := by
          rfl

/-- Decidable adjacency for `dcellGraph m n`. -/
instance instDecidableRelDCellGraphAdj : (m n : ℕ) → DecidableRel (dcellGraph m n).Adj
  | 0, n => fun u v =>
    decidable_of_iff (u ≠ v) (by rw [dcellGraph_zero]; rfl)
  | m + 1, n => fun u v =>
    let _ := instDecidableRelDCellGraphAdj m n
    decidable_of_iff _ dcellGraph_succ_adj.symm

/-- Each level-$m$ subcell `dcellSubcell m n i` induces a subgraph isomorphic to
`dcellGraph m n`. -/
def dcellSubcellIso (m n : ℕ) (i : Fin (dcellOrder m n + 1)) :
    (dcellGraph (m + 1) n).induce (dcellSubcell m n i) ≃g dcellGraph m n where
  toFun u := u.val.2
  invFun u' := ⟨(i, u'), rfl⟩
  left_inv u := by
    apply Subtype.ext
    apply Prod.ext
    · exact u.property.symm
    · rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro u v
    change (dcellGraph m n).Adj u.val.2 v.val.2 ↔ (dcellGraph (m + 1) n).Adj u.val v.val
    rw [dcellGraph_succ_adj]
    have hu : u.val.1 = i := u.property
    have hv : v.val.1 = i := v.property
    have heq : u.val.1 = v.val.1 := hu.trans hv.symm
    constructor
    · intro h
      exact Or.inl ⟨heq, h⟩
    · rintro (⟨_, h⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩)
      · exact h
      · exact absurd heq (ne_of_lt h)
      · exact absurd heq.symm (ne_of_lt h)

/-- Application formula for `dcellSubcellIso`. -/
theorem dcellSubcellIso_apply (m n : ℕ) (i : Fin (dcellOrder m n + 1))
    (u : ↥(dcellSubcell m n i)) :
    dcellSubcellIso m n i u = u.val.2 := by rfl

/-- Inverse application formula for `dcellSubcellIso`. -/
theorem dcellSubcellIso_symm_apply (m n : ℕ) (i : Fin (dcellOrder m n + 1))
    (u' : DCellVertex m n) :
    ((dcellSubcellIso m n i).symm u').val = (i, u') := by rfl

/-- The unique neighbor of `u = (i, u')` in `dcellGraph (m + 1) n` lying outside its own
level-$m$ subcell. -/
def dcellOutsideNeighbor {m n : ℕ} (u : DCellVertex (m + 1) n) : DCellVertex (m + 1) n :=
  if h : (dcellUid m n u.2).val < u.1.val then
    (⟨(dcellUid m n u.2).val, lt_trans (dcellUid m n u.2).isLt (Nat.lt_succ_self _)⟩,
     (dcellUid m n).symm ⟨u.1.val - 1, by
       have h1 : u.1.val ≤ dcellOrder m n := Nat.le_of_lt_succ u.1.isLt
       omega⟩)
  else
    (⟨(dcellUid m n u.2).val + 1, Nat.succ_lt_succ (dcellUid m n u.2).isLt⟩,
     (dcellUid m n).symm ⟨u.1.val, by
       have h2 : (dcellUid m n u.2).val < dcellOrder m n := (dcellUid m n u.2).isLt
       omega⟩)

/-- Definitional formula for `dcellOutsideNeighbor` when `uid(u') < u_m`. -/
theorem dcellOutsideNeighbor_of_lt {m n : ℕ} {u : DCellVertex (m + 1) n}
    (h : (dcellUid m n u.2).val < u.1.val) :
    (dcellOutsideNeighbor u).1.val = (dcellUid m n u.2).val ∧
    (dcellUid m n (dcellOutsideNeighbor u).2).val + 1 = u.1.val := by
  unfold dcellOutsideNeighbor
  split_ifs
  exact ⟨rfl, by simp only [Equiv.apply_symm_apply]; omega⟩

/-- Definitional formula for `dcellOutsideNeighbor` when `u_m ≤ uid(u')`. -/
theorem dcellOutsideNeighbor_of_le {m n : ℕ} {u : DCellVertex (m + 1) n}
    (h : u.1.val ≤ (dcellUid m n u.2).val) :
    (dcellOutsideNeighbor u).1.val = (dcellUid m n u.2).val + 1 ∧
    (dcellUid m n (dcellOutsideNeighbor u).2).val = u.1.val := by
  unfold dcellOutsideNeighbor
  split_ifs with hlt
  · omega
  · simp only [Equiv.apply_symm_apply, and_self]

/-- The outside neighbor of `u` always lies in a different level-$m$ subcell. -/
theorem dcellOutsideNeighbor_fst_ne {m n : ℕ} (u : DCellVertex (m + 1) n) :
    (dcellOutsideNeighbor u).1 ≠ u.1 := by
  intro heq
  have hval : (dcellOutsideNeighbor u).1.val = u.1.val := congrArg Fin.val heq
  by_cases h : (dcellUid m n u.2).val < u.1.val
  · have h1 := (dcellOutsideNeighbor_of_lt h).1
    omega
  · have h1 := (dcellOutsideNeighbor_of_le (not_lt.mp h)).1
    omega

/-- The outside neighbor of `u` is never equal to `u`. -/
theorem dcellOutsideNeighbor_ne_self {m n : ℕ} (u : DCellVertex (m + 1) n) :
    dcellOutsideNeighbor u ≠ u := fun h =>
  dcellOutsideNeighbor_fst_ne u (congrArg Prod.fst h)

/-- Every vertex is adjacent to its outside neighbor in `dcellGraph (m + 1) n`. -/
theorem dcellOutsideNeighbor_adj {m n : ℕ} (u : DCellVertex (m + 1) n) :
    (dcellGraph (m + 1) n).Adj u (dcellOutsideNeighbor u) := by
  rw [dcellGraph_succ_adj]
  by_cases h : (dcellUid m n u.2).val < u.1.val
  · obtain ⟨h1, h2⟩ := dcellOutsideNeighbor_of_lt h
    exact Or.inr (Or.inr ⟨by change (dcellOutsideNeighbor u).1.val < u.1.val; omega, h1, h2.symm⟩)
  · have hle : u.1.val ≤ (dcellUid m n u.2).val := not_lt.mp h
    obtain ⟨h1, h2⟩ := dcellOutsideNeighbor_of_le hle
    exact Or.inr (Or.inl ⟨by change u.1.val < (dcellOutsideNeighbor u).1.val; omega, h2.symm, h1⟩)

/-- `dcellOutsideNeighbor` is an involution on `DCellVertex (m + 1) n`. -/
@[simp] theorem dcellOutsideNeighbor_dcellOutsideNeighbor {m n : ℕ}
    (u : DCellVertex (m + 1) n) :
    dcellOutsideNeighbor (dcellOutsideNeighbor u) = u := by
  by_cases h : (dcellUid m n u.2).val < u.1.val
  · obtain ⟨h1, h2⟩ := dcellOutsideNeighbor_of_lt h
    have hle : (dcellOutsideNeighbor u).1.val ≤ (dcellUid m n (dcellOutsideNeighbor u).2).val := by
      omega
    obtain ⟨h3, h4⟩ := dcellOutsideNeighbor_of_le hle
    apply Prod.ext
    · apply Fin.ext; omega
    · apply (dcellUid m n).injective
      apply Fin.ext; omega
  · have hle : u.1.val ≤ (dcellUid m n u.2).val := not_lt.mp h
    obtain ⟨h1, h2⟩ := dcellOutsideNeighbor_of_le hle
    have hlt : (dcellUid m n (dcellOutsideNeighbor u).2).val < (dcellOutsideNeighbor u).1.val := by
      omega
    obtain ⟨h3, h4⟩ := dcellOutsideNeighbor_of_lt hlt
    apply Prod.ext
    · apply Fin.ext; omega
    · apply (dcellUid m n).injective
      apply Fin.ext; omega

/-- `dcellOutsideNeighbor` is involutive. -/
theorem dcellOutsideNeighbor_involutive (m n : ℕ) :
    Function.Involutive (@dcellOutsideNeighbor m n) :=
  dcellOutsideNeighbor_dcellOutsideNeighbor

/-- `dcellOutsideNeighbor` is injective. -/
theorem dcellOutsideNeighbor_injective (m n : ℕ) :
    Function.Injective (@dcellOutsideNeighbor m n) :=
  (dcellOutsideNeighbor_involutive m n).injective

/-- For vertices in distinct level-$m$ subcells, adjacency in `dcellGraph (m + 1) n` holds
if and only if `v = dcellOutsideNeighbor u`. -/
theorem dcellGraph_adj_of_fst_ne_iff {m n : ℕ} {u v : DCellVertex (m + 1) n}
    (h : u.1 ≠ v.1) :
    (dcellGraph (m + 1) n).Adj u v ↔ v = dcellOutsideNeighbor u := by
  constructor
  · intro hadj
    rw [dcellGraph_succ_adj] at hadj
    rcases hadj with ⟨heq, _⟩ | ⟨hlt, h1, h2⟩ | ⟨hlt, h1, h2⟩
    · exact absurd heq h
    · have hle : u.1.val ≤ (dcellUid m n u.2).val := by
        have : u.1.val < v.1.val := hlt
        omega
      obtain ⟨h3, h4⟩ := dcellOutsideNeighbor_of_le hle
      apply Prod.ext
      · apply Fin.ext; omega
      · apply (dcellUid m n).injective
        apply Fin.ext; omega
    · have hlt' : (dcellUid m n u.2).val < u.1.val := by
        have : v.1.val < u.1.val := hlt
        omega
      obtain ⟨h3, h4⟩ := dcellOutsideNeighbor_of_lt hlt'
      apply Prod.ext
      · apply Fin.ext; omega
      · apply (dcellUid m n).injective
        apply Fin.ext; omega
  · rintro rfl
    exact dcellOutsideNeighbor_adj u

/-- Between any two distinct level-$m$ subcells $D^i_{m, n}$ and $D^j_{m, n}$, there is a unique
cross-subcell edge in $D_{m + 1, n}$. -/
theorem existsUnique_crossEdge_dcellGraph {m n : ℕ}
    {i j : Fin (dcellOrder m n + 1)} (hij : i ≠ j) :
    ∃! p : DCellVertex (m + 1) n × DCellVertex (m + 1) n,
      p.1.1 = i ∧ p.2.1 = j ∧ (dcellGraph (m + 1) n).Adj p.1 p.2 := by
  have hlt_case : ∀ {i j : Fin (dcellOrder m n + 1)}, i < j →
      ∃! p : DCellVertex (m + 1) n × DCellVertex (m + 1) n,
        p.1.1 = i ∧ p.2.1 = j ∧ (dcellGraph (m + 1) n).Adj p.1 p.2 := by
    intro i j hlt
    have hj_le : j.val ≤ dcellOrder m n := Nat.le_of_lt_succ j.isLt
    have hi_lt : i.val < dcellOrder m n := lt_of_lt_of_le hlt hj_le
    let u : DCellVertex (m + 1) n := (i, (dcellUid m n).symm ⟨j.val - 1, by omega⟩)
    let v : DCellVertex (m + 1) n := (j, (dcellUid m n).symm ⟨i.val, hi_lt⟩)
    refine ⟨(u, v), ⟨rfl, rfl, ?_⟩, ?_⟩
    · rw [dcellGraph_succ_adj]
      refine Or.inr (Or.inl ⟨hlt, ?_, ?_⟩)
      · dsimp only [u, v]; simp only [Equiv.apply_symm_apply]
      · dsimp only [u, v]; simp only [Equiv.apply_symm_apply]; omega
    · rintro ⟨a, b⟩ ⟨ha, hb, hadj⟩
      dsimp only at ha hb hadj
      rw [dcellGraph_succ_adj] at hadj
      rcases hadj with ⟨heq, _⟩ | ⟨_, h2, h3⟩ | ⟨h1, _, _⟩
      · exact absurd (ha.symm.trans (heq.trans hb)) (ne_of_lt hlt)
      · have ha' : a.1.val = i.val := congrArg Fin.val ha
        have hb' : b.1.val = j.val := congrArg Fin.val hb
        refine Prod.ext (Prod.ext ha ?_) (Prod.ext hb ?_)
        · apply (dcellUid m n).injective; apply Fin.ext
          dsimp only [u]; simp only [Equiv.apply_symm_apply]; omega
        · apply (dcellUid m n).injective; apply Fin.ext
          dsimp only [v]; simp only [Equiv.apply_symm_apply]; omega
      · exact absurd (lt_trans hlt (by rwa [← ha, ← hb])) (lt_irrefl _)
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact hlt_case hlt
  · obtain ⟨⟨v, u⟩, ⟨hv, hu, hvu⟩, huniq⟩ := hlt_case hlt
    refine ⟨(u, v), ⟨hu, hv, hvu.symm⟩, ?_⟩
    rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
    have hpair := huniq (b, a) ⟨hb, ha, hab.symm⟩
    exact Prod.ext (congrArg Prod.snd hpair) (congrArg Prod.fst hpair)

/-- Distinct vertices in the same level-$m$ subcell have outside neighbors in distinct
level-$m$ subcells. -/
theorem dcellOutsideNeighbor_inj_fst_on_subcell {m n : ℕ}
    {u v : DCellVertex (m + 1) n} (huv : u.1 = v.1)
    (hout : (dcellOutsideNeighbor u).1 = (dcellOutsideNeighbor v).1) :
    u = v := by
  have hij : u.1 ≠ (dcellOutsideNeighbor u).1 := (dcellOutsideNeighbor_fst_ne u).symm
  obtain ⟨p, _, hp_uniq⟩ := existsUnique_crossEdge_dcellGraph hij
  have hu_eq : (u, dcellOutsideNeighbor u) = p :=
    hp_uniq (u, dcellOutsideNeighbor u) ⟨rfl, rfl, dcellOutsideNeighbor_adj u⟩
  have hv_eq : (v, dcellOutsideNeighbor v) = p :=
    hp_uniq (v, dcellOutsideNeighbor v) ⟨huv.symm, hout.symm, dcellOutsideNeighbor_adj v⟩
  exact congrArg Prod.fst (hu_eq.trans hv_eq.symm)

/-- Every vertex of $D_{m, n}$ ($n \ge 1$) has degree $m + n - 1$. -/
theorem degree_dcellGraph {m n : ℕ} (hn : 1 ≤ n) (u : DCellVertex m n) :
    (dcellGraph m n).degree u = m + n - 1 := by
  induction m with
  | zero =>
    have hnb : (dcellGraph 0 n).neighborFinset u = Finset.univ.erase u := by
      ext v
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
      rw [dcellGraph_zero]
      exact ne_comm
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_erase_of_mem
      (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin, Nat.zero_add]
  | succ m ih =>
    let f : DCellVertex m n ↪ DCellVertex (m + 1) n :=
      ⟨fun w => (u.1, w), fun _ _ h => (Prod.mk.inj h).2⟩
    let inner : Finset (DCellVertex (m + 1) n) :=
      ((dcellGraph m n).neighborFinset u.2).map f
    have hnotmem : dcellOutsideNeighbor u ∉ inner := by
      simp only [inner, Finset.mem_map, f, not_exists, not_and]
      intro w _ heq
      exact dcellOutsideNeighbor_fst_ne u (congrArg Prod.fst heq).symm
    have hnb : (dcellGraph (m + 1) n).neighborFinset u =
        insert (dcellOutsideNeighbor u) inner := by
      ext v
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, inner, Finset.mem_map, f]
      by_cases h1 : u.1 = v.1
      · constructor
        · intro hadj
          rw [dcellGraph_succ_adj] at hadj
          rcases hadj with ⟨_, h2⟩ | ⟨hlt, _, _⟩ | ⟨hlt, _, _⟩
          · exact Or.inr ⟨v.2, h2, Prod.ext h1 rfl⟩
          · exact absurd h1 (ne_of_lt hlt)
          · exact absurd h1.symm (ne_of_lt hlt)
        · rintro (rfl | ⟨w, hw, rfl⟩)
          · exact absurd h1 (dcellOutsideNeighbor_fst_ne u).symm
          · rw [dcellGraph_succ_adj]
            exact Or.inl ⟨rfl, hw⟩
      · rw [dcellGraph_adj_of_fst_ne_iff h1]
        constructor
        · intro hv; exact Or.inl hv
        · rintro (rfl | ⟨w, _, rfl⟩)
          · rfl
          · exact absurd rfl h1
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_insert_of_notMem hnotmem,
      Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree, ih u.2]
    omega

/-- For $n \ge 1$, the DCell graph $D_{m, n}$ is $(m + n - 1)$-regular. -/
theorem isRegularOfDegree_dcellGraph {m n : ℕ} (hn : 1 ≤ n) :
    (dcellGraph m n).IsRegularOfDegree (m + n - 1) :=
  fun u => degree_dcellGraph hn u

end Graph

/-! ### 4. Vertex Connectivity -/

section Connectivity

private theorem dcell_subcell_reachable {m n : ℕ}
    (ih : (dcellGraph m n).IsVertexConnected ((m + n - 1 : ℕ) : ℕ∞))
    {S : Set (DCellVertex (m + 1) n)} {i : Fin (dcellOrder m n + 1)}
    (hSi : (S ∩ dcellSubcell m n i).ncard < m + n - 1)
    {u v : DCellVertex (m + 1) n} (hu : u ∈ dcellSubcell m n i) (hv : v ∈ dcellSubcell m n i)
    (huS : u ∉ S) (hvS : v ∉ S) :
    ((dcellGraph (m + 1) n).induce Sᶜ).Reachable ⟨u, huS⟩ ⟨v, hvS⟩ := by
  let T : Set (DCellVertex m n) := {w | (i, w) ∈ S}
  have hT_eq : (fun w : DCellVertex m n => (i, w)) '' T = S ∩ dcellSubcell m n i := by
    ext ⟨j, w⟩
    simp only [Set.mem_image, T, Set.mem_inter_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨w', hw', rfl, rfl⟩
      exact ⟨hw', rfl⟩
    · rintro ⟨hwS, rfl⟩
      exact ⟨w, hwS, rfl, rfl⟩
  have hT_card : T.encard < ((m + n - 1 : ℕ) : ℕ∞) := by
    have hinj : Function.Injective (fun w : DCellVertex m n => (i, w)) :=
      fun _ _ h => (Prod.mk.inj h).2
    have hnc : T.ncard = (S ∩ dcellSubcell m n i).ncard := by
      rw [← hT_eq, Set.ncard_image_of_injective T hinj]
    rw [← Set.Finite.cast_ncard_eq (Set.toFinite T), hnc]
    exact_mod_cast hSi
  have hpre := (SimpleGraph.isVertexConnected_iff.mp ih).2 hT_card
  have huT : u.2 ∉ T := by
    intro hmem
    have : (i, u.2) = u := Prod.ext hu.symm rfl
    exact huS (this ▸ hmem)
  have hvT : v.2 ∉ T := by
    intro hmem
    have : (i, v.2) = v := Prod.ext hv.symm rfl
    exact hvS (this ▸ hmem)
  obtain ⟨p⟩ := hpre ⟨u.2, huT⟩ ⟨v.2, hvT⟩
  let f : ((dcellGraph m n).induce Tᶜ) →g ((dcellGraph (m + 1) n).induce Sᶜ) :=
    { toFun := fun x => ⟨(i, x.val), x.property⟩
      map_rel' := by
        intro a b hab
        change (dcellGraph (m + 1) n).Adj (i, a.val) (i, b.val)
        rw [dcellGraph_succ_adj]
        exact Or.inl ⟨rfl, hab⟩ }
  have hreach := p.map f
  have hsrc : f ⟨u.2, huT⟩ = ⟨u, huS⟩ := Subtype.ext (Prod.ext hu.symm rfl)
  have hdst : f ⟨v.2, hvT⟩ = ⟨v, hvS⟩ := Subtype.ext (Prod.ext hv.symm rfl)
  exact ⟨hsrc ▸ hdst ▸ hreach⟩

private theorem dcell_exists_intact_subcell {m n : ℕ}
    {S : Set (DCellVertex (m + 1) n)}
    (hS : S.ncard < dcellOrder m n + 1) :
    ∃ k : Fin (dcellOrder m n + 1), Disjoint S (dcellSubcell m n k) := by
  have himg : (Prod.fst '' S).ncard ≤ S.ncard := Set.ncard_image_le (Set.toFinite S)
  have hlt : (Prod.fst '' S).ncard < (Set.univ : Set (Fin (dcellOrder m n + 1))).ncard := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact lt_of_le_of_lt himg hS
  have hne : Prod.fst '' S ≠ Set.univ := fun heq => by rw [heq] at hlt; exact lt_irrefl _ hlt
  obtain ⟨k, hk⟩ : ∃ k, k ∉ Prod.fst '' S := by
    by_contra hall
    push Not at hall
    exact hne (Set.eq_univ_of_forall hall)
  refine ⟨k, Set.disjoint_left.mpr ?_⟩
  intro x hxS hxk
  exact hk ⟨x, hxS, hxk⟩

private theorem dcell_exists_escape_to_intact {m n : ℕ}
    {S : Set (DCellVertex (m + 1) n)}
    (hS : S.ncard < dcellOrder m n)
    (i : Fin (dcellOrder m n + 1)) :
    ∃ x ∈ dcellSubcell m n i,
      x ∉ S ∧ Disjoint S (dcellSubcell m n (dcellOutsideNeighbor x).1) := by
  classical
  let A : Set (DCellVertex (m + 1) n) := S ∩ dcellSubcell m n i
  let B : Set (DCellVertex (m + 1) n) :=
    {x ∈ dcellSubcell m n i | (dcellOutsideNeighbor x).1 ∈ Prod.fst '' (S \ dcellSubcell m n i)}
  have hB_le : B.ncard ≤ (S \ dcellSubcell m n i).ncard := by
    have hB_le_img : B.ncard ≤ (Prod.fst '' (S \ dcellSubcell m n i)).ncard := by
      rw [Set.ncard_eq_toFinset_card' B, Set.ncard_eq_toFinset_card' (Prod.fst '' _)]
      refine Finset.card_le_card_of_injOn (fun x => (dcellOutsideNeighbor x).1) ?_ ?_
      · intro x hx
        simp only [Finset.mem_coe, Set.mem_toFinset] at hx ⊢
        exact hx.2
      · intro x hx y hy hxy
        simp only [Finset.mem_coe, Set.mem_toFinset] at hx hy
        exact dcellOutsideNeighbor_inj_fst_on_subcell (hx.1.trans hy.1.symm) hxy
    exact le_trans hB_le_img (Set.ncard_image_le (Set.toFinite _))
  have hsplit : A.ncard + (S \ dcellSubcell m n i).ncard = S.ncard := by
    have hdisj : Disjoint A (S \ dcellSubcell m n i) := by
      rw [Set.disjoint_left]
      intro _ h1 h2
      exact h2.2 h1.2
    rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
    congr 1
    exact Set.inter_union_sdiff S (dcellSubcell m n i)
  have hAB_lt : (A ∪ B).ncard < (dcellSubcell m n i).ncard := by
    rw [ncard_dcellSubcell]
    calc (A ∪ B).ncard
        ≤ A.ncard + B.ncard := Set.ncard_union_le A B
      _ ≤ A.ncard + (S \ dcellSubcell m n i).ncard := Nat.add_le_add_left hB_le _
      _ = S.ncard := hsplit
      _ < dcellOrder m n := hS
  have hAB_sub : A ∪ B ⊆ dcellSubcell m n i :=
    Set.union_subset Set.inter_subset_right (fun _ hx => hx.1)
  have hssub : A ∪ B ⊂ dcellSubcell m n i := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨hAB_sub, fun heq => ?_⟩
    rw [heq] at hAB_lt
    exact lt_irrefl _ hAB_lt
  obtain ⟨x, hxC, hxAB⟩ := Set.exists_of_ssubset hssub
  refine ⟨x, hxC, fun hxS => hxAB (Or.inl ⟨hxS, hxC⟩), Set.disjoint_left.mpr ?_⟩
  intro y hyS hyk
  have hy_notC : y ∉ dcellSubcell m n i := by
    intro hyi
    exact dcellOutsideNeighbor_fst_ne x (hyk.symm.trans (hyi.trans hxC.symm))
  exact hxAB (Or.inr ⟨hxC, ⟨y, ⟨hyS, hy_notC⟩, hyk⟩⟩)

/-- For $n \ge 2$, the DCell graph $D_{m, n}$ is $(m + n - 1)$-vertex-connected. -/
theorem isVertexConnected_dcellGraph {m n : ℕ} (hn : 2 ≤ n) :
    (dcellGraph m n).IsVertexConnected ((m + n - 1 : ℕ) : ℕ∞) := by
  induction m with
  | zero =>
    rw [dcellGraph_zero, SimpleGraph.isVertexConnected_top_iff, enatCard_dcellVertex,
      dcellOrder_zero]
    have h : (0 + n - 1) + 1 = n := by omega
    exact_mod_cast h.le
  | succ m ih =>
    have hmn_eq : m + 1 + n - 1 = m + n := by omega
    rw [hmn_eq, SimpleGraph.isVertexConnected_iff]
    have ht_ge : m + n ≤ dcellOrder m n := add_le_dcellOrder hn
    have ht_two : 2 ≤ dcellOrder m n := dcellOrder_ge_two hn
    constructor
    · rw [enatCard_dcellVertex, dcellOrder_succ]
      have hcard : m + n + 1 ≤ dcellOrder m n * (dcellOrder m n + 1) := by
        have h1 : 2 * (dcellOrder m n + 1) ≤ dcellOrder m n * (dcellOrder m n + 1) :=
          Nat.mul_le_mul_right _ ht_two
        omega
      exact_mod_cast hcard
    · intro S hS_encard
      have hS_ncard : S.ncard < m + n := by
        rw [← Set.Finite.cast_ncard_eq (Set.toFinite S)] at hS_encard
        exact_mod_cast hS_encard
      have hS_lt_t : S.ncard < dcellOrder m n := lt_of_lt_of_le hS_ncard ht_ge
      obtain ⟨k₀, hk₀⟩ := dcell_exists_intact_subcell (lt_trans hS_lt_t (Nat.lt_succ_self _))
      let r : DCellVertex (m + 1) n := (k₀, dcellZero m n (by omega))
      have hrC : r ∈ dcellSubcell m n k₀ := rfl
      have hrS : r ∉ S := Set.disjoint_right.mp hk₀ hrC
      have hmn1_pos : 0 < m + n - 1 := by omega
      have h_intact_reach : ∀ {k : Fin (dcellOrder m n + 1)},
          Disjoint S (dcellSubcell m n k) →
          ∀ {w : DCellVertex (m + 1) n}, w ∈ dcellSubcell m n k →
          (hwS : w ∉ S) →
          ((dcellGraph (m + 1) n).induce Sᶜ).Reachable ⟨w, hwS⟩ ⟨r, hrS⟩ := by
        intro k hk w hwC hwS
        have hSk_zero : (S ∩ dcellSubcell m n k).ncard = 0 := by
          rw [Set.disjoint_iff_inter_eq_empty.mp hk, Set.ncard_empty]
        by_cases hkk₀ : k = k₀
        · subst hkk₀
          exact dcell_subcell_reachable ih (by omega) hwC hrC hwS hrS
        · obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, _⟩ := existsUnique_crossEdge_dcellGraph hkk₀
          have haS : a ∉ S := Set.disjoint_right.mp hk ha
          have hbS : b ∉ S := Set.disjoint_right.mp hk₀ hb
          have hSk₀_zero : (S ∩ dcellSubcell m n k₀).ncard = 0 := by
            rw [Set.disjoint_iff_inter_eq_empty.mp hk₀, Set.ncard_empty]
          have h1 := dcell_subcell_reachable ih (by omega) hwC ha hwS haS
          have h2 : ((dcellGraph (m + 1) n).induce Sᶜ).Reachable ⟨a, haS⟩ ⟨b, hbS⟩ :=
            SimpleGraph.Adj.reachable hab
          have h3 := dcell_subcell_reachable ih (by omega) hb hrC hbS hrS
          exact (h1.trans h2).trans h3
      have h_all_reach : ∀ x : ↥Sᶜ,
          ((dcellGraph (m + 1) n).induce Sᶜ).Reachable x ⟨r, hrS⟩ := by
        rintro ⟨u, huS⟩
        let i := u.1
        have huC : u ∈ dcellSubcell m n i := rfl
        by_cases hgood : (S ∩ dcellSubcell m n i).ncard < m + n - 1
        · obtain ⟨x, hxC, hxS, hx_intact⟩ := dcell_exists_escape_to_intact hS_lt_t i
          have houtS : dcellOutsideNeighbor x ∉ S :=
            Set.disjoint_right.mp hx_intact rfl
          have h1 := dcell_subcell_reachable ih hgood huC hxC huS hxS
          have h2 : ((dcellGraph (m + 1) n).induce Sᶜ).Reachable
              ⟨x, hxS⟩ ⟨dcellOutsideNeighbor x, houtS⟩ :=
            SimpleGraph.Adj.reachable (dcellOutsideNeighbor_adj x)
          have h3 := h_intact_reach hx_intact rfl houtS
          exact (h1.trans h2).trans h3
        · have hS_le : S.ncard ≤ (S ∩ dcellSubcell m n i).ncard := by omega
          have hS_eq : S ∩ dcellSubcell m n i = S :=
            Set.eq_of_subset_of_ncard_le Set.inter_subset_left hS_le (Set.toFinite S)
          have hS_sub : S ⊆ dcellSubcell m n i := by
            rw [← hS_eq]
            exact Set.inter_subset_right
          have hout_disj : Disjoint S (dcellSubcell m n (dcellOutsideNeighbor u).1) :=
            Set.disjoint_of_subset_left hS_sub
              (dcellSubcell_disjoint (dcellOutsideNeighbor_fst_ne u).symm)
          have houtS : dcellOutsideNeighbor u ∉ S := Set.disjoint_right.mp hout_disj rfl
          have h1 : ((dcellGraph (m + 1) n).induce Sᶜ).Reachable
              ⟨u, huS⟩ ⟨dcellOutsideNeighbor u, houtS⟩ :=
            SimpleGraph.Adj.reachable (dcellOutsideNeighbor_adj u)
          have h2 := h_intact_reach hout_disj rfl houtS
          exact h1.trans h2
      intro x y
      exact (h_all_reach x).trans (h_all_reach y).symm

/-- For $n \ge 2$, the DCell graph $D_{m, n}$ is connected. -/
theorem connected_dcellGraph {m n : ℕ} (hn : 2 ≤ n) :
    (dcellGraph m n).Connected :=
  (isVertexConnected_dcellGraph hn).connected (Nat.cast_ne_zero.mpr (by omega))

/-- Exact vertex connectivity of the DCell graph: $\kappa(D_{m, n}) = m + n - 1$ for $n \ge 2$. -/
theorem vertexConnectivity_dcellGraph {m n : ℕ} (hn : 2 ≤ n) :
    (dcellGraph m n).vertexConnectivity = ((m + n - 1 : ℕ) : ℕ∞) := by
  have : Nonempty (DCellVertex m n) := nonempty_dcellVertex (by omega)
  have : Nontrivial (DCellVertex m n) := nontrivial_dcellVertex hn
  apply le_antisymm
  · calc (dcellGraph m n).vertexConnectivity
        ≤ (dcellGraph m n).edgeConnectivity := SimpleGraph.vertexConnectivity_le_edgeConnectivity
      _ ≤ (dcellGraph m n).degree (dcellZero m n (by omega)) :=
          SimpleGraph.edgeConnectivity_le_degree _
      _ = ((m + n - 1 : ℕ) : ℕ∞) := by rw [degree_dcellGraph (by omega)]
  · exact (SimpleGraph.isVertexConnected_iff_le_vertexConnectivity (m + n - 1)).mp
      (isVertexConnected_dcellGraph hn)

end Connectivity

/-! ### 5. Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness for $D_{0, 3} \cong K_3$: $2$-regular with vertex connectivity $2$. -/
theorem dcellGraph_zero_three_witness :
    (dcellGraph 0 3).IsRegularOfDegree 2 ∧ (dcellGraph 0 3).vertexConnectivity = 2 :=
  ⟨isRegularOfDegree_dcellGraph (m := 0) (n := 3) (by omega),
   by simpa using vertexConnectivity_dcellGraph (m := 0) (n := 3) (by omega)⟩

/-- Non-vacuity witness for $D_{1, 2}$: $6$ vertices, $2$-regular, with vertex connectivity $2$. -/
theorem dcellGraph_one_two_witness :
    Fintype.card (DCellVertex 1 2) = 6 ∧
    (dcellGraph 1 2).IsRegularOfDegree 2 ∧
    (dcellGraph 1 2).vertexConnectivity = 2 :=
  ⟨by rw [card_dcellVertex]; rfl,
   isRegularOfDegree_dcellGraph (m := 1) (n := 2) (by omega),
   by simpa using vertexConnectivity_dcellGraph (m := 1) (n := 2) (by omega)⟩

end Witnesses

end SimpleGraph
