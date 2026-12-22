module

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Combinatorics.OrderPolytope.Basic
public import PaperLib.Order.Extension.LinearExtension
public import PaperLib.Order.UpperLower.Antichain

import Mathlib.Tactic.Positivity

/-!
# Chain Polytopes, Stanley's Transfer Map, Chain-Order Polytopes, and the Poset $X$

This module develops Stanley's chain polytope $\mathcal{C}(P)$ and piecewise-linear transfer map
$\phi : \mathcal{O}(P) \to \mathcal{C}(P)$, the chain-order polytopes $\mathcal{O}_I(P)$
interpolating between $\mathcal{O}(P)$ and $\mathcal{C}(P)$ along an order ideal $I$, and the
five-element poset $X$ governing unimodular equivalence and face-vector inequalities between
$\mathcal{O}(P)$ and $\mathcal{C}(P)$.

## Main declarations

- `Order.chainPolytope`, `Order.convex_chainPolytope`, `Order.isCompact_chainPolytope`,
  `Order.isConvexPolyhedron_chainPolytope`, `Order.isCompactPolyhedron_chainPolytope`,
  `Order.isPolytope_chainPolytope`: $\mathcal{C}(P) \subseteq \mathbb{R}^P$ and its convexity,
  compactness, polyhedrality, and polytopality.
- `Order.Antichain.charVec`, `Order.stanleyTransfer`, `Order.stanleyTransferInv`,
  `Order.stanleyTransfer_stanleyTransferInv`, `Order.stanleyTransferInv_stanleyTransfer`,
  `Order.chainPolytope_eq_convexHull`, `Order.extremePoints_chainPolytope`,
  `Order.Antichain.equivExtremePointsChainPolytope`,
  `Order.card_extremePoints_orderPolytope_eq_chainPolytope`: antichain indicator vectors, Stanley's
  transfer bijection, the vertex characterization of $\mathcal{C}(P)$, and vertex-count equality.
- `Order.isPolytope_orderPolytope`, `Order.isCompactPolyhedron_orderPolytope`,
  `Order.affineDim_orderPolytope`, `Order.affineDim_chainPolytope`: polytopality and full
  dimensionality of $\mathcal{O}(P)$ and $\mathcal{C}(P)$.
- `Order.chainOrderPolytope`, `Order.chainOrderPolytope_bot`, `Order.chainOrderPolytope_top`,
  `Order.isConvexPolyhedron_chainOrderPolytope`, `Order.isCompact_chainOrderPolytope`,
  `Order.isCompactPolyhedron_chainOrderPolytope`, `Order.isPolytope_chainOrderPolytope`,
  `Order.exists_mem_interior_chainOrderPolytope`, `Order.affineDim_chainOrderPolytope`:
  chain-order polytopes $\mathcal{O}_I(P)$, boundary identities, compactness, polytopality, and
  full dimensionality.
- `Order.image_orderPolytope_orderIso`, `Order.image_chainPolytope_orderIso`,
  `Order.image_chainOrderPolytope_orderIso`: transport under order isomorphisms.
- `Order.PosetX`, `Order.ContainsPosetX`, `Order.containsPosetX_iff_exists`,
  `Order.containsPosetX_posetX`, `Order.not_containsPosetX_linearOrder`,
  `Order.ContainsPosetX.five_le_card`, `Order.ContainsPosetX.of_orderEmbedding`,
  `Order.ContainsPosetX.withBot`: the five-element poset $X$ and induced-subposet containment.
-/

@[expose] public section

open Set Finset

namespace Order

/-! ### Chain polytope -/

section ChainPolytope

variable (P : Type*) [LE P]

/-- The chain polytope $\mathcal{C}(P)$ of a type with a relation `≤`: the set of nonnegative
functions $x : P \to \mathbb{R}_{\ge 0}$ whose sum along every finite chain $K \subseteq P$ is at
most $1$. -/
def chainPolytope : Set (P → ℝ) :=
  {x | (∀ p, 0 ≤ x p) ∧ ∀ K : Finset P, IsChain (· ≤ ·) (K : Set P) → ∑ p ∈ K, x p ≤ 1}

/-- Definitional characterization of `Order.chainPolytope`. -/
theorem chainPolytope_def :
    chainPolytope P =
      {x | (∀ p, 0 ≤ x p) ∧ ∀ K : Finset P, IsChain (· ≤ ·) (K : Set P) → ∑ p ∈ K, x p ≤ 1} := rfl

variable {P} in
@[simp, grind =] lemma mem_chainPolytope {x : P → ℝ} :
    x ∈ chainPolytope P ↔
      (∀ p, 0 ≤ x p) ∧ ∀ K : Finset P, IsChain (· ≤ ·) (K : Set P) → ∑ p ∈ K, x p ≤ 1 := Iff.rfl

/-- The zero vector lies in `Order.chainPolytope P`. -/
theorem zero_mem_chainPolytope : (0 : P → ℝ) ∈ chainPolytope P :=
  ⟨fun _ ↦ le_rfl, fun _ _ ↦ by simp⟩

/-- The chain polytope `Order.chainPolytope P` is nonempty. -/
theorem chainPolytope_nonempty : (chainPolytope P).Nonempty := ⟨0, zero_mem_chainPolytope P⟩

/-- The chain polytope `Order.chainPolytope P` is a convex subset of `P → ℝ`. -/
theorem convex_chainPolytope : Convex ℝ (chainPolytope P) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun p ↦ add_nonneg (mul_nonneg ha (hx.1 p)) (mul_nonneg hb (hy.1 p)), fun K hK ↦ ?_⟩
  calc
    ∑ p ∈ K, (a • x + b • y) p = a * ∑ p ∈ K, x p + b * ∑ p ∈ K, y p := by
      simp [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ a * 1 + b * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left (hx.2 K hK) ha)
        (mul_le_mul_of_nonneg_left (hy.2 K hK) hb)
    _ = 1 := by linarith

/-- Every point of `Order.chainPolytope P` lies in the unit cube `[0, 1]^P`. -/
theorem chainPolytope_subset_unitCube :
    chainPolytope P ⊆ Set.pi Set.univ fun _ : P ↦ Set.Icc (0 : ℝ) 1 :=
  fun _ hx p _ ↦ ⟨hx.1 p, by simpa using hx.2 {p} (by simp)⟩

/-- Non-tautology witness on `Fin 2`: the all-ones vector has chain sum `2 > 1` on `{0, 1}` and
therefore does not belong to `Order.chainPolytope (Fin 2)`. -/
theorem not_mem_chainPolytope_fin_two : (fun _ : Fin 2 ↦ (1 : ℝ)) ∉ chainPolytope (Fin 2) := by
  intro hx
  have hle := hx.2 Finset.univ fun i _ j _ _ ↦ le_total i j
  norm_num at hle

end ChainPolytope

private def clmSubConst {P : Type*} (f : StrongDual ℝ (P → ℝ)) (c : ℝ) : (P → ℝ) →ᴬ[ℝ] ℝ where
  toFun x := f x - c
  linear := f.toLinearMap
  map_vadd' _ _ := by simp only [vadd_eq_add, map_add, ContinuousLinearMap.coe_coe]; ring
  cont := f.continuous.sub continuous_const

private lemma isConvexPolyhedron_forall_le {P ι : Type*} [Finite ι]
    (f : ι → StrongDual ℝ (P → ℝ)) (c : ι → ℝ) :
    TauCeti.IsConvexPolyhedron {x : P → ℝ | ∀ i, f i x ≤ c i} := by
  convert TauCeti.isConvexPolyhedron_setOf_forall (fun i ↦ clmSubConst (f i) (c i)) using 1
  ext x
  exact forall_congr' fun i ↦ (sub_nonpos (a := f i x) (b := c i)).symm

private abbrev coordDual {P : Type*} (p : P) : StrongDual ℝ (P → ℝ) :=
  ContinuousLinearMap.proj (R := ℝ) p

section ChainPolytopePolyhedral

variable (P : Type*) [LE P] [Finite P]

/-- For a finite type `P` with `≤`, `Order.chainPolytope P` is a convex polyhedron. -/
theorem isConvexPolyhedron_chainPolytope : TauCeti.IsConvexPolyhedron (chainPolytope P) := by
  have := Fintype.ofFinite P
  have h1 := isConvexPolyhedron_forall_le (fun p : P ↦ -coordDual p) (fun _ ↦ 0)
  have h2 := isConvexPolyhedron_forall_le
    (fun K : {K : Finset P // IsChain (· ≤ ·) (K : Set P)} ↦ ∑ p ∈ K.val, coordDual p) (fun _ ↦ 1)
  convert h1.inter h2 using 1
  ext x
  simp only [mem_chainPolytope, Set.mem_inter_iff, Set.mem_ofPred_eq, neg_apply,
    ContinuousLinearMap.proj_apply, neg_nonpos, Subtype.forall, FunLike.coe_sum, Finset.sum_apply]

/-- For a finite type `P` with `≤`, `Order.chainPolytope P` is compact. -/
theorem isCompact_chainPolytope : IsCompact (chainPolytope P) :=
  (isCompact_univ_pi fun _ : P ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    (isConvexPolyhedron_chainPolytope P).isClosed (chainPolytope_subset_unitCube P)

/-- For a finite type `P` with `≤`, `Order.chainPolytope P` is a compact convex polyhedron. -/
theorem isCompactPolyhedron_chainPolytope : Convex.IsCompactPolyhedron (chainPolytope P) :=
  ⟨chainPolytope_nonempty P, isCompact_chainPolytope P, isConvexPolyhedron_chainPolytope P⟩

/-- For a finite type `P` with `≤`, `Order.chainPolytope P` is a convex polytope. -/
theorem isPolytope_chainPolytope : Convex.IsPolytope (chainPolytope P) := by
  have := Fintype.ofFinite P
  exact (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
    (isCompactPolyhedron_chainPolytope P)).2

/-- For a finite type `P` with `≤`, `Order.orderPolytope P` is a convex polyhedron. -/
theorem isConvexPolyhedron_orderPolytope : TauCeti.IsConvexPolyhedron (orderPolytope P) := by
  have h1 := isConvexPolyhedron_forall_le (fun p : P ↦ -coordDual p) (fun _ ↦ 0)
  have h2 := isConvexPolyhedron_forall_le (fun p : P ↦ coordDual p) (fun _ ↦ 1)
  have h3 := isConvexPolyhedron_forall_le
    (fun pq : {pq : P × P // pq.1 ≤ pq.2} ↦ coordDual pq.val.1 - coordDual pq.val.2) (fun _ ↦ 0)
  convert (h1.inter h2).inter h3 using 1
  ext x
  simp only [mem_orderPolytope, Set.mem_inter_iff, Set.mem_ofPred_eq, neg_apply, sub_apply,
    ContinuousLinearMap.proj_apply, neg_nonpos, sub_nonpos, Subtype.forall, Prod.forall,
    forall_and]

/-- For a finite type `P` with `≤`, `Order.orderPolytope P` is compact. -/
theorem isCompact_orderPolytope : IsCompact (orderPolytope P) :=
  (isCompact_univ_pi fun _ : P ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    (isConvexPolyhedron_orderPolytope P).isClosed fun _ hx p _ ↦ hx.1 p

/-- For a finite type `P` with `≤`, `Order.orderPolytope P` is a compact convex polyhedron. -/
theorem isCompactPolyhedron_orderPolytope : Convex.IsCompactPolyhedron (orderPolytope P) :=
  ⟨orderPolytope_nonempty P, isCompact_orderPolytope P, isConvexPolyhedron_orderPolytope P⟩

/-- For a finite type `P` with `≤`, `Order.orderPolytope P` is a convex polytope. -/
theorem isPolytope_orderPolytope : Convex.IsPolytope (orderPolytope P) := by
  have := Fintype.ofFinite P
  exact (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
    (isCompactPolyhedron_orderPolytope P)).2

end ChainPolytopePolyhedral

/-! ### Antichain indicator vectors -/

namespace Antichain

section CharVec

variable {P : Type*} [LE P]

/-- The `{0, 1}`-valued indicator vector of a bundled antichain `A : Order.Antichain P`. -/
noncomputable def charVec (A : Antichain P) : P → ℝ := Set.indicator (A : Set P) 1

/-- Definitional characterization of `Order.Antichain.charVec` as a `Set.indicator`. -/
theorem charVec_def (A : Antichain P) : A.charVec = Set.indicator (A : Set P) 1 := rfl

@[simp, grind =] lemma charVec_apply_of_mem {A : Antichain P} {p : P} (hp : p ∈ A) :
    A.charVec p = 1 := by simp [charVec_def, hp]

@[simp, grind =] lemma charVec_apply_of_notMem {A : Antichain P} {p : P} (hp : p ∉ A) :
    A.charVec p = 0 := by simp [charVec_def, hp]

/-- Distinct antichains have distinct indicator vectors. -/
theorem charVec_injective : Function.Injective (charVec (P := P)) := by
  intro A B hAB
  ext p
  have hp := congrFun hAB p
  by_cases hA : p ∈ A <;> by_cases hB : p ∈ B
  · exact iff_of_true hA hB
  · simp [hA, hB] at hp
  · simp [hA, hB] at hp
  · exact iff_of_false hA hB

/-- Every antichain indicator vector lies in `Order.chainPolytope P`. -/
theorem charVec_mem_chainPolytope (A : Antichain P) : A.charVec ∈ chainPolytope P := by
  classical
  refine ⟨fun p ↦ by by_cases hp : p ∈ A <;> simp [hp], fun K hK ↦ ?_⟩
  have hsub : (K.filter (· ∈ A)).card ≤ 1 := Finset.card_le_one.mpr fun p hp q hq ↦ by
    have hp' := Finset.mem_filter.mp hp; have hq' := Finset.mem_filter.mp hq
    by_contra hne
    exact (hK hp'.1 hq'.1 hne).elim (A.isAntichain hp'.2 hq'.2 hne)
      (A.isAntichain hq'.2 hp'.2 (Ne.symm hne))
  calc
    ∑ p ∈ K, A.charVec p = ∑ p ∈ K.filter (· ∈ A), (1 : ℝ) := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun p _ ↦ by by_cases hp : p ∈ A <;> simp [hp]
    _ = ((K.filter (· ∈ A)).card : ℝ) := by simp
    _ ≤ 1 := by exact_mod_cast hsub

/-- Every antichain indicator vector is an extreme point of `Order.chainPolytope P`. -/
theorem charVec_mem_extremePoints_chainPolytope (A : Antichain P) :
    A.charVec ∈ (chainPolytope P).extremePoints ℝ := by
  refine ⟨A.charVec_mem_chainPolytope, ?_⟩
  rintro x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hcomb⟩
  funext p
  have hp : a * x₁ p + b * x₂ p = A.charVec p := congrFun hcomb p
  have ⟨hx₁0, hx₁1⟩ : 0 ≤ x₁ p ∧ x₁ p ≤ 1 := chainPolytope_subset_unitCube P hx₁ p (Set.mem_univ p)
  have ⟨hx₂0, hx₂1⟩ : 0 ≤ x₂ p ∧ x₂ p ≤ 1 := chainPolytope_subset_unitCube P hx₂ p (Set.mem_univ p)
  by_cases hmem : p ∈ A
  · rw [charVec_apply_of_mem hmem] at hp ⊢; nlinarith
  · rw [charVec_apply_of_notMem hmem] at hp ⊢; nlinarith

end CharVec

end Antichain

/-! ### Stanley's transfer map and vertex characterization of $\mathcal{C}(P)$ -/

private lemma csSup_mem_of_finite {s : Set ℝ} (hfin : s.Finite) (hne : s.Nonempty) :
    sSup s ∈ s := by
  have hne' : hfin.toFinset.Nonempty := hfin.toFinset_nonempty.mpr hne
  let m := hfin.toFinset.max' hne'
  have hm : m ∈ s := hfin.mem_toFinset.mp (Finset.max'_mem _ hne')
  have hEq : sSup s = m := le_antisymm
    (csSup_le hne fun y hy ↦ Finset.le_max' _ y (hfin.mem_toFinset.mpr hy))
    (le_csSup hfin.bddAbove hm)
  exact hEq ▸ hm

private lemma exists_max_of_chain {P : Type*} [PartialOrder P] {K : Finset P}
    (hK : IsChain (· ≤ ·) (K : Set P)) (hKne : K.Nonempty) :
    ∃ m ∈ K, ∀ r ∈ K, r ≤ m := by
  obtain ⟨m, hmK, hmmax⟩ := K.exists_maximal hKne
  exact ⟨m, hmK, fun r hr ↦ by
    by_cases hrm : r = m
    · exact hrm ▸ le_rfl
    · exact (hK hr hmK hrm).elim id (hmmax hr)⟩

section StanleyTransfer

variable {P : Type*} [PartialOrder P]

/-- Stanley's transfer map $\phi : \mathbb{R}^P \to \mathbb{R}^P$, mapping $v \in \mathcal{O}(P)$
to $\phi(v)_p = v_p - \sup(\{0\} \cup \{v_r : r < p\})$ in $\mathcal{C}(P)$. -/
noncomputable def stanleyTransfer (v : P → ℝ) (p : P) : ℝ :=
  v p - sSup (insert (0 : ℝ) (v '' {r : P | r < p}))

/-- Definitional characterization of `Order.stanleyTransfer`. -/
theorem stanleyTransfer_def (v : P → ℝ) (p : P) :
    stanleyTransfer v p = v p - sSup (insert (0 : ℝ) (v '' {r : P | r < p})) := rfl

/-- The inverse Stanley transfer map $\psi : \mathbb{R}^P \to \mathbb{R}^P$, mapping
$x \in \mathcal{C}(P)$ to $\psi(x)_p = \sup \{ \sum_{r \in K} x_r : K \subseteq \{r \le p\}
\text{ finite chain}\}$. -/
noncomputable def stanleyTransferInv (x : P → ℝ) (p : P) : ℝ :=
  sSup ((fun K : Finset P ↦ ∑ r ∈ K, x r) ''
    {K : Finset P | IsChain (· ≤ ·) (K : Set P) ∧ ∀ r ∈ K, r ≤ p})

/-- Definitional characterization of `Order.stanleyTransferInv`. -/
theorem stanleyTransferInv_def (x : P → ℝ) (p : P) :
    stanleyTransferInv x p = sSup ((fun K : Finset P ↦ ∑ r ∈ K, x r) ''
      {K : Finset P | IsChain (· ≤ ·) (K : Set P) ∧ ∀ r ∈ K, r ≤ p}) := rfl

/-- Stanley's transfer map sends the indicator vector of an upper set `U` to the indicator vector
of its antichain of minimal elements `U.minimalAntichain`. -/
theorem stanleyTransfer_upperSet_charVec (U : UpperSet P) :
    stanleyTransfer U.charVec = U.minimalAntichain.charVec := by
  funext p; rw [stanleyTransfer_def]
  have h1 : ∀ y ∈ insert (0 : ℝ) (U.charVec '' {r : P | r < p}), y ≤ 1 := by
    rintro _ (rfl | ⟨r, _, rfl⟩); · exact zero_le_one
    · by_cases hr : r ∈ U <;> simp [hr]
  have hbdd : BddAbove (insert (0 : ℝ) (U.charVec '' {r : P | r < p})) := ⟨1, h1⟩
  by_cases hpU : p ∈ U
  · by_cases hmin : p ∈ U.minimalAntichain
    · have hsup : sSup (insert (0 : ℝ) (U.charVec '' {r : P | r < p})) = 0 :=
        le_antisymm (csSup_le (Set.insert_nonempty _ _) <| by
          rintro _ (rfl | ⟨r, hr, rfl⟩); · exact le_rfl
          · rw [UpperSet.charVec_apply_of_notMem fun hrU ↦ hr.not_ge (hmin.2 hrU hr.le)])
          (le_csSup hbdd (Set.mem_insert _ _))
      rw [UpperSet.charVec_apply_of_mem hpU, Antichain.charVec_apply_of_mem hmin, hsup, sub_zero]
    · have ⟨r, hrp, hrU⟩ : ∃ r < p, r ∈ U := by
        by_contra hnone; push Not at hnone
        exact hmin ⟨hpU, fun r hrU hrp ↦
          (eq_or_lt_of_le hrp).elim (· ▸ le_rfl) fun hlt ↦ absurd hrU (hnone r hlt)⟩
      have hsup : sSup (insert (0 : ℝ) (U.charVec '' {r : P | r < p})) = 1 :=
        le_antisymm (csSup_le (Set.insert_nonempty _ _) h1)
          (le_csSup hbdd (Set.mem_insert_of_mem _ ⟨r, hrp, UpperSet.charVec_apply_of_mem hrU⟩))
      rw [UpperSet.charVec_apply_of_mem hpU, Antichain.charVec_apply_of_notMem hmin, hsup, sub_self]
  · have hnotmin : p ∉ U.minimalAntichain := fun h ↦ hpU (UpperSet.mem_minimalAntichain_iff.mp h).1
    have hsup : sSup (insert (0 : ℝ) (U.charVec '' {r : P | r < p})) = 0 :=
      le_antisymm (csSup_le (Set.insert_nonempty _ _) <| by
        rintro _ (rfl | ⟨r, hr, rfl⟩); · exact le_rfl
        · rw [UpperSet.charVec_apply_of_notMem fun hrU ↦ hpU (U.upper hr.le hrU)])
        (le_csSup hbdd (Set.mem_insert _ _))
    rw [UpperSet.charVec_apply_of_notMem hpU, Antichain.charVec_apply_of_notMem hnotmin, hsup,
      sub_zero]

section FiniteTransfer

variable [Finite P]

private lemma exists_max_chain_le (x : P → ℝ) (p : P) :
    ∃ K : Finset P, IsChain (· ≤ ·) (K : Set P) ∧ (∀ r ∈ K, r ≤ p) ∧
      stanleyTransferInv x p = ∑ r ∈ K, x r := by
  have hmem : stanleyTransferInv x p ∈ ((fun K : Finset P ↦ ∑ r ∈ K, x r) ''
      {K : Finset P | IsChain (· ≤ ·) (K : Set P) ∧ ∀ r ∈ K, r ≤ p}) :=
    csSup_mem_of_finite ((Set.toFinite _).image _)
      ⟨0, ∅, ⟨by simp, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩, by simp⟩
  rcases hmem with ⟨K, ⟨hK, hKp⟩, hsum⟩
  exact ⟨K, hK, hKp, hsum.symm⟩

private lemma sum_le_stanleyTransferInv {x : P → ℝ} {p : P} {K : Finset P}
    (hK : IsChain (· ≤ ·) (K : Set P)) (hKp : ∀ r ∈ K, r ≤ p) :
    ∑ r ∈ K, x r ≤ stanleyTransferInv x p :=
  le_csSup ((Set.toFinite _).image _).bddAbove ⟨K, ⟨hK, hKp⟩, rfl⟩

private lemma sum_insert_le_stanleyTransferInv {x : P → ℝ} {r p : P} (hrp : r < p)
    {K : Finset P} (hK : IsChain (· ≤ ·) (K : Set P)) (hKr : ∀ q ∈ K, q ≤ r) :
    x p + ∑ q ∈ K, x q ≤ stanleyTransferInv x p := by
  classical
  have hpK : p ∉ K := fun hp ↦ hrp.not_ge (hKr p hp)
  have hK' : IsChain (· ≤ ·) ((insert p K : Finset P) : Set P) := by
    rw [Finset.coe_insert]
    exact hK.insert fun q hq _ ↦ Or.inr ((hKr q hq).trans hrp.le)
  have hle' : ∀ q ∈ insert p K, q ≤ p := fun q hq ↦
    (Finset.mem_insert.mp hq).elim (· ▸ le_rfl) fun hqK ↦ (hKr q hqK).trans hrp.le
  simpa [Finset.sum_insert hpK] using sum_le_stanleyTransferInv (x := x) hK' hle'

private lemma sum_stanleyTransfer_le_of_chain {v : P → ℝ} (hv : v ∈ orderPolytope P)
    {K : Finset P} (hK : IsChain (· ≤ ·) (K : Set P)) {p : P} (hKp : ∀ r ∈ K, r ≤ p) :
    ∑ r ∈ K, stanleyTransfer v r ≤ v p := by
  classical
  induction hcard : K.card generalizing K p with
  | zero => rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty]; exact (hv.1 p).1
  | succ n ih =>
    obtain ⟨m, hmK, hK_le_m⟩ := exists_max_of_chain hK (Finset.card_pos.mp (by omega))
    rw [← Finset.add_sum_erase K _ hmK]
    have hbdd : BddAbove (insert (0 : ℝ) (v '' {q : P | q < m})) :=
      (((Set.toFinite {q : P | q < m}).image v).insert 0).bddAbove
    have herase_chain : IsChain (· ≤ ·) ((K.erase m : Finset P) : Set P) := hK.mono (by simp)
    rcases (K.erase m).eq_empty_or_nonempty with hemp | hne'
    · rw [hemp, Finset.sum_empty, add_zero, stanleyTransfer_def]
      linarith [le_csSup hbdd (Set.mem_insert _ _), hv.2 (hKp m hmK)]
    · obtain ⟨q, hqE, hE_le_q⟩ := exists_max_of_chain herase_chain hne'
      have hqm : q < m :=
        lt_of_le_of_ne (hK_le_m q (Finset.mem_of_mem_erase hqE)) (Finset.ne_of_mem_erase hqE)
      have hih := ih herase_chain hE_le_q (by rw [Finset.card_erase_of_mem hmK, hcard]; omega)
      rw [stanleyTransfer_def]
      linarith [le_csSup hbdd (Set.mem_insert_of_mem _ ⟨q, hqm, rfl⟩), hv.2 (hKp m hmK)]

/-- Stanley's transfer map sends `Order.orderPolytope P` into `Order.chainPolytope P`. -/
theorem stanleyTransfer_mem_chainPolytope {v : P → ℝ} (hv : v ∈ orderPolytope P) :
    stanleyTransfer v ∈ chainPolytope P := by
  refine ⟨fun p ↦ ?_, fun K hK ↦ ?_⟩
  · rw [stanleyTransfer_def, sub_nonneg]
    refine csSup_le (Set.insert_nonempty _ _) ?_
    rintro _ (rfl | ⟨r, hrp, rfl⟩)
    · exact (hv.1 p).1
    · exact hv.2 hrp.le
  · rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp
    · obtain ⟨m, hmK, hK_le_m⟩ := exists_max_of_chain hK hKne
      exact (sum_stanleyTransfer_le_of_chain hv hK hK_le_m).trans (hv.1 m).2

/-- The inverse Stanley transfer map sends `Order.chainPolytope P` into `Order.orderPolytope P`. -/
theorem stanleyTransferInv_mem_orderPolytope {x : P → ℝ} (hx : x ∈ chainPolytope P) :
    stanleyTransferInv x ∈ orderPolytope P := by
  refine ⟨fun p ↦ ⟨?_, ?_⟩, fun p q hpq ↦ ?_⟩
  · simpa using sum_le_stanleyTransferInv (x := x) (p := p) (K := ∅) (by simp)
      (fun _ h ↦ False.elim (Finset.notMem_empty _ h))
  · obtain ⟨K, hK, _, hEq⟩ := exists_max_chain_le x p; exact hEq ▸ hx.2 K hK
  · obtain ⟨K, hK, hKp, hEq⟩ := exists_max_chain_le x p
    exact hEq ▸ sum_le_stanleyTransferInv hK fun r hr ↦ (hKp r hr).trans hpq

/-- Left inverse identity: $\phi(\psi(x)) = x$ for every $x \in \mathcal{C}(P)$. -/
theorem stanleyTransfer_stanleyTransferInv {x : P → ℝ} (hx : x ∈ chainPolytope P) :
    stanleyTransfer (stanleyTransferInv x) = x := by
  classical
  funext p; rw [stanleyTransfer_def]
  have hbdd : BddAbove (insert (0 : ℝ) (stanleyTransferInv x '' {r : P | r < p})) :=
    (((Set.toFinite {r : P | r < p}).image _).insert 0).bddAbove
  have hsup_le : sSup (insert (0 : ℝ) (stanleyTransferInv x '' {r : P | r < p})) ≤
      stanleyTransferInv x p - x p := by
    refine csSup_le (Set.insert_nonempty _ _) ?_
    rintro _ (rfl | ⟨r, hrp, rfl⟩)
    · have hsing : x p ≤ stanleyTransferInv x p := by
        simpa using sum_le_stanleyTransferInv (x := x) (p := p) (K := {p}) (by simp) (by simp)
      linarith
    · obtain ⟨K, hK, hKr, hEq⟩ := exists_max_chain_le x r
      linarith [hEq ▸ sum_insert_le_stanleyTransferInv (x := x) hrp hK hKr]
  have hpsi_le : stanleyTransferInv x p ≤
      sSup (insert (0 : ℝ) (stanleyTransferInv x '' {r : P | r < p})) + x p := by
    obtain ⟨K, hK, hKp, hEq⟩ := exists_max_chain_le x p
    rw [hEq]
    let K' := K.erase p
    have hK'_chain : IsChain (· ≤ ·) ((K' : Finset P) : Set P) := hK.mono (by simp [K'])
    have hsum_K : ∑ r ∈ K, x r ≤ (∑ r ∈ K', x r) + x p := by
      by_cases hpK : p ∈ K
      · rw [← Finset.add_sum_erase K x hpK, add_comm]
      · rw [show K' = K from Finset.erase_eq_of_notMem hpK]; linarith [hx.1 p]
    have hK'_le : ∑ r ∈ K', x r ≤
        sSup (insert (0 : ℝ) (stanleyTransferInv x '' {r : P | r < p})) := by
      rcases K'.eq_empty_or_nonempty with hemp | hne
      · rw [hemp, Finset.sum_empty]; exact le_csSup hbdd (Set.mem_insert _ _)
      · obtain ⟨q, hqK', hK'_le_q⟩ := exists_max_of_chain hK'_chain hne
        have hqp : q < p :=
          lt_of_le_of_ne (hKp q (Finset.mem_of_mem_erase hqK')) (Finset.ne_of_mem_erase hqK')
        exact (sum_le_stanleyTransferInv hK'_chain hK'_le_q).trans
          (le_csSup hbdd (Set.mem_insert_of_mem _ ⟨q, hqp, rfl⟩))
    linarith
  linarith

/-- Right inverse identity: $\psi(\phi(v)) = v$ for every $v \in \mathcal{O}(P)$. -/
theorem stanleyTransferInv_stanleyTransfer {v : P → ℝ} (hv : v ∈ orderPolytope P) :
    stanleyTransferInv (stanleyTransfer v) = v := by
  classical
  funext p
  refine le_antisymm ?_ ?_
  · obtain ⟨K, hK, hKp, hEq⟩ := exists_max_chain_le (stanleyTransfer v) p
    exact hEq ▸ sum_stanleyTransfer_le_of_chain hv hK hKp
  · refine WellFoundedLT.induction
      (motive := fun p ↦ v p ≤ stanleyTransferInv (stanleyTransfer v) p) p fun p ih ↦ ?_
    have hmem := csSup_mem_of_finite (((Set.toFinite {r : P | r < p}).image v).insert 0)
      (Set.insert_nonempty (0 : ℝ) _)
    rcases hmem with h0 | ⟨r, hrp, hrEq⟩
    · have hphi : stanleyTransfer v p = v p := by rw [stanleyTransfer_def, h0, sub_zero]
      simpa [hphi] using sum_le_stanleyTransferInv (x := stanleyTransfer v) (p := p) (K := {p})
        (by simp) (by simp)
    · obtain ⟨K, hK, hKr, hKEq⟩ := exists_max_chain_le (stanleyTransfer v) r
      have hphi : stanleyTransfer v p = v p - v r := by rw [stanleyTransfer_def, ← hrEq]
      linarith [hKEq ▸ sum_insert_le_stanleyTransferInv (x := stanleyTransfer v) hrp hK hKr,
        ih r hrp]

/-- Stanley's transfer map is affine on convex combinations of a nested (antitone in `Set.subset`)
family of upper sets, sending $\sum_i w_i \mathbf{1}_{U_i}$ to
$\sum_i w_i \mathbf{1}_{\min(U_i)}$. -/
theorem stanleyTransfer_convex_nested_upperSets {n : ℕ} {w : ℕ → ℝ} {U : ℕ → UpperSet P}
    (hw_nn : ∀ r ∈ Finset.range n, 0 ≤ w r)
    (hanti : ∀ {r₁ r₂ : ℕ}, r₁ ≤ r₂ → (U r₂ : Set P) ⊆ (U r₁ : Set P)) :
    stanleyTransfer (∑ r ∈ Finset.range n, w r • (U r).charVec) =
      ∑ r ∈ Finset.range n, w r • (U r).minimalAntichain.charVec := by
  classical
  funext p
  set v : P → ℝ := ∑ r ∈ Finset.range n, w r • (U r).charVec with hv_def
  have hbdd : BddAbove (insert (0 : ℝ) (v '' {q : P | q < p})) :=
    (((Set.toFinite {q : P | q < p}).image v).insert 0).bddAbove
  let S : Finset ℕ := (Finset.range n).filter (fun r ↦ ∃ q < p, q ∈ U r)
  have hsup_eq : sSup (insert (0 : ℝ) (v '' {q : P | q < p})) = ∑ r ∈ S, w r := by
    refine le_antisymm (csSup_le (Set.insert_nonempty _ _) ?_) ?_
    · rintro _ (rfl | ⟨q, hqp, rfl⟩)
      · exact Finset.sum_nonneg fun r hr ↦ hw_nn r (Finset.mem_filter.mp hr).1
      · rw [hv_def, Finset.sum_apply]
        calc
          ∑ r ∈ Finset.range n, (w r • (U r).charVec) q
              = ∑ r ∈ (Finset.range n).filter (fun r ↦ q ∈ U r), w r := by
                rw [Finset.sum_filter]
                exact Finset.sum_congr rfl fun r _ ↦ by by_cases hq : q ∈ U r <;> simp [hq]
          _ ≤ ∑ r ∈ S, w r := Finset.sum_le_sum_of_subset_of_nonneg
                (fun r hr ↦ Finset.mem_filter.mpr
                  ⟨(Finset.mem_filter.mp hr).1, q, hqp, (Finset.mem_filter.mp hr).2⟩)
                (fun r hr _ ↦ hw_nn r (Finset.mem_filter.mp hr).1)
    · rcases S.eq_empty_or_nonempty with hSe | hSne
      · rw [hSe, Finset.sum_empty]; exact le_csSup hbdd (Set.mem_insert _ _)
      · obtain ⟨q, hqp, hqU⟩ := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
        have hle_vq : ∑ r ∈ S, w r ≤ v q := by
          rw [hv_def, Finset.sum_apply]
          calc
            ∑ r ∈ S, w r = ∑ r ∈ S, (w r • (U r).charVec) q :=
              Finset.sum_congr rfl fun r hr ↦ by
                have hqUr : q ∈ U r := hanti (Finset.le_max' S r hr) hqU; simp [hqUr]
            _ ≤ ∑ r ∈ Finset.range n, (w r • (U r).charVec) q :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun r hr _ ↦
                mul_nonneg (hw_nn r hr) (by by_cases h : q ∈ U r <;> simp [h])
        exact hle_vq.trans (le_csSup hbdd (Set.mem_insert_of_mem _ ⟨q, hqp, rfl⟩))
  rw [stanleyTransfer_def, hsup_eq]
  have hvp_sum : v p = ∑ r ∈ (Finset.range n).filter (fun r ↦ p ∈ U r), w r := by
    rw [hv_def, Finset.sum_apply, Finset.sum_filter]
    exact Finset.sum_congr rfl fun r _ ↦ by by_cases hp : p ∈ U r <;> simp [hp]
  have hS_sub : S ⊆ (Finset.range n).filter (fun r ↦ p ∈ U r) := fun r hr ↦ by
    obtain ⟨hrn, q, hqp, hqU⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨hrn, (U r).upper hqp.le hqU⟩
  have hdiff : ((Finset.range n).filter (fun r ↦ p ∈ U r)) \ S =
      (Finset.range n).filter (fun r ↦ p ∈ (U r).minimalAntichain) := by
    ext r
    simp only [Finset.mem_sdiff, Finset.mem_filter, S, UpperSet.mem_minimalAntichain_iff,
      not_and, not_exists]
    refine ⟨fun ⟨⟨hrn, hpU⟩, hno⟩ ↦ ⟨hrn, hpU, fun q hqU hqp ↦
        (eq_or_lt_of_le hqp).elim (· ▸ le_rfl) fun hlt ↦ absurd hqU (hno hrn q hlt)⟩,
      fun ⟨hrn, hpU, hmin⟩ ↦ ⟨⟨hrn, hpU⟩, fun _ q hqp hqU ↦ hqp.not_ge (hmin hqU hqp.le)⟩⟩
  rw [hvp_sum, ← Finset.sum_sdiff hS_sub, hdiff, add_sub_cancel_right, Finset.sum_apply,
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun r _ ↦ by by_cases hp : p ∈ (U r).minimalAntichain <;> simp [hp]

/-- **Stanley's Vertex Theorem for Chain Polytopes**: for a finite poset `P`,
`Order.chainPolytope P` is the convex hull of the indicator vectors of all antichains of `P`. -/
theorem chainPolytope_eq_convexHull :
    chainPolytope P = convexHull ℝ (Set.range (Antichain.charVec (P := P))) := by
  classical
  have := Fintype.ofFinite P
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ (convex_chainPolytope P))
  · intro x hx
    set v : P → ℝ := stanleyTransferInv x
    have hv : v ∈ orderPolytope P := stanleyTransferInv_mem_orderPolytope hx
    let S : Finset ℝ := insert 0 (insert 1 (Finset.univ.image v))
    have h0S : (0 : ℝ) ∈ S := Finset.mem_insert_self 0 _
    have h1S : (1 : ℝ) ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _)
    have hvS : ∀ i : P, v i ∈ S := fun i ↦
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem v (mem_univ i)))
    have hS_bounds : ∀ t ∈ S, 0 ≤ t ∧ t ≤ 1 := fun t ht ↦ by
      rcases Finset.mem_insert.mp ht with rfl | ht; · exact ⟨le_rfl, zero_le_one⟩
      rcases Finset.mem_insert.mp ht with rfl | ht; · exact ⟨zero_le_one, le_rfl⟩
      rcases Finset.mem_image.mp ht with ⟨i, _, rfl⟩; exact hv.1 i
    let n : ℕ := S.card - 1
    have hn : S.card = n + 1 := by have := Finset.card_pos.mpr ⟨0, h0S⟩; omega
    let t : Fin (n + 1) ↪o ℝ := S.orderEmbOfFin hn
    have ht_mem : ∀ k : Fin (n + 1), t k ∈ S := Finset.orderEmbOfFin_mem S hn
    have ht_range : Set.range t = (S : Set ℝ) := Finset.range_orderEmbOfFin S hn
    have ht0 : t 0 = 0 := by
      rcases (ht_range.symm ▸ h0S : (0 : ℝ) ∈ Set.range t) with ⟨k, hk⟩
      exact le_antisymm (hk ▸ t.monotone (Fin.zero_le k)) (hS_bounds _ (ht_mem 0)).1
    have htlast : t (Fin.last n) = 1 := by
      rcases (ht_range.symm ▸ h1S : (1 : ℝ) ∈ Set.range t) with ⟨k, hk⟩
      exact le_antisymm (hS_bounds _ (ht_mem (Fin.last n))).2 (hk ▸ t.monotone (Fin.le_last k))
    let g : ℕ → ℝ := fun r ↦ if h : r < n + 1 then t ⟨r, h⟩ else 1
    have hg_lt : ∀ {r : ℕ} (hr : r < n + 1), g r = t ⟨r, hr⟩ := fun hr ↦ dite_eq_left hr
    have hg_ge : ∀ {r : ℕ} (hr : ¬ r < n + 1), g r = 1 := fun hr ↦ dite_eq_right hr
    have hg0 : g 0 = 0 := (hg_lt (Nat.zero_lt_succ n)).trans ht0
    have hgn : g n = 1 := (hg_lt (Nat.lt_succ_self n)).trans htlast
    have hg_mono : Monotone g := fun r₁ r₂ hr ↦ by
      by_cases h₂ : r₂ < n + 1
      · rw [hg_lt (lt_of_le_of_lt hr h₂), hg_lt h₂]; exact t.monotone (Fin.mk_le_mk.mpr hr)
      · rw [hg_ge h₂]
        by_cases h₁ : r₁ < n + 1
        · rw [hg_lt h₁]; exact (hS_bounds _ (ht_mem ⟨r₁, h₁⟩)).2
        · rw [hg_ge h₁]
    let U : ℕ → UpperSet P := fun r ↦
      ⟨{i : P | g r < v i}, fun _ _ hij hi ↦ lt_of_lt_of_le hi (hv.2 hij)⟩
    have hw_nn : ∀ r ∈ Finset.range n, 0 ≤ g (r + 1) - g r := fun r _ ↦
      sub_nonneg.mpr (hg_mono (Nat.le_succ r))
    have hw_sum : ∑ r ∈ Finset.range n, (g (r + 1) - g r) = 1 := by
      rw [Finset.sum_range_sub g n, hgn, hg0, sub_zero]
    have hsum_v : ∑ r ∈ Finset.range n, (g (r + 1) - g r) • (U r).charVec = v := by
      funext i; rw [Finset.sum_apply]
      rcases (ht_range.symm ▸ hvS i : v i ∈ Set.range t) with ⟨k, hk⟩
      have hterm : ∀ r ∈ Finset.range n,
          ((g (r + 1) - g r) • (U r).charVec) i = if r < k.val then g (r + 1) - g r else 0 := by
        intro r hr
        have hrn : r < n := Finset.mem_range.mp hr
        have hiff : i ∈ U r ↔ r < k.val := by
          change g r < v i ↔ r < k.val; rw [hg_lt (by omega), ← hk, t.lt_iff_lt]; exact Iff.rfl
        by_cases hrk : r < k.val
        · simp [hrk, hiff.mpr hrk]
        · simp [hrk, mt hiff.mp hrk]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter,
        show (Finset.range n).filter (· < k.val) = Finset.range k.val by
          ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega,
        Finset.sum_range_sub g k.val, hg_lt k.isLt, hg0, sub_zero, hk]
    have hx_eq : x = ∑ r ∈ Finset.range n, (g (r + 1) - g r) • (U r).minimalAntichain.charVec := by
      calc
        x = stanleyTransfer v := (stanleyTransfer_stanleyTransferInv hx).symm
        _ = stanleyTransfer (∑ r ∈ Finset.range n, (g (r + 1) - g r) • (U r).charVec) := by
          rw [hsum_v]
        _ = _ := stanleyTransfer_convex_nested_upperSets hw_nn fun hr _ hi ↦
          lt_of_le_of_lt (hg_mono hr) hi
    rw [hx_eq]
    exact (convex_convexHull ℝ _).sum_mem hw_nn hw_sum fun r _ ↦
      subset_convexHull ℝ _ ⟨(U r).minimalAntichain, rfl⟩
  · rintro _ ⟨A, rfl⟩; exact A.charVec_mem_chainPolytope

/-- The extreme points of `Order.chainPolytope P` for a finite poset `P` are precisely the
indicator vectors of antichains of `P`. -/
theorem extremePoints_chainPolytope :
    (chainPolytope P).extremePoints ℝ = Set.range (Antichain.charVec (P := P)) := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [chainPolytope_eq_convexHull]; exact extremePoints_convexHull_subset
  · rintro _ ⟨A, rfl⟩; exact A.charVec_mem_extremePoints_chainPolytope

end FiniteTransfer

end StanleyTransfer

/-- The canonical bijection between antichains of a finite poset `P` and the extreme points of its
chain polytope `Order.chainPolytope P`. -/
noncomputable def Antichain.equivExtremePointsChainPolytope (P : Type*) [PartialOrder P]
    [Finite P] : Antichain P ≃ (chainPolytope P).extremePoints ℝ where
  toFun A := ⟨A.charVec, A.charVec_mem_extremePoints_chainPolytope⟩
  invFun x :=
    ⟨{p : P | x.val p = 1}, by
      rintro p hp q hq hne hle
      classical
      have hK : IsChain (· ≤ ·) (({p, q} : Finset P) : Set P) := by
        intro a ha b hb _
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact Or.inl le_rfl
        · exact Or.inl hle
        · exact Or.inr hle
        · exact Or.inl le_rfl
      have hsum := x.property.1.2 ({p, q} : Finset P) hK
      rw [Finset.sum_pair hne, hp, hq] at hsum
      norm_num at hsum⟩
  left_inv A := by ext p; change A.charVec p = 1 ↔ p ∈ A; by_cases hp : p ∈ A <;> simp [hp]
  right_inv x := by
    have hx : x.val ∈ Set.range (Antichain.charVec (P := P)) := by
      rw [← extremePoints_chainPolytope]; exact x.property
    rcases hx with ⟨A, hA⟩
    ext p; dsimp only
    by_cases hp : p ∈ A
    · have h1 : x.val p = 1 := by rw [← hA, Antichain.charVec_apply_of_mem hp]
      exact (Antichain.charVec_apply_of_mem (p := p) h1).trans h1.symm
    · have h0 : x.val p = 0 := by rw [← hA, Antichain.charVec_apply_of_notMem hp]
      have hn1 : x.val p ≠ 1 := by rw [h0]; exact zero_ne_one
      exact (Antichain.charVec_apply_of_notMem (p := p) hn1).trans h0.symm

@[simp, grind =] lemma Antichain.equivExtremePointsChainPolytope_apply_coe
    {P : Type*} [PartialOrder P] [Finite P] (A : Antichain P) :
    ((Antichain.equivExtremePointsChainPolytope P A : (chainPolytope P).extremePoints ℝ) : P → ℝ) =
      A.charVec := rfl

@[simp, grind =] lemma Antichain.charVec_equivExtremePointsChainPolytope_symm
    {P : Type*} [PartialOrder P] [Finite P] (x : (chainPolytope P).extremePoints ℝ) :
    ((Antichain.equivExtremePointsChainPolytope P).symm x).charVec = x.val :=
  congrArg Subtype.val ((Antichain.equivExtremePointsChainPolytope P).apply_symm_apply x)

@[simp] lemma Antichain.mem_equivExtremePointsChainPolytope_symm
    {P : Type*} [PartialOrder P] [Finite P] (x : (chainPolytope P).extremePoints ℝ) (p : P) :
    p ∈ (Antichain.equivExtremePointsChainPolytope P).symm x ↔ x.val p = 1 := Iff.rfl

/-- For every finite poset `P`, `Order.orderPolytope P` and `Order.chainPolytope P` have the same
number of extreme points. -/
theorem card_extremePoints_orderPolytope_eq_chainPolytope (P : Type*) [PartialOrder P]
    [Finite P] :
    Nat.card ((orderPolytope P).extremePoints ℝ) =
      Nat.card ((chainPolytope P).extremePoints ℝ) := by
  calc
    Nat.card ((orderPolytope P).extremePoints ℝ) = Nat.card (UpperSet P) :=
      (Nat.card_congr (UpperSet.equivExtremePointsOrderPolytope P)).symm
    _ = Nat.card (Antichain P) := Nat.card_congr UpperSet.minimalAntichainEquiv
    _ = Nat.card ((chainPolytope P).extremePoints ℝ) :=
      Nat.card_congr (Antichain.equivExtremePointsChainPolytope P)

/-! ### Chain-order polytopes -/

section ChainOrderPolytope

variable (P : Type*) [PartialOrder P]

/-- The chain-order polytope $\mathcal{O}_I(P)$ associated with a lower set `I : LowerSet P`.
Coordinates in `I` are chain coordinates and coordinates outside `I` are order coordinates,
interpolating between $\mathcal{O}_\varnothing(P) = \mathcal{O}(P)$ and
$\mathcal{O}_P(P) = \mathcal{C}(P)$. -/
def chainOrderPolytope (I : LowerSet P) : Set (P → ℝ) :=
  {x | (∀ p ∈ I, 0 ≤ x p) ∧
       (∀ r, r ∉ I → 0 ≤ x r ∧ x r ≤ 1) ∧
       (∀ r r', r ∉ I → r' ∉ I → r < r' → x r ≤ x r') ∧
       (∀ r, r ∉ I → ∀ K : Finset P, (∀ p ∈ K, p ∈ I ∧ p < r) →
         IsChain (· ≤ ·) (K : Set P) → ∑ p ∈ K, x p ≤ x r) ∧
       (∀ K : Finset P, (∀ p ∈ K, p ∈ I) →
         IsChain (· ≤ ·) (K : Set P) → ∑ p ∈ K, x p ≤ 1)}

/-- Definitional characterization of `Order.chainOrderPolytope`. -/
theorem chainOrderPolytope_def (I : LowerSet P) :
    chainOrderPolytope P I =
      {x | (∀ p ∈ I, 0 ≤ x p) ∧
           (∀ r, r ∉ I → 0 ≤ x r ∧ x r ≤ 1) ∧
           (∀ r r', r ∉ I → r' ∉ I → r < r' → x r ≤ x r') ∧
           (∀ r, r ∉ I → ∀ K : Finset P, (∀ p ∈ K, p ∈ I ∧ p < r) →
             IsChain (· ≤ ·) (K : Set P) → ∑ p ∈ K, x p ≤ x r) ∧
           (∀ K : Finset P, (∀ p ∈ K, p ∈ I) →
             IsChain (· ≤ ·) (K : Set P) → ∑ p ∈ K, x p ≤ 1)} := rfl

variable {P} in
@[simp, grind =] lemma mem_chainOrderPolytope {I : LowerSet P} {x : P → ℝ} :
    x ∈ chainOrderPolytope P I ↔
      (∀ p ∈ I, 0 ≤ x p) ∧
      (∀ r, r ∉ I → 0 ≤ x r ∧ x r ≤ 1) ∧
      (∀ r r', r ∉ I → r' ∉ I → r < r' → x r ≤ x r') ∧
      (∀ r, r ∉ I → ∀ K : Finset P, (∀ p ∈ K, p ∈ I ∧ p < r) →
        IsChain (· ≤ ·) (K : Set P) → ∑ p ∈ K, x p ≤ x r) ∧
      (∀ K : Finset P, (∀ p ∈ K, p ∈ I) →
        IsChain (· ≤ ·) (K : Set P) → ∑ p ∈ K, x p ≤ 1) := Iff.rfl

/-- At the empty order ideal `⊥`, `Order.chainOrderPolytope P ⊥ = Order.orderPolytope P`. -/
@[simp] theorem chainOrderPolytope_bot : chainOrderPolytope P ⊥ = orderPolytope P := by
  ext x
  simp only [mem_chainOrderPolytope, LowerSet.notMem_bot, not_false_eq_true, false_and,
    forall_const, mem_orderPolytope]
  refine ⟨fun ⟨_, h01, hlt, _, _⟩ ↦
      ⟨h01, fun p q hpq ↦ (eq_or_lt_of_le hpq).elim (· ▸ le_rfl) (hlt _ _)⟩,
    fun ⟨h01, hle⟩ ↦ ⟨fun _ h ↦ h.elim, h01, fun _ _ h ↦ hle h.le,
      fun r K hK _ ↦ by
        rw [Finset.eq_empty_of_forall_notMem hK, Finset.sum_empty]; exact (h01 r).1,
      fun K hK _ ↦ by
        rw [Finset.eq_empty_of_forall_notMem hK, Finset.sum_empty]; exact zero_le_one⟩⟩

/-- At the full order ideal `⊤`, `Order.chainOrderPolytope P ⊤ = Order.chainPolytope P`. -/
@[simp] theorem chainOrderPolytope_top : chainOrderPolytope P ⊤ = chainPolytope P := by
  ext x
  simp only [mem_chainOrderPolytope, LowerSet.mem_top, not_true_eq_false, IsEmpty.forall_iff,
    forall_const, true_and, mem_chainPolytope]
  tauto

/-- Every point of `Order.chainOrderPolytope P I` lies in the unit cube `[0, 1]^P`. -/
theorem chainOrderPolytope_subset_unitCube (I : LowerSet P) :
    chainOrderPolytope P I ⊆ Set.pi Set.univ fun _ : P ↦ Set.Icc (0 : ℝ) 1 := by
  intro x hx p _
  by_cases hp : p ∈ I
  · exact ⟨hx.1 p hp, by simpa using hx.2.2.2.2 {p} (by simp [hp]) (by simp)⟩
  · exact hx.2.1 p hp

/-- The zero vector lies in `Order.chainOrderPolytope P I`. -/
theorem zero_mem_chainOrderPolytope (I : LowerSet P) : (0 : P → ℝ) ∈ chainOrderPolytope P I :=
  ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ _ _ _ _ ↦ le_rfl,
    fun _ _ _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

/-- Every chain-order polytope `Order.chainOrderPolytope P I` is nonempty. -/
theorem chainOrderPolytope_nonempty (I : LowerSet P) : (chainOrderPolytope P I).Nonempty :=
  ⟨0, zero_mem_chainOrderPolytope P I⟩

/-- Non-tautology witness on `Fin 2`: for `I = LowerSet.Iic 0`, `(1, 0)` violates `x 0 ≤ x 1` and
does not lie in `Order.chainOrderPolytope (Fin 2) (LowerSet.Iic 0)`. -/
theorem not_mem_chainOrderPolytope_fin_two :
    (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) ∉
      chainOrderPolytope (Fin 2) (LowerSet.Iic 0) := by
  intro hx
  have h1 : (1 : Fin 2) ∉ LowerSet.Iic (0 : Fin 2) := by change ¬ (1 : Fin 2) ≤ 0; decide
  have hle := hx.2.2.2.1 1 h1 {0} (fun p hp ↦ by
    rw [Finset.mem_singleton.mp hp]; exact ⟨show (0 : Fin 2) ≤ 0 from le_rfl, by decide⟩) (by simp)
  norm_num at hle

section FiniteChainOrder

variable [Finite P]

/-- For a finite poset `P` and order ideal `I`, `Order.chainOrderPolytope P I` is a convex
polyhedron. -/
theorem isConvexPolyhedron_chainOrderPolytope (I : LowerSet P) :
    TauCeti.IsConvexPolyhedron (chainOrderPolytope P I) := by
  have := Fintype.ofFinite P
  have h1 := isConvexPolyhedron_forall_le (fun p : {p : P // p ∈ I} ↦ -coordDual p.val) (fun _ ↦ 0)
  have h2l := isConvexPolyhedron_forall_le (fun r : {r : P // r ∉ I} ↦ -coordDual r.val) (fun _ ↦ 0)
  have h2u := isConvexPolyhedron_forall_le (fun r : {r : P // r ∉ I} ↦ coordDual r.val) (fun _ ↦ 1)
  have h3 := isConvexPolyhedron_forall_le
    (fun rr : {rr : P × P // rr.1 ∉ I ∧ rr.2 ∉ I ∧ rr.1 < rr.2} ↦
      coordDual rr.val.1 - coordDual rr.val.2) (fun _ ↦ 0)
  have h4 := isConvexPolyhedron_forall_le
    (fun rK : {rK : P × Finset P // rK.1 ∉ I ∧ (∀ p ∈ rK.2, p ∈ I ∧ p < rK.1) ∧
        IsChain (· ≤ ·) (rK.2 : Set P)} ↦
      (∑ p ∈ rK.val.2, coordDual p) - coordDual rK.val.1) (fun _ ↦ 0)
  have h5 := isConvexPolyhedron_forall_le
    (fun K : {K : Finset P // (∀ p ∈ K, p ∈ I) ∧ IsChain (· ≤ ·) (K : Set P)} ↦
      ∑ p ∈ K.val, coordDual p) (fun _ ↦ 1)
  convert (((h1.inter (h2l.inter h2u)).inter h3).inter h4).inter h5 using 1
  ext x
  simp only [mem_chainOrderPolytope, Set.mem_inter_iff, Set.mem_ofPred_eq, neg_apply, sub_apply,
    ContinuousLinearMap.proj_apply, FunLike.coe_sum, Finset.sum_apply, neg_nonpos, sub_nonpos,
    Subtype.forall, Prod.forall, and_imp, forall_and]
  tauto

/-- For a finite poset `P` and order ideal `I`, `Order.chainOrderPolytope P I` is compact. -/
theorem isCompact_chainOrderPolytope (I : LowerSet P) : IsCompact (chainOrderPolytope P I) :=
  (isCompact_univ_pi fun _ : P ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    (isConvexPolyhedron_chainOrderPolytope P I).isClosed (chainOrderPolytope_subset_unitCube P I)

/-- For a finite poset `P` and order ideal `I`, `Order.chainOrderPolytope P I` is a compact convex
polyhedron. -/
theorem isCompactPolyhedron_chainOrderPolytope (I : LowerSet P) :
    Convex.IsCompactPolyhedron (chainOrderPolytope P I) :=
  ⟨chainOrderPolytope_nonempty P I, isCompact_chainOrderPolytope P I,
    isConvexPolyhedron_chainOrderPolytope P I⟩

/-- For a finite poset `P` and order ideal `I`, `Order.chainOrderPolytope P I` is a convex
polytope. -/
theorem isPolytope_chainOrderPolytope (I : LowerSet P) :
    Convex.IsPolytope (chainOrderPolytope P I) := by
  have := Fintype.ofFinite P
  exact (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
    (isCompactPolyhedron_chainOrderPolytope P I)).2

/-- Every chain-order polytope `Order.chainOrderPolytope P I` of a finite poset `P` has nonempty
topological interior in `P → ℝ`. -/
theorem exists_mem_interior_chainOrderPolytope (I : LowerSet P) :
    ∃ x : P → ℝ, x ∈ interior (chainOrderPolytope P I) := by
  classical
  have := Fintype.ofFinite P
  by_cases hP : IsEmpty P
  · refine ⟨0, ?_⟩
    have huniv : chainOrderPolytope P I = Set.univ := by
      ext x; simp only [Set.mem_univ, iff_true]
      exact (Subsingleton.elim x 0).symm ▸ zero_mem_chainOrderPolytope P I
    rw [huniv, interior_univ]; exact Set.mem_univ 0
  · have hPne : Nonempty P := not_isEmpty_iff.mp hP
    let n : ℕ := Fintype.card P
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card P)
    let J := {r : P // r ∉ I}
    obtain ⟨e, he⟩ := Equiv.exists_isLinearExtension J
    let m : ℕ := Fintype.card J
    let x₀ : P → ℝ := fun p ↦
      if hp : p ∈ I then 1 / (4 * (n : ℝ))
      else 1 / 2 + (((e.symm ⟨p, hp⟩ : ℕ) + 1 : ℝ) / (4 * (m : ℝ)))
    let ε : ℝ := 1 / (16 * (n : ℝ) * (n : ℝ))
    have hε_pos : 0 < ε := by positivity
    have hε_le : ε ≤ 1 / (16 * (n : ℝ)) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hε_small : ε ≤ 1 / 16 :=
      hε_le.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
    have hε_lt4 : ε ≤ 1 / (4 * (n : ℝ)) :=
      hε_le.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
    have hmn_r : (m : ℝ) ≤ n := by exact_mod_cast Fintype.card_subtype_le (fun r : P ↦ r ∉ I)
    have hball : Metric.closedBall x₀ ε ⊆ chainOrderPolytope P I := by
      intro x hx
      have hcoord : ∀ p : P, |x p - x₀ p| ≤ ε := fun p ↦ by
        have := dist_le_pi_dist x x₀ p
        rw [Real.dist_eq] at this
        exact this.trans (Metric.mem_closedBall.mp hx)
      have hsum_bound : ∀ K : Finset P, (∀ p ∈ K, p ∈ I) → ∑ p ∈ K, x p ≤ 5 / 16 := by
        intro K hKI
        have hKcard : (K.card : ℝ) ≤ n := by exact_mod_cast Finset.card_le_univ K
        calc
          ∑ p ∈ K, x p ≤ ∑ _p ∈ K, (1 / (4 * (n : ℝ)) + ε) := Finset.sum_le_sum fun p hp ↦ by
            have hcp := (abs_le.mp (hcoord p)).2; simp only [x₀, hKI p hp, ↓reduceDIte] at hcp
            linarith
          _ = (K.card : ℝ) * (1 / (4 * (n : ℝ)) + ε) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (n : ℝ) * (1 / (4 * (n : ℝ)) + 1 / (16 * (n : ℝ))) :=
            mul_le_mul hKcard (by linarith) (by positivity) hn_pos.le
          _ = 5 / 16 := by field_simp; ring
      refine ⟨fun p hp ↦ ?_, fun r hr ↦ ⟨?_, ?_⟩, fun r r' hr hr' hlt ↦ ?_,
        fun r hr K hKI _ ↦ ?_, fun K hKI _ ↦ (hsum_bound K hKI).trans (by norm_num)⟩
      · have hcp := (abs_le.mp (hcoord p)).1; simp only [x₀, hp, ↓reduceDIte] at hcp; linarith
      · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨r, hr⟩⟩)
        have hcp := (abs_le.mp (hcoord r)).1; simp only [x₀, hr, ↓reduceDIte] at hcp
        have : (0 : ℝ) ≤ (((e.symm ⟨r, hr⟩ : ℕ) + 1 : ℝ) / (4 * (m : ℝ))) := by positivity
        linarith
      · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨r, hr⟩⟩)
        have hcp := (abs_le.mp (hcoord r)).2; simp only [x₀, hr, ↓reduceDIte] at hcp
        have hidx : ((e.symm ⟨r, hr⟩ : ℕ) + 1 : ℝ) ≤ m := by exact_mod_cast (e.symm ⟨r, hr⟩).isLt
        have hfrac : (((e.symm ⟨r, hr⟩ : ℕ) + 1 : ℝ) / (4 * (m : ℝ))) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨r, hr⟩⟩)
        have hidx_step : ((e.symm ⟨r, hr⟩ : ℕ) : ℝ) + 1 ≤ (e.symm ⟨r', hr'⟩ : ℕ) := by
          exact_mod_cast he.symm_lt_of_lt (show (⟨r, hr⟩ : J) < ⟨r', hr'⟩ from hlt)
        have hcr := (abs_le.mp (hcoord r)).2; have hcr' := (abs_le.mp (hcoord r')).1
        have hgap : 1 / (4 * (m : ℝ)) ≤ x₀ r' - x₀ r := by
          simp only [x₀, hr, hr', ↓reduceDIte]
          have hsub : 1 / (4 * (m : ℝ)) ≤
              (((e.symm ⟨r', hr'⟩ : ℕ) + 1 : ℝ) - ((e.symm ⟨r, hr⟩ : ℕ) + 1 : ℝ)) /
                (4 * (m : ℝ)) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
          linarith [sub_div (((e.symm ⟨r', hr'⟩ : ℕ) + 1 : ℝ))
            (((e.symm ⟨r, hr⟩ : ℕ) + 1 : ℝ)) (4 * (m : ℝ))]
        have h2ε : 2 * ε ≤ 1 / (4 * (m : ℝ)) := by
          have h1 : 1 / (4 * (n : ℝ)) ≤ 1 / (4 * (m : ℝ)) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
          have h2 : 2 * (1 / (16 * (n : ℝ))) ≤ 1 / (4 * (n : ℝ)) := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
          linarith
        linarith
      · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨r, hr⟩⟩)
        have hcr := (abs_le.mp (hcoord r)).1; simp only [x₀, hr, ↓reduceDIte] at hcr
        have : (0 : ℝ) ≤ (((e.symm ⟨r, hr⟩ : ℕ) + 1 : ℝ) / (4 * (m : ℝ))) := by positivity
        linarith [hsum_bound K (fun p hp ↦ (hKI p hp).1)]
    exact ⟨x₀, interior_mono hball (Metric.ball_subset_interior_closedBall
      (Metric.mem_ball_self hε_pos))⟩

end FiniteChainOrder

section FintypeChainOrder

variable [Fintype P]

/-- Every chain-order polytope `Order.chainOrderPolytope P I` of a finite poset `P` has affine
dimension `Fintype.card P`. -/
theorem affineDim_chainOrderPolytope (I : LowerSet P) :
    Convex.affineDim (chainOrderPolytope P I) = Fintype.card P := by
  obtain ⟨x₀, hx₀⟩ := exists_mem_interior_chainOrderPolytope P I
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  have hcb : Metric.closedBall x₀ (ε / 2) ⊆ chainOrderPolytope P I :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  refine le_antisymm ((Submodule.finrank_le _).trans_eq (Module.finrank_pi ℝ)) ?_
  have hdim := Convex.affineDim_closedBall_eq_finrank x₀ (half_pos hε)
  rw [Module.finrank_pi ℝ] at hdim
  exact hdim ▸ Convex.affineDim_mono hcb

/-- For a finite poset `P`, `Order.orderPolytope P` has affine dimension `Fintype.card P`. -/
theorem affineDim_orderPolytope :
    Convex.affineDim (orderPolytope P) = Fintype.card P := by
  rw [← chainOrderPolytope_bot]; exact affineDim_chainOrderPolytope P ⊥

/-- For a finite poset `P`, `Order.chainPolytope P` has affine dimension `Fintype.card P`. -/
theorem affineDim_chainPolytope :
    Convex.affineDim (chainPolytope P) = Fintype.card P := by
  rw [← chainOrderPolytope_top]; exact affineDim_chainOrderPolytope P ⊤

end FintypeChainOrder

end ChainOrderPolytope

/-! ### Transport under order isomorphisms -/

section OrderIsoTransport

variable {P Q : Type*}

private lemma map_isChain {P Q : Type*} [LE P] [LE Q] (e : P ≃o Q) {K : Finset P}
    (hK : IsChain (· ≤ ·) (K : Set P)) :
    IsChain (· ≤ ·) ((K.map e.toEquiv.toEmbedding : Finset Q) : Set Q) := by
  rintro q₁ hq₁ q₂ hq₂ hne
  rcases Finset.mem_map.mp hq₁ with ⟨p₁, hp₁, rfl⟩
  rcases Finset.mem_map.mp hq₂ with ⟨p₂, hp₂, rfl⟩
  exact (hK hp₁ hp₂ fun h ↦ hne (congrArg e h)).imp e.map_rel_iff.mpr e.map_rel_iff.mpr

/-- Transport of `Order.orderPolytope` under an order isomorphism `e : P ≃o Q`. -/
theorem image_orderPolytope_orderIso [LE P] [LE Q] (e : P ≃o Q) :
    (fun (x : P → ℝ) (q : Q) ↦ x (e.symm q)) '' orderPolytope P = orderPolytope Q := by
  ext y
  refine ⟨?_, fun hy ↦ ⟨fun p ↦ y (e p),
      ⟨fun p ↦ hy.1 (e p), fun _ _ hp ↦ hy.2 (e.map_rel_iff.mpr hp)⟩, by funext q; simp⟩⟩
  rintro ⟨x, hx, rfl⟩
  exact ⟨fun q ↦ hx.1 (e.symm q), fun _ _ hq ↦ hx.2 (e.symm.map_rel_iff.mpr hq)⟩

/-- Transport of `Order.chainPolytope` under an order isomorphism `e : P ≃o Q`. -/
theorem image_chainPolytope_orderIso [LE P] [LE Q] (e : P ≃o Q) :
    (fun (x : P → ℝ) (q : Q) ↦ x (e.symm q)) '' chainPolytope P = chainPolytope Q := by
  ext y
  refine ⟨?_, fun hy ↦ ⟨fun p ↦ y (e p), ⟨fun p ↦ hy.1 (e p), fun K hK ↦ ?_⟩, by funext q; simp⟩⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun q ↦ hx.1 (e.symm q), fun K hK ↦ ?_⟩
    simpa [Finset.sum_map] using hx.2 (K.map e.symm.toEquiv.toEmbedding) (map_isChain e.symm hK)
  · simpa [Finset.sum_map] using hy.2 (K.map e.toEquiv.toEmbedding) (map_isChain e hK)

private lemma mem_chainOrderPolytope_comp_symm [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) {I : LowerSet P} {x : P → ℝ} (hx : x ∈ chainOrderPolytope P I) :
    (fun q : Q ↦ x (e.symm q)) ∈ chainOrderPolytope Q (LowerSet.map e I) := by
  refine ⟨fun q hq ↦ hx.1 (e.symm q) (LowerSet.mem_map.mp hq),
    fun r hr ↦ hx.2.1 (e.symm r) (mt LowerSet.mem_map.mpr hr),
    fun r r' hr hr' hlt ↦ hx.2.2.1 (e.symm r) (e.symm r')
      (mt LowerSet.mem_map.mpr hr) (mt LowerSet.mem_map.mpr hr') (e.symm.lt_iff_lt.mpr hlt),
    fun r hr K hKI hK ↦ ?_, fun K hKI hK ↦ ?_⟩
  · simpa [Finset.sum_map] using hx.2.2.2.1 (e.symm r) (mt LowerSet.mem_map.mpr hr)
      (K.map e.symm.toEquiv.toEmbedding) (fun p hp ↦ by
        rcases Finset.mem_map.mp hp with ⟨q, hq, rfl⟩
        exact ⟨LowerSet.mem_map.mp (hKI q hq).1, e.symm.lt_iff_lt.mpr (hKI q hq).2⟩)
      (map_isChain e.symm hK)
  · simpa [Finset.sum_map] using hx.2.2.2.2 (K.map e.symm.toEquiv.toEmbedding) (fun p hp ↦ by
      rcases Finset.mem_map.mp hp with ⟨q, hq, rfl⟩
      exact LowerSet.mem_map.mp (hKI q hq)) (map_isChain e.symm hK)

/-- Transport of `Order.chainOrderPolytope` under an order isomorphism `e : P ≃o Q`. -/
theorem image_chainOrderPolytope_orderIso [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) (I : LowerSet P) :
    (fun (x : P → ℝ) (q : Q) ↦ x (e.symm q)) '' chainOrderPolytope P I =
      chainOrderPolytope Q (LowerSet.map e I) := by
  ext y
  refine ⟨by rintro ⟨x, hx, rfl⟩; exact mem_chainOrderPolytope_comp_symm e hx, fun hy ↦ ?_⟩
  refine ⟨fun p ↦ y (e p), ?_, by funext q; simp⟩
  have h := mem_chainOrderPolytope_comp_symm e.symm hy
  simpa using h

end OrderIsoTransport

/-! ### The five-element poset $X$ and induced subposet containment -/

section PosetX

/-- The five-element poset $X$ with elements $a, b < c < g, h$, where $a \parallel b$ and
$g \parallel h$. -/
inductive PosetX : Type
  | /-- First minimal element $a$. -/ a : PosetX
  | /-- Second minimal element $b$. -/ b : PosetX
  | /-- Central element $c$ with $a, b < c < g, h$. -/ c : PosetX
  | /-- First maximal element $g$. -/ g : PosetX
  | /-- Second maximal element $h$. -/ h : PosetX
  deriving DecidableEq

namespace PosetX

/-- Explicit five-element `Fintype` instance on `Order.PosetX`. -/
instance instFintype : Fintype PosetX where
  elems := {.a, .b, .c, .g, .h}
  complete x := by cases x <;> simp

/-- `Order.PosetX` is nontrivial. -/
instance instNontrivial : Nontrivial PosetX := ⟨⟨.a, .b, by decide⟩⟩

/-- The cardinality of `Order.PosetX` is `5`. -/
@[simp] theorem card_eq_five : Fintype.card PosetX = 5 := by decide

/-- Boolean order relation on `Order.PosetX`: $a, b < c < g, h$, $a \parallel b$,
$g \parallel h$. -/
def leBool : PosetX → PosetX → Bool
  | .a, .a | .a, .c | .a, .g | .a, .h => true
  | .b, .b | .b, .c | .b, .g | .b, .h => true
  | .c, .c | .c, .g | .c, .h => true
  | .g, .g => true
  | .h, .h => true
  | _, _ => false

/-- Partial order instance on `Order.PosetX` with $a, b < c < g, h$, $a \parallel b$,
$g \parallel h$. -/
instance instPartialOrder : PartialOrder PosetX where
  le x y := leBool x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide

/-- Decidability of `≤` on `Order.PosetX`. -/
instance instDecidableLE : DecidableRel (· ≤ · : PosetX → PosetX → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

/-- Decidability of `<` on `Order.PosetX`. -/
instance instDecidableLT : DecidableRel (· < · : PosetX → PosetX → Prop) :=
  fun x y ↦ decidable_of_iff (x ≤ y ∧ ¬ y ≤ x) lt_iff_le_not_ge.symm

/-- Definitional characterization of `≤` on `Order.PosetX`. -/
theorem le_iff_leBool {x y : PosetX} : x ≤ y ↔ leBool x y = true := Iff.rfl

end PosetX

/-- A partial order `P` **contains $X$** (`Order.ContainsPosetX P`) if it admits an order embedding
from `Order.PosetX`, i.e., contains an induced subposet isomorphic to $X$. -/
def ContainsPosetX (P : Type*) [PartialOrder P] : Prop := Nonempty (PosetX ↪o P)

/-- Definitional characterization of `Order.ContainsPosetX`. -/
theorem containsPosetX_def (P : Type*) [PartialOrder P] :
    ContainsPosetX P = Nonempty (PosetX ↪o P) := rfl

/-- Explicit five-element characterization of `Order.ContainsPosetX P`: `P` contains $X$ as an
induced subposet if and only if there exist five elements $a, b, c, g, h \in P$ satisfying
$a, b < c < g, h$, $a \parallel b$, and $g \parallel h$. -/
@[simp, grind =] theorem containsPosetX_iff_exists {P : Type*} [PartialOrder P] :
    ContainsPosetX P ↔
      ∃ a b c g h : P,
        a < c ∧ b < c ∧ c < g ∧ c < h ∧ ¬ a ≤ b ∧ ¬ b ≤ a ∧ ¬ g ≤ h ∧ ¬ h ≤ g := by
  constructor
  · rintro ⟨f⟩
    exact ⟨f .a, f .b, f .c, f .g, f .h,
      f.lt_iff_lt.mpr (by decide), f.lt_iff_lt.mpr (by decide),
      f.lt_iff_lt.mpr (by decide), f.lt_iff_lt.mpr (by decide),
      fun h ↦ absurd (f.le_iff_le.mp h) (by decide),
      fun h ↦ absurd (f.le_iff_le.mp h) (by decide),
      fun h ↦ absurd (f.le_iff_le.mp h) (by decide),
      fun h ↦ absurd (f.le_iff_le.mp h) (by decide)⟩
  · rintro ⟨a, b, c, g, h, hac, hbc, hcg, hch, hab, hba, hgh, hhg⟩
    let toFun : PosetX → P
      | .a => a | .b => b | .c => c | .g => g | .h => h
    have hmap : ∀ x y : PosetX, toFun x ≤ toFun y ↔ x ≤ y := fun x y ↦ by
      cases x <;> cases y <;>
        simp only [toFun, PosetX.le_iff_leBool, PosetX.leBool, Bool.false_eq_true, iff_true,
          iff_false] <;>
        first
        | exact le_rfl | exact hab | exact hba | exact hgh | exact hhg
        | exact hac.le | exact hbc.le | exact hcg.le | exact hch.le
        | exact (hac.trans hcg).le | exact (hac.trans hch).le
        | exact (hbc.trans hcg).le | exact (hbc.trans hch).le
        | exact hac.not_ge | exact hbc.not_ge | exact hcg.not_ge | exact hch.not_ge
        | exact (hac.trans hcg).not_ge | exact (hac.trans hch).not_ge
        | exact (hbc.trans hcg).not_ge | exact (hbc.trans hch).not_ge
    exact ⟨⟨⟨toFun, fun x y hxy ↦
      le_antisymm ((hmap x y).mp hxy.le) ((hmap y x).mp hxy.ge)⟩, hmap _ _⟩⟩

/-- Positive witness: `Order.PosetX` contains itself as an induced subposet. -/
theorem containsPosetX_posetX : ContainsPosetX PosetX := ⟨RelEmbedding.refl (· ≤ ·)⟩

/-- No linear order contains `Order.PosetX` (since $X$ has incomparable elements). -/
theorem not_containsPosetX_linearOrder (P : Type*) [LinearOrder P] : ¬ ContainsPosetX P := by
  rw [containsPosetX_iff_exists]
  rintro ⟨a, b, _, _, _, _, _, _, _, hab, hba, _, _⟩
  exact (le_total a b).elim hab hba

/-- Negative witness on a nontrivial 5-element poset: `Fin 5` does not contain `Order.PosetX`. -/
theorem not_containsPosetX_fin_five : ¬ ContainsPosetX (Fin 5) :=
  not_containsPosetX_linearOrder (Fin 5)

/-- Any finite poset containing `Order.PosetX` has at least `5` elements. -/
theorem ContainsPosetX.five_le_card {P : Type*} [PartialOrder P] [Fintype P]
    (h : ContainsPosetX P) : 5 ≤ Fintype.card P := by
  obtain ⟨f⟩ := h
  simpa [PosetX.card_eq_five] using Fintype.card_le_of_injective f f.injective

/-- Induced-subposet containment of `Order.PosetX` transfers forward along any order embedding. -/
theorem ContainsPosetX.of_orderEmbedding {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ↪o Q) (h : ContainsPosetX P) : ContainsPosetX Q :=
  h.map fun f ↦ f.trans e

/-- Adjoining a new least element preserves containment of `Order.PosetX`. -/
theorem ContainsPosetX.withBot {P : Type*} [PartialOrder P] (h : ContainsPosetX P) :
    ContainsPosetX (WithBot P) :=
  h.of_orderEmbedding ⟨⟨WithBot.some, WithBot.coe_injective⟩, WithBot.coe_le_coe⟩

end PosetX

end Order
