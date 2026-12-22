module

public import PaperLib.GroupTheory.ElementOrderSum.Basic
public import PaperLib.GroupTheory.Order.FrobeniusCount
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Subset Element-Order Sums, Cyclic Subgroup Counts, and Cyclic Subgroup Order Sums

Reusable infrastructure for the subset element-order sum $\psi(S) = \sum_{x \in S} \mathrm{ord}(x)$,
the collection $C(G)$ of cyclic subgroups of a group $G$, the cyclic subgroup count
$n_d(G) = |\{H \le G \mid H \text{ cyclic},\; |H| = d\}|$, the cyclic subgroup order sum
$\sigma(G) = \sum_{H \in C(G)} |H|$, and exact divisor-totient and divisor-sum evaluations on
power-solution loci $S_m(G) = \{x \in G \mid x^m = 1\}$ and cyclic groups.

## Main declarations

* **Subset element-order sum (`Monoid`, `MulEquiv`)**:
  `Monoid.setElementOrderSum`, `Monoid.setElementOrderSum_def`,
  `Monoid.setElementOrderSum_of_infinite`, `Monoid.setElementOrderSum_eq_sum_toFinset`,
  `Monoid.setElementOrderSum_coe_finset`, `Monoid.setElementOrderSum_empty`,
  `Monoid.setElementOrderSum_singleton`, `Monoid.setElementOrderSum_univ`,
  `Monoid.setElementOrderSum_subgroup`, `Monoid.setElementOrderSum_mono`,
  `MulEquiv.setElementOrderSum_image`, `Monoid.setElementOrderSum_powSolSet_eq_sum_divisors`.
* **Cyclic subgroups, counts $n_d(G)$, and order sum $\sigma(G)$ (`Group`, `MulEquiv`)**:
  `Group.cyclicSubgroups`, `Group.cyclicSubgroups_def`, `Group.mem_cyclicSubgroups_iff`,
  `Group.bot_mem_cyclicSubgroups`, `Group.zpowers_mem_cyclicSubgroups`,
  `Group.cyclicSubgroupCount`, `Group.cyclicSubgroupCount_def`,
  `Group.cyclicSubgroupCount_zero`, `Group.cyclicSubgroupCount_one`,
  `MulEquiv.cyclicSubgroupCount_eq`, `Group.cyclicSubgroupOrderSum`,
  `Group.cyclicSubgroupOrderSum_def`, `Group.cyclicSubgroupOrderSum_of_infinite`,
  `Group.cyclicSubgroupOrderSum_eq_sum`, `Group.cyclicSubgroupOrderSum_pos`,
  `MulEquiv.cyclicSubgroupOrderSum_eq`.
* **Slice-count bridge and power-solution formulas (`Group`)**:
  `Group.natCard_orderSlice_eq_totient_mul_cyclicSubgroupCount`,
  `Group.setElementOrderSum_powSolSet_eq_sum_divisors`,
  `Group.cyclicSubgroupOrderSum_eq_sum_divisors`.
* **Cyclic specializations and concrete non-vacuity witnesses (`IsCyclic`, `Group`, `Monoid`)**:
  `IsCyclic.cyclicSubgroups_eq_univ`, `IsCyclic.cyclicSubgroupCount_eq`,
  `IsCyclic.cyclicSubgroupOrderSum_eq_sigma`, `IsCyclic.setElementOrderSum_powSolSet_eq`,
  `Group.cyclicSubgroupOrderSum_multiplicative_zmod`,
  `Monoid.setElementOrderSum_powSolSet_multiplicative_zmod`,
  `Group.cyclicSubgroupOrderSum_perm_fin_three`,
  `Monoid.setElementOrderSum_powSolSet_two_perm_fin_three`,
  `Group.exists_mul_not_mem_powSolSet_two_perm_fin_three`,
  `Group.cyclicSubgroupOrderSum_multiplicative_zmod_six`.

## References

* Marius Tărnăuceanu, *A new Menon-type identity derived from group actions*, arXiv:2105.12241
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Subset Element-Order Sums -/

namespace Monoid

/-- The subset element-order sum $\psi(S) = \sum_{x \in S} \mathrm{ord}(x)$ of a subset
$S \subseteq M$ of a monoid $M$, equal to $0$ when $S$ is infinite. -/
noncomputable def setElementOrderSum {M : Type*} [Monoid M] (S : Set M) : ℕ :=
  @dite ℕ S.Finite (Classical.propDecidable S.Finite)
    (fun h ↦ ∑ x ∈ h.toFinset, orderOf x) (fun _ ↦ 0)

/-- Definitional formula for `Monoid.setElementOrderSum`. -/
lemma setElementOrderSum_def {M : Type*} [Monoid M] (S : Set M) :
    setElementOrderSum S =
      @dite ℕ S.Finite (Classical.propDecidable S.Finite)
        (fun h ↦ ∑ x ∈ h.toFinset, orderOf x) (fun _ ↦ 0) := rfl

/-- On any infinite subset $S \subseteq M$, `Monoid.setElementOrderSum S = 0`. -/
@[simp, grind =]
theorem setElementOrderSum_of_infinite {M : Type*} [Monoid M] {S : Set M} (hS : ¬ S.Finite) :
    setElementOrderSum S = 0 := by
  rw [setElementOrderSum_def, dite_eq_right hS]

/-- On a finite subset $S \subseteq M$, `Monoid.setElementOrderSum S` equals the sum of
`orderOf x` over `hS.toFinset`. -/
theorem setElementOrderSum_eq_sum_toFinset {M : Type*} [Monoid M] {S : Set M} (hS : S.Finite) :
    setElementOrderSum S = ∑ x ∈ hS.toFinset, orderOf x := by
  rw [setElementOrderSum_def, dite_eq_left hS]

/-- For a `Finset` $S$ in a monoid $M$, `setElementOrderSum (S : Set M) = ∑ x ∈ S, orderOf x`. -/
@[simp, grind =]
theorem setElementOrderSum_coe_finset {M : Type*} [Monoid M] (S : Finset M) :
    setElementOrderSum (S : Set M) = ∑ x ∈ S, orderOf x := by
  rw [setElementOrderSum_eq_sum_toFinset S.finite_toSet]
  have hfin : S.finite_toSet.toFinset = S := by
    ext x
    simp
  rw [hfin]

/-- The empty subset has element-order sum $0$. -/
@[simp, grind =]
theorem setElementOrderSum_empty (M : Type*) [Monoid M] :
    setElementOrderSum (∅ : Set M) = 0 := by
  simpa using setElementOrderSum_coe_finset (∅ : Finset M)

/-- A singleton subset `{x}` has element-order sum equal to `orderOf x`. -/
@[simp, grind =]
theorem setElementOrderSum_singleton {M : Type*} [Monoid M] (x : M) :
    setElementOrderSum ({x} : Set M) = orderOf x := by
  simpa using setElementOrderSum_coe_finset ({x} : Finset M)

/-- On the whole carrier `Set.univ`, `Monoid.setElementOrderSum` agrees with
`Monoid.elementOrderSum`. -/
@[simp, grind =]
theorem setElementOrderSum_univ (M : Type*) [Monoid M] :
    setElementOrderSum (Set.univ : Set M) = Monoid.elementOrderSum M := by
  by_cases hM : Finite M
  · let _ := Fintype.ofFinite M
    rw [setElementOrderSum_eq_sum_toFinset Set.finite_univ, Set.Finite.toFinset_univ,
      Monoid.elementOrderSum_eq_sum]
  · have : Infinite M := not_finite_iff_infinite.mp hM
    have hinf : ¬ (Set.univ : Set M).Finite := fun h ↦ hM (Set.finite_univ_iff.mp h)
    rw [setElementOrderSum_of_infinite hinf, Monoid.elementOrderSum_of_infinite]

/-- On the underlying set of any subgroup $H \le G$, `Monoid.setElementOrderSum` agrees with
`Monoid.elementOrderSum H` (including infinite subgroups). -/
theorem setElementOrderSum_subgroup {G : Type*} [Group G] (H : Subgroup G) :
    setElementOrderSum (H : Set G) = Monoid.elementOrderSum H := by
  classical
  by_cases hH : (H : Set G).Finite
  · have : Finite H := hH
    let _ := Fintype.ofFinite H
    rw [setElementOrderSum_eq_sum_toFinset hH, Monoid.elementOrderSum_eq_sum]
    refine Finset.sum_bij (fun x hx ↦ (⟨x, hH.mem_toFinset.mp hx⟩ : H))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun y _ ↦ ⟨y.val, hH.mem_toFinset.mpr y.property, rfl⟩)
      fun x hx ↦ Subgroup.orderOf_coe ⟨x, hH.mem_toFinset.mp hx⟩
  · have : Infinite H := not_finite_iff_infinite.mp hH
    rw [setElementOrderSum_of_infinite hH, Monoid.elementOrderSum_of_infinite]

/-- Monotonicity of `Monoid.setElementOrderSum` for subsets $S \subseteq T$ with $T$ finite. -/
theorem setElementOrderSum_mono {M : Type*} [Monoid M] {S T : Set M}
    (hST : S ⊆ T) (hT : T.Finite) :
    setElementOrderSum S ≤ setElementOrderSum T := by
  have hS : S.Finite := hT.subset hST
  rw [setElementOrderSum_eq_sum_toFinset hS, setElementOrderSum_eq_sum_toFinset hT]
  exact Finset.sum_le_sum_of_subset (Set.Finite.toFinset_mono hST)

/-- For a finite monoid $M$ and $m \neq 0$,
$\psi(S_m(M)) = \sum_{d \mid m} d \cdot |\Omega_d(M)|$. -/
theorem setElementOrderSum_powSolSet_eq_sum_divisors {M : Type*} [Monoid M] [Finite M]
    {m : ℕ} (hm : m ≠ 0) :
    setElementOrderSum (powSolSet m M) = ∑ d ∈ m.divisors, d * Nat.card (orderSlice d M) := by
  classical
  let _ := Fintype.ofFinite M
  have hfin : (powSolSet m M).Finite := Set.toFinite _
  rw [setElementOrderSum_eq_sum_toFinset hfin]
  have hmaps : ∀ x ∈ hfin.toFinset, orderOf x ∈ m.divisors := fun x hx ↦
    Nat.mem_divisors.mpr
      ⟨orderOf_dvd_of_pow_eq_one (mem_powSolSet_iff.mp (hfin.mem_toFinset.mp hx)), hm⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd
  have hconst : ∑ x ∈ hfin.toFinset.filter (fun x ↦ orderOf x = d), orderOf x =
      (hfin.toFinset.filter (fun x ↦ orderOf x = d)).card * d := by
    rw [Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2, Finset.sum_const,
      smul_eq_mul]
  have hcard_slice : (hfin.toFinset.filter (fun x ↦ orderOf x = d)).card =
      Nat.card (orderSlice d M) := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card (orderSlice d M)]
    congr 1
    ext x
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, mem_powSolSet_iff, Set.mem_toFinset,
      mem_orderSlice_iff, and_iff_right_iff_imp]
    intro hord
    exact orderOf_dvd_iff_pow_eq_one.mp (hord ▸ hd_dvd)
  rw [hconst, hcard_slice, mul_comm]

end Monoid

namespace MulEquiv

/-- Multiplicative isomorphisms preserve subset element-order sums:
$\psi(e(S)) = \psi(S)$ for any $e : M \simeq_* N$ and $S \subseteq M$. -/
theorem setElementOrderSum_image {M N : Type*} [Monoid M] [Monoid N] (e : M ≃* N) (S : Set M) :
    Monoid.setElementOrderSum (e '' S) = Monoid.setElementOrderSum S := by
  classical
  by_cases hS : S.Finite
  · have heS : (e '' S).Finite := hS.image e
    rw [Monoid.setElementOrderSum_eq_sum_toFinset heS,
      Monoid.setElementOrderSum_eq_sum_toFinset hS,
      Set.Finite.toFinset_image e hS heS, Finset.sum_image (fun _ _ _ _ h ↦ e.injective h)]
    exact Finset.sum_congr rfl fun x _ ↦ e.orderOf_eq x
  · have heS : ¬ (e '' S).Finite := fun h ↦
      hS (Set.Finite.of_finite_image h e.injective.injOn)
    rw [Monoid.setElementOrderSum_of_infinite heS, Monoid.setElementOrderSum_of_infinite hS]

end MulEquiv

/-! ### Cyclic Subgroups, Counts, and Order Sums -/

namespace Group

/-- The set $C(G) = \{H \le G \mid H \text{ is cyclic}\}$ of all cyclic subgroups of a group $G$. -/
def cyclicSubgroups (G : Type*) [Group G] : Set (Subgroup G) :=
  {H : Subgroup G | IsCyclic H}

/-- Definitional formula for `Group.cyclicSubgroups`. -/
lemma cyclicSubgroups_def (G : Type*) [Group G] :
    cyclicSubgroups G = {H : Subgroup G | IsCyclic H} := rfl

/-- A subgroup $H \le G$ belongs to `Group.cyclicSubgroups G` if and only if $H$ is cyclic. -/
@[simp, grind =]
theorem mem_cyclicSubgroups_iff {G : Type*} [Group G] {H : Subgroup G} :
    H ∈ cyclicSubgroups G ↔ IsCyclic H := Iff.rfl

/-- The trivial subgroup $\bot \le G$ belongs to `Group.cyclicSubgroups G`. -/
theorem bot_mem_cyclicSubgroups (G : Type*) [Group G] :
    (⊥ : Subgroup G) ∈ cyclicSubgroups G :=
  mem_cyclicSubgroups_iff.mpr inferInstance

/-- Every singly-generated subgroup `Subgroup.zpowers g` belongs to `Group.cyclicSubgroups G`. -/
theorem zpowers_mem_cyclicSubgroups {G : Type*} [Group G] (g : G) :
    Subgroup.zpowers g ∈ cyclicSubgroups G :=
  mem_cyclicSubgroups_iff.mpr inferInstance

/-- The number $n_d(G)$ of cyclic subgroups of $G$ of cardinality $d$ (using `Nat.card`, hence
equal to $0$ when infinitely many such cyclic subgroups exist). -/
noncomputable def cyclicSubgroupCount (G : Type*) [Group G] (d : ℕ) : ℕ :=
  Nat.card {H : Subgroup G // IsCyclic H ∧ Nat.card H = d}

/-- Definitional formula for `Group.cyclicSubgroupCount`. -/
lemma cyclicSubgroupCount_def (G : Type*) [Group G] (d : ℕ) :
    cyclicSubgroupCount G d = Nat.card {H : Subgroup G // IsCyclic H ∧ Nat.card H = d} := rfl

/-- In any finite group $G$, there are no cyclic subgroups of cardinality $0$. -/
@[simp]
theorem cyclicSubgroupCount_zero (G : Type*) [Group G] [Finite G] :
    cyclicSubgroupCount G 0 = 0 := by
  rw [cyclicSubgroupCount_def]
  have : IsEmpty {H : Subgroup G // IsCyclic H ∧ Nat.card H = 0} :=
    ⟨fun ⟨H, _, h0⟩ ↦ (Nat.card_pos (α := H)).ne' h0⟩
  exact Nat.card_of_isEmpty

/-- Every group $G$ has a unique cyclic subgroup of cardinality $1$, namely $\bot$. -/
@[simp]
theorem cyclicSubgroupCount_one (G : Type*) [Group G] :
    cyclicSubgroupCount G 1 = 1 := by
  rw [cyclicSubgroupCount_def]
  have : Unique {H : Subgroup G // IsCyclic H ∧ Nat.card H = 1} :=
    { default := ⟨⊥, inferInstance, by simp⟩
      uniq := fun ⟨H, _, h1⟩ ↦ Subtype.ext ((Subgroup.eq_bot_iff_card H).mpr h1) }
  exact Nat.card_unique

/-- The cyclic subgroup order sum $\sigma(G) = \sum_{H \in C(G)} |H|$ of a finite group $G$,
equal to $0$ on infinite groups. -/
noncomputable def cyclicSubgroupOrderSum (G : Type*) [Group G] : ℕ :=
  @dite ℕ (Finite G) (Classical.propDecidable (Finite G))
    (fun _ ↦ let _ := Fintype.ofFinite (cyclicSubgroups G); ∑ H : cyclicSubgroups G, Nat.card H.val)
    (fun _ ↦ 0)

/-- Definitional formula for `Group.cyclicSubgroupOrderSum`. -/
lemma cyclicSubgroupOrderSum_def (G : Type*) [Group G] :
    cyclicSubgroupOrderSum G =
      @dite ℕ (Finite G) (Classical.propDecidable (Finite G))
        (fun _ ↦ let _ := Fintype.ofFinite (cyclicSubgroups G);
          ∑ H : cyclicSubgroups G, Nat.card H.val)
        (fun _ ↦ 0) := rfl

/-- On any infinite group $G$, `Group.cyclicSubgroupOrderSum G = 0`. -/
@[simp, grind =]
theorem cyclicSubgroupOrderSum_of_infinite (G : Type*) [Group G] [Infinite G] :
    cyclicSubgroupOrderSum G = 0 := by
  rw [cyclicSubgroupOrderSum_def, dite_eq_right (not_finite_iff_infinite.mpr inferInstance)]

/-- Sum formula for `Group.cyclicSubgroupOrderSum G` over `Finset.univ.filter (IsCyclic ·)`. -/
theorem cyclicSubgroupOrderSum_eq_sum (G : Type*) [Group G] [Finite G]
    [Fintype (Subgroup G)] [DecidablePred fun H : Subgroup G ↦ IsCyclic H] :
    cyclicSubgroupOrderSum G =
      ∑ H ∈ Finset.univ.filter (fun H : Subgroup G ↦ IsCyclic H), Nat.card H := by
  rw [cyclicSubgroupOrderSum_def, dite_eq_left ‹Finite G›]
  dsimp only
  let _ := Fintype.ofFinite (cyclicSubgroups G)
  let e : ↥(cyclicSubgroups G) ≃ ↥(Finset.univ.filter (fun H : Subgroup G ↦ IsCyclic H)) :=
    { toFun := fun H ↦ ⟨H.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.property⟩⟩
      invFun := fun H ↦ ⟨H.val, (Finset.mem_filter.mp H.property).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.sum_equiv e (fun H ↦ Nat.card H.val) (fun H ↦ Nat.card H.val) (fun _ ↦ rfl),
    Finset.sum_coe_sort (Finset.univ.filter (fun H : Subgroup G ↦ IsCyclic H))
      (fun H ↦ Nat.card H)]

/-- Every finite group has positive cyclic subgroup order sum. -/
theorem cyclicSubgroupOrderSum_pos (G : Type*) [Group G] [Finite G] :
    0 < cyclicSubgroupOrderSum G := by
  classical
  let _ := Fintype.ofFinite (Subgroup G)
  rw [cyclicSubgroupOrderSum_eq_sum]
  have hbot : (⊥ : Subgroup G) ∈ Finset.univ.filter (fun H : Subgroup G ↦ IsCyclic H) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, inferInstance⟩
  exact lt_of_lt_of_le (by simp : 0 < Nat.card (⊥ : Subgroup G))
    (Finset.single_le_sum (f := fun H : Subgroup G ↦ Nat.card H)
      (fun _ _ ↦ Nat.zero_le _) hbot)

end Group

namespace MulEquiv

/-- Isomorphic groups have equal cyclic subgroup counts $n_d(G) = n_d(H)$ for all
$d \in \mathbb{N}$. -/
theorem cyclicSubgroupCount_eq {G H : Type*} [Group G] [Group H] (e : G ≃* H) (d : ℕ) :
    Group.cyclicSubgroupCount G d = Group.cyclicSubgroupCount H d := by
  rw [Group.cyclicSubgroupCount_def, Group.cyclicSubgroupCount_def]
  refine Nat.card_congr
    { toFun := fun K ↦ ⟨e.mapSubgroup K.val,
        (e.subgroupMap K.val).isCyclic.mp K.property.1,
        (Nat.card_congr (e.subgroupMap K.val).toEquiv).symm.trans K.property.2⟩
      invFun := fun L ↦ ⟨e.symm.mapSubgroup L.val,
        (e.symm.subgroupMap L.val).isCyclic.mp L.property.1,
        (Nat.card_congr (e.symm.subgroupMap L.val).toEquiv).symm.trans L.property.2⟩
      left_inv := fun K ↦ Subtype.ext (e.mapSubgroup.left_inv K.val)
      right_inv := fun L ↦ Subtype.ext (e.mapSubgroup.right_inv L.val) }

/-- Isomorphic groups have equal cyclic subgroup order sums $\sigma(G) = \sigma(H)$. -/
theorem cyclicSubgroupOrderSum_eq {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.cyclicSubgroupOrderSum G = Group.cyclicSubgroupOrderSum H := by
  classical
  by_cases hG : Finite G
  · have hH : Finite H := Finite.of_equiv G e.toEquiv
    let _ := Fintype.ofFinite (Subgroup G)
    let _ := Fintype.ofFinite (Subgroup H)
    rw [Group.cyclicSubgroupOrderSum_eq_sum G, Group.cyclicSubgroupOrderSum_eq_sum H]
    refine Finset.sum_nbij' (fun K ↦ e.mapSubgroup K) (fun L ↦ e.symm.mapSubgroup L)
      (fun K hK ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (e.subgroupMap K).isCyclic.mp (Finset.mem_filter.mp hK).2⟩)
      (fun L hL ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (e.symm.subgroupMap L).isCyclic.mp (Finset.mem_filter.mp hL).2⟩)
      (fun K _ ↦ e.mapSubgroup.left_inv K)
      (fun L _ ↦ e.mapSubgroup.right_inv L)
      (fun K _ ↦ Nat.card_congr (e.subgroupMap K).toEquiv)
  · have : Infinite G := not_finite_iff_infinite.mp hG
    have : Infinite H := (Equiv.infinite_iff e.toEquiv).mp inferInstance
    simp

end MulEquiv

/-! ### Exact-Order Slices, Power-Solution Loci, and Cyclic Subgroup Counts -/

namespace Group

/-- In any finite group $G$, for every $d \in \mathbb{N}$, the cardinality of the exact-order-$d$
slice satisfies $|\Omega_d(G)| = \varphi(d) \cdot n_d(G)$. -/
theorem natCard_orderSlice_eq_totient_mul_cyclicSubgroupCount {G : Type*} [Group G] [Finite G]
    (d : ℕ) :
    Nat.card (Monoid.orderSlice d G) = d.totient * cyclicSubgroupCount G d := by
  classical
  rcases eq_or_ne d 0 with rfl | hd
  · have hemp : Monoid.orderSlice 0 G = ∅ := by
      ext x
      simp only [Monoid.mem_orderSlice_iff, Set.mem_empty_iff_false, iff_false]
      exact (orderOf_pos x).ne'
    simp [hemp]
  · let _ := Fintype.ofFinite G
    let _ := Fintype.ofFinite (Subgroup G)
    let Ω : Finset G := Finset.univ.filter fun x : G ↦ orderOf x = d
    let C : Finset (Subgroup G) :=
      Finset.univ.filter fun H : Subgroup G ↦ IsCyclic H ∧ Nat.card H = d
    have hΩ_card : Nat.card (Monoid.orderSlice d G) = Ω.card := by
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card (Monoid.orderSlice d G)]
      congr 1; ext; simp [Ω]
    have hC_card : cyclicSubgroupCount G d = C.card := by
      rw [cyclicSubgroupCount_def, Nat.card_eq_fintype_card, ← Fintype.card_coe C]
      refine Fintype.card_congr
        { toFun := fun H ↦ ⟨H.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.property⟩⟩
          invFun := fun H ↦ ⟨H.val, (Finset.mem_filter.mp H.property).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    have hmaps : Set.MapsTo (fun x : G ↦ Subgroup.zpowers x) ↑Ω ↑C := fun x hx ↦ by
      have hx_ord : orderOf x = d := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, inferInstance, by rw [Nat.card_zpowers, hx_ord]⟩)
    rw [hΩ_card, Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib : ∀ H ∈ C, (Ω.filter fun x ↦ Subgroup.zpowers x = H).card = d.totient := by
      intro H hH
      obtain ⟨_, hH_cyc, hH_card⟩ := Finset.mem_filter.mp hH
      let _ : Fintype H := Fintype.ofFinite H
      have hcard_eq : (Ω.filter fun x ↦ Subgroup.zpowers x = H).card =
          (Finset.univ.filter fun a : H ↦ orderOf a = d).card := by
        rw [← Fintype.card_coe, ← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun := fun x ↦
              have hx_ord : orderOf x.val = d :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp x.property).1).2
              have hx_zp : Subgroup.zpowers x.val = H := (Finset.mem_filter.mp x.property).2
              ⟨⟨x.val, le_of_eq hx_zp (Subgroup.mem_zpowers x.val)⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx_ord⟩⟩
            invFun := fun y ↦
              have hy_ord : orderOf y.val.val = d := by
                simpa [Subgroup.orderOf_coe] using (Finset.mem_filter.mp y.property).2
              have hy_zp : Subgroup.zpowers y.val.val = H :=
                Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr y.val.property)
                  (by rw [Nat.card_zpowers, hy_ord, hH_card])
              ⟨y.val.val, Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_ord⟩, hy_zp⟩⟩
            left_inv := fun _ ↦ by ext; rfl
            right_inv := fun _ ↦ by ext; rfl }
      rw [hcard_eq]
      rw [Nat.card_eq_fintype_card] at hH_card
      exact @IsCyclic.card_orderOf_eq_totient H _ hH_cyc _ d hH_card.symm.dvd
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, hC_card, mul_comm]

/-- For a finite group $G$ and $m \neq 0$,
$\psi(S_m(G)) = \sum_{d \mid m} d \cdot \varphi(d) \cdot n_d(G)$. -/
theorem setElementOrderSum_powSolSet_eq_sum_divisors {G : Type*} [Group G] [Finite G]
    {m : ℕ} (hm : m ≠ 0) :
    Monoid.setElementOrderSum (Monoid.powSolSet m G) =
      ∑ d ∈ m.divisors, d * d.totient * cyclicSubgroupCount G d := by
  rw [Monoid.setElementOrderSum_powSolSet_eq_sum_divisors hm]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [natCard_orderSlice_eq_totient_mul_cyclicSubgroupCount, mul_assoc]

/-- For every finite group $G$,
$\sigma(G) = \sum_{d \mid |G|} d \cdot n_d(G)$. -/
theorem cyclicSubgroupOrderSum_eq_sum_divisors (G : Type*) [Group G] [Finite G] :
    cyclicSubgroupOrderSum G = ∑ d ∈ (Nat.card G).divisors, d * cyclicSubgroupCount G d := by
  classical
  let _ := Fintype.ofFinite (Subgroup G)
  rw [cyclicSubgroupOrderSum_eq_sum]
  let s := Finset.univ.filter (fun H : Subgroup G ↦ IsCyclic H)
  have hmaps : ∀ H ∈ s, Nat.card H ∈ (Nat.card G).divisors := fun H _ ↦
    Nat.mem_divisors.mpr ⟨Subgroup.card_subgroup_dvd_card H, Nat.card_pos.ne'⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hconst : ∑ H ∈ s.filter (fun H : Subgroup G ↦ Nat.card H = d), Nat.card H =
      (s.filter (fun H : Subgroup G ↦ Nat.card H = d)).card * d := by
    rw [Finset.sum_congr rfl fun H hH ↦ (Finset.mem_filter.mp hH).2, Finset.sum_const,
      smul_eq_mul]
  have hcard :
      (s.filter (fun H : Subgroup G ↦ Nat.card H = d)).card = cyclicSubgroupCount G d := by
    rw [cyclicSubgroupCount_def, Nat.card_eq_fintype_card,
      ← Fintype.card_coe (s.filter (fun H : Subgroup G ↦ Nat.card H = d))]
    refine Fintype.card_congr
      { toFun := fun H ↦
          have hmem := Finset.mem_filter.mp H.property
          ⟨H.val, (Finset.mem_filter.mp hmem.1).2, hmem.2⟩
        invFun := fun H ↦ ⟨H.val, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.property.1⟩, H.property.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hconst, hcard, mul_comm]

end Group

/-! ### Specializations to Cyclic Groups -/

namespace IsCyclic

/-- In a cyclic group $G$, every subgroup is cyclic: $C(G) = \mathrm{Set.univ}$. -/
@[simp]
theorem cyclicSubgroups_eq_univ (G : Type*) [Group G] [IsCyclic G] :
    Group.cyclicSubgroups G = Set.univ := by
  ext H
  simp only [Group.mem_cyclicSubgroups_iff, Set.mem_univ, iff_true]
  infer_instance

/-- In a finite cyclic group $G$, $n_d(G) = 1$ if $d \mid |G|$ and $0$ otherwise. -/
theorem cyclicSubgroupCount_eq {G : Type*} [Group G] [Finite G] [IsCyclic G] (d : ℕ) :
    Group.cyclicSubgroupCount G d = if d ∣ Nat.card G then 1 else 0 := by
  rw [Group.cyclicSubgroupCount_def]
  split_ifs with hd
  · obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
    let H₀ : Subgroup G := Subgroup.zpowers (g ^ (Nat.card G / d))
    have hH₀_card : Nat.card H₀ = d := by
      rw [Nat.card_zpowers, orderOf_pow, hg,
        Nat.gcd_eq_right (Nat.div_dvd_of_dvd hd),
        Nat.div_div_self hd Nat.card_pos.ne']
    have huniq : Unique {H : Subgroup G // IsCyclic H ∧ Nat.card H = d} :=
      { default := ⟨H₀, inferInstance, hH₀_card⟩
        uniq := fun ⟨H, _, hcard⟩ ↦
          Subtype.ext (IsCyclic.subgroup_eq_iff_card_eq.mpr (hcard.trans hH₀_card.symm)) }
    exact Nat.card_unique
  · have hemp : IsEmpty {H : Subgroup G // IsCyclic H ∧ Nat.card H = d} :=
      ⟨fun ⟨H, _, hcard⟩ ↦ hd (hcard ▸ Subgroup.card_subgroup_dvd_card H)⟩
    exact Nat.card_of_isEmpty

/-- In a finite cyclic group $G$, $\sigma(G) = \sigma_1(|G|) = \sum_{d \mid |G|} d$. -/
theorem cyclicSubgroupOrderSum_eq_sigma (G : Type*) [Group G] [Finite G] [IsCyclic G] :
    Group.cyclicSubgroupOrderSum G = ArithmeticFunction.sigma 1 (Nat.card G) := by
  rw [Group.cyclicSubgroupOrderSum_eq_sum_divisors, ArithmeticFunction.sigma_one_apply]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [IsCyclic.cyclicSubgroupCount_eq d, ite_eq_left (Nat.dvd_of_mem_divisors hd), mul_one]

/-- In a finite cyclic group $G$, for every $m \in \mathbb{N}$ (including $m = 0$),
$\psi(S_m(G)) = \psi(C_{\gcd(m, |G|)})$. -/
theorem setElementOrderSum_powSolSet_eq {G : Type*} [Group G] [Finite G] [IsCyclic G] (m : ℕ) :
    Monoid.setElementOrderSum (Monoid.powSolSet m G) =
      Nat.cyclicElementOrderSum (m.gcd (Nat.card G)) := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [Monoid.powSolSet_zero, Monoid.setElementOrderSum_univ, IsCyclic.elementOrderSum_eq G,
      Nat.gcd_zero_left]
  · rw [Group.setElementOrderSum_powSolSet_eq_sum_divisors hm]
    simp_rw [IsCyclic.cyclicSubgroupCount_eq, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    have hdiv : m.divisors.filter (fun d ↦ d ∣ Nat.card G) = (m.gcd (Nat.card G)).divisors := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      exact ⟨fun ⟨⟨hdm, _⟩, hdG⟩ ↦ ⟨⟨hdm, hdG⟩, (Nat.gcd_pos_of_pos_right m Nat.card_pos).ne'⟩,
        fun ⟨⟨hdm, hdG⟩, _⟩ ↦ ⟨⟨hdm, hm⟩, hdG⟩⟩
    rw [hdiv, ← Nat.cyclicElementOrderSum_eq_sum_divisors
      (Nat.gcd_pos_of_pos_right m Nat.card_pos)]

end IsCyclic

/-- Specialization of $\sigma(G)$ to $\mathrm{Multiplicative}(\mathbb{Z}/n\mathbb{Z})$:
$\sigma(C_n) = \sigma_1(n)$ for all $n \in \mathbb{N}$ (including $n = 0$). -/
@[simp]
theorem Group.cyclicSubgroupOrderSum_multiplicative_zmod (n : ℕ) :
    Group.cyclicSubgroupOrderSum (Multiplicative (ZMod n)) = ArithmeticFunction.sigma 1 n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have : NeZero n := ⟨hn⟩
    rw [IsCyclic.cyclicSubgroupOrderSum_eq_sigma, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod]

/-- Specialization of $\psi(S_m(G))$ to $\mathrm{Multiplicative}(\mathbb{Z}/n\mathbb{Z})$ for
nonzero $n$: $\psi(S_m(C_n)) = \psi(C_{\gcd(m, n)})$. -/
theorem Monoid.setElementOrderSum_powSolSet_multiplicative_zmod (m n : ℕ) [NeZero n] :
    Monoid.setElementOrderSum (Monoid.powSolSet m (Multiplicative (ZMod n))) =
      Nat.cyclicElementOrderSum (m.gcd n) := by
  rw [IsCyclic.setElementOrderSum_powSolSet_eq, Nat.card_congr Multiplicative.toAdd,
    Nat.card_zmod]

/-! ### Concrete Non-Vacuity Witnesses -/

section ConcreteWitnesses

private lemma perm_fin_three_card : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  decide

private lemma perm_fin_three_orderSlice_two :
    Nat.card (Monoid.orderSlice 2 (Equiv.Perm (Fin 3))) = 3 := by
  have hsum := Monoid.natCard_powSolSet_eq_sum_divisors (M := Equiv.Perm (Fin 3))
    (by decide : 2 ≠ 0)
  have hS2 : Nat.card (Monoid.powSolSet 2 (Equiv.Perm (Fin 3))) = 4 :=
    Group.natCard_powSolSet_perm_fin_three.2.2.1
  have h1 : Nat.card (Monoid.orderSlice 1 (Equiv.Perm (Fin 3))) = 1 := by simp
  have hdiv : (2 : ℕ).divisors = {1, 2} := by decide
  rw [hS2, hdiv, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), h1] at hsum
  omega

private lemma perm_fin_three_orderSlice_three :
    Nat.card (Monoid.orderSlice 3 (Equiv.Perm (Fin 3))) = 2 := by
  have hsum := Monoid.natCard_powSolSet_eq_sum_divisors (M := Equiv.Perm (Fin 3))
    (by decide : 3 ≠ 0)
  have hS3 : Nat.card (Monoid.powSolSet 3 (Equiv.Perm (Fin 3))) = 3 :=
    Group.natCard_powSolSet_perm_fin_three.2.2.2
  have h1 : Nat.card (Monoid.orderSlice 1 (Equiv.Perm (Fin 3))) = 1 := by simp
  have hdiv : (3 : ℕ).divisors = {1, 3} := by decide
  rw [hS3, hdiv, Finset.sum_pair (by decide : (1 : ℕ) ≠ 3), h1] at hsum
  omega

private lemma perm_fin_three_orderSlice_six :
    Nat.card (Monoid.orderSlice 6 (Equiv.Perm (Fin 3))) = 0 := by
  have hsum := Monoid.natCard_powSolSet_eq_sum_divisors (M := Equiv.Perm (Fin 3))
    (by decide : 6 ≠ 0)
  have hpow6 : Monoid.powSolSet 6 (Equiv.Perm (Fin 3)) = Set.univ := by
    ext x
    simp only [Monoid.mem_powSolSet_iff, Set.mem_univ, iff_true]
    rw [← perm_fin_three_card]
    exact pow_card_eq_one'
  have hS6 : Nat.card (Monoid.powSolSet 6 (Equiv.Perm (Fin 3))) = 6 := by
    rw [hpow6, Nat.card_coe_set_eq, Set.ncard_univ, perm_fin_three_card]
  have h1 : Nat.card (Monoid.orderSlice 1 (Equiv.Perm (Fin 3))) = 1 := by simp
  have hdiv : (6 : ℕ).divisors = {1, 2, 3, 6} := by decide
  rw [hS6, hdiv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide : (3 : ℕ) ≠ 6), h1,
    perm_fin_three_orderSlice_two, perm_fin_three_orderSlice_three] at hsum
  omega

/-- Non-abelian witness on $S_3 = \mathrm{Equiv.Perm}\ (\mathrm{Fin}\ 3)$:
$\sigma(S_3) = 1 \cdot 1 + 2 \cdot 3 + 3 \cdot 1 + 6 \cdot 0 = 10$. -/
theorem Group.cyclicSubgroupOrderSum_perm_fin_three :
    Group.cyclicSubgroupOrderSum (Equiv.Perm (Fin 3)) = 10 := by
  have hc2 : Group.cyclicSubgroupCount (Equiv.Perm (Fin 3)) 2 = 3 := by
    have h := Group.natCard_orderSlice_eq_totient_mul_cyclicSubgroupCount
      (G := Equiv.Perm (Fin 3)) 2
    rw [perm_fin_three_orderSlice_two, show (2 : ℕ).totient = 1 by decide, one_mul] at h
    exact h.symm
  have hc3 : Group.cyclicSubgroupCount (Equiv.Perm (Fin 3)) 3 = 1 := by
    have h := Group.natCard_orderSlice_eq_totient_mul_cyclicSubgroupCount
      (G := Equiv.Perm (Fin 3)) 3
    rw [perm_fin_three_orderSlice_three, show (3 : ℕ).totient = 2 by decide] at h
    omega
  have hc6 : Group.cyclicSubgroupCount (Equiv.Perm (Fin 3)) 6 = 0 := by
    have h := Group.natCard_orderSlice_eq_totient_mul_cyclicSubgroupCount
      (G := Equiv.Perm (Fin 3)) 6
    rw [perm_fin_three_orderSlice_six, show (6 : ℕ).totient = 2 by decide] at h
    omega
  rw [Group.cyclicSubgroupOrderSum_eq_sum_divisors, perm_fin_three_card,
    show (6 : ℕ).divisors = {1, 2, 3, 6} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide : (3 : ℕ) ≠ 6),
    Group.cyclicSubgroupCount_one, hc2, hc3, hc6]
  norm_num

/-- Non-abelian power-solution sum witness on $S_3$:
$\psi(S_2(S_3)) = 1 + 2 + 2 + 2 = 7$. -/
theorem Monoid.setElementOrderSum_powSolSet_two_perm_fin_three :
    Monoid.setElementOrderSum (Monoid.powSolSet 2 (Equiv.Perm (Fin 3))) = 7 := by
  rw [Monoid.setElementOrderSum_powSolSet_eq_sum_divisors (by decide : 2 ≠ 0),
    show (2 : ℕ).divisors = {1, 2} by decide,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
    Monoid.orderSlice_one, Nat.card_coe_set_eq, Set.ncard_singleton,
    perm_fin_three_orderSlice_two]

/-- Non-subgroup witness for $S_2(S_3)$: two involutions in $S_3$ whose product does not lie in
$S_2(S_3)$, demonstrating that $S_m(G)$ need not be a subgroup in a non-abelian group. -/
theorem Group.exists_mul_not_mem_powSolSet_two_perm_fin_three :
    ∃ x ∈ Monoid.powSolSet 2 (Equiv.Perm (Fin 3)),
      ∃ y ∈ Monoid.powSolSet 2 (Equiv.Perm (Fin 3)),
        x * y ∉ Monoid.powSolSet 2 (Equiv.Perm (Fin 3)) := by
  refine ⟨Equiv.swap 0 1, ?_, Equiv.swap 1 2, ?_, ?_⟩
  · simp [Monoid.mem_powSolSet_iff, sq]
  · simp [Monoid.mem_powSolSet_iff, sq]
  · rw [Monoid.mem_powSolSet_iff]
    decide

/-- Cyclic witness on $\mathrm{Multiplicative}(\mathbb{Z}/6\mathbb{Z})$:
$\sigma(C_6) = \sigma_1(6) = 1 + 2 + 3 + 6 = 12$. -/
theorem Group.cyclicSubgroupOrderSum_multiplicative_zmod_six :
    Group.cyclicSubgroupOrderSum (Multiplicative (ZMod 6)) = 12 := by
  rw [Group.cyclicSubgroupOrderSum_multiplicative_zmod, ArithmeticFunction.sigma_one_apply]
  decide

end ConcreteWitnesses
