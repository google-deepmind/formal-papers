module

public import PaperLib.GroupTheory.FiniteAbelian.InvariantFactors
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Order.Lattice.Nat

import PaperLib.Combinatorics.Additive.Kneser
import PaperLib.Combinatorics.Additive.NathansonSarkozy
import PaperLib.GroupTheory.FiniteAbelian.SubgroupDuality
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generating Diameter of Finite Abelian Groups by Addition Only

This module develops the theory of generating finite abelian groups by addition only (without
taking inverses), following B. Klopsch and V. F. Lev, "Generating abelian groups by addition
only", *Forum Mathematicum* 21(1), 23--41 (2009), under standard Lean axioms.

Given a subset $H$ of an additive commutative group $G$, `AddCommGroup.boundedSums H k` is the set
of sums of at most $k$ elements of $H$, `AddCommGroup.genDiamWith H` is the least $k$ whose
bounded sums exhaust $G$, and `AddCommGroup.genDiam G` is the supremum of `genDiamWith H` over all
generating subsets $H$ of $G$. We establish the invariant-factor formula
$$\mathrm{diam}^+(G) = \sum_{i=1}^r (d_i - 1)$$
via subgroup--quotient duality and prime-power torsion interlacing, together with the exact
extremal cardinality formula for generating subsets of $\mathbb{Z}/\delta\mathbb{Z}$ of prescribed
minimum diameter via the iterated Kneser stabilizer bound.

## Main declarations

* `AddCommGroup.boundedSums`,
  `AddCommGroup.addSubmonoid_closure_eq_top_iff_addSubgroup_closure_eq_top`,
  `AddCommGroup.exists_boundedSums_eq_univ`: sums of at most $k$ elements from $H$ and finite
  saturation for subgroup-generating sets.
* `AddCommGroup.genDiamWith`, `AddCommGroup.genDiam`: generating diameter of a subset $H$ and
  worst-case generating diameter $\mathrm{diam}^+(G)$ over all generating subsets.
* `AddCommGroup.genDiam_eq_sum_invariantFactors_sub_one`: the Klopsch--Lev invariant-factor
  formula $\mathrm{diam}^+(G) = \sum (d_i - 1)$, with corollaries
  `AddCommGroup.genDiam_eq_zero_iff`, `AddCommGroup.genDiam_pos_of_nontrivial`,
  `AddCommGroup.genDiam_le_card_sub_one`, `AddCommGroup.genDiam_zmod`, and
  `AddCommGroup.genDiam_klein`.
* `AddCommGroup.maxGenSetCardAtDiam`, `ZMod.maxGenSetCardAtDiam_eq`,
  `ZMod.maxGenSetCardAtDiam_half_add_one`: extremal cardinality of generating subsets at
  prescribed generating diameter and exact evaluation on $\mathbb{Z}/\delta\mathbb{Z}$.

## References

* Martin Henk, Stefan Kuhlmann, Robert Weismantel, *On Lattice Width of Lattice-Free Polyhedra
  and Height of Hilbert Bases*, arXiv:2110.02893 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset Pointwise

namespace AddCommGroup

section BoundedSums

variable {G H' : Type*} [AddCommMonoid G] [AddCommMonoid H']

/-- The set of elements of $G$ expressible as a finite sum of at most $k$ elements from $H$
(allowing repetitions, with the empty sum giving $0$). -/
def boundedSums (H : Set G) (k : ℕ) : Set G :=
  {g : G | ∃ l ≤ k, ∃ f : Fin l → G, (∀ i, f i ∈ H) ∧ ∑ i, f i = g}

/-- Definitional equality for `AddCommGroup.boundedSums`. -/
theorem boundedSums_def (H : Set G) (k : ℕ) :
    boundedSums H k = {g : G | ∃ l ≤ k, ∃ f : Fin l → G, (∀ i, f i ∈ H) ∧ ∑ i, f i = g} := by
  rfl

theorem mem_boundedSums_iff {H : Set G} {k : ℕ} {g : G} :
    g ∈ boundedSums H k ↔ ∃ l ≤ k, ∃ f : Fin l → G, (∀ i, f i ∈ H) ∧ ∑ i, f i = g := by
  rfl

@[simp]
theorem boundedSums_zero (H : Set G) : boundedSums H 0 = {0} := by
  ext g
  simp only [mem_boundedSums_iff, Nat.le_zero, Set.mem_singleton_iff]
  refine ⟨fun ⟨l, hl, f, _, hsum⟩ ↦ ?_, fun hg ↦ ⟨0, rfl, Fin.elim0, fun i ↦ i.elim0, hg.symm⟩⟩
  subst hl; simpa using hsum.symm

theorem zero_mem_boundedSums (H : Set G) (k : ℕ) : (0 : G) ∈ boundedSums H k :=
  ⟨0, Nat.zero_le k, Fin.elim0, fun i ↦ i.elim0, Finset.sum_empty⟩

theorem boundedSums_mono {H : Set G} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    boundedSums H k₁ ⊆ boundedSums H k₂ := fun _ ⟨l, hl, f, hf, hsum⟩ ↦
  ⟨l, hl.trans hk, f, hf, hsum⟩

theorem boundedSums_subset_of_subset {H₁ H₂ : Set G} (h : H₁ ⊆ H₂) (k : ℕ) :
    boundedSums H₁ k ⊆ boundedSums H₂ k := fun _ ⟨l, hl, f, hf, hsum⟩ ↦
  ⟨l, hl, f, fun i ↦ h (hf i), hsum⟩

@[simp]
theorem boundedSums_insert_zero (H : Set G) (k : ℕ) :
    boundedSums (insert 0 H) k = boundedSums H k := by
  apply Set.Subset.antisymm _ (boundedSums_subset_of_subset (Set.subset_insert 0 H) k)
  rintro g ⟨l, hl, f, hf, rfl⟩
  classical
  let S : Finset (Fin l) := Finset.univ.filter fun i ↦ f i ∈ H
  let e : Fin (#S) ≃ S := S.equivFin.symm
  refine ⟨#S, (Finset.card_le_univ S).trans (by simpa using hl), fun j ↦ f (e j).val,
    fun j ↦ (Finset.mem_filter.mp (e j).property).2, ?_⟩
  have hsub : ∑ x : S, f x.val = ∑ i : Fin l, f i := by
    rw [Finset.sum_coe_sort S]
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_
    exact (hf i).resolve_right fun hmem ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmem⟩)
  rw [← hsub]
  exact Equiv.sum_comp e fun x : S ↦ f x.val

theorem boundedSums_image_addEquiv (e : G ≃+ H') (H : Set G) (k : ℕ) :
    boundedSums (e '' H) k = e '' boundedSums H k := by
  ext y
  simp only [mem_boundedSums_iff, Set.mem_image]
  constructor
  · rintro ⟨l, hl, f, hf, rfl⟩
    refine ⟨∑ i, e.symm (f i), ⟨l, hl, fun i ↦ e.symm (f i), ?_, rfl⟩, by simp [map_sum]⟩
    intro i; obtain ⟨x, hx, hfx⟩ := hf i; simpa [← hfx] using hx
  · rintro ⟨x, ⟨l, hl, f, hf, rfl⟩, rfl⟩
    exact ⟨l, hl, fun i ↦ e (f i), fun i ↦ ⟨f i, hf i, rfl⟩, (map_sum e f Finset.univ).symm⟩

private lemma boundedSums_add {H : Set G} {k₁ k₂ : ℕ} {x y : G}
    (hx : x ∈ boundedSums H k₁) (hy : y ∈ boundedSums H k₂) :
    x + y ∈ boundedSums H (k₁ + k₂) := by
  obtain ⟨l₁, hl₁, f₁, hf₁, rfl⟩ := hx
  obtain ⟨l₂, hl₂, f₂, hf₂, rfl⟩ := hy
  refine ⟨l₁ + l₂, Nat.add_le_add hl₁ hl₂, fun i ↦ Sum.elim f₁ f₂ (finSumFinEquiv.symm i), ?_, ?_⟩
  · intro i
    rcases h : finSumFinEquiv.symm i with j | j
    · simpa [h] using hf₁ j
    · simpa [h] using hf₂ j
  · exact (Equiv.sum_comp finSumFinEquiv.symm (Sum.elim f₁ f₂)).trans
      (Fintype.sum_sum_type (Sum.elim f₁ f₂))

private lemma nsmul_mem_boundedSums {H : Set G} {x : G} (hx : x ∈ H) {r k : ℕ} (hr : r ≤ k) :
    r • x ∈ boundedSums H k :=
  ⟨r, hr, fun _ ↦ x, fun _ ↦ hx, by simp⟩

end BoundedSums

section BoundedSumsGroup

variable {G : Type*} [AddCommGroup G]

/-- In a finite additive commutative group, a subset generates the whole group as an additive
submonoid if and only if it generates the whole group as an additive subgroup. -/
theorem addSubmonoid_closure_eq_top_iff_addSubgroup_closure_eq_top [Finite G] {H : Set G} :
    AddSubmonoid.closure H = ⊤ ↔ AddSubgroup.closure H = ⊤ := by
  constructor
  · intro hM
    rw [eq_top_iff]; intro x _
    exact AddSubmonoid.closure_le.mpr AddSubgroup.subset_closure (hM ▸ AddSubmonoid.mem_top x)
  · intro hG
    let K : AddSubgroup G :=
      { carrier := AddSubmonoid.closure H
        zero_mem' := zero_mem _
        add_mem' := add_mem
        neg_mem' := fun {x} hx ↦ by
          have hpos : 0 < addOrderOf x := (isOfFinAddOrder_of_finite x).addOrderOf_pos
          have hsum : (addOrderOf x - 1) • x + x = 0 := by
            rw [← succ_nsmul, Nat.sub_add_cancel hpos, addOrderOf_nsmul_eq_zero]
          rw [(eq_neg_of_add_eq_zero_left hsum).symm]
          exact nsmul_mem hx (addOrderOf x - 1) }
    have htop : (⊤ : AddSubgroup G) ≤ K :=
      hG ▸ (AddSubgroup.closure_le (K := K)).mpr AddSubmonoid.subset_closure
    rw [eq_top_iff]; intro x _; exact htop (AddSubgroup.mem_top x)

/-- Every subgroup-generating subset of a finite additive commutative group exhausts the group by
bounded sums at some finite length $k$. -/
theorem exists_boundedSums_eq_univ [Finite G] {H : Set G} (hH : AddSubgroup.closure H = ⊤) :
    ∃ k : ℕ, boundedSums H k = Set.univ := by
  have hM : AddSubmonoid.closure H = ⊤ :=
    addSubmonoid_closure_eq_top_iff_addSubgroup_closure_eq_top.mpr hH
  let U : AddSubmonoid G :=
    { carrier := ⋃ k : ℕ, boundedSums H k
      zero_mem' := Set.mem_iUnion.mpr ⟨0, zero_mem_boundedSums H 0⟩
      add_mem' := fun hx hy ↦ by
        obtain ⟨k₁, hx₁⟩ := Set.mem_iUnion.mp hx
        obtain ⟨k₂, hy₂⟩ := Set.mem_iUnion.mp hy
        exact Set.mem_iUnion.mpr ⟨k₁ + k₂, boundedSums_add hx₁ hy₂⟩ }
  have hle : (⊤ : AddSubmonoid G) ≤ U := hM ▸ AddSubmonoid.closure_le.mpr fun x hx ↦
    Set.mem_iUnion.mpr ⟨1, ⟨1, le_rfl, fun _ ↦ x, fun _ ↦ hx, by simp⟩⟩
  choose k hk using fun g : G ↦ Set.mem_iUnion.mp (hle (AddSubmonoid.mem_top g))
  cases nonempty_fintype G
  exact ⟨Finset.univ.sup k, Set.eq_univ_iff_forall.mpr fun g ↦
    boundedSums_mono (Finset.le_sup (Finset.mem_univ g)) (hk g)⟩

end BoundedSumsGroup

/-! ### Generating diameter of a subset and of a finite abelian group -/

section GenDiam

variable {G H' : Type*} [AddCommGroup G] [AddCommGroup H']

/-- The generating diameter of $G$ with respect to $H$, defined as the least $k \in \mathbb{N}$
such that every element of $G$ is a sum of at most $k$ elements of $H$. -/
noncomputable def genDiamWith (H : Set G) : ℕ :=
  sInf {k : ℕ | boundedSums H k = Set.univ}

/-- Definitional equality for `AddCommGroup.genDiamWith`. -/
theorem genDiamWith_def (H : Set G) :
    genDiamWith H = sInf {k : ℕ | boundedSums H k = Set.univ} := by
  rfl

theorem boundedSums_genDiamWith_eq_univ [Finite G] {H : Set G}
    (hH : AddSubgroup.closure H = ⊤) : boundedSums H (genDiamWith H) = Set.univ := by
  obtain ⟨k, hk⟩ := exists_boundedSums_eq_univ hH
  exact Nat.sInf_mem (s := {k : ℕ | boundedSums H k = Set.univ}) ⟨k, hk⟩

theorem genDiamWith_le_iff [Finite G] {H : Set G} (hH : AddSubgroup.closure H = ⊤) {k : ℕ} :
    genDiamWith H ≤ k ↔ boundedSums H k = Set.univ :=
  ⟨fun hk ↦ Set.eq_univ_of_univ_subset
      (boundedSums_genDiamWith_eq_univ hH ▸ boundedSums_mono hk),
    fun hk ↦ Nat.sInf_le hk⟩

theorem le_genDiamWith_iff [Finite G] {H : Set G} (hH : AddSubgroup.closure H = ⊤)
    {j : ℕ} (hj : 1 ≤ j) : j ≤ genDiamWith H ↔ boundedSums H (j - 1) ≠ Set.univ := by
  rw [← not_lt, ← Nat.le_sub_one_iff_lt hj, genDiamWith_le_iff hH]

@[simp]
theorem genDiamWith_insert_zero (H : Set G) : genDiamWith (insert 0 H) = genDiamWith H := by
  simp [genDiamWith_def]

theorem genDiamWith_anti_of_subset [Finite G] {H₁ H₂ : Set G}
    (hsub : H₁ ⊆ H₂) (hH₁ : AddSubgroup.closure H₁ = ⊤) :
    genDiamWith H₂ ≤ genDiamWith H₁ := by
  rw [genDiamWith_le_iff (top_unique (hH₁ ▸ AddSubgroup.closure_mono hsub))]
  exact Set.eq_univ_of_univ_subset
    (boundedSums_genDiamWith_eq_univ hH₁ ▸ boundedSums_subset_of_subset hsub _)

theorem genDiamWith_image_addEquiv (e : G ≃+ H') (H : Set G) :
    genDiamWith (e '' H) = genDiamWith H := by
  simp only [genDiamWith_def, boundedSums_image_addEquiv]
  congr 1; ext k
  simp only [Set.mem_ofPred]
  exact ⟨fun hk ↦ Set.eq_univ_iff_forall.mpr fun x ↦ by
      obtain ⟨y, hy, hxy⟩ := Set.eq_univ_iff_forall.mp hk (e x)
      exact e.injective hxy ▸ hy,
    fun hk ↦ by rw [hk, Set.image_univ_of_surjective e.surjective]⟩

end GenDiam

section GroupGenDiam

/-- The generating diameter $\mathrm{diam}^+(G)$ of an additive commutative group $G$, defined as
the supremum of `genDiamWith H` over all subgroup-generating subsets $H \subseteq G$. -/
noncomputable def genDiam (G : Type*) [AddCommGroup G] : ℕ :=
  sSup {d : ℕ | ∃ H : Set G, AddSubgroup.closure H = ⊤ ∧ d = genDiamWith H}

/-- Definitional equality for `AddCommGroup.genDiam`. -/
theorem genDiam_def (G : Type*) [AddCommGroup G] :
    genDiam G = sSup {d : ℕ | ∃ H : Set G, AddSubgroup.closure H = ⊤ ∧ d = genDiamWith H} := by
  rfl

private lemma genDiam_set_finite {G : Type*} [AddCommGroup G] [Finite G] :
    {d : ℕ | ∃ H : Set G, AddSubgroup.closure H = ⊤ ∧ d = genDiamWith H}.Finite :=
  (Set.toFinite (genDiamWith '' {H : Set G | AddSubgroup.closure H = ⊤})).subset
    fun _ ⟨H, hH, hd⟩ ↦ ⟨H, hH, hd.symm⟩

theorem genDiamWith_le_genDiam {G : Type*} [AddCommGroup G] [Finite G] {H : Set G}
    (hH : AddSubgroup.closure H = ⊤) : genDiamWith H ≤ genDiam G :=
  le_csSup genDiam_set_finite.bddAbove ⟨H, hH, rfl⟩

/-- Every finite additive commutative group admits an extremal generating subset attaining
`AddCommGroup.genDiam G`. -/
theorem exists_closure_eq_top_genDiamWith_eq {G : Type*} [AddCommGroup G] [Finite G] :
    ∃ H : Set G, AddSubgroup.closure H = ⊤ ∧ genDiamWith H = genDiam G := by
  have hne : {d : ℕ | ∃ H : Set G, AddSubgroup.closure H = ⊤ ∧ d = genDiamWith H}.Nonempty :=
    ⟨genDiamWith (Set.univ : Set G), Set.univ, AddSubgroup.closure_univ, rfl⟩
  obtain ⟨H, hH, hd⟩ := Nat.sSup_mem hne genDiam_set_finite.bddAbove
  exact ⟨H, hH, hd.symm⟩

theorem genDiam_congr {G H' : Type*} [AddCommGroup G] [AddCommGroup H'] (e : G ≃+ H') :
    genDiam G = genDiam H' := by
  simp only [genDiam_def]; congr 1; ext d
  refine ⟨fun ⟨H, hH, hd⟩ ↦ ⟨e '' H, ?_, hd.trans (genDiamWith_image_addEquiv e H).symm⟩,
    fun ⟨H, hH, hd⟩ ↦ ⟨e.symm '' H, ?_, hd.trans (genDiamWith_image_addEquiv e.symm H).symm⟩⟩
  · change AddSubgroup.closure (e.toAddMonoidHom '' H) = ⊤
    rw [← AddMonoidHom.map_closure e.toAddMonoidHom H, hH]
    exact AddSubgroup.map_top_of_surjective e.toAddMonoidHom e.surjective
  · change AddSubgroup.closure (e.symm.toAddMonoidHom '' H) = ⊤
    rw [← AddMonoidHom.map_closure e.symm.toAddMonoidHom H, hH]
    exact AddSubgroup.map_top_of_surjective e.symm.toAddMonoidHom e.symm.surjective

end GroupGenDiam

/-! ### The Klopsch--Lev invariant-factor formula -/

section KlopschLev

private lemma zmod_val_sum_le {n : ℕ} [NeZero n] {ι : Type*} (s : Finset ι) (f : ι → ZMod n) :
    (∑ i ∈ s, f i).val ≤ ∑ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ZMod.val_add]
    exact (Nat.mod_le _ _).trans (Nat.add_le_add_left ih _)

private lemma list_sum_map_eq_fin_sum {α : Type*} (L : List α) (g : α → ℕ) :
    (L.map g).sum = ∑ i : Fin L.length, g L[i] := by
  induction L with
  | nil => simp
  | cons a t ih =>
    symm
    change (∑ i : Fin (t.length + 1), g (a :: t)[i.val]) = _
    rw [Fin.sum_univ_succ]
    simp

private lemma list_prod_eq_fin_prod (L : List ℕ) : L.prod = ∏ i : Fin L.length, L[i] := by
  induction L with
  | nil => simp
  | cons a t ih =>
    symm
    change (∏ i : Fin (t.length + 1), (a :: t)[i.val]) = _
    rw [Fin.prod_univ_succ]
    simp

private lemma fin_prod_congr {N₁ N₂ : ℕ} (h : N₁ = N₂) (f : Fin N₁ → ℕ) (g : Fin N₂ → ℕ)
    (hfg : ∀ i : Fin N₁, f i = g ⟨i.val, h ▸ i.isLt⟩) : ∏ i, f i = ∏ j, g j := by
  subst h; exact Finset.prod_congr rfl fun i _ ↦ hfg i

private lemma fin_sum_congr {N₁ N₂ : ℕ} (h : N₁ = N₂) (f : Fin N₁ → ℕ) (g : Fin N₂ → ℕ)
    (hfg : ∀ i : Fin N₁, f i = g ⟨i.val, h ▸ i.isLt⟩) : ∑ i, f i = ∑ j, g j := by
  subst h; exact Finset.sum_congr rfl fun i _ ↦ hfg i

private lemma sum_invariantFactors_sub_one_le_genDiam (G : Type*) [AddCommGroup G] [Finite G] :
    ((invariantFactors G).map (fun s ↦ s - 1)).sum ≤ genDiam G := by
  set d := invariantFactors G
  have hd_chain : IsInvariantFactorChain d := isInvariantFactorChain_invariantFactors G
  obtain ⟨e⟩ := nonempty_addEquiv_invariantFactors G
  have h1 : ∀ i : Fin d.length, 1 < d[i] := fun i ↦ hd_chain.one_lt (List.getElem_mem _)
  let _ : ∀ i : Fin d.length, NeZero d[i] := fun i ↦ ⟨(h1 i).ne_bot⟩
  let P := ∀ i : Fin d.length, ZMod d[i]
  have : Finite P := Finite.of_equiv G e
  rw [genDiam_congr e]
  let H : Set P := Set.range fun i : Fin d.length ↦ Pi.single i (1 : ZMod d[i])
  have hH : AddSubgroup.closure H = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hx_eq : x = ∑ i : Fin d.length, (x i).val • Pi.single i (1 : ZMod d[i]) := by
      ext j
      rw [Finset.sum_apply, Finset.sum_eq_single j
        (fun i _ hij ↦ by simp [hij])
        (fun hj' ↦ absurd (Finset.mem_univ j) hj')]
      simp
    rw [hx_eq]
    exact sum_mem fun i _ ↦
      nsmul_mem (AddSubgroup.subset_closure (⟨i, rfl⟩ : Pi.single i (1 : ZMod d[i]) ∈ H)) _
  let g₀ : P := fun i ↦ ((d[i] - 1 : ℕ) : ZMod d[i])
  have hg₀ : g₀ ∈ boundedSums H (genDiamWith H) := by
    have hu : g₀ ∈ (Set.univ : Set P) := trivial
    rwa [← boundedSums_genDiamWith_eq_univ hH] at hu
  obtain ⟨l, hl, f, hf, hsum⟩ := hg₀
  have hrow : ∀ r : Fin l, ∑ i : Fin d.length, (f r i).val = 1 := by
    intro r; obtain ⟨j, hj⟩ := hf r
    rw [← hj, Finset.sum_eq_single j]
    · simp only [Pi.single_eq_same]; have : Fact (1 < d[j]) := ⟨h1 j⟩; exact ZMod.val_one d[j]
    · intro i _ hij; simp [Pi.single_eq_of_ne hij]
    · intro hj'; exact absurd (Finset.mem_univ j) hj'
  have htot : (d.map (fun s ↦ s - 1)).sum ≤ l := by
    rw [list_sum_map_eq_fin_sum]
    calc ∑ i : Fin d.length, (d[i] - 1)
        = ∑ i : Fin d.length, (g₀ i).val := Finset.sum_congr rfl fun i _ ↦
          (ZMod.val_natCast_of_lt (Nat.sub_lt (Nat.zero_lt_of_lt (h1 i)) Nat.one_pos)).symm
      _ = ∑ i : Fin d.length, ((∑ r : Fin l, f r) i).val := by rw [hsum]
      _ ≤ ∑ i : Fin d.length, ∑ r : Fin l, (f r i).val := Finset.sum_le_sum fun i _ ↦ by
          rw [Finset.sum_apply]; exact zmod_val_sum_le Finset.univ fun r ↦ f r i
      _ = ∑ r : Fin l, ∑ i : Fin d.length, (f r i).val := Finset.sum_comm
      _ = l := by simp [hrow]
  exact htot.trans (hl.trans (genDiamWith_le_genDiam hH))

private lemma gcd_prime_pow_eq_ite_mul {p e d : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    Nat.gcd (p ^ e) d = (if p ^ e ∣ d then p else 1) * Nat.gcd (p ^ (e - 1)) d := by
  split_ifs with hdvd
  · rw [Nat.gcd_eq_left hdvd,
      Nat.gcd_eq_left ((Nat.pow_dvd_pow p (Nat.sub_le e 1)).trans hdvd), ← pow_succ',
      Nat.sub_add_cancel he]
  · rw [one_mul]
    refine Nat.dvd_antisymm (Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _))
      (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.pow_dvd_pow p (Nat.sub_le e 1)))
        (Nat.gcd_dvd_right _ _))
    obtain ⟨i, _, hgcd⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_left (p ^ e) d)
    have hi_lt : i < e := by
      by_contra hge
      exact hdvd ((Nat.pow_dvd_pow p (not_lt.mp hge)).trans (hgcd ▸ Nat.gcd_dvd_right _ _))
    exact hgcd ▸ Nat.pow_dvd_pow p (Nat.le_sub_one_of_lt hi_lt)

private lemma prod_gcd_prime_pow_eq {N p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (v : Fin N → ℕ) :
    ∏ j : Fin N, Nat.gcd (p ^ e) (v j) =
      p ^ #{j : Fin N | p ^ e ∣ v j} * ∏ j : Fin N, Nat.gcd (p ^ (e - 1)) (v j) := by
  simp_rw [fun j ↦ gcd_prime_pow_eq_ite_mul (d := v j) hp he, Finset.prod_mul_distrib]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]

private lemma card_ker_mul_card_range_nsmul (A : Type*) [AddCommGroup A] (m : ℕ) :
    Nat.card (nsmulAddMonoidHom (α := A) m).ker *
      Nat.card (nsmulAddMonoidHom (α := A) m).range = Nat.card A := by
  let f := nsmulAddMonoidHom (α := A) m
  rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv,
    ← AddSubgroup.index_eq_card]
  exact AddSubgroup.card_mul_index f.ker

private lemma card_addSubgroup_eq_card_inf_mul_card_map {G : Type*} [AddCommGroup G]
    (H C : AddSubgroup G) :
    Nat.card H = Nat.card ↥(H ⊓ C) * Nat.card ↥(H.map (QuotientAddGroup.mk' C)) := by
  let π := QuotientAddGroup.mk' C
  let φ : H →+ H.map π := (π.comp H.subtype).codRestrict (H.map π) fun x ↦
    AddSubgroup.mem_map_of_mem π x.property
  have hsurj : Function.Surjective φ := fun ⟨_, x, hx, h⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext h⟩
  let eKer : φ.ker ≃+ ↥(H ⊓ C) :=
    { toFun := fun x ↦ ⟨x.val.val, x.val.property, (QuotientAddGroup.eq_zero_iff x.val.val).mp
        (Subtype.ext_iff.mp x.property)⟩
      invFun := fun y ↦ ⟨⟨y.val, y.property.1⟩,
        Subtype.ext ((QuotientAddGroup.eq_zero_iff y.val).mpr y.property.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  rw [← Nat.card_congr eKer.toEquiv,
    ← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv,
    ← AddSubgroup.index_eq_card]
  exact (AddSubgroup.card_mul_index φ.ker).symm

private lemma isAddCyclic_of_surjective_hom {A B : Type*} [AddGroup A] [AddGroup B]
    [hA : IsAddCyclic A] (f : A →+ B) (hf : Function.Surjective f) : IsAddCyclic B := by
  obtain ⟨g, hg⟩ := hA.exists_zsmul_surjective
  refine ⟨f g, fun b ↦ ?_⟩
  obtain ⟨a, rfl⟩ := hf b; obtain ⟨z, rfl⟩ := hg a
  exact ⟨z, (map_zsmul f z g).symm⟩

private lemma exists_nsmul_lt_of_zsmul {Z : Type*} [AddCommGroup Z] {g y : Z} {c : ℕ}
    (hc : 0 < c) (hkill : c • g = 0) (hy : ∃ z : ℤ, z • g = y) : ∃ r < c, r • g = y := by
  obtain ⟨n, rfl⟩ := hy
  have hcz : (c : ℤ) > 0 := Int.natCast_pos.mpr hc
  let r := (n % (c : ℤ)).toNat
  have hr_nonneg : 0 ≤ n % (c : ℤ) := Int.emod_nonneg n hcz.ne'
  have hr_lt : r < c := by have := Int.emod_lt_of_pos n hcz; omega
  refine ⟨r, hr_lt, ?_⟩
  have hdiv : (n / (c : ℤ)) * (c : ℤ) + (r : ℤ) = n := by
    rw [mul_comm, Int.toNat_of_nonneg hr_nonneg, Int.mul_ediv_add_emod]
  have hkill_z : (c : ℤ) • g = 0 := by rwa [natCast_zsmul]
  calc (r : ℕ) • g = (r : ℤ) • g := (natCast_zsmul g r).symm
    _ = (n / (c : ℤ)) • ((c : ℤ) • g) + (r : ℤ) • g := by rw [hkill_z, smul_zero, zero_add]
    _ = ((n / (c : ℤ)) * (c : ℤ) + (r : ℤ)) • g := by rw [← mul_zsmul, ← add_zsmul]
    _ = n • g := by rw [hdiv]

private lemma card_cyclic_le_of_nsmul_eq_zero {Z : Type*} [AddCommGroup Z] [hZ : IsAddCyclic Z]
    {p : ℕ} (hp : 0 < p) (hkill : ∀ z : Z, p • z = 0) : Nat.card Z ≤ p := by
  obtain ⟨g, hg⟩ := hZ.exists_zsmul_surjective
  have hsurj : Function.Surjective (fun i : Fin p ↦ (i : ℕ) • g) := fun z ↦ by
    obtain ⟨r, hr, hrg⟩ := exists_nsmul_lt_of_zsmul hp (hkill g) (hg z)
    exact ⟨⟨r, hr⟩, hrg⟩
  have : Finite Z := Finite.of_surjective _ hsurj
  simpa using Nat.card_le_card_of_surjective _ hsurj

private lemma interlacing_sum_le :
    ∀ (n : ℕ) (b q : Fin (n + 1) → ℕ),
      (∀ j, 1 ≤ b j) → (∀ j, 1 ≤ q j) →
      (∀ j : Fin n, q j.castSucc * b j.castSucc ≤ b j.succ) →
      (∏ j : Fin (n + 1), q j ≤ q (Fin.last n) * b (Fin.last n)) ∧
        ((∑ j : Fin (n + 1), (b j - 1)) + ((∏ j : Fin (n + 1), q j) - 1) ≤
          ∑ j : Fin (n + 1), (q j * b j - 1))
  | 0, b, q, hb, hq, _ => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, Fin.sum_univ_succ, Fin.sum_univ_zero,
      add_zero, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.last_zero]
    obtain ⟨b', hb'⟩ : ∃ b', b 0 = b' + 1 := ⟨b 0 - 1, (Nat.sub_add_cancel (hb 0)).symm⟩
    obtain ⟨q', hq'⟩ : ∃ q', q 0 = q' + 1 := ⟨q 0 - 1, (Nat.sub_add_cancel (hq 0)).symm⟩
    rw [hb', hq']
    have hmul : (q' + 1) * (b' + 1) = q' * b' + q' + b' + 1 := by ring
    rw [hmul]; omega
  | n + 1, b, q, hb, hq, hinter => by
    obtain ⟨hprod_ih, hsum_ih⟩ := interlacing_sum_le n (fun j ↦ b j.castSucc)
      (fun j ↦ q j.castSucc) (fun j ↦ hb j.castSucc) (fun j ↦ hq j.castSucc)
      (fun j ↦ hinter j.castSucc)
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc (f := fun j ↦ b j - 1),
      Fin.sum_univ_castSucc (f := fun j ↦ q j * b j - 1)]
    set P := ∏ j : Fin (n + 1), q j.castSucc
    set B := b (Fin.last (n + 1))
    set Q := q (Fin.last (n + 1))
    have hPB : P ≤ B := hprod_ih.trans (hinter (Fin.last n))
    have hP1 : 1 ≤ P := Finset.one_le_prod fun j _ ↦ hq j.castSucc
    have hQ1 : 1 ≤ Q := hq (Fin.last (n + 1))
    refine ⟨by simpa [P, Q, B, mul_comm] using Nat.mul_le_mul_right Q hPB, ?_⟩
    obtain ⟨p', hp'⟩ : ∃ p', P = p' + 1 := ⟨P - 1, (Nat.sub_add_cancel hP1).symm⟩
    obtain ⟨d, hd⟩ : ∃ d, B = P + d := ⟨B - P, (Nat.add_sub_of_le hPB).symm⟩
    obtain ⟨q', hq'⟩ : ∃ q', Q = q' + 1 := ⟨Q - 1, (Nat.sub_add_cancel hQ1).symm⟩
    have hstep : (B - 1) + (P * Q - 1) ≤ (P - 1) + (Q * B - 1) := by
      rw [hd, hp', hq']
      have h2 : (p' + 1) * (q' + 1) = p' * q' + p' + q' + 1 := by ring
      have h3 : (q' + 1) * (p' + 1 + d) = p' * q' + d * q' + p' + q' + d + 1 := by ring
      omega
    omega

private lemma dvd_of_forall_prime_pow_dvd {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ p e : ℕ, p.Prime → 1 ≤ e → p ^ e ∣ a → p ^ e ∣ b) : a ∣ b := by
  rw [← Nat.factorization_le_iff_dvd ha.ne' hb.ne']
  intro p
  rcases Nat.eq_zero_or_pos (a.factorization p) with h0 | hpos
  · simp [h0]
  · have hp : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hpos.ne')
    exact (hp.pow_dvd_iff_le_factorization hb.ne').mp
      (h p (a.factorization p) hp hpos (Nat.ordProj_dvd a p))

private lemma card_filter_ge_fin (N r : ℕ) : #{j : Fin N | r ≤ j.val} = N - r := by
  rcases le_or_gt r N with hr | hr
  · have hbij : Finset.univ.filter (fun j : Fin N ↦ r ≤ j.val) =
        Finset.image (fun k : Fin (N - r) ↦ ⟨r + k.val, by omega⟩) Finset.univ := by
      ext ⟨j, hj⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun h ↦ ⟨⟨j - r, by omega⟩, by ext; simp; omega⟩,
        fun ⟨k, hk⟩ ↦ by have := congr_arg Fin.val hk; dsimp at this; omega⟩
    rw [hbij, Finset.card_image_of_injective _ fun x y hxy ↦ by
      ext; have := congr_arg Fin.val hxy; dsimp at this; omega]
    simp
  · rw [Nat.sub_eq_zero_of_le hr.le, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _; omega

private lemma prime_pow_count_bounds {G : Type*} [AddCommGroup G] [Finite G]
    (C : AddSubgroup G) [IsAddCyclic C] {N : ℕ} (a b : Fin N → ℕ)
    (ha_gcd : ∀ m > 0, (∏ j : Fin N, Nat.gcd m (a j)) =
      Nat.card (nsmulAddMonoidHom (α := G) m).ker)
    (hb_gcd : ∀ m > 0, (∏ j : Fin N, Nat.gcd m (b j)) =
      Nat.card (nsmulAddMonoidHom (α := G ⧸ C) m).ker)
    {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    #{j : Fin N | p ^ e ∣ b j} ≤ #{j : Fin N | p ^ e ∣ a j} ∧
      #{j : Fin N | p ^ e ∣ a j} ≤ #{j : Fin N | p ^ e ∣ b j} + 1 := by
  set ca := #{j : Fin N | p ^ e ∣ a j}
  set cb := #{j : Fin N | p ^ e ∣ b j}
  set R1G := (nsmulAddMonoidHom (α := G) (p ^ (e - 1))).range
  set ReG := (nsmulAddMonoidHom (α := G) (p ^ e)).range
  set R1Q := (nsmulAddMonoidHom (α := G ⧸ C) (p ^ (e - 1))).range
  set ReQ := (nsmulAddMonoidHom (α := G ⧸ C) (p ^ e)).range
  have hG_ker : Nat.card (nsmulAddMonoidHom (α := G) (p ^ e)).ker =
      p ^ ca * Nat.card (nsmulAddMonoidHom (α := G) (p ^ (e - 1))).ker := by
    rw [← ha_gcd (p ^ e) (pow_pos hp.pos e), ← ha_gcd (p ^ (e - 1)) (pow_pos hp.pos (e - 1))]
    exact prod_gcd_prime_pow_eq hp he a
  have hQ_ker : Nat.card (nsmulAddMonoidHom (α := G ⧸ C) (p ^ e)).ker =
      p ^ cb * Nat.card (nsmulAddMonoidHom (α := G ⧸ C) (p ^ (e - 1))).ker := by
    rw [← hb_gcd (p ^ e) (pow_pos hp.pos e), ← hb_gcd (p ^ (e - 1)) (pow_pos hp.pos (e - 1))]
    exact prod_gcd_prime_pow_eq hp he b
  have hG_rng : Nat.card R1G = p ^ ca * Nat.card ReG := by
    have h1 := card_ker_mul_card_range_nsmul G (p ^ e)
    have h2 := card_ker_mul_card_range_nsmul G (p ^ (e - 1))
    have hpos : 0 < Nat.card (nsmulAddMonoidHom (α := G) (p ^ (e - 1))).ker := Nat.card_pos
    exact Nat.eq_of_mul_eq_mul_left hpos (by dsimp only [R1G, ReG]; rw [h2, ← h1, hG_ker]; ring)
  have hQ_rng : Nat.card R1Q = p ^ cb * Nat.card ReQ := by
    have h1 := card_ker_mul_card_range_nsmul (G ⧸ C) (p ^ e)
    have h2 := card_ker_mul_card_range_nsmul (G ⧸ C) (p ^ (e - 1))
    have hpos : 0 < Nat.card (nsmulAddMonoidHom (α := G ⧸ C) (p ^ (e - 1))).ker := Nat.card_pos
    exact Nat.eq_of_mul_eq_mul_left hpos (by dsimp only [R1Q, ReQ]; rw [h2, ← h1, hQ_ker]; ring)
  have hmap_nsmul : ∀ r : ℕ,
      ((nsmulAddMonoidHom (α := G) r).range).map (QuotientAddGroup.mk' C) =
        (nsmulAddMonoidHom (α := G ⧸ C) r).range := by
    intro r; ext q
    simp only [AddSubgroup.mem_map, AddMonoidHom.mem_range, nsmulAddMonoidHom_apply]
    refine ⟨?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · rintro ⟨_, ⟨x, rfl⟩, hq⟩
      exact ⟨QuotientAddGroup.mk' C x, by rw [← hq, map_nsmul]⟩
    · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective C y
      exact ⟨r • x, ⟨x, rfl⟩, (map_nsmul _ _ _).trans hy⟩
  set C1 : AddSubgroup G := R1G ⊓ C
  set C2 : AddSubgroup G := ReG ⊓ C
  have hR1_eq : Nat.card R1G = Nat.card C1 * Nat.card R1Q := by
    have h := card_addSubgroup_eq_card_inf_mul_card_map R1G C
    rwa [hmap_nsmul (p ^ (e - 1))] at h
  have hRe_eq : Nat.card ReG = Nat.card C2 * Nat.card ReQ := by
    have h := card_addSubgroup_eq_card_inf_mul_card_map ReG C
    rwa [hmap_nsmul (p ^ e)] at h
  have hC2_le_C1 : C2 ≤ C1 := inf_le_inf_right C fun y ⟨x, hx⟩ ↦
    ⟨p • x, by
      change p ^ (e - 1) • (p • x) = y
      rw [← mul_nsmul', ← pow_succ, Nat.sub_add_cancel he]
      exact hx⟩
  have hcard_le : Nat.card C2 ≤ Nat.card C1 :=
    Nat.card_le_card_of_injective (AddSubgroup.inclusion hC2_le_C1)
      (AddSubgroup.inclusion_injective hC2_le_C1)
  let D1 : AddSubgroup C := C1.addSubgroupOf C
  have _ : IsAddCyclic D1 := by
    rw [isAddCyclic_iff_length_invariantFactors_le_one, ← rank_eq_length_invariantFactors]
    exact (AddGroup.rank_addSubgroup_le D1).trans
      ((rank_eq_length_invariantFactors C).trans_le
        (isAddCyclic_iff_length_invariantFactors_le_one.mp inferInstance))
  let eD1 : D1 ≃+ C1 := AddSubgroup.addSubgroupOfEquivOfLe inf_le_right
  have _ : IsAddCyclic C1 := isAddCyclic_of_surjective_hom eD1.toAddMonoidHom eD1.surjective
  let D2 : AddSubgroup C1 := C2.addSubgroupOf C1
  have _ : IsAddCyclic (C1 ⧸ D2) :=
    isAddCyclic_of_surjective_hom (QuotientAddGroup.mk' D2) (QuotientAddGroup.mk'_surjective D2)
  have hQ'_le : Nat.card (C1 ⧸ D2) ≤ p := card_cyclic_le_of_nsmul_eq_zero hp.pos fun z ↦ by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective D2 z
    rw [← map_nsmul, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    obtain ⟨x, hx⟩ := y.property.1
    change p ^ (e - 1) • x = y.val at hx
    refine ⟨⟨x, ?_⟩, nsmul_mem y.property.2 p⟩
    change p ^ e • x = p • y.val
    rw [← hx, ← mul_nsmul', ← pow_succ', Nat.sub_add_cancel he]
  have hC1_le_pC2 : Nat.card C1 ≤ p * Nat.card C2 := by
    have hidx := AddSubgroup.card_mul_index D2
    rw [AddSubgroup.index_eq_card,
      Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe hC2_le_C1).toEquiv] at hidx
    calc Nat.card C1 = Nat.card C2 * Nat.card (C1 ⧸ D2) := hidx.symm
      _ ≤ Nat.card C2 * p := Nat.mul_le_mul_left _ hQ'_le
      _ = p * Nat.card C2 := mul_comm _ _
  set Mpos := Nat.card C2 * Nat.card ReQ
  have hMpos : 0 < Mpos := Nat.mul_pos Nat.card_pos Nat.card_pos
  have hrel : p ^ ca * Mpos = Nat.card C1 * (p ^ cb * Nat.card ReQ) := by
    calc p ^ ca * Mpos = p ^ ca * Nat.card ReG := by rw [hRe_eq]
      _ = Nat.card R1G := hG_rng.symm
      _ = Nat.card C1 * (p ^ cb * Nat.card ReQ) := by rw [hR1_eq, hQ_rng]
  refine ⟨(Nat.pow_le_pow_iff_right hp.one_lt).mp (Nat.le_of_mul_le_mul_right ?_ hMpos),
    (Nat.pow_le_pow_iff_right hp.one_lt).mp (Nat.le_of_mul_le_mul_right ?_ hMpos)⟩
  · calc p ^ cb * Mpos = Nat.card C2 * (p ^ cb * Nat.card ReQ) := by simp [Mpos]; ring
      _ ≤ Nat.card C1 * (p ^ cb * Nat.card ReQ) := Nat.mul_le_mul_right _ hcard_le
      _ = p ^ ca * Mpos := hrel.symm
  · calc p ^ ca * Mpos = Nat.card C1 * (p ^ cb * Nat.card ReQ) := hrel
      _ ≤ (p * Nat.card C2) * (p ^ cb * Nat.card ReQ) := Nat.mul_le_mul_right _ hC1_le_pC2
      _ = p ^ (cb + 1) * Mpos := by simp [Mpos, pow_succ']; ring

private lemma sum_invariantFactors_sub_one_add_quotient_le
    {G : Type*} [AddCommGroup G] [Finite G] (K : AddSubgroup G)
    [IsAddCyclic (G ⧸ K)] (hK_ne : K ≠ ⊤) :
    ((invariantFactors K).map (fun s ↦ s - 1)).sum + (Nat.card (G ⧸ K) - 1) ≤
      ((invariantFactors G).map (fun s ↦ s - 1)).sum := by
  have _ : Nontrivial (G ⧸ K) := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    exact hK_ne (eq_top_iff.mpr fun g _ ↦
      (QuotientAddGroup.eq_zero_iff g).mp (Subsingleton.elim _ _))
  have _ : Nontrivial G := Function.Surjective.nontrivial (QuotientAddGroup.mk'_surjective K)
  set s := invariantFactors G
  set t := invariantFactors K
  set N := s.length
  set M := t.length
  have hs_chain : IsInvariantFactorChain s := isInvariantFactorChain_invariantFactors G
  have ht_chain : IsInvariantFactorChain t := isInvariantFactorChain_invariantFactors K
  have hN_pos : 0 < N :=
    List.length_pos_of_ne_nil (mt invariantFactors_eq_nil_iff.mp (not_subsingleton G))
  have hMN : M ≤ N := by
    simpa [M, N, t, s, ← rank_eq_length_invariantFactors] using AddGroup.rank_addSubgroup_le K
  let kPad : List ℕ := List.replicate (N - M) 1 ++ t
  have hk_len : kPad.length = N := by simp [kPad]; omega
  obtain ⟨C, ⟨eCK⟩, ⟨eQK⟩⟩ := exists_addSubgroup_addEquiv_quotient_and_quotient_addEquiv K
  have _ : IsAddCyclic C :=
    isAddCyclic_of_surjective_hom eCK.symm.toAddMonoidHom eCK.symm.surjective
  let a : Fin N → ℕ := fun i ↦ s[i.val]
  let b : Fin N → ℕ := fun i ↦ kPad[i.val]'(by omega)
  have ha_pos : ∀ i, 0 < a i := fun i ↦ hs_chain.pos (List.getElem_mem _)
  have hb_pos : ∀ i, 0 < b i := fun i ↦ by
    have hmem : b i ∈ kPad := List.getElem_mem _
    simp only [kPad, List.mem_append, List.mem_replicate] at hmem
    exact hmem.elim (fun h ↦ h.2 ▸ Nat.one_pos) fun h ↦ ht_chain.pos h
  have ha_chain : ∀ {i j : Fin N}, i ≤ j → a i ∣ a j := fun hij ↦ hs_chain.dvd_of_le hij
  have hb_chain : ∀ {i j : Fin N}, i ≤ j → b i ∣ b j := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij; change i ≤ j at hij
    by_cases hi_lt : i < N - M
    · have hbi : b ⟨i, hi⟩ = 1 := by simp [b, kPad, List.getElem_append_left, hi_lt]
      exact hbi ▸ one_dvd _
    · push Not at hi_lt
      have hj_ge : N - M ≤ j := hi_lt.trans hij
      have hbi : b ⟨i, hi⟩ = t[i - (N - M)]'(by omega) := by
        dsimp [b, kPad]
        rw [List.getElem_append_right (by simp; omega)]
        simp
      have hbj : b ⟨j, hj⟩ = t[j - (N - M)]'(by omega) := by
        dsimp [b, kPad]
        rw [List.getElem_append_right (by simp; omega)]
        simp
      rw [hbi, hbj]
      exact ht_chain.dvd_of_le
        (show (⟨i - (N - M), by omega⟩ : Fin M) ≤ ⟨j - (N - M), by omega⟩ from
          Nat.sub_le_sub_right hij _)
  have hk_gcd : ∀ m > 0, (∏ j : Fin N, Nat.gcd m (b j)) =
      Nat.card (nsmulAddMonoidHom (α := G ⧸ C) m).ker := by
    intro m hm
    have hQ_fac : invariantFactors (G ⧸ C) = t := invariantFactors_congr eQK
    rw [← prod_gcd_invariantFactors_eq_card_ker_nsmul (G := G ⧸ C) hm]
    have h1 : (∏ j : Fin N, Nat.gcd m (b j)) = (kPad.map (Nat.gcd m)).prod := by
      rw [list_prod_eq_fin_prod]
      exact fin_prod_congr (by simp [hk_len]) _ _ fun i ↦ by simp [b]
    rw [h1, List.map_append, List.prod_append, List.map_replicate, Nat.gcd_one_right,
      List.prod_replicate, one_pow, one_mul, list_prod_eq_fin_prod]
    exact fin_prod_congr (by simp [hQ_fac]) _ _ fun i ↦ by simp [hQ_fac]
  have hcount : ∀ (p e : ℕ), p.Prime → 1 ≤ e →
      #{j : Fin N | p ^ e ∣ b j} ≤ #{j : Fin N | p ^ e ∣ a j} ∧
        #{j : Fin N | p ^ e ∣ a j} ≤ #{j : Fin N | p ^ e ∣ b j} + 1 :=
    fun p e hp he ↦ prime_pow_count_bounds C a b
      (fun m hm ↦ prod_gcd_invariantFactors_eq_card_ker_nsmul (G := G) hm) hk_gcd hp he
  have hba : ∀ j : Fin N, b j ∣ a j := fun j ↦
    dvd_of_forall_prime_pow_dvd (hb_pos j) (ha_pos j) fun p e hp he hpe ↦ by
      by_contra hnot
      have h1 : N - j.val ≤ #{r : Fin N | p ^ e ∣ b r} := by
        rw [← card_filter_ge_fin N j.val]
        exact Finset.card_le_card fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hpe.trans (hb_chain (Finset.mem_filter.mp hr).2)⟩
      have h2 : #{r : Fin N | p ^ e ∣ a r} ≤ N - (j.val + 1) := by
        rw [← card_filter_ge_fin N (j.val + 1)]
        refine Finset.card_le_card fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hlt
        exact hnot ((Finset.mem_filter.mp hr).2.trans
          (ha_chain (Nat.lt_succ_iff.mp (not_le.mp hlt))))
      have := (hcount p e hp he).1; have := j.isLt; omega
  have hab : ∀ (i : Fin N) (hi : i.val + 1 < N), a i ∣ b ⟨i.val + 1, hi⟩ := fun i hi ↦
    dvd_of_forall_prime_pow_dvd (ha_pos i) (hb_pos ⟨i.val + 1, hi⟩) fun p e hp he hpe ↦ by
      by_contra hnot
      have h1 : N - i.val ≤ #{r : Fin N | p ^ e ∣ a r} := by
        rw [← card_filter_ge_fin N i.val]
        exact Finset.card_le_card fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hpe.trans (ha_chain (Finset.mem_filter.mp hr).2)⟩
      have h2 : #{r : Fin N | p ^ e ∣ b r} ≤ N - (i.val + 2) := by
        rw [← card_filter_ge_fin N (i.val + 2)]
        refine Finset.card_le_card fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hlt
        exact hnot ((Finset.mem_filter.mp hr).2.trans
          (hb_chain (show r ≤ ⟨i.val + 1, hi⟩ from Nat.lt_succ_iff.mp (not_le.mp hlt))))
      have := (hcount p e hp he).2; omega
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hN_pos.ne'
  let a' : Fin (n + 1) → ℕ := fun j ↦ a (j.cast hn.symm)
  let b' : Fin (n + 1) → ℕ := fun j ↦ b (j.cast hn.symm)
  let q' : Fin (n + 1) → ℕ := fun j ↦ a' j / b' j
  have hqb : ∀ j, q' j * b' j = a' j := fun j ↦ Nat.div_mul_cancel (hba (j.cast hn.symm))
  have hq1 : ∀ j, 1 ≤ q' j := fun j ↦
    Nat.div_pos (Nat.le_of_dvd (ha_pos _) (hba _)) (hb_pos _)
  have hinter : ∀ j : Fin n, q' j.castSucc * b' j.castSucc ≤ b' j.succ := fun j ↦ by
    rw [hqb]
    have hj1 : j.val + 1 < N := by have := j.isLt; omega
    exact Nat.le_of_dvd (hb_pos _) (hab ⟨j.val, by omega⟩ hj1)
  have hprod_b : ∏ j : Fin (n + 1), b' j = Nat.card K := by
    have hk_prod : kPad.prod = Nat.card K := by
      simp only [kPad, List.prod_append, List.prod_replicate, one_pow, one_mul]
      exact prod_invariantFactors K
    rw [← hk_prod, list_prod_eq_fin_prod]
    exact fin_prod_congr (by omega) _ _ fun _ ↦ rfl
  have hprod_a : ∏ j : Fin (n + 1), a' j = Nat.card G := by
    rw [← prod_invariantFactors G, list_prod_eq_fin_prod]
    exact fin_prod_congr hn.symm _ _ fun _ ↦ rfl
  have hprod_q : ∏ j : Fin (n + 1), q' j = Nat.card (G ⧸ K) := by
    have hmul : (∏ j, q' j) * Nat.card K = Nat.card (G ⧸ K) * Nat.card K := by
      calc (∏ j, q' j) * Nat.card K = ∏ j, (q' j * b' j) := by
            rw [← hprod_b, ← Finset.prod_mul_distrib]
        _ = Nat.card G := by simp_rw [hqb]; exact hprod_a
        _ = Nat.card (G ⧸ K) * Nat.card K := by
            rw [← AddSubgroup.card_mul_index K, AddSubgroup.index_eq_card, mul_comm]
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hmul
  have hsum_b : ∑ j : Fin (n + 1), (b' j - 1) = (t.map (fun x ↦ x - 1)).sum := by
    have hk_sum : (kPad.map (fun x ↦ x - 1)).sum = (t.map (fun x ↦ x - 1)).sum := by simp [kPad]
    rw [← hk_sum, list_sum_map_eq_fin_sum]
    exact fin_sum_congr (by omega) _ _ fun _ ↦ rfl
  have hsum_a : ∑ j : Fin (n + 1), (q' j * b' j - 1) = (s.map (fun x ↦ x - 1)).sum := by
    simp_rw [hqb]
    rw [list_sum_map_eq_fin_sum]
    exact fin_sum_congr hn.symm _ _ fun _ ↦ rfl
  rw [← hsum_b, ← hprod_q, ← hsum_a]
  exact (interlacing_sum_le n b' q' (fun j ↦ hb_pos _) hq1 hinter).2

private lemma card_nsmul_eq_zero_of_finite {Q : Type*} [AddCommGroup Q] (x : Q) :
    Nat.card Q • x = 0 := by
  obtain ⟨k, hk⟩ := addOrderOf_dvd_natCard x
  rw [hk, mul_comm, mul_nsmul', addOrderOf_nsmul_eq_zero, smul_zero]

private lemma genDiamWith_le_sum_invariantFactors_sub_one :
    ∀ (n : ℕ) (G : Type*) [AddCommGroup G] [Finite G], Nat.card G = n →
      ∀ {H : Set G}, AddSubgroup.closure H = ⊤ →
        genDiamWith H ≤ ((invariantFactors G).map (fun s ↦ s - 1)).sum := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ hcard H hH
    by_cases hsub : Subsingleton G
    · have : Subsingleton G := hsub
      have huniv : boundedSums H 0 = Set.univ := by
        rw [boundedSums_zero]
        exact Set.eq_univ_iff_forall.mpr fun g ↦ Subsingleton.elim g 0
      exact ((genDiamWith_le_iff hH).mpr huniv).trans (Nat.zero_le _)
    · have _ : Nontrivial G := not_subsingleton_iff_nontrivial.mp hsub
      cases nonempty_fintype G
      classical
      have hex : ∃ m : ℕ, ∃ B : Finset G,
          (B : Set G) ⊆ H ∧ AddSubgroup.closure (B : Set G) = ⊤ ∧ #B = m :=
        ⟨#H.toFinset, H.toFinset, by simp, by simpa using hH, rfl⟩
      obtain ⟨B, hBH, hB_top, hB_card⟩ := Nat.find_spec hex
      have hB_ne : B.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        subst hempty
        simp at hB_top
      obtain ⟨b, hb⟩ := hB_ne
      let B' : Finset G := B.erase b
      let K : AddSubgroup G := AddSubgroup.closure (B' : Set G)
      have hK_ne : K ≠ ⊤ := fun htop ↦
        Nat.find_min hex (hB_card ▸ Finset.card_erase_lt_of_mem hb)
          ⟨B', (Finset.coe_subset.mpr (Finset.erase_subset b B)).trans hBH, htop, rfl⟩
      let π := QuotientAddGroup.mk' K
      have hQ_gen : ∀ q : G ⧸ K, ∃ z : ℤ, z • π b = q := by
        let M : AddSubgroup G := (AddSubgroup.zmultiples (π b)).comap π
        have hBM : (B : Set G) ⊆ M := fun x hx ↦ by
          by_cases hxb : x = b
          · subst hxb; exact AddSubgroup.mem_zmultiples (π x)
          · have hxK : x ∈ K := AddSubgroup.subset_closure
              (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxb, hx⟩))
            have hπx : π x = 0 := (QuotientAddGroup.eq_zero_iff x).mpr hxK
            change π x ∈ AddSubgroup.zmultiples (π b)
            rw [hπx]
            exact zero_mem _
        have hM_top : (⊤ : AddSubgroup G) ≤ M :=
          hB_top ▸ (AddSubgroup.closure_le (K := M)).mpr hBM
        intro q
        obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective K q
        exact AddSubgroup.mem_zmultiples_iff.mp (hM_top (AddSubgroup.mem_top g))
      have _ : IsAddCyclic (G ⧸ K) := ⟨⟨π b, hQ_gen⟩⟩
      set c := Nat.card (G ⧸ K)
      have hc_pos : 0 < c := Nat.card_pos
      have hc_gt : 1 < c := by
        by_contra hle
        have hc1 : K.index = 1 := by rw [AddSubgroup.index_eq_card]; omega
        exact hK_ne (AddSubgroup.index_eq_one.mp hc1)
      have hK_lt : Nat.card K < n := by
        have hmul := AddSubgroup.card_mul_index K
        rw [AddSubgroup.index_eq_card, hcard] at hmul
        have : 0 < Nat.card K := Nat.card_pos
        nlinarith
      let HK : Set K := {x : K | (x : G) ∈ B'}
      have hHK_top : AddSubgroup.closure HK = ⊤ := by
        have hle : K ≤ (AddSubgroup.closure HK).map K.subtype :=
          (AddSubgroup.closure_le (K := (AddSubgroup.closure HK).map K.subtype)).mpr fun y hy ↦
            ⟨⟨y, AddSubgroup.subset_closure hy⟩, AddSubgroup.subset_closure hy, rfl⟩
        rw [eq_top_iff]
        intro x _
        obtain ⟨y, hy, hxy⟩ := hle x.property
        exact Subtype.ext hxy ▸ hy
      have hB_univ : boundedSums (B : Set G) (genDiamWith HK + (c - 1)) = Set.univ := by
        rw [Set.eq_univ_iff_forall]
        intro g
        obtain ⟨r, hr_lt, hrb⟩ := exists_nsmul_lt_of_zsmul hc_pos
          (card_nsmul_eq_zero_of_finite (π b)) (hQ_gen (π g))
        have hgK : g - r • b ∈ K := by
          rw [← QuotientAddGroup.eq_zero_iff, ← QuotientAddGroup.mk'_apply, map_sub, map_nsmul,
            hrb, sub_self]
        have hx_mem : (⟨g - r • b, hgK⟩ : K) ∈ boundedSums HK (genDiamWith HK) := by
          have hu : (⟨g - r • b, hgK⟩ : K) ∈ (Set.univ : Set K) := trivial
          rwa [← boundedSums_genDiamWith_eq_univ hHK_top] at hu
        obtain ⟨l, hl, f, hf, hsum⟩ := hx_mem
        have h1 : g - r • b ∈ boundedSums (B : Set G) (genDiamWith HK) := by
          refine ⟨l, hl, fun i ↦ (f i : G), fun i ↦ Finset.erase_subset b B (hf i), ?_⟩
          simpa using congr_arg Subtype.val hsum
        have h2 : r • b ∈ boundedSums (B : Set G) (c - 1) :=
          nsmul_mem_boundedSums (Finset.mem_coe.mpr hb) (Nat.le_sub_one_of_lt hr_lt)
        simpa using boundedSums_add h1 h2
      calc genDiamWith H ≤ genDiamWith (B : Set G) := genDiamWith_anti_of_subset hBH hB_top
        _ ≤ genDiamWith HK + (c - 1) := (genDiamWith_le_iff hB_top).mpr hB_univ
        _ ≤ ((invariantFactors K).map (fun s ↦ s - 1)).sum + (c - 1) :=
            Nat.add_le_add_right (ih (Nat.card K) hK_lt K rfl hHK_top) _
        _ ≤ ((invariantFactors G).map (fun s ↦ s - 1)).sum :=
            sum_invariantFactors_sub_one_add_quotient_le K hK_ne

/-- The Klopsch--Lev invariant-factor formula: the generating diameter by addition only of a finite
additive abelian group $G$ with invariant factors $d_1, \dots, d_r$ equals
$\sum_{i=1}^r (d_i - 1)$. -/
theorem genDiam_eq_sum_invariantFactors_sub_one (G : Type*) [AddCommGroup G] [Finite G] :
    genDiam G = ((invariantFactors G).map (fun s ↦ s - 1)).sum := by
  apply le_antisymm _ (sum_invariantFactors_sub_one_le_genDiam G)
  obtain ⟨H, hH, hd⟩ := exists_closure_eq_top_genDiamWith_eq (G := G)
  rw [← hd]
  exact genDiamWith_le_sum_invariantFactors_sub_one (Nat.card G) G rfl hH

/-! ### Corollaries and extremal generating-set cardinality -/

/-- The generating diameter of a finite additive abelian group vanishes if and only if the group is
trivial. -/
theorem genDiam_eq_zero_iff {G : Type*} [AddCommGroup G] [Finite G] :
    genDiam G = 0 ↔ Subsingleton G := by
  rw [genDiam_eq_sum_invariantFactors_sub_one, List.sum_eq_zero_iff, ← invariantFactors_eq_nil_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hne
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hne
  have h1 : 1 < a := (isInvariantFactorChain_invariantFactors G).one_lt ha
  have h0 : a - 1 = 0 := h (a - 1) (List.mem_map_of_mem ha)
  omega

/-- Every nontrivial finite additive abelian group has positive generating diameter. -/
theorem genDiam_pos_of_nontrivial {G : Type*} [AddCommGroup G] [Finite G] [Nontrivial G] :
    0 < genDiam G :=
  Nat.pos_of_ne_zero (mt genDiam_eq_zero_iff.mp (not_subsingleton G))

private lemma list_sum_sub_one_le_prod_sub_one :
    ∀ {L : List ℕ}, (∀ x ∈ L, 1 ≤ x) → (L.map (fun s ↦ s - 1)).sum ≤ L.prod - 1
  | [], _ => by simp
  | a :: t, hL => by
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    have ha : 1 ≤ a := hL a List.mem_cons_self
    have ht1 : 1 ≤ t.prod := List.one_le_prod_of_one_le fun x hx ↦ hL x (List.mem_cons_of_mem a hx)
    have ih := list_sum_sub_one_le_prod_sub_one fun x hx ↦ hL x (List.mem_cons_of_mem a hx)
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, (Nat.sub_add_cancel ha).symm⟩
    obtain ⟨p', hp'⟩ : ∃ p', t.prod = p' + 1 := ⟨t.prod - 1, (Nat.sub_add_cancel ht1).symm⟩
    rw [hp'] at ih ⊢
    have hmul : (a' + 1) * (p' + 1) = a' * p' + a' + p' + 1 := by ring
    omega

/-- For every finite additive abelian group $G$, $\mathrm{diam}^+(G) \le |G| - 1$. -/
theorem genDiam_le_card_sub_one (G : Type*) [AddCommGroup G] [Finite G] :
    genDiam G ≤ Nat.card G - 1 := by
  rw [genDiam_eq_sum_invariantFactors_sub_one, ← prod_invariantFactors G]
  exact list_sum_sub_one_le_prod_sub_one fun x hx ↦
    ((isInvariantFactorChain_invariantFactors G).pos hx)

/-- For every positive integer $n$, $\mathrm{diam}^+(\mathbb{Z}/n\mathbb{Z}) = n - 1$. -/
theorem genDiam_zmod (n : ℕ) [NeZero n] : genDiam (ZMod n) = n - 1 := by
  have hn : 0 < n := NeZero.pos n
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hgt
  · exact genDiam_eq_zero_iff.mpr inferInstance
  · simp [genDiam_eq_sum_invariantFactors_sub_one, invariantFactors_zmod hgt]

/-- The Klein four-group $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ has generating
diameter $2 < |G| - 1 = 3$. -/
theorem genDiam_klein : genDiam (ZMod 2 × ZMod 2) = 2 := by
  have h : invariantFactors (ZMod 2 × ZMod 2) = [2, 2] :=
    invariantFactors_zmod_prod_zmod_of_one_lt_gcd (by decide)
  simp [genDiam_eq_sum_invariantFactors_sub_one, h]

/-- The supremum of cardinalities $|H|$ over all subgroup-generating subsets $H \subseteq G$ whose
generating diameter satisfies $j \le \mathrm{genDiamWith}(H)$. -/
noncomputable def maxGenSetCardAtDiam (G : Type*) [AddCommGroup G] (j : ℕ) : ℕ :=
  sSup {c : ℕ | ∃ H : Set G, AddSubgroup.closure H = ⊤ ∧ j ≤ genDiamWith H ∧ c = Nat.card H}

/-- Definitional equality for `AddCommGroup.maxGenSetCardAtDiam`. -/
theorem maxGenSetCardAtDiam_def (G : Type*) [AddCommGroup G] (j : ℕ) :
    maxGenSetCardAtDiam G j =
      sSup {c : ℕ | ∃ H : Set G,
        AddSubgroup.closure H = ⊤ ∧ j ≤ genDiamWith H ∧ c = Nat.card H} := by
  rfl

private lemma maxGenSetCardAtDiam_bddAbove (G : Type*) [AddCommGroup G] [Finite G] (j : ℕ) :
    BddAbove {c : ℕ | ∃ H : Set G,
      AddSubgroup.closure H = ⊤ ∧ j ≤ genDiamWith H ∧ c = Nat.card H} :=
  ⟨Nat.card G, fun _ ⟨H, _, _, hc⟩ ↦
    hc ▸ Nat.card_le_card_of_injective (Subtype.val : H → G) Subtype.val_injective⟩

theorem card_le_maxGenSetCardAtDiam {G : Type*} [AddCommGroup G] [Finite G] {H : Set G}
    (hH : AddSubgroup.closure H = ⊤) {j : ℕ} (hj : j ≤ genDiamWith H) :
    Nat.card H ≤ maxGenSetCardAtDiam G j :=
  le_csSup (maxGenSetCardAtDiam_bddAbove G j) ⟨H, hH, hj, rfl⟩

theorem maxGenSetCardAtDiam_anti {G : Type*} [AddCommGroup G] [Finite G] {j₁ j₂ : ℕ}
    (h : j₁ ≤ j₂) : maxGenSetCardAtDiam G j₂ ≤ maxGenSetCardAtDiam G j₁ := by
  let S₂ := {c : ℕ | ∃ H : Set G, AddSubgroup.closure H = ⊤ ∧ j₂ ≤ genDiamWith H ∧ c = Nat.card H}
  rcases S₂.eq_empty_or_nonempty with hempty | hne
  · rw [maxGenSetCardAtDiam_def]; change sSup S₂ ≤ _; rw [hempty]; simp
  · exact csSup_le hne fun c ⟨H, hH, hj₂, hc⟩ ↦
      le_csSup (maxGenSetCardAtDiam_bddAbove G j₁) ⟨H, hH, h.trans hj₂, hc⟩

end KlopschLev

end AddCommGroup

/-! ### Extremal generating subsets in finite cyclic groups -/

namespace ZMod

private lemma coe_nsmul_finset_eq_boundedSums {G : Type*} [AddCommGroup G] [DecidableEq G]
    (S : Finset G) (h0 : (0 : G) ∈ S) :
    ∀ t : ℕ, ((t • S : Finset G) : Set G) = AddCommGroup.boundedSums (S : Set G) t
  | 0 => by simp [Finset.coe_zero, Set.singleton_zero]
  | t + 1 => by
    rw [succ_nsmul, Finset.coe_add, coe_nsmul_finset_eq_boundedSums S h0 t]
    ext x
    simp only [Set.mem_add, Finset.mem_coe, AddCommGroup.mem_boundedSums_iff]
    constructor
    · rintro ⟨y, ⟨l, hl, f, hf, rfl⟩, z, hz, rfl⟩
      refine ⟨l + 1, Nat.succ_le_succ hl, Fin.snoc f z, ?_, by simp [Fin.sum_univ_castSucc]⟩
      exact Fin.lastCases (by simpa using hz) (fun j ↦ by simpa using hf j)
    · rintro ⟨l, hl, f, hf, rfl⟩
      rcases eq_or_lt_of_le hl with rfl | hlt
      · exact ⟨∑ i : Fin t, f i.castSucc,
          ⟨t, le_rfl, fun i ↦ f i.castSucc, fun i ↦ hf i.castSucc, rfl⟩,
          f (Fin.last t), hf (Fin.last t), (Fin.sum_univ_castSucc f).symm⟩
      · exact ⟨∑ i, f i, ⟨l, Nat.le_of_lt_succ hlt, f, hf, rfl⟩, 0, h0, add_zero _⟩

private lemma zmod_val_sum_mod_dvd {δ d : ℕ} [NeZero δ] (hd : d ∣ δ) {ι : Type*}
    (s : Finset ι) (f : ι → ZMod δ) :
    (∑ i ∈ s, f i).val % d = (∑ i ∈ s, (f i).val % d) % d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ZMod.val_add, Nat.mod_mod_of_dvd _ hd,
      Nat.add_mod, ih]
    simp [Nat.add_mod]

private lemma card_le_divisor_sup_of_le_genDiamWith {δ j : ℕ} (hδ : 3 ≤ δ) (hj2 : 2 ≤ j)
    [NeZero δ] {H : Set (ZMod δ)} (hH : AddSubgroup.closure H = ⊤)
    (hjH : j ≤ AddCommGroup.genDiamWith H) :
    Nat.card H ≤ (δ.divisors.filter (fun d ↦ j + 1 ≤ d)).sup
      (fun d ↦ (δ / d) * ((d - 2) / (j - 1) + 1)) := by
  classical
  let S₀ : Finset (ZMod δ) := insert 0 H.toFinset
  have h0 : (0 : ZMod δ) ∈ S₀ := Finset.mem_insert_self 0 _
  have hS₀_ne : S₀.Nonempty := ⟨0, h0⟩
  set t := j - 1
  have ht1 : 1 ≤ t := by omega
  have ht_coe : ((t • S₀ : Finset (ZMod δ)) : Set (ZMod δ)) = AddCommGroup.boundedSums H t := by
    rw [coe_nsmul_finset_eq_boundedSums S₀ h0 t]; simp [S₀]
  have hne_univ : t • S₀ ≠ Finset.univ := fun heq ↦
    ((AddCommGroup.le_genDiamWith_iff hH (by omega)).mp hjH)
      (by rw [← ht_coe, heq, Finset.coe_univ])
  have hcard_lt : #(t • S₀) < δ := by
    have hle : #(t • S₀) ≤ Fintype.card (ZMod δ) := Finset.card_le_univ _
    have hne' : #(t • S₀) ≠ Fintype.card (ZMod δ) :=
      fun h ↦ hne_univ (Finset.eq_univ_of_card _ h)
    rw [ZMod.card δ] at hle hne'; omega
  have htS_ne : (t • S₀).Nonempty := hS₀_ne.nsmul
  let Kfin := (t • S₀).addStabilizer
  let Ksub := AddAction.stabilizer (ZMod δ) (t • S₀)
  have hK_pos : 0 < #Kfin := Finset.card_addStabilizer_pos htS_ne
  set d := Ksub.index
  have hmul_δ : #Kfin * d = δ := by
    rw [Finset.card_addStabilizer_eq_natCard htS_ne, AddSubgroup.card_mul_index,
      Nat.card_eq_fintype_card, ZMod.card]
  have hd_pos : 0 < d := by nlinarith
  have hd_dvd : d ∣ δ := ⟨#Kfin, hmul_δ.symm.trans (mul_comm _ _)⟩
  have hK_eq_div : #Kfin = δ / d := by
    calc #Kfin = (#Kfin * d) / d := (Nat.mul_div_cancel _ hd_pos).symm
      _ = δ / d := by rw [hmul_δ]
  obtain ⟨q, hq⟩ := Finset.card_addStabilizer_dvd_card htS_ne
  have htS_le : #(t • S₀) ≤ (d - 1) * #Kfin := by
    rw [hq, mul_comm]; exact Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (by nlinarith))
  let π := QuotientAddGroup.mk' Ksub
  set m := #(S₀.image π)
  have hSK_card : #(S₀ + Kfin) = m * #Kfin :=
    Finset.card_add_addSubgroup_eq_card_image_add_card Ksub
      (fun g ↦ Finset.mem_addStabilizer_iff_mem_stabilizer htS_ne) S₀
  have hm_le_d : m ≤ d := by
    have := Finset.card_le_univ (S₀.image π)
    rwa [← Nat.card_eq_fintype_card, ← AddSubgroup.index_eq_card] at this
  have hm_ge_two : 2 ≤ m := by
    by_contra hlt
    have hsub_K : (S₀ : Set (ZMod δ)) ⊆ Ksub := fun x hx ↦ by
      have hx_img : π x ∈ S₀.image π := Finset.mem_image_of_mem π (Finset.mem_coe.mp hx)
      have h0_img : (0 : ZMod δ ⧸ Ksub) ∈ S₀.image π := by
        simpa using Finset.mem_image_of_mem π h0
      exact (QuotientAddGroup.eq_zero_iff x).mp
        (Finset.card_le_one_iff.mp (by omega) hx_img h0_img)
    have hK_top : Ksub = ⊤ := top_unique
      (hH ▸ (AddSubgroup.closure_mono ((Set.subset_insert 0 H).trans
        (by simpa [S₀] using hsub_K))).trans ((AddSubgroup.closure_le Ksub).mpr Set.Subset.rfl))
    have hd1 : d = 1 := AddSubgroup.index_eq_one.mpr hK_top
    have hge : #Kfin ≤ #(t • S₀) := Nat.le_of_dvd htS_ne.card_pos ⟨q, hq⟩
    nlinarith
  have hkneser := Finset.card_nsmul_addStabilizer_le hS₀_ne t
  change t * #(S₀ + Kfin) ≤ #(t • S₀) + (t - 1) * #Kfin at hkneser
  rw [hSK_card] at hkneser
  have htm_le : t * m ≤ (d - 1) + (t - 1) := by
    refine Nat.le_of_mul_le_mul_right ?_ hK_pos
    calc (t * m) * #Kfin = t * (m * #Kfin) := by ring
      _ ≤ #(t • S₀) + (t - 1) * #Kfin := hkneser
      _ ≤ (d - 1) * #Kfin + (t - 1) * #Kfin := Nat.add_le_add_right htS_le _
      _ = ((d - 1) + (t - 1)) * #Kfin := by ring
  have hmul_sub : t * (m - 1) ≤ d - 2 := by
    obtain ⟨m', hm'⟩ : ∃ m', m = m' + 2 := ⟨m - 2, (Nat.sub_add_cancel hm_ge_two).symm⟩
    have hm1 : m - 1 = m' + 1 := by omega
    rw [hm1]
    have h1 : t * (m' + 1) = t * m' + t := by ring
    have h2 : t * m = t * m' + 2 * t := by rw [hm']; ring
    omega
  have hd_ge : j + 1 ≤ d := by
    have : t ≤ t * (m - 1) := le_mul_of_one_le_right (Nat.zero_le _) (by omega)
    omega
  have hm_bound : m ≤ (d - 2) / (j - 1) + 1 := by
    have hdiv : m - 1 ≤ (d - 2) / (j - 1) :=
      (Nat.le_div_iff_mul_le ht1).mpr (by simpa [t, mul_comm] using hmul_sub)
    calc m = (m - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
      _ ≤ (d - 2) / (j - 1) + 1 := Nat.add_le_add_right hdiv 1
  have hd_mem : d ∈ δ.divisors.filter (fun d ↦ j + 1 ≤ d) :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd_dvd, by omega⟩, hd_ge⟩
  have hH_le_SK : Nat.card H ≤ #(S₀ + Kfin) := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
    refine (Finset.card_le_card (Finset.subset_insert 0 H.toFinset)).trans
      (Finset.card_le_card fun x hx ↦ ?_)
    simpa using Finset.add_mem_add hx (Finset.zero_mem_addStabilizer htS_ne)
  calc Nat.card H ≤ #(S₀ + Kfin) := hH_le_SK
    _ = (δ / d) * m := by rw [hSK_card, hK_eq_div, mul_comm]
    _ ≤ (δ / d) * ((d - 2) / (j - 1) + 1) := Nat.mul_le_mul_left _ hm_bound
    _ ≤ _ := Finset.le_sup (f := fun d ↦ (δ / d) * ((d - 2) / (j - 1) + 1)) hd_mem

private lemma divisor_term_le_maxGenSetCardAtDiam {δ j d : ℕ} (hδ : 3 ≤ δ) (hj2 : 2 ≤ j)
    [NeZero δ] (hd_dvd : d ∣ δ) (hd_ge : j + 1 ≤ d) :
    (δ / d) * ((d - 2) / (j - 1) + 1) ≤ AddCommGroup.maxGenSetCardAtDiam (ZMod δ) j := by
  have hd_le_δ : d ≤ δ := Nat.le_of_dvd (by omega) hd_dvd
  set u := (d - 2) / (j - 1)
  have hu1 : 1 ≤ u := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hu_mul : u * (j - 1) ≤ d - 2 := Nat.div_mul_le_self _ _
  have hu_lt_d : u < d := by
    have : u ≤ u * (j - 1) := le_mul_of_one_le_right (Nat.zero_le _) (by omega)
    omega
  let Hd : Set (ZMod δ) := {x : ZMod δ | x.val % d ≤ u}
  have h1_mem : (1 : ZMod δ) ∈ Hd := by
    have : Fact (1 < δ) := ⟨by omega⟩
    change (1 : ZMod δ).val % d ≤ u
    rw [ZMod.val_one, Nat.mod_eq_of_lt (by omega : 1 < d)]
    exact hu1
  have hHd_top : AddSubgroup.closure Hd = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hx_eq : x = x.val • (1 : ZMod δ) := by simp
    exact hx_eq ▸ nsmul_mem (AddSubgroup.subset_closure h1_mem) _
  have hj_Hd : j ≤ AddCommGroup.genDiamWith Hd := by
    rw [AddCommGroup.le_genDiamWith_iff hHd_top (by omega)]
    intro huniv
    let g : ZMod δ := ((d - 1 : ℕ) : ZMod δ)
    have hg_mem : g ∈ AddCommGroup.boundedSums Hd (j - 1) := by
      have hu' : g ∈ (Set.univ : Set (ZMod δ)) := trivial
      rwa [← huniv] at hu'
    obtain ⟨l, hl, f, hf, hsum⟩ := hg_mem
    have hmod := zmod_val_sum_mod_dvd hd_dvd Finset.univ f
    rw [hsum] at hmod
    have hg_val : g.val % d = d - 1 := by
      rw [ZMod.val_natCast_of_lt (by omega : d - 1 < δ), Nat.mod_eq_of_lt (by omega)]
    have hsum_le : ∑ i : Fin l, ((f i).val % d) ≤ d - 2 := by
      calc ∑ i : Fin l, ((f i).val % d) ≤ ∑ _ : Fin l, u := Finset.sum_le_sum fun i _ ↦ hf i
        _ = l * u := by simp
        _ ≤ (j - 1) * u := Nat.mul_le_mul_right u hl
        _ ≤ d - 2 := by simpa [mul_comm] using hu_mul
    rw [hg_val, Nat.mod_eq_of_lt (by omega : ∑ i : Fin l, ((f i).val % d) < d)] at hmod
    omega
  set q := δ / d
  let φ : Fin q × Fin (u + 1) → Hd := fun p ↦
    ⟨((p.1.val * d + p.2.val : ℕ) : ZMod δ), by
      have hqd : q * d = δ := Nat.div_mul_cancel hd_dvd
      have hlt : p.1.val * d + p.2.val < δ := by
        have := p.1.isLt; have := p.2.isLt; nlinarith
      change (((p.1.val * d + p.2.val : ℕ) : ZMod δ)).val % d ≤ u
      rw [ZMod.val_natCast_of_lt hlt, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt (by omega : p.2.val < d)]
      omega⟩
  have hbij : Function.Bijective φ := by
    have hqd : q * d = δ := Nat.div_mul_cancel hd_dvd
    refine ⟨fun p₁ p₂ hp ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · have hlt₁ : p₁.1.val * d + p₁.2.val < δ := by
        have := p₁.1.isLt; have := p₁.2.isLt; nlinarith
      have hlt₂ : p₂.1.val * d + p₂.2.val < δ := by
        have := p₂.1.isLt; have := p₂.2.isLt; nlinarith
      have hv : p₁.1.val * d + p₁.2.val = p₂.1.val * d + p₂.2.val := by
        have hval : (φ p₁).val.val = (φ p₂).val.val := congr_arg (fun z : Hd ↦ z.val.val) hp
        change (((p₁.1.val * d + p₁.2.val : ℕ) : ZMod δ)).val =
          (((p₂.1.val * d + p₂.2.val : ℕ) : ZMod δ)).val at hval
        rwa [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval
      have hb : p₁.2.val = p₂.2.val := by
        have hm := congr_arg (· % d) hv
        have h1 : p₁.2.val < d := by omega
        have h2 : p₂.2.val < d := by omega
        simpa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using hm
      exact Prod.ext (Fin.ext (by nlinarith)) (Fin.ext hb)
    · have hdiv_lt : x.val / d < q := by
        by_contra hge
        have hmul_le : q * d ≤ (x.val / d) * d := Nat.mul_le_mul_right d (not_lt.mp hge)
        have h1 := x.val_lt
        have h2 : (x.val / d) * d + x.val % d = x.val := by
          simpa [mul_comm] using Nat.div_add_mod x.val d
        omega
      refine ⟨(⟨x.val / d, hdiv_lt⟩, ⟨x.val % d, Nat.lt_succ_of_le hx⟩), Subtype.ext ?_⟩
      have heq : (x.val / d) * d + x.val % d = x.val := by
        simpa [mul_comm] using Nat.div_add_mod x.val d
      simp [φ, heq]
  have hcard_Hd : Nat.card Hd = (δ / d) * (u + 1) := by
    rw [← Nat.card_congr (Equiv.ofBijective φ hbij)]; simp [q]
  rw [← hcard_Hd]
  exact AddCommGroup.card_le_maxGenSetCardAtDiam hHd_top hj_Hd

/-- The Klopsch--Lev theorem on extremal generating subsets of $\mathbb{Z}/\delta\mathbb{Z}$: for
$\delta \ge 3$ and $2 \le j \le \delta - 1$, the maximum cardinality of a generating subset of
$\mathbb{Z}/\delta\mathbb{Z}$ with generating diameter at least $j$ is
$\max_{d \mid \delta,\, d \ge j + 1} (\delta / d) (\lfloor (d - 2) / (j - 1) \rfloor + 1)$. -/
theorem maxGenSetCardAtDiam_eq (δ j : ℕ) (hδ : 3 ≤ δ) (hj2 : 2 ≤ j) (hj : j ≤ δ - 1) :
    AddCommGroup.maxGenSetCardAtDiam (ZMod δ) j =
      (δ.divisors.filter (fun d ↦ j + 1 ≤ d)).sup
        (fun d ↦ (δ / d) * ((d - 2) / (j - 1) + 1)) := by
  have _ : NeZero δ := ⟨by omega⟩
  have hpos : 0 < AddCommGroup.maxGenSetCardAtDiam (ZMod δ) j := by
    have h1 := divisor_term_le_maxGenSetCardAtDiam hδ hj2 dvd_rfl (by omega : j + 1 ≤ δ)
    rw [Nat.div_self (by omega), one_mul] at h1
    exact Nat.lt_of_lt_of_le (Nat.succ_pos _) h1
  apply le_antisymm
  · let S := {c : ℕ | ∃ H : Set (ZMod δ),
      AddSubgroup.closure H = ⊤ ∧ j ≤ AddCommGroup.genDiamWith H ∧ c = Nat.card H}
    have hne : S.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [AddCommGroup.maxGenSetCardAtDiam_def] at hpos
      change 0 < sSup S at hpos
      simp [hempty] at hpos
    exact csSup_le hne fun _ ⟨_, hH, hjH, hc⟩ ↦
      hc ▸ card_le_divisor_sup_of_le_genDiamWith hδ hj2 hH hjH
  · exact Finset.sup_le fun d hd_mem ↦
      divisor_term_le_maxGenSetCardAtDiam hδ hj2
        (Nat.mem_divisors.mp (Finset.mem_filter.mp hd_mem).1).1
        (Finset.mem_filter.mp hd_mem).2

/-- For every $\delta \ge 3$, the maximum cardinality of a generating subset of
$\mathbb{Z}/\delta\mathbb{Z}$ with generating diameter at least $\lfloor \delta / 2 \rfloor + 1$
equals $2$. -/
theorem maxGenSetCardAtDiam_half_add_one {δ : ℕ} (hδ : 3 ≤ δ) :
    AddCommGroup.maxGenSetCardAtDiam (ZMod δ) (δ / 2 + 1) = 2 := by
  rw [maxGenSetCardAtDiam_eq δ (δ / 2 + 1) hδ (by omega) (by omega)]
  have hfilter : δ.divisors.filter (fun d ↦ (δ / 2 + 1) + 1 ≤ d) = {δ} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
    refine ⟨fun ⟨⟨⟨k, hk⟩, _⟩, hd_ge⟩ ↦ ?_, fun hd ↦ ?_⟩
    · have hk1 : k = 1 := by
        have hk_pos : 1 ≤ k := by nlinarith
        rcases eq_or_lt_of_le hk_pos with rfl | hgt
        · rfl
        · have h2d : 2 * d ≤ δ := by nlinarith
          omega
      nlinarith
    · subst hd; refine ⟨⟨dvd_rfl, by omega⟩, by omega⟩
  rw [hfilter, Finset.sup_singleton, Nat.div_self (by omega), one_mul, Nat.add_sub_cancel]
  have hdiv : (δ - 2) / (δ / 2) = 1 := by
    apply le_antisymm
    · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega))
    · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  omega

end ZMod
