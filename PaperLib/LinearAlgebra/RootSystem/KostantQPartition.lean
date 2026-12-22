module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import TauCeti.LinearAlgebra.RootSystem.KostantPartition.Multiplicity
public import TauCeti.LinearAlgebra.RootSystem.Weyl.BaseChange
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Sign
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Transport

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Pi
import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector

/-!
# The $q$-Analog of Kostant's Partition Function and Weight Multiplicity

Lusztig's $q$-analog of Kostant's partition function $\wp_q(\nu)$ and of Kostant's weight
multiplicity formula $m_q(\lambda, \mu)$ for a finite root pairing with a base, together with the
Weyl alternation set $\mathcal{A}(\lambda, \mu)$.

For a base $b$ of a finite root pairing $P$, each Kostant partition $c : \iota \to \mathbb{N}$
of $\nu$ (`TauCeti.IsKostantPartition`) has total part count
$|c| = \sum_{\alpha \in \Phi^+} c(\alpha)$. The polynomial
\[
  \wp_q(\nu) = \sum_{c} X^{|c|} \in \mathbb{Z}[X]
\]
records in its $X^k$-coefficient the number of ways to write $\nu$ as a sum of $k$ positive roots,
and evaluates at $X = 1$ to the ordinary Kostant partition count `TauCeti.kostantPartition`.
When the Weyl group is finite, the Weyl alternation set
$\mathcal{A}(\lambda, \mu) = \{w \in W : \wp(w \cdot \lambda - \mu) > 0\}$ supports the
alternating sum
\[
  m_q(\lambda, \mu)
    = \sum_{w \in W} \mathrm{sgn}(w)\, \wp_q(w \cdot \lambda - \mu) \in \mathbb{Z}[X],
\]
which evaluates at $X = 1$ to `RootPairing.kostantMultiplicity`.

## Main definitions

* `RootPairing.kostantPartitionPartCount`: total multiplicity $\sum_{\alpha \in \Phi^+} c(\alpha)$
  of a Kostant partition.
* `RootPairing.kostantQPartition`: the $q$-analog polynomial $\wp_q(\nu) \in \mathbb{Z}[X]$.
* `RootPairing.weylAlternationSet`: the finite set $\mathcal{A}(\lambda, \mu) \subseteq W$ of
  Weyl-group elements with $\wp(w \cdot \lambda - \mu) > 0$.
* `RootPairing.kostantQMultiplicity`: Lusztig's $q$-weight multiplicity
  $m_q(\lambda, \mu) \in \mathbb{Z}[X]$.

## Main results

* `RootPairing.eval_one_kostantQPartition`: $\wp_1(\nu) = \wp(\nu)$.
* `RootPairing.coeff_kostantQPartition`: the $X^k$-coefficient of $\wp_q(\nu)$ counts Kostant
  partitions of $\nu$ into $k$ positive roots.
* `RootPairing.kostantQPartition_zero`, `RootPairing.kostantQPartition_simple_root`: base values
  $\wp_q(0) = 1$ and $\wp_q(\alpha_i) = X$ for simple roots.
* `RootPairing.kostantQPartition_add_of_nonStraddling`: multiplicativity $\wp_q(\nu_1 + \nu_2) =
  \wp_q(\nu_1) \wp_q(\nu_2)$ across non-straddling simple-root blocks.
* `RootPairing.kostantQPartition_map_equiv`, `RootPairing.weylAlternationSet_map_equiv`,
  `RootPairing.kostantQMultiplicity_map_equiv`: invariance under equivalences of root pairings.
* `RootPairing.kostantQPartition_rootPairingBaseChange`,
  `RootPairing.weylAlternationSet_rootPairingBaseChange`,
  `RootPairing.kostantQMultiplicity_rootPairingBaseChange`: invariance under scalar base change.
* `RootPairing.eval_one_kostantQMultiplicity`: $m_1(\lambda, \mu) = m(\lambda, \mu)$.

## References

* Matt McClinton, *On the $q$-multiplicity of sums of distinct simple roots of
  $\mathfrak{sl}_{r+1}(\mathbb{C})$*, arXiv:2603.20053 (2026) (source licensed under CC BY 4.0).
-/

public section

open Function TauCeti

namespace RootPairing

universe u v w x

section KostantQPartition

variable {ι : Type u} {R : Type v} {M : Type w} {N : Type x}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [CharZero R]
  (P : RootPairing ι R M N) [Finite ι] (b : P.Base)

/-- The total number of positive roots (counted with multiplicity) in a Kostant partition. -/
noncomputable def kostantPartitionPartCount (c : ι → ℕ) : ℕ :=
  ∑ i ∈ posRootsFinset P b, c i

/-- Defining formula for `RootPairing.kostantPartitionPartCount`. -/
theorem kostantPartitionPartCount_def (c : ι → ℕ) :
    kostantPartitionPartCount P b c = ∑ i ∈ posRootsFinset P b, c i := by
  rw [kostantPartitionPartCount]

@[simp]
theorem kostantPartitionPartCount_zero :
    kostantPartitionPartCount P b (0 : ι → ℕ) = 0 := by
  simp [kostantPartitionPartCount]

@[simp]
theorem kostantPartitionPartCount_add (c₁ c₂ : ι → ℕ) :
    kostantPartitionPartCount P b (c₁ + c₂) =
      kostantPartitionPartCount P b c₁ + kostantPartitionPartCount P b c₂ := by
  simp [kostantPartitionPartCount, Finset.sum_add_distrib]

@[simp]
theorem kostantPartitionPartCount_single [DecidableEq ι] {i : ι} (hi : i ∈ b.support) :
    kostantPartitionPartCount P b (Pi.single i 1) = 1 := by
  rw [kostantPartitionPartCount_def,
    Finset.sum_eq_single_of_mem i
      ((mem_posRootsFinset P b i).mpr (support_subset_posRoots P b hi))
      fun k _ hk ↦ Pi.single_eq_of_ne hk 1]
  simp

/-- **The $q$-analog of Kostant's partition function** $\wp_q(\nu) \in \mathbb{Z}[X]$: the
generating polynomial $\sum_c X^{|c|}$ over all Kostant partitions $c$ of $\nu$, where
$|c| = \sum_{\alpha \in \Phi^+} c(\alpha)$. -/
noncomputable def kostantQPartition (ν : M) : Polynomial ℤ :=
  ∑ᶠ c : {c : ι → ℕ // IsKostantPartition P b ν c},
    Polynomial.X ^ kostantPartitionPartCount P b c.val

/-- Defining finite-sum formula for `RootPairing.kostantQPartition`. -/
theorem kostantQPartition_def (ν : M) :
    kostantQPartition P b ν =
      ∑ᶠ c : {c : ι → ℕ // IsKostantPartition P b ν c},
        Polynomial.X ^ kostantPartitionPartCount P b c.val := by
  rw [kostantQPartition]

/-- Expression of `RootPairing.kostantQPartition` as a `Finset.univ` sum for any `Fintype`
instance on the Kostant partitions of `ν`. -/
theorem kostantQPartition_eq_sum (ν : M)
    [Fintype {c : ι → ℕ // IsKostantPartition P b ν c}] :
    kostantQPartition P b ν =
      ∑ c : {c : ι → ℕ // IsKostantPartition P b ν c},
        Polynomial.X ^ kostantPartitionPartCount P b c.val := by
  rw [kostantQPartition_def, finsum_eq_sum_of_fintype]

/-- Evaluating $\wp_q(\nu)$ at $q = 1$ recovers the ordinary Kostant partition function
`TauCeti.kostantPartition`. -/
@[simp]
theorem eval_one_kostantQPartition (ν : M) :
    (kostantQPartition P b ν).eval 1 = (kostantPartition P b ν : ℤ) := by
  classical
  let _ : Fintype {c : ι → ℕ // IsKostantPartition P b ν c} := Fintype.ofFinite _
  rw [kostantQPartition_eq_sum, ← Polynomial.coe_evalRingHom, map_sum]
  simp [kostantPartition_def, Nat.card_eq_fintype_card]

/-- The $X^k$-coefficient of $\wp_q(\nu)$ equals the number of Kostant partitions of $\nu$ into
$k$ positive roots (counted with multiplicity). -/
theorem coeff_kostantQPartition (ν : M) (k : ℕ) :
    (kostantQPartition P b ν).coeff k =
      (Nat.card {c : ι → ℕ //
        IsKostantPartition P b ν c ∧ kostantPartitionPartCount P b c = k} : ℤ) := by
  classical
  let _ : Fintype {c : ι → ℕ // IsKostantPartition P b ν c} := Fintype.ofFinite _
  let e : {c : ι → ℕ // IsKostantPartition P b ν c ∧ kostantPartitionPartCount P b c = k} ≃
      {c : {c : ι → ℕ // IsKostantPartition P b ν c} //
        kostantPartitionPartCount P b c.val = k} :=
    { toFun := fun c ↦ ⟨⟨c.val, c.property.1⟩, c.property.2⟩
      invFun := fun c ↦ ⟨c.val.val, c.val.property, c.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [kostantQPartition_eq_sum, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow, Finset.sum_boole]
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 2
  ext c
  simp [eq_comm]

/-- $\wp_q(0) = 1$: the zero partition is the unique Kostant partition of $0$ and has $0$ parts. -/
@[simp]
theorem kostantQPartition_zero : kostantQPartition P b (0 : M) = 1 := by
  classical
  let _ : Fintype {c : ι → ℕ // IsKostantPartition P b (0 : M) c} := Fintype.ofFinite _
  let _ : Unique {c : ι → ℕ // IsKostantPartition P b (0 : M) c} :=
    { default := ⟨0, (isKostantPartition_zero_iff P b).mpr rfl⟩
      uniq := fun x ↦ Subtype.ext ((isKostantPartition_zero_iff P b).mp x.property) }
  rw [kostantQPartition_eq_sum, Fintype.sum_unique]
  change Polynomial.X ^ kostantPartitionPartCount P b (0 : ι → ℕ) = 1
  simp

/-- $\wp_q(\nu) = 0$ whenever $\nu$ has no Kostant partition. -/
theorem kostantQPartition_eq_zero_of_not_exists {ν : M}
    (h : ¬ ∃ c, IsKostantPartition P b ν c) :
    kostantQPartition P b ν = 0 := by
  have hempty : IsEmpty {c : ι → ℕ // IsKostantPartition P b ν c} :=
    ⟨fun x ↦ h ⟨x.val, x.property⟩⟩
  rw [kostantQPartition_def, finsum_of_isEmpty]

/-- For every simple root $\alpha_i$, $\wp_q(\alpha_i) = X$. -/
@[simp]
theorem kostantQPartition_simple_root {i : ι} (hi : i ∈ b.support) :
    kostantQPartition P b (P.root i) = Polynomial.X := by
  classical
  let _ : Fintype {c : ι → ℕ // IsKostantPartition P b (P.root i) c} := Fintype.ofFinite _
  have hipos : i ∈ posRoots P b := support_subset_posRoots P b hi
  let _ : Unique {c : ι → ℕ // IsKostantPartition P b (P.root i) c} :=
    { default := ⟨Pi.single i 1, isKostantPartition_single P b hipos⟩
      uniq := fun x ↦
        Subtype.ext (eq_single_of_isKostantPartition_root_of_mem_support P b hi x.property) }
  rw [kostantQPartition_eq_sum, Fintype.sum_unique]
  change Polynomial.X ^ kostantPartitionPartCount P b (Pi.single i 1) = Polynomial.X
  simp [hi]

/-- Equivalence of `kostantQPartition` along an equivalence of root pairings. -/
theorem kostantQPartition_map_equiv {ι₂ M₂ N₂ : Type*}
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂]
    {P₂ : RootPairing ι₂ R M₂ N₂} [Finite ι₂] (e : P.Equiv P₂) (ν : M) :
    kostantQPartition P₂ (b.map e) (e.weightEquiv ν) = kostantQPartition P b ν := by
  classical
  let _ : Fintype {c : ι → ℕ // IsKostantPartition P b ν c} := Fintype.ofFinite _
  let _ : Fintype {c : ι₂ → ℕ // IsKostantPartition P₂ (b.map e) (e.weightEquiv ν) c} :=
    Fintype.ofFinite _
  have hpos_iff : ∀ j : ι₂, j ∈ posRootsFinset P₂ (b.map e) ↔
      e.indexEquiv.symm j ∈ posRootsFinset P b := by
    intro j
    rw [mem_posRootsFinset, mem_posRootsFinset, posRoots_map]
    refine ⟨fun ⟨i, hi, hij⟩ ↦ ?_,
      fun h ↦ ⟨e.indexEquiv.symm j, h, e.indexEquiv.apply_symm_apply j⟩⟩
    have hij' : e.indexEquiv.symm j = i := e.indexEquiv.symm_apply_eq.mpr hij.symm
    exact hij' ▸ hi
  have hsum_eq : ∀ c : ι → ℕ,
      ∑ j ∈ posRootsFinset P₂ (b.map e), c (e.indexEquiv.symm j) • P₂.root j =
        e.weightEquiv (∑ i ∈ posRootsFinset P b, c i • P.root i) := by
    intro c
    rw [map_sum]
    refine Finset.sum_bij (fun j _ ↦ e.indexEquiv.symm j)
      (fun j hj ↦ (hpos_iff j).mp hj)
      (fun j₁ _ j₂ _ h ↦ e.indexEquiv.symm.injective h)
      (fun i hi ↦ ⟨e.indexEquiv i, (hpos_iff (e.indexEquiv i)).mpr (by simpa using hi),
        e.indexEquiv.symm_apply_apply i⟩)
      (fun j _ ↦ ?_)
    rw [map_nsmul]
    congr 1
    have h1 := (RootPairing.Hom.root_weightMap_apply P P₂ (e.indexEquiv.symm j) e.toHom).symm
    simpa using h1
  have hpart_eq : ∀ c : ι → ℕ,
      kostantPartitionPartCount P₂ (b.map e) (fun j ↦ c (e.indexEquiv.symm j)) =
        kostantPartitionPartCount P b c := by
    intro c
    simp only [kostantPartitionPartCount_def]
    exact Finset.sum_bij (fun j _ ↦ e.indexEquiv.symm j)
      (fun j hj ↦ (hpos_iff j).mp hj)
      (fun j₁ _ j₂ _ h ↦ e.indexEquiv.symm.injective h)
      (fun i hi ↦ ⟨e.indexEquiv i, (hpos_iff (e.indexEquiv i)).mpr (by simpa using hi),
        e.indexEquiv.symm_apply_apply i⟩)
      (fun _ _ ↦ rfl)
  have his_iff : ∀ c : ι → ℕ,
      IsKostantPartition P₂ (b.map e) (e.weightEquiv ν) (fun j ↦ c (e.indexEquiv.symm j)) ↔
        IsKostantPartition P b ν c := by
    intro c
    simp only [isKostantPartition_iff, hsum_eq c, e.weightEquiv.injective.eq_iff]
    refine and_congr ?_ Iff.rfl
    simp only [Set.subset_def, mem_support, posRoots_map, Set.mem_image]
    constructor
    · intro h i hi
      obtain ⟨j, hj, hij⟩ := h (e.indexEquiv i) (by simpa using hi)
      exact (e.indexEquiv.injective hij) ▸ hj
    · rintro h j hj
      exact ⟨e.indexEquiv.symm j, h (e.indexEquiv.symm j) (mem_support.mpr hj),
        e.indexEquiv.apply_symm_apply j⟩
  have his_iff' : ∀ c₂ : ι₂ → ℕ,
      IsKostantPartition P₂ (b.map e) (e.weightEquiv ν) c₂ ↔
        IsKostantPartition P b ν (fun i ↦ c₂ (e.indexEquiv i)) := by
    intro c₂
    have heq : (fun j ↦ c₂ (e.indexEquiv (e.indexEquiv.symm j))) = c₂ := by
      funext j
      simp
    have h := his_iff (fun i ↦ c₂ (e.indexEquiv i))
    rwa [heq] at h
  let equivPart : {c : ι → ℕ // IsKostantPartition P b ν c} ≃
      {c₂ : ι₂ → ℕ // IsKostantPartition P₂ (b.map e) (e.weightEquiv ν) c₂} :=
    { toFun := fun c ↦ ⟨fun j ↦ c.val (e.indexEquiv.symm j), (his_iff c.val).mpr c.property⟩
      invFun := fun c₂ ↦ ⟨fun i ↦ c₂.val (e.indexEquiv i), (his_iff' c₂.val).mp c₂.property⟩
      left_inv := fun c ↦ Subtype.ext (funext fun i ↦ by simp)
      right_inv := fun c₂ ↦ Subtype.ext (funext fun j ↦ by simp) }
  rw [kostantQPartition_eq_sum, kostantQPartition_eq_sum]
  symm
  refine Fintype.sum_equiv equivPart _ _ fun c ↦ ?_
  change Polynomial.X ^ kostantPartitionPartCount P b c.val =
    Polynomial.X ^ kostantPartitionPartCount P₂ (b.map e) (fun j ↦ c.val (e.indexEquiv.symm j))
  rw [hpart_eq c.val]

/-- **Multiplicativity of $\wp_q$ across non-straddling simple-root blocks.**
If `J₁, J₂ ⊆ b.support` are disjoint, no positive root has simple-root expansion supported inside
`J₁ ∪ J₂` while meeting both `J₁` and `J₂`, and `ν₁, ν₂` are nonnegative integer combinations of
`J₁` and `J₂` respectively, then $\wp_q(\nu_1 + \nu_2) = \wp_q(\nu_1)\wp_q(\nu_2)$. -/
theorem kostantQPartition_add_of_nonStraddling [DecidableEq ι]
    {J₁ J₂ : Finset ι} (hJ₁ : J₁ ⊆ b.support) (hJ₂ : J₂ ⊆ b.support) (hdisj : Disjoint J₁ J₂)
    (hnoStraddle : ∀ α ∈ posRootsFinset P b, ∀ f : b.support → ℕ,
      P.root α = ∑ k : b.support, f k • P.root k →
      (∀ k : b.support, f k ≠ 0 → (k : ι) ∈ (J₁ ∪ J₂ : Finset ι)) →
      (∀ k : b.support, f k ≠ 0 → (k : ι) ∈ J₁) ∨
      (∀ k : b.support, f k ≠ 0 → (k : ι) ∈ J₂))
    {ν₁ ν₂ : M} {a₁ a₂ : ι → ℕ}
    (hν₁ : ν₁ = ∑ k ∈ J₁, a₁ k • P.root k)
    (hν₂ : ν₂ = ∑ k ∈ J₂, a₂ k • P.root k) :
    kostantQPartition P b (ν₁ + ν₂) =
      kostantQPartition P b ν₁ * kostantQPartition P b ν₂ := by
  classical
  let _ : Fintype {c : ι → ℕ // IsKostantPartition P b (ν₁ + ν₂) c} := Fintype.ofFinite _
  let _ : Fintype {c : ι → ℕ // IsKostantPartition P b ν₁ c} := Fintype.ofFinite _
  let _ : Fintype {c : ι → ℕ // IsKostantPartition P b ν₂ c} := Fintype.ofFinite _
  have hli : ∀ g₁ g₂ : b.support → ℕ,
      (∑ k : b.support, g₁ k • P.root k) = (∑ k : b.support, g₂ k • P.root k) → g₁ = g₂ := by
    intro g₁ g₂ hsum
    funext k
    have hzero : ∑ m : b.support, ((g₁ m : R) - (g₂ m : R)) • P.root m = 0 := by
      simp_rw [sub_smul, Nat.cast_smul_eq_nsmul, Finset.sum_sub_distrib, sub_eq_zero]
      exact hsum
    have hk := Fintype.linearIndependent_iff.mp b.linearIndepOn_root
      (fun m ↦ (g₁ m : R) - (g₂ m : R)) hzero k
    exact Nat.cast_injective (sub_eq_zero.mp hk)
  have hex_nat : ∀ {α : ι}, α ∈ posRootsFinset P b →
      ∃ f : b.support → ℕ, (∃ k : b.support, f k ≠ 0) ∧
        P.root α = ∑ k : b.support, f k • P.root k := by
    intro α hα
    obtain ⟨g, hg⟩ := (mem_posRootCone P b).mp
      (root_mem_posRootCone_of_mem_posRoots P b ((mem_posRootsFinset P b α).mp hα))
    refine ⟨fun k ↦ g k, ?_, ?_⟩
    · by_contra hnot
      push Not at hnot
      have h0 : P.root α = 0 := by
        rw [hg]
        exact Finset.sum_eq_zero fun k hk ↦ by simp [hnot ⟨k, hk⟩]
      exact P.ne_zero α h0
    · rw [hg, ← Finset.sum_coe_sort b.support]
  let Φ₁ : Finset ι := (posRootsFinset P b).filter
    fun α ↦ ∃ f : b.support → ℕ,
      (∀ k : b.support, f k ≠ 0 → (k : ι) ∈ J₁) ∧ P.root α = ∑ k : b.support, f k • P.root k
  let Φ₂ : Finset ι := (posRootsFinset P b).filter
    fun α ↦ ∃ f : b.support → ℕ,
      (∀ k : b.support, f k ≠ 0 → (k : ι) ∈ J₂) ∧ P.root α = ∑ k : b.support, f k • P.root k
  have hΦ_disj : Disjoint Φ₁ Φ₂ := by
    rw [Finset.disjoint_left]
    intro α hα₁ hα₂
    obtain ⟨f₀, ⟨k₀, hk₀⟩, hf₀⟩ := hex_nat (Finset.mem_filter.mp hα₁).1
    obtain ⟨f₁, hf₁J, hf₁⟩ := (Finset.mem_filter.mp hα₁).2
    obtain ⟨f₂, hf₂J, hf₂⟩ := (Finset.mem_filter.mp hα₂).2
    obtain rfl := hli f₀ f₁ (hf₀.symm.trans hf₁)
    obtain rfl := hli f₀ f₂ (hf₀.symm.trans hf₂)
    exact Finset.disjoint_left.mp hdisj (hf₁J k₀ hk₀) (hf₂J k₀ hk₀)
  have hmem_of_supp : ∀ {ν : M} {J : Finset ι} (hJ : J ⊆ b.support) {a : ι → ℕ}
      (hν : ν = ∑ k ∈ J, a k • P.root k) {c : ι → ℕ} (hc : IsKostantPartition P b ν c)
      {α : ι} (hα : α ∈ posRootsFinset P b) (hcα : c α ≠ 0),
      ∃ f : b.support → ℕ,
        (∀ k : b.support, f k ≠ 0 → (k : ι) ∈ J) ∧ P.root α = ∑ k : b.support, f k • P.root k := by
    intro ν J hJ a hν c hc α hα hcα
    obtain ⟨fα, -, hfα⟩ := hex_nat hα
    refine ⟨fα, fun k hk ↦ ?_, hfα⟩
    by_contra hkJ
    choose fβ _ hfβ using fun (β : posRootsFinset P b) ↦ hex_nat β.property
    let g_c : b.support → ℕ := fun m ↦
      ∑ β : posRootsFinset P b, c β.val * fβ β m
    let g_a : b.support → ℕ := fun m ↦ if (m : ι) ∈ J then a m else 0
    have hsum_c : ν = ∑ m : b.support, g_c m • P.root m := by
      rw [← ((isKostantPartition_iff P b ν c).mp hc).2, ← Finset.sum_coe_sort (posRootsFinset P b)]
      simp_rw [fun β : posRootsFinset P b ↦ hfβ β, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [g_c, Finset.sum_smul, mul_smul]
    have hsum_a : ν = ∑ m : b.support, g_a m • P.root m := by
      rw [hν]
      calc
        ∑ m ∈ J, a m • P.root m
          = ∑ m ∈ b.support, if m ∈ J then a m • P.root m else 0 := by
              rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hJ]
        _ = ∑ m : b.support, g_a m • P.root m := by
              rw [← Finset.sum_coe_sort b.support]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              by_cases hmJ : (m : ι) ∈ J <;> simp [g_a, hmJ]
    have hg_eq : g_c = g_a := hli g_c g_a (hsum_c.symm.trans hsum_a)
    have hk_eq : g_c k = g_a k := congrFun hg_eq k
    have hfβ_α : P.root α = ∑ m : b.support, fβ ⟨α, hα⟩ m • P.root m := hfβ ⟨α, hα⟩
    have hf_eq := hli fα (fβ ⟨α, hα⟩) (hfα.symm.trans hfβ_α)
    have hpos : 0 < g_a k := by
      have hterm : 0 < c α * fβ ⟨α, hα⟩ k :=
        mul_pos (Nat.pos_iff_ne_zero.mpr hcα) (Nat.pos_iff_ne_zero.mpr (hf_eq ▸ hk))
      have hle : c α * fβ ⟨α, hα⟩ k ≤ g_c k :=
        Finset.single_le_sum (f := fun β : posRootsFinset P b ↦ c β.val * fβ β k)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨α, hα⟩ : posRootsFinset P b))
      exact hk_eq ▸ lt_of_lt_of_le hterm hle
    simp [g_a, hkJ] at hpos
  let a₁₂ : ι → ℕ := fun k ↦ if k ∈ J₁ then a₁ k else a₂ k
  have hν_union : ν₁ + ν₂ = ∑ k ∈ J₁ ∪ J₂, a₁₂ k • P.root k := by
    rw [hν₁, hν₂, Finset.sum_union hdisj]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [a₁₂, hk]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : k ∉ J₁ := Finset.disjoint_right.mp hdisj hk
      simp [a₁₂, hk1]
  have hsupp_union : ∀ {c : ι → ℕ}, IsKostantPartition P b (ν₁ + ν₂) c →
      ∀ α, c α ≠ 0 → α ∈ Φ₁ ∪ Φ₂ := by
    intro c hc α hcα
    have hα_pos : α ∈ posRootsFinset P b :=
      (mem_posRootsFinset P b α).mpr (((isKostantPartition_iff P b _ c).mp hc).1
        (mem_support.mpr hcα))
    obtain ⟨f, hfJ, hf⟩ := hmem_of_supp (Finset.union_subset hJ₁ hJ₂) hν_union hc hα_pos hcα
    rcases hnoStraddle α hα_pos f hf hfJ with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hα_pos, f, h1, hf⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hα_pos, f, h2, hf⟩)
  have hsupp₁ : ∀ {c : ι → ℕ}, IsKostantPartition P b ν₁ c →
      ∀ α, c α ≠ 0 → α ∈ Φ₁ := by
    intro c hc α hcα
    have hα_pos : α ∈ posRootsFinset P b :=
      (mem_posRootsFinset P b α).mpr (((isKostantPartition_iff P b _ c).mp hc).1
        (mem_support.mpr hcα))
    exact Finset.mem_filter.mpr ⟨hα_pos, hmem_of_supp hJ₁ hν₁ hc hα_pos hcα⟩
  have hsupp₂ : ∀ {c : ι → ℕ}, IsKostantPartition P b ν₂ c →
      ∀ α, c α ≠ 0 → α ∈ Φ₂ := by
    intro c hc α hcα
    have hα_pos : α ∈ posRootsFinset P b :=
      (mem_posRootsFinset P b α).mpr (((isKostantPartition_iff P b _ c).mp hc).1
        (mem_support.mpr hcα))
    exact Finset.mem_filter.mpr ⟨hα_pos, hmem_of_supp hJ₂ hν₂ hc hα_pos hcα⟩
  let toSum :
      {c₁ : ι → ℕ // IsKostantPartition P b ν₁ c₁} ×
        {c₂ : ι → ℕ // IsKostantPartition P b ν₂ c₂} →
      {c : ι → ℕ // IsKostantPartition P b (ν₁ + ν₂) c} :=
    fun ⟨c₁, c₂⟩ ↦ ⟨c₁.val + c₂.val, (isKostantPartition_iff P b _ _).mpr ⟨fun α hα ↦ by
      rcases ne_or_eq (c₁.val α) 0 with h1 | h1
      · exact ((isKostantPartition_iff P b ν₁ c₁.val).mp c₁.property).1 (mem_support.mpr h1)
      · have h2 : c₂.val α ≠ 0 := fun h2 ↦ mem_support.mp hα (by simp [h1, h2])
        exact ((isKostantPartition_iff P b ν₂ c₂.val).mp c₂.property).1 (mem_support.mpr h2),
      by
        simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        rw [((isKostantPartition_iff P b ν₁ c₁.val).mp c₁.property).2,
          ((isKostantPartition_iff P b ν₂ c₂.val).mp c₂.property).2]⟩⟩
  let ofSum :
      {c : ι → ℕ // IsKostantPartition P b (ν₁ + ν₂) c} →
      {c₁ : ι → ℕ // IsKostantPartition P b ν₁ c₁} ×
        {c₂ : ι → ℕ // IsKostantPartition P b ν₂ c₂} :=
    fun c ↦
      let c₁ : ι → ℕ := fun α ↦ if α ∈ Φ₁ then c.val α else 0
      let c₂ : ι → ℕ := fun α ↦ if α ∈ Φ₂ then c.val α else 0
      have hc_eq : c.val = c₁ + c₂ := by
        funext α
        by_cases h1 : α ∈ Φ₁
        · have h2 : α ∉ Φ₂ := Finset.disjoint_left.mp hΦ_disj h1
          simp [c₁, c₂, h1, h2]
        · by_cases h2 : α ∈ Φ₂
          · simp [c₁, c₂, h1, h2]
          · have h0 : c.val α = 0 := by
              by_contra hne
              rcases Finset.mem_union.mp
                (hsupp_union c.property α hne) with ha | ha <;> contradiction
            simp [c₁, c₂, h1, h2, h0]
      have hsum₁₂ :
          (∑ α ∈ posRootsFinset P b, c₁ α • P.root α) +
            (∑ α ∈ posRootsFinset P b, c₂ α • P.root α) = ν₁ + ν₂ := by
        have hc_raw := ((isKostantPartition_iff P b (ν₁ + ν₂) c.val).mp c.property).2
        rw [hc_eq] at hc_raw
        simpa only [Pi.add_apply, add_smul, Finset.sum_add_distrib] using hc_raw
      have hexpand_Φ : ∀ {Φ : Finset ι} {J : Finset ι} (hΦ_sub : Φ ⊆ posRootsFinset P b)
          (hΦ : ∀ α ∈ Φ, ∃ f : b.support → ℕ,
            (∀ k : b.support, f k ≠ 0 → (k : ι) ∈ J) ∧
            P.root α = ∑ k : b.support, f k • P.root k)
          (d : ι → ℕ) (hd : ∀ α, d α ≠ 0 → α ∈ Φ),
          ∃ g : b.support → ℕ, (∀ k : b.support, g k ≠ 0 → (k : ι) ∈ J) ∧
            (∑ α ∈ posRootsFinset P b, d α • P.root α) = ∑ k : b.support, g k • P.root k := by
        intro Φ J hΦ_sub hΦ d hd
        choose f hfJ hf using fun (α : Φ) ↦ hΦ α.val α.property
        refine ⟨fun k ↦ ∑ α : Φ, d α.val * f α k, fun k hk ↦ ?_, ?_⟩
        · by_contra hkJ
          have h0 : (∑ α : Φ, d α.val * f α k) = 0 :=
            Finset.sum_eq_zero fun α _ ↦ by
              by_cases hfk : f α k = 0
              · simp [hfk]
              · exact absurd (hfJ α k hfk) hkJ
          exact hk h0
        · have hsub : (∑ α ∈ posRootsFinset P b, d α • P.root α) =
              ∑ α : Φ, d α.val • P.root α.val := by
            rw [Finset.sum_coe_sort Φ (fun α ↦ d α • P.root α)]
            symm
            refine Finset.sum_subset hΦ_sub fun α _ hαΦ ↦ ?_
            have hd0 : d α = 0 := by_contra fun h ↦ hαΦ (hd α h)
            simp [hd0]
          rw [hsub]
          simp_rw [fun α : Φ ↦ hf α, Finset.smul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [Finset.sum_smul, mul_smul]
      have hd₁ : ∀ α, c₁ α ≠ 0 → α ∈ Φ₁ := fun α h ↦ by
        by_cases h1 : α ∈ Φ₁
        · exact h1
        · simp [c₁, h1] at h
      have hd₂ : ∀ α, c₂ α ≠ 0 → α ∈ Φ₂ := fun α h ↦ by
        by_cases h2 : α ∈ Φ₂
        · exact h2
        · simp [c₂, h2] at h
      let hex1 := hexpand_Φ (Finset.filter_subset _ _)
        (fun _ hα ↦ (Finset.mem_filter.mp hα).2) c₁ hd₁
      let g₁ := hex1.choose
      let hg₁J := hex1.choose_spec.1
      let hg₁ := hex1.choose_spec.2
      let hex2 := hexpand_Φ (Finset.filter_subset _ _)
        (fun _ hα ↦ (Finset.mem_filter.mp hα).2) c₂ hd₂
      let g₂ := hex2.choose
      let hg₂J := hex2.choose_spec.1
      let hg₂ := hex2.choose_spec.2
      let ga₁ : b.support → ℕ := fun k ↦ if (k : ι) ∈ J₁ then a₁ k else 0
      let ga₂ : b.support → ℕ := fun k ↦ if (k : ι) ∈ J₂ then a₂ k else 0
      have hga₁ : ν₁ = ∑ k : b.support, ga₁ k • P.root k := by
        rw [hν₁]
        calc
          ∑ m ∈ J₁, a₁ m • P.root m
            = ∑ m ∈ b.support, if m ∈ J₁ then a₁ m • P.root m else 0 := by
                rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hJ₁]
          _ = ∑ k : b.support, ga₁ k • P.root k := by
                rw [← Finset.sum_coe_sort b.support]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                by_cases hk1 : (k : ι) ∈ J₁ <;> simp [ga₁, hk1]
      have hga₂ : ν₂ = ∑ k : b.support, ga₂ k • P.root k := by
        rw [hν₂]
        calc
          ∑ m ∈ J₂, a₂ m • P.root m
            = ∑ m ∈ b.support, if m ∈ J₂ then a₂ m • P.root m else 0 := by
                rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hJ₂]
          _ = ∑ k : b.support, ga₂ k • P.root k := by
                rw [← Finset.sum_coe_sort b.support]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                by_cases hk2 : (k : ι) ∈ J₂ <;> simp [ga₂, hk2]
      have hsum_g :
          (∑ k : b.support, (g₁ k + g₂ k) • P.root k) =
            ∑ k : b.support, (ga₁ k + ga₂ k) • P.root k := by
        simp_rw [add_smul, Finset.sum_add_distrib]
        rw [← hg₁, ← hg₂, ← hga₁, ← hga₂, hsum₁₂]
      have hg_eq := hli (fun k ↦ g₁ k + g₂ k) (fun k ↦ ga₁ k + ga₂ k) hsum_g
      have hg₁_eq : g₁ = ga₁ := by
        funext k
        have hk := congrFun hg_eq k
        by_cases hk1 : (k : ι) ∈ J₁
        · have hk2 : (k : ι) ∉ J₂ := Finset.disjoint_left.mp hdisj hk1
          have hg20 : g₂ k = 0 := by_contra fun hne ↦ hk2 (hg₂J k hne)
          simpa [ga₁, ga₂, hk1, hk2, hg20] using hk
        · have hg10 : g₁ k = 0 := by_contra fun hne ↦ hk1 (hg₁J k hne)
          simp [ga₁, hk1, hg10]
      have hg₂_eq : g₂ = ga₂ := by
        funext k
        have hk := congrFun hg_eq k
        by_cases hk2 : (k : ι) ∈ J₂
        · have hk1 : (k : ι) ∉ J₁ := Finset.disjoint_right.mp hdisj hk2
          have hg10 : g₁ k = 0 := by_contra fun hne ↦ hk1 (hg₁J k hne)
          simpa [ga₁, ga₂, hk1, hk2, hg10] using hk
        · have hg20 : g₂ k = 0 := by_contra fun hne ↦ hk2 (hg₂J k hne)
          simp [ga₂, hk2, hg20]
      have hs₁ : ∑ α ∈ posRootsFinset P b, c₁ α • P.root α = ν₁ := by
        rw [hg₁]
        change ∑ k : b.support, g₁ k • P.root k = ν₁
        rw [hg₁_eq, ← hga₁]
      have hs₂ : ∑ α ∈ posRootsFinset P b, c₂ α • P.root α = ν₂ := by
        rw [hg₂]
        change ∑ k : b.support, g₂ k • P.root k = ν₂
        rw [hg₂_eq, ← hga₂]
      (⟨c₁, (isKostantPartition_iff P b ν₁ c₁).mpr ⟨fun α hα ↦ by
        by_cases h1 : α ∈ Φ₁
        · exact (mem_posRootsFinset P b α).mp (Finset.mem_filter.mp h1).1
        · exact absurd (rfl : (0 : ℕ) = 0) (by simpa [c₁, h1] using mem_support.mp hα), hs₁⟩⟩,
       ⟨c₂, (isKostantPartition_iff P b ν₂ c₂).mpr ⟨fun α hα ↦ by
        by_cases h2 : α ∈ Φ₂
        · exact (mem_posRootsFinset P b α).mp (Finset.mem_filter.mp h2).1
        · exact absurd (rfl : (0 : ℕ) = 0) (by simpa [c₂, h2] using mem_support.mp hα), hs₂⟩⟩)
  let equivProd :
      {c₁ : ι → ℕ // IsKostantPartition P b ν₁ c₁} ×
        {c₂ : ι → ℕ // IsKostantPartition P b ν₂ c₂} ≃
      {c : ι → ℕ // IsKostantPartition P b (ν₁ + ν₂) c} :=
    { toFun := toSum
      invFun := ofSum
      left_inv := fun ⟨c₁, c₂⟩ ↦ by
        ext α
        · simp only [ofSum, toSum]
          by_cases h1 : α ∈ Φ₁
          · have h2 : α ∉ Φ₂ := Finset.disjoint_left.mp hΦ_disj h1
            have hc₂0 : c₂.val α = 0 := by
              by_contra hne
              exact h2 (hsupp₂ c₂.property α hne)
            simp [h1, hc₂0]
          · have hc₁0 : c₁.val α = 0 := by
              by_contra hne
              exact h1 (hsupp₁ c₁.property α hne)
            simp [h1, hc₁0]
        · simp only [ofSum, toSum]
          by_cases h2 : α ∈ Φ₂
          · have h1 : α ∉ Φ₁ := Finset.disjoint_right.mp hΦ_disj h2
            have hc₁0 : c₁.val α = 0 := by
              by_contra hne
              exact h1 (hsupp₁ c₁.property α hne)
            simp [h2, hc₁0]
          · have hc₂0 : c₂.val α = 0 := by
              by_contra hne
              exact h2 (hsupp₂ c₂.property α hne)
            simp [h2, hc₂0]
      right_inv := fun c ↦ by
        ext α
        simp only [toSum, ofSum, Pi.add_apply]
        by_cases h1 : α ∈ Φ₁
        · have h2 : α ∉ Φ₂ := Finset.disjoint_left.mp hΦ_disj h1
          simp [h1, h2]
        · by_cases h2 : α ∈ Φ₂
          · simp [h1, h2]
          · have h0 : c.val α = 0 := by
              by_contra hne
              rcases Finset.mem_union.mp
                (hsupp_union c.property α hne) with ha | ha <;> contradiction
            simp [h0] }
  rw [kostantQPartition_eq_sum P b ν₁, kostantQPartition_eq_sum P b ν₂,
    Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  rw [kostantQPartition_eq_sum P b (ν₁ + ν₂)]
  symm
  refine Fintype.sum_equiv equivProd _ _ fun ⟨c₁, c₂⟩ ↦ ?_
  simp [equivProd, toSum, pow_add]

section QPartitionBaseChange

variable {κ : Type*} [Fintype κ] [IsDomain R]
  (K : Type*) [CommRing K] [IsDomain K] [CharZero K] [Algebra R K] [FaithfulSMul R K]
  (P : RootPairing ι R (κ → R) (κ → R)) (hP : ∀ x y, P.toLinearMap x y = x ⬝ᵥ y)
  (b : P.Base)

omit [Finite ι] [IsDomain R] in
private theorem height_rootPairingBaseChangeBase (i : ι) :
    (rootPairingBaseChangeBase K P hP b).height i = b.height i := by
  let Q := rootPairingBaseChange K P hP
  let bQ := rootPairingBaseChangeBase K P hP b
  obtain ⟨f, _, ⟨_, hf⟩⟩ := b.exists_root_eq_sum_int i
  have hfQ : Q.root i = ∑ l ∈ bQ.support, f l • Q.root l := by
    have hsmul : ∀ (z : ℤ) (x : κ → R),
        Pi.algebraMap κ R K (z • x) = z • Pi.algebraMap κ R K x :=
      fun z x ↦ map_zsmul (Pi.algebraMap κ R K) z x
    dsimp [Q, bQ]
    rw [support_rootPairingBaseChangeBase]
    simp only [root_rootPairingBaseChange, ← hsmul, ← map_sum]
    rw [hf]
  rw [bQ.height_eq_sum hfQ, b.height_eq_sum hf]
  dsimp [bQ]
  rw [support_rootPairingBaseChangeBase]

omit [Finite ι] [IsDomain R] in
private theorem isPos_rootPairingBaseChangeBase (i : ι) :
    (rootPairingBaseChangeBase K P hP b).IsPos i ↔ b.IsPos i := by
  simp only [RootPairing.Base.isPos_iff, height_rootPairingBaseChangeBase]

omit [IsDomain R] in
private theorem posRootsFinset_rootPairingBaseChange :
    posRootsFinset (rootPairingBaseChange K P hP) (rootPairingBaseChangeBase K P hP b) =
      posRootsFinset P b := by
  ext i
  simp [mem_posRootsFinset, isPos_rootPairingBaseChangeBase]

omit [IsDomain R] in
/-- Invariance of `kostantQPartition` under entrywise scalar base change. -/
theorem kostantQPartition_rootPairingBaseChange (ν : κ → R) :
    kostantQPartition (rootPairingBaseChange K P hP)
        (rootPairingBaseChangeBase K P hP b) (Pi.algebraMap κ R K ν) =
      kostantQPartition P b ν := by
  classical
  let Q := rootPairingBaseChange K P hP
  let bQ := rootPairingBaseChangeBase K P hP b
  let A := Pi.algebraMap κ R K
  let _ : Fintype {c : ι → ℕ // IsKostantPartition P b ν c} := Fintype.ofFinite _
  let _ : Fintype {c : ι → ℕ // IsKostantPartition Q bQ (A ν) c} := Fintype.ofFinite _
  have hposFin : posRootsFinset Q bQ = posRootsFinset P b :=
    posRootsFinset_rootPairingBaseChange K P hP b
  have hpart : ∀ c : ι → ℕ, kostantPartitionPartCount Q bQ c = kostantPartitionPartCount P b c := by
    intro c
    simp only [kostantPartitionPartCount_def, hposFin]
  have his : ∀ c : ι → ℕ, IsKostantPartition Q bQ (A ν) c ↔ IsKostantPartition P b ν c := by
    intro c
    simp only [isKostantPartition_iff, Set.subset_def, mem_support, Q, bQ, mem_posRoots,
      isPos_rootPairingBaseChangeBase, hposFin]
    refine and_congr Iff.rfl ?_
    have hA : ∑ i ∈ posRootsFinset P b, c i • (rootPairingBaseChange K P hP).root i =
        A (∑ i ∈ posRootsFinset P b, c i • P.root i) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [root_rootPairingBaseChange, map_nsmul]
    rw [hA, (piAlgebraMap_injective K).eq_iff]
  rw [kostantQPartition_eq_sum Q bQ (A ν), kostantQPartition_eq_sum P b ν]
  refine Fintype.sum_equiv (Equiv.subtypeEquivRight his) _ _ fun c ↦ ?_
  change Polynomial.X ^ kostantPartitionPartCount Q bQ c.val =
    Polynomial.X ^ kostantPartitionPartCount P b c.val
  rw [hpart c.val]

end QPartitionBaseChange

end KostantQPartition

section AlternationSet

variable {ι : Type u} {R : Type v} {M : Type w} {N : Type x}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [CharZero R] [Invertible (2 : R)]
  (P : RootPairing ι R M N) [Finite ι] (b : P.Base)

/-- **The Weyl alternation set** $\mathcal{A}(\lambda, \mu) =
\{w \in W : \wp(w(\lambda + \rho) - \rho - \mu) > 0\}$, consisting of all Weyl-group elements
whose shifted difference $w \cdot \lambda - \mu$ admits at least one Kostant partition. -/
noncomputable def weylAlternationSet [Fintype P.weylGroup] (lam mu : M) :
    Finset P.weylGroup :=
  @Finset.univ.filter P.weylGroup
    (fun w : P.weylGroup ↦ 0 < kostantPartition P b (dotAction P b w lam - mu))
    (Classical.decPred _)

@[simp]
theorem mem_weylAlternationSet [Fintype P.weylGroup] {lam mu : M} {w : P.weylGroup} :
    w ∈ weylAlternationSet P b lam mu ↔
      0 < kostantPartition P b (dotAction P b w lam - mu) := by
  classical
  simp [weylAlternationSet]

theorem mem_weylAlternationSet_iff_exists [Fintype P.weylGroup] {lam mu : M} {w : P.weylGroup} :
    w ∈ weylAlternationSet P b lam mu ↔
      ∃ c, IsKostantPartition P b (dotAction P b w lam - mu) c := by
  rw [mem_weylAlternationSet, kostantPartition_pos_iff]

end AlternationSet

section AlternationAndMultiplicity

variable {ι : Type u} {R : Type v} {M : Type w} {N : Type x}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [CharZero R] [IsDomain R] [Invertible (2 : R)]
  (P : RootPairing ι R M N) [Finite ι] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

omit [Invertible (2 : R)] in
private theorem weylSign_weylGroupEquiv {ι₂ M₂ N₂ : Type*}
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂]
    {P₂ : RootPairing ι₂ R M₂ N₂} [Finite ι₂] [P₂.IsCrystallographic] [P₂.IsReduced]
    (e : P.Equiv P₂) (w : P.weylGroup) :
    weylSign P₂ (b.map e) (e.weylGroupEquiv w) = weylSign P b w := by
  have hhom : (weylSign P₂ (b.map e)).comp e.weylGroupEquiv.toMonoidHom = weylSign P b := by
    refine eq_weylSign_of_forall_ofIdx P b fun i ↦ ?_
    simp [MonoidHom.comp_apply, RootPairing.Equiv.weylGroupEquiv_ofIdx, weylSign_ofIdx]
  exact DFunLike.congr_fun hhom w

/-- **Lusztig's $q$-analog of Kostant's weight multiplicity formula**:
\[
  m_q(\lambda, \mu) = \sum_{w \in W} \mathrm{sgn}(w)\, \wp_q(w(\lambda + \rho) - \rho - \mu)
    \in \mathbb{Z}[X].
\] -/
noncomputable def kostantQMultiplicity [Fintype P.weylGroup] (lam mu : M) : Polynomial ℤ :=
  ∑ w : P.weylGroup, (weylSign P b w : ℤ) •
    kostantQPartition P b (dotAction P b w lam - mu)

/-- Defining alternating Weyl-group sum for `RootPairing.kostantQMultiplicity`. -/
theorem kostantQMultiplicity_def [Fintype P.weylGroup] (lam mu : M) :
    kostantQMultiplicity P b lam mu =
      ∑ w : P.weylGroup, (weylSign P b w : ℤ) •
        kostantQPartition P b (dotAction P b w lam - mu) := by
  rw [kostantQMultiplicity]

/-- Restricting the sum in `kostantQMultiplicity` to the Weyl alternation set
`RootPairing.weylAlternationSet`. -/
theorem kostantQMultiplicity_eq_sum_weylAlternationSet [Fintype P.weylGroup] (lam mu : M) :
    kostantQMultiplicity P b lam mu =
      ∑ w ∈ weylAlternationSet P b lam mu, (weylSign P b w : ℤ) •
        kostantQPartition P b (dotAction P b w lam - mu) := by
  rw [kostantQMultiplicity_def]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ ?_
  rw [mem_weylAlternationSet, not_lt, Nat.le_zero, kostantPartition_eq_zero_iff] at hw
  simp [kostantQPartition_eq_zero_of_not_exists P b hw]

/-- Evaluating $m_q(\lambda, \mu)$ at $q = 1$ recovers the ordinary Kostant weight multiplicity
`RootPairing.kostantMultiplicity`. -/
@[simp]
theorem eval_one_kostantQMultiplicity [Fintype P.weylGroup] (lam mu : M) :
    (kostantQMultiplicity P b lam mu).eval 1 = kostantMultiplicity P b lam mu := by
  rw [kostantQMultiplicity_def, kostantMultiplicity_def, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp

omit [IsDomain R] [P.IsCrystallographic] [P.IsReduced] in
private theorem dotAction_weylGroupEquiv {ι₂ M₂ N₂ : Type*}
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂]
    {P₂ : RootPairing ι₂ R M₂ N₂} [Finite ι₂]
    (e : P.Equiv P₂) (w : P.weylGroup) (x : M) :
    dotAction P₂ (b.map e) (e.weylGroupEquiv w) (e.weightEquiv x) =
      e.weightEquiv (dotAction P b w x) := by
  have hρ : weylVector P₂ (b.map e) = e.weightEquiv (weylVector P b) := by
    rw [weylVector_def, weylVector_def, twoWeylVector_def, twoWeylVector_def, map_smul, map_sum]
    congr 1
    refine Finset.sum_bij (fun j _ ↦ e.indexEquiv.symm j)
      (fun j hj ↦ by
        rw [mem_posRootsFinset] at hj ⊢
        have hj' : j ∈ e.indexEquiv '' posRoots P b := by
          rw [← posRoots_map]
          exact hj
        obtain ⟨i, hi, hij⟩ := hj'
        exact (e.indexEquiv.symm_apply_eq.mpr hij.symm) ▸ hi)
      (fun j₁ _ j₂ _ h ↦ e.indexEquiv.symm.injective h)
      (fun i hi ↦ ⟨e.indexEquiv i, (mem_posRootsFinset P₂ (b.map e) _).mpr (by
        rw [posRoots_map]
        exact ⟨i, (mem_posRootsFinset P b i).mp hi, rfl⟩),
        e.indexEquiv.symm_apply_apply i⟩)
      (fun j _ ↦ ?_)
    have h1 := (RootPairing.Hom.root_weightMap_apply P P₂ (e.indexEquiv.symm j) e.toHom).symm
    simpa using h1
  rw [dotAction_def, dotAction_def, hρ, ← map_add, e.weylGroupEquiv_smul, ← map_sub]

omit [IsDomain R] [P.IsCrystallographic] [P.IsReduced] in
/-- Transport of `weylAlternationSet` along an equivalence of root pairings. -/
theorem weylAlternationSet_map_equiv {ι₂ M₂ N₂ : Type*}
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂]
    {P₂ : RootPairing ι₂ R M₂ N₂} [Finite ι₂]
    [Fintype P.weylGroup] [Fintype P₂.weylGroup] (e : P.Equiv P₂) (lam mu : M) :
    (weylAlternationSet P b lam mu).map e.weylGroupEquiv.toEquiv.toEmbedding =
      weylAlternationSet P₂ (b.map e) (e.weightEquiv lam) (e.weightEquiv mu) := by
  ext w₂
  obtain ⟨w, rfl⟩ := e.weylGroupEquiv.surjective w₂
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, mem_weylAlternationSet]
  have hk : (kostantPartition P₂ (b.map e)
      (dotAction P₂ (b.map e) (e.weylGroupEquiv w) (e.weightEquiv lam) - e.weightEquiv mu) : ℤ) =
      (kostantPartition P b (dotAction P b w lam - mu) : ℤ) := by
    rw [dotAction_weylGroupEquiv, ← map_sub, ← eval_one_kostantQPartition,
      ← eval_one_kostantQPartition, kostantQPartition_map_equiv]
  constructor
  · rintro ⟨w', hw', hw'eq⟩
    obtain rfl : w' = w := e.weylGroupEquiv.injective hw'eq
    omega
  · intro hw₂
    exact ⟨w, by omega, rfl⟩

/-- Transport of `kostantQMultiplicity` along an equivalence of root pairings. -/
theorem kostantQMultiplicity_map_equiv {ι₂ M₂ N₂ : Type*}
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂]
    {P₂ : RootPairing ι₂ R M₂ N₂} [Finite ι₂] [P₂.IsCrystallographic] [P₂.IsReduced]
    [Fintype P.weylGroup] [Fintype P₂.weylGroup] (e : P.Equiv P₂) (lam mu : M) :
    kostantQMultiplicity P₂ (b.map e) (e.weightEquiv lam) (e.weightEquiv mu) =
      kostantQMultiplicity P b lam mu := by
  rw [kostantQMultiplicity_def, kostantQMultiplicity_def]
  symm
  refine Fintype.sum_equiv e.weylGroupEquiv.toEquiv _ _ fun w ↦ ?_
  change (weylSign P b w : ℤ) • kostantQPartition P b (dotAction P b w lam - mu) =
    (weylSign P₂ (b.map e) (e.weylGroupEquiv w) : ℤ) •
      kostantQPartition P₂ (b.map e)
        (dotAction P₂ (b.map e) (e.weylGroupEquiv w) (e.weightEquiv lam) - e.weightEquiv mu)
  rw [weylSign_weylGroupEquiv, dotAction_weylGroupEquiv, ← map_sub, kostantQPartition_map_equiv]

end AlternationAndMultiplicity

section MultBaseChange

variable {ι κ R : Type*} [Fintype κ] [CommRing R] [CharZero R] [IsDomain R] [Invertible (2 : R)]
  (K : Type*) [CommRing K] [IsDomain K] [CharZero K] [Algebra R K] [FaithfulSMul R K]
  [Invertible (2 : K)]
  (P : RootPairing ι R (κ → R) (κ → R)) [Finite ι] [P.IsCrystallographic] [P.IsReduced]
  (hP : ∀ x y, P.toLinearMap x y = x ⬝ᵥ y) (b : P.Base)

local instance instIsReducedRootPairingBaseChange :
    (rootPairingBaseChange K P hP).IsReduced :=
  isReduced_rootPairingBaseChange K P hP

omit [IsDomain R] [P.IsCrystallographic] [P.IsReduced] in
private theorem weylVector_rootPairingBaseChange :
    weylVector (rootPairingBaseChange K P hP) (rootPairingBaseChangeBase K P hP b) =
      Pi.algebraMap κ R K (weylVector P b) := by
  rw [weylVector_def, weylVector_def, twoWeylVector_def, twoWeylVector_def,
    posRootsFinset_rootPairingBaseChange, map_smul, map_sum]
  simp_rw [root_rootPairingBaseChange]
  have h2 : (⅟(2 : K)) = algebraMap R K (⅟(2 : R)) := by
    rw [← mul_one (⅟(2 : K)), ← map_one (algebraMap R K), ← mul_invOf_self (2 : R),
      map_mul, map_ofNat, ← mul_assoc, invOf_mul_self, one_mul]
  ext k
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Algebra.smul_def]
  exact congrArg (fun c ↦ c * ∑ x ∈ posRootsFinset P b, (Pi.algebraMap κ R K (P.root x)) k) h2

omit [IsDomain R] [P.IsCrystallographic] [P.IsReduced] in
private theorem dotAction_weylGroupBaseChangeEquiv (w : P.weylGroup) (x : κ → R) :
    dotAction (rootPairingBaseChange K P hP) (rootPairingBaseChangeBase K P hP b)
        (weylGroupBaseChangeEquiv K P hP w) (Pi.algebraMap κ R K x) =
      Pi.algebraMap κ R K (dotAction P b w x) := by
  rw [dotAction_def, dotAction_def, weylVector_rootPairingBaseChange, ← map_add,
    weylGroupBaseChangeEquiv_smul, ← map_sub]

omit [Invertible (2 : R)] [Invertible (2 : K)] in
private theorem weylSign_weylGroupBaseChangeEquiv (w : P.weylGroup) :
    weylSign (rootPairingBaseChange K P hP) (rootPairingBaseChangeBase K P hP b)
        (weylGroupBaseChangeEquiv K P hP w) =
      weylSign P b w := by
  have hhom : (weylSign (rootPairingBaseChange K P hP) (rootPairingBaseChangeBase K P hP b)).comp
      (weylGroupBaseChangeEquiv K P hP).toMonoidHom = weylSign P b := by
    refine eq_weylSign_of_forall_ofIdx P b fun i ↦ ?_
    simp [MonoidHom.comp_apply, weylGroupBaseChangeEquiv_ofIdx, weylSign_ofIdx]
  exact DFunLike.congr_fun hhom w

omit [IsDomain R] [P.IsCrystallographic] [P.IsReduced] in
/-- Transport of `weylAlternationSet` along entrywise scalar base change. -/
theorem weylAlternationSet_rootPairingBaseChange
    [Fintype P.weylGroup] [Fintype (rootPairingBaseChange K P hP).weylGroup] (lam mu : κ → R) :
    (weylAlternationSet P b lam mu).map (weylGroupBaseChangeEquiv K P hP).toEquiv.toEmbedding =
      weylAlternationSet (rootPairingBaseChange K P hP) (rootPairingBaseChangeBase K P hP b)
        (Pi.algebraMap κ R K lam) (Pi.algebraMap κ R K mu) := by
  ext w₂
  obtain ⟨w, rfl⟩ := (weylGroupBaseChangeEquiv K P hP).surjective w₂
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, mem_weylAlternationSet]
  have hk : (kostantPartition (rootPairingBaseChange K P hP)
      (rootPairingBaseChangeBase K P hP b)
      (dotAction (rootPairingBaseChange K P hP) (rootPairingBaseChangeBase K P hP b)
        (weylGroupBaseChangeEquiv K P hP w) (Pi.algebraMap κ R K lam) -
        Pi.algebraMap κ R K mu) : ℤ) =
      (kostantPartition P b (dotAction P b w lam - mu) : ℤ) := by
    rw [dotAction_weylGroupBaseChangeEquiv, ← map_sub, ← eval_one_kostantQPartition,
      ← eval_one_kostantQPartition, kostantQPartition_rootPairingBaseChange]
  constructor
  · rintro ⟨w', hw', hw'eq⟩
    obtain rfl : w' = w := (weylGroupBaseChangeEquiv K P hP).injective hw'eq
    omega
  · intro hw₂
    exact ⟨w, by omega, rfl⟩

/-- Transport of `kostantQMultiplicity` along entrywise scalar base change. -/
theorem kostantQMultiplicity_rootPairingBaseChange
    [Fintype P.weylGroup] [Fintype (rootPairingBaseChange K P hP).weylGroup] (lam mu : κ → R) :
    kostantQMultiplicity (rootPairingBaseChange K P hP) (rootPairingBaseChangeBase K P hP b)
        (Pi.algebraMap κ R K lam) (Pi.algebraMap κ R K mu) =
      kostantQMultiplicity P b lam mu := by
  rw [kostantQMultiplicity_def, kostantQMultiplicity_def]
  symm
  refine Fintype.sum_equiv (weylGroupBaseChangeEquiv K P hP).toEquiv _ _ fun w ↦ ?_
  change (weylSign P b w : ℤ) • kostantQPartition P b (dotAction P b w lam - mu) =
    (weylSign (rootPairingBaseChange K P hP) (rootPairingBaseChangeBase K P hP b)
      (weylGroupBaseChangeEquiv K P hP w) : ℤ) •
      kostantQPartition (rootPairingBaseChange K P hP) (rootPairingBaseChangeBase K P hP b)
        (dotAction (rootPairingBaseChange K P hP) (rootPairingBaseChangeBase K P hP b)
          (weylGroupBaseChangeEquiv K P hP w) (Pi.algebraMap κ R K lam) -
          Pi.algebraMap κ R K mu)
  rw [weylSign_weylGroupBaseChangeEquiv, dotAction_weylGroupBaseChangeEquiv, ← map_sub,
    kostantQPartition_rootPairingBaseChange]

end MultBaseChange

end RootPairing
