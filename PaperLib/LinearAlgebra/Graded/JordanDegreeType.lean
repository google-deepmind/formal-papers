module

public import Mathlib.Algebra.DirectSum.Decomposition
public import TauCeti.LinearAlgebra.End.JordanChain.Partition
public import TauCeti.LinearAlgebra.Graded.LinearMap

import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Algebra.DirectSum.Component
import TauCeti.Algebra.DirectSum.Internal

/-!
# Pre-Jordan Chain Bases and Jordan Degree Type of Graded Nilpotent Endomorphisms

Extends `TauCeti.LinearAlgebra.End.JordanChain` to pre-Jordan chain bases and homogeneous nilpotent
endomorphisms on internally graded modules and vector spaces:
1. `Module.End.PreJordanChainBasis`: chain bases `(f ^ j) (head i)` (`j < len i`) with tail closure
   `(f ^ len i) (head i) ∈ span { (f ^ j) (head r) | len i ≤ j }`, giving `range_pow` without
   `[Finite ι]`, `isNilpotent`, `partition`, and `jordanPartition_eq`.
2. Homogeneous chains (`pieceBasis`) and IMMM Lemma 2.2(iii) length- and degree-preserving upgrades
   (`PreJordanChainBasis.toJordanChainBasis`,
   `PreJordanChainBasis.IsHomogeneous.toJordanChainBasis`).
3. Existence of homogeneous Jordan-chain bases, `Module.End.jordanDegreeType`, IMMM Lemma 2.2(iv)
   multiplicity formulas, graded invariance, and concrete `[Nontrivial]` witnesses over `ℚ`.

## Main declarations

- `Module.End.PreJordanChainBasis`, `Module.End.PreJordanChainBasis.basis`,
  `Module.End.JordanChainBasis.toPreJordanChainBasis`, `Module.End.PreJordanChainBasis.range_pow`,
  `Module.End.PreJordanChainBasis.isNilpotent`, `Module.End.PreJordanChainBasis.partition`,
  `Module.End.PreJordanChainBasis.jordanPartition_eq`.
- `Module.End.PreJordanChainBasis.IsHomogeneous`, `Module.End.JordanChainBasis.IsHomogeneous`,
  `Module.End.PreJordanChainBasis.pieceBasis`, `Module.End.JordanChainBasis.pieceBasis`,
  `Module.End.PreJordanChainBasis.toJordanChainBasis`,
  `Module.End.PreJordanChainBasis.IsHomogeneous.toJordanChainBasis`.
- `Module.End.exists_homogeneous_jordanChainBasis`, `Module.End.jordanDegreeType`,
  `Module.End.JordanChainBasis.jordanDegreeType_eq`,
  `Module.End.PreJordanChainBasis.jordanDegreeType_eq`,
  `Module.End.map_fst_jordanDegreeType_eq_jordanPartition_parts`,
  `Module.End.finrank_piece_eq_sum_jordanDegreeType`,
  `Module.End.finrank_piece_nat_one_eq_card_jordanDegreeType`,
  `Module.End.jordanDegreeType_conj`, `Module.End.jordanDegreeType_eq_of_graded_equiv`,
  `Module.End.witnessGradingA`, `Module.End.witnessGradingB`, `Module.End.witnessEndA`,
  `Module.End.witnessEndB`, `Module.End.witnessPreJordan`.

## References

* Pedro Macias Marques, Rosa M. Miró-Roig, Josep Pérez, *Jordan type of full Perazzo algebras*,
  arXiv:2506.23904 (2025) (source licensed under CC0 1.0).
-/

public section

open Module Submodule Finset

namespace Module.End

variable {K V : Type*}

section PreJordanSemiring

variable [Semiring K] [AddCommMonoid V] [Module K V]

/-- A pre-Jordan chain basis of an endomorphism `f` indexed by `ι`: chain `i` has head `head i`
and positive length `len i`, the vectors `(f ^ j) (head i)` (`j < len i`) form a `K`-basis, and
`(f ^ len i) (head i)` lies in the span of chain vectors at depth at least `len i`. -/
@[ext]
structure PreJordanChainBasis (f : End K V) (ι : Type*) where
  /-- The length of each chain. -/
  len : ι → ℕ
  /-- The head of each chain. -/
  head : ι → V
  /-- Every chain has positive length. -/
  len_pos (i : ι) : 0 < len i
  /-- The end of each chain maps into the span of chain vectors at depth at least `len i`. -/
  pow_len_apply_head_mem (i : ι) : (f ^ len i) (head i) ∈ span K
    {v : V | ∃ (r : ι) (j : Fin (len r)), len i ≤ (j : ℕ) ∧ (f ^ (j : ℕ)) (head r) = v}
  /-- The chain vectors form a linearly independent family. -/
  linearIndependent : LinearIndependent K fun p : Σ i, Fin (len i) ↦ (f ^ (p.2 : ℕ)) (head p.1)
  /-- The chain vectors span `V`. -/
  span_eq_top : span K (Set.range fun p : Σ i, Fin (len i) ↦ (f ^ (p.2 : ℕ)) (head p.1)) = ⊤

namespace PreJordanChainBasis

variable {f : End K V} {ι : Type*}

/-- The `K`-basis `(f ^ j) (head i)` (`j < len i`) associated to a pre-Jordan chain basis. -/
@[expose] noncomputable def basis (c : f.PreJordanChainBasis ι) : Basis (Σ i, Fin (c.len i)) K V :=
  .mk c.linearIndependent c.span_eq_top.ge

@[simp, grind =] theorem basis_apply (c : f.PreJordanChainBasis ι) (p : Σ i, Fin (c.len i)) :
    c.basis p = (f ^ (p.2 : ℕ)) (c.head p.1) := Basis.mk_apply _ _ _

/-- The range of `f ^ k` for a pre-Jordan chain basis is spanned by the chain vectors at depth at
least `k`, without finiteness hypotheses on `ι`. -/
theorem range_pow (c : f.PreJordanChainBasis ι) (k : ℕ) :
    LinearMap.range (f ^ k) =
      span K (Set.range fun p : Σ i, Fin (c.len i - k) ↦ c.basis ⟨p.1, ⟨p.2 + k, by omega⟩⟩) := by
  have hle : ∀ m, LinearMap.range (f ^ m) ≤ span K (Set.range fun p : Σ i, Fin (c.len i - m) ↦
      c.basis ⟨p.1, ⟨p.2 + m, by omega⟩⟩) := fun m ↦ by
    induction m with
    | zero =>
      rw [pow_zero, Module.End.one_eq_id, LinearMap.range_id, ← c.span_eq_top, span_le]
      rintro _ ⟨⟨i, j⟩, rfl⟩; have := j.isLt; exact subset_span ⟨⟨i, ⟨j, by omega⟩⟩, by simp⟩
    | succ m ih =>
      rw [pow_succ', mul_eq_comp, LinearMap.range_comp]
      refine (Submodule.map_mono ih).trans ?_
      rw [map_span, span_le]; rintro _ ⟨_, ⟨⟨i, j⟩, rfl⟩, rfl⟩
      have hj := j.isLt; dsimp only; rw [c.basis_apply, ← mul_apply_eq_comp, ← pow_succ']
      by_cases hjm : (j : ℕ) + m + 1 < c.len i
      · refine subset_span ⟨⟨i, ⟨j, by omega⟩⟩, ?_⟩
        dsimp only; rw [c.basis_apply]; dsimp only; rw [Nat.add_assoc]
      · rw [show (j : ℕ) + m + 1 = c.len i by omega]
        refine (span_le.mpr ?_) (c.pow_len_apply_head_mem i)
        rintro v ⟨r, jr, hjr, rfl⟩; have := jr.isLt
        refine subset_span ⟨⟨r, ⟨(jr : ℕ) - (m + 1), by omega⟩⟩, ?_⟩
        dsimp only; rw [c.basis_apply]; dsimp only
        rw [show (jr : ℕ) - (m + 1) + (m + 1) = jr by omega]
  refine le_antisymm (hle k) (span_le.mpr ?_)
  rintro _ ⟨⟨i, j⟩, rfl⟩; simp only [c.basis_apply]
  rw [Fin.val_mk, add_comm, pow_add, mul_apply_eq_comp]; exact ⟨(f ^ (j : ℕ)) (c.head i), rfl⟩

/-- Any endomorphism admitting a finite pre-Jordan chain basis is nilpotent. -/
theorem isNilpotent [Finite ι] (c : f.PreJordanChainBasis ι) : IsNilpotent f := by
  cases nonempty_fintype ι; refine ⟨∑ i, c.len i, ?_⟩
  rw [← LinearMap.range_eq_bot, c.range_pow]
  have : IsEmpty (Σ i, Fin (c.len i - ∑ r, c.len r)) := ⟨fun ⟨i, j⟩ ↦ by
    have := Finset.single_le_sum (fun r _ ↦ Nat.zero_le (c.len r)) (Finset.mem_univ i)
    have := j.isLt; omega⟩
  rw [Set.range_eq_empty, span_empty]

section StrongRank

variable [StrongRankCondition K] [Fintype ι]

/-- The rank of `V` is the sum of the chain lengths of any finite pre-Jordan chain basis. -/
theorem finrank_eq_sum_len (c : f.PreJordanChainBasis ι) : finrank K V = ∑ i, c.len i := by
  simp [finrank_eq_card_basis c.basis]

/-- The rank of `f ^ k` for a finite pre-Jordan chain basis is `∑ i, (len i - k)`. -/
theorem finrank_range_pow (c : f.PreJordanChainBasis ι) (k : ℕ) :
    finrank K (LinearMap.range (f ^ k)) = ∑ i, (c.len i - k) := by
  have hinj : Function.Injective fun p : Σ i, Fin (c.len i - k) ↦
      (⟨p.1, ⟨p.2 + k, by omega⟩⟩ : Σ i, Fin (c.len i)) := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h; obtain rfl : i = i' := congrArg Sigma.fst h
    have hj := congrArg (fun x : Σ i, Fin (c.len i) ↦ (x.2 : ℕ)) h
    dsimp only at hj; cases Fin.ext (by omega : (j : ℕ) = j'); rfl
  rw [c.range_pow]
  exact (finrank_span_eq_card (c.basis.linearIndependent.comp _ hinj)).trans (by simp)

/-- The `Nat.Partition` of `finrank K V` formed by the chain lengths of a pre-Jordan chain basis. -/
@[expose] noncomputable def partition (c : f.PreJordanChainBasis ι) :
    Nat.Partition (finrank K V) where
  parts := Finset.univ.val.map c.len
  parts_pos hk := by obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hk; exact c.len_pos i
  parts_sum := c.finrank_eq_sum_len.symm

@[simp] theorem partition_parts (c : f.PreJordanChainBasis ι) :
    c.partition.parts = Finset.univ.val.map c.len := rfl

/-- The multiplicity of `k` in `c.partition` equals the number of chains of length `k`. -/
theorem count_partition_parts (c : f.PreJordanChainBasis ι) (k : ℕ) :
    c.partition.parts.count k = #{i | c.len i = k} := by
  simp [partition_parts, Multiset.count_map, ← Finset.filter_val, eq_comm]

end StrongRank

end PreJordanChainBasis

/-- View a `JordanChainBasis` as a `PreJordanChainBasis` with the same lengths and heads. -/
@[expose] def JordanChainBasis.toPreJordanChainBasis {f : End K V} {ι : Type*}
    (c : f.JordanChainBasis ι) : f.PreJordanChainBasis ι where
  len := c.len; head := c.head; len_pos := c.len_pos
  pow_len_apply_head_mem i := by rw [c.pow_len_apply_head i]; exact zero_mem _
  linearIndependent := c.linearIndependent; span_eq_top := c.span_eq_top

@[simp] theorem JordanChainBasis.toPreJordanChainBasis_len {f : End K V} {ι : Type*}
    (c : f.JordanChainBasis ι) : c.toPreJordanChainBasis.len = c.len := rfl

@[simp] theorem JordanChainBasis.toPreJordanChainBasis_head {f : End K V} {ι : Type*}
    (c : f.JordanChainBasis ι) : c.toPreJordanChainBasis.head = c.head := rfl

end PreJordanSemiring

section PreJordanDivisionRingAndField

/-- The dimension of `ker (f ^ k)` for a finite pre-Jordan chain basis is `∑ i, min k (len i)`. -/
theorem PreJordanChainBasis.finrank_ker_pow [DivisionRing K] [AddCommGroup V] [Module K V]
    {f : End K V} {ι : Type*} [Fintype ι] (c : f.PreJordanChainBasis ι) (k : ℕ) :
    finrank K (LinearMap.ker (f ^ k)) = ∑ i, min k (c.len i) := by
  have : FiniteDimensional K V := .of_basis c.basis
  have h := (f ^ k).finrank_range_add_finrank_ker
  rw [c.finrank_range_pow, c.finrank_eq_sum_len] at h
  have h' : ∑ i, c.len i = ∑ i, (c.len i - k) + ∑ i, min k (c.len i) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by omega
  omega

/-- The multiplicity of `k + 1` in `c.partition` equals the drop in successive kernel-dimension
increases. -/
theorem PreJordanChainBasis.count_partition_parts_succ [DivisionRing K] [AddCommGroup V]
    [Module K V] {f : End K V} {ι : Type*} [Fintype ι] (c : f.PreJordanChainBasis ι) (k : ℕ) :
    c.partition.parts.count (k + 1) =
      (finrank K (LinearMap.ker (f ^ (k + 1))) - finrank K (LinearMap.ker (f ^ k))) -
        (finrank K (LinearMap.ker (f ^ (k + 2))) - finrank K (LinearMap.ker (f ^ (k + 1)))) := by
  have hinc : ∀ m, finrank K (LinearMap.ker (f ^ (m + 1))) - finrank K (LinearMap.ker (f ^ m)) =
      #{i | m < c.len i} := fun m ↦ by
    rw [c.finrank_ker_pow, c.finrank_ker_pow]
    have hsum : ∑ i, min (m + 1) (c.len i) = ∑ i, min m (c.len i) + #{i | m < c.len i} := by
      rw [Finset.card_filter, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> omega
    omega
  rw [c.count_partition_parts, hinc k, hinc (k + 1)]
  have hsplit : #{i | k < c.len i} = #{i | c.len i = k + 1} + #{i | k + 1 < c.len i} := by
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> omega
  omega

/-- Every finite pre-Jordan chain basis realizes the canonical Jordan partition of `f`. -/
theorem PreJordanChainBasis.jordanPartition_eq [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {f : End K V} {ι : Type*} [Fintype ι]
    (c : f.PreJordanChainBasis ι) (hf : IsNilpotent f) : f.jordanPartition hf = c.partition := by
  apply Nat.Partition.ext; apply Nat.Partition.parts_eq_iff_count_succ.mpr; intro k
  rw [count_jordanPartition_parts_succ, c.count_partition_parts_succ]

end PreJordanDivisionRingAndField

section HomogeneousChains

variable [Semiring K] [AddCommMonoid V] [Module K V] {f : End K V} {ι γ : Type*}

/-- A pre-Jordan chain basis is homogeneous for `(𝒜, deg)` if `c.head i ∈ 𝒜 (deg i)`. -/
@[expose] def PreJordanChainBasis.IsHomogeneous (c : f.PreJordanChainBasis ι)
    (𝒜 : γ → Submodule K V) (deg : ι → γ) : Prop := ∀ i, c.head i ∈ 𝒜 (deg i)

/-- Definitional characterization of `PreJordanChainBasis.IsHomogeneous`. -/
theorem PreJordanChainBasis.isHomogeneous_def {c : f.PreJordanChainBasis ι}
    {𝒜 : γ → Submodule K V} {deg : ι → γ} :
    c.IsHomogeneous 𝒜 deg ↔ ∀ i, c.head i ∈ 𝒜 (deg i) := Iff.rfl

@[simp, grind =] theorem PreJordanChainBasis.isHomogeneous_iff {c : f.PreJordanChainBasis ι}
    {𝒜 : γ → Submodule K V} {deg : ι → γ} :
    c.IsHomogeneous 𝒜 deg ↔ ∀ i, c.head i ∈ 𝒜 (deg i) := Iff.rfl

/-- A Jordan-chain basis is homogeneous for `(𝒜, deg)` if `c.head i ∈ 𝒜 (deg i)`. -/
@[expose] def JordanChainBasis.IsHomogeneous (c : f.JordanChainBasis ι)
    (𝒜 : γ → Submodule K V) (deg : ι → γ) : Prop := ∀ i, c.head i ∈ 𝒜 (deg i)

/-- Definitional characterization of `JordanChainBasis.IsHomogeneous`. -/
theorem JordanChainBasis.isHomogeneous_def {c : f.JordanChainBasis ι}
    {𝒜 : γ → Submodule K V} {deg : ι → γ} :
    c.IsHomogeneous 𝒜 deg ↔ ∀ i, c.head i ∈ 𝒜 (deg i) := Iff.rfl

@[simp, grind =] theorem JordanChainBasis.isHomogeneous_iff {c : f.JordanChainBasis ι}
    {𝒜 : γ → Submodule K V} {deg : ι → γ} :
    c.IsHomogeneous 𝒜 deg ↔ ∀ i, c.head i ∈ 𝒜 (deg i) := Iff.rfl

/-- `toPreJordanChainBasis` preserves `IsHomogeneous`. -/
theorem JordanChainBasis.isHomogeneous_toPreJordanChainBasis_iff
    {c : f.JordanChainBasis ι} {𝒜 : γ → Submodule K V} {deg : ι → γ} :
    c.toPreJordanChainBasis.IsHomogeneous 𝒜 deg ↔ c.IsHomogeneous 𝒜 deg := Iff.rfl

section AddMonoidDegree

variable [AddMonoid γ] {𝒜 : γ → Submodule K V} {deg : ι → γ} {d : γ}

/-- Every vector along a chain of a homogeneous pre-Jordan chain basis has degree
`deg i + k • d`. -/
theorem PreJordanChainBasis.pow_apply_head_mem {c : f.PreJordanChainBasis ι}
    (hf : LinearMap.IsHomogeneous f 𝒜 𝒜 d) (hc : c.IsHomogeneous 𝒜 deg)
    (i : ι) (k : ℕ) : (f ^ k) (c.head i) ∈ 𝒜 (deg i + k • d) :=
  (hf.pow k).map_mem (hc i)

/-- Every vector along a chain of a homogeneous Jordan-chain basis has degree `deg i + k • d`. -/
theorem JordanChainBasis.pow_apply_head_mem {c : f.JordanChainBasis ι}
    (hf : LinearMap.IsHomogeneous f 𝒜 𝒜 d) (hc : c.IsHomogeneous 𝒜 deg)
    (i : ι) (k : ℕ) : (f ^ k) (c.head i) ∈ 𝒜 (deg i + k • d) :=
  c.toPreJordanChainBasis.pow_apply_head_mem hf hc i k

section Decomposition

variable [DecidableEq γ] [DirectSum.Decomposition 𝒜]

private theorem fiber_span_eq_piece (c : f.PreJordanChainBasis ι)
    (hf : LinearMap.IsHomogeneous f 𝒜 𝒜 d) (hc : c.IsHomogeneous 𝒜 deg) (g : γ) :
    span K (c.basis '' {p : Σ i, Fin (c.len i) | deg p.1 + (p.2 : ℕ) • d = g}) = 𝒜 g := by
  classical
  let w : (Σ i, Fin (c.len i)) → γ := fun p ↦ deg p.1 + (p.2 : ℕ) • d
  let ℬ : γ → Submodule K V := fun h ↦ span K (c.basis '' {p | w p = h})
  have hℬle : ∀ h, ℬ h ≤ 𝒜 h := fun h ↦ span_le.mpr (by
    rintro _ ⟨p, hp, rfl⟩
    rw [← show w p = h from hp, c.basis_apply]; exact c.pow_apply_head_mem hf hc p.1 p.2)
  let _ : DirectSum.Decomposition ℬ := (c.basis.isInternal_span_image_fiber w).chooseDecomposition
  refine le_antisymm (hℬle g) fun x hx ↦ ?_
  have hdecomp : DirectSum.decomposeLinearEquiv 𝒜 x g = ∑ h ∈ (DirectSum.decompose ℬ x).support,
      DirectSum.decomposeLinearEquiv 𝒜 (DirectSum.decompose ℬ x h : V) g := by
    conv_lhs => rw [← DirectSum.sum_support_decompose ℬ x, map_sum]
    simp only [DirectSum.sum_apply]
  have hcoe := congrArg Subtype.val hdecomp
  simp only [DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem_same 𝒜 hx,
    Submodule.coe_sum] at hcoe
  have hsum' : (∑ h ∈ (DirectSum.decompose ℬ x).support,
        (DirectSum.decompose 𝒜 (DirectSum.decompose ℬ x h : V) g : V)) =
      ∑ h ∈ (DirectSum.decompose ℬ x).support,
        if h = g then (DirectSum.decompose ℬ x h : V) else 0 :=
    Finset.sum_congr rfl fun h _ ↦ by
      by_cases hhg : h = g
      · subst hhg; simp [DirectSum.decompose_of_mem_same 𝒜 (hℬle h
          (DirectSum.decompose ℬ x h).property)]
      · simp only [hhg, ↓reduceIte]
        exact DirectSum.decompose_of_mem_ne 𝒜 (hℬle h (DirectSum.decompose ℬ x h).property) hhg
  rw [hcoe, hsum', Finset.sum_ite_eq']
  split_ifs; exacts [(DirectSum.decompose ℬ x g).property, zero_mem _]

/-- For a homogeneous pre-Jordan chain basis, the beads of total degree `g` form a `K`-basis of
`𝒜 g`. -/
noncomputable def PreJordanChainBasis.pieceBasis (c : f.PreJordanChainBasis ι)
    (hf : LinearMap.IsHomogeneous f 𝒜 𝒜 d) (hc : c.IsHomogeneous 𝒜 deg) (g : γ) :
    Basis {p : Σ i, Fin (c.len i) // deg p.1 + (p.2 : ℕ) • d = g} K (𝒜 g) :=
  let v : {p : Σ i, Fin (c.len i) // deg p.1 + (p.2 : ℕ) • d = g} → 𝒜 g := fun p ↦
    ⟨c.basis p.val, by
      rw [c.basis_apply]; convert c.pow_apply_head_mem hf hc p.val.1 p.val.2; exact p.property.symm⟩
  have hli : LinearIndependent K v :=
    (c.basis.linearIndependent.comp Subtype.val Subtype.coe_injective).of_comp (𝒜 g).subtype
  have hspan : ⊤ ≤ span K (Set.range v) := fun x _ ↦ by
    have hx : (x : V) ∈ span K (c.basis '' {p | deg p.1 + (p.2 : ℕ) • d = g}) := by
      rw [fiber_span_eq_piece c hf hc g]; exact x.property
    have hrange : (𝒜 g).subtype '' Set.range v = c.basis '' {p | deg p.1 + (p.2 : ℕ) • d = g} := by
      ext y; exact ⟨by rintro ⟨_, ⟨⟨p, hp⟩, rfl⟩, rfl⟩; exact ⟨p, hp, rfl⟩,
        by rintro ⟨p, hp, rfl⟩; exact ⟨v ⟨p, hp⟩, ⟨⟨p, hp⟩, rfl⟩, rfl⟩⟩
    rw [← hrange, ← Submodule.map_span] at hx
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hx; exact Subtype.ext hyx ▸ hy
  .mk hli hspan

@[simp] theorem PreJordanChainBasis.pieceBasis_apply (c : f.PreJordanChainBasis ι)
    (hf : LinearMap.IsHomogeneous f 𝒜 𝒜 d) (hc : c.IsHomogeneous 𝒜 deg) (g : γ)
    (p : {p : Σ i, Fin (c.len i) // deg p.1 + (p.2 : ℕ) • d = g}) :
    (c.pieceBasis hf hc g p : V) = c.basis p.val := by simp only [pieceBasis, Basis.mk_apply]

/-- For a homogeneous Jordan-chain basis, the beads of total degree `g` form a `K`-basis of
`𝒜 g`. -/
@[expose] noncomputable def JordanChainBasis.pieceBasis (c : f.JordanChainBasis ι)
    (hf : LinearMap.IsHomogeneous f 𝒜 𝒜 d) (hc : c.IsHomogeneous 𝒜 deg) (g : γ) :
    Basis {p : Σ i, Fin (c.len i) // deg p.1 + (p.2 : ℕ) • d = g} K (𝒜 g) :=
  c.toPreJordanChainBasis.pieceBasis hf hc g

@[simp] theorem JordanChainBasis.pieceBasis_apply (c : f.JordanChainBasis ι)
    (hf : LinearMap.IsHomogeneous f 𝒜 𝒜 d) (hc : c.IsHomogeneous 𝒜 deg) (g : γ)
    (p : {p : Σ i, Fin (c.len i) // deg p.1 + (p.2 : ℕ) • d = g}) :
    (c.pieceBasis hf hc g p : V) = c.basis p.val := by
  dsimp only [JordanChainBasis.pieceBasis]
  refine (PreJordanChainBasis.pieceBasis_apply c.toPreJordanChainBasis hf hc g p).trans ?_
  rw [PreJordanChainBasis.basis_apply, JordanChainBasis.toPreJordanChainBasis_head, c.basis_apply]

/-- Dimension of `𝒜 g` in terms of the beads of a homogeneous pre-Jordan chain basis. -/
theorem PreJordanChainBasis.finrank_piece [StrongRankCondition K] [Fintype ι]
    (c : f.PreJordanChainBasis ι) (hf : LinearMap.IsHomogeneous f 𝒜 𝒜 d)
    (hc : c.IsHomogeneous 𝒜 deg) (g : γ) :
    finrank K (𝒜 g) = #{p : Σ i, Fin (c.len i) | deg p.1 + (p.2 : ℕ) • d = g} := by
  rw [finrank_eq_card_basis (c.pieceBasis hf hc g), Fintype.card_subtype]

/-- Dimension of `𝒜 g` in terms of the beads of a homogeneous Jordan-chain basis. -/
theorem JordanChainBasis.finrank_piece [StrongRankCondition K] [Fintype ι]
    (c : f.JordanChainBasis ι) (hf : LinearMap.IsHomogeneous f 𝒜 𝒜 d)
    (hc : c.IsHomogeneous 𝒜 deg) (g : γ) :
    finrank K (𝒜 g) = #{p : Σ i, Fin (c.len i) | deg p.1 + (p.2 : ℕ) • d = g} :=
  c.toPreJordanChainBasis.finrank_piece hf hc g

end Decomposition

end AddMonoidDegree

section NatOne

variable [StrongRankCondition K] [Fintype ι] {𝒜 : ℕ → Submodule K V}
  [DirectSum.Decomposition 𝒜] {deg : ι → ℕ}

/-- For a degree-`1` homogeneous pre-Jordan chain basis on an `ℕ`-graded module, `finrank K (𝒜 g)`
counts the chains passing through degree `g`. -/
theorem PreJordanChainBasis.finrank_piece_nat_one (c : f.PreJordanChainBasis ι)
    (hf : LinearMap.IsHomogeneous f 𝒜 𝒜 1) (hc : c.IsHomogeneous 𝒜 deg) (g : ℕ) :
    finrank K (𝒜 g) = #{i : ι | deg i ≤ g ∧ g < deg i + c.len i} := by
  rw [c.finrank_piece hf hc g, ← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr
    { toFun := fun ⟨⟨i, j⟩, hj⟩ ↦ ⟨i, by
        have := j.isLt; have hj' : deg i + (j : ℕ) = g := (by simpa using hj); omega⟩
      invFun := fun ⟨i, hi1, hi2⟩ ↦ ⟨⟨i, ⟨g - deg i, by omega⟩⟩, by
        simp only [smul_eq_mul, mul_one]; omega⟩
      left_inv := fun ⟨⟨i, j⟩, hj⟩ ↦ by
        have := j.isLt; have hj' : deg i + (j : ℕ) = g := (by simpa using hj)
        exact Subtype.ext (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega))))
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- For a degree-`1` homogeneous Jordan-chain basis on an `ℕ`-graded module, `finrank K (𝒜 g)`
counts the chains passing through degree `g`. -/
theorem JordanChainBasis.finrank_piece_nat_one (c : f.JordanChainBasis ι)
    (hf : LinearMap.IsHomogeneous f 𝒜 𝒜 1) (hc : c.IsHomogeneous 𝒜 deg) (g : ℕ) :
    finrank K (𝒜 g) = #{i : ι | deg i ≤ g ∧ g < deg i + c.len i} :=
  c.toPreJordanChainBasis.finrank_piece_nat_one hf hc g

end NatOne

end HomogeneousChains

section Upgrade

variable [Ring K] [AddCommGroup V] [Module K V] {f : End K V} {ι : Type*}

private abbrev strictTailSet (f : End K V) (len : ι → ℕ) (h : ι → V) (L : ℕ) : Set V :=
  {v : V | ∃ (s : ι) (t : ℕ), L < len s ∧ t + L < len s ∧ (f ^ t) (h s) = v}

private abbrev tailGeSet (f : End K V) (len : ι → ℕ) (h : ι → V) (L : ℕ) : Set V :=
  {v : V | ∃ (s : ι) (j : ℕ), L < len s ∧ L ≤ j ∧ j < len s ∧ (f ^ j) (h s) = v}

private theorem triangular_linearIndependent_and_span [Finite ι] (c : f.PreJordanChainBasis ι)
    (h : ι → V) (htri : ∀ r, h r - c.head r ∈ span K (strictTailSet f c.len c.head (c.len r))) :
    LinearIndependent K (fun p : Σ i, Fin (c.len i) ↦ (f ^ (p.2 : ℕ)) (h p.1)) ∧
      span K (Set.range fun p : Σ i, Fin (c.len i) ↦ (f ^ (p.2 : ℕ)) (h p.1)) = ⊤ := by
  classical
  cases nonempty_fintype ι
  let B0 : (Σ i, Fin (c.len i)) → V := fun p ↦ c.basis p
  let B1 : (Σ i, Fin (c.len i)) → V := fun p ↦ (f ^ (p.2 : ℕ)) (h p.1)
  have herr : ∀ r (j : Fin (c.len r)), B1 ⟨r, j⟩ - B0 ⟨r, j⟩ ∈
      span K {v | ∃ p : Σ i, Fin (c.len i), c.len r < c.len p.1 ∧ B0 p = v} := fun r j ↦ by
    rw [show B1 ⟨r, j⟩ - B0 ⟨r, j⟩ = (f ^ (j : ℕ)) (h r - c.head r) from by
      simp only [B1, B0, PreJordanChainBasis.basis_apply, map_sub]]
    refine (Submodule.map_span (f ^ (j : ℕ)) _ ▸ span_le.mpr ?_) (Submodule.mem_map_of_mem (htri r))
    rintro _ ⟨_, ⟨s, t, hrs, htrs, rfl⟩, rfl⟩; rw [← mul_apply_eq_comp, ← pow_add]
    exact subset_span ⟨⟨s, ⟨(j : ℕ) + t, by omega⟩⟩, hrs, by simp [B0]⟩
  have hcoord : ∀ r (j : Fin (c.len r)) (p₀ : Σ i, Fin (c.len i)), c.len p₀.1 ≤ c.len r →
      c.basis.repr (B1 ⟨r, j⟩) p₀ = if ⟨r, j⟩ = p₀ then 1 else 0 := fun r j p₀ hle ↦ by
    rw [show B1 ⟨r, j⟩ = B0 ⟨r, j⟩ + (B1 ⟨r, j⟩ - B0 ⟨r, j⟩) from (add_sub_cancel _ _).symm,
      map_add]
    have hzero : c.basis.repr (B1 ⟨r, j⟩ - B0 ⟨r, j⟩) p₀ = 0 := by
      refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2])
        (fun _ _ _ h1 ↦ by simp [h1]) (herr r j)
      rintro _ ⟨p, hp, rfl⟩; have hne : p ≠ p₀ := fun heq ↦ by rw [heq] at hp; omega
      change c.basis.repr (c.basis p) p₀ = 0
      rw [c.basis.repr_self, Finsupp.single_eq_of_ne hne.symm]
    rw [add_apply, hzero, add_zero]
    simp only [B0, Basis.repr_self, Finsupp.single_apply, eq_comm]
  constructor
  · rw [Fintype.linearIndependent_iff]; intro a ha; by_contra! hne; obtain ⟨p₀, hp₀⟩ := hne
    let S := (Finset.univ : Finset (Σ i, Fin (c.len i))).filter fun p ↦ a p ≠ 0
    obtain ⟨q, hqS, hqmin⟩ := S.exists_min_image (fun p ↦ c.len p.1)
      ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀⟩⟩
    have haq : a q ≠ 0 := (Finset.mem_filter.mp hqS).2
    have hsum := congrArg (fun v ↦ c.basis.repr v q) ha
    rw [map_sum, map_zero, FunLike.coe_zero, Pi.zero_apply, sum_apply] at hsum
    have hterm : ∀ p ∈ Finset.univ, c.basis.repr (a p • B1 p) q = if p = q then a q else 0 := by
      intro p _; by_cases hp : a p = 0
      · simp only [hp, zero_smul, map_zero, zero_apply]
        split_ifs with hpq <;> [exact absurd (hpq ▸ hp) haq; rfl]
      · have hle := hqmin p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
        rw [map_smul, smul_apply, smul_eq_mul, hcoord p.1 p.2 q hle]
        split_ifs with hpq <;> [subst hpq; skip] <;> simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hsum
    simp only [Finset.mem_univ, ↓reduceIte] at hsum; exact haq hsum
  · have hB0 : ∀ n (r : ι) (j : Fin (c.len r)),
        Finset.univ.sup c.len - c.len r = n → B0 ⟨r, j⟩ ∈ span K (Set.range B1) := fun n ↦ by
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        rintro r j rfl
        have hdiff : B1 ⟨r, j⟩ - B0 ⟨r, j⟩ ∈ span K (Set.range B1) := by
          refine (span_le.mpr ?_) (herr r j)
          rintro _ ⟨⟨s, t⟩, hrs, rfl⟩
          exact ih _ (by
            dsimp only at hrs; have := Finset.le_sup (f := c.len) (Finset.mem_univ s); omega)
            s t rfl
        rw [show B0 ⟨r, j⟩ = B1 ⟨r, j⟩ - (B1 ⟨r, j⟩ - B0 ⟨r, j⟩) from (sub_sub_cancel _ _).symm]
        exact sub_mem (subset_span ⟨⟨r, j⟩, rfl⟩) hdiff
    rw [eq_top_iff, ← c.span_eq_top, span_le]; rintro _ ⟨⟨r, j⟩, rfl⟩; dsimp only
    rw [← c.basis_apply ⟨r, j⟩]; exact hB0 _ r j rfl

private theorem span_tail_orig_le_new [Finite ι] (c : f.PreJordanChainBasis ι) (h : ι → V) (L : ℕ)
    (htri : ∀ r, h r - c.head r ∈ span K (strictTailSet f c.len c.head (c.len r))) :
    span K (tailGeSet f c.len c.head L) ≤ span K (tailGeSet f c.len h L) := by
  classical
  cases nonempty_fintype ι
  let Unew := span K (tailGeSet f c.len h L)
  have hmem : ∀ n (s : ι) (j : ℕ), Finset.univ.sup c.len - c.len s = n →
      L < c.len s → L ≤ j → j < c.len s → (f ^ j) (c.head s) ∈ Unew := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rintro s j rfl hs hj1 hj2
      have h1 : (f ^ j) (h s) ∈ Unew := subset_span ⟨s, j, hs, hj1, hj2, rfl⟩
      have h2 : (f ^ j) (h s - c.head s) ∈ Unew := by
        refine (Submodule.map_span (f ^ j) _ ▸ span_le.mpr ?_) (Submodule.mem_map_of_mem (htri s))
        rintro _ ⟨_, ⟨s', t, hss', ht, rfl⟩, rfl⟩; rw [← mul_apply_eq_comp, ← pow_add]
        exact ih _ (by have := Finset.le_sup (f := c.len) (Finset.mem_univ s'); omega)
          s' (j + t) rfl (by omega) (by omega) (by omega)
      simpa [map_sub] using sub_mem h1 h2
  rw [span_le]; rintro _ ⟨s, j, hs, hj1, hj2, rfl⟩
  exact hmem _ s j rfl hs hj1 hj2

private theorem exists_heads_step [Finite ι] (c : f.PreJordanChainBasis ι) (h : ι → V) (L : ℕ)
    (htri : ∀ r, h r - c.head r ∈ span K (strictTailSet f c.len c.head (c.len r)))
    (i : ι) (hi : c.len i = L) :
    ∃ u : V, (f ^ L) u = (f ^ L) (c.head i) ∧ u ∈ span K (strictTailSet f c.len h L) := by
  have hmem0 : (f ^ L) (c.head i) ∈ span K (tailGeSet f c.len c.head L) :=
    (span_mono (by rintro _ ⟨s, js, hjs, hv⟩; exact ⟨s, js, by omega, hjs, js.isLt, hv⟩))
      (hi ▸ c.pow_len_apply_head_mem i)
  have hmem1 := span_tail_orig_le_new c h L htri hmem0
  have hrange : span K (tailGeSet f c.len h L) ≤ (span K (strictTailSet f c.len h L)).map (f ^ L) :=
    span_le.mpr fun _ ⟨s, j, hs, hj1, hj2, hv⟩ ↦ hv ▸ ⟨(f ^ (j - L)) (h s),
      subset_span ⟨s, j - L, hs, by omega, rfl⟩,
      by rw [← mul_apply_eq_comp, ← pow_add, Nat.add_sub_cancel' hj1]⟩
  obtain ⟨u, hu, huL⟩ := Submodule.mem_map.mp (hrange hmem1); exact ⟨u, huL, hu⟩

private theorem new_span_subset_orig (c : f.PreJordanChainBasis ι) (h : ι → V) (L : ℕ)
    (htri : ∀ r, h r - c.head r ∈ span K (strictTailSet f c.len c.head (c.len r))) :
    span K (strictTailSet f c.len h L) ≤ span K (strictTailSet f c.len c.head L) := by
  rw [span_le]; rintro _ ⟨s, t, hs, ht, rfl⟩
  have h1 : (f ^ t) (c.head s) ∈ span K (strictTailSet f c.len c.head L) :=
    subset_span ⟨s, t, hs, ht, rfl⟩
  have h2 : (f ^ t) (h s - c.head s) ∈ span K (strictTailSet f c.len c.head L) := by
    refine (Submodule.map_span (f ^ t) _ ▸ span_le.mpr ?_) (Submodule.mem_map_of_mem (htri s))
    rintro _ ⟨_, ⟨s', t', hss', ht', rfl⟩, rfl⟩; rw [← mul_apply_eq_comp, ← pow_add]
    exact subset_span ⟨s', t + t', by omega, by omega, rfl⟩
  simpa [map_sub] using add_mem h1 h2

private theorem exists_upgraded_heads_mem [Finite ι] (c : f.PreJordanChainBasis ι)
    (S : ι → Submodule K V) (hcS : ∀ i, c.head i ∈ S i)
    (hproj : ∀ (L : ℕ) (h : ι → V), (∀ r, h r ∈ S r) → ∀ i, c.len i = L →
      ∀ u₀ ∈ span K (strictTailSet f c.len h L), (f ^ L) u₀ = (f ^ L) (c.head i) →
      ∃ u ∈ S i, (f ^ L) u = (f ^ L) u₀ ∧ u ∈ span K (strictTailSet f c.len h L)) :
    ∃ h : ι → V, (∀ r, (f ^ c.len r) (h r) = 0) ∧ (∀ r, h r ∈ S r) ∧
      (∀ r, h r - c.head r ∈ span K (strictTailSet f c.len c.head (c.len r))) := by
  classical
  cases nonempty_fintype ι
  let M := Finset.univ.sup c.len
  suffices hstep : ∀ k : ℕ, ∃ h : ι → V,
      (∀ r, M + 1 - k ≤ c.len r → (f ^ c.len r) (h r) = 0) ∧ (∀ r, h r ∈ S r) ∧
      (∀ r, h r - c.head r ∈ span K (strictTailSet f c.len c.head (c.len r))) by
    obtain ⟨h, hpow, hS, htri⟩ := hstep (M + 1); exact ⟨h, fun r ↦ hpow r (by simp), hS, htri⟩
  intro k; induction k with
  | zero => refine ⟨c.head, fun r hr ↦ ?_, hcS, fun r ↦ by simp⟩
            have := Finset.le_sup (f := c.len) (Finset.mem_univ r); omega
  | succ k ih =>
    obtain ⟨h, hpow, hS, htri⟩ := ih; let L := M - k
    have hall : ∀ i : ι, ∃ u : V, (c.len i = L → (f ^ L) u = (f ^ L) (c.head i) ∧
        u ∈ S i ∧ u ∈ span K (strictTailSet f c.len h L)) := fun i ↦ by
      by_cases hi : c.len i = L
      · obtain ⟨u₀, hu₀L, hu₀⟩ := exists_heads_step c h L htri i hi
        obtain ⟨u, huS, huL, hu⟩ := hproj L h hS i hi u₀ hu₀ hu₀L
        exact ⟨u, fun _ ↦ ⟨huL.trans hu₀L, huS, hu⟩⟩
      · exact ⟨0, fun h' ↦ absurd h' hi⟩
    let h' : ι → V := fun i ↦ if c.len i = L then c.head i - (hall i).choose else h i
    refine ⟨h', fun r hr ↦ ?_, fun r ↦ ?_, fun r ↦ ?_⟩
    · dsimp only [h']; split_ifs with hrl
      · have h1 := ((hall r).choose_spec hrl).1; generalize (hall r).choose = ur at h1 ⊢
        rw [hrl, map_sub, h1, sub_self]
      · exact hpow r (by omega)
    · dsimp only [h']; split_ifs with hrl
      · exact sub_mem (hcS r) ((hall r).choose_spec hrl).2.1
      · exact hS r
    · dsimp only [h']; split_ifs with hrl
      · have h2 := new_span_subset_orig c h L htri ((hall r).choose_spec hrl).2.2
        rw [sub_sub_cancel_left]; generalize (hall r).choose = ur at h2 ⊢
        rw [hrl]; exact neg_mem h2
      · exact htri r

private theorem exists_upgraded_heads [Finite ι] (c : f.PreJordanChainBasis ι) :
    ∃ h : ι → V, (∀ r, (f ^ c.len r) (h r) = 0) ∧
      (∀ r, h r - c.head r ∈ span K (strictTailSet f c.len c.head (c.len r))) := by
  obtain ⟨h, hpow, _, htri⟩ := exists_upgraded_heads_mem c (fun _ ↦ ⊤) (fun _ ↦ trivial)
    fun _ _ _ _ _ u₀ hu₀ _ ↦ ⟨u₀, trivial, rfl, hu₀⟩
  exact ⟨h, hpow, htri⟩

/-- **IMMM Lemma 2.2(iii) (ungraded upgrade)**: over any ring `K`, every finite pre-Jordan chain
basis upgrades to a genuine `JordanChainBasis` with the exact same chain lengths. -/
noncomputable def PreJordanChainBasis.toJordanChainBasis [Fintype ι]
    (c : f.PreJordanChainBasis ι) : f.JordanChainBasis ι :=
  let h := (exists_upgraded_heads c).choose
  let hh := (exists_upgraded_heads c).choose_spec
  let hli := triangular_linearIndependent_and_span c h hh.2
  { len := c.len, head := h, len_pos := c.len_pos, pow_len_apply_head := hh.1,
    linearIndependent := hli.1, span_eq_top := hli.2 }

@[simp] theorem PreJordanChainBasis.toJordanChainBasis_len [Fintype ι]
    (c : f.PreJordanChainBasis ι) : c.toJordanChainBasis.len = c.len := by
  simp only [toJordanChainBasis]

section HomogeneousUpgrade

variable {γ : Type*} [DecidableEq γ] [AddCancelCommMonoid γ] {𝒜 : γ → Submodule K V}
  [DirectSum.Decomposition 𝒜] {deg : ι → γ} {d : γ}

private theorem exists_homogeneous_upgraded_heads [Finite ι]
    (hf : LinearMap.IsHomogeneous f 𝒜 𝒜 d) (c : f.PreJordanChainBasis ι)
    (hc : c.IsHomogeneous 𝒜 deg) :
    ∃ h : ι → V, (∀ r, (f ^ c.len r) (h r) = 0) ∧ (∀ r, h r ∈ 𝒜 (deg r)) ∧
      (∀ r, h r - c.head r ∈ span K (strictTailSet f c.len c.head (c.len r))) := by
  refine exists_upgraded_heads_mem c (fun i ↦ 𝒜 (deg i)) hc fun L h hhom i hi u₀ hu₀ hu₀L ↦
    ⟨TauCeti.homogeneousComponent 𝒜 (deg i) u₀, TauCeti.homogeneousComponent_mem 𝒜 (deg i) u₀,
      ?_, ?_⟩
  · have hfL := hf.pow L
    have hshift := DirectSum.map_decompose_shift 𝒜 𝒜 (f ^ L).toAddMonoidHom
      (· + L • d) (add_left_injective (L • d)) (fun _ _ hz ↦ hfL.map_mem hz) (deg i) u₀
    simp only [LinearMap.toAddMonoidHom_coe, ← TauCeti.homogeneousComponent_apply] at hshift
    rw [hshift]; exact TauCeti.homogeneousComponent_apply_of_mem 𝒜
      (hu₀L ▸ hi ▸ c.pow_apply_head_mem hf hc i (c.len i))
  · refine Submodule.span_induction ?_ (by rw [map_zero]; exact zero_mem _)
      (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
      (fun a _ _ hx ↦ by rw [map_smul]; exact smul_mem _ _ hx) hu₀
    rintro _ ⟨s, t, hs, ht, rfl⟩
    have hmem : (f ^ t) (h s) ∈ 𝒜 (deg s + t • d) := (hf.pow t).map_mem (hhom s)
    by_cases hdeg : deg s + t • d = deg i
    · rw [TauCeti.homogeneousComponent_apply_of_mem 𝒜 (hdeg ▸ hmem)]
      exact subset_span ⟨s, t, hs, ht, rfl⟩
    · rw [TauCeti.homogeneousComponent_apply_of_mem_ne 𝒜 hmem hdeg]; exact zero_mem _

/-- **IMMM Lemma 2.2(iii) (homogeneous upgrade)**: over any ring `K` and cancellative commutative
degree monoid `γ`, every homogeneous finite pre-Jordan chain basis upgrades to a genuine homogeneous
`JordanChainBasis` with the same chain lengths and head degrees. -/
noncomputable def PreJordanChainBasis.IsHomogeneous.toJordanChainBasis [Fintype ι]
    {c : f.PreJordanChainBasis ι} (hf : LinearMap.IsHomogeneous f 𝒜 𝒜 d)
    (hc : c.IsHomogeneous 𝒜 deg) : f.JordanChainBasis ι :=
  let h := (exists_homogeneous_upgraded_heads hf c hc).choose
  let hh := (exists_homogeneous_upgraded_heads hf c hc).choose_spec
  let hli := triangular_linearIndependent_and_span c h hh.2.2
  { len := c.len, head := h, len_pos := c.len_pos, pow_len_apply_head := hh.1,
    linearIndependent := hli.1, span_eq_top := hli.2 }

@[simp] theorem PreJordanChainBasis.IsHomogeneous.toJordanChainBasis_len [Fintype ι]
    {hf : LinearMap.IsHomogeneous f 𝒜 𝒜 d} {c : f.PreJordanChainBasis ι}
    (hc : c.IsHomogeneous 𝒜 deg) : (hc.toJordanChainBasis hf).len = c.len := by
  simp only [toJordanChainBasis]

/-- The upgraded Jordan-chain basis retains homogeneity with the same head-degree map `deg`. -/
theorem PreJordanChainBasis.IsHomogeneous.isHomogeneous_toJordanChainBasis [Fintype ι]
    (hf : LinearMap.IsHomogeneous f 𝒜 𝒜 d) {c : f.PreJordanChainBasis ι}
    (hc : c.IsHomogeneous 𝒜 deg) : (hc.toJordanChainBasis hf).IsHomogeneous 𝒜 deg :=
  (exists_homogeneous_upgraded_heads hf c hc).choose_spec.2.1

end HomogeneousUpgrade

end Upgrade

section DegreeTypeDefs

variable [Semiring K] [AddCommMonoid V] [Module K V] {f : End K V} {ι γ : Type*} [Fintype ι]

/-- The multiset of pairs `(length, head degree)` of a finite pre-Jordan chain basis. -/
@[expose] def PreJordanChainBasis.degreeType (c : f.PreJordanChainBasis ι) (deg : ι → γ) :
    Multiset (ℕ × γ) := Finset.univ.val.map fun i ↦ (c.len i, deg i)

/-- Definitional characterization of `PreJordanChainBasis.degreeType`. -/
theorem PreJordanChainBasis.degreeType_def (c : f.PreJordanChainBasis ι) (deg : ι → γ) :
    c.degreeType deg = Finset.univ.val.map fun i ↦ (c.len i, deg i) := rfl

@[simp, grind =] theorem PreJordanChainBasis.mem_degreeType (c : f.PreJordanChainBasis ι)
    (deg : ι → γ) (p : ℕ × γ) : p ∈ c.degreeType deg ↔ ∃ i : ι, (c.len i, deg i) = p := by
  simp [degreeType]

/-- The multiplicity of `(k, g)` in `c.degreeType deg` counts chains of length `k`, degree `g`. -/
theorem PreJordanChainBasis.count_degreeType [DecidableEq γ] (c : f.PreJordanChainBasis ι)
    (deg : ι → γ) (k : ℕ) (g : γ) :
    (c.degreeType deg).count (k, g) = #{i | c.len i = k ∧ deg i = g} := by
  simp [degreeType, Multiset.count_map, ← Finset.filter_val, eq_comm, Prod.ext_iff]

@[simp] theorem PreJordanChainBasis.map_fst_degreeType [StrongRankCondition K]
    (c : f.PreJordanChainBasis ι) (deg : ι → γ) :
    (c.degreeType deg).map Prod.fst = c.partition.parts := by simp [degreeType, Multiset.map_map]

/-- The multiset of pairs `(length, head degree)` of a finite Jordan-chain basis. -/
@[expose] def JordanChainBasis.degreeType (c : f.JordanChainBasis ι) (deg : ι → γ) :
    Multiset (ℕ × γ) := Finset.univ.val.map fun i ↦ (c.len i, deg i)

/-- Definitional characterization of `JordanChainBasis.degreeType`. -/
theorem JordanChainBasis.degreeType_def (c : f.JordanChainBasis ι) (deg : ι → γ) :
    c.degreeType deg = Finset.univ.val.map fun i ↦ (c.len i, deg i) := rfl

@[simp, grind =] theorem JordanChainBasis.mem_degreeType (c : f.JordanChainBasis ι) (deg : ι → γ)
    (p : ℕ × γ) : p ∈ c.degreeType deg ↔ ∃ i : ι, (c.len i, deg i) = p := by simp [degreeType]

/-- The multiplicity of `(k, g)` in `c.degreeType deg` counts chains of length `k`, degree `g`. -/
theorem JordanChainBasis.count_degreeType [DecidableEq γ] (c : f.JordanChainBasis ι) (deg : ι → γ)
    (k : ℕ) (g : γ) : (c.degreeType deg).count (k, g) = #{i | c.len i = k ∧ deg i = g} := by
  simp [degreeType, Multiset.count_map, ← Finset.filter_val, eq_comm, Prod.ext_iff]

@[simp] theorem JordanChainBasis.toPreJordanChainBasis_degreeType (c : f.JordanChainBasis ι)
    (deg : ι → γ) : c.toPreJordanChainBasis.degreeType deg = c.degreeType deg := rfl

@[simp] theorem JordanChainBasis.map_fst_degreeType [StrongRankCondition K]
    (c : f.JordanChainBasis ι) (deg : ι → γ) :
    (c.degreeType deg).map Prod.fst = c.partition.parts := by simp [degreeType, Multiset.map_map]

end DegreeTypeDefs

section GradedRankMultiplicity

variable [Semiring K] [StrongRankCondition K] [AddCommMonoid V] [Module K V]
  {γ : Type*} [DecidableEq γ] {𝒜 : γ → Submodule K V} [DirectSum.Decomposition 𝒜]
  {f : End K V} {d : γ}

/-- **Graded image dimension formula**: for a homogeneous Jordan-chain basis `c`, the rank of
`(𝒜 g).map (f ^ k)` counts the beads in degree `g` surviving `k` further applications of `f`. -/
theorem JordanChainBasis.finrank_piece_map_pow [AddMonoid γ] {ι : Type*} [Fintype ι]
    (c : f.JordanChainBasis ι) {deg : ι → γ} (hf : LinearMap.IsHomogeneous f 𝒜 𝒜 d)
    (hc : c.IsHomogeneous 𝒜 deg) (g : γ) (k : ℕ) :
    finrank K ((𝒜 g).map (f ^ k)) =
      #{p : Σ i, Fin (c.len i) | deg p.1 + (p.2 : ℕ) • d = g ∧ (p.2 : ℕ) + k < c.len p.1} := by
  let S := {p : Σ i, Fin (c.len i) // deg p.1 + (p.2 : ℕ) • d = g ∧ (p.2 : ℕ) + k < c.len p.1}
  let φ : S → Σ i, Fin (c.len i) := fun p ↦ ⟨p.val.1, ⟨(p.val.2 : ℕ) + k, p.property.2⟩⟩
  have hφinj : Function.Injective φ := fun ⟨⟨i, j⟩, hj⟩ ⟨⟨i', j'⟩, hj'⟩ h ↦ by
    obtain rfl : i = i' := congrArg Sigma.fst h
    have hval : (j : ℕ) + k = (j' : ℕ) + k := by
      simpa [φ] using congrArg (fun x : Σ i, Fin (c.len i) ↦ (x.2 : ℕ)) h
    obtain rfl : j = j' := Fin.ext (by omega); rfl
  have hspan : (𝒜 g).map (f ^ k) = span K (Set.range (c.basis ∘ φ)) := by
    rw [← fiber_span_eq_piece c.toPreJordanChainBasis hf hc g, Submodule.map_span]
    apply le_antisymm
    · rw [span_le]; rintro _ ⟨_, ⟨p, hp : deg p.1 + (p.2 : ℕ) • d = g, rfl⟩, rfl⟩
      simp only [PreJordanChainBasis.basis_apply, JordanChainBasis.toPreJordanChainBasis_head,
        ← mul_apply_eq_comp, ← pow_add, add_comm k]
      by_cases hpk : (p.2 : ℕ) + k < c.len p.1
      · exact subset_span ⟨⟨p, hp, hpk⟩, by simp [φ, c.basis_apply]⟩
      · rw [pow_map_zero_of_le (not_lt.mp hpk) (c.pow_len_apply_head p.1)]; exact zero_mem _
    · rw [span_le]; rintro _ ⟨p, rfl⟩
      refine subset_span ⟨(f ^ (p.val.2 : ℕ)) (c.head p.val.1),
        ⟨⟨p.val.1, ⟨p.val.2, p.val.2.isLt⟩⟩, p.property.1,
          (PreJordanChainBasis.basis_apply c.toPreJordanChainBasis _).trans rfl⟩, ?_⟩
      dsimp only [Function.comp_apply, φ]
      rw [← mul_apply_eq_comp, ← pow_add, add_comm, c.basis_apply]
  rw [hspan, finrank_span_eq_card (c.basis.linearIndependent.comp φ hφinj), Fintype.card_subtype]

private theorem JordanChainBasis.finrank_piece_map_pow_sub [AddMonoid γ] {ι : Type*} [Fintype ι]
    (c : f.JordanChainBasis ι) {deg : ι → γ} (hf : LinearMap.IsHomogeneous f 𝒜 𝒜 d)
    (hc : c.IsHomogeneous 𝒜 deg) (h : γ) (m : ℕ) :
    finrank K ((𝒜 h).map (f ^ m)) - finrank K ((𝒜 h).map (f ^ (m + 1))) =
      #{i : ι | m + 1 ≤ c.len i ∧ deg i + (c.len i - (m + 1)) • d = h} := by
  rw [c.finrank_piece_map_pow hf hc h m, c.finrank_piece_map_pow hf hc h (m + 1)]
  have hsplit : #{p : Σ i, Fin (c.len i) | deg p.1 + (p.2 : ℕ) • d = h ∧ (p.2 : ℕ) + m < c.len p.1}
      = #{p : Σ i, Fin (c.len i) | deg p.1 + (p.2 : ℕ) • d = h ∧ (p.2 : ℕ) + (m + 1) < c.len p.1} +
        #{p : Σ i, Fin (c.len i) | deg p.1 + (p.2 : ℕ) • d = h ∧ (p.2 : ℕ) + (m + 1) = c.len p.1}
      := by
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_; dsimp only; have := j.isLt
    by_cases hd : deg i + (j : ℕ) • d = h
    · simp only [hd, true_and]; split_ifs <;> omega
    · simp [hd]
  have hbij : #{p : Σ i, Fin (c.len i) | deg p.1 + (p.2 : ℕ) • d = h ∧
      (p.2 : ℕ) + (m + 1) = c.len p.1} =
      #{i : ι | m + 1 ≤ c.len i ∧ deg i + (c.len i - (m + 1)) • d = h} := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr
      { toFun := fun ⟨⟨i, j⟩, hj1, hj2⟩ ↦ by
          dsimp only at hj1 hj2; exact ⟨i, by omega, (by omega : (j : ℕ) = c.len i - (m + 1)) ▸ hj1⟩
        invFun := fun ⟨i, hi1, hi2⟩ ↦ ⟨⟨i, ⟨c.len i - (m + 1), by have := c.len_pos i; omega⟩⟩,
          ⟨hi2, by dsimp only; omega⟩⟩
        left_inv := fun ⟨⟨i, j⟩, hj1, hj2⟩ ↦ by
          have := j.isLt; dsimp only at hj2
          exact Subtype.ext (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega))))
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  omega

/-- **IMMM Lemma 2.2(iv) (shifted case)**: when `g' + d = g`, the multiplicity of `(k + 1, g)` in
`c.degreeType deg` is determined by `finrank K ((𝒜 h).map (f ^ m))`. -/
theorem JordanChainBasis.count_degreeType_eq_of_add_eq [AddCancelCommMonoid γ] {ι : Type*}
    [Fintype ι] (c : f.JordanChainBasis ι) {deg : ι → γ}
    (hf : LinearMap.IsHomogeneous f 𝒜 𝒜 d) (hc : c.IsHomogeneous 𝒜 deg)
    (k : ℕ) {g g' : γ} (hg : g' + d = g) :
    (c.degreeType deg).count (k + 1, g) =
      (finrank K ((𝒜 g).map (f ^ k)) - finrank K ((𝒜 g).map (f ^ (k + 1)))) -
        (finrank K ((𝒜 g').map (f ^ (k + 1))) - finrank K ((𝒜 g').map (f ^ (k + 2)))) := by
  rw [c.finrank_piece_map_pow_sub hf hc g k, c.finrank_piece_map_pow_sub hf hc g' (k + 1),
    c.count_degreeType, show k + 1 + 1 = k + 2 from rfl]
  have hsplit : #{i : ι | k + 1 ≤ c.len i ∧ deg i + (c.len i - (k + 1)) • d = g} =
      #{i : ι | c.len i = k + 1 ∧ deg i = g} +
      #{i : ι | k + 2 ≤ c.len i ∧ deg i + (c.len i - (k + 1)) • d = g} := by
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h1 : c.len i = k + 1
    · simp [h1]
    · by_cases h2 : k + 2 ≤ c.len i
      · have hk : k < c.len i := by omega
        by_cases h3 : deg i + (c.len i - (k + 1)) • d = g <;> simp [h1, h2, h3, hk]
      · have hk : ¬ k < c.len i := by omega
        simp [h1, h2, hk]
  have hshift : #{i : ι | k + 2 ≤ c.len i ∧ deg i + (c.len i - (k + 1)) • d = g} =
      #{i : ι | k + 2 ≤ c.len i ∧ deg i + (c.len i - (k + 2)) • d = g'} := by
    refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ and_congr_right fun hi ↦ ?_)
    rw [show c.len i - (k + 1) = (c.len i - (k + 2)) + 1 by omega, succ_nsmul, ← add_assoc, ← hg]
    exact add_right_cancel_iff
  rw [hsplit, hshift]; omega

/-- **IMMM Lemma 2.2(iv) (boundary case)**: when `g` has no predecessor `g' + d = g`, the
multiplicity of `(k + 1, g)` in `c.degreeType deg` equals
`finrank K ((𝒜 g).map (f ^ k)) - finrank K ((𝒜 g).map (f ^ (k + 1)))`. -/
theorem JordanChainBasis.count_degreeType_eq_of_forall_add_ne [AddCancelCommMonoid γ] {ι : Type*}
    [Fintype ι] (c : f.JordanChainBasis ι) {deg : ι → γ}
    (hf : LinearMap.IsHomogeneous f 𝒜 𝒜 d) (hc : c.IsHomogeneous 𝒜 deg)
    (k : ℕ) {g : γ} (hg : ∀ g', g' + d ≠ g) :
    (c.degreeType deg).count (k + 1, g) =
      finrank K ((𝒜 g).map (f ^ k)) - finrank K ((𝒜 g).map (f ^ (k + 1))) := by
  rw [c.finrank_piece_map_pow_sub hf hc g k, c.count_degreeType]
  refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ⟨fun ⟨h1, h2⟩ ↦ by simp [h1, h2],
    fun ⟨h1, h2⟩ ↦ ?_⟩)
  by_cases hlen : c.len i = k + 1
  · exact ⟨hlen, by simpa [hlen] using h2⟩
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c.len i - (k + 1) ≠ 0)
    rw [Nat.succ_eq_add_one] at hm
    exact False.elim (hg (deg i + m • d) (by rw [add_assoc, ← succ_nsmul, ← hm]; exact h2))

/-- **Uniqueness of `degreeType`**: any two homogeneous Jordan-chain bases of `(f, 𝒜, d)` have the
exact same `degreeType` multiset. -/
theorem JordanChainBasis.degreeType_eq_of_isHomogeneous [AddCancelCommMonoid γ] {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] (c₁ : f.JordanChainBasis ι₁) (c₂ : f.JordanChainBasis ι₂)
    {deg₁ : ι₁ → γ} {deg₂ : ι₂ → γ} (hf : LinearMap.IsHomogeneous f 𝒜 𝒜 d)
    (hc₁ : c₁.IsHomogeneous 𝒜 deg₁) (hc₂ : c₂.IsHomogeneous 𝒜 deg₂) :
    c₁.degreeType deg₁ = c₂.degreeType deg₂ := by
  classical
  apply Multiset.ext.mpr; rintro ⟨_ | k, g⟩
  · simp [(c₁.len_pos _).ne', (c₂.len_pos _).ne']
  · by_cases hex : ∃ g', g' + d = g
    · obtain ⟨g', hg'⟩ := hex
      rw [c₁.count_degreeType_eq_of_add_eq hf hc₁ k hg',
        c₂.count_degreeType_eq_of_add_eq hf hc₂ k hg']
    · push Not at hex
      rw [c₁.count_degreeType_eq_of_forall_add_ne hf hc₁ k hex,
        c₂.count_degreeType_eq_of_forall_add_ne hf hc₂ k hex]

end GradedRankMultiplicity

section ExistenceAndJordanDegreeType

variable [Field K] [AddCommGroup V] [Module K V]

private structure HomogeneousJordanChains {γ : Type*} (f : End K V)
    (𝒜 : γ → Submodule K V) (Z : Submodule K V) (ι : Type*) where
  len : ι → ℕ
  head : ι → V
  deg : ι → γ
  len_pos (i : ι) : 0 < len i
  pow_len_apply_head (i : ι) : (f ^ len i) (head i) = 0
  head_mem (i : ι) : head i ∈ 𝒜 (deg i)
  linearIndependent : LinearIndependent K fun p : Σ i, Fin (len i) ↦ (f ^ (p.2 : ℕ)) (head p.1)
  span_eq : span K (Set.range fun p : Σ i, Fin (len i) ↦ (f ^ (p.2 : ℕ)) (head p.1)) = Z

private theorem linearIndependent_dual_pow_apply {f : End K V} {m : ℕ} {v : V} (φ : Dual K V)
    (hv : (f ^ m) v = 0) (hφ : φ ((f ^ (m - 1)) v) ≠ 0) :
    LinearIndependent K fun i : Fin m ↦ fun j : Fin m ↦ φ ((f ^ (j : ℕ)) ((f ^ (i : ℕ)) v)) := by
  rw [Fintype.linearIndependent_iff]; intro a ha
  suffices ∀ n, ∀ i : Fin m, (i : ℕ) = n → a i = 0 from fun i ↦ this i i rfl
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro i rfl; have hsum := congrFun ha ⟨m - 1 - i, by omega⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hsum
    rw [Finset.sum_eq_single i] at hsum
    · rw [← mul_apply_eq_comp, ← pow_add, show m - 1 - i + i = m - 1 by omega] at hsum
      exact (mul_eq_zero.1 hsum).resolve_right hφ
    · intro i' _ hi'; rcases lt_or_gt_of_ne (Fin.val_injective.ne hi') with h | h
      · rw [ih i' h i' rfl, zero_mul]
      · rw [← mul_apply_eq_comp, ← pow_add, pow_map_zero_of_le (by omega) hv, map_zero, mul_zero]
    · simp

private theorem exists_homogeneousJordanChains_sup {γ : Type*} {f : End K V}
    {𝒜 : γ → Submodule K V} {m : ℕ} {v : V} {g₀ : γ} (hm : 0 < m) (hv : (f ^ m) v = 0)
    (hvg : v ∈ 𝒜 g₀) (hu : LinearIndependent K fun i : Fin m ↦ (f ^ (i : ℕ)) v)
    {Z : Submodule K V} {ι : Type} [Finite ι] (c : HomogeneousJordanChains f 𝒜 Z ι)
    (hdisj : Disjoint (span K (Set.range fun i : Fin m ↦ (f ^ (i : ℕ)) v)) Z) :
    ∃ (ι' : Type) (_ : Finite ι'), Nonempty (HomogeneousJordanChains f 𝒜
      (span K (Set.range fun i : Fin m ↦ (f ^ (i : ℕ)) v) ⊔ Z) ι') := by
  rw [← c.span_eq] at hdisj ⊢
  let len₁ : Unit ⊕ ι → ℕ := Sum.elim (fun _ ↦ m) c.len
  let head₁ : Unit ⊕ ι → V := Sum.elim (fun _ ↦ v) c.head
  let F₁ (p : Σ i : Unit, Fin (len₁ (.inl i))) : V := (f ^ (p.2 : ℕ)) v
  let F₂ (p : Σ i : ι, Fin (len₁ (.inr i))) : V := (f ^ (p.2 : ℕ)) (c.head p.1)
  have hF : (fun p : Σ s, Fin (len₁ s) ↦ (f ^ (p.2 : ℕ)) (head₁ p.1)) =
      Sum.elim F₁ F₂ ∘ Equiv.sumSigmaDistrib fun s ↦ Fin (len₁ s) := by
    funext p; rcases p with ⟨_ | i, j⟩ <;> simp [F₁, F₂, head₁]
  let e := (Equiv.uniqueSigma fun i : Unit ↦ Fin (len₁ (.inl i))).symm
  have hr₁ : Set.range F₁ = Set.range fun i : Fin m ↦ (f ^ (i : ℕ)) v :=
    (EquivLike.range_comp F₁ e).symm
  refine ⟨Unit ⊕ ι, inferInstance, ⟨⟨len₁, head₁, Sum.elim (fun _ ↦ g₀) c.deg,
    fun | .inl _ => hm | .inr i => c.len_pos i,
    fun | .inl _ => hv | .inr i => c.pow_len_apply_head i,
    fun | .inl _ => hvg | .inr i => c.head_mem i, ?_, ?_⟩⟩⟩
  · rw [hF, linearIndependent_equiv]
    exact ((linearIndependent_equiv e).1 hu).sum_type c.linearIndependent (hr₁ ▸ hdisj)
  · rw [hF, EquivLike.range_comp, Set.Sum.elim_range, span_union, hr₁]; rfl

section FiniteDimGraded

variable [FiniteDimensional K V] {γ : Type*} [DecidableEq γ] [AddCancelCommMonoid γ]

private theorem homogeneous_invariant_complement {f : End K V} {𝒜 : γ → Submodule K V}
    [DirectSum.Decomposition 𝒜] {d : γ} (hf_hom : LinearMap.IsHomogeneous f 𝒜 𝒜 d)
    {m : ℕ} {Z : Submodule K V} (hZ : ∀ x ∈ Z, f x ∈ Z)
    (hZhom : ∀ x ∈ Z, ∀ g : γ, (DirectSum.decompose 𝒜 x g : V) ∈ Z)
    (hfm : ∀ x ∈ Z, (f ^ m) x = 0) {v : V} {g₀ : γ} (hvZ : v ∈ Z) (hvg : v ∈ 𝒜 g₀)
    (hvne : (f ^ (m - 1)) v ≠ 0) :
    LinearIndependent K (fun i : Fin m ↦ (f ^ (i : ℕ)) v) ∧
    ∃ Z' : Submodule K V, (∀ x ∈ Z', f x ∈ Z') ∧
      (∀ x ∈ Z', ∀ g : γ, (DirectSum.decompose 𝒜 x g : V) ∈ Z') ∧
      Disjoint (span K (Set.range fun i : Fin m ↦ (f ^ (i : ℕ)) v)) Z' ∧
      span K (Set.range fun i : Fin m ↦ (f ^ (i : ℕ)) v) ⊔ Z' = Z ∧
      finrank K Z' + m = finrank K Z := by
  have hy_mem : (f ^ (m - 1)) v ∈ 𝒜 (g₀ + (m - 1) • d) :=
    (hf_hom.pow (m - 1)).map_mem hvg
  let y : 𝒜 (g₀ + (m - 1) • d) := ⟨(f ^ (m - 1)) v, hy_mem⟩
  obtain ⟨φ₀, hφ₀⟩ : ∃ φ₀ : Dual K (𝒜 (g₀ + (m - 1) • d)), φ₀ y ≠ 0 := by
    simpa using (Module.forall_dual_apply_eq_zero_iff K y).not.2
      fun h ↦ hvne (congrArg Subtype.val h)
  let φ : Dual K V := φ₀.comp ((DirectSum.component K γ (fun g ↦ 𝒜 g)
    (g₀ + (m - 1) • d)).comp (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap)
  have hcomp_eq : ∀ w : V, φ w = φ₀ (DirectSum.decompose 𝒜 w (g₀ + (m - 1) • d)) := fun _ ↦ rfl
  have hφ : φ ((f ^ (m - 1)) v) ≠ 0 := by
    have hφ_eq : φ ((f ^ (m - 1)) v) = φ₀ y := by
      rw [hcomp_eq]; congr 1; rw [DirectSum.decompose_of_mem 𝒜 hy_mem, DirectSum.of_eq_same]
    exact hφ_eq ▸ hφ₀
  set u : Fin m → V := fun i ↦ (f ^ (i : ℕ)) v
  set Φ : V →ₗ[K] Fin m → K := LinearMap.pi fun j ↦ φ ∘ₗ f ^ (j : ℕ) with hΦ
  have hΦu : LinearIndependent K (Φ ∘ u) := linearIndependent_dual_pow_apply φ (hfm v hvZ) hφ
  have hu : LinearIndependent K u := hΦu.of_comp Φ
  have hdisj : Disjoint (span K (Set.range u)) (LinearMap.ker Φ) := Submodule.range_ker_disjoint hΦu
  have hC : finrank K (span K (Set.range u)) = m := by
    rw [finrank_span_eq_card hu, Fintype.card_fin]
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq (span K (Set.range u)) (Z ⊓ LinearMap.ker Φ)
  rw [(hdisj.mono_right inf_le_right).eq_bot, finrank_bot] at h4
  have hsup : span K (Set.range u) ⊔ Z ⊓ LinearMap.ker Φ = Z := by
    have hCZ : span K (Set.range u) ≤ Z := span_le.2 (Set.range_subset_iff.2 fun i ↦ by
      simp only [u, SetLike.mem_coe, pow_apply_eq_iterate]; exact Set.MapsTo.iterate hZ i hvZ)
    have hrange : finrank K (LinearMap.range Φ) ≤ m := (Submodule.finrank_le _).trans (by simp)
    have h1 := Φ.finrank_range_add_finrank_ker
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq Z (LinearMap.ker Φ)
    have h3 := Submodule.finrank_le (Z ⊔ LinearMap.ker Φ)
    exact Submodule.eq_of_le_of_finrank_le (sup_le hCZ inf_le_left) (by omega)
  refine ⟨hu, Z ⊓ LinearMap.ker Φ, ?_, ?_, hdisj.mono_right inf_le_right, hsup, by
    rw [hsup] at h4; omega⟩
  · intro x hx; rw [Submodule.mem_inf, LinearMap.mem_ker] at hx ⊢
    refine ⟨hZ x hx.1, funext fun j ↦ ?_⟩
    simp only [hΦ, LinearMap.pi_apply, LinearMap.comp_apply, Pi.zero_apply]
    rw [← mul_apply_eq_comp, ← pow_succ]
    by_cases hj : (j : ℕ) + 1 < m
    · exact congrFun hx.2 ⟨j + 1, hj⟩
    · rw [show (j : ℕ) + 1 = m by omega, hfm x hx.1, map_zero]
  · intro x hx g; rw [Submodule.mem_inf, LinearMap.mem_ker] at hx ⊢
    refine ⟨hZhom x hx.1 g, funext fun j ↦ ?_⟩
    simp only [hΦ, LinearMap.pi_apply, LinearMap.comp_apply, Pi.zero_apply]; rw [hcomp_eq]
    have hfj := hf_hom.pow (j : ℕ)
    have hmem : (f ^ (j : ℕ)) (DirectSum.decompose 𝒜 x g : V) ∈ 𝒜 (g + (j : ℕ) • d) :=
      hfj.map_mem (DirectSum.decompose 𝒜 x g).property
    by_cases hdeg : g + (j : ℕ) • d = g₀ + (m - 1) • d
    · have hshift := DirectSum.map_decompose_shift 𝒜 𝒜 (f ^ (j : ℕ)).toAddMonoidHom
        (· + (j : ℕ) • d) (add_left_injective ((j : ℕ) • d)) (fun _ _ hz ↦ hfj.map_mem hz) g x
      simp only [LinearMap.toAddMonoidHom_coe] at hshift
      have hcomp : DirectSum.decompose 𝒜 ((f ^ (j : ℕ)) (DirectSum.decompose 𝒜 x g : V))
          (g₀ + (m - 1) • d) = DirectSum.decompose 𝒜 ((f ^ (j : ℕ)) x) (g₀ + (m - 1) • d) :=
        Subtype.ext (by rw [DirectSum.decompose_of_mem_same 𝒜 (hdeg ▸ hmem), hshift, hdeg])
      have hxz := congrFun hx.2 j
      simp only [hΦ, LinearMap.pi_apply, LinearMap.comp_apply, Pi.zero_apply] at hxz
      rw [hcomp_eq] at hxz; rwa [hcomp]
    · have h0 : DirectSum.decompose 𝒜 ((f ^ (j : ℕ)) (DirectSum.decompose 𝒜 x g : V))
          (g₀ + (m - 1) • d) = 0 := Subtype.ext (DirectSum.decompose_of_mem_ne 𝒜 hmem hdeg)
      rw [h0, map_zero]

private theorem exists_homogeneousJordanChains {f : End K V} {𝒜 : γ → Submodule K V}
    [DirectSum.Decomposition 𝒜] {d : γ} (hf_hom : LinearMap.IsHomogeneous f 𝒜 𝒜 d)
    (hf_nil : IsNilpotent f) (Z : Submodule K V) (hZ : ∀ x ∈ Z, f x ∈ Z)
    (hZhom : ∀ x ∈ Z, ∀ g : γ, (DirectSum.decompose 𝒜 x g : V) ∈ Z) :
    ∃ (ι : Type) (_ : Finite ι), Nonempty (HomogeneousJordanChains f 𝒜 Z ι) := by
  classical
  induction hd : finrank K Z using Nat.strong_induction_on generalizing Z with
  | _ dim ih =>
    have hex : ∃ k, Z ≤ LinearMap.ker (f ^ k) := by
      obtain ⟨n, hn⟩ := hf_nil; exact ⟨n, by simp [hn]⟩
    set m := Nat.find hex
    have hfm (x : V) (hx : x ∈ Z) : (f ^ m) x = 0 := Nat.find_spec hex hx
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · refine ⟨Empty, inferInstance, ⟨⟨Empty.elim, Empty.elim, Empty.elim, fun i ↦ i.elim,
        fun i ↦ i.elim, fun i ↦ i.elim, linearIndependent_empty_type, ?_⟩⟩⟩
      rw [Set.range_eq_empty, span_empty, eq_comm, eq_bot_iff]
      intro x hx; simpa [h0] using hfm x hx
    · obtain ⟨x₀, hx₀Z, hx₀⟩ : ∃ x ∈ Z, (f ^ (m - 1)) x ≠ 0 := by
        simpa [not_le_iff_exists_mem_notMem] using Nat.find_min hex (show m - 1 < m by omega)
      have hdecomp : ∃ g₀ ∈ (DirectSum.decompose 𝒜 x₀).support,
          (f ^ (m - 1)) (DirectSum.decompose 𝒜 x₀ g₀ : V) ≠ 0 := by
        by_contra! hall; apply hx₀
        rw [← DirectSum.sum_support_decompose 𝒜 x₀, map_sum]; exact Finset.sum_eq_zero hall
      obtain ⟨g₀, _, hvne⟩ := hdecomp
      let v : V := (DirectSum.decompose 𝒜 x₀ g₀ : V)
      obtain ⟨hu, Z', hZ', hZ'hom, hdisj, hsup, hdim⟩ := homogeneous_invariant_complement hf_hom
        hZ hZhom hfm (hZhom x₀ hx₀Z g₀) (DirectSum.decompose 𝒜 x₀ g₀).property hvne
      obtain ⟨ι, _, ⟨c⟩⟩ := ih _ (by omega) Z' hZ' hZ'hom rfl
      obtain ⟨ι', _, ⟨c'⟩⟩ := exists_homogeneousJordanChains_sup hpos (hfm v (hZhom x₀ hx₀Z g₀))
        (DirectSum.decompose 𝒜 x₀ g₀).property hu c hdisj
      exact ⟨ι', inferInstance, ⟨{ c' with span_eq := c'.span_eq.trans hsup }⟩⟩

/-- Every homogeneous nilpotent endomorphism of a finite-dimensional graded vector space admits a
homogeneous Jordan-chain basis. -/
theorem exists_homogeneous_jordanChainBasis {𝒜 : γ → Submodule K V} [DirectSum.Decomposition 𝒜]
    {d : γ} {f : End K V} (hf_hom : LinearMap.IsHomogeneous f 𝒜 𝒜 d)
    (hf_nil : IsNilpotent f) :
    ∃ (ι : Type) (_ : Fintype ι) (c : f.JordanChainBasis ι) (deg : ι → γ),
      c.IsHomogeneous 𝒜 deg := by
  obtain ⟨ι, _, ⟨c⟩⟩ := exists_homogeneousJordanChains hf_hom hf_nil ⊤
    (fun _ _ ↦ mem_top) (fun _ _ _ ↦ mem_top)
  exact ⟨ι, .ofFinite ι, ⟨c.len, c.head, c.len_pos, c.pow_len_apply_head, c.linearIndependent,
    c.span_eq⟩, c.deg, c.head_mem⟩

/-- The Jordan degree type of a homogeneous nilpotent endomorphism `f` of degree `d` on `(V, 𝒜)`:
the multiset of pairs `(length, head degree)` of any homogeneous Jordan-chain basis of `f`. -/
noncomputable def jordanDegreeType (𝒜 : γ → Submodule K V) [DirectSum.Decomposition 𝒜]
    {d : γ} (f : End K V) (hf_hom : LinearMap.IsHomogeneous f 𝒜 𝒜 d)
    (hf_nil : IsNilpotent f) : Multiset (ℕ × γ) :=
  let h := exists_homogeneous_jordanChainBasis (𝒜 := 𝒜) hf_hom hf_nil
  let _ : Fintype h.choose := h.choose_spec.choose
  h.choose_spec.choose_spec.choose.degreeType h.choose_spec.choose_spec.choose_spec.choose

/-- Any homogeneous Jordan-chain basis computes `Module.End.jordanDegreeType`. -/
theorem JordanChainBasis.jordanDegreeType_eq {𝒜 : γ → Submodule K V} [DirectSum.Decomposition 𝒜]
    {d : γ} {f : End K V} {ι : Type*} [Fintype ι] (c : f.JordanChainBasis ι) {deg : ι → γ}
    (hc : c.IsHomogeneous 𝒜 deg) (hf_hom : LinearMap.IsHomogeneous f 𝒜 𝒜 d)
    (hf_nil : IsNilpotent f) : jordanDegreeType 𝒜 f hf_hom hf_nil = c.degreeType deg := by
  let h := exists_homogeneous_jordanChainBasis (𝒜 := 𝒜) hf_hom hf_nil
  let _ : Fintype h.choose := h.choose_spec.choose
  exact JordanChainBasis.degreeType_eq_of_isHomogeneous h.choose_spec.choose_spec.choose c hf_hom
    h.choose_spec.choose_spec.choose_spec.choose_spec hc

/-- Any homogeneous pre-Jordan chain basis computes `Module.End.jordanDegreeType`. -/
theorem PreJordanChainBasis.jordanDegreeType_eq {𝒜 : γ → Submodule K V}
    [DirectSum.Decomposition 𝒜] {d : γ} {f : End K V} {ι : Type*} [Fintype ι]
    (c : f.PreJordanChainBasis ι) {deg : ι → γ} (hc : c.IsHomogeneous 𝒜 deg)
    (hf_hom : LinearMap.IsHomogeneous f 𝒜 𝒜 d) (hf_nil : IsNilpotent f) :
    jordanDegreeType 𝒜 f hf_hom hf_nil = c.degreeType deg := by
  let c' := hc.toJordanChainBasis hf_hom
  rw [c'.jordanDegreeType_eq (hc.isHomogeneous_toJordanChainBasis hf_hom) hf_hom hf_nil]
  simp [c', JordanChainBasis.degreeType, PreJordanChainBasis.degreeType]

/-- When `g' + d = g`, the multiplicity of `(k + 1, g)` in `jordanDegreeType` is given by
`finrank K ((𝒜 h).map (f ^ m))`. -/
theorem count_jordanDegreeType_of_add_eq (𝒜 : γ → Submodule K V) [DirectSum.Decomposition 𝒜]
    {d : γ} (f : End K V) (hf_hom : LinearMap.IsHomogeneous f 𝒜 𝒜 d)
    (hf_nil : IsNilpotent f) (k : ℕ) {g g' : γ} (hg : g' + d = g) :
    (jordanDegreeType 𝒜 f hf_hom hf_nil).count (k + 1, g) =
      (finrank K ((𝒜 g).map (f ^ k)) - finrank K ((𝒜 g).map (f ^ (k + 1)))) -
        (finrank K ((𝒜 g').map (f ^ (k + 1))) - finrank K ((𝒜 g').map (f ^ (k + 2)))) := by
  obtain ⟨ι, _, c, deg, hc⟩ := exists_homogeneous_jordanChainBasis (𝒜 := 𝒜) hf_hom hf_nil
  rw [c.jordanDegreeType_eq hc hf_hom hf_nil]; exact c.count_degreeType_eq_of_add_eq hf_hom hc k hg

/-- When `g` has no predecessor `g' + d = g`, the multiplicity of `(k + 1, g)` in
`jordanDegreeType` equals `finrank K ((𝒜 g).map (f ^ k)) - finrank K ((𝒜 g).map (f ^ (k + 1)))`. -/
theorem count_jordanDegreeType_of_forall_add_ne (𝒜 : γ → Submodule K V)
    [DirectSum.Decomposition 𝒜] {d : γ} (f : End K V)
    (hf_hom : LinearMap.IsHomogeneous f 𝒜 𝒜 d) (hf_nil : IsNilpotent f)
    (k : ℕ) {g : γ} (hg : ∀ g', g' + d ≠ g) :
    (jordanDegreeType 𝒜 f hf_hom hf_nil).count (k + 1, g) =
      finrank K ((𝒜 g).map (f ^ k)) - finrank K ((𝒜 g).map (f ^ (k + 1))) := by
  obtain ⟨ι, _, c, deg, hc⟩ := exists_homogeneous_jordanChainBasis (𝒜 := 𝒜) hf_hom hf_nil
  rw [c.jordanDegreeType_eq hc hf_hom hf_nil]
  exact c.count_degreeType_eq_of_forall_add_ne hf_hom hc k hg

/-- No pair `(0, g)` occurs in `jordanDegreeType`. -/
@[simp] theorem count_jordanDegreeType_zero_fst (𝒜 : γ → Submodule K V) [DirectSum.Decomposition 𝒜]
    {d : γ} (f : End K V) (hf_hom : LinearMap.IsHomogeneous f 𝒜 𝒜 d)
    (hf_nil : IsNilpotent f) (g : γ) : (jordanDegreeType 𝒜 f hf_hom hf_nil).count (0, g) = 0 := by
  obtain ⟨ι, _, c, deg, hc⟩ := exists_homogeneous_jordanChainBasis (𝒜 := 𝒜) hf_hom hf_nil
  rw [c.jordanDegreeType_eq hc hf_hom hf_nil, c.count_degreeType]; simp [(c.len_pos _).ne']

/-- Forgetting head degrees recovers the parts of `Module.End.jordanPartition`. -/
theorem map_fst_jordanDegreeType_eq_jordanPartition_parts (𝒜 : γ → Submodule K V)
    [DirectSum.Decomposition 𝒜] {d : γ} (f : End K V)
    (hf_hom : LinearMap.IsHomogeneous f 𝒜 𝒜 d) (hf_nil : IsNilpotent f) :
    (jordanDegreeType 𝒜 f hf_hom hf_nil).map Prod.fst = (f.jordanPartition hf_nil).parts := by
  obtain ⟨ι, _, c, deg, hc⟩ := exists_homogeneous_jordanChainBasis (𝒜 := 𝒜) hf_hom hf_nil
  rw [c.jordanDegreeType_eq hc hf_hom hf_nil, c.map_fst_degreeType, c.jordanPartition_eq hf_nil]

/-- Dimension of the degree-`g` piece recovered from `jordanDegreeType`. -/
theorem finrank_piece_eq_sum_jordanDegreeType (𝒜 : γ → Submodule K V)
    [DirectSum.Decomposition 𝒜] {d : γ} (f : End K V)
    (hf_hom : LinearMap.IsHomogeneous f 𝒜 𝒜 d) (hf_nil : IsNilpotent f) (g : γ) :
    finrank K (𝒜 g) = ((jordanDegreeType 𝒜 f hf_hom hf_nil).map
      fun p ↦ #{j : Fin p.1 | p.2 + (j : ℕ) • d = g}).sum := by
  obtain ⟨ι, _, c, deg, hc⟩ := exists_homogeneous_jordanChainBasis (𝒜 := 𝒜) hf_hom hf_nil
  rw [c.jordanDegreeType_eq hc hf_hom hf_nil, c.finrank_piece hf_hom hc g,
    JordanChainBasis.degreeType, Multiset.map_map]
  simp only [Function.comp_def, Finset.sum_map_val]; rw [Finset.card_filter, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ ↦ (Finset.card_filter _ _).symm

/-- Specialization of `finrank_piece_eq_sum_jordanDegreeType` to `ℕ`-graded vector spaces with
degree-`1` endomorphisms. -/
theorem finrank_piece_nat_one_eq_card_jordanDegreeType (𝒜 : ℕ → Submodule K V)
    [DirectSum.Decomposition 𝒜] (f : End K V)
    (hf_hom : LinearMap.IsHomogeneous f 𝒜 𝒜 1) (hf_nil : IsNilpotent f) (g : ℕ) :
    finrank K (𝒜 g) =
      ((jordanDegreeType 𝒜 f hf_hom hf_nil).filter fun p ↦ p.2 ≤ g ∧ g < p.2 + p.1).card := by
  obtain ⟨ι, _, c, deg, hc⟩ := exists_homogeneous_jordanChainBasis (𝒜 := 𝒜) hf_hom hf_nil
  rw [c.jordanDegreeType_eq hc hf_hom hf_nil, c.finrank_piece_nat_one hf_hom hc g,
    JordanChainBasis.degreeType, Multiset.filter_map, Multiset.card_map, ← Finset.filter_val]
  simp only [Function.comp_def, Finset.card_val]

end FiniteDimGraded

section Invariance

variable {γ V' : Type*} [DecidableEq γ] [AddCancelCommMonoid γ] [AddCommGroup V'] [Module K V']
  {𝒜 : γ → Submodule K V} [DirectSum.Decomposition 𝒜]
  {𝒜' : γ → Submodule K V'} [DirectSum.Decomposition 𝒜']

private theorem isHomogeneous_symm_zero_of_isHomogeneous_zero (e : V ≃ₗ[K] V')
    (he : LinearMap.IsHomogeneous e.toLinearMap 𝒜 𝒜' 0) :
    LinearMap.IsHomogeneous e.symm.toLinearMap 𝒜' 𝒜 0 := by
  rw [LinearMap.isHomogeneous_def]; intro g y hy
  have hmap := DirectSum.map_decompose_shift 𝒜 𝒜' e.toLinearMap.toAddMonoidHom
    (· + 0) (fun a b hab ↦ by simpa using hab) (fun _ _ hx ↦ he.map_mem hx) g (e.symm y)
  have hhy : y ∈ 𝒜' (g + 0) := by rwa [add_zero]
  simp only [LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, DirectSum.decompose_of_mem_same 𝒜' hhy] at hmap
  have heq : (DirectSum.decompose 𝒜 (e.symm y) g : V) = e.symm y :=
    e.injective (hmap.trans (e.apply_symm_apply y).symm)
  change e.symm y ∈ 𝒜 (g + 0)
  rw [add_zero, ← heq]
  exact (DirectSum.decompose 𝒜 (e.symm y) g).property

/-- Conjugating a degree-`d` homogeneous endomorphism by a degree-`0` homogeneous linear
equivalence yields a degree-`d` homogeneous endomorphism. -/
theorem isHomogeneous_conj (e : V ≃ₗ[K] V')
    (he : LinearMap.IsHomogeneous e.toLinearMap 𝒜 𝒜' 0)
    {d : γ} {f : End K V} (hf_hom : LinearMap.IsHomogeneous f 𝒜 𝒜 d) :
    LinearMap.IsHomogeneous (e.conj f) 𝒜' 𝒜' d :=
  by simpa [LinearEquiv.conj_apply, zero_add, add_zero] using
    (he.comp hf_hom).comp (isHomogeneous_symm_zero_of_isHomogeneous_zero e he)

/-- Conjugating a homogeneous nilpotent endomorphism by a degree-`0` homogeneous linear equivalence
preserves `Module.End.jordanDegreeType`. -/
theorem jordanDegreeType_conj [FiniteDimensional K V] [FiniteDimensional K V']
    (e : V ≃ₗ[K] V') (he : LinearMap.IsHomogeneous e.toLinearMap 𝒜 𝒜' 0)
    {d : γ} {f : End K V} (hf_hom : LinearMap.IsHomogeneous f 𝒜 𝒜 d)
    (hf_nil : IsNilpotent f)
    (hconj_hom : LinearMap.IsHomogeneous (e.conj f) 𝒜' 𝒜' d :=
      isHomogeneous_conj e he hf_hom)
    (hconj_nil : IsNilpotent (e.conj f) :=
      (IsNilpotent.map_iff e.conjRingEquiv.injective).mpr (by simpa using hf_nil)) :
    jordanDegreeType 𝒜' (e.conj f) hconj_hom hconj_nil = jordanDegreeType 𝒜 f hf_hom hf_nil := by
  obtain ⟨ι, _, c, deg, hc⟩ := exists_homogeneous_jordanChainBasis (𝒜 := 𝒜) hf_hom hf_nil
  have hpow : ∀ (i : ι) (j : ℕ), ((e.conj f) ^ j) (e (c.head i)) = e ((f ^ j) (c.head i)) :=
    fun i j ↦ by induction j with
      | zero => simp
      | succ j ih => simp [pow_succ', mul_apply_eq_comp, ih]
  have hfn : (fun p : Σ i, Fin (c.len i) ↦ ((e.conj f) ^ (p.2 : ℕ)) (e (c.head p.1))) =
      e.toLinearMap ∘ fun p : Σ i, Fin (c.len i) ↦ (f ^ (p.2 : ℕ)) (c.head p.1) :=
    funext fun p ↦ hpow p.1 p.2
  let c' : (e.conj f).JordanChainBasis ι :=
    { len := c.len, head := fun i ↦ e (c.head i), len_pos := c.len_pos
      pow_len_apply_head := fun i ↦ by rw [hpow, c.pow_len_apply_head, map_zero]
      linearIndependent := by rw [hfn]; exact c.linearIndependent.map' e.toLinearMap e.ker
      span_eq_top := by
        rw [hfn, Set.range_comp, ← Submodule.map_span, c.span_eq_top, Submodule.map_top, e.range] }
  have hc' : c'.IsHomogeneous 𝒜' deg := fun i ↦ by simpa using he.map_mem (hc i)
  rw [c'.jordanDegreeType_eq hc' hconj_hom hconj_nil, c.jordanDegreeType_eq hc hf_hom hf_nil]; rfl

/-- Graded invariance of `Module.End.jordanDegreeType` under any degree-`0` graded linear
equivalence intertwining `f` and `f'`. -/
theorem jordanDegreeType_eq_of_graded_equiv [FiniteDimensional K V] [FiniteDimensional K V']
    (e : V ≃ₗ[K] V') (he : ∀ g, (𝒜 g).map e.toLinearMap = 𝒜' g)
    {d : γ} {f : End K V} {f' : End K V'}
    (hf_hom : LinearMap.IsHomogeneous f 𝒜 𝒜 d) (hf_nil : IsNilpotent f)
    (hf'_hom : LinearMap.IsHomogeneous f' 𝒜' 𝒜' d) (hf'_nil : IsNilpotent f')
    (hinter : ∀ x, e (f x) = f' (e x)) :
    jordanDegreeType 𝒜' f' hf'_hom hf'_nil = jordanDegreeType 𝒜 f hf_hom hf_nil := by
  have he_hom : LinearMap.IsHomogeneous e.toLinearMap 𝒜 𝒜' 0 :=
    LinearMap.isHomogeneous_def.mpr fun g _ hx ↦ by
      rw [add_zero, ← he g]; exact Submodule.mem_map_of_mem hx
  have hconj : e.conj f = f' := by
    ext y; rw [LinearEquiv.conj_apply_apply, hinter, e.apply_symm_apply]
  subst hconj
  exact jordanDegreeType_conj e he_hom hf_hom hf_nil (isHomogeneous_conj e he_hom hf_hom)
    ((IsNilpotent.map_iff e.conjRingEquiv.injective).mpr (by simpa using hf_nil))

end Invariance

end ExistenceAndJordanDegreeType

section Witnesses

/-- Weight-indexed coordinate grading on `Fin 3 → ℚ`. -/
@[expose] noncomputable def witnessGrading (w : Fin 3 → ℕ) : ℕ → Submodule ℚ (Fin 3 → ℚ) :=
  fun n ↦ span ℚ (Set.range fun i : {i : Fin 3 // w i = n} ↦ Pi.single i.val (1 : ℚ))

/-- Any weight-indexed coordinate grading on `Fin 3 → ℚ` is an internal direct sum. -/
theorem witnessGrading_isInternal (w : Fin 3 → ℕ) : DirectSum.IsInternal (witnessGrading w) := by
  have hEq : witnessGrading w = fun n ↦ span ℚ (Pi.basisFun ℚ (Fin 3) '' {i | w i = n}) := by
    funext n; refine congrArg (span ℚ) (Set.ext fun x ↦
      ⟨fun ⟨⟨i, hi⟩, hx⟩ ↦ ⟨i, hi, by simpa using hx⟩,
        fun ⟨i, hi, hx⟩ ↦ ⟨⟨i, hi⟩, by simpa using hx⟩⟩)
  rw [hEq]; exact (Pi.basisFun ℚ (Fin 3)).isInternal_span_image_fiber w

private theorem mem_witnessGrading (w : Fin 3 → ℕ) (i : Fin 3) :
    Pi.single i (1 : ℚ) ∈ witnessGrading w (w i) := subset_span ⟨⟨i, rfl⟩, rfl⟩

/-- First 3-dimensional `ℕ`-graded `ℚ`-vector space (`dim V₀ = 1, dim V₁ = 2`). -/
@[expose] noncomputable def witnessGradingA : ℕ → Submodule ℚ (Fin 3 → ℚ) :=
  witnessGrading ![0, 1, 1]

/-- Internal direct-sum decomposition for `witnessGradingA`. -/
noncomputable scoped instance instDecompositionWitnessGradingA :
    DirectSum.Decomposition witnessGradingA :=
  (witnessGrading_isInternal ![0, 1, 1]).chooseDecomposition

/-- Second 3-dimensional `ℕ`-graded `ℚ`-vector space (`dim V₀ = 1, dim V₁ = 1, dim V₂ = 1`). -/
@[expose] noncomputable def witnessGradingB : ℕ → Submodule ℚ (Fin 3 → ℚ) :=
  witnessGrading ![0, 1, 2]

/-- Internal direct-sum decomposition for `witnessGradingB`. -/
noncomputable scoped instance instDecompositionWitnessGradingB :
    DirectSum.Decomposition witnessGradingB :=
  (witnessGrading_isInternal ![0, 1, 2]).chooseDecomposition

/-- Grading on `Fin 3 → ℚ` with degrees `![0, 1, 0]` for the pre-Jordan chain witness. -/
@[expose] noncomputable def witnessGradingPre : ℕ → Submodule ℚ (Fin 3 → ℚ) :=
  witnessGrading ![0, 1, 0]

/-- Internal direct-sum decomposition for `witnessGradingPre`. -/
noncomputable scoped instance instDecompositionWitnessGradingPre :
    DirectSum.Decomposition witnessGradingPre :=
  (witnessGrading_isInternal ![0, 1, 0]).chooseDecomposition

/-- Nilpotent endomorphism `e₀ ↦ e₁, e₁ ↦ 0, e₂ ↦ 0` on `Fin 3 → ℚ`. -/
@[expose] def witnessEndA : End ℚ (Fin 3 → ℚ) where
  toFun x j := if j = 1 then x 0 else 0
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp

/-- Nilpotent endomorphism `e₀ ↦ 0, e₁ ↦ e₂, e₂ ↦ 0` on `Fin 3 → ℚ`. -/
@[expose] def witnessEndB : End ℚ (Fin 3 → ℚ) where
  toFun x j := if j = 2 then x 1 else 0
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp

@[simp] theorem witnessEndA_apply (x : Fin 3 → ℚ) (j : Fin 3) :
    witnessEndA x j = if j = 1 then x 0 else 0 := rfl

@[simp] theorem witnessEndB_apply (x : Fin 3 → ℚ) (j : Fin 3) :
    witnessEndB x j = if j = 2 then x 1 else 0 := rfl

/-- `witnessEndA` is nilpotent (`witnessEndA ^ 2 = 0`). -/
theorem isNilpotent_witnessEndA : IsNilpotent witnessEndA :=
  ⟨2, by ext x i; fin_cases i <;> simp [sq]⟩

/-- `witnessEndB` is nilpotent (`witnessEndB ^ 2 = 0`). -/
theorem isNilpotent_witnessEndB : IsNilpotent witnessEndB :=
  ⟨2, by ext x i; fin_cases i <;> simp [sq]⟩

private theorem isHomogeneous_witness (f : End ℚ (Fin 3 → ℚ)) (w : Fin 3 → ℕ)
    (hf0 : f (Pi.single 0 1) ∈ witnessGrading w (w 0 + 1))
    (hf1 : f (Pi.single 1 1) ∈ witnessGrading w (w 1 + 1))
    (hf2 : f (Pi.single 2 1) ∈ witnessGrading w (w 2 + 1)) :
    LinearMap.IsHomogeneous f (witnessGrading w) (witnessGrading w) 1 := by
  rw [LinearMap.isHomogeneous_def]; intro n x hx
  refine Submodule.span_induction ?_ (by rw [map_zero]; exact zero_mem _)
    (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact add_mem h1 h2)
    (fun _ _ _ h1 ↦ by rw [map_smul]; exact smul_mem _ _ h1) hx
  rintro _ ⟨⟨i, rfl⟩, rfl⟩; fin_cases i; exacts [hf0, hf1, hf2]

private theorem isHomogeneous_witnessEndA_of {w : Fin 3 → ℕ} (h01 : w 0 + 1 = w 1) :
    LinearMap.IsHomogeneous witnessEndA (witnessGrading w) (witnessGrading w) 1 :=
  isHomogeneous_witness witnessEndA w
    (by rw [show witnessEndA (Pi.single 0 1) = Pi.single 1 1 by ext j; fin_cases j <;> simp, h01]
        exact mem_witnessGrading w 1)
    (by rw [show witnessEndA (Pi.single 1 1) = 0 by ext j; fin_cases j <;> simp]; exact zero_mem _)
    (by rw [show witnessEndA (Pi.single 2 1) = 0 by ext j; fin_cases j <;> simp]; exact zero_mem _)

/-- `witnessEndA` is homogeneous of degree `1` with respect to `witnessGradingA`. -/
theorem isHomogeneous_witnessEndA :
    LinearMap.IsHomogeneous witnessEndA witnessGradingA witnessGradingA 1 :=
  isHomogeneous_witnessEndA_of rfl

/-- `witnessEndA` is also homogeneous of degree `1` with respect to `witnessGradingPre`. -/
theorem isHomogeneous_witnessEndA_pre :
    LinearMap.IsHomogeneous witnessEndA witnessGradingPre witnessGradingPre 1 :=
  isHomogeneous_witnessEndA_of rfl

/-- `witnessEndB` is homogeneous of degree `1` with respect to `witnessGradingB`. -/
theorem isHomogeneous_witnessEndB :
    LinearMap.IsHomogeneous witnessEndB witnessGradingB witnessGradingB 1 :=
  isHomogeneous_witness witnessEndB ![0, 1, 2]
    (by rw [show witnessEndB (Pi.single 0 1) = 0 by ext j; fin_cases j <;> simp]; exact zero_mem _)
    (by rw [show witnessEndB (Pi.single 1 1) = Pi.single 2 1 by ext j; fin_cases j <;> simp]
        exact mem_witnessGrading ![0, 1, 2] 2)
    (by rw [show witnessEndB (Pi.single 2 1) = 0 by ext j; fin_cases j <;> simp]; exact zero_mem _)

private def witnessIdxEquiv : (Σ i : Fin 2, Fin (![2, 1] i)) ≃ Fin 3 where
  toFun p := if p.1 = 0 then (if (p.2 : ℕ) = 0 then 0 else 1) else 2
  invFun k := if k = 0 then ⟨0, ⟨0, by simp⟩⟩
    else if k = 1 then ⟨0, ⟨1, by simp⟩⟩ else ⟨1, ⟨0, by simp⟩⟩
  left_inv := by rintro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl
  right_inv := by intro k; fin_cases k <;> rfl

private theorem witness_basis_fin3 {f : End ℚ (Fin 3 → ℚ)} {h : Fin 2 → Fin 3 → ℚ}
    (e : Fin 3 ≃ Fin 3) (h00 : h 0 = Pi.single (e 0) 1) (h01 : f (h 0) = Pi.single (e 1) 1)
    (h10 : h 1 = Pi.single (e 2) 1) :
    LinearIndependent ℚ (fun p : Σ i : Fin 2, Fin (![2, 1] i) ↦ (f ^ (p.2 : ℕ)) (h p.1)) ∧
      span ℚ (Set.range fun p : Σ i : Fin 2, Fin (![2, 1] i) ↦ (f ^ (p.2 : ℕ)) (h p.1)) = ⊤ := by
  have hfn : (fun p : Σ i : Fin 2, Fin (![2, 1] i) ↦ (f ^ (p.2 : ℕ)) (h p.1)) =
      (Pi.basisFun ℚ (Fin 3)) ∘ ⇑(witnessIdxEquiv.trans e) := by
    ext ⟨i, j⟩ x; fin_cases i <;> fin_cases j
    · simp [witnessIdxEquiv, Module.End.one_eq_id, h00]
    · simp [witnessIdxEquiv, h01]
    · simp [witnessIdxEquiv, Module.End.one_eq_id, h10]
  rw [hfn]
  exact ⟨(Pi.basisFun ℚ (Fin 3)).linearIndependent.comp _ (witnessIdxEquiv.trans e).injective,
    by rw [EquivLike.range_comp _ (witnessIdxEquiv.trans e), (Pi.basisFun ℚ (Fin 3)).span_eq]⟩

/-- Explicit homogeneous `JordanChainBasis` for `witnessEndA` of type `{(2, 0), (1, 1)}`. -/
noncomputable def witnessJordanA : witnessEndA.JordanChainBasis (Fin 2) :=
  let hb := witness_basis_fin3 (f := witnessEndA)
    (h := fun i ↦ if i = 0 then Pi.single 0 1 else Pi.single 2 1) (.refl (Fin 3))
    rfl (by ext j; fin_cases j <;> simp) rfl
  { len := ![2, 1], head := fun i ↦ if i = 0 then Pi.single 0 1 else Pi.single 2 1
    len_pos := fun i ↦ by fin_cases i <;> simp
    pow_len_apply_head := fun i ↦ by fin_cases i <;> ext j <;> fin_cases j <;> simp [sq]
    linearIndependent := hb.1, span_eq_top := hb.2 }

/-- Explicit homogeneous `JordanChainBasis` for `witnessEndB` of type `{(2, 1), (1, 0)}`. -/
noncomputable def witnessJordanB : witnessEndB.JordanChainBasis (Fin 2) :=
  let e : Fin 3 ≃ Fin 3 :=
    { toFun := ![1, 2, 0], invFun := ![2, 0, 1]
      left_inv := fun k ↦ by fin_cases k <;> rfl
      right_inv := fun k ↦ by fin_cases k <;> rfl }
  let hb := witness_basis_fin3 (f := witnessEndB)
    (h := fun i ↦ if i = 0 then Pi.single 1 1 else Pi.single 0 1) e
    rfl (by ext j; fin_cases j <;> simp [e]) rfl
  { len := ![2, 1], head := fun i ↦ if i = 0 then Pi.single 1 1 else Pi.single 0 1
    len_pos := fun i ↦ by fin_cases i <;> simp
    pow_len_apply_head := fun i ↦ by fin_cases i <;> ext j <;> fin_cases j <;> simp [sq]
    linearIndependent := hb.1, span_eq_top := hb.2 }

/-- `witnessEndA` and `witnessEndB` have the exact same Jordan partition `(2, 1)` (`{2, 1}`). -/
theorem witnessEndA_witnessEndB_same_jordanPartition :
    (witnessEndA.jordanPartition isNilpotent_witnessEndA).parts = {2, 1} ∧
    (witnessEndB.jordanPartition isNilpotent_witnessEndB).parts = {2, 1} := by
  rw [witnessJordanA.jordanPartition_eq isNilpotent_witnessEndA,
    witnessJordanB.jordanPartition_eq isNilpotent_witnessEndB]
  have hA : witnessJordanA.len = ![2, 1] := rfl; have hB : witnessJordanB.len = ![2, 1] := rfl
  simp [JordanChainBasis.partition_parts, hA, hB, Fin.univ_succ]

/-- `witnessEndA` and `witnessEndB` have distinct Jordan degree types (`{(2, 0), (1, 1)}` versus
`{(2, 1), (1, 0)}`), proving `jordanDegreeType` is strictly finer than `jordanPartition`. -/
theorem witnessEndA_witnessEndB_distinct_jordanDegreeType :
    jordanDegreeType witnessGradingA witnessEndA isHomogeneous_witnessEndA
      isNilpotent_witnessEndA = {(2, 0), (1, 1)} ∧
    jordanDegreeType witnessGradingB witnessEndB isHomogeneous_witnessEndB
      isNilpotent_witnessEndB = {(2, 1), (1, 0)} ∧
    jordanDegreeType witnessGradingA witnessEndA isHomogeneous_witnessEndA
      isNilpotent_witnessEndA ≠
    jordanDegreeType witnessGradingB witnessEndB isHomogeneous_witnessEndB
      isNilpotent_witnessEndB := by
  have hA_hom : witnessJordanA.IsHomogeneous witnessGradingA ![0, 1] := fun i ↦ by
    fin_cases i; exacts [mem_witnessGrading ![0, 1, 1] 0, mem_witnessGrading ![0, 1, 1] 2]
  have hB_hom : witnessJordanB.IsHomogeneous witnessGradingB ![1, 0] := fun i ↦ by
    fin_cases i; exacts [mem_witnessGrading ![0, 1, 2] 1, mem_witnessGrading ![0, 1, 2] 0]
  rw [witnessJordanA.jordanDegreeType_eq hA_hom isHomogeneous_witnessEndA isNilpotent_witnessEndA,
    witnessJordanB.jordanDegreeType_eq hB_hom isHomogeneous_witnessEndB isNilpotent_witnessEndB]
  have hlenA : witnessJordanA.len = ![2, 1] := rfl; have hlenB : witnessJordanB.len = ![2, 1] := rfl
  have hA : witnessJordanA.degreeType ![0, 1] = {(2, 0), (1, 1)} := by
    simp [JordanChainBasis.degreeType, hlenA, Fin.univ_succ]
  have hB : witnessJordanB.degreeType ![1, 0] = {(2, 1), (1, 0)} := by
    simp [JordanChainBasis.degreeType, hlenB, Fin.univ_succ]
  refine ⟨hA, hB, fun heq ↦ ?_⟩; rw [hA, hB] at heq
  have hmem : ((2, 0) : ℕ × ℕ) ∈ ({(2, 1), (1, 0)} : Multiset (ℕ × ℕ)) := heq ▸ by simp
  simp at hmem

private theorem witnessPreJordan_basis {h : Fin 2 → Fin 3 → ℚ}
    (hh : h = fun i ↦ if i = 0 then Pi.single 0 1 else Pi.single 2 1 + Pi.single 0 1) :
    LinearIndependent ℚ (fun p : Σ i : Fin 2, Fin (![2, 1] i) ↦
      (witnessEndA ^ (p.2 : ℕ)) (h p.1)) ∧
    span ℚ (Set.range fun p : Σ i : Fin 2, Fin (![2, 1] i) ↦
      (witnessEndA ^ (p.2 : ℕ)) (h p.1)) = ⊤ := by
  subst hh
  let T : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ) :=
    { toFun x := ![x 0 + x 2, x 1, x 2], invFun y := ![y 0 - y 2, y 1, y 2]
      map_add' x y := by ext j; fin_cases j <;> simp; ring
      map_smul' c x := by ext j; fin_cases j <;> simp; ring
      left_inv x := by ext j; fin_cases j <;> simp
      right_inv y := by ext j; fin_cases j <;> simp }
  have hfn : (fun p : Σ i : Fin 2, Fin (![2, 1] i) ↦ (witnessEndA ^ (p.2 : ℕ))
      (if p.1 = 0 then Pi.single 0 1 else Pi.single 2 1 + Pi.single 0 1 : Fin 3 → ℚ)) =
      T.toLinearMap ∘ (Pi.basisFun ℚ (Fin 3)) ∘ witnessIdxEquiv := by
    ext ⟨i, j⟩ k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [T, witnessIdxEquiv]
  rw [hfn, Set.range_comp, EquivLike.range_comp, ← Submodule.map_span,
    (Pi.basisFun ℚ (Fin 3)).span_eq, Submodule.map_top, LinearEquiv.range]
  exact ⟨((Pi.basisFun ℚ (Fin 3)).linearIndependent.comp _ witnessIdxEquiv.injective).map'
    T.toLinearMap (LinearEquiv.ker T), rfl⟩

/-- Concrete homogeneous `PreJordanChainBasis` witness for `witnessEndA` whose second chain head
`e₂ + e₀` satisfies `(witnessEndA ^ 1) (e₂ + e₀) = e₁ ≠ 0` yet upgrades cleanly to a genuine
homogeneous `JordanChainBasis`. -/
noncomputable def witnessPreJordan : witnessEndA.PreJordanChainBasis (Fin 2) :=
  let h : Fin 2 → Fin 3 → ℚ :=
    fun i ↦ if i = 0 then Pi.single 0 1 else Pi.single 2 1 + Pi.single 0 1
  let hb := witnessPreJordan_basis (h := h) rfl
  { len := ![2, 1], head := h
    len_pos := fun i ↦ by fin_cases i <;> simp
    pow_len_apply_head_mem := fun i ↦ by
      fin_cases i
      · have hz : (witnessEndA ^ 2) (Pi.single 0 1) = 0 := by ext j; fin_cases j <;> simp [sq]
        change (witnessEndA ^ 2) (Pi.single 0 1) ∈ _; rw [hz]; exact zero_mem _
      · refine subset_span ⟨0, ⟨1, by simp⟩, le_rfl, ?_⟩; ext j; fin_cases j <;> simp [h]
    linearIndependent := hb.1, span_eq_top := hb.2 }

/-- `witnessPreJordan` has nonzero chain tail `(witnessEndA ^ len 1) (head 1) ≠ 0`, yet its
homogeneous upgrade `(hc.toJordanChainBasis ...)` has vanishing chain tails and the same
`degreeType`. -/
theorem witnessPreJordan_nonzero_tail_and_upgrade :
    (witnessEndA ^ witnessPreJordan.len 1) (witnessPreJordan.head 1) ≠ 0 ∧
    witnessPreJordan.IsHomogeneous witnessGradingPre (fun _ ↦ 0) ∧
    ∀ hc : witnessPreJordan.IsHomogeneous witnessGradingPre (fun _ ↦ 0),
      (hc.toJordanChainBasis isHomogeneous_witnessEndA_pre).IsHomogeneous witnessGradingPre
        (fun _ ↦ 0) ∧
      (∀ i, (witnessEndA ^ (hc.toJordanChainBasis isHomogeneous_witnessEndA_pre).len i)
        ((hc.toJordanChainBasis isHomogeneous_witnessEndA_pre).head i) = 0) ∧
      (hc.toJordanChainBasis isHomogeneous_witnessEndA_pre).degreeType (fun _ ↦ 0) =
        witnessPreJordan.degreeType (fun _ ↦ 0) := by
  have hne : (witnessEndA ^ witnessPreJordan.len 1) (witnessPreJordan.head 1) ≠ 0 := fun h ↦ by
    have h1 := congrFun h 1; simp [witnessPreJordan] at h1
  have hhom : witnessPreJordan.IsHomogeneous witnessGradingPre (fun _ ↦ 0) := fun i ↦ by
    fin_cases i
    · exact mem_witnessGrading ![0, 1, 0] 0
    · exact add_mem (mem_witnessGrading ![0, 1, 0] 2) (mem_witnessGrading ![0, 1, 0] 0)
  refine ⟨hne, hhom, fun hc ↦ ⟨hc.isHomogeneous_toJordanChainBasis _,
    fun i ↦ (hc.toJordanChainBasis _).pow_len_apply_head i, ?_⟩⟩
  simp [JordanChainBasis.degreeType, PreJordanChainBasis.degreeType]

end Witnesses

end Module.End
