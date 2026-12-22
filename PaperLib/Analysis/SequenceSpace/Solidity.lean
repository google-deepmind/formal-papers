module

public import PaperLib.Analysis.SequenceSpace.Basic

/-!
# Solid, Monotone, and Perfect Sequence Spaces and Köthe–Toeplitz $\alpha$-Duals

This module formalizes solid (normal), monotone, and perfect (Köthe-reflexive) sequence spaces
`SequenceSpace.IsSolidSeqSpace`, `SequenceSpace.IsMonotoneSeqSpace`,
`SequenceSpace.IsPerfectSeqSpace`, and the Köthe–Toeplitz `α`-dual `SequenceSpace.alphaDual`. We
prove the classical implication hierarchy
`IsPerfectSeqSpace X → IsSolidSeqSpace X → IsMonotoneSeqSpace X`, show that every `α`-dual
`alphaDual X` is solid and perfect, and record benchmark witnesses (`MemLInftySeq` is solid and
monotone, whereas `MemConvergentSeq` is not monotone).

## Main declarations

* `SequenceSpace.IsSolidSeqSpace`, `SequenceSpace.IsMonotoneSeqSpace`,
  `SequenceSpace.alphaDual`, `SequenceSpace.IsPerfectSeqSpace`.
* `SequenceSpace.IsSolidSeqSpace.isMonotone`, `SequenceSpace.alphaDual_antitone`,
  `SequenceSpace.subset_alphaDual_alphaDual`, `SequenceSpace.isSolidSeqSpace_alphaDual`,
  `SequenceSpace.IsPerfectSeqSpace.isSolid`, `SequenceSpace.IsPerfectSeqSpace.isMonotone`,
  `SequenceSpace.isPerfectSeqSpace_alphaDual`.
* `SequenceSpace.isSolidSeqSpace_memLInftySeq`,
  `SequenceSpace.not_isMonotoneSeqSpace_memConvergentSeq`.

## References

* Salila Dutta, Saubhagyalaxmi Singh, Sagarika Dash, *Strongly summable Fibonacci Difference
  Geometric Sequences derfined by Orlicz functions*, arXiv:2101.03811 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Topology

namespace SequenceSpace

section SolidityAndDuals

variable {𝕜 : Type*}

/-- A sequence space `X : Set (ℕ → 𝕜)` is *solid* (or *normal*) if `a * x ∈ X` whenever
`x ∈ X` and `‖a k‖ ≤ 1` for all `k`. -/
def IsSolidSeqSpace [NormedRing 𝕜] (X : Set (ℕ → 𝕜)) : Prop :=
  ∀ x ∈ X, ∀ a : ℕ → 𝕜, (∀ k, ‖a k‖ ≤ 1) → (fun k ↦ a k * x k) ∈ X

theorem isSolidSeqSpace_def [NormedRing 𝕜] (X : Set (ℕ → 𝕜)) : IsSolidSeqSpace X ↔
    ∀ x ∈ X, ∀ a : ℕ → 𝕜, (∀ k, ‖a k‖ ≤ 1) → (fun k ↦ a k * x k) ∈ X := Iff.rfl

@[simp, grind =]
theorem isSolidSeqSpace_iff [NormedRing 𝕜] (X : Set (ℕ → 𝕜)) :
    IsSolidSeqSpace X ↔
      ∀ x ∈ X, ∀ a : ℕ → 𝕜, (∀ k, ‖a k‖ ≤ 1) → (fun k ↦ a k * x k) ∈ X := Iff.rfl

/-- A sequence space `X : Set (ℕ → 𝕜)` is *monotone* if it contains every coordinatewise
restriction `k ↦ if k ∈ s then x k else 0` of any `x ∈ X`. -/
def IsMonotoneSeqSpace [Zero 𝕜] (X : Set (ℕ → 𝕜)) : Prop :=
  ∀ x ∈ X, ∀ s : Set ℕ, (fun k ↦ by classical exact if k ∈ s then x k else 0) ∈ X

theorem isMonotoneSeqSpace_def [Zero 𝕜] (X : Set (ℕ → 𝕜)) : IsMonotoneSeqSpace X ↔
    ∀ x ∈ X, ∀ s : Set ℕ, (fun k ↦ by classical exact if k ∈ s then x k else 0) ∈ X := Iff.rfl

@[simp, grind =]
theorem isMonotoneSeqSpace_iff [Zero 𝕜] (X : Set (ℕ → 𝕜)) :
    IsMonotoneSeqSpace X ↔ ∀ x ∈ X, ∀ s : Set ℕ,
      (fun k ↦ by classical exact if k ∈ s then x k else 0) ∈ X := Iff.rfl

/-- Every solid sequence space over a normed ring with `‖1‖ = 1` is monotone. -/
theorem IsSolidSeqSpace.isMonotone [NormedRing 𝕜] [NormOneClass 𝕜] {X : Set (ℕ → 𝕜)}
    (hX : IsSolidSeqSpace X) : IsMonotoneSeqSpace X := by
  intro x hx s
  let a : ℕ → 𝕜 := fun k ↦ by classical exact if k ∈ s then 1 else 0
  have ha : ∀ k, ‖a k‖ ≤ 1 := fun k ↦ by
    classical by_cases hk : k ∈ s <;> simp [a, hk]
  have hprod : (fun k ↦ a k * x k) =
      fun k ↦ by classical exact if k ∈ s then x k else 0 := by
    ext k; classical by_cases hk : k ∈ s <;> simp [a, hk]
  rw [← hprod]; exact hX x hx a ha

/-- The `α`-dual (Köthe–Toeplitz dual) of a sequence set `X : Set (ℕ → 𝕜)`: all sequences `a`
such that `k ↦ a k * x k` is absolutely summable (`MemL1Seq`) for every `x ∈ X`. -/
def alphaDual [NormedField 𝕜] (X : Set (ℕ → 𝕜)) : Set (ℕ → 𝕜) :=
  {a | ∀ x ∈ X, MemL1Seq fun k ↦ a k * x k}

theorem alphaDual_def [NormedField 𝕜] (X : Set (ℕ → 𝕜)) :
    alphaDual X = {a | ∀ x ∈ X, MemL1Seq fun k ↦ a k * x k} := rfl

@[simp, grind =]
theorem mem_alphaDual_iff [NormedField 𝕜] {X : Set (ℕ → 𝕜)} {a : ℕ → 𝕜} :
    a ∈ alphaDual X ↔ ∀ x ∈ X, MemL1Seq fun k ↦ a k * x k := Iff.rfl

/-- Taking the `α`-dual is order-reversing (`X ⊆ Y → Y^α ⊆ X^α`). -/
theorem alphaDual_antitone [NormedField 𝕜] : Antitone (alphaDual (𝕜 := 𝕜)) :=
  fun _ _ hXY _ ha x hx ↦ ha x (hXY hx)

/-- Every sequence space embeds into its second `α`-dual (`X ⊆ X^{αα}`). -/
theorem subset_alphaDual_alphaDual [NormedField 𝕜] (X : Set (ℕ → 𝕜)) :
    X ⊆ alphaDual (alphaDual X) := fun _ hx _ ha ↦ by simpa [mul_comm] using ha _ hx

/-- Every `α`-dual `alphaDual X` is a solid sequence space. -/
theorem isSolidSeqSpace_alphaDual [NormedField 𝕜] (X : Set (ℕ → 𝕜)) :
    IsSolidSeqSpace (alphaDual X) := by
  intro a ha b hb
  rw [mem_alphaDual_iff]; intro x hx
  have hsum : Summable fun k ↦ ‖a k * x k‖ := (memL1Seq_def _).1 (ha x hx)
  rw [memL1Seq_def]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsum
  rw [mul_assoc, norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hb k)

/-- A sequence space `X` is *perfect* (or *Köthe-reflexive*) if `X^{αα} = X`. -/
def IsPerfectSeqSpace [NormedField 𝕜] (X : Set (ℕ → 𝕜)) : Prop := alphaDual (alphaDual X) = X

theorem isPerfectSeqSpace_def [NormedField 𝕜] (X : Set (ℕ → 𝕜)) :
    IsPerfectSeqSpace X ↔ alphaDual (alphaDual X) = X := Iff.rfl

@[simp, grind =]
theorem isPerfectSeqSpace_iff [NormedField 𝕜] (X : Set (ℕ → 𝕜)) :
    IsPerfectSeqSpace X ↔ alphaDual (alphaDual X) = X := Iff.rfl

/-- Every perfect sequence space is solid. -/
theorem IsPerfectSeqSpace.isSolid [NormedField 𝕜] {X : Set (ℕ → 𝕜)}
    (hX : IsPerfectSeqSpace X) : IsSolidSeqSpace X := by
  rw [← hX]; exact isSolidSeqSpace_alphaDual (alphaDual X)

/-- Every perfect sequence space is monotone. -/
theorem IsPerfectSeqSpace.isMonotone [NormedField 𝕜] {X : Set (ℕ → 𝕜)}
    (hX : IsPerfectSeqSpace X) : IsMonotoneSeqSpace X := hX.isSolid.isMonotone

/-- Every `α`-dual `alphaDual X` is a perfect sequence space (`X^{ααα} = X^α`). -/
theorem isPerfectSeqSpace_alphaDual [NormedField 𝕜] (X : Set (ℕ → 𝕜)) :
    IsPerfectSeqSpace (alphaDual X) :=
  Set.Subset.antisymm (alphaDual_antitone (subset_alphaDual_alphaDual X))
    (subset_alphaDual_alphaDual (alphaDual X))

/-! ### Benchmark witnesses -/

/-- Positive witness: `ℓ_∞` over any normed ring is solid (and hence monotone). -/
theorem isSolidSeqSpace_memLInftySeq [NormedRing 𝕜] :
    IsSolidSeqSpace {x : ℕ → 𝕜 | MemLInftySeq x} := by
  intro x hx a ha
  dsimp only [Set.mem_ofPred_eq] at hx ⊢
  rw [memLInftySeq_def] at hx ⊢
  obtain ⟨M, hM⟩ := hx
  refine ⟨max 0 M, ?_⟩
  rintro _ ⟨k, rfl⟩
  dsimp only
  exact (norm_mul_le (a k) (x k)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (ha k)).trans
      ((hM ⟨k, rfl⟩).trans (le_max_right 0 M)))

/-- Negative witness: the space `c` of convergent sequences over any nontrivial Hausdorff
topological ring is not monotone (restricting `constOneSeq` to even indices breaks convergence). -/
theorem not_isMonotoneSeqSpace_memConvergentSeq [Ring 𝕜] [TopologicalSpace 𝕜] [T2Space 𝕜]
    [Nontrivial 𝕜] : ¬ IsMonotoneSeqSpace {x : ℕ → 𝕜 | MemConvergentSeq x} := by
  intro hmono
  have h1 : (constOneSeq : ℕ → 𝕜) ∈ {x : ℕ → 𝕜 | MemConvergentSeq x} := by
    dsimp only [Set.mem_ofPred_eq]
    rw [memConvergentSeq_def]
    exact ⟨1, tendsto_const_nhds.congr fun k ↦ (constOneSeq_apply k).symm⟩
  have hres := hmono constOneSeq h1 {k | Even k}
  dsimp only [Set.mem_ofPred_eq] at hres
  rw [memConvergentSeq_def] at hres
  obtain ⟨l, hl⟩ := hres
  have heven : Tendsto (fun _ : ℕ ↦ (1 : 𝕜)) atTop (𝓝 l) :=
    (hl.comp (f := fun m : ℕ ↦ 2 * m)
      (tendsto_atTop_atTop.2 fun N ↦ ⟨N, fun m hm ↦ by omega⟩)).congr fun m ↦ by
        dsimp only [Function.comp_apply]; classical simp [constOneSeq_apply]
  have hodd : Tendsto (fun _ : ℕ ↦ (0 : 𝕜)) atTop (𝓝 l) :=
    (hl.comp (f := fun m : ℕ ↦ 2 * m + 1)
      (tendsto_atTop_atTop.2 fun N ↦ ⟨N, fun m hm ↦ by omega⟩)).congr fun m ↦ by
        dsimp only [Function.comp_apply]; classical simp
  exact one_ne_zero ((tendsto_nhds_unique heven tendsto_const_nhds).symm.trans
    (tendsto_nhds_unique hodd tendsto_const_nhds))

end SolidityAndDuals

end SequenceSpace
