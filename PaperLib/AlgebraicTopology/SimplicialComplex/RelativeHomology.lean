module

public import PaperLib.AlgebraicTopology.SimplicialComplex.EulerPoincare
public import TauCeti.AlgebraicTopology.SimplicialComplex.Skeleton

/-!
# Relative Simplicial Homology, Vertex Restrictions, and the Relative Euler–Poincaré Formula

This module develops vertex-support restrictions of simplicial precomplexes and relative ordered
simplicial homology of pairs `(K, L)` under standard Lean axioms:

1. **Vertex-support restriction of precomplexes**: `PreAbstractSimplicialComplex.vertexSet`,
   promotion `PreAbstractSimplicialComplex.toVertexComplex` preserving face counts and Euler
   characteristic, and subset restriction `PreAbstractSimplicialComplex.restrictToSet`.
2. **Relative ordered simplicial chains and homology**: `RelativeCell`, `RelativeChain`,
   `relativeChainProj`, `relativeChainInclusion`, `quotientSubcomplexChainEquiv`,
   `relativeBoundary`, `relativeChainProj_comp_boundary`, `relativeBoundary_comp_relativeBoundary`,
   `relativeOrderedChainComplex`, `RelativeSimplicialHomology`,
   `relativeOrderedChainComplexHomologyEquiv`, `relativeBettiNumber`, and `L = ⊥` recovery.
3. **Relative face counts, relative Euler–Poincaré, and 1D connectivity**: `relativeFaceCount`,
   `relativeEulerChar`, `relativeEulerChar_eq_sub`, bounded and `finsum` relative Euler–Poincaré
   formulas, edge-anchored degree-`0` vanishing and `1`-dimensional `β_1` formula, and `Fin 2`
   witnesses for `(D¹, S⁰)` and `(D¹, {0})`.

## Main declarations

- `PreAbstractSimplicialComplex.vertexSet`, `PreAbstractSimplicialComplex.toVertexComplex`,
  `PreAbstractSimplicialComplex.faceCount_toVertexComplex`,
  `PreAbstractSimplicialComplex.eulerChar_toVertexComplex`,
  `PreAbstractSimplicialComplex.restrictToSet`.
- `AbstractSimplicialComplex.RelativeCell`, `AbstractSimplicialComplex.RelativeChain`,
  `AbstractSimplicialComplex.RelativePrevCell`, `AbstractSimplicialComplex.RelativePrevChain`,
  `AbstractSimplicialComplex.relativeChainProj`,
  `AbstractSimplicialComplex.relativeChainInclusion`,
  `AbstractSimplicialComplex.subcomplexChainSubmodule`,
  `AbstractSimplicialComplex.quotientSubcomplexChainEquiv`.
- `AbstractSimplicialComplex.relativeBoundary`,
  `AbstractSimplicialComplex.relativeChainProj_comp_boundary`,
  `AbstractSimplicialComplex.relativeBoundary_comp_relativeBoundary`,
  `AbstractSimplicialComplex.relativeOrderedChainComplex`,
  `AbstractSimplicialComplex.relativeOutBoundary`,
  `AbstractSimplicialComplex.RelativeSimplicialHomology`,
  `AbstractSimplicialComplex.relativeOrderedChainComplexHomologyEquiv`,
  `AbstractSimplicialComplex.relativeBettiNumber`,
  `AbstractSimplicialComplex.relativeSimplicialHomologyBotEquiv`,
  `AbstractSimplicialComplex.relativeBettiNumber_bot`.
- `AbstractSimplicialComplex.relativeFaceCount`, `AbstractSimplicialComplex.relativeEulerChar`,
  `AbstractSimplicialComplex.relativeEulerChar_eq_sub`,
  `AbstractSimplicialComplex.sum_relativeFaceCount_eq_sum_relativeBettiNumber`,
  `AbstractSimplicialComplex.relativeEulerChar_eq_sum_relativeBettiNumber`,
  `AbstractSimplicialComplex.relativeEulerChar_eq_finsum_relativeBettiNumber`,
  `AbstractSimplicialComplex.range_relativeBoundary_zero_eq_top_of_edge_anchored`,
  `AbstractSimplicialComplex.relativeBettiNumber_zero_eq_zero_of_edge_anchored`,
  `AbstractSimplicialComplex.relativeBettiNumber_one_of_oneDim_edge_anchored`,
  `AbstractSimplicialComplex.relativeBettiNumber_one_add_of_oneDim_edge_anchored`.

## References

* Donald Woukeng, *Persistent homology of Morse decomposition in Markov chains based on
  combinatorial multivector fields*, arXiv:2503.22308 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open CategoryTheory

universe u v

/-! ### 1. Vertex-support restriction of simplicial precomplexes -/

namespace PreAbstractSimplicialComplex

section VertexSupport

variable {ι : Type u}

/-- The set of active vertices `{v : ι | {v} ∈ K}` of a simplicial precomplex `K`. -/
def vertexSet (K : PreAbstractSimplicialComplex ι) : Set ι :=
  {v : ι | ({v} : Finset ι) ∈ K}

theorem vertexSet_def (K : PreAbstractSimplicialComplex ι) :
    K.vertexSet = {v : ι | ({v} : Finset ι) ∈ K} := by rfl

@[simp, grind =]
theorem mem_vertexSet_iff {K : PreAbstractSimplicialComplex ι} {v : ι} :
    v ∈ K.vertexSet ↔ ({v} : Finset ι) ∈ K := by rfl

/-- Every element of any face `σ ∈ K` belongs to `K.vertexSet`. -/
theorem vertex_mem_of_mem_face {K : PreAbstractSimplicialComplex ι} {σ : Finset ι} {v : ι}
    (hσ : σ ∈ K) (hv : v ∈ σ) : v ∈ K.vertexSet :=
  K.singleton_mem_of_mem hσ hv

@[simp, grind =]
theorem vertexSet_bot : (⊥ : PreAbstractSimplicialComplex ι).vertexSet = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ h ↦ h

theorem vertexSet_mono {K L : PreAbstractSimplicialComplex ι} (h : K ≤ L) :
    K.vertexSet ⊆ L.vertexSet := fun _ hv ↦ h hv

/-- Canonical promotion of a simplicial precomplex `K` to an `AbstractSimplicialComplex` on its
active vertex subtype `K.vertexSet`. -/
def toVertexComplex (K : PreAbstractSimplicialComplex ι) :
    AbstractSimplicialComplex K.vertexSet where
  faces := {σ : Finset K.vertexSet | σ.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ K}
  isRelLowerSet_faces := fun {_} hσ ↦
    ⟨Finset.map_nonempty.mp (K.isRelLowerSet_faces hσ).1, fun {_} hτσ hτ ↦
      (K.isRelLowerSet_faces hσ).2 (Finset.map_subset_map.mpr hτσ) (Finset.map_nonempty.mpr hτ)⟩
  singleton_mem v := by
    change ({v} : Finset K.vertexSet).map ⟨Subtype.val, Subtype.val_injective⟩ ∈ K
    rw [Finset.map_singleton]; exact v.property

@[simp, grind =]
theorem mem_toVertexComplex_iff {K : PreAbstractSimplicialComplex ι} {σ : Finset K.vertexSet} :
    σ ∈ K.toVertexComplex ↔ σ.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ K := by rfl

/-- If `K` has finitely many faces, then `K.toVertexComplex` also has finitely many faces. -/
theorem finite_faces_toVertexComplex {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite) :
    K.toVertexComplex.faces.Finite :=
  hK.preimage (Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩).injOn

private def faceToVertexComplexEquiv (K : PreAbstractSimplicialComplex ι) :
    TauCeti.SetLike.Face K.toVertexComplex.toPreAbstractSimplicialComplex ≃
      TauCeti.SetLike.Face K := by
  classical
  refine
    { toFun := fun σ ↦ ⟨σ.val.map ⟨Subtype.val, Subtype.val_injective⟩, σ.property⟩
      invFun := fun τ ↦ ⟨τ.val.subtype (· ∈ K.vertexSet), ?_⟩
      left_inv := fun σ ↦ Subtype.ext ?_
      right_inv := fun τ ↦ Subtype.ext ?_ }
  · have heq : (τ.val.subtype (· ∈ K.vertexSet)).map ⟨Subtype.val, Subtype.val_injective⟩ = τ.val :=
      Finset.subtype_map_of_mem fun _ hv ↦ K.vertex_mem_of_mem_face τ.property hv
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_toVertexComplex_iff,
      heq]
    exact τ.property
  · ext ⟨v, hv⟩
    simp only [Finset.mem_subtype, Finset.mem_map, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨⟨w, hw⟩, hwσ, hvw⟩ ↦ by cases hvw; exact hwσ, fun hvσ ↦ ⟨⟨v, hv⟩, hvσ, rfl⟩⟩
  · exact Finset.subtype_map_of_mem fun _ hv ↦ K.vertex_mem_of_mem_face τ.property hv

/-- Promotion to `K.toVertexComplex` preserves `k`-dimensional face counts for all `k : ℕ`. -/
@[simp, grind =]
theorem faceCount_toVertexComplex (K : PreAbstractSimplicialComplex ι) (k : ℕ) :
    K.toVertexComplex.faceCount k = K.faceCount k := by
  classical
  rw [AbstractSimplicialComplex.faceCount_def, faceCount_def, faceCount_def]
  refine Set.ncard_congr (fun σ _ ↦ σ.map ⟨Subtype.val, Subtype.val_injective⟩) ?_ ?_ ?_
  · rintro σ ⟨hσ, hc⟩; exact ⟨hσ, (Finset.card_map _).trans hc⟩
  · rintro _ _ _ _ h; exact Finset.map_injective _ h
  · rintro τ ⟨hτ, hc⟩
    have heq : (τ.subtype (· ∈ K.vertexSet)).map ⟨Subtype.val, Subtype.val_injective⟩ = τ :=
      Finset.subtype_map_of_mem fun _ hv ↦ K.vertex_mem_of_mem_face hτ hv
    refine ⟨τ.subtype (· ∈ K.vertexSet), ⟨?_, ?_⟩, heq⟩
    · rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_toVertexComplex_iff,
        heq]
      exact hτ
    · have hcard := congrArg Finset.card heq
      rwa [Finset.card_map, hc] at hcard

/-- Promotion to `K.toVertexComplex` preserves the combinatorial Euler characteristic. -/
@[simp, grind =]
theorem eulerChar_toVertexComplex (K : PreAbstractSimplicialComplex ι) :
    K.toVertexComplex.eulerChar = K.eulerChar := by
  rw [AbstractSimplicialComplex.eulerChar_def, eulerChar_def, eulerChar_def,
    ← finsum_comp_equiv (faceToVertexComplexEquiv K)]
  refine finsum_congr fun σ ↦ ?_
  have hcard : ((faceToVertexComplexEquiv K) σ).val.card = σ.val.card := Finset.card_map _
  rw [hcard]

/-- Restriction of a simplicial precomplex `L` on `ι` to a vertex subset `S : Set ι`. -/
def restrictToSet (L : PreAbstractSimplicialComplex ι) (S : Set ι) :
    PreAbstractSimplicialComplex S where
  faces := {σ : Finset S | σ.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ L}
  isRelLowerSet_faces := fun {_} hσ ↦
    ⟨Finset.map_nonempty.mp (L.isRelLowerSet_faces hσ).1, fun {_} hτσ hτ ↦
      (L.isRelLowerSet_faces hσ).2 (Finset.map_subset_map.mpr hτσ) (Finset.map_nonempty.mpr hτ)⟩

@[simp, grind =]
theorem mem_restrictToSet_iff {L : PreAbstractSimplicialComplex ι} {S : Set ι} {σ : Finset S} :
    σ ∈ L.restrictToSet S ↔ σ.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ L := by rfl

/-- Vertex-subset restriction is monotone in the ambient precomplex `L`. -/
theorem restrictToSet_mono {L₁ L₂ : PreAbstractSimplicialComplex ι} (S : Set ι) (h : L₁ ≤ L₂) :
    L₁.restrictToSet S ≤ L₂.restrictToSet S := fun _ hσ ↦ h hσ

@[simp, grind =]
theorem restrictToSet_bot (S : Set ι) :
    (⊥ : PreAbstractSimplicialComplex ι).restrictToSet S = ⊥ :=
  SetLike.ext fun _ ↦ Iff.rfl

/-- `L.restrictToSet S` is void (`⊥`) if and only if `S` contains no active vertex of `L`. -/
@[simp, grind =]
theorem restrictToSet_eq_bot_iff {L : PreAbstractSimplicialComplex ι} {S : Set ι} :
    L.restrictToSet S = ⊥ ↔ ∀ v ∈ S, ({v} : Finset ι) ∉ L := by
  constructor
  · intro h v hvS hvL
    have hmem : ({⟨v, hvS⟩} : Finset S) ∈ L.restrictToSet S := by
      rw [mem_restrictToSet_iff, Finset.map_singleton]; exact hvL
    rw [h] at hmem; exact hmem
  · intro h
    refine SetLike.ext fun σ ↦ ⟨fun hσ ↦ False.elim ?_, False.elim⟩
    obtain ⟨v, hvσ⟩ := ((L.restrictToSet S).isRelLowerSet_faces hσ).1
    exact h v.val v.property (L.singleton_mem_of_mem hσ (Finset.mem_map_of_mem _ hvσ))

/-- If `L` has finitely many faces, so does `L.restrictToSet S`. -/
theorem finite_faces_restrictToSet {L : PreAbstractSimplicialComplex ι} (S : Set ι)
    (hL : L.faces.Finite) : (L.restrictToSet S).faces.Finite :=
  hL.preimage (Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩).injOn

end VertexSupport

end PreAbstractSimplicialComplex

/-! ### 2. Relative ordered simplicial chains and relative homology -/

namespace AbstractSimplicialComplex

section RelativeChains

variable {ι : Type u}

/-- The `n`-dimensional cells of `K` outside a precomplex `L`: `n`-cells `c` with `c.1.1 ∉ L`. -/
abbrev RelativeCell (K : AbstractSimplicialComplex ι) (L : PreAbstractSimplicialComplex ι)
    (n : ℕ) : Type u :=
  {c : K.RealizationCell n // c.val.val ∉ L}

/-- Relative cells with the same underlying vertex finset are equal. -/
theorem RelativeCell.ext {K : AbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex ι}
    {n : ℕ} {c d : K.RelativeCell L n} (h : c.val.val.val = d.val.val.val) : c = d :=
  Subtype.ext (RealizationCell.ext h)

/-- Relative ordered `n`-chains `C_n(K, L; R)` with coefficients in a semiring `R`. -/
abbrev RelativeChain (K : AbstractSimplicialComplex ι) (L : PreAbstractSimplicialComplex ι)
    (R : Type v) [Semiring R] (n : ℕ) : Type (max u v) :=
  K.RelativeCell L n →₀ R

/-- Target cell index family for the outgoing relative boundary in degree `n`: empty in degree `0`
and `K.RelativeCell L (n - 1)` in positive degrees. -/
@[expose] def RelativePrevCell (K : AbstractSimplicialComplex ι)
    (L : PreAbstractSimplicialComplex ι) : ℕ → Type u
  | 0 => PEmpty.{u + 1}
  | n + 1 => K.RelativeCell L n

/-- Target module family for the outgoing relative boundary in degree `n`. -/
abbrev RelativePrevChain (K : AbstractSimplicialComplex ι) (L : PreAbstractSimplicialComplex ι)
    (R : Type v) [Semiring R] (n : ℕ) : Type (max u v) :=
  K.RelativePrevCell L n →₀ R

/-- Canonical `R`-linear projection `C_n(K; R) →ₗ[R] C_n(K, L; R)` restricting support to cells
outside `L`. -/
def relativeChainProj (K : AbstractSimplicialComplex ι) (L : PreAbstractSimplicialComplex ι)
    (R : Type v) [Semiring R] (n : ℕ) :
    (K.RealizationCell n →₀ R) →ₗ[R] K.RelativeChain L R n where
  toFun f := f.subtypeDomain (fun c ↦ c.val.val ∉ L)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp, grind =]
theorem relativeChainProj_apply (K : AbstractSimplicialComplex ι)
    (L : PreAbstractSimplicialComplex ι) (R : Type v) [Semiring R] (n : ℕ)
    (f : K.RealizationCell n →₀ R) (c : K.RelativeCell L n) :
    K.relativeChainProj L R n f c = f c.val := by rfl

theorem relativeChainProj_single_of_notMem (K : AbstractSimplicialComplex ι)
    (L : PreAbstractSimplicialComplex ι) (R : Type v) [Semiring R] (n : ℕ)
    (c : K.RealizationCell n) (hc : c.val.val ∉ L) (r : R) :
    K.relativeChainProj L R n (Finsupp.single c r) = Finsupp.single ⟨c, hc⟩ r := by
  classical
  ext ⟨d, hd⟩
  rw [relativeChainProj_apply]
  by_cases hcd : c = d
  · subst hcd; simp
  · have hne : (⟨c, hc⟩ : K.RelativeCell L n) ≠ ⟨d, hd⟩ := fun h ↦ hcd (congrArg Subtype.val h)
    simp [hcd, hne]

@[simp, grind =]
theorem relativeChainProj_single_of_mem (K : AbstractSimplicialComplex ι)
    (L : PreAbstractSimplicialComplex ι) (R : Type v) [Semiring R] (n : ℕ)
    (c : K.RealizationCell n) (hc : c.val.val ∈ L) (r : R) :
    K.relativeChainProj L R n (Finsupp.single c r) = 0 := by
  classical
  ext ⟨d, hd⟩
  rw [relativeChainProj_apply, FunLike.coe_zero, Pi.zero_apply]
  have hcd : c ≠ d := fun h ↦ hd (h ▸ hc)
  simp [hcd]

/-- Canonical `R`-linear section `C_n(K, L; R) →ₗ[R] C_n(K; R)` extending relative chains by zero
on cells in `L`. -/
def relativeChainInclusion (K : AbstractSimplicialComplex ι) (L : PreAbstractSimplicialComplex ι)
    (R : Type v) [Semiring R] (n : ℕ) :
    K.RelativeChain L R n →ₗ[R] (K.RealizationCell n →₀ R) :=
  Finsupp.lmapDomain R R Subtype.val

theorem relativeChainInclusion_def (K : AbstractSimplicialComplex ι)
    (L : PreAbstractSimplicialComplex ι) (R : Type v) [Semiring R] (n : ℕ) :
    K.relativeChainInclusion L R n = Finsupp.lmapDomain R R Subtype.val := by rfl

@[simp, grind =]
theorem relativeChainInclusion_single (K : AbstractSimplicialComplex ι)
    (L : PreAbstractSimplicialComplex ι) (R : Type v) [Semiring R] (n : ℕ)
    (c : K.RelativeCell L n) (r : R) :
    K.relativeChainInclusion L R n (Finsupp.single c r) = Finsupp.single c.val r :=
  Finsupp.mapDomain_single

@[simp, grind =]
theorem relativeChainInclusion_apply_coe (K : AbstractSimplicialComplex ι)
    (L : PreAbstractSimplicialComplex ι) (R : Type v) [Semiring R] (n : ℕ)
    (g : K.RelativeChain L R n) (c : K.RelativeCell L n) :
    K.relativeChainInclusion L R n g c.val = g c := by
  classical
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ih1 ih2 => simp [ih1, ih2]
  | single d r =>
    rw [relativeChainInclusion_single]
    by_cases hdc : d = c
    · subst hdc; simp
    · have hne : d.val ≠ c.val := fun h ↦ hdc (Subtype.ext h)
      simp [hdc, hne]

/-- `relativeChainInclusion` is a right inverse to `relativeChainProj`. -/
@[simp, grind =]
theorem relativeChainProj_comp_inclusion (K : AbstractSimplicialComplex ι)
    (L : PreAbstractSimplicialComplex ι) (R : Type v) [Semiring R] (n : ℕ) :
    (K.relativeChainProj L R n).comp (K.relativeChainInclusion L R n) = LinearMap.id :=
  LinearMap.ext fun g ↦ Finsupp.ext fun c ↦ by simp

@[simp, grind =]
theorem relativeChainProj_inclusion_apply (K : AbstractSimplicialComplex ι)
    (L : PreAbstractSimplicialComplex ι) (R : Type v) [Semiring R] (n : ℕ)
    (g : K.RelativeChain L R n) :
    K.relativeChainProj L R n (K.relativeChainInclusion L R n g) = g :=
  DFunLike.congr_fun (K.relativeChainProj_comp_inclusion L R n) g

/-- The canonical chain projection `relativeChainProj` is surjective in every degree. -/
theorem relativeChainProj_surjective (K : AbstractSimplicialComplex ι)
    (L : PreAbstractSimplicialComplex ι) (R : Type v) [Semiring R] (n : ℕ) :
    Function.Surjective (K.relativeChainProj L R n) :=
  Function.RightInverse.surjective (K.relativeChainProj_inclusion_apply L R n)

/-- The `R`-submodule of `n`-chains of `K` spanned by cells belonging to `L`. -/
def subcomplexChainSubmodule (K : AbstractSimplicialComplex ι)
    (L : PreAbstractSimplicialComplex ι) (R : Type v) [Semiring R] (n : ℕ) :
    Submodule R (K.RealizationCell n →₀ R) :=
  Submodule.span R {x | ∃ (c : K.RealizationCell n) (_ : c.val.val ∈ L) (r : R),
    Finsupp.single c r = x}

theorem subcomplexChainSubmodule_def (K : AbstractSimplicialComplex ι)
    (L : PreAbstractSimplicialComplex ι) (R : Type v) [Semiring R] (n : ℕ) :
    K.subcomplexChainSubmodule L R n =
      Submodule.span R {x | ∃ (c : K.RealizationCell n) (_ : c.val.val ∈ L) (r : R),
        Finsupp.single c r = x} := by rfl

/-- The kernel of `relativeChainProj` coincides with `subcomplexChainSubmodule`. -/
theorem ker_relativeChainProj_eq_subcomplexChainSubmodule (K : AbstractSimplicialComplex ι)
    (L : PreAbstractSimplicialComplex ι) (R : Type v) [Semiring R] (n : ℕ) :
    LinearMap.ker (K.relativeChainProj L R n) = K.subcomplexChainSubmodule L R n := by
  apply le_antisymm
  · intro f hf
    rw [LinearMap.mem_ker] at hf
    rw [← f.sum_single]
    refine Submodule.sum_mem _ fun c hc ↦ ?_
    have hcL : c.val.val ∈ L := by
      by_contra hcnot
      have h0 : f c = 0 := by simpa using congrArg (fun g ↦ g ⟨c, hcnot⟩) hf
      exact (Finsupp.mem_support_iff.mp hc) h0
    exact Submodule.subset_span ⟨c, hcL, f c, rfl⟩
  · rw [subcomplexChainSubmodule_def, Submodule.span_le]
    rintro _ ⟨c, hcL, r, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, relativeChainProj_single_of_mem _ _ _ _ c hcL r]

/-- Canonical `R`-linear isomorphism `(C_n(K; R) ⧸ C_n(K ∩ L; R)) ≃ₗ[R] C_n(K, L; R)` identifying
the quotient by chains supported on `L` with `K.RelativeChain L R n`. -/
def quotientSubcomplexChainEquiv (K : AbstractSimplicialComplex ι)
    (L : PreAbstractSimplicialComplex ι) (R : Type v) [Ring R] (n : ℕ) :
    ((K.RealizationCell n →₀ R) ⧸ K.subcomplexChainSubmodule L R n) ≃ₗ[R]
      K.RelativeChain L R n :=
  (Submodule.quotEquivOfEq _ _
    (K.ker_relativeChainProj_eq_subcomplexChainSubmodule L R n).symm).trans
    ((K.relativeChainProj L R n).quotKerEquivOfSurjective
      (K.relativeChainProj_surjective L R n))

@[simp, grind =]
theorem quotientSubcomplexChainEquiv_mk (K : AbstractSimplicialComplex ι)
    (L : PreAbstractSimplicialComplex ι) (R : Type v) [Ring R] (n : ℕ)
    (x : K.RealizationCell n →₀ R) :
    K.quotientSubcomplexChainEquiv L R n (Submodule.Quotient.mk x) =
      K.relativeChainProj L R n x := by rfl

/-- At `L = ⊥`, `relativeChainInclusion` and `relativeChainProj` form a linear isomorphism
`C_n(K, ⊥; R) ≃ₗ[R] C_n(K; R)`. -/
def relativeChainBotEquiv (K : AbstractSimplicialComplex ι) (R : Type v) [Semiring R] (n : ℕ) :
    K.RelativeChain ⊥ R n ≃ₗ[R] (K.RealizationCell n →₀ R) :=
  { K.relativeChainInclusion ⊥ R n with
    invFun := K.relativeChainProj ⊥ R n
    left_inv := K.relativeChainProj_inclusion_apply ⊥ R n
    right_inv := fun f ↦ Finsupp.ext fun c ↦
      K.relativeChainInclusion_apply_coe ⊥ R n (K.relativeChainProj ⊥ R n f) ⟨c, fun h ↦ h⟩ }

@[simp, grind =]
theorem relativeChainBotEquiv_apply (K : AbstractSimplicialComplex ι) (R : Type v) [Semiring R]
    (n : ℕ) (x : K.RelativeChain ⊥ R n) :
    K.relativeChainBotEquiv R n x = K.relativeChainInclusion ⊥ R n x := by rfl

@[simp, grind =]
theorem relativeChainBotEquiv_symm_apply (K : AbstractSimplicialComplex ι) (R : Type v)
    [Semiring R] (n : ℕ) (y : K.RealizationCell n →₀ R) :
    (K.relativeChainBotEquiv R n).symm y = K.relativeChainProj ⊥ R n y := by rfl

end RelativeChains

section RelativeSimplicialHomology

variable {ι : Type u} [LinearOrder ι]

/-- Relative ordered simplicial boundary `∂_n^{\mathrm{rel}} : C_{n+1}(K, L; R) →ₗ[R] C_n(K, L; R)`
induced by projecting the absolute ordered boundary of `K` away from `L`. -/
def relativeBoundary (K : AbstractSimplicialComplex ι) (L : PreAbstractSimplicialComplex ι)
    (R : Type v) [Ring R] (n : ℕ) :
    K.RelativeChain L R (n + 1) →ₗ[R] K.RelativeChain L R n :=
  (K.relativeChainProj L R n).comp
    ((TauCeti.OrderedSimplicialChain.boundary R n).comp (K.relativeChainInclusion L R (n + 1)))

theorem relativeBoundary_def (K : AbstractSimplicialComplex ι) (L : PreAbstractSimplicialComplex ι)
    (R : Type v) [Ring R] (n : ℕ) :
    K.relativeBoundary L R n =
      (K.relativeChainProj L R n).comp
        ((TauCeti.OrderedSimplicialChain.boundary R n).comp
          (K.relativeChainInclusion L R (n + 1))) := by rfl

theorem relativeBoundary_apply (K : AbstractSimplicialComplex ι)
    (L : PreAbstractSimplicialComplex ι) (R : Type v) [Ring R] (n : ℕ)
    (x : K.RelativeChain L R (n + 1)) :
    K.relativeBoundary L R n x =
      K.relativeChainProj L R n
        (TauCeti.OrderedSimplicialChain.boundary R n (K.relativeChainInclusion L R (n + 1) x)) := by
  rfl

@[simp]
theorem relativeBoundary_single (K : AbstractSimplicialComplex ι)
    (L : PreAbstractSimplicialComplex ι) (R : Type v) [Ring R] (n : ℕ)
    (c : K.RelativeCell L (n + 1)) (r : R) :
    K.relativeBoundary L R n (Finsupp.single c r) =
      ∑ j : Fin (n + 2),
        (-1 : R) ^ (j : ℕ) • K.relativeChainProj L R n (Finsupp.single (c.val.face j) r) := by
  rw [relativeBoundary_apply, relativeChainInclusion_single,
    TauCeti.OrderedSimplicialChain.boundary_single, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _

/-- Because `L` is downward closed on nonempty faces (`L.isRelLowerSet_faces`), `relativeChainProj`
commutes with the absolute and relative simplicial boundaries. -/
theorem relativeChainProj_comp_boundary (K : AbstractSimplicialComplex ι)
    (L : PreAbstractSimplicialComplex ι) (R : Type v) [Ring R] (n : ℕ) :
    (K.relativeChainProj L R n).comp (TauCeti.OrderedSimplicialChain.boundary R n) =
      (K.relativeBoundary L R n).comp (K.relativeChainProj L R (n + 1)) := by
  refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply]
  by_cases hc : c.val.val ∈ L
  · rw [relativeChainProj_single_of_mem _ _ _ _ c hc 1, map_zero,
      TauCeti.OrderedSimplicialChain.boundary_single, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : (c.face j).val.val.Nonempty :=
      Finset.card_pos.mp ((c.face j).property.trans_gt (Nat.zero_lt_succ n))
    have hfaceL : (c.face j).val.val ∈ L :=
      (L.isRelLowerSet_faces hc).2 (c.face_val_subset j) hne
    rw [map_smul, relativeChainProj_single_of_mem _ _ _ _ (c.face j) hfaceL 1, smul_zero]
  · rw [relativeChainProj_single_of_notMem _ _ _ _ c hc 1, relativeBoundary_apply,
      relativeChainInclusion_single]

@[simp, grind =]
theorem relativeChainProj_boundary_apply (K : AbstractSimplicialComplex ι)
    (L : PreAbstractSimplicialComplex ι) (R : Type v) [Ring R] (n : ℕ)
    (x : TauCeti.OrderedSimplicialChain K R (n + 1)) :
    K.relativeChainProj L R n (TauCeti.OrderedSimplicialChain.boundary R n x) =
      K.relativeBoundary L R n (K.relativeChainProj L R (n + 1) x) :=
  DFunLike.congr_fun (K.relativeChainProj_comp_boundary L R n) x

/-- The composite of consecutive relative simplicial boundaries vanishes (`∂^rel ∘ ∂^rel = 0`). -/
@[simp, grind =]
theorem relativeBoundary_comp_relativeBoundary (K : AbstractSimplicialComplex ι)
    (L : PreAbstractSimplicialComplex ι) (R : Type v) [Ring R] (n : ℕ) :
    (K.relativeBoundary L R n).comp (K.relativeBoundary L R (n + 1)) = 0 := by
  have hproj :
      ((K.relativeBoundary L R n).comp (K.relativeBoundary L R (n + 1))).comp
        (K.relativeChainProj L R (n + 2)) = 0 := by
    rw [LinearMap.comp_assoc, ← K.relativeChainProj_comp_boundary L R (n + 1),
      ← LinearMap.comp_assoc, ← K.relativeChainProj_comp_boundary L R n,
      LinearMap.comp_assoc, TauCeti.OrderedSimplicialChain.boundary_boundary R n,
      LinearMap.comp_zero]
  simpa [LinearMap.comp_assoc] using
    congrArg (fun f ↦ f.comp (K.relativeChainInclusion L R (n + 2))) hproj

/-- The relative ordered simplicial chain complex `C_*(K, L; R)` in `ModuleCat R`. -/
def relativeOrderedChainComplex (K : AbstractSimplicialComplex ι)
    (L : PreAbstractSimplicialComplex ι) (R : Type v) [Ring R] :
    ChainComplex (ModuleCat.{max u v} R) ℕ :=
  ChainComplex.of (fun n ↦ ModuleCat.of R (K.RelativeChain L R n))
    (fun n ↦ ModuleCat.ofHom (K.relativeBoundary L R n)) fun n ↦ by
      rw [← ModuleCat.ofHom_comp, K.relativeBoundary_comp_relativeBoundary L R n]; rfl

@[simp]
theorem relativeOrderedChainComplex_X (K : AbstractSimplicialComplex ι)
    (L : PreAbstractSimplicialComplex ι) (R : Type v) [Ring R] (n : ℕ) :
    (K.relativeOrderedChainComplex L R).X n = ModuleCat.of R (K.RelativeChain L R n) := by rfl

@[simp]
theorem relativeOrderedChainComplex_d (K : AbstractSimplicialComplex ι)
    (L : PreAbstractSimplicialComplex ι) (R : Type v) [Ring R] (n : ℕ) :
    (K.relativeOrderedChainComplex L R).d (n + 1) n =
      eqToHom (K.relativeOrderedChainComplex_X L R (n + 1)) ≫
        ModuleCat.ofHom (K.relativeBoundary L R n) ≫
          eqToHom (K.relativeOrderedChainComplex_X L R n).symm := by
  simp only [relativeOrderedChainComplex, ChainComplex.of_d]; rfl

/-- Outgoing relative chain boundary in degree `n`: `0` in degree `0` and `relativeBoundary` in
degree `n + 1`. -/
def relativeOutBoundary (K : AbstractSimplicialComplex ι) (L : PreAbstractSimplicialComplex ι)
    (R : Type v) [Ring R] :
    (n : ℕ) → K.RelativeChain L R n →ₗ[R] K.RelativePrevChain L R n
  | 0 => 0
  | n + 1 => K.relativeBoundary L R n

theorem relativeOutBoundary_def (K : AbstractSimplicialComplex ι)
    (L : PreAbstractSimplicialComplex ι) (R : Type v) [Ring R] (n : ℕ) :
    K.relativeOutBoundary L R n =
      match n with | 0 => 0 | m + 1 => K.relativeBoundary L R m := by rfl

@[simp, grind =]
theorem relativeOutBoundary_zero (K : AbstractSimplicialComplex ι)
    (L : PreAbstractSimplicialComplex ι) (R : Type v) [Ring R] :
    K.relativeOutBoundary L R 0 = 0 := by rfl

@[simp, grind =]
theorem relativeOutBoundary_succ (K : AbstractSimplicialComplex ι)
    (L : PreAbstractSimplicialComplex ι) (R : Type v) [Ring R] (n : ℕ) :
    K.relativeOutBoundary L R (n + 1) = K.relativeBoundary L R n := by rfl

/-- Outgoing relative boundary composed with incoming relative boundary vanishes in all degrees. -/
@[simp, grind =]
theorem relativeOutBoundary_comp_relativeBoundary (K : AbstractSimplicialComplex ι)
    (L : PreAbstractSimplicialComplex ι) (R : Type v) [Ring R] :
    (n : ℕ) → (K.relativeOutBoundary L R n).comp (K.relativeBoundary L R n) = 0
  | 0 => by rfl
  | n + 1 => K.relativeBoundary_comp_relativeBoundary L R n

/-- Every relative `n`-boundary lies in the kernel of `K.relativeOutBoundary L R n`. -/
theorem relativeBoundary_le_ker_relativeOutBoundary (K : AbstractSimplicialComplex ι)
    (L : PreAbstractSimplicialComplex ι) (R : Type v) [Ring R] (n : ℕ) :
    LinearMap.range (K.relativeBoundary L R n) ≤
      LinearMap.ker (K.relativeOutBoundary L R n) :=
  LinearMap.range_le_ker_iff.mpr (K.relativeOutBoundary_comp_relativeBoundary L R n)

/-- Concrete `n`-th relative simplicial homology module
`H_n(K, L; R) = \ker ∂_n^{\mathrm{out,rel}} / \mathrm{im} ∂_n^{\mathrm{rel}}` over a ring `R`. -/
abbrev RelativeSimplicialHomology (K : AbstractSimplicialComplex ι)
    (L : PreAbstractSimplicialComplex ι) (R : Type v) [Ring R] (n : ℕ) :
    Type (max u v) :=
  LinearMap.ker (K.relativeOutBoundary L R n) ⧸
    (LinearMap.range (K.relativeBoundary L R n)).comap
      (LinearMap.ker (K.relativeOutBoundary L R n)).subtype

private theorem relative_d_apply_eq_boundary (K : AbstractSimplicialComplex ι)
    (L : PreAbstractSimplicialComplex ι) (R : Type v) [Ring R] (n : ℕ)
    (w : (K.relativeOrderedChainComplex L R).X (n + 1)) :
    (eqToIso (K.relativeOrderedChainComplex_X L R n)).toLinearEquiv
      (((K.relativeOrderedChainComplex L R).d (n + 1) n).hom w) =
    K.relativeBoundary L R n
      ((eqToIso (K.relativeOrderedChainComplex_X L R (n + 1))).toLinearEquiv w) := by
  have hd : (K.relativeOrderedChainComplex L R).d (n + 1) n ≫
      eqToHom (K.relativeOrderedChainComplex_X L R n) =
    eqToHom (K.relativeOrderedChainComplex_X L R (n + 1)) ≫
      ModuleCat.ofHom (K.relativeBoundary L R n) := by
    simp [relativeOrderedChainComplex_d]
  exact congr(($hd).hom w)

/-- Canonical `R`-linear isomorphism between the `n`-th categorical homology of
`K.relativeOrderedChainComplex L R` and `K.RelativeSimplicialHomology L R n`. -/
def relativeOrderedChainComplexHomologyEquiv (K : AbstractSimplicialComplex ι)
    (L : PreAbstractSimplicialComplex ι) (R : Type v) [Ring R] :
    (n : ℕ) → ((K.relativeOrderedChainComplex L R).homology n : Type (max u v)) ≃ₗ[R]
      K.RelativeSimplicialHomology L R n
  | 0 =>
    let C := K.relativeOrderedChainComplex L R
    let S' := C.sc' 1 0 0
    let e0 : C.homology 0 ≅ S'.moduleCatLeftHomologyData.H :=
      ShortComplex.homologyMapIso (C.isoSc' 1 0 0 (by simp) (by simp)) ≪≫ S'.moduleCatHomologyIso
    let eX0 := (eqToIso (K.relativeOrderedChainComplex_X L R 0)).toLinearEquiv
    let eX1 := (eqToIso (K.relativeOrderedChainComplex_X L R 1)).toLinearEquiv
    let hker0 : ∀ z : C.X 0, z ∈ S'.g.hom.ker := fun z ↦ LinearMap.mem_ker.mpr (by
      have hd0 : C.d 0 0 = 0 := C.shape 0 0 (by simp)
      change (C.d 0 0).hom z = 0; rw [hd0]; rfl)
    let fK : (S'.g.hom.ker : Type (max u v)) ≃ₗ[R] LinearMap.ker (K.relativeOutBoundary L R 0) :=
      { toFun := fun x ↦ ⟨eX0 x.val, by simp⟩
        invFun := fun y ↦ ⟨eX0.symm y.val, hker0 _⟩
        left_inv := fun x ↦ Subtype.ext (eX0.symm_apply_apply x.val)
        right_inv := fun y ↦ Subtype.ext (eX0.apply_symm_apply y.val)
        map_add' := fun _ _ ↦ Subtype.ext (map_add eX0 _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul eX0 _ _) }
    e0.toLinearEquiv.trans (Submodule.Quotient.equiv _ _ fK (by
      ext ⟨y, hy⟩
      simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_comap,
        Submodule.coe_subtype, fK, LinearMap.coe_mk, AddHom.coe_mk]
      constructor
      · rintro ⟨⟨x, _⟩, ⟨w, hw⟩, hxy⟩
        refine ⟨eX1 w, ?_⟩
        have hw' : (C.d 1 0).hom w = x := congrArg Subtype.val hw
        have hy' : eX0 x = y := congrArg Subtype.val hxy
        rw [← relative_d_apply_eq_boundary K L R 0 w, hw', hy']
      · rintro ⟨u, hu⟩
        refine ⟨⟨eX0.symm y, hker0 _⟩, ⟨eX1.symm u, Subtype.ext ?_⟩,
          Subtype.ext (eX0.apply_symm_apply y)⟩
        apply eX0.injective
        change eX0 ((C.d 1 0).hom (eX1.symm u)) = eX0 (eX0.symm y)
        rw [relative_d_apply_eq_boundary K L R 0 (eX1.symm u), eX1.apply_symm_apply,
          eX0.apply_symm_apply, hu]))
  | n + 1 =>
    let C := K.relativeOrderedChainComplex L R
    let S' := C.sc' (n + 2) (n + 1) n
    let e0 : C.homology (n + 1) ≅ S'.moduleCatLeftHomologyData.H :=
      ShortComplex.homologyMapIso (C.isoSc' (n + 2) (n + 1) n (by simp) (by simp)) ≪≫
        S'.moduleCatHomologyIso
    let eX0 := (eqToIso (K.relativeOrderedChainComplex_X L R n)).toLinearEquiv
    let eX1 := (eqToIso (K.relativeOrderedChainComplex_X L R (n + 1))).toLinearEquiv
    let eX2 := (eqToIso (K.relativeOrderedChainComplex_X L R (n + 2))).toLinearEquiv
    let hker_inv : ∀ y : K.RelativeChain L R (n + 1),
        y ∈ LinearMap.ker (K.relativeOutBoundary L R (n + 1)) → eX1.symm y ∈ S'.g.hom.ker :=
      fun y hy ↦ LinearMap.mem_ker.mpr (by
        apply eX0.injective
        change eX0 ((C.d (n + 1) n).hom (eX1.symm y)) = eX0 0
        rw [relative_d_apply_eq_boundary K L R n (eX1.symm y), eX1.apply_symm_apply, map_zero]
        exact LinearMap.mem_ker.mp hy)
    let fK : (S'.g.hom.ker : Type (max u v)) ≃ₗ[R]
        LinearMap.ker (K.relativeOutBoundary L R (n + 1)) :=
      { toFun := fun x ↦ ⟨eX1 x.val, LinearMap.mem_ker.mpr (by
          change K.relativeBoundary L R n (eX1 x.val) = 0
          rw [← relative_d_apply_eq_boundary K L R n x.val]
          have hx : (C.d (n + 1) n).hom x.val = 0 := LinearMap.mem_ker.mp x.property
          rw [hx, map_zero])⟩
        invFun := fun y ↦ ⟨eX1.symm y.val, hker_inv y.val y.property⟩
        left_inv := fun x ↦ Subtype.ext (eX1.symm_apply_apply x.val)
        right_inv := fun y ↦ Subtype.ext (eX1.apply_symm_apply y.val)
        map_add' := fun _ _ ↦ Subtype.ext (map_add eX1 _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul eX1 _ _) }
    e0.toLinearEquiv.trans (Submodule.Quotient.equiv _ _ fK (by
      ext ⟨y, hy⟩
      simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_comap,
        Submodule.coe_subtype, fK, LinearMap.coe_mk, AddHom.coe_mk]
      constructor
      · rintro ⟨⟨x, _⟩, ⟨w, hw⟩, hxy⟩
        refine ⟨eX2 w, ?_⟩
        have hw' : (C.d (n + 2) (n + 1)).hom w = x := congrArg Subtype.val hw
        have hy' : eX1 x = y := congrArg Subtype.val hxy
        rw [← relative_d_apply_eq_boundary K L R (n + 1) w, hw', hy']
      · rintro ⟨u, hu⟩
        refine ⟨⟨eX1.symm y, hker_inv y hy⟩, ⟨eX2.symm u, Subtype.ext ?_⟩,
          Subtype.ext (eX1.apply_symm_apply y)⟩
        apply eX1.injective
        change eX1 ((C.d (n + 2) (n + 1)).hom (eX2.symm u)) = eX1 (eX1.symm y)
        rw [relative_d_apply_eq_boundary K L R (n + 1) (eX2.symm u), eX2.apply_symm_apply,
          eX1.apply_symm_apply, hu]))

/-- The `n`-th relative simplicial Betti number `β_n(K, L; 𝔽) = \dim_𝔽 H_n(K, L; 𝔽)` over a
division ring `𝔽` (taking value `0` when infinite-dimensional). -/
def relativeBettiNumber (K : AbstractSimplicialComplex ι) (L : PreAbstractSimplicialComplex ι)
    (𝔽 : Type v) [DivisionRing 𝔽] (n : ℕ) : ℕ :=
  Module.finrank 𝔽 (K.RelativeSimplicialHomology L 𝔽 n)

theorem relativeBettiNumber_def (K : AbstractSimplicialComplex ι)
    (L : PreAbstractSimplicialComplex ι) (𝔽 : Type v) [DivisionRing 𝔽] (n : ℕ) :
    K.relativeBettiNumber L 𝔽 n = Module.finrank 𝔽 (K.RelativeSimplicialHomology L 𝔽 n) := by rfl

/-- `K.relativeBettiNumber L 𝔽 n` coincides with `Module.finrank` of the `n`-th categorical
homology of `K.relativeOrderedChainComplex L 𝔽`. -/
theorem finrank_relativeOrderedChainComplex_homology (K : AbstractSimplicialComplex ι)
    (L : PreAbstractSimplicialComplex ι) (𝔽 : Type v) [DivisionRing 𝔽] (n : ℕ) :
    Module.finrank 𝔽 ((K.relativeOrderedChainComplex L 𝔽).homology n) =
      K.relativeBettiNumber L 𝔽 n :=
  (K.relativeOrderedChainComplexHomologyEquiv L 𝔽 n).finrank_eq

private theorem relativeChainBotEquiv_relativeBoundary (K : AbstractSimplicialComplex ι)
    (R : Type v) [Ring R] (n : ℕ) (x : K.RelativeChain ⊥ R (n + 1)) :
    K.relativeChainBotEquiv R n (K.relativeBoundary ⊥ R n x) =
      TauCeti.OrderedSimplicialChain.boundary R n (K.relativeChainBotEquiv R (n + 1) x) :=
  (K.relativeChainBotEquiv R n).apply_symm_apply _

/-- Canonical `R`-linear isomorphism `H_n(K, ⊥; R) ≃ₗ[R] H_n(K; R)` when `L = ⊥`. -/
def relativeSimplicialHomologyBotEquiv (K : AbstractSimplicialComplex ι)
    (R : Type v) [Ring R] (n : ℕ) :
    K.RelativeSimplicialHomology ⊥ R n ≃ₗ[R] K.SimplicialHomology R n := by
  let eC := K.relativeChainBotEquiv R
  have hker : ∀ x : K.RelativeChain ⊥ R n,
      x ∈ LinearMap.ker (K.relativeOutBoundary ⊥ R n) ↔
        eC n x ∈ LinearMap.ker (K.orderedOutBoundary R n) := by
    intro x
    cases n with
    | zero => simp
    | succ m =>
      change K.relativeBoundary ⊥ R m x = 0 ↔
        TauCeti.OrderedSimplicialChain.boundary R m (eC (m + 1) x) = 0
      rw [← (eC m).map_eq_zero_iff, relativeChainBotEquiv_relativeBoundary]
  let fK : LinearMap.ker (K.relativeOutBoundary ⊥ R n) ≃ₗ[R]
      LinearMap.ker (K.orderedOutBoundary R n) :=
    { toFun := fun x ↦ ⟨eC n x.val, (hker x.val).mp x.property⟩
      invFun := fun y ↦ ⟨(eC n).symm y.val, (hker _).mpr (by simp [y.property])⟩
      left_inv := fun x ↦ Subtype.ext ((eC n).symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext ((eC n).apply_symm_apply y.val)
      map_add' := fun _ _ ↦ Subtype.ext (map_add (eC n) _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul (eC n) _ _) }
  refine Submodule.Quotient.equiv _ _ fK ?_
  ext ⟨y, hy⟩
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range,
    fK, LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · rintro ⟨⟨x, _⟩, ⟨u, rfl⟩, hxy⟩
    refine ⟨eC (n + 1) u, ?_⟩
    have hy' : eC n (K.relativeBoundary ⊥ R n u) = y := congrArg Subtype.val hxy
    rwa [← relativeChainBotEquiv_relativeBoundary]
  · rintro ⟨v, hv⟩
    refine ⟨⟨(eC n).symm y, (hker _).mpr (by simp [hy])⟩, ⟨(eC (n + 1)).symm v, ?_⟩,
      Subtype.ext ((eC n).apply_symm_apply y)⟩
    apply (eC n).injective
    rw [relativeChainBotEquiv_relativeBoundary, (eC (n + 1)).apply_symm_apply,
      (eC n).apply_symm_apply, hv]

/-- At `L = ⊥`, the relative Betti numbers of `(K, ⊥)` coincide with `K.bettiNumber 𝔽 n`. -/
@[simp, grind =]
theorem relativeBettiNumber_bot (K : AbstractSimplicialComplex ι)
    (𝔽 : Type v) [DivisionRing 𝔽] (n : ℕ) :
    K.relativeBettiNumber ⊥ 𝔽 n = K.bettiNumber 𝔽 n :=
  (K.relativeSimplicialHomologyBotEquiv 𝔽 n).finrank_eq

end RelativeSimplicialHomology

/-! ### 3. Relative face counts, the relative Euler–Poincaré formula, and 1D connectivity -/

section RelativeFaceAndEuler

variable {ι : Type u}

/-- The `k`-dimensional relative face count `f_k(K, L)` counting `(k + 1)`-vertex faces in `K \ L`
(taking value `0` when infinite). -/
def relativeFaceCount (K : AbstractSimplicialComplex ι) (L : PreAbstractSimplicialComplex ι)
    (k : ℕ) : ℕ :=
  Set.ncard {σ : Finset ι | σ ∈ K ∧ σ ∉ L ∧ σ.card = k + 1}

theorem relativeFaceCount_def (K : AbstractSimplicialComplex ι)
    (L : PreAbstractSimplicialComplex ι) (k : ℕ) :
    K.relativeFaceCount L k = Set.ncard {σ : Finset ι | σ ∈ K ∧ σ ∉ L ∧ σ.card = k + 1} := by rfl

@[simp, grind =]
theorem relativeFaceCount_bot (K : AbstractSimplicialComplex ι) (k : ℕ) :
    K.relativeFaceCount ⊥ k = K.faceCount k := by
  have heq : {σ : Finset ι | σ ∈ K ∧ σ ∉ (⊥ : PreAbstractSimplicialComplex ι) ∧ σ.card = k + 1} =
      {σ : Finset ι | σ ∈ K.toPreAbstractSimplicialComplex ∧ σ.card = k + 1} := by
    ext σ
    have hbot : σ ∉ (⊥ : PreAbstractSimplicialComplex ι) := fun h ↦ h
    simp
  rw [relativeFaceCount_def, heq, faceCount_def, PreAbstractSimplicialComplex.faceCount_def]

/-- If every face of `K` has cardinality at most `d`, then `f_k(K, L) = 0` for all `d ≤ k`. -/
theorem relativeFaceCount_eq_zero_of_bound {K : AbstractSimplicialComplex ι}
    {L : PreAbstractSimplicialComplex ι} {d k : ℕ} (hd : ∀ σ ∈ K, σ.card ≤ d) (hk : d ≤ k) :
    K.relativeFaceCount L k = 0 := by
  have hempty : {σ : Finset ι | σ ∈ K ∧ σ ∉ L ∧ σ.card = k + 1} = ∅ :=
    Set.eq_empty_of_forall_notMem fun σ ⟨hσ, _, _⟩ ↦ by have := hd σ hσ; omega
  rw [relativeFaceCount_def, hempty, Set.ncard_empty]

/-- When `K` is finite and `L ≤ K`, `f_k(K, L) + f_k(L) = f_k(K)` in every dimension `k`. -/
theorem relativeFaceCount_add_faceCount {K : AbstractSimplicialComplex ι}
    {L : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite)
    (hLK : L ≤ K.toPreAbstractSimplicialComplex) (k : ℕ) :
    K.relativeFaceCount L k + L.faceCount k = K.faceCount k := by
  let S₁ : Set (Finset ι) := {σ : Finset ι | σ ∈ K ∧ σ ∉ L ∧ σ.card = k + 1}
  let S₂ : Set (Finset ι) := {σ : Finset ι | σ ∈ L ∧ σ.card = k + 1}
  have hdis : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₁.2.1 h₂.1
  have hunion : {σ : Finset ι | σ ∈ K.toPreAbstractSimplicialComplex ∧ σ.card = k + 1} =
      S₁ ∪ S₂ := by
    ext σ
    simp only [Set.mem_ofPred_eq, mem_toPreAbstractSimplicialComplex, Set.mem_union, S₁, S₂]
    exact ⟨fun ⟨hσK, hc⟩ ↦ by by_cases hσL : σ ∈ L <;> tauto,
      fun h ↦ h.elim (fun h₁ ↦ ⟨h₁.1, h₁.2.2⟩) (fun h₂ ↦ ⟨hLK h₂.1, h₂.2⟩)⟩
  rw [K.faceCount_def, K.toPreAbstractSimplicialComplex.faceCount_def, hunion,
    Set.ncard_union_eq hdis (hK.subset fun _ h ↦ h.1) (hK.subset fun _ h ↦ hLK h.1),
    ← relativeFaceCount_def, ← PreAbstractSimplicialComplex.faceCount_def]

private def relativeCellEquivSubtype (K : AbstractSimplicialComplex ι)
    (L : PreAbstractSimplicialComplex ι) (n : ℕ) :
    K.RelativeCell L n ≃ {σ : Finset ι // σ ∈ K ∧ σ ∉ L ∧ σ.card = n + 1} where
  toFun c := ⟨c.val.val.val, c.val.val.property, c.property, c.val.property⟩
  invFun σ := ⟨⟨⟨σ.val, σ.property.1⟩, σ.property.2.2⟩, σ.property.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Nat.card (K.RelativeCell L n)` equals `K.relativeFaceCount L n`. -/
theorem natCard_relativeCell_eq_relativeFaceCount (K : AbstractSimplicialComplex ι)
    (L : PreAbstractSimplicialComplex ι) (n : ℕ) :
    Nat.card (K.RelativeCell L n) = K.relativeFaceCount L n := by
  rw [Nat.card_congr (relativeCellEquivSubtype K L n), relativeFaceCount_def, Set.ncard_ofPred]

/-- For `K` with finitely many faces, `\dim_𝔽 C_n(K, L; 𝔽) = f_n(K, L)`. -/
theorem finrank_relativeChain {K : AbstractSimplicialComplex ι} [Finite (TauCeti.SetLike.Face K)]
    (L : PreAbstractSimplicialComplex ι) (𝔽 : Type v) [DivisionRing 𝔽] (n : ℕ) :
    Module.finrank 𝔽 (K.RelativeChain L 𝔽 n) = K.relativeFaceCount L n := by
  let := Fintype.ofFinite (K.RelativeCell L n)
  rw [Module.finrank_finsupp_self, ← Nat.card_eq_fintype_card,
    K.natCard_relativeCell_eq_relativeFaceCount L n]

/-- Combinatorial relative Euler characteristic
`χ(K, L) = ∑ᶠ c : {σ : Face K // σ.1 ∉ L}, (-1)^(|c| + 1)`. -/
def relativeEulerChar (K : AbstractSimplicialComplex ι) (L : PreAbstractSimplicialComplex ι) : ℤ :=
  ∑ᶠ c : {σ : TauCeti.SetLike.Face K // σ.val ∉ L}, (-1 : ℤ) ^ (c.val.val.card + 1)

theorem relativeEulerChar_def (K : AbstractSimplicialComplex ι)
    (L : PreAbstractSimplicialComplex ι) :
    K.relativeEulerChar L =
      ∑ᶠ c : {σ : TauCeti.SetLike.Face K // σ.val ∉ L}, (-1 : ℤ) ^ (c.val.val.card + 1) := by rfl

@[simp, grind =]
theorem relativeEulerChar_bot (K : AbstractSimplicialComplex ι) :
    K.relativeEulerChar ⊥ = K.eulerChar := by
  let e : {σ : TauCeti.SetLike.Face K // σ.val ∉ (⊥ : PreAbstractSimplicialComplex ι)} ≃
      TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex :=
    { toFun := fun c ↦ ⟨c.val.val, c.val.property⟩
      invFun := fun σ ↦ ⟨⟨σ.val, σ.property⟩, fun h ↦ h⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [relativeEulerChar_def, eulerChar_def, PreAbstractSimplicialComplex.eulerChar_def,
    ← finsum_comp_equiv e]
  rfl

/-- Bounded alternating expansion `χ(K, L) = ∑_{k = 0}^{d - 1} (-1)^k f_k(K, L)` when `K` has
finitely many faces of cardinality at most `d`. -/
theorem relativeEulerChar_eq_sum_relativeFaceCount {K : AbstractSimplicialComplex ι}
    (L : PreAbstractSimplicialComplex ι) {d : ℕ} (hK : K.faces.Finite)
    (hd : ∀ σ ∈ K, σ.card ≤ d) :
    K.relativeEulerChar L = ∑ k ∈ Finset.range d, (-1 : ℤ) ^ k * (K.relativeFaceCount L k : ℤ) := by
  classical
  have : Finite (TauCeti.SetLike.Face K) := hK
  let := Fintype.ofFinite {σ : TauCeti.SetLike.Face K // σ.val ∉ L}
  let A := hK.toFinset.filter (fun σ ↦ σ ∉ L)
  have hsumA : K.relativeEulerChar L = ∑ σ ∈ A, (-1 : ℤ) ^ (σ.card + 1) := by
    rw [relativeEulerChar_def, finsum_eq_sum_of_fintype]
    exact Finset.sum_bij (fun c _ ↦ c.val.val)
      (fun c _ ↦ Finset.mem_filter.mpr ⟨hK.mem_toFinset.mpr c.val.property, c.property⟩)
      (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h))
      (fun σ hσ ↦ ⟨⟨⟨σ, hK.mem_toFinset.mp (Finset.mem_filter.mp hσ).1⟩,
        (Finset.mem_filter.mp hσ).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsumA,
    ← Finset.sum_fiberwise_of_maps_to (t := Finset.range d) (g := fun σ : Finset ι ↦ σ.card - 1)]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfilt : (A.filter fun σ ↦ σ.card - 1 = k) = A.filter fun σ ↦ σ.card = k + 1 :=
      Finset.filter_congr fun σ hσ ↦ by
        have hσK : σ ∈ K := hK.mem_toFinset.mp (Finset.mem_filter.mp hσ).1
        have := Finset.card_pos.mpr (K.isRelLowerSet_faces hσK).1; omega
    have hconst : ∀ σ ∈ A.filter (fun σ ↦ σ.card = k + 1),
        (-1 : ℤ) ^ (σ.card + 1) = (-1 : ℤ) ^ k := fun σ hσ ↦ by
      rw [(Finset.mem_filter.mp hσ).2, pow_succ, pow_succ]; ring
    have hncard : K.relativeFaceCount L k = (A.filter fun σ ↦ σ.card = k + 1).card := by
      have heq : {σ : Finset ι | σ ∈ K ∧ σ ∉ L ∧ σ.card = k + 1} =
          ((A.filter fun σ ↦ σ.card = k + 1) : Set (Finset ι)) := by
        ext σ
        simp only [Set.mem_ofPred_eq, Finset.coe_filter, A, Finset.mem_filter,
          Set.Finite.mem_toFinset]
        exact and_assoc.symm
      rw [relativeFaceCount_def, heq, Set.ncard_coe_finset]
    rw [hfilt, Finset.sum_congr rfl hconst, Finset.sum_const, hncard, nsmul_eq_mul, mul_comm]
  · intro σ hσ
    have hσK : σ ∈ K := hK.mem_toFinset.mp (Finset.mem_filter.mp hσ).1
    have := Finset.card_pos.mpr (K.isRelLowerSet_faces hσK).1
    have := hd σ hσK
    exact Finset.mem_range.mpr (by omega)

/-- Additivity of Euler characteristic on subcomplex pairs: when `K` has finitely many faces and
`L ≤ K`, `χ(K, L) = χ(K) - χ(L)`. -/
theorem relativeEulerChar_eq_sub {K : AbstractSimplicialComplex ι}
    {L : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite)
    (hLK : L ≤ K.toPreAbstractSimplicialComplex) :
    K.relativeEulerChar L = K.eulerChar - L.eulerChar := by
  let d := hK.toFinset.sup Finset.card
  have hd : ∀ σ ∈ K, σ.card ≤ d := fun σ hσ ↦
    Finset.le_sup (f := Finset.card) (hK.mem_toFinset.mpr hσ)
  have hL : L.faces.Finite := hK.subset hLK
  have hdL : ∀ σ ∈ L, σ.card ≤ d := fun σ hσ ↦ hd σ (hLK hσ)
  rw [K.relativeEulerChar_eq_sum_relativeFaceCount L hK hd,
    K.eulerChar_eq_sum_faceCount hK hd, L.eulerChar_eq_sum_faceCount hL hdL,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hadd := K.relativeFaceCount_add_faceCount hK hLK k
  have hsub : (K.relativeFaceCount L k : ℤ) = (K.faceCount k : ℤ) - (L.faceCount k : ℤ) := by omega
  rw [hsub, mul_sub]

end RelativeFaceAndEuler

section RelativeEulerPoincare

private theorem isEmpty_relativeCell_of_bound {ι : Type u} {K : AbstractSimplicialComplex ι}
    {L : PreAbstractSimplicialComplex ι} {d n : ℕ} (hd : ∀ σ ∈ K, σ.card ≤ d) (hn : d ≤ n) :
    IsEmpty (K.RelativeCell L n) :=
  ⟨fun c ↦ by have := hd c.val.val.val c.val.val.property; have := c.val.property; omega⟩

/-- If every face of `K` has cardinality at most `d`, then `β_n(K, L; 𝔽) = 0` for all `d ≤ n`. -/
theorem relativeBettiNumber_eq_zero_of_bound {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} (L : PreAbstractSimplicialComplex ι)
    (𝔽 : Type v) [DivisionRing 𝔽] {d n : ℕ} (hd : ∀ σ ∈ K, σ.card ≤ d) (hn : d ≤ n) :
    K.relativeBettiNumber L 𝔽 n = 0 := by
  have : IsEmpty (K.RelativeCell L n) := isEmpty_relativeCell_of_bound hd hn
  have : Subsingleton (K.RelativeChain L 𝔽 n) := inferInstance
  have : Subsingleton (K.RelativeSimplicialHomology L 𝔽 n) := inferInstance
  rw [relativeBettiNumber_def]; exact Module.finrank_zero_of_subsingleton

private theorem finite_faces_of_finite_face {ι : Type u} {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] : K.faces.Finite := by
  have himg : K.faces = Subtype.val '' (Set.univ : Set (TauCeti.SetLike.Face K)) := by
    ext σ; exact ⟨fun hσ ↦ ⟨⟨σ, hσ⟩, trivial, rfl⟩, fun ⟨τ, _, hτ⟩ ↦ hτ ▸ τ.property⟩
  rw [himg]; exact Set.finite_univ.image Subtype.val

private theorem relativeFaceCount_eq_relativeBettiNumber_add_finrank_ranges {ι : Type u}
    [LinearOrder ι] {K : AbstractSimplicialComplex ι} [Finite (TauCeti.SetLike.Face K)]
    (L : PreAbstractSimplicialComplex ι) (𝔽 : Type v) [DivisionRing 𝔽] (n : ℕ) :
    K.relativeFaceCount L n =
      K.relativeBettiNumber L 𝔽 n +
        Module.finrank 𝔽 (LinearMap.range (K.relativeBoundary L 𝔽 n)) +
        Module.finrank 𝔽 (LinearMap.range (K.relativeOutBoundary L 𝔽 n)) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (K.relativeOutBoundary L 𝔽 n)
  let Bsub : Submodule 𝔽 (LinearMap.ker (K.relativeOutBoundary L 𝔽 n)) :=
    (LinearMap.range (K.relativeBoundary L 𝔽 n)).comap
      (LinearMap.ker (K.relativeOutBoundary L 𝔽 n)).subtype
  have h2 := Submodule.finrank_quotient_add_finrank Bsub
  have hmap : Bsub.map (LinearMap.ker (K.relativeOutBoundary L 𝔽 n)).subtype =
      LinearMap.range (K.relativeBoundary L 𝔽 n) := by
    rw [Submodule.map_comap_subtype,
      inf_eq_right.mpr (K.relativeBoundary_le_ker_relativeOutBoundary L 𝔽 n)]
  let eB : Bsub ≃ₗ[𝔽] LinearMap.range (K.relativeBoundary L 𝔽 n) :=
    (Submodule.equivMapOfInjective _ (Submodule.subtype_injective _) Bsub).trans
      (LinearEquiv.ofEq _ _ hmap)
  have hquot : Module.finrank 𝔽 (LinearMap.ker (K.relativeOutBoundary L 𝔽 n) ⧸ Bsub) =
      K.relativeBettiNumber L 𝔽 n := rfl
  have hB : Module.finrank 𝔽 Bsub =
      Module.finrank 𝔽 (LinearMap.range (K.relativeBoundary L 𝔽 n)) := eB.finrank_eq
  rw [← K.finrank_relativeChain L 𝔽 n, ← h1, ← h2, hquot, hB]; omega

private theorem alternating_sum_telescope (r : ℕ → ℤ) :
    ∀ k : ℕ, ∑ n ∈ Finset.range k, (-1 : ℤ) ^ n * (r (n + 1) + r n) =
      r 0 - (-1 : ℤ) ^ k * r k
  | 0 => by simp
  | m + 1 => by rw [Finset.sum_range_succ, alternating_sum_telescope r m, pow_succ]; ring

/-- Alternating relative face-count versus relative Betti-number identity over any division ring
`𝔽` when every face of `K` has cardinality at most `d`. -/
theorem sum_relativeFaceCount_eq_sum_relativeBettiNumber {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} [Finite (TauCeti.SetLike.Face K)]
    (L : PreAbstractSimplicialComplex ι) (𝔽 : Type v) [DivisionRing 𝔽] {d : ℕ}
    (hd : ∀ σ ∈ K, σ.card ≤ d) :
    ∑ k ∈ Finset.range d, (-1 : ℤ) ^ k * (K.relativeFaceCount L k : ℤ) =
      ∑ n ∈ Finset.range d, (-1 : ℤ) ^ n * (K.relativeBettiNumber L 𝔽 n : ℤ) := by
  let r : ℕ → ℤ := fun n ↦
    (Module.finrank 𝔽 (LinearMap.range (K.relativeOutBoundary L 𝔽 n)) : ℤ)
  have hr0 : r 0 = 0 := by
    dsimp only [r]; rw [relativeOutBoundary_zero, LinearMap.range_zero, finrank_bot, Nat.cast_zero]
  have hrd : r d = 0 := by
    cases d with
    | zero => exact hr0
    | succ m =>
      have : IsEmpty (K.RelativeCell L (m + 1)) :=
        isEmpty_relativeCell_of_bound hd (Nat.le_refl _)
      have : Subsingleton (K.RelativeChain L 𝔽 (m + 1)) := inferInstance
      have : Subsingleton (LinearMap.range (K.relativeOutBoundary L 𝔽 (m + 1))) :=
        ⟨by
          rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩
          exact Subtype.ext
            (congrArg (K.relativeOutBoundary L 𝔽 (m + 1)) (Subsingleton.elim x y))⟩
      dsimp only [r]; rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero]
  have hstep : ∀ n : ℕ,
      (K.relativeFaceCount L n : ℤ) = (K.relativeBettiNumber L 𝔽 n : ℤ) + r (n + 1) + r n := by
    intro n
    have hf := relativeFaceCount_eq_relativeBettiNumber_add_finrank_ranges (K := K) L 𝔽 n
    dsimp only [r]
    have hr1 : Module.finrank 𝔽 (LinearMap.range (K.relativeOutBoundary L 𝔽 (n + 1))) =
        Module.finrank 𝔽 (LinearMap.range (K.relativeBoundary L 𝔽 n)) := rfl
    rw [hr1, hf]
    push_cast; ring
  calc
    ∑ n ∈ Finset.range d, (-1 : ℤ) ^ n * (K.relativeFaceCount L n : ℤ)
        = ∑ n ∈ Finset.range d,
            ((-1 : ℤ) ^ n * (K.relativeBettiNumber L 𝔽 n : ℤ) +
              (-1 : ℤ) ^ n * (r (n + 1) + r n)) :=
      Finset.sum_congr rfl fun n _ ↦ by rw [hstep n]; ring
    _ = (∑ n ∈ Finset.range d, (-1 : ℤ) ^ n * (K.relativeBettiNumber L 𝔽 n : ℤ)) +
          ∑ n ∈ Finset.range d, (-1 : ℤ) ^ n * (r (n + 1) + r n) := Finset.sum_add_distrib
    _ = ∑ n ∈ Finset.range d, (-1 : ℤ) ^ n * (K.relativeBettiNumber L 𝔽 n : ℤ) := by
      rw [alternating_sum_telescope r d, hr0, hrd, mul_zero, sub_self, add_zero]

/-- Relative simplicial Euler–Poincaré formula (bounded sum): if `K` has finitely many faces of
cardinality at most `d`, then `χ(K, L) = ∑_{n = 0}^{d - 1} (-1)^n β_n(K, L; 𝔽)`. -/
theorem relativeEulerChar_eq_sum_relativeBettiNumber {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} [Finite (TauCeti.SetLike.Face K)]
    (L : PreAbstractSimplicialComplex ι) (𝔽 : Type v) [DivisionRing 𝔽] {d : ℕ}
    (hd : ∀ σ ∈ K, σ.card ≤ d) :
    K.relativeEulerChar L =
      ∑ n ∈ Finset.range d, (-1 : ℤ) ^ n * (K.relativeBettiNumber L 𝔽 n : ℤ) := by
  rw [K.relativeEulerChar_eq_sum_relativeFaceCount L finite_faces_of_finite_face hd,
    K.sum_relativeFaceCount_eq_sum_relativeBettiNumber L 𝔽 hd]

/-- Relative simplicial Euler–Poincaré formula (`finsum` form): for any finite-faced `K` and any
division ring `𝔽`, `χ(K, L) = ∑ᶠ n : ℕ, (-1)^n β_n(K, L; 𝔽)`. -/
theorem relativeEulerChar_eq_finsum_relativeBettiNumber {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} [Finite (TauCeti.SetLike.Face K)]
    (L : PreAbstractSimplicialComplex ι) (𝔽 : Type v) [DivisionRing 𝔽] :
    K.relativeEulerChar L = ∑ᶠ n : ℕ, (-1 : ℤ) ^ n * (K.relativeBettiNumber L 𝔽 n : ℤ) := by
  have hK : K.faces.Finite := finite_faces_of_finite_face
  let d := hK.toFinset.sup Finset.card
  have hd : ∀ σ ∈ K, σ.card ≤ d := fun σ hσ ↦
    Finset.le_sup (f := Finset.card) (hK.mem_toFinset.mpr hσ)
  rw [K.relativeEulerChar_eq_sum_relativeBettiNumber L 𝔽 hd,
    finsum_eq_sum_of_support_subset _ (s := Finset.range d)]
  intro n hn
  rw [Function.mem_support] at hn
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hnd
  exact hn (by rw [K.relativeBettiNumber_eq_zero_of_bound L 𝔽 hd (Nat.le_of_not_lt hnd),
    Nat.cast_zero, mul_zero])

end RelativeEulerPoincare

section EdgeAnchoredOneDim

private theorem vertex_sub_vertex_mem_range_boundary {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} (R : Type v) [Ring R] {a b : ι}
    (hab : ({a, b} : Finset ι) ∈ K) :
    Finsupp.single (RealizationCell.vertex K a) (1 : R) -
        Finsupp.single (RealizationCell.vertex K b) (1 : R) ∈
      LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) R 0) := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have hmem : insert b (RealizationCell.vertex K a).val.val ∈ K := by
      rw [RealizationCell.vertex_val, Finset.pair_comm]; exact hab
    have hlt' : ∀ u ∈ (RealizationCell.vertex K a).val.val, u < b := fun u hu ↦ by
      rw [RealizationCell.vertex_val, Finset.mem_singleton] at hu; exact hu ▸ hlt
    let e : RealizationCell K 1 := (RealizationCell.vertex K a).cone b hlt' hmem
    have hf0 : e.face 0 = RealizationCell.vertex K b :=
      RealizationCell.face_cone_zero _ b hlt' hmem
    have hf1 : e.face 1 = RealizationCell.vertex K a :=
      RealizationCell.face_cone_last _ b hlt' hmem
    refine ⟨-Finsupp.single e 1, ?_⟩
    rw [map_neg, TauCeti.OrderedSimplicialChain.boundary_single, Fin.sum_univ_two, hf0, hf1]
    simp [sub_eq_add_neg]
  · simp
  · have hmem : insert a (RealizationCell.vertex K b).val.val ∈ K := by
      rw [RealizationCell.vertex_val]; exact hab
    have hlt' : ∀ u ∈ (RealizationCell.vertex K b).val.val, u < a := fun u hu ↦ by
      rw [RealizationCell.vertex_val, Finset.mem_singleton] at hu; exact hu ▸ hgt
    let e : RealizationCell K 1 := (RealizationCell.vertex K b).cone a hlt' hmem
    have hf0 : e.face 0 = RealizationCell.vertex K a :=
      RealizationCell.face_cone_zero _ a hlt' hmem
    have hf1 : e.face 1 = RealizationCell.vertex K b :=
      RealizationCell.face_cone_last _ a hlt' hmem
    refine ⟨Finsupp.single e 1, ?_⟩
    rw [TauCeti.OrderedSimplicialChain.boundary_single, Fin.sum_univ_two, hf0, hf1]
    simp [sub_eq_add_neg]

/-- If every vertex `v` of `K` with `{v} ∉ L` is connected in the `1`-skeleton of `K` to some
vertex `w` with `{w} ∈ L`, then the degree-`0` relative boundary `∂_0^{\mathrm{rel}}` is
surjective (`LinearMap.range = ⊤`) over any ring `R`. -/
theorem range_relativeBoundary_zero_eq_top_of_edge_anchored {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex ι}
    (R : Type v) [Ring R]
    (hconn : ∀ v : ι, ({v} : Finset ι) ∉ L →
      ∃ w : ι, ({w} : Finset ι) ∈ L ∧
        Relation.ReflTransGen (fun u u' ↦ ({u, u'} : Finset ι) ∈ K) v w) :
    LinearMap.range (K.relativeBoundary L R 0) = ⊤ := by
  have hreach : ∀ {v w : ι},
      Relation.ReflTransGen (fun u u' ↦ ({u, u'} : Finset ι) ∈ K) v w →
      ({w} : Finset ι) ∈ L →
      K.relativeChainProj L R 0 (Finsupp.single (RealizationCell.vertex K v) 1) ∈
        LinearMap.range (K.relativeBoundary L R 0) := by
    intro v w hvw hwL
    induction hvw using Relation.ReflTransGen.head_induction_on with
    | refl =>
      have hwL' : (RealizationCell.vertex K w).val.val ∈ L := by rwa [RealizationCell.vertex_val]
      rw [K.relativeChainProj_single_of_mem L R 0 (RealizationCell.vertex K w) hwL' 1]
      exact Submodule.zero_mem _
    | head hac _ ih =>
      obtain ⟨y, hy⟩ := vertex_sub_vertex_mem_range_boundary (K := K) R hac
      have hmem_diff :=
        LinearMap.mem_range_self (K.relativeBoundary L R 0) (K.relativeChainProj L R 1 y)
      rw [← K.relativeChainProj_boundary_apply L R 0 y, hy, map_sub] at hmem_diff
      simpa [sub_add_cancel] using Submodule.add_mem _ hmem_diff ih
  rw [eq_top_iff]
  intro z _
  rw [← z.sum_single]
  refine Submodule.sum_mem _ fun c _ ↦ ?_
  have hrw : Finsupp.single c (z c) = z c • Finsupp.single c (1 : R) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hrw]
  refine Submodule.smul_mem _ (z c) ?_
  let v := c.val.vertexEmbedding 0
  have hc_eq : c.val = RealizationCell.vertex K v := c.val.eq_vertex
  have hvnot : ({v} : Finset ι) ∉ L := by
    have := c.property; rwa [hc_eq, RealizationCell.vertex_val] at this
  obtain ⟨w, hwL, hvw⟩ := hconn v hvnot
  have hmem := hreach hvw hwL
  rwa [← hc_eq, K.relativeChainProj_single_of_notMem L R 0 c.val c.property 1] at hmem

/-- If every vertex `v` outside `L` can be connected along edges of `K` to some vertex in `L`,
then `β_0(K, L; 𝔽) = 0` over any division ring `𝔽`. -/
theorem relativeBettiNumber_zero_eq_zero_of_edge_anchored {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex ι}
    (𝔽 : Type v) [DivisionRing 𝔽]
    (hconn : ∀ v : ι, ({v} : Finset ι) ∉ L →
      ∃ w : ι, ({w} : Finset ι) ∈ L ∧
        Relation.ReflTransGen (fun u u' ↦ ({u, u'} : Finset ι) ∈ K) v w) :
    K.relativeBettiNumber L 𝔽 0 = 0 := by
  have htop : (LinearMap.range (K.relativeBoundary L 𝔽 0)).comap
      (LinearMap.ker (K.relativeOutBoundary L 𝔽 0)).subtype = ⊤ := by
    rw [K.range_relativeBoundary_zero_eq_top_of_edge_anchored 𝔽 hconn, Submodule.comap_top]
  have : Subsingleton (K.RelativeSimplicialHomology L 𝔽 0) :=
    Submodule.Quotient.subsingleton_iff.mpr htop
  rw [relativeBettiNumber_def]; exact Module.finrank_zero_of_subsingleton

/-- For a finite `1`-dimensional abstract simplicial complex `K` (`∀ σ ∈ K, σ.card ≤ 2`) in which
every vertex outside `L` is edge-connected in `K` to `L`, `β_1(K, L; 𝔽) = f_1(K, L) - f_0(K, L)`
in `ℤ`. -/
theorem relativeBettiNumber_one_of_oneDim_edge_anchored {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} [Finite (TauCeti.SetLike.Face K)]
    {L : PreAbstractSimplicialComplex ι} (𝔽 : Type v) [DivisionRing 𝔽]
    (hd : ∀ σ ∈ K, σ.card ≤ 2)
    (hconn : ∀ v : ι, ({v} : Finset ι) ∉ L →
      ∃ w : ι, ({w} : Finset ι) ∈ L ∧
        Relation.ReflTransGen (fun u u' ↦ ({u, u'} : Finset ι) ∈ K) v w) :
    (K.relativeBettiNumber L 𝔽 1 : ℤ) =
      (K.relativeFaceCount L 1 : ℤ) - (K.relativeFaceCount L 0 : ℤ) := by
  have hep := K.sum_relativeFaceCount_eq_sum_relativeBettiNumber L 𝔽 hd
  rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one,
    K.relativeBettiNumber_zero_eq_zero_of_edge_anchored 𝔽 hconn] at hep
  norm_num at hep; omega

/-- Natural-number form `β_1(K, L; 𝔽) + f_0(K, L) = f_1(K, L)` for a finite `1`-dimensional
edge-anchored pair `(K, L)`. -/
theorem relativeBettiNumber_one_add_of_oneDim_edge_anchored
    {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {L : PreAbstractSimplicialComplex ι}
    (𝔽 : Type v) [DivisionRing 𝔽] (hd : ∀ σ ∈ K, σ.card ≤ 2)
    (hconn : ∀ v : ι, ({v} : Finset ι) ∉ L →
      ∃ w : ι, ({w} : Finset ι) ∈ L ∧
        Relation.ReflTransGen (fun u u' ↦ ({u, u'} : Finset ι) ∈ K) v w) :
    K.relativeBettiNumber L 𝔽 1 + K.relativeFaceCount L 0 = K.relativeFaceCount L 1 := by
  have h := K.relativeBettiNumber_one_of_oneDim_edge_anchored 𝔽 hd hconn
  omega

end EdgeAnchoredOneDim

/-! ### 4. Benchmark witnesses on `Fin 2`: `(D¹, S⁰)` versus `D¹` and `(D¹, {0})` -/

section FinTwoWitnesses

private theorem relativeFaceCount_top_fin_two_skeleton_zero_zero :
    (⊤ : AbstractSimplicialComplex (Fin 2)).relativeFaceCount
      (((⊤ : AbstractSimplicialComplex (Fin 2)).skeleton 0).toPreAbstractSimplicialComplex) 0 =
      0 := by
  have hempty :
      {σ : Finset (Fin 2) |
        σ ∈ (⊤ : AbstractSimplicialComplex (Fin 2)) ∧
          σ ∉ ((⊤ : AbstractSimplicialComplex (Fin 2)).skeleton 0).toPreAbstractSimplicialComplex ∧
          σ.card = 1} = ∅ :=
    Set.eq_empty_of_forall_notMem fun σ ⟨hσ, hnot, hc⟩ ↦
      hnot (mem_skeleton.mpr ⟨hσ, by omega⟩)
  rw [relativeFaceCount_def, hempty, Set.ncard_empty]

private theorem relativeFaceCount_top_fin_two_skeleton_zero_one :
    (⊤ : AbstractSimplicialComplex (Fin 2)).relativeFaceCount
      (((⊤ : AbstractSimplicialComplex (Fin 2)).skeleton 0).toPreAbstractSimplicialComplex) 1 =
      1 := by
  have hsing :
      {σ : Finset (Fin 2) |
        σ ∈ (⊤ : AbstractSimplicialComplex (Fin 2)) ∧
          σ ∉ ((⊤ : AbstractSimplicialComplex (Fin 2)).skeleton 0).toPreAbstractSimplicialComplex ∧
          σ.card = 2} = {Finset.univ} := by
    ext σ
    rw [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, _, hc⟩; exact Finset.eq_univ_of_card σ hc
    · rintro rfl
      refine ⟨TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr Finset.univ_nonempty,
        fun hmem ↦ ?_, by simp⟩
      have hle := (mem_skeleton.mp (mem_toPreAbstractSimplicialComplex.mp hmem)).2
      simp at hle
  rw [relativeFaceCount_def, hsing, Set.ncard_singleton]

/-- On `Fin 2`, the closed `1`-simplex `D¹ = ⊤` relative to its `0`-skeleton `S⁰` has
`β_0(D¹, S⁰; 𝔽) = 0` over any division ring `𝔽`. -/
@[simp, grind =]
theorem relativeBettiNumber_top_fin_two_skeleton_zero_zero (𝔽 : Type v) [DivisionRing 𝔽] :
    (⊤ : AbstractSimplicialComplex (Fin 2)).relativeBettiNumber
      (((⊤ : AbstractSimplicialComplex (Fin 2)).skeleton 0).toPreAbstractSimplicialComplex) 𝔽 0 =
      0 :=
  relativeBettiNumber_zero_eq_zero_of_edge_anchored 𝔽 fun v hv ↦
    False.elim (hv (mem_skeleton.mpr ⟨singleton_mem _ v, by simp⟩))

/-- On `Fin 2`, the closed `1`-simplex `D¹ = ⊤` relative to its `0`-skeleton `S⁰` has
`β_1(D¹, S⁰; 𝔽) = 1` over any division ring `𝔽`. -/
@[simp, grind =]
theorem relativeBettiNumber_top_fin_two_skeleton_zero_one (𝔽 : Type v) [DivisionRing 𝔽] :
    (⊤ : AbstractSimplicialComplex (Fin 2)).relativeBettiNumber
      (((⊤ : AbstractSimplicialComplex (Fin 2)).skeleton 0).toPreAbstractSimplicialComplex) 𝔽 1 =
      1 := by
  have hd : ∀ σ ∈ (⊤ : AbstractSimplicialComplex (Fin 2)), σ.card ≤ 2 := fun σ _ ↦ by
    simpa using Finset.card_le_univ σ
  have hadd := relativeBettiNumber_one_add_of_oneDim_edge_anchored
    (L := ((⊤ : AbstractSimplicialComplex (Fin 2)).skeleton 0).toPreAbstractSimplicialComplex)
    𝔽 hd fun v hv ↦
      False.elim (hv (mem_skeleton.mpr
        ⟨(⊤ : AbstractSimplicialComplex (Fin 2)).singleton_mem v, by simp⟩))
  rw [relativeFaceCount_top_fin_two_skeleton_zero_zero,
    relativeFaceCount_top_fin_two_skeleton_zero_one] at hadd
  omega

/-- Contrast with relative homology: the absolute first Betti number of `D¹ = ⊤` on `Fin 2`
vanishes (`β_1(D¹; 𝔽) = 0`). -/
@[simp, grind =]
theorem bettiNumber_top_fin_two_one (𝔽 : Type v) [DivisionRing 𝔽] :
    (⊤ : AbstractSimplicialComplex (Fin 2)).bettiNumber 𝔽 1 = 0 := by
  let K : AbstractSimplicialComplex (Fin 2) := ⊤
  have hker : LinearMap.ker (K.orderedOutBoundary 𝔽 1) = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    have hz' : TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 0 z = 0 := hz
    let τ : RealizationCell K 1 :=
      ⟨⟨Finset.univ, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr Finset.univ_nonempty⟩,
        by simp⟩
    have hz_eq : z = Finsupp.single τ (z τ) := by
      ext c
      have huniq : c = τ := RealizationCell.ext (Finset.eq_univ_of_card c.val.val c.property)
      rw [huniq, Finsupp.single_eq_same]
    rw [hz_eq, TauCeti.OrderedSimplicialChain.boundary_single] at hz'
    have h0 := congrArg (fun f ↦ f (τ.face 0)) hz'
    rw [sum_apply, Finset.sum_eq_single 0] at h0
    · simp only [Fin.val_zero, pow_zero, one_smul, Finsupp.single_eq_same,
        FunLike.coe_zero, Pi.zero_apply] at h0
      rw [hz_eq, h0, Finsupp.single_zero]; exact Submodule.zero_mem _
    · intro j _ hj0
      have hne : τ.face 0 ≠ τ.face j := fun h ↦ hj0 (τ.face_injective h.symm)
      simp [hne]
    · simp
  have : Subsingleton (LinearMap.ker (K.orderedOutBoundary 𝔽 1)) := by rw [hker]; infer_instance
  have : Subsingleton (K.SimplicialHomology 𝔽 1) := inferInstance
  rw [bettiNumber_def]; exact Module.finrank_zero_of_subsingleton

/-- The closed `1`-simplex `D¹ = ⊤` on `Fin 2` is connected (`β_0(D¹; 𝔽) = 1`). -/
@[simp, grind =]
theorem bettiNumber_top_fin_two_zero (𝔽 : Type v) [DivisionRing 𝔽] :
    (⊤ : AbstractSimplicialComplex (Fin 2)).bettiNumber 𝔽 0 = 1 := by
  have hd : ∀ σ ∈ (⊤ : AbstractSimplicialComplex (Fin 2)), σ.card ≤ 2 := fun σ _ ↦ by
    simpa using Finset.card_le_univ σ
  have hchi : (⊤ : AbstractSimplicialComplex (Fin 2)).eulerChar = 1 := by
    rw [← toPreAbstractSimplicialComplex_eulerChar]
    have htop : (⊤ : AbstractSimplicialComplex (Fin 2)).toPreAbstractSimplicialComplex =
        PreAbstractSimplicialComplex.simplex (Finset.univ : Finset (Fin 2)) :=
      SetLike.ext fun σ ↦ by
        rw [mem_toPreAbstractSimplicialComplex, TauCeti.AbstractSimplicialComplex.mem_top_iff,
          PreAbstractSimplicialComplex.mem_simplex]
        exact ⟨fun h ↦ ⟨h, Finset.subset_univ σ⟩, fun h ↦ h.1⟩
    rw [htop]; exact PreAbstractSimplicialComplex.eulerChar_simplex Finset.univ_nonempty
  have hep := (⊤ : AbstractSimplicialComplex (Fin 2)).eulerChar_eq_sum_bettiNumber 𝔽 hd
  rw [hchi, Finset.sum_range_succ, Finset.sum_range_one, bettiNumber_top_fin_two_one 𝔽] at hep
  norm_num at hep; omega

/-- Non-vacuous edge-anchored witness on `Fin 2`: relative to `point 0`, vertex `1 ∉ point 0`
connects to `0` along `{1, 0} ∈ D¹`, yielding `β_0(D¹, {0}; 𝔽) = 0`. -/
@[simp, grind =]
theorem relativeBettiNumber_top_fin_two_point_zero (𝔽 : Type v) [DivisionRing 𝔽] :
    (⊤ : AbstractSimplicialComplex (Fin 2)).relativeBettiNumber
      (PreAbstractSimplicialComplex.point (0 : Fin 2)) 𝔽 0 = 0 :=
  relativeBettiNumber_zero_eq_zero_of_edge_anchored 𝔽 fun _ _ ↦
    ⟨0, PreAbstractSimplicialComplex.mem_point.mpr rfl,
      Relation.ReflTransGen.single
        (TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by simp))⟩

/-- Relative to `point 0`, `D¹ = ⊤` on `Fin 2` has `β_1(D¹, {0}; 𝔽) = 0`. -/
@[simp, grind =]
theorem relativeBettiNumber_top_fin_two_point_one (𝔽 : Type v) [DivisionRing 𝔽] :
    (⊤ : AbstractSimplicialComplex (Fin 2)).relativeBettiNumber
      (PreAbstractSimplicialComplex.point (0 : Fin 2)) 𝔽 1 = 0 := by
  let K : AbstractSimplicialComplex (Fin 2) := ⊤
  let L : PreAbstractSimplicialComplex (Fin 2) := PreAbstractSimplicialComplex.point 0
  have hd : ∀ σ ∈ K, σ.card ≤ 2 := fun σ _ ↦ by simpa using Finset.card_le_univ σ
  have hLK : L ≤ K.toPreAbstractSimplicialComplex := fun σ hσ ↦ by
    rw [PreAbstractSimplicialComplex.mem_point.mp hσ]; exact K.singleton_mem 0
  have hrelchi : K.relativeEulerChar L = 0 := by
    rw [K.relativeEulerChar_eq_sub finite_faces_of_finite_face hLK,
      PreAbstractSimplicialComplex.eulerChar_point]
    have hKchi := K.eulerChar_eq_sum_bettiNumber 𝔽 hd
    rw [Finset.sum_range_succ, Finset.sum_range_one, bettiNumber_top_fin_two_zero 𝔽,
      bettiNumber_top_fin_two_one 𝔽] at hKchi
    norm_num at hKchi; omega
  have hep := K.relativeEulerChar_eq_sum_relativeBettiNumber L 𝔽 hd
  rw [hrelchi, Finset.sum_range_succ, Finset.sum_range_one,
    relativeBettiNumber_top_fin_two_point_zero 𝔽] at hep
  norm_num at hep; omega

end FinTwoWitnesses

end AbstractSimplicialComplex
