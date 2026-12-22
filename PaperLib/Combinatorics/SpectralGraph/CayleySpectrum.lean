/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ElectricalNetwork.Basic
public import PaperLib.GroupTheory.GeometricGroupTheory.CayleyGraph
public import PaperLib.RepresentationTheory.Symmetric.FrobeniusTransposition
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import TauCeti.Combinatorics.SimpleGraph.Spectrum
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic

import PaperLib.RepresentationTheory.Character.GroupFourier
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
import TauCeti.GroupTheory.Perm.SwapFactors
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RepresentationTheory.Symmetric.Specht.SingletonSecondRow

/-!
# Spectra of Normal Cayley Graphs, Zieschang's Theorem, and the Transposition Graph

This module develops the adjacency spectral theory of finite normal Cayley graphs and the
structural and spectral theory of the transposition graph
$T_n = \mathrm{Cay}(\mathfrak{S}_n, \{(i\; j) : i \ne j\})$ on top of
`TauCeti.Combinatorics.SimpleGraph.Spectrum`,
`PaperLib.GroupTheory.GeometricGroupTheory.CayleyGraph`,
`PaperLib.RepresentationTheory.Character.GroupFourier`,
`PaperLib.RepresentationTheory.Symmetric.FrobeniusTransposition`, and `TauCeti`'s permutation
orbit-count (`TauCeti.GroupTheory.Perm.SwapFactors`) and symmetric-group Specht character
infrastructure:

1. **Normal Cayley character values and Zieschang's theorem**: for a finite group $G$ and a
   symmetric, loopless, conjugation-invariant subset $S \subseteq G$, operator-valued Fourier
   analysis identifies the adjacency operator of `SimpleGraph.rightCayley S` (and identically
   `SimpleGraph.mulCayley S`) on $\mathbb{C}^G$ with diagonal block scalar multiplication by
   $\lambda(\rho) = \chi_\rho(1_G)^{-1} \sum_{g \in S} \chi_\rho(g)$ (`normalCayleyCharVal`)
   with multiplicity $(\dim_{\mathbb{C}} V_\rho)^2$.
2. **The transposition graph $T_n$**: `SimpleGraph.transpositionGraph n` is connected,
   $2$-colorable (bipartite), $\binom{n}{2}$-regular, and edge-transitive; via `TauCeti`'s
   swap-step orbit-count dichotomy (`TauCeti.GroupTheory.Perm.SwapFactors`), its shortest-path
   distance satisfies $d(u, v) = n - \mathrm{cyc}(v u^{-1})$ with diameter $n - 1$ for all
   $n \in \mathbb{N}$; and Zieschang's theorem specializes to its exact characteristic polynomial,
   eigenvalue multiplicities, spectral membership via `Nat.Partition.totalContent`, integrality,
   and bipartite symmetry.
3. **Concrete witnesses and sharpness**: explicit spectral and metric evaluations for $T_2 \cong
   P_2$ and $T_3$, a symmetric non-normal Cayley graph on $\mathfrak{S}_3$ whose character sum
   on the $2$-dimensional $(2, 1)$ representation fails to be an adjacency eigenvalue, and a
   symmetric normal Cayley graph on $\mathbb{Z}/6\mathbb{Z}$ that is not edge-transitive.

## Main declarations

- `SimpleGraph.rightCayley_eq_mulCayley_of_isConjInvariant`,
  `SimpleGraph.isRegularOfDegree_rightCayley`,
  `SimpleGraph.exists_iso_apply_eq_rightCayley`, `SimpleGraph.isEdgeTransitive_rightCayley`:
  identities, regularity, ordered-pair transitivity, and edge-transitivity for normal Cayley
  graphs.
- `SimpleGraph.normalCayleyCharVal`, `SimpleGraph.charpoly_adjMatrix_rightCayley_complex`,
  `SimpleGraph.charpoly_adjMatrix_rightCayley`, `SimpleGraph.adjSpectrum_rightCayley`,
  `SimpleGraph.count_adjSpectrum_rightCayley`,
  `SimpleGraph.mem_adjSpectrum_rightCayley_iff`,
  `SimpleGraph.normalCayleyCharVal_re_mem_adjSpectrum_of_isIrreducible`,
  `SimpleGraph.mem_adjSpectrum_rightCayley_iff_exists_isIrreducible`, and `mulCayley`
  counterparts: Zieschang's spectral theorem for normal Cayley graphs.
- `SimpleGraph.transpositionGraph`, `SimpleGraph.transpositionGraph_adj_iff_isSwap`,
  `SimpleGraph.isRegularOfDegree_transpositionGraph`, `SimpleGraph.connected_transpositionGraph`,
  `SimpleGraph.colorable_two_transpositionGraph`, `SimpleGraph.isEdgeTransitive_transpositionGraph`,
  `SimpleGraph.dist_transpositionGraph_eq_card_sub_orbitCount`,
  `SimpleGraph.ediam_transpositionGraph`, `SimpleGraph.diam_transpositionGraph`,
  `SimpleGraph.normalCayleyCharVal_isSwap_spechtModuleℂ`,
  `SimpleGraph.charpoly_adjMatrix_transpositionGraph`,
  `SimpleGraph.adjSpectrum_transpositionGraph`,
  `SimpleGraph.count_adjSpectrum_transpositionGraph`,
  `SimpleGraph.mem_adjSpectrum_transpositionGraph_iff`,
  `SimpleGraph.totalContent_mem_adjSpectrum_transpositionGraph`,
  `SimpleGraph.exists_int_eq_of_mem_adjSpectrum_transpositionGraph`,
  `SimpleGraph.neg_mem_adjSpectrum_transpositionGraph_iff`,
  `SimpleGraph.count_adjSpectrum_transpositionGraph_neg`.
- `SimpleGraph.transpositionGraphTwoIsoPathGraphTwo`,
  `SimpleGraph.charpoly_adjMatrix_transpositionGraph_two`,
  `SimpleGraph.transpositionGraph_three_witness`,
  `SimpleGraph.nonNormal_cayley_s3_counterexample`,
  `SimpleGraph.not_isEdgeTransitive_normal_cayley_zmod6`: concrete witnesses and sharpness
  counterexamples.

## References

* Elena V. Konstantinova, Artem Kravchuk, *Distinct eigenvalues of the Transposition graph*,
  arXiv:2306.01627 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Matrix Pointwise Polynomial

namespace SimpleGraph

/-! ### 1. Normal Cayley Graphs, Regularity, Edge-Transitivity, and Character Sums -/

section NormalCayleyBasic

variable {G : Type*} [Group G]

/-- When $S \subseteq G$ is closed under conjugation, `SimpleGraph.rightCayley S` coincides with
Mathlib's left-invariant `SimpleGraph.mulCayley S`. -/
theorem rightCayley_eq_mulCayley_of_isConjInvariant {S : Set G}
    (hConj : ∀ s ∈ S, ∀ t : G, t * s * t⁻¹ ∈ S) :
    rightCayley S = mulCayley S := by
  ext u v
  rw [rightCayley_adj_iff_mul_inv, mulCayley_adj]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro (h | h)
    · exact Or.inl (by simpa [mul_assoc] using hConj (v * u⁻¹) h u⁻¹)
    · exact Or.inr (by simpa [mul_assoc] using hConj (u * v⁻¹) h v⁻¹)
  · rintro (h | h)
    · exact Or.inl (by simpa [mul_assoc] using hConj (u⁻¹ * v) h u)
    · exact Or.inr (by simpa [mul_assoc] using hConj (v⁻¹ * u) h v)

/-- When $1_G \notin S$ and $S^{-1} = S$, two vertices $u, v \in G$ are adjacent in
`SimpleGraph.rightCayley S` if and only if $v u^{-1} \in S$. -/
theorem rightCayley_adj_iff_mem_of_notMem_one {S : Set G} (h1 : (1 : G) ∉ S)
    (hSymm : S⁻¹ = S) {u v : G} :
    (rightCayley S).Adj u v ↔ v * u⁻¹ ∈ S := by
  rw [rightCayley_adj_of_symm hSymm]
  exact ⟨And.right, fun h ↦ ⟨fun huv ↦ h1 (by subst huv; simpa using h), h⟩⟩

/-- Every finite symmetric loopless Cayley graph `SimpleGraph.rightCayley S` is regular of degree
`Nat.card S`. -/
theorem isRegularOfDegree_rightCayley [Fintype G] (S : Set G) (h1 : (1 : G) ∉ S)
    (hSymm : S⁻¹ = S) [DecidableRel (rightCayley S).Adj] :
    (rightCayley S).IsRegularOfDegree (Nat.card S) := by
  classical
  intro u
  rw [← card_neighborFinset_eq_degree, Nat.card_eq_fintype_card,
    Fintype.card_of_subtype (Finset.univ.filter (· ∈ S)) (fun x ↦ by simp)]
  refine Finset.card_bij (fun v _ ↦ v * u⁻¹) (fun v hv ↦ ?_)
    (fun v₁ _ v₂ _ h ↦ mul_right_cancel h) (fun s hs ↦ ?_)
  · rw [mem_neighborFinset, rightCayley_adj_iff_mem_of_notMem_one h1 hSymm] at hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
  · refine ⟨s * u, ?_, mul_inv_cancel_right s u⟩
    rw [mem_neighborFinset, rightCayley_adj_iff_mem_of_notMem_one h1 hSymm, mul_inv_cancel_right]
    exact (Finset.mem_filter.mp hs).2

/-- A symmetric normal Cayley graph whose connection set $S$ is a single conjugacy class
($S^{-1} = S$, conjugation-invariant, and all elements of $S$ mutually conjugate) acts
transitively via graph automorphisms on ordered adjacent vertex pairs. -/
theorem exists_iso_apply_eq_rightCayley {S : Set G} (hSymm : S⁻¹ = S)
    (hConj : ∀ s ∈ S, ∀ t : G, t * s * t⁻¹ ∈ S)
    (hTrans : ∀ s₁ ∈ S, ∀ s₂ ∈ S, IsConj s₁ s₂)
    {u₁ v₁ u₂ v₂ : G} (huv₁ : (rightCayley S).Adj u₁ v₁)
    (huv₂ : (rightCayley S).Adj u₂ v₂) :
    ∃ σ : rightCayley S ≃g rightCayley S, σ u₁ = u₂ ∧ σ v₁ = v₂ := by
  have hs₁ : v₁ * u₁⁻¹ ∈ S := ((rightCayley_adj_of_symm hSymm).mp huv₁).2
  have hs₂ : v₂ * u₂⁻¹ ∈ S := ((rightCayley_adj_of_symm hSymm).mp huv₂).2
  obtain ⟨c, hc⟩ := isConj_iff.mp (hTrans (v₁ * u₁⁻¹) hs₁ (v₂ * u₂⁻¹) hs₂)
  change c * (v₁ * u₁⁻¹) * c⁻¹ = v₂ * u₂⁻¹ at hc
  let d : G := (c * u₁ * c⁻¹)⁻¹ * u₂
  let f : G ≃ G :=
    { toFun := fun x ↦ (c * x * c⁻¹) * d
      invFun := fun y ↦ c⁻¹ * (y * d⁻¹) * c
      left_inv := fun x ↦ by group
      right_inv := fun y ↦ by group }
  let σ : rightCayley S ≃g rightCayley S :=
    { toEquiv := f
      map_rel_iff' := fun {x y} ↦ by
        rw [rightCayley_adj_of_symm hSymm, rightCayley_adj_of_symm hSymm, f.injective.ne_iff]
        refine and_congr_right fun _ ↦ ?_
        have hratio : f y * (f x)⁻¹ = c * (y * x⁻¹) * c⁻¹ := by simp [f]; group
        rw [hratio]
        exact ⟨fun h ↦ by simpa [mul_assoc] using hConj _ h c⁻¹, fun h ↦ hConj _ h c⟩ }
  refine ⟨σ, ?_, ?_⟩
  · change f u₁ = u₂; dsimp [f, d]; group
  · change (c * v₁ * c⁻¹) * ((c * u₁ * c⁻¹)⁻¹ * u₂) = v₂
    calc (c * v₁ * c⁻¹) * ((c * u₁ * c⁻¹)⁻¹ * u₂)
        = (c * (v₁ * u₁⁻¹) * c⁻¹) * u₂ := by group
      _ = (v₂ * u₂⁻¹) * u₂ := by rw [hc]
      _ = v₂ := inv_mul_cancel_right v₂ u₂

/-- A symmetric normal Cayley graph whose connection set $S$ is a single conjugacy class
($S^{-1} = S$, conjugation-invariant, and all elements of $S$ mutually conjugate) is
edge-transitive. -/
theorem isEdgeTransitive_rightCayley {S : Set G} (hSymm : S⁻¹ = S)
    (hConj : ∀ s ∈ S, ∀ t : G, t * s * t⁻¹ ∈ S)
    (hTrans : ∀ s₁ ∈ S, ∀ s₂ ∈ S, IsConj s₁ s₂) :
    (rightCayley S).IsEdgeTransitive := by
  rw [isEdgeTransitive_iff]
  rintro ⟨u₁, v₁⟩ huv₁ ⟨u₂, v₂⟩ huv₂
  obtain ⟨σ, hu, hv⟩ := exists_iso_apply_eq_rightCayley hSymm hConj hTrans huv₁ huv₂
  exact ⟨σ, by simp [hu, hv]⟩

end NormalCayleyBasic

section NormalCayleyCharVal

variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]

/-- The **normalized normal Cayley character value**
$$\lambda_S(\rho) = \frac{1}{\chi_\rho(1_G)} \sum_{g \in S} \chi_\rho(g) \in \mathbb{C}$$
attached to a subset $S \subseteq G$ and complex representation $\rho$ of a finite group $G$. -/
noncomputable def normalCayleyCharVal (S : Set G) (ρ : Representation ℂ G V) : ℂ :=
  let _ := Classical.propDecidable
  (∑ g ∈ Finset.univ.filter (· ∈ S), ρ.character g) / ρ.character 1

/-- Definitional expansion of `SimpleGraph.normalCayleyCharVal`. -/
theorem normalCayleyCharVal_def (S : Set G) (ρ : Representation ℂ G V) :
    normalCayleyCharVal S ρ =
      (let _ := Classical.propDecidable
       ∑ g ∈ Finset.univ.filter (· ∈ S), ρ.character g) / ρ.character 1 := rfl

/-- Sum-of-ratios expansion `normalCayleyCharVal S ρ = ∑ g ∈ S, χ_ρ(g) / χ_ρ(1)`. -/
theorem normalCayleyCharVal_eq_sum_div (S : Set G) (ρ : Representation ℂ G V) :
    normalCayleyCharVal S ρ =
      let _ := Classical.propDecidable
      ∑ g ∈ Finset.univ.filter (· ∈ S), ρ.character g / ρ.character 1 := by
  classical
  rw [normalCayleyCharVal_def, Finset.sum_div]

/-- Dimension-denominator form of `SimpleGraph.normalCayleyCharVal` when `V` is finite-dimensional.
-/
theorem normalCayleyCharVal_eq_sum_div_finrank [FiniteDimensional ℂ V] (S : Set G)
    (ρ : Representation ℂ G V) :
    normalCayleyCharVal S ρ =
      (let _ := Classical.propDecidable
       ∑ g ∈ Finset.univ.filter (· ∈ S), ρ.character g) / (Module.finrank ℂ V : ℂ) := by
  rw [normalCayleyCharVal_def, ρ.char_one]

/-- Equivalent complex representations have equal `SimpleGraph.normalCayleyCharVal`. -/
theorem normalCayleyCharVal_eq_of_equiv {W : Type*} [AddCommGroup W] [Module ℂ W]
    (S : Set G) {ρ : Representation ℂ G V} {σ : Representation ℂ G W} (e : ρ.Equiv σ) :
    normalCayleyCharVal S ρ = normalCayleyCharVal S σ := by
  classical
  have hch := Representation.char_iso e
  simp only [normalCayleyCharVal_def, hch]

/-- If $V$ is finite-dimensional and $S$ is symmetric ($S^{-1} = S$), then
`normalCayleyCharVal S ρ` has zero imaginary part. -/
theorem normalCayleyCharVal_im_eq_zero [FiniteDimensional ℂ V] {S : Set G} (hSymm : S⁻¹ = S)
    (ρ : Representation ℂ G V) :
    (normalCayleyCharVal S ρ).im = 0 := by
  classical
  rw [normalCayleyCharVal_eq_sum_div_finrank]
  have hstar_sum :
      star (∑ g ∈ Finset.univ.filter (· ∈ S), ρ.character g) =
        ∑ g ∈ Finset.univ.filter (· ∈ S), ρ.character g := by
    rw [star_sum]
    refine Finset.sum_bij (fun g _ ↦ g⁻¹) ?_ (fun _ _ _ _ h ↦ inv_injective h) ?_ ?_
    · intro g hg
      have hgm : g ∈ S := (Finset.mem_filter.mp hg).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSymm ▸ Set.inv_mem_inv.mpr hgm⟩
    · intro g hg
      refine ⟨g⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, inv_inv g⟩
      exact hSymm ▸ Set.inv_mem_inv.mpr (Finset.mem_filter.mp hg).2
    · intro g _
      simp [RCLike.star_def]
  have hconj :
      star ((∑ g ∈ Finset.univ.filter (· ∈ S), ρ.character g) / (Module.finrank ℂ V : ℂ)) =
        (∑ g ∈ Finset.univ.filter (· ∈ S), ρ.character g) / (Module.finrank ℂ V : ℂ) := by
    rw [star_div₀, hstar_sum, star_natCast]
  exact Complex.conj_eq_iff_im.mp (by simpa [RCLike.star_def] using hconj)

/-- When $S^{-1} = S$ and $V$ is finite-dimensional, `((normalCayleyCharVal S ρ).re : ℂ) =
normalCayleyCharVal S ρ`. -/
@[simp]
theorem ofReal_re_normalCayleyCharVal [FiniteDimensional ℂ V] {S : Set G} (hSymm : S⁻¹ = S)
    (ρ : Representation ℂ G V) :
    ((normalCayleyCharVal S ρ).re : ℂ) = normalCayleyCharVal S ρ :=
  Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (normalCayleyCharVal_im_eq_zero hSymm ρ))

end NormalCayleyCharVal

/-! ### 2. Zieschang's Spectral Theorem for Finite Normal Cayley Graphs -/

section ZieschangTheorem

variable {G : Type*} [Group G] [Fintype G]

private lemma rightCayley_adjMatrix_mulVec_complex (S : Set G) (h1 : (1 : G) ∉ S)
    (hSymm : S⁻¹ = S) [DecidableRel (rightCayley S).Adj] (u : G → ℂ) (s : G) :
    ((rightCayley S).adjMatrix ℂ *ᵥ u) s =
      ∑ r : G, (@ite ℂ (r ∈ S) (Classical.propDecidable _) 1 0) * u (r * s) := by
  classical
  rw [Matrix.mulVec, dotProduct]
  refine (Fintype.sum_equiv (Equiv.mulRight s) _ _ fun r ↦ ?_).symm
  simp only [Equiv.coe_mulRight, adjMatrix_apply, rightCayley_adj_iff_mem_of_notMem_one h1 hSymm,
    mul_inv_cancel_right]

private lemma fourierTransform_adjMatrix_mulVec {V : Type*} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (S : Set G) (h1 : (1 : G) ∉ S) (hSymm : S⁻¹ = S)
    (hConj : ∀ s ∈ S, ∀ t : G, t * s * t⁻¹ ∈ S) [DecidableRel (rightCayley S).Adj]
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] (u : G → ℂ) :
    TauCeti.fourierTransform ((rightCayley S).adjMatrix ℂ *ᵥ u) ρ =
      normalCayleyCharVal S ρ • TauCeti.fourierTransform u ρ := by
  classical
  let f : G → ℂ := fun r ↦ if r ∈ S then 1 else 0
  have hf_conj : ∀ s t : G, f (t * s * t⁻¹) = f s := fun s t ↦ by
    have hiff : t * s * t⁻¹ ∈ S ↔ s ∈ S :=
      ⟨fun h ↦ by simpa [mul_assoc] using hConj (t * s * t⁻¹) h t⁻¹, fun h ↦ hConj s h t⟩
    simp [f, hiff]
  have hf_inv : ∀ r : G, f r⁻¹ = f r := fun r ↦ by
    have hiff : r⁻¹ ∈ S ↔ r ∈ S := by
      have hm := Set.inv_mem_inv (a := r) (s := S)
      rwa [hSymm] at hm
    simp [f, hiff]
  have hscalar :
      TauCeti.fourierTransform f ρ = normalCayleyCharVal S ρ • LinearMap.id := by
    rw [TauCeti.fourierTransform_of_isConjInvariant hf_conj ρ,
      normalCayleyCharVal_eq_sum_div_finrank]
    have hsum : ∑ s : G, f s * ρ.character s =
        let _ := Classical.propDecidable
        ∑ g ∈ Finset.univ.filter (· ∈ S), ρ.character g := by
      let _ := Classical.propDecidable
      simp_rw [f, ite_mul, one_mul, zero_mul]
      convert (Finset.sum_filter (s := Finset.univ) (p := fun s ↦ s ∈ S)
        (f := fun s ↦ ρ.character s)).symm
    rw [hsum]
  have hmul :
      TauCeti.fourierTransform ((rightCayley S).adjMatrix ℂ *ᵥ u) ρ =
        TauCeti.fourierTransform f ρ ∘ₗ TauCeti.fourierTransform u ρ := by
    ext v
    rw [TauCeti.fourierTransform_apply, LinearMap.comp_apply, TauCeti.fourierTransform_apply]
    simp_rw [TauCeti.fourierTransform_apply,
      rightCayley_adjMatrix_mulVec_complex S h1 hSymm u, Finset.sum_smul]
    rw [Finset.sum_comm]
    have hleft :
        ∑ r : G, ∑ s : G, (f r * u (r * s)) • ρ s v =
          ∑ r : G, f r • ρ r⁻¹ (∑ t : G, u t • ρ t v) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_sum, Finset.smul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft r) _ _ fun s ↦ ?_
      simp only [Equiv.coe_mulLeft, map_smul, smul_smul]
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel_left]
    have hright :
        ∑ r : G, f r • ρ r⁻¹ (∑ t : G, u t • ρ t v) =
          ∑ s : G, f s • ρ s (∑ t : G, u t • ρ t v) := by
      refine Fintype.sum_equiv (Equiv.inv G) _ _ fun r ↦ ?_
      simp only [Equiv.inv_apply, hf_inv r]
    exact hleft.trans hright
  rw [hmul, hscalar, LinearMap.smul_comp, LinearMap.id_comp]

private lemma sum_finrank_sq_eq_card_of_complete_family
    {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (ρ : ∀ i, Representation ℂ G (V i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) :
    ∑ i : ι, Module.finrank ℂ (V i) ^ 2 = Fintype.card G := by
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite _
  obtain ⟨d, σ, hσirr, hσind, hσsum⟩ := TauCeti.exists_irreducible_family_conjClasses ℂ G
  have hequiv : ∀ C : ConjClasses G, ∃ i : ι, Nonempty ((σ C).Equiv (ρ i)) := fun C ↦
    let _ := hσirr C
    TauCeti.ClassFunction.exists_nonempty_equiv (k := ℂ) (G := G) ρ hind hcard (σ C)
  choose f hf using hequiv
  have hfinj : Function.Injective f := fun C D hCD ↦ by
    by_contra hne
    exact (hσind hne).elim ((hf C).some.trans (hCD ▸ (hf D).some.symm))
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hfinj, by simp only [← Nat.card_eq_fintype_card, hcard]⟩
  let e : ConjClasses G ≃ ι := Equiv.ofBijective f hf_bij
  have hdim : ∀ C : ConjClasses G, d C = Module.finrank ℂ (V (e C)) := fun C ↦ by
    change d C = Module.finrank ℂ (V (f C))
    exact (Module.finrank_fin_fun ℂ (n := d C)).symm.trans (hf C).some.toLinearEquiv.finrank_eq
  calc ∑ i : ι, Module.finrank ℂ (V i) ^ 2
      = ∑ C : ConjClasses G, Module.finrank ℂ (V (e C)) ^ 2 :=
        (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
    _ = ∑ C : ConjClasses G, d C ^ 2 := Finset.sum_congr rfl fun C _ ↦ by rw [hdim C]
    _ = ∑ᶠ C : ConjClasses G, d C ^ 2 := (finsum_eq_sum_of_fintype _).symm
    _ = Nat.card G := hσsum
    _ = Fintype.card G := Nat.card_eq_fintype_card

private noncomputable def fourierProductEquiv
    {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)] (ρ : ∀ i, Representation ℂ G (V i))
    [∀ i, (ρ i).IsIrreducible] (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) :
    (G → ℂ) ≃ₗ[ℂ] Π i : ι, Module.End ℂ (V i) := by
  let F : (G → ℂ) →ₗ[ℂ] Π i : ι, Module.End ℂ (V i) :=
    { toFun := fun u i ↦ TauCeti.fourierTransform u (ρ i)
      map_add' := fun u v ↦ by ext i x; simp
      map_smul' := fun c u ↦ by ext i x; simp }
  have hinj : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    funext s
    rw [TauCeti.fourier_inversion ρ hind hcard u s]
    have h0 : ∀ i : ι, TauCeti.fourierTransform u (ρ i) = 0 := congrFun hu
    simp [h0]
  have hfin : Module.finrank ℂ (G → ℂ) = Module.finrank ℂ (Π i : ι, Module.End ℂ (V i)) := by
    rw [Module.finrank_pi, Module.finrank_pi_fintype]
    simp only [Module.finrank_linearMap, ← sq]
    exact (sum_finrank_sq_eq_card_of_complete_family ρ hind hcard).symm
  exact LinearEquiv.ofInjective F hinj |>.trans
    (LinearEquiv.ofTop (LinearMap.range F)
      (Submodule.eq_top_of_finrank_eq
        (by rw [(LinearEquiv.ofInjective F hinj).finrank_eq.symm, hfin])))

/-- **Zieschang's spectral theorem (complex characteristic polynomial)**: for a finite group $G$ and
a symmetric, loopless, conjugation-invariant connection set $S \subseteq G$, the complex adjacency
characteristic polynomial of `SimpleGraph.rightCayley S` factors as
$$\chi_{\mathrm{Cay}(G, S)}(X) =
\prod_{i \in \iota} \bigl(X - \lambda_S(\rho_i)\bigr)^{(\dim_{\mathbb{C}} V_i)^2}$$
over any complete family $\{\rho_i\}_{i \in \iota}$ of pairwise inequivalent irreducible complex
representations of $G$. -/
theorem charpoly_adjMatrix_rightCayley_complex
    [DecidableEq G] {S : Set G} (h1 : (1 : G) ∉ S) (hSymm : S⁻¹ = S)
    (hConj : ∀ s ∈ S, ∀ t : G, t * s * t⁻¹ ∈ S) [DecidableRel (rightCayley S).Adj]
    {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)] (ρ : ∀ i, Representation ℂ G (V i))
    [∀ i, (ρ i).IsIrreducible] (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) :
    ((rightCayley S).adjMatrix ℂ).charpoly =
      ∏ i : ι,
        (Polynomial.X - Polynomial.C (normalCayleyCharVal S (ρ i))) ^
          (Module.finrank ℂ (V i) ^ 2) := by
  classical
  let e : (G → ℂ) ≃ₗ[ℂ] Π i : ι, Module.End ℂ (V i) :=
    fourierProductEquiv ρ hind hcard
  let Φ : (Π i : ι, Module.End ℂ (V i)) →ₗ[ℂ] (Π i : ι, Module.End ℂ (V i)) :=
    e.conj ((rightCayley S).adjMatrix ℂ).mulVecLin
  have hΦ : ∀ w : Π i : ι, Module.End ℂ (V i),
      Φ w = fun i ↦ normalCayleyCharVal S (ρ i) • w i := by
    intro w
    set u : G → ℂ := e.symm w
    have heu : ∀ i, TauCeti.fourierTransform u (ρ i) = w i := fun i ↦ by
      have hcon := congrFun (e.apply_symm_apply w) i
      exact hcon
    ext i x
    have hact :
        TauCeti.fourierTransform (((rightCayley S).adjMatrix ℂ).mulVecLin u) (ρ i) =
          normalCayleyCharVal S (ρ i) • w i := by
      rw [Matrix.mulVecLin_apply,
        fourierTransform_adjMatrix_mulVec S h1 hSymm hConj (ρ i) u, heu i]
    exact LinearMap.congr_fun hact x
  let B := Pi.basis (fun i : ι ↦ Module.finBasis ℂ (Module.End ℂ (V i)))
  have hmat :
      LinearMap.toMatrix B B Φ = Matrix.diagonal (fun p ↦ normalCayleyCharVal S (ρ p.1)) := by
    ext p q
    have hBp : Φ (B q) = normalCayleyCharVal S (ρ q.1) • B q := by
      rw [hΦ (B q)]
      ext i x
      rcases eq_or_ne i q.1 with rfl | hiq
      · simp [B]
      · simp [B, Pi.basis_apply, Pi.single_eq_of_ne hiq]
    rw [LinearMap.toMatrix_apply, hBp, map_smul, B.repr_self, Matrix.diagonal_apply]
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [hpq]
  rw [← Matrix.charpoly_mulVecLin, ← e.charpoly_conj, ← LinearMap.charpoly_toMatrix Φ B,
    hmat, Matrix.charpoly_diagonal, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  dsimp only
  rw [Finset.prod_eq_pow_card (b := Polynomial.X - Polynomial.C (normalCayleyCharVal S (ρ i)))
    (fun _ _ ↦ rfl), Finset.card_univ, Fintype.card_fin, Module.finrank_linearMap, sq]

/-- **Zieschang's spectral theorem (real characteristic polynomial)**: for a finite group $G$ and a
symmetric, loopless, conjugation-invariant connection set $S \subseteq G$, the real adjacency
characteristic polynomial of `SimpleGraph.rightCayley S` factors as
$$\chi_{\mathrm{Cay}(G, S)}(X) =
\prod_{i \in \iota} \bigl(X - \mathrm{Re}\,\lambda_S(\rho_i)\bigr)^{(\dim_{\mathbb{C}} V_i)^2}.$$ -/
theorem charpoly_adjMatrix_rightCayley
    [DecidableEq G] {S : Set G} (h1 : (1 : G) ∉ S) (hSymm : S⁻¹ = S)
    (hConj : ∀ s ∈ S, ∀ t : G, t * s * t⁻¹ ∈ S) [DecidableRel (rightCayley S).Adj]
    {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)] (ρ : ∀ i, Representation ℂ G (V i))
    [∀ i, (ρ i).IsIrreducible] (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) :
    ((rightCayley S).adjMatrix ℝ).charpoly =
      ∏ i : ι,
        (Polynomial.X - Polynomial.C (normalCayleyCharVal S (ρ i)).re) ^
          (Module.finrank ℂ (V i) ^ 2) := by
  refine Polynomial.map_injective Complex.ofRealHom Complex.ofRealHom.injective ?_
  have hmap_adj : ((rightCayley S).adjMatrix ℝ).map Complex.ofRealHom =
      (rightCayley S).adjMatrix ℂ := by
    ext u v
    simp only [Matrix.map_apply, adjMatrix_apply]
    split_ifs <;> simp
  rw [← Matrix.charpoly_map, hmap_adj,
    charpoly_adjMatrix_rightCayley_complex h1 hSymm hConj ρ hind hcard, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  simp [ofReal_re_normalCayleyCharVal hSymm (ρ i)]

/-- **Zieschang's spectral theorem (spectrum multiset)**: for a finite normal Cayley graph
`SimpleGraph.rightCayley S`, the real adjacency spectrum multiset consists of
$\mathrm{Re}\,\lambda_S(\rho_i)$ counted $(\dim_{\mathbb{C}} V_i)^2$ times for each irreducible
representation $\rho_i$. -/
theorem adjSpectrum_rightCayley
    [DecidableEq G] {S : Set G} (h1 : (1 : G) ∉ S) (hSymm : S⁻¹ = S)
    (hConj : ∀ s ∈ S, ∀ t : G, t * s * t⁻¹ ∈ S) [DecidableRel (rightCayley S).Adj]
    {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)] (ρ : ∀ i, Representation ℂ G (V i))
    [∀ i, (ρ i).IsIrreducible] (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) :
    (rightCayley S).adjSpectrum =
      ∑ i : ι, (Module.finrank ℂ (V i) ^ 2) • {(normalCayleyCharVal S (ρ i)).re} := by
  rw [adjSpectrum_eq_roots_charpoly, charpoly_adjMatrix_rightCayley h1 hSymm hConj ρ hind hcard,
    Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦
      pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.roots_pow, Polynomial.roots_X_sub_C]

/-- **Zieschang's multiplicity formula**: for every $\theta \in \mathbb{R}$, the adjacency
eigenvalue multiplicity of $\theta$ in `SimpleGraph.rightCayley S` equals
$\sum_{\mathrm{Re}\,\lambda_S(\rho_i) = \theta} (\dim_{\mathbb{C}} V_i)^2$. -/
theorem count_adjSpectrum_rightCayley
    [DecidableEq G] {S : Set G} (h1 : (1 : G) ∉ S) (hSymm : S⁻¹ = S)
    (hConj : ∀ s ∈ S, ∀ t : G, t * s * t⁻¹ ∈ S) [DecidableRel (rightCayley S).Adj]
    {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)] (ρ : ∀ i, Representation ℂ G (V i))
    [∀ i, (ρ i).IsIrreducible] (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) (θ : ℝ) :
    (rightCayley S).adjSpectrum.count θ =
      (let _ := Classical.propDecidable
       ∑ i : ι,
         if (normalCayleyCharVal S (ρ i)).re = θ then Module.finrank ℂ (V i) ^ 2 else 0) := by
  classical
  rw [adjSpectrum_rightCayley h1 hSymm hConj ρ hind hcard, Multiset.count_sum']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Multiset.count_nsmul, Multiset.count_singleton]
  by_cases h : (normalCayleyCharVal S (ρ i)).re = θ
  · simp [h]
  · have h' : θ ≠ (normalCayleyCharVal S (ρ i)).re := Ne.symm h
    simp [h, h']

/-- **Zieschang's spectrum membership criterion**: $\theta \in \mathrm{spec}(\mathrm{Cay}(G, S))$
if and only if $\theta = \mathrm{Re}\,\lambda_S(\rho_i)$ for some $i \in \iota$. -/
theorem mem_adjSpectrum_rightCayley_iff
    [DecidableEq G] {S : Set G} (h1 : (1 : G) ∉ S) (hSymm : S⁻¹ = S)
    (hConj : ∀ s ∈ S, ∀ t : G, t * s * t⁻¹ ∈ S) [DecidableRel (rightCayley S).Adj]
    {ι : Type*} [Finite ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)] (ρ : ∀ i, Representation ℂ G (V i))
    [∀ i, (ρ i).IsIrreducible] (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) (θ : ℝ) :
    θ ∈ (rightCayley S).adjSpectrum ↔ ∃ i : ι, (normalCayleyCharVal S (ρ i)).re = θ := by
  let _ := Fintype.ofFinite ι
  rw [adjSpectrum_rightCayley h1 hSymm hConj ρ hind hcard, Multiset.mem_sum]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, _, hi⟩
    by_cases h0 : Module.finrank ℂ (V i) ^ 2 = 0
    · simp [h0] at hi
    · exact ⟨i, (Multiset.mem_singleton.mp (Multiset.mem_of_mem_nsmul hi)).symm⟩
  · rintro ⟨i, hi⟩
    refine ⟨i, Finset.mem_univ i, ?_⟩
    rw [hi, ← Multiset.count_pos, Multiset.count_nsmul, Multiset.count_singleton_self, mul_one]
    exact pow_pos ((inferInstance : (ρ i).IsIrreducible).finrank_pos) 2

/-- Every irreducible complex representation $\sigma$ of $G$ contributes
$\mathrm{Re}\,\lambda_S(\sigma)$ to the real adjacency spectrum of `SimpleGraph.rightCayley S`. -/
theorem normalCayleyCharVal_re_mem_adjSpectrum_of_isIrreducible
    [DecidableEq G] {S : Set G} (h1 : (1 : G) ∉ S) (hSymm : S⁻¹ = S)
    (hConj : ∀ s ∈ S, ∀ t : G, t * s * t⁻¹ ∈ S) [DecidableRel (rightCayley S).Adj]
    {W : Type*} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ G W) [σ.IsIrreducible] :
    (normalCayleyCharVal S σ).re ∈ (rightCayley S).adjSpectrum := by
  classical
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  obtain ⟨d, ρ, hirr, hind, -⟩ := TauCeti.exists_irreducible_family_conjClasses ℂ G
  have hcard : Nat.card (ConjClasses G) = Nat.card (ConjClasses G) := rfl
  let _ := hirr
  obtain ⟨C, ⟨e⟩⟩ := TauCeti.ClassFunction.exists_nonempty_equiv (k := ℂ) (G := G)
    ρ hind hcard σ
  rw [mem_adjSpectrum_rightCayley_iff h1 hSymm hConj ρ hind hcard]
  refine ⟨C, congrArg Complex.re (normalCayleyCharVal_eq_of_equiv S e).symm⟩

/-- Intrinsic characterization of the spectrum of a finite normal Cayley graph via coordinate-space
irreducible complex representations of $G$. -/
theorem mem_adjSpectrum_rightCayley_iff_exists_isIrreducible
    [DecidableEq G] {S : Set G} (h1 : (1 : G) ∉ S) (hSymm : S⁻¹ = S)
    (hConj : ∀ s ∈ S, ∀ t : G, t * s * t⁻¹ ∈ S) [DecidableRel (rightCayley S).Adj] (θ : ℝ) :
    θ ∈ (rightCayley S).adjSpectrum ↔
      ∃ (d : ℕ) (σ : Representation ℂ G (Fin d → ℂ)),
        σ.IsIrreducible ∧ (normalCayleyCharVal S σ).re = θ := by
  classical
  refine ⟨fun hθ ↦ ?_, ?_⟩
  · let _ : Invertible (Nat.card G : ℂ) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    obtain ⟨d, ρ, hirr, hind, -⟩ := TauCeti.exists_irreducible_family_conjClasses ℂ G
    have hcard : Nat.card (ConjClasses G) = Nat.card (ConjClasses G) := rfl
    let _ := hirr
    rw [mem_adjSpectrum_rightCayley_iff h1 hSymm hConj ρ hind hcard] at hθ
    obtain ⟨C, hC⟩ := hθ
    exact ⟨d C, ρ C, hirr C, hC⟩
  · rintro ⟨d, σ, hσ, rfl⟩
    let _ := hσ
    exact normalCayleyCharVal_re_mem_adjSpectrum_of_isIrreducible h1 hSymm hConj σ

/-- **Zieschang's spectral theorem (`SimpleGraph.mulCayley` form)**: characteristic polynomial of
`SimpleGraph.mulCayley S` for a finite normal Cayley graph. -/
theorem charpoly_adjMatrix_mulCayley
    [DecidableEq G] {S : Set G} (h1 : (1 : G) ∉ S) (hSymm : S⁻¹ = S)
    (hConj : ∀ s ∈ S, ∀ t : G, t * s * t⁻¹ ∈ S) [DecidableRel (mulCayley S).Adj]
    {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)] (ρ : ∀ i, Representation ℂ G (V i))
    [∀ i, (ρ i).IsIrreducible] (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) :
    ((mulCayley S).adjMatrix ℝ).charpoly =
      ∏ i : ι,
        (Polynomial.X - Polynomial.C (normalCayleyCharVal S (ρ i)).re) ^
          (Module.finrank ℂ (V i) ^ 2) := by
  classical
  have heq : rightCayley S = mulCayley S := rightCayley_eq_mulCayley_of_isConjInvariant hConj
  have hmat : (mulCayley S).adjMatrix ℝ = (rightCayley S).adjMatrix ℝ := by
    ext u v
    simp only [adjMatrix_apply, heq]
  rw [hmat]
  exact charpoly_adjMatrix_rightCayley h1 hSymm hConj ρ hind hcard

/-- **Zieschang's multiplicity formula (`SimpleGraph.mulCayley` form)**. -/
theorem count_adjSpectrum_mulCayley
    [DecidableEq G] {S : Set G} (h1 : (1 : G) ∉ S) (hSymm : S⁻¹ = S)
    (hConj : ∀ s ∈ S, ∀ t : G, t * s * t⁻¹ ∈ S) [DecidableRel (mulCayley S).Adj]
    {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)] (ρ : ∀ i, Representation ℂ G (V i))
    [∀ i, (ρ i).IsIrreducible] (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) (θ : ℝ) :
    (mulCayley S).adjSpectrum.count θ =
      (let _ := Classical.propDecidable
       ∑ i : ι,
         if (normalCayleyCharVal S (ρ i)).re = θ then Module.finrank ℂ (V i) ^ 2 else 0) := by
  classical
  have hsp : (mulCayley S).adjSpectrum = (rightCayley S).adjSpectrum := by
    rw [adjSpectrum_eq_roots_charpoly, charpoly_adjMatrix_mulCayley h1 hSymm hConj ρ hind hcard,
      ← charpoly_adjMatrix_rightCayley h1 hSymm hConj ρ hind hcard,
      ← adjSpectrum_eq_roots_charpoly]
  rw [hsp, count_adjSpectrum_rightCayley h1 hSymm hConj ρ hind hcard θ]

/-- **Zieschang's spectrum membership criterion (`SimpleGraph.mulCayley` form)**. -/
theorem mem_adjSpectrum_mulCayley_iff
    [DecidableEq G] {S : Set G} (h1 : (1 : G) ∉ S) (hSymm : S⁻¹ = S)
    (hConj : ∀ s ∈ S, ∀ t : G, t * s * t⁻¹ ∈ S) [DecidableRel (mulCayley S).Adj]
    {ι : Type*} [Finite ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)] (ρ : ∀ i, Representation ℂ G (V i))
    [∀ i, (ρ i).IsIrreducible] (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) (θ : ℝ) :
    θ ∈ (mulCayley S).adjSpectrum ↔ ∃ i : ι, (normalCayleyCharVal S (ρ i)).re = θ := by
  classical
  let _ := Fintype.ofFinite ι
  rw [← Multiset.count_pos, count_adjSpectrum_mulCayley h1 hSymm hConj ρ hind hcard,
    ← count_adjSpectrum_rightCayley h1 hSymm hConj ρ hind hcard, Multiset.count_pos,
    mem_adjSpectrum_rightCayley_iff h1 hSymm hConj ρ hind hcard]

end ZieschangTheorem

end SimpleGraph

/-! ### 3. The Transposition Graph $T_n$, Metric Diameter, and Spectrum -/

namespace SimpleGraph

section TranspositionGraphBasic

private lemma isSwap_ne_one {α : Type*} [DecidableEq α] {σ : Equiv.Perm α} (h : σ.IsSwap) :
    σ ≠ 1 :=
  h.isCycle.ne_one

private lemma isSwap_inv_iff {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) :
    σ⁻¹.IsSwap ↔ σ.IsSwap := by
  constructor
  · rintro ⟨a, b, hab, h⟩
    exact ⟨a, b, hab, by rw [← inv_inv σ, h, Equiv.swap_inv]⟩
  · rintro ⟨a, b, hab, rfl⟩
    exact ⟨a, b, hab, Equiv.swap_inv a b⟩

private lemma setOf_isSwap_inv (n : ℕ) :
    ({σ : Equiv.Perm (Fin n) | σ.IsSwap} : Set (Equiv.Perm (Fin n)))⁻¹ =
      {σ : Equiv.Perm (Fin n) | σ.IsSwap} := by
  ext σ
  exact isSwap_inv_iff σ

private lemma isConjInvariant_isSwap (n : ℕ) :
    ∀ s ∈ ({σ : Equiv.Perm (Fin n) | σ.IsSwap} : Set (Equiv.Perm (Fin n))),
      ∀ t : Equiv.Perm (Fin n), t * s * t⁻¹ ∈ {σ : Equiv.Perm (Fin n) | σ.IsSwap} := by
  rintro s ⟨a, b, hab, rfl⟩ t
  exact ⟨t a, t b, t.injective.ne_iff.mpr hab, (Equiv.swap_apply_apply t a b).symm⟩

/-- The **transposition graph** $T_n = \mathrm{Cay}(\mathfrak{S}_n, \{(i\; j) : i \ne j\})$ on
permutations of `Fin n`, with two permutations adjacent if and only if they differ by a single
transposition. -/
def transpositionGraph (n : ℕ) : SimpleGraph (Equiv.Perm (Fin n)) :=
  rightCayley {σ : Equiv.Perm (Fin n) | σ.IsSwap}

/-- Definitional expansion of `SimpleGraph.transpositionGraph`. -/
theorem transpositionGraph_def (n : ℕ) :
    transpositionGraph n = rightCayley {σ : Equiv.Perm (Fin n) | σ.IsSwap} := rfl

/-- Decidable adjacency instance for `SimpleGraph.transpositionGraph n` via permutation support
cardinality. -/
instance instDecidableRelTranspositionGraphAdj (n : ℕ) :
    DecidableRel (transpositionGraph n).Adj := fun u v ↦
  decidable_of_iff ((v * u⁻¹).supportFinset.card = 2) (by
    rw [Equiv.Perm.card_supportFinset_eq_two, transpositionGraph_def,
      rightCayley_adj_iff_mem_of_notMem_one (fun h ↦ isSwap_ne_one h rfl) (setOf_isSwap_inv n)]
    exact Iff.rfl)

/-- Adjacency in `SimpleGraph.transpositionGraph n`: $u \sim v$ iff $v u^{-1}$ is a transposition.
-/
@[simp, grind =]
theorem transpositionGraph_adj_iff_isSwap {n : ℕ} (u v : Equiv.Perm (Fin n)) :
    (transpositionGraph n).Adj u v ↔ (v * u⁻¹).IsSwap := by
  rw [transpositionGraph_def,
    rightCayley_adj_iff_mem_of_notMem_one (fun h ↦ isSwap_ne_one h rfl) (setOf_isSwap_inv n)]
  rfl

/-- Since the set of transpositions is conjugation-invariant, `SimpleGraph.transpositionGraph n`
equals Mathlib's `SimpleGraph.mulCayley {σ | σ.IsSwap}`. -/
theorem transpositionGraph_eq_mulCayley (n : ℕ) :
    transpositionGraph n = mulCayley {σ : Equiv.Perm (Fin n) | σ.IsSwap} :=
  rightCayley_eq_mulCayley_of_isConjInvariant (isConjInvariant_isSwap n)

/-- Alternative right-step characterization: $(T_n).\mathrm{Adj}\; u\; v$ iff $u^{-1} v$ is a
transposition. -/
theorem transpositionGraph_adj_iff_inv_mul_isSwap {n : ℕ} (u v : Equiv.Perm (Fin n)) :
    (transpositionGraph n).Adj u v ↔ (u⁻¹ * v).IsSwap := by
  rw [transpositionGraph_eq_mulCayley, mulCayley_adj]
  refine ⟨fun ⟨_, h⟩ ↦ h.elim id fun hi ↦ ?_, fun h ↦ ⟨fun heq ↦ ?_, Or.inl h⟩⟩
  · exact (isSwap_inv_iff (u⁻¹ * v)).mp (by simpa [mul_inv_rev, inv_inv] using hi)
  · subst heq
    exact isSwap_ne_one h (inv_mul_cancel u)

private lemma filter_isSwap_eq_image_transpositionPairs (n : ℕ)
    [DecidablePred (fun σ : Equiv.Perm (Fin n) ↦ σ.IsSwap)] :
    Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.IsSwap) =
      (Equiv.Perm.transpositionPairs n).image (fun p ↦ Equiv.swap p.1 p.2) := by
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
    Equiv.Perm.mem_transpositionPairs_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, hab, rfl⟩
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨(a, b), hlt, rfl⟩
    · exact ⟨(b, a), hgt, Equiv.swap_comm b a⟩
  · rintro ⟨⟨a, b⟩, hlt, rfl⟩
    exact ⟨a, b, hlt.ne, rfl⟩

private lemma card_filter_isSwap (n : ℕ)
    [DecidablePred (fun σ : Equiv.Perm (Fin n) ↦ σ.IsSwap)] :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.IsSwap)).card = n.choose 2 := by
  rw [filter_isSwap_eq_image_transpositionPairs, Finset.card_image_of_injOn,
    Equiv.Perm.card_transpositionPairs]
  intro p₁ hp₁ p₂ hp₂ heq
  dsimp only at heq
  have h1 := Equiv.Perm.mem_transpositionPairs_iff.mp hp₁
  have h2 := Equiv.Perm.mem_transpositionPairs_iff.mp hp₂
  have hsupp : ({p₁.1, p₁.2} : Finset (Fin n)) = {p₂.1, p₂.2} := by
    rw [← Equiv.Perm.supportFinset_swap h1.ne, heq, Equiv.Perm.supportFinset_swap h2.ne]
  have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := hsupp ▸ by simp
  have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := hsupp ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
  rcases hm1 with h11 | h12 <;> rcases hm2 with h21 | h22
  · exact absurd (h11.trans h21.symm) h1.ne
  · exact Prod.ext h11 h22
  · exact absurd (lt_trans (h12 ▸ h1) (h21 ▸ h2)) (lt_irrefl _)
  · exact absurd (h12.trans h22.symm) h1.ne

private lemma natCard_setOf_isSwap (n : ℕ) :
    Nat.card {σ : Equiv.Perm (Fin n) | σ.IsSwap} = n.choose 2 := by
  classical
  rw [Nat.card_eq_fintype_card,
    Fintype.card_of_subtype (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.IsSwap))
      (fun _ ↦ by simp)]
  exact card_filter_isSwap n

/-- `SimpleGraph.transpositionGraph n` is regular of degree $\binom{n}{2}$. -/
theorem isRegularOfDegree_transpositionGraph (n : ℕ) :
    (transpositionGraph n).IsRegularOfDegree (n.choose 2) := by
  let _ : DecidableRel (rightCayley {σ : Equiv.Perm (Fin n) | σ.IsSwap}).Adj :=
    instDecidableRelTranspositionGraphAdj n
  rw [← natCard_setOf_isSwap n]
  exact isRegularOfDegree_rightCayley _ (fun h ↦ isSwap_ne_one h rfl) (setOf_isSwap_inv n)

/-- `SimpleGraph.transpositionGraph n` is connected for all $n \in \mathbb{N}$. -/
theorem connected_transpositionGraph (n : ℕ) : (transpositionGraph n).Connected :=
  connected_rightCayley_of_closure_eq_top Equiv.Perm.closure_isSwap

/-- `SimpleGraph.transpositionGraph n` is $2$-colorable (bipartite) via permutation parity. -/
theorem colorable_two_transpositionGraph (n : ℕ) : (transpositionGraph n).Colorable 2 := by
  refine Coloring.colorable
    (Coloring.mk (fun σ ↦ if Equiv.Perm.sign σ = 1 then (0 : Fin 2) else 1) ?_)
  intro u v huv
  have hsign : Equiv.Perm.sign (v * u⁻¹) = -1 :=
    Equiv.Perm.IsSwap.sign_eq ((transpositionGraph_adj_iff_isSwap u v).mp huv)
  have hv : Equiv.Perm.sign v = -Equiv.Perm.sign u := by
    calc Equiv.Perm.sign v = Equiv.Perm.sign ((v * u⁻¹) * u) := by simp
      _ = Equiv.Perm.sign (v * u⁻¹) * Equiv.Perm.sign u := map_mul _ _ _
      _ = -Equiv.Perm.sign u := by rw [hsign, neg_one_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign u) with hu | hu <;>
    simp [hu, hv]

/-- `SimpleGraph.transpositionGraph n` is edge-transitive for all $n \in \mathbb{N}$. -/
theorem isEdgeTransitive_transpositionGraph (n : ℕ) :
    (transpositionGraph n).IsEdgeTransitive := by
  refine isEdgeTransitive_rightCayley (setOf_isSwap_inv n) (isConjInvariant_isSwap n) ?_
  rintro s ⟨a, b, hab, rfl⟩ t ⟨c, d, hcd, rfl⟩
  exact Equiv.Perm.isConj_swap hab hcd

end TranspositionGraphBasic

section TranspositionGraphDistance

private lemma card_sub_orbitCount_le_walk_length {n : ℕ} :
    ∀ {u v : Equiv.Perm (Fin n)} (p : (transpositionGraph n).Walk u v),
      n - TauCeti.orbitCount (v * u⁻¹) ≤ p.length
  | _, _, .nil => by simp [Fintype.card_fin]
  | u, v, .cons (v := w) hadj q => by
    have hq := card_sub_orbitCount_le_walk_length q
    rcases (transpositionGraph_adj_iff_isSwap u w).mp hadj with ⟨a, b, _, hwu⟩
    have heq : v * u⁻¹ = (v * w⁻¹) * Equiv.swap a b := by
      rw [← hwu]; simp [mul_assoc]
    have hstep : TauCeti.orbitCount (v * w⁻¹) ≤ TauCeti.orbitCount (v * u⁻¹) + 1 :=
      heq ▸ (v * w⁻¹).orbitCount_le_orbitCount_mul_swap_add_one a b
    have hle : TauCeti.orbitCount (v * w⁻¹) ≤ n := by
      simpa [Nat.card_eq_fintype_card, Fintype.card_fin] using
        Equiv.Perm.orbitCount_le_card (v * w⁻¹)
    rw [Walk.length_cons]
    omega

private lemma eq_one_of_orbitCount_eq_card {α : Type*} [Fintype α]
    {σ : Equiv.Perm α} (h : TauCeti.orbitCount σ = Fintype.card α) : σ = 1 := by
  by_contra hne
  have hlt := TauCeti.orbitCount_lt_card_of_ne_one hne
  rw [Nat.card_eq_fintype_card] at hlt
  omega

private lemma dist_one_le_card_sub_orbitCount {n : ℕ} :
    ∀ k : ℕ, ∀ σ : Equiv.Perm (Fin n), n - TauCeti.orbitCount σ = k →
      (transpositionGraph n).dist 1 σ ≤ n - TauCeti.orbitCount σ
  | 0, σ, hk => by
    have hle : TauCeti.orbitCount σ ≤ n := by
      simpa [Nat.card_eq_fintype_card, Fintype.card_fin] using Equiv.Perm.orbitCount_le_card σ
    have heq : TauCeti.orbitCount σ = Fintype.card (Fin n) := by
      rw [Fintype.card_fin]; omega
    have hσ : σ = 1 := eq_one_of_orbitCount_eq_card heq
    simp [hσ]
  | k + 1, σ, hk => by
    have hσ1 : σ ≠ 1 := by
      rintro rfl
      simp [Fintype.card_fin] at hk
    have hmv : ∃ a : Fin n, σ a ≠ a := by
      by_contra! hall
      exact hσ1 (Equiv.ext hall)
    obtain ⟨a, ha⟩ := hmv
    set b : Fin n := σ a
    set τ : Equiv.Perm (Fin n) := Equiv.swap a b * σ
    have hsc : σ.SameCycle a b := ⟨1, rfl⟩
    have horb : TauCeti.orbitCount τ = TauCeti.orbitCount σ + 1 :=
      TauCeti.orbitCount_swap_mul_of_sameCycle ha.symm hsc
    have hτ_k : n - TauCeti.orbitCount τ = k := by omega
    have ih := dist_one_le_card_sub_orbitCount k τ hτ_k
    have hadj : (transpositionGraph n).Adj τ σ := by
      rw [transpositionGraph_adj_iff_isSwap]
      have hmul : σ * τ⁻¹ = Equiv.swap a b := by
        simp [τ]
      rw [hmul]
      exact ⟨a, b, ha.symm, rfl⟩
    have htri : (transpositionGraph n).dist 1 σ ≤
        (transpositionGraph n).dist 1 τ + (transpositionGraph n).dist τ σ :=
      (connected_transpositionGraph n).dist_triangle
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at htri
    omega

/-- **Exact shortest-path metric on $T_n$**: for all $u, v \in \mathfrak{S}_n$,
$$\mathrm{dist}_{T_n}(u, v) = n - \mathrm{cyc}(v u^{-1}),$$
where $\mathrm{cyc}(v u^{-1})$ counts the permutation cycles of $v u^{-1}$ (including fixed
points). -/
theorem dist_transpositionGraph_eq_card_sub_orbitCount {n : ℕ} (u v : Equiv.Perm (Fin n)) :
    (transpositionGraph n).dist u v = n - TauCeti.orbitCount (v * u⁻¹) := by
  have hshift : (transpositionGraph n).dist u v = (transpositionGraph n).dist 1 (v * u⁻¹) := by
    have h := (dist_rightCayley_mul_right {σ : Equiv.Perm (Fin n) | σ.IsSwap} u⁻¹ u v).symm
    simpa [transpositionGraph_def] using h
  rw [hshift]
  apply le_antisymm
  · exact dist_one_le_card_sub_orbitCount (n - TauCeti.orbitCount (v * u⁻¹)) (v * u⁻¹) rfl
  · obtain ⟨p, hp⟩ := (connected_transpositionGraph n).exists_walk_length_eq_dist 1 (v * u⁻¹)
    rw [← hp]
    simpa using card_sub_orbitCount_le_walk_length p

/-- The extended diameter of `SimpleGraph.transpositionGraph n` equals `n - 1` for all
$n \in \mathbb{N}$. -/
theorem ediam_transpositionGraph (n : ℕ) : (transpositionGraph n).ediam = ((n - 1 : ℕ) : ℕ∞) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ediam_eq_zero_of_subsingleton
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    apply le_antisymm
    · refine ediam_le_of_edist_le fun u v ↦ ?_
      rw [← (connected_transpositionGraph n u v).coe_dist_eq_edist,
        dist_transpositionGraph_eq_card_sub_orbitCount]
      have hpos : 1 ≤ TauCeti.orbitCount (v * u⁻¹) := (v * u⁻¹).orbitCount_pos
      exact_mod_cast (by omega : n - TauCeti.orbitCount (v * u⁻¹) ≤ n - 1)
    · have hrot : (transpositionGraph n).dist 1 (_root_.finRotate n) = n - 1 := by
        rw [dist_transpositionGraph_eq_card_sub_orbitCount, inv_one, mul_one,
          TauCeti.orbitCount_finRotate, ite_eq_right hn.ne']
      rw [← hrot, (connected_transpositionGraph n 1 (_root_.finRotate n)).coe_dist_eq_edist]
      exact edist_le_ediam

/-- The diameter of `SimpleGraph.transpositionGraph n` equals `n - 1` for all $n \in \mathbb{N}$.
-/
theorem diam_transpositionGraph (n : ℕ) : (transpositionGraph n).diam = n - 1 := by
  rw [diam, ediam_transpositionGraph, ENat.toNat_natCast]

end TranspositionGraphDistance

section TranspositionGraphSpectrum

/-- On the transposition conjugacy class $\{σ \in \mathfrak{S}_n : \sigma.\mathrm{IsSwap}\}$, the
normalized normal Cayley character value of the complex Specht module `TauCeti.spechtModuleℂ lam`
equals the total cell content `lam.totalContent`. -/
theorem normalCayleyCharVal_isSwap_spechtModuleℂ {n : ℕ} (lam : n.Partition) :
    normalCayleyCharVal {σ : Equiv.Perm (Fin n) | σ.IsSwap} (TauCeti.spechtModuleℂ lam).ρ =
      (lam.totalContent : ℂ) := by
  classical
  rcases lt_or_ge n 2 with hn2 | hn2
  · have hno : ∀ σ : Equiv.Perm (Fin n), ¬ σ.IsSwap := fun σ ⟨a, b, hab, _⟩ ↦ by
      have ha := a.isLt; have hb := b.isLt; simp [Fin.ext_iff] at hab; omega
    have hlhs :
        normalCayleyCharVal {σ : Equiv.Perm (Fin n) | σ.IsSwap} (TauCeti.spechtModuleℂ lam).ρ =
          0 := by
      simp [normalCayleyCharVal_def, hno]
    have hzero : lam.totalContent = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : n ≤ 1) with rfl | rfl
      · have hcells : (YoungDiagram.ofPartition lam).cells = ∅ :=
          Finset.card_eq_zero.mp (YoungDiagram.card_ofPartition lam)
        simp [Nat.Partition.totalContent_def, YoungDiagram.contentSum_def, hcells]
      · rw [Subsingleton.elim lam (Nat.Partition.indiscrete 1),
          Nat.Partition.totalContent_indiscrete]
        norm_num
    rw [hlhs, hzero, Int.cast_zero]
  · let u : Fin n := ⟨0, by omega⟩
    let v : Fin n := ⟨1, by omega⟩
    have huv : u ≠ v := by simp [u, v, Fin.ext_iff]
    let S : Set (Equiv.Perm (Fin n)) := {σ : Equiv.Perm (Fin n) | σ.IsSwap}
    have hcard_swaps :
        (@Finset.filter (Equiv.Perm (Fin n)) (· ∈ S) (fun _ ↦ Classical.propDecidable _)
          Finset.univ).card = n.choose 2 := by
      convert card_filter_isSwap n
    have hconst : ∀ σ ∈ @Finset.filter (Equiv.Perm (Fin n)) (· ∈ S)
        (fun _ ↦ Classical.propDecidable _) Finset.univ,
        Representation.character (TauCeti.spechtModuleℂ lam).ρ σ =
          (TauCeti.spechtChar lam (Equiv.swap u v) : ℂ) :=
      fun σ hσ ↦ by
        rcases (Finset.mem_filter.mp hσ).2 with ⟨a, b, hab, rfl⟩
        have hc := Equiv.Perm.isConj_swap hab huv
        change (TauCeti.spechtModuleℂ lam).character (Equiv.swap a b) = _
        rw [TauCeti.character_spechtModuleℂ_intCast, TauCeti.spechtChar_eq_of_isConj lam hc]
    rw [normalCayleyCharVal_eq_sum_div_finrank, Finset.sum_congr rfl hconst, Finset.sum_const,
      hcard_swaps, nsmul_eq_mul, TauCeti.finrank_spechtModuleℂ]
    have hid := congrArg (Int.cast : ℤ → ℂ) (TauCeti.choose_two_mul_spechtChar_swap lam huv)
    rw [← lam.totalContent_def] at hid
    push_cast at hid
    have hdim_ne : (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (TauCeti.finrank_spechtModule_pos (R := ℚ) lam).ne'
    rw [hid, mul_div_cancel_left₀ _ hdim_ne]

private lemma spechtModuleℂ_isIrreducible (n : ℕ) (lam : n.Partition) :
    Representation.IsIrreducible (TauCeti.spechtModuleℂ lam).ρ :=
  FDRep.isIrreducible_of_simple (TauCeti.spechtModuleℂ lam)

private lemma spechtModuleℂ_pairwise_isEmpty_equiv (n : ℕ) :
    Pairwise fun lam μ : n.Partition ↦
      IsEmpty (Representation.Equiv (TauCeti.spechtModuleℂ lam).ρ (TauCeti.spechtModuleℂ μ).ρ) :=
  fun _ _ hne ↦ ⟨fun e ↦ hne (TauCeti.spechtModuleℂ_character_injective
    (Representation.char_iso e))⟩

private lemma card_partition_eq_card_conjClasses (n : ℕ) :
    Nat.card n.Partition = Nat.card (ConjClasses (Equiv.Perm (Fin n))) :=
  Nat.card_congr (TauCeti.partitionEquivConjClasses n)

/-- **Adjacency characteristic polynomial of $T_n$**: over $\mathbb{R}$,
$$\chi_{T_n}(X) = \prod_{\lambda \vdash n} \bigl(X - \kappa(\lambda)\bigr)^{(f^\lambda)^2}.$$ -/
theorem charpoly_adjMatrix_transpositionGraph (n : ℕ) :
    ((transpositionGraph n).adjMatrix ℝ).charpoly =
      ∏ lam : n.Partition,
        (Polynomial.X - Polynomial.C (lam.totalContent : ℝ)) ^
          (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) ^ 2) := by
  let _ := spechtModuleℂ_isIrreducible n
  let _ : DecidableRel (rightCayley {σ : Equiv.Perm (Fin n) | σ.IsSwap}).Adj :=
    instDecidableRelTranspositionGraphAdj n
  have hcp := charpoly_adjMatrix_rightCayley
    (S := {σ : Equiv.Perm (Fin n) | σ.IsSwap})
    (fun h ↦ isSwap_ne_one h rfl) (setOf_isSwap_inv n) (isConjInvariant_isSwap n)
    (fun lam : n.Partition ↦ (TauCeti.spechtModuleℂ lam).ρ)
    (spechtModuleℂ_pairwise_isEmpty_equiv n) (card_partition_eq_card_conjClasses n)
  change ((transpositionGraph n).adjMatrix ℝ).charpoly = _ at hcp
  refine hcp.trans (Finset.prod_congr rfl fun lam _ ↦ ?_)
  rw [normalCayleyCharVal_isSwap_spechtModuleℂ, Complex.intCast_re]

/-- **Adjacency spectrum multiset of $T_n$**: `(transpositionGraph n).adjSpectrum` equals the
sum over $\lambda \vdash n$ of $(f^\lambda)^2$ copies of $\kappa(\lambda)$. -/
theorem adjSpectrum_transpositionGraph (n : ℕ) :
    (transpositionGraph n).adjSpectrum =
      ∑ lam : n.Partition,
        (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) ^ 2) • {(lam.totalContent : ℝ)} := by
  let _ := spechtModuleℂ_isIrreducible n
  let _ : DecidableRel (rightCayley {σ : Equiv.Perm (Fin n) | σ.IsSwap}).Adj :=
    instDecidableRelTranspositionGraphAdj n
  have hsp := adjSpectrum_rightCayley
    (S := {σ : Equiv.Perm (Fin n) | σ.IsSwap})
    (fun h ↦ isSwap_ne_one h rfl) (setOf_isSwap_inv n) (isConjInvariant_isSwap n)
    (fun lam : n.Partition ↦ (TauCeti.spechtModuleℂ lam).ρ)
    (spechtModuleℂ_pairwise_isEmpty_equiv n) (card_partition_eq_card_conjClasses n)
  change (transpositionGraph n).adjSpectrum = _ at hsp
  refine hsp.trans (Finset.sum_congr rfl fun lam _ ↦ ?_)
  rw [normalCayleyCharVal_isSwap_spechtModuleℂ, Complex.intCast_re]

/-- **Eigenvalue multiplicity formula for $T_n$**: the multiplicity of $\theta \in \mathbb{R}$ as
an adjacency eigenvalue of $T_n$ equals $\sum_{\lambda \vdash n,\, \kappa(\lambda) = \theta}
(f^\lambda)^2$. -/
theorem count_adjSpectrum_transpositionGraph (n : ℕ) (θ : ℝ) :
    (transpositionGraph n).adjSpectrum.count θ =
      (let _ := Classical.propDecidable
       ∑ lam : n.Partition,
         if (lam.totalContent : ℝ) = θ then
           Module.finrank ℂ (TauCeti.spechtModuleℂ lam) ^ 2
         else 0) := by
  classical
  let _ := spechtModuleℂ_isIrreducible n
  let _ : DecidableRel (rightCayley {σ : Equiv.Perm (Fin n) | σ.IsSwap}).Adj :=
    instDecidableRelTranspositionGraphAdj n
  have hem := count_adjSpectrum_rightCayley
    (S := {σ : Equiv.Perm (Fin n) | σ.IsSwap})
    (fun h ↦ isSwap_ne_one h rfl) (setOf_isSwap_inv n) (isConjInvariant_isSwap n)
    (fun lam : n.Partition ↦ (TauCeti.spechtModuleℂ lam).ρ)
    (spechtModuleℂ_pairwise_isEmpty_equiv n) (card_partition_eq_card_conjClasses n) θ
  change (transpositionGraph n).adjSpectrum.count θ = _ at hem
  refine hem.trans (Finset.sum_congr rfl fun lam _ ↦ ?_)
  rw [normalCayleyCharVal_isSwap_spechtModuleℂ, Complex.intCast_re]

/-- **Spectral membership characterization for $T_n$**: $\theta \in \mathrm{spec}(T_n)$ iff
$\theta = \kappa(\lambda)$ for some partition $\lambda \vdash n$. -/
theorem mem_adjSpectrum_transpositionGraph_iff (n : ℕ) (θ : ℝ) :
    θ ∈ (transpositionGraph n).adjSpectrum ↔
      ∃ lam : n.Partition, (lam.totalContent : ℝ) = θ := by
  let _ := spechtModuleℂ_isIrreducible n
  let _ : DecidableRel (rightCayley {σ : Equiv.Perm (Fin n) | σ.IsSwap}).Adj :=
    instDecidableRelTranspositionGraphAdj n
  have hm := mem_adjSpectrum_rightCayley_iff
    (S := {σ : Equiv.Perm (Fin n) | σ.IsSwap})
    (fun h ↦ isSwap_ne_one h rfl) (setOf_isSwap_inv n) (isConjInvariant_isSwap n)
    (fun lam : n.Partition ↦ (TauCeti.spechtModuleℂ lam).ρ)
    (spechtModuleℂ_pairwise_isEmpty_equiv n) (card_partition_eq_card_conjClasses n) θ
  change θ ∈ (transpositionGraph n).adjSpectrum ↔ _ at hm
  rw [hm]
  refine exists_congr fun lam ↦ ?_
  rw [normalCayleyCharVal_isSwap_spechtModuleℂ, Complex.intCast_re]

/-- For every partition $\lambda \vdash n$, its total cell content $\kappa(\lambda)$ belongs to the
adjacency spectrum of $T_n$. -/
theorem totalContent_mem_adjSpectrum_transpositionGraph (n : ℕ) (lam : n.Partition) :
    (lam.totalContent : ℝ) ∈ (transpositionGraph n).adjSpectrum :=
  (mem_adjSpectrum_transpositionGraph_iff n (lam.totalContent : ℝ)).mpr ⟨lam, rfl⟩

/-- **Integrality of $T_n$**: every adjacency eigenvalue of $T_n$ is an integer. -/
theorem exists_int_eq_of_mem_adjSpectrum_transpositionGraph (n : ℕ) {θ : ℝ}
    (hθ : θ ∈ (transpositionGraph n).adjSpectrum) :
    ∃ k : ℤ, (k : ℝ) = θ := by
  obtain ⟨lam, hlam⟩ := (mem_adjSpectrum_transpositionGraph_iff n θ).mp hθ
  exact ⟨lam.totalContent, hlam⟩

private lemma count_adjSpectrum_neg_of_colorable_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcol : G.Colorable 2) (θ : ℝ) :
    G.adjSpectrum.count (-θ) = G.adjSpectrum.count θ := by
  obtain ⟨c⟩ := hcol
  let ε : V → ℝ := fun v ↦ if c v = 0 then 1 else -1
  have hε_sq : ∀ v, ε v * ε v = 1 := fun v ↦ by dsimp [ε]; split_ifs <;> norm_num
  have hε_adj : ∀ ⦃u v⦄, G.Adj u v → ε u = -ε v := fun u v huv ↦ by
    have hne : c u ≠ c v := c.valid huv
    have hu := (c u).isLt
    have hv := (c v).isLt
    dsimp [ε]
    split_ifs with h1 h2 h2
    · exact absurd (h1.trans h2.symm) hne
    · norm_num
    · norm_num
    · have h1' : (c u).val ≠ 0 := fun h ↦ h1 (Fin.ext h)
      have h2' : (c v).val ≠ 0 := fun h ↦ h2 (Fin.ext h)
      exact absurd (Fin.ext (by omega)) hne
  have hmul : ∀ v : V → ℝ, G.adjMatrix ℝ *ᵥ (fun x ↦ ε x * v x) =
      fun x ↦ -(ε x * (G.adjMatrix ℝ *ᵥ v) x) := by
    intro v
    ext x
    simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, boole_mul, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs with hxy
    · rw [hε_adj hxy]; ring
    · simp
  let T : (V → ℝ) ≃ₗ[ℝ] (V → ℝ) :=
    { toFun := fun v x ↦ ε x * v x
      invFun := fun v x ↦ ε x * v x
      map_add' := fun u v ↦ by ext x; dsimp; ring
      map_smul' := fun r v ↦ by ext x; dsimp; ring
      left_inv := fun v ↦ by ext x; dsimp; rw [← mul_assoc, hε_sq, one_mul]
      right_inv := fun v ↦ by ext x; dsimp; rw [← mul_assoc, hε_sq, one_mul] }
  have hT : ∀ {μ : ℝ} {v : V → ℝ},
      v ∈ Module.End.eigenspace (Matrix.toLin' (G.adjMatrix ℝ)) μ →
        T v ∈ Module.End.eigenspace (Matrix.toLin' (G.adjMatrix ℝ)) (-μ) := by
    intro μ v hv
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply', Matrix.mulVecLin_apply] at hv ⊢
    ext x
    change (G.adjMatrix ℝ *ᵥ fun y ↦ ε y * v y) x = ((-μ) • T v) x
    rw [hmul v, hv]
    simp [T]; ring
  rw [G.count_adjSpectrum, G.count_adjSpectrum]
  exact LinearEquiv.finrank_eq
    { toFun := fun ⟨v, hv⟩ ↦ ⟨T v, by simpa using hT hv⟩
      invFun := fun ⟨v, hv⟩ ↦ ⟨T v, hT hv⟩
      map_add' := fun _ _ ↦ Subtype.ext (T.map_add _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (T.map_smul _ _)
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (T.left_inv v)
      right_inv := fun ⟨v, _⟩ ↦ Subtype.ext (T.left_inv v) }

/-- **Bipartite multiplicity symmetry of $T_n$**: `adjSpectrum.count (-θ) =
adjSpectrum.count θ`. -/
theorem count_adjSpectrum_transpositionGraph_neg (n : ℕ) (θ : ℝ) :
    (transpositionGraph n).adjSpectrum.count (-θ) =
      (transpositionGraph n).adjSpectrum.count θ :=
  count_adjSpectrum_neg_of_colorable_two (colorable_two_transpositionGraph n) θ

/-- **Bipartite spectral symmetry of $T_n$**: $-\theta \in \mathrm{spec}(T_n) \iff
\theta \in \mathrm{spec}(T_n)$, with matching multiplicities. -/
theorem neg_mem_adjSpectrum_transpositionGraph_iff (n : ℕ) (θ : ℝ) :
    -θ ∈ (transpositionGraph n).adjSpectrum ↔ θ ∈ (transpositionGraph n).adjSpectrum := by
  rw [← Multiset.count_pos, count_adjSpectrum_transpositionGraph_neg, Multiset.count_pos]

end TranspositionGraphSpectrum

/-! ### 4. Concrete Witnesses and Non-Normal Sharpness Counterexample -/

section Witnesses

/-- Graph isomorphism between the transposition graph $T_2$ and the path graph $P_2$. -/
def transpositionGraphTwoIsoPathGraphTwo : transpositionGraph 2 ≃g pathGraph 2 where
  toEquiv :=
    { toFun := fun σ ↦ if σ 0 = 0 then 0 else 1
      invFun := fun i ↦ if i = 0 then 1 else Equiv.swap 0 1
      left_inv := fun σ ↦ by
        have h0 := (σ 0).isLt; have h1 := (σ 1).isLt
        have hne : (σ 0).val ≠ (σ 1).val := Fin.val_ne_of_ne (σ.injective.ne (by decide))
        by_cases hs : σ 0 = 0
        · have hv : (σ 0).val = 0 := congrArg Fin.val hs
          simp only [hs, ↓reduceIte]
          refine Equiv.ext fun x ↦ Fin.ext ?_
          fin_cases x <;> dsimp <;> omega
        · have hv : (σ 0).val ≠ 0 := fun h ↦ hs (Fin.ext h)
          simp only [hs, ↓reduceIte]
          refine Equiv.ext fun x ↦ Fin.ext ?_
          fin_cases x <;> dsimp [Equiv.swap_apply_def] <;> omega
      right_inv := fun i ↦ by fin_cases i <;> decide }
  map_rel_iff' {u v} := by
    have hcases : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap 0 1 := fun σ ↦ by
      have h0 := (σ 0).isLt; have h1 := (σ 1).isLt
      have hne : (σ 0).val ≠ (σ 1).val := Fin.val_ne_of_ne (σ.injective.ne (by decide))
      by_cases hs : σ 0 = 0
      · have hv : (σ 0).val = 0 := congrArg Fin.val hs
        left; refine Equiv.ext fun x ↦ Fin.ext ?_; fin_cases x <;> dsimp <;> omega
      · have hv : (σ 0).val ≠ 0 := fun h ↦ hs (Fin.ext h)
        right; refine Equiv.ext fun x ↦ Fin.ext ?_
        fin_cases x <;> dsimp [Equiv.swap_apply_def] <;> omega
    rcases hcases u with rfl | rfl <;> rcases hcases v with rfl | rfl <;> decide

/-- The real adjacency characteristic polynomial of $T_2$ is $X^2 - 1$. -/
theorem charpoly_adjMatrix_transpositionGraph_two :
    ((transpositionGraph 2).adjMatrix ℝ).charpoly = Polynomial.X ^ 2 - 1 := by
  rw [← Matrix.charpoly_reindex (EquivLike.toEquiv transpositionGraphTwoIsoPathGraphTwo),
    transpositionGraphTwoIsoPathGraphTwo.reindex_adjMatrix ℝ,
    Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two]
  simp [pathGraph_adj, adjMatrix_apply]
  ring

private lemma partition_three_univ :
    (Finset.univ : Finset (3 : ℕ).Partition) =
      {Nat.Partition.indiscrete 3, TauCeti.Nat.Partition.singletonSecondRow 1,
        TauCeti.Nat.Partition.ones 3} := by
  ext lam
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hsort :
      lam.parts.sort (· ≥ ·) = [3] ∨ lam.parts.sort (· ≥ ·) = [2, 1] ∨
        lam.parts.sort (· ≥ ·) = [1, 1, 1] := by
    have hs := Multiset.pairwise_sort lam.parts (· ≥ ·)
    have hp : ∀ x ∈ lam.parts.sort (· ≥ ·), 0 < x := fun _ hx ↦ lam.parts_pos (by simpa using hx)
    have hsum : (lam.parts.sort (· ≥ ·)).sum = 3 := lam.sum_sort_parts
    generalize lam.parts.sort (· ≥ ·) = w at hs hp hsum ⊢
    rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
    all_goals simp_all
    all_goals omega
  rcases hsort with h | h | h
  · left; refine Nat.Partition.sort_parts_injective ?_; dsimp only; rw [h]; simp
  · right; left; exact Nat.Partition.sort_parts_injective
      (h.trans (TauCeti.Nat.Partition.sort_parts_singletonSecondRow 1).symm)
  · right; right; refine Nat.Partition.sort_parts_injective ?_; dsimp only; rw [h]
    have hrep : ∀ k : ℕ, (Multiset.replicate k (1 : ℕ)).sort (· ≥ ·) = List.replicate k 1 :=
      fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Multiset.replicate_succ, Multiset.sort_cons _ _ _
            (fun b hb ↦ by simp [Multiset.mem_replicate.mp hb]), ih]
          rfl
    rw [TauCeti.Nat.Partition.ones_parts, hrep 3]
    rfl

/-- Concrete `[Nontrivial]` witness for $T_3$: diameter $2$ and exact eigenvalues $3, 0, -3$ with
multiplicities $1, 4, 1$. -/
theorem transpositionGraph_three_witness :
    (transpositionGraph 3).diam = 2 ∧
      (transpositionGraph 3).adjSpectrum.count 3 = 1 ∧
      (transpositionGraph 3).adjSpectrum.count 0 = 4 ∧
      (transpositionGraph 3).adjSpectrum.count (-3) = 1 := by
  let p₁ : (3 : ℕ).Partition := Nat.Partition.indiscrete 3
  let p₂ : (3 : ℕ).Partition := TauCeti.Nat.Partition.singletonSecondRow 1
  let p₃ : (3 : ℕ).Partition := TauCeti.Nat.Partition.ones 3
  have hk₁ : p₁.totalContent = 3 := Nat.Partition.totalContent_indiscrete_three
  have hk₂ : p₂.totalContent = 0 := Nat.Partition.totalContent_singletonSecondRow_one
  have hk₃ : p₃.totalContent = -3 := Nat.Partition.totalContent_ones_three
  have hne₁₂ : p₁ ≠ p₂ := fun h ↦ by have := congrArg Nat.Partition.totalContent h; omega
  have hne₁₃ : p₁ ≠ p₃ := fun h ↦ by have := congrArg Nat.Partition.totalContent h; omega
  have hne₂₃ : p₂ ≠ p₃ := fun h ↦ by have := congrArg Nat.Partition.totalContent h; omega
  have hp₁ : p₁ ∉ ({p₂, p₃} : Finset (3 : ℕ).Partition) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne₁₂, hne₁₃⟩
  have hp₂ : p₂ ∉ ({p₃} : Finset (3 : ℕ).Partition) := by simp [hne₂₃]
  have hd₁ : Module.finrank ℂ (TauCeti.spechtModuleℂ p₁) = 1 := by
    rw [TauCeti.finrank_spechtModuleℂ, TauCeti.finrank_spechtModule_indiscrete]
  have hd₂ : Module.finrank ℂ (TauCeti.spechtModuleℂ p₂) = 2 := by
    rw [TauCeti.finrank_spechtModuleℂ, TauCeti.finrank_spechtModule_singletonSecondRow]
  have hd₃ : Module.finrank ℂ (TauCeti.spechtModuleℂ p₃) = 1 := by
    rw [TauCeti.finrank_spechtModuleℂ, TauCeti.finrank_spechtModule_ones]
  have heval : ∀ θ : ℝ,
      (transpositionGraph 3).adjSpectrum.count θ =
        (if (3 : ℝ) = θ then 1 else 0) + (if (0 : ℝ) = θ then 4 else 0) +
          (if (-3 : ℝ) = θ then 1 else 0) := by
    intro θ
    rw [count_adjSpectrum_transpositionGraph, partition_three_univ]
    change ∑ lam ∈ insert p₁ (insert p₂ {p₃}), _ = _
    rw [Finset.sum_insert hp₁, Finset.sum_insert hp₂, Finset.sum_singleton]
    simp only [hk₁, hk₂, hk₃, hd₁, hd₂, hd₃, Int.cast_ofNat, Int.cast_neg, Int.cast_zero, one_pow]
    norm_num; rw [add_assoc]
  refine ⟨by rw [diam_transpositionGraph], ?_, ?_, ?_⟩ <;> [rw [heval 3]; rw [heval 0];
      rw [heval (-3)]] <;> norm_num

/-- **Conjugation-invariance sharpness counterexample**: on $\mathfrak{S}_3$ with the
symmetric loopless non-normal connection set $S = \{(0\; 1)\}$, the irreducible
$2$-dimensional Specht representation $\rho = S_{\mathbb{C}}^{(2, 1)}$ has normalized character
value $0$, yet $0 \notin \mathrm{spec}(\mathrm{Cay}(\mathfrak{S}_3, S))$. -/
theorem nonNormal_cayley_s3_counterexample :
    (1 : Equiv.Perm (Fin 3)) ∉ ({Equiv.swap (0 : Fin 3) 1} : Set (Equiv.Perm (Fin 3))) ∧
      ({Equiv.swap (0 : Fin 3) 1} : Set (Equiv.Perm (Fin 3)))⁻¹ =
        {Equiv.swap (0 : Fin 3) 1} ∧
      ¬ (∀ s ∈ ({Equiv.swap (0 : Fin 3) 1} : Set (Equiv.Perm (Fin 3))),
        ∀ t : Equiv.Perm (Fin 3),
          t * s * t⁻¹ ∈ ({Equiv.swap (0 : Fin 3) 1} : Set (Equiv.Perm (Fin 3)))) ∧
      Representation.IsIrreducible
        (TauCeti.spechtModuleℂ (TauCeti.Nat.Partition.singletonSecondRow 1)).ρ ∧
      Module.finrank ℂ (TauCeti.spechtModuleℂ (TauCeti.Nat.Partition.singletonSecondRow 1)) = 2 ∧
      (normalCayleyCharVal {Equiv.swap (0 : Fin 3) 1}
        (TauCeti.spechtModuleℂ (TauCeti.Nat.Partition.singletonSecondRow 1)).ρ).re = 0 ∧
      ∀ [DecidableRel
          (rightCayley ({Equiv.swap (0 : Fin 3) 1} : Set (Equiv.Perm (Fin 3)))).Adj],
        (normalCayleyCharVal {Equiv.swap (0 : Fin 3) 1}
          (TauCeti.spechtModuleℂ (TauCeti.Nat.Partition.singletonSecondRow 1)).ρ).re ∉
            (rightCayley
              ({Equiv.swap (0 : Fin 3) 1} : Set (Equiv.Perm (Fin 3)))).adjSpectrum := by
  classical
  let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let S : Set (Equiv.Perm (Fin 3)) := {s}
  let μ : (3 : ℕ).Partition := TauCeti.Nat.Partition.singletonSecondRow 1
  let ρ : Representation ℂ (Equiv.Perm (Fin 3)) (TauCeti.spechtModuleℂ μ) :=
    (TauCeti.spechtModuleℂ μ).ρ
  have h1 : (1 : Equiv.Perm (Fin 3)) ∉ S := fun h ↦ by
    have hs1 : (1 : Equiv.Perm (Fin 3)) = s := h
    have h0 : (1 : Equiv.Perm (Fin 3)) 0 = s 0 := congrArg (fun f : Equiv.Perm (Fin 3) ↦ f 0) hs1
    exact absurd h0 (by decide)
  have hSymm : S⁻¹ = S := by
    ext x; simp only [S, Set.mem_inv, Set.mem_singleton_iff]; rw [inv_eq_iff_eq_inv]; simp [s]
  have hNotConj : ¬ (∀ g ∈ S, ∀ t : Equiv.Perm (Fin 3), t * g * t⁻¹ ∈ S) := fun h ↦ by
    have heq : Equiv.swap (1 : Fin 3) 2 * s * (Equiv.swap (1 : Fin 3) 2)⁻¹ = s := h s rfl _
    exact absurd (congrArg (fun f : Equiv.Perm (Fin 3) ↦ f 0) heq) (by decide)
  have hIrr : ρ.IsIrreducible := spechtModuleℂ_isIrreducible 3 μ
  have hDim : Module.finrank ℂ (TauCeti.spechtModuleℂ μ) = 2 := by
    rw [TauCeti.finrank_spechtModuleℂ, TauCeti.finrank_spechtModule_singletonSecondRow]
  have hswap0 : Representation.character ρ s = 0 := by
    have hid := TauCeti.choose_two_mul_spechtChar_swap μ (by decide : (0 : Fin 3) ≠ 1)
    rw [← Nat.Partition.totalContent_def, Nat.Partition.totalContent_singletonSecondRow_one,
      mul_zero] at hid
    have hpos : (0 : ℤ) < ((Nat.choose 3 2 : ℕ) : ℤ) := by decide
    have hcz : TauCeti.spechtChar μ s = 0 := (mul_eq_zero.mp hid).resolve_left hpos.ne'
    change (TauCeti.spechtModuleℂ μ).character s = 0
    rw [TauCeti.character_spechtModuleℂ_intCast, hcz, Int.cast_zero]
  have hval : (normalCayleyCharVal S ρ).re = 0 := by
    rw [normalCayleyCharVal_eq_sum_div_finrank]
    have hfilt_s : ∀ (inst : DecidablePred (· ∈ S)),
        @Finset.filter _ (· ∈ S) inst Finset.univ = {s} := fun inst ↦ by
      ext x; simp [S]
    simp only [hfilt_s, Finset.sum_singleton, hswap0, zero_div, Complex.zero_re]
  have hnot_spec : ∀ [DecidableRel (rightCayley S).Adj],
      (0 : ℝ) ∉ (rightCayley S).adjSpectrum := fun [DecidableRel (rightCayley S).Adj] hmem ↦ by
    have hpos : 0 < Module.finrank ℝ
        (Module.End.eigenspace (Matrix.toLin' ((rightCayley S).adjMatrix ℝ)) 0) := by
      rw [← (rightCayley S).count_adjSpectrum 0]
      exact Multiset.count_pos.mpr hmem
    have hnt : Nontrivial
        (Module.End.eigenspace (Matrix.toLin' ((rightCayley S).adjMatrix ℝ)) 0) :=
      Module.nontrivial_of_finrank_pos hpos
    obtain ⟨⟨v, hv⟩, hvne⟩ := exists_ne
      (0 : Module.End.eigenspace (Matrix.toLin' ((rightCayley S).adjMatrix ℝ)) 0)
    have hvne' : v ≠ 0 := fun h0 ↦ hvne (Subtype.ext h0)
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply', Matrix.mulVecLin_apply,
      zero_smul] at hv
    apply hvne'; funext g
    have hnb : (rightCayley S).neighborFinset (s * g) = {g} := by
      ext h
      rw [mem_neighborFinset, rightCayley_adj_iff_mem_of_notMem_one h1 hSymm, Finset.mem_singleton]
      constructor
      · intro hmem'
        have heq : h * (s * g)⁻¹ = s := hmem'
        calc h = s * (s * g) := eq_mul_of_mul_inv_eq heq
          _ = (s * s) * g := (mul_assoc _ _ _).symm
          _ = g := by simp [s]
      · rintro rfl
        change h * (s * h)⁻¹ ∈ S
        simp [S, s, mul_inv_rev, Equiv.swap_inv, ← mul_assoc]
    have hvg := congrFun hv (s * g)
    rw [adjMatrix_mulVec_apply, hnb, Finset.sum_singleton] at hvg
    exact hvg
  exact ⟨h1, hSymm, hNotConj, hIrr, hDim, hval,
    fun [DecidableRel (rightCayley S).Adj] ↦ hval ▸ hnot_spec⟩

/-- **Single-conjugacy-class sharpness counterexample**: on $\mathbb{Z}/6\mathbb{Z}$ (written
multiplicatively via `Multiplicative (ZMod 6)`) with symmetric loopless conjugation-invariant
connection set $S = \{2, 3, 4\}$, `SimpleGraph.rightCayley S` is normal yet not edge-transitive.
-/
theorem not_isEdgeTransitive_normal_cayley_zmod6 :
    (1 : Multiplicative (ZMod 6)) ∉
        ({Multiplicative.ofAdd 2, Multiplicative.ofAdd 3, Multiplicative.ofAdd 4} :
          Set (Multiplicative (ZMod 6))) ∧
      ({Multiplicative.ofAdd 2, Multiplicative.ofAdd 3, Multiplicative.ofAdd 4} :
          Set (Multiplicative (ZMod 6)))⁻¹ =
        {Multiplicative.ofAdd 2, Multiplicative.ofAdd 3, Multiplicative.ofAdd 4} ∧
      (∀ s ∈ ({Multiplicative.ofAdd 2, Multiplicative.ofAdd 3, Multiplicative.ofAdd 4} :
          Set (Multiplicative (ZMod 6))),
        ∀ t : Multiplicative (ZMod 6),
          t * s * t⁻¹ ∈ ({Multiplicative.ofAdd 2, Multiplicative.ofAdd 3, Multiplicative.ofAdd 4} :
            Set (Multiplicative (ZMod 6)))) ∧
      ¬ (rightCayley
          ({Multiplicative.ofAdd 2, Multiplicative.ofAdd 3, Multiplicative.ofAdd 4} :
            Set (Multiplicative (ZMod 6)))).IsEdgeTransitive := by
  let s2 : Multiplicative (ZMod 6) := Multiplicative.ofAdd 2
  let s3 : Multiplicative (ZMod 6) := Multiplicative.ofAdd 3
  let s4 : Multiplicative (ZMod 6) := Multiplicative.ofAdd 4
  let S : Set (Multiplicative (ZMod 6)) := {s2, s3, s4}
  have h1 : (1 : Multiplicative (ZMod 6)) ∉ S := by decide
  have hSymm : S⁻¹ = S := by
    ext x
    simp only [Set.mem_inv, S, s2, s3, s4, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases x <;> decide
  have hConj : ∀ s ∈ S, ∀ t : Multiplicative (ZMod 6), t * s * t⁻¹ ∈ S := fun s hs t ↦ by
    simpa [mul_comm t s, mul_assoc] using hs
  have hNotET : ¬ (rightCayley S).IsEdgeTransitive := by
    intro het
    have hadj02 : (rightCayley S).Adj 1 s2 :=
      (rightCayley_adj_iff_mem_of_notMem_one h1 hSymm).mpr (by simp [S])
    have hadj03 : (rightCayley S).Adj 1 s3 :=
      (rightCayley_adj_iff_mem_of_notMem_one h1 hSymm).mpr (by simp [S])
    obtain ⟨σ, hσ⟩ := isEdgeTransitive_iff.mp het _ ((rightCayley S).mem_edgeSet.mpr hadj02)
      _ ((rightCayley S).mem_edgeSet.mpr hadj03)
    have htri : (rightCayley S).Adj 1 s4 ∧ (rightCayley S).Adj s2 s4 := by
      refine ⟨(rightCayley_adj_iff_mem_of_notMem_one h1 hSymm).mpr (by simp [S]),
        (rightCayley_adj_iff_mem_of_notMem_one h1 hSymm).mpr ?_⟩
      left
      decide
    have himg1 : (rightCayley S).Adj (σ 1) (σ s4) := σ.map_rel_iff.mpr htri.1
    have himg2 : (rightCayley S).Adj (σ s2) (σ s4) := σ.map_rel_iff.mpr htri.2
    have hpair : (σ 1 = 1 ∧ σ s2 = s3) ∨ (σ 1 = s3 ∧ σ s2 = 1) := by
      simpa [Sym2.eq_iff] using hσ
    rcases hpair with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1] at himg1 <;> rw [e2] at himg2 <;>
      rw [rightCayley_adj_iff_mem_of_notMem_one h1 hSymm] at himg1 himg2 <;>
      have hw : ∀ w : Multiplicative (ZMod 6), ¬ (w * 1⁻¹ ∈ S ∧ w * s3⁻¹ ∈ S) := fun w ↦ by
        fin_cases w <;> decide
    · exact hw (σ s4) ⟨himg1, himg2⟩
    · exact hw (σ s4) ⟨himg2, himg1⟩
  exact ⟨h1, hSymm, hConj, hNotET⟩

end Witnesses

end SimpleGraph
