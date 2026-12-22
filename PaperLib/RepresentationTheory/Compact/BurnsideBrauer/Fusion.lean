module

public import TauCeti.RepresentationTheory.Compact.PeterWeyl

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.RepresentationTheory.Compact.Character.Basis
import TauCeti.RepresentationTheory.Compact.Intertwiner.Dimension

/-!
# Tensor/Conjugate Character Identities and Clebsch–Gordan Fusion Calculus

Character identities for tensor products, basis conjugates, and topological equivalences of
continuous representations, together with the Clebsch–Gordan fusion multiplicity algebra
`TauCeti.fusionMultiplicity` on a skeleton of the unitary dual of a compact topological group.

## Main declarations

* `ContRepresentation.toRepresentation_tprod`, `ContRepresentation.character_tprod`,
  `ContRepresentation.character_conjugate`, `ContRepresentation.character_congr`: character
  identities under tensor products, basis conjugation, and continuous linear equivalence.
* `TauCeti.fusionMultiplicity`, `TauCeti.fusionMultiplicity_def`,
  `TauCeti.fusionMultiplicity_comm`, `TauCeti.fusionMultiplicity_eq_integral_character`,
  `TauCeti.fusionMultiplicity_eq_inner_characterLp`: Clebsch–Gordan fusion multiplicities,
  symmetry, and Haar character-integral / `L²(G)` inner-product formulas.
* `TauCeti.IsIrrepSkeleton.finite_support_fusionMultiplicity`,
  `TauCeti.IsIrrepSkeleton.summable_fusionMultiplicity_mul`,
  `TauCeti.IsIrrepSkeleton.summable_fusionMultiplicity_mul_dim`,
  `TauCeti.IsIrrepSkeleton.character_mul_eq_tsum_fusionMultiplicity`,
  `TauCeti.IsIrrepSkeleton.tsum_fusionMultiplicity_mul_dim`,
  `TauCeti.IsIrrepSkeleton.tsum_sq_fusionMultiplicity`,
  `TauCeti.IsIrrepSkeleton.tsum_fusionMultiplicity_assoc`: finite support, pointwise character
  product expansion, dimension identity, Parseval identity, and fusion associativity.
-/

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace TensorProduct Matrix

/-! ### Tensor/conjugate character identities and Clebsch–Gordan fusion calculus -/

namespace ContRepresentation

section CharacterHelpers

variable {𝕜 G V W : Type*} [RCLike 𝕜] [Monoid G] [TopologicalSpace G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]

omit [TopologicalSpace G] [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 W] in
/-- Underlying algebraic representation of `π.tprod ρ`. -/
theorem toRepresentation_tprod (π : ContRepresentation 𝕜 G V) (ρ : ContRepresentation 𝕜 G W) :
    (π.tprod ρ).toRepresentation = π.toRepresentation.tprod ρ.toRepresentation := by
  refine MonoidHom.ext fun g ↦ LinearMap.ext fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul v w => simp [ContRepresentation.toMonoidHom_apply]
  | add _ _ hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]

/-- Characters multiply under tensor products of continuous representations. -/
@[simp]
theorem character_tprod (π : ContRepresentation 𝕜 G V) (ρ : ContRepresentation 𝕜 G W)
    (hπ : Continuous π) (hρ : Continuous ρ) :
    character (π.tprod ρ) (continuous_tprod π ρ hπ hρ) = character π hπ * character ρ hρ := by
  ext g
  rw [mul_apply, congrFun (coe_character _ _) g, congrFun (coe_character _ _) g,
    congrFun (coe_character _ _) g, toRepresentation_tprod, Representation.char_tensor,
    Pi.mul_apply]

/-- The character of `e.conjugate π` is `star (character π hπ)` in `C(G, 𝕜)`. -/
@[simp]
theorem character_conjugate {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι 𝕜 V)
    (π : ContRepresentation 𝕜 G V) (hπ : Continuous π) :
    character (e.conjugate π) (e.continuous_conjugate π hπ) = star (character π hπ) := by
  ext g
  rw [ContinuousMap.star_apply, character_apply_eq_sum_inner _ _ e g,
    character_apply_eq_sum_inner _ _ e g, RCLike.star_def, map_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [OrthonormalBasis.conjugate_apply, OrthonormalBasis.conjCLM_apply,
      OrthonormalBasis.conjugation_basis, OrthonormalBasis.inner_conjugation]

/-- Transporting a continuous representation along `e : V ≃L[𝕜] W` preserves its character. -/
@[simp]
theorem character_congr (e : V ≃L[𝕜] W) (π : ContRepresentation 𝕜 G V) (hπ : Continuous π) :
    character (ContinuousLinearEquiv.congr e π) (ContinuousLinearEquiv.continuous_congr e hπ) =
      character π hπ := by
  ext g
  rw [congrFun (coe_character _ _) g, congrFun (coe_character _ _) g]
  exact congrFun (Representation.char_iso ((nonempty_equiv_iff.1 ⟨(π.congrEquiv e).symm⟩).some)) g

end CharacterHelpers

end ContRepresentation

namespace TauCeti

section FusionMultiplicity

variable {G ι : Type*} [Group G] [TopologicalSpace G]

/-- **Clebsch–Gordan fusion multiplicity** `N_{i, j}^k = dim_ℂ Hom_G(V_k, V_i ⊗_ℂ V_j)`. -/
noncomputable def fusionMultiplicity (models : ι → IrrepModel ℂ G) (i j k : ι) : ℕ :=
  Module.finrank ℂ (ContIntertwiningMap (models k).rep ((models i).rep.tprod (models j).rep))

/-- Definitional unfolding of `TauCeti.fusionMultiplicity`. -/
theorem fusionMultiplicity_def (models : ι → IrrepModel ℂ G) (i j k : ι) :
    fusionMultiplicity models i j k =
      Module.finrank ℂ (ContIntertwiningMap (models k).rep ((models i).rep.tprod (models j).rep)) :=
  (rfl)

/-- **Symmetry of Clebsch–Gordan fusion multiplicities**: `N_{i, j}^k = N_{j, i}^k`. -/
theorem fusionMultiplicity_comm (models : ι → IrrepModel ℂ G) (i j k : ι) :
    fusionMultiplicity models i j k = fusionMultiplicity models j i k := by
  rw [fusionMultiplicity_def, fusionMultiplicity_def,
    (ContRepresentation.intertwiningMapEquiv
      (π := (models k).rep) (ρ := (models i).rep.tprod (models j).rep)).finrank_eq,
    (ContRepresentation.intertwiningMapEquiv
      (π := (models k).rep) (ρ := (models j).rep.tprod (models i).rep)).finrank_eq,
    ContRepresentation.toRepresentation_tprod, ContRepresentation.toRepresentation_tprod]
  let eSwap := Representation.TensorProduct.comm
    (models i).rep.toRepresentation (models j).rep.toRepresentation
  exact ({ toFun := fun f ↦ eSwap.toIntertwiningMap.comp f
           invFun := fun f ↦ eSwap.symm.toIntertwiningMap.comp f
           left_inv := fun f ↦ Representation.IntertwiningMap.ext <|
             LinearMap.ext fun x ↦ eSwap.symm_apply_apply (f x)
           right_inv := fun f ↦ Representation.IntertwiningMap.ext <|
             LinearMap.ext fun x ↦ eSwap.apply_symm_apply (f x)
           map_add' := fun _ _ ↦ by ext x; simp
           map_smul' := fun _ _ ↦ by ext x; simp } :
    Representation.IntertwiningMap (models k).rep.toRepresentation
      ((models i).rep.toRepresentation.tprod (models j).rep.toRepresentation) ≃ₗ[ℂ]
    Representation.IntertwiningMap (models k).rep.toRepresentation
      ((models j).rep.toRepresentation.tprod (models i).rep.toRepresentation)).finrank_eq

section CompactFusion

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- **Character-integral formula for fusion multiplicities**:
`(N_{i, j}^k : ℂ) = ∫ g, conj(χ_k(g)) * (χ_i(g) * χ_j(g)) ∂haarProb G`. -/
theorem fusionMultiplicity_eq_integral_character (models : ι → IrrepModel ℂ G) (i j k : ι) :
    (fusionMultiplicity models i j k : ℂ) =
      ∫ g : G, (starRingEnd ℂ)
          (ContRepresentation.character (models k).rep (models k).continuous_rep g) *
        (ContRepresentation.character (models i).rep (models i).continuous_rep g *
          ContRepresentation.character (models j).rep (models j).continuous_rep g) ∂haarProb G := by
  have htcont := ContRepresentation.continuous_tprod (models i).rep (models j).rep
    (models i).continuous_rep (models j).continuous_rep
  rw [fusionMultiplicity_def,
    ← ContRepresentation.integral_star_character_mul_eq_finrank_contIntertwiningMap
      (models k).rep ((models i).rep.tprod (models j).rep)
      (models k).continuous_rep htcont (models k).isUnitary]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  dsimp only
  rw [ContRepresentation.character_tprod (models i).rep (models j).rep
    (models i).continuous_rep (models j).continuous_rep, mul_apply]

/-- **`L²` inner-product formula for fusion multiplicities**:
`(N_{i, j}^k : ℂ) = ⟪characterLp π_k, characterLp (π_i ⊗ π_j)⟫_ℂ`. -/
theorem fusionMultiplicity_eq_inner_characterLp (models : ι → IrrepModel ℂ G) (i j k : ι) :
    (fusionMultiplicity models i j k : ℂ) =
      ⟪ContRepresentation.characterLp (models k).rep (models k).continuous_rep,
        ContRepresentation.characterLp ((models i).rep.tprod (models j).rep)
          (ContRepresentation.continuous_tprod (models i).rep (models j).rep
            (models i).continuous_rep (models j).continuous_rep)⟫_ℂ := by
  rw [fusionMultiplicity_def,
    ContRepresentation.inner_characterLp_eq_finrank_contIntertwiningMap
      (models k).rep ((models i).rep.tprod (models j).rep)
      (models k).continuous_rep _ (models k).isUnitary]

namespace IsIrrepSkeleton

variable {models : ι → IrrepModel ℂ G}

/-- **Finite support of fusion multiplicities** on a unitary dual skeleton (Bessel's bound). -/
theorem finite_support_fusionMultiplicity (h : IsIrrepSkeleton models) (i j : ι) :
    (Function.support fun k ↦ fusionMultiplicity models i j k).Finite := by
  have horth := ContRepresentation.orthonormal_characterLp (fun k ↦ (models k).rep)
    (fun k ↦ (models k).continuous_rep)
    (fun k ↦ (models k).isIrreducible) h.pairwise_isEmpty_equiv
  set Φ := ContRepresentation.characterLp ((models i).rep.tprod (models j).rep)
    (ContRepresentation.continuous_tprod (models i).rep (models j).rep
      (models i).continuous_rep (models j).continuous_rep)
  have hnat : Summable (fun k ↦ ((fusionMultiplicity models i j k : ℝ) ^ 2)) :=
    (horth.inner_products_summable Φ).congr fun k ↦ by
      rw [← fusionMultiplicity_eq_inner_characterLp models i j k, Complex.norm_natCast]
  refine (Filter.eventually_cofinite.1
    (Metric.tendsto_nhds.1 hnat.tendsto_cofinite_zero 1 zero_lt_one)).subset fun k hk ↦ ?_
  change ¬ dist ((fusionMultiplicity models i j k : ℝ) ^ 2) 0 < 1
  rw [dist_zero_right, Real.norm_of_nonneg (sq_nonneg _), not_lt]
  have hreal : (1 : ℝ) ≤ (fusionMultiplicity models i j k : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Function.mem_support.1 hk)
  nlinarith

/-- Any sequence factored through `fusionMultiplicity models i j` on the left is summable. -/
theorem summable_fusionMultiplicity_mul {α : Type*} [Semiring α] [TopologicalSpace α]
    (h : IsIrrepSkeleton models) (i j : ι) (f : ι → α) :
    Summable (fun k ↦ (fusionMultiplicity models i j k : α) * f k) :=
  summable_of_ne_finset_zero (s := (h.finite_support_fusionMultiplicity i j).toFinset) fun k hk ↦ by
    rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hk
    rw [hk, Nat.cast_zero, zero_mul]

/-- Summability of `k ↦ fusionMultiplicity models i j k * d_k` in `ℕ`. -/
theorem summable_fusionMultiplicity_mul_dim (h : IsIrrepSkeleton models) (i j : ι) :
    Summable (fun k ↦ fusionMultiplicity models i j k * (models k).dim) :=
  summable_of_ne_finset_zero (s := (h.finite_support_fusionMultiplicity i j).toFinset) fun k hk ↦ by
    rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hk; rw [hk, zero_mul]

/-- **Pointwise character product expansion**:
`χ_i(g) * χ_j(g) = ∑' k, (fusionMultiplicity models i j k : ℂ) * χ_k(g)`. -/
theorem character_mul_eq_tsum_fusionMultiplicity (h : IsIrrepSkeleton models) (i j : ι) (g : G) :
    ContRepresentation.character (models i).rep (models i).continuous_rep g *
        ContRepresentation.character (models j).rep (models j).continuous_rep g =
      ∑' k : ι, (fusionMultiplicity models i j k : ℂ) *
        ContRepresentation.character (models k).rep (models k).continuous_rep g := by
  classical
  set S := (h.finite_support_fusionMultiplicity i j).toFinset
  set htcont := ContRepresentation.continuous_tprod (models i).rep (models j).rep
    (models i).continuous_rep (models j).continuous_rep
  set F : C(G, ℂ) := ContRepresentation.character ((models i).rep.tprod (models j).rep) htcont
  set Gsum : C(G, ℂ) := ∑ k ∈ S, (fusionMultiplicity models i j k : ℂ) •
    ContRepresentation.character (models k).rep (models k).continuous_rep
  let f_cl : classFunctionLp ℂ ℂ 2 (haarProb G) :=
    ⟨ContRepresentation.characterLp ((models i).rep.tprod (models j).rep) htcont,
      ContRepresentation.characterLp_mem_classFunctionLp _ _⟩
  have hrepr : ∀ k : ι, (characterBasis h).repr f_cl k = (fusionMultiplicity models i j k : ℂ) :=
    fun k ↦ by
      rw [HilbertBasis.repr_apply_apply, coe_characterBasis, Submodule.coe_inner,
        coe_characterFamily, fusionMultiplicity_eq_inner_characterLp]
  have hl2_cl : f_cl =
      ∑ k ∈ S, (fusionMultiplicity models i j k : ℂ) • characterFamily models k := by
    have hhas := (characterBasis h).hasSum_repr f_cl
    simp only [coe_characterBasis, hrepr] at hhas
    refine hhas.tsum_eq.symm.trans (tsum_eq_sum (s := S) fun k hk ↦ ?_)
    rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hk
    rw [hk, Nat.cast_zero, zero_smul]
  have hl2 : ContinuousMap.toLp 2 (haarProb G) ℂ F = ContinuousMap.toLp 2 (haarProb G) ℂ Gsum := by
    have hval := congrArg Subtype.val hl2_cl
    rw [Submodule.coe_sum] at hval
    rw [← ContRepresentation.characterLp_def]
    exact hval.trans (by simp only [Gsum, map_sum, map_smul, SetLike.val_smul, coe_characterFamily,
      ContRepresentation.characterLp_def])
  have hae := (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (haarProb G) F).symm.trans
    (hl2 ▸ ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (haarProb G) Gsum)
  have hg := congrFun ((F.continuous.ae_eq_iff_eq (haarProb G) Gsum.continuous).mp hae) g
  have hF_apply : F g = ContRepresentation.character (models i).rep (models i).continuous_rep g *
      ContRepresentation.character (models j).rep (models j).continuous_rep g := by
    change ContRepresentation.character ((models i).rep.tprod (models j).rep) htcont g = _
    rw [ContRepresentation.character_tprod, mul_apply]
  rw [← hF_apply, hg, show Gsum g = ∑ k ∈ S, (fusionMultiplicity models i j k : ℂ) *
      ContRepresentation.character (models k).rep (models k).continuous_rep g by
    simp [Gsum, smul_eq_mul]]
  refine (tsum_eq_sum (s := S) fun k hk ↦ ?_).symm
  rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hk
  rw [hk, Nat.cast_zero, zero_mul]

/-- **Fusion dimension identity**: `\sum_{k \in \iota} N_{i, j}^k d_k = d_i d_j`. -/
theorem tsum_fusionMultiplicity_mul_dim (h : IsIrrepSkeleton models) (i j : ι) :
    (∑' k : ι, fusionMultiplicity models i j k * (models k).dim) =
      (models i).dim * (models j).dim := by
  classical
  set S := (h.finite_support_fusionMultiplicity i j).toFinset
  have h1 := h.character_mul_eq_tsum_fusionMultiplicity i j 1
  have hchar_one : ∀ r : ι,
      ContRepresentation.character (models r).rep (models r).continuous_rep 1 =
        ((models r).dim : ℂ) := fun r ↦ by
    rw [ContRepresentation.character_one, finrank_euclideanSpace_fin]
  rw [hchar_one i, hchar_one j, tsum_eq_sum (s := S) fun k hk ↦ by
      rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hk
      rw [hk, Nat.cast_zero, zero_mul]] at h1
  have hsum_eq : (∑ k ∈ S, (fusionMultiplicity models i j k : ℂ) *
      ContRepresentation.character (models k).rep (models k).continuous_rep 1) =
      ((∑ k ∈ S, fusionMultiplicity models i j k * (models k).dim : ℕ) : ℂ) := by
    rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hchar_one k, Nat.cast_mul]
  rw [hsum_eq, ← Nat.cast_mul] at h1
  rw [tsum_eq_sum (s := S) fun k hk ↦ by
    rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hk; rw [hk, zero_mul]]
  exact Nat.cast_injective h1.symm

/-- **Parseval identity for fusion multiplicities**:
`\sum_{k \in \iota} (N_{i, j}^k)^2 = \int_G \|\chi_i(g) \chi_j(g)\|^2 \, d\mu_G(g)`. -/
theorem tsum_sq_fusionMultiplicity (h : IsIrrepSkeleton models) (i j : ι) :
    (∑' k : ι, ((fusionMultiplicity models i j k : ℝ) ^ 2)) =
      ∫ g : G, ‖ContRepresentation.character (models i).rep (models i).continuous_rep g *
        ContRepresentation.character (models j).rep (models j).continuous_rep g‖ ^ 2
          ∂haarProb G := by
  set htcont := ContRepresentation.continuous_tprod (models i).rep (models j).rep
    (models i).continuous_rep (models j).continuous_rep
  set F : C(G, ℂ) := ContRepresentation.character ((models i).rep.tprod (models j).rep) htcont
  let f_cl : classFunctionLp ℂ ℂ 2 (haarProb G) :=
    ⟨ContRepresentation.characterLp ((models i).rep.tprod (models j).rep) htcont,
      ContRepresentation.characterLp_mem_classFunctionLp _ _⟩
  have hparseval := (characterBasis h).tsum_norm_inner_sq f_cl
  have hterm : ∀ k : ι,
      ‖⟪characterBasis h k, f_cl⟫_ℂ‖ ^ 2 = (fusionMultiplicity models i j k : ℝ) ^ 2 := fun k ↦ by
    rw [coe_characterBasis, Submodule.coe_inner, coe_characterFamily,
      ← fusionMultiplicity_eq_inner_characterLp models i j k, Complex.norm_natCast]
  simp_rw [hterm] at hparseval
  have hnorm : ‖(f_cl : Lp ℂ 2 (haarProb G))‖ = ‖ContinuousMap.toLp 2 (haarProb G) ℂ F‖ := by
    change ‖ContRepresentation.characterLp ((models i).rep.tprod (models j).rep) htcont‖ = _
    rw [ContRepresentation.characterLp_def]
  rw [hparseval, ← Submodule.norm_coe, hnorm, norm_sq_eq_re_inner (𝕜 := ℂ),
    ContinuousMap.inner_toLp]
  have hint : ∫ x : G, F x * (starRingEnd ℂ) (F x) ∂haarProb G =
      ((∫ x : G, ‖F x‖ ^ 2 ∂haarProb G : ℝ) : ℂ) := by
    rw [show (fun x : G ↦ F x * (starRingEnd ℂ) (F x)) = fun x : G ↦ ((‖F x‖ ^ 2 : ℝ) : ℂ) from
      funext fun x ↦ by simpa using RCLike.mul_conj (F x)]
    exact integral_ofReal
  rw [hint]
  change (∫ x : G, ‖F x‖ ^ 2 ∂haarProb G) = _
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  change ‖ContRepresentation.character ((models i).rep.tprod (models j).rep) htcont g‖ ^ 2 = _
  rw [ContRepresentation.character_tprod, mul_apply]

/-- **Associativity of Clebsch–Gordan fusion multiplicities**:
`\sum_{k \in \iota} N_{i, j}^k N_{k, r}^s = \sum_{k \in \iota} N_{i, k}^s N_{j, r}^k`. -/
theorem tsum_fusionMultiplicity_assoc (h : IsIrrepSkeleton models) (i j r s : ι) :
    (∑' k : ι, fusionMultiplicity models i j k * fusionMultiplicity models k r s) =
      ∑' k : ι, fusionMultiplicity models i k s * fusionMultiplicity models j r k := by
  classical
  set S₁ := (h.finite_support_fusionMultiplicity i j).toFinset
  set S₂ := (h.finite_support_fusionMultiplicity j r).toFinset
  set χ := fun a : ι ↦ ContRepresentation.characterLp (models a).rep (models a).continuous_rep
  have hsum_pair : ∀ a b : ι,
      ContRepresentation.character (models a).rep (models a).continuous_rep *
        ContRepresentation.character (models b).rep (models b).continuous_rep =
      ∑ k ∈ (h.finite_support_fusionMultiplicity a b).toFinset,
        (fusionMultiplicity models a b k : ℂ) •
          ContRepresentation.character (models k).rep (models k).continuous_rep := fun a b ↦ by
    ext g
    rw [mul_apply, h.character_mul_eq_tsum_fusionMultiplicity a b g,
      tsum_eq_sum (s := (h.finite_support_fusionMultiplicity a b).toFinset) fun k hk ↦ by
        rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hk
        rw [hk, Nat.cast_zero, zero_mul]]
    simp [smul_eq_mul]
  set F₁ : C(G, ℂ) := (ContRepresentation.character (models i).rep (models i).continuous_rep *
    ContRepresentation.character (models j).rep (models j).continuous_rep) *
    ContRepresentation.character (models r).rep (models r).continuous_rep
  set F₂ : C(G, ℂ) := ContRepresentation.character (models i).rep (models i).continuous_rep *
    (ContRepresentation.character (models j).rep (models j).continuous_rep *
      ContRepresentation.character (models r).rep (models r).continuous_rep)
  have hF1 : F₁ = ∑ k ∈ S₁, (fusionMultiplicity models i j k : ℂ) •
      ContRepresentation.character ((models k).rep.tprod (models r).rep)
        (ContRepresentation.continuous_tprod _ _ (models k).continuous_rep
          (models r).continuous_rep) := by
    change (_ * _) * _ = _; rw [hsum_pair i j, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_mul_assoc, ContRepresentation.character_tprod]
  have hF2 : F₂ = ∑ k ∈ S₂, (fusionMultiplicity models j r k : ℂ) •
      ContRepresentation.character ((models i).rep.tprod (models k).rep)
        (ContRepresentation.continuous_tprod _ _ (models i).continuous_rep
          (models k).continuous_rep) := by
    change _ * (_ * _) = _; rw [hsum_pair j r, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_smul_comm, ContRepresentation.character_tprod]
  have hinner : ⟪χ s, ContinuousMap.toLp 2 (haarProb G) ℂ F₁⟫_ℂ =
      ⟪χ s, ContinuousMap.toLp 2 (haarProb G) ℂ F₂⟫_ℂ := by rw [show F₁ = F₂ from mul_assoc _ _ _]
  have hlhs : ⟪χ s, ContinuousMap.toLp 2 (haarProb G) ℂ F₁⟫_ℂ =
      ((∑ k ∈ S₁, fusionMultiplicity models i j k * fusionMultiplicity models k r s : ℕ) : ℂ) := by
    rw [hF1, map_sum, inner_sum, Nat.cast_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [map_smul, inner_smul_right, ← ContRepresentation.characterLp_def,
        ← fusionMultiplicity_eq_inner_characterLp models k r s, Nat.cast_mul]
  have hrhs : ⟪χ s, ContinuousMap.toLp 2 (haarProb G) ℂ F₂⟫_ℂ =
      ((∑ k ∈ S₂, fusionMultiplicity models i k s * fusionMultiplicity models j r k : ℕ) : ℂ) := by
    rw [hF2, map_sum, inner_sum, Nat.cast_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [map_smul, inner_smul_right, ← ContRepresentation.characterLp_def,
        ← fusionMultiplicity_eq_inner_characterLp models i k s,
        mul_comm (fusionMultiplicity models j r k : ℂ), Nat.cast_mul]
  rw [hlhs, hrhs] at hinner
  rw [tsum_eq_sum (s := S₁) fun k hk ↦ by
      rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hk; rw [hk, zero_mul],
    tsum_eq_sum (s := S₂) fun k hk ↦ by
      rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hk; rw [hk, mul_zero]]
  exact Nat.cast_injective hinner

end IsIrrepSkeleton

end CompactFusion

end FusionMultiplicity

end TauCeti

end
