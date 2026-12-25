module

public import PaperLib.Geometry.Lie.HallCompletion
public import PaperLib.Geometry.Lie.MalcevBasis
public import PaperLib.Geometry.Lie.MalcevCoordinateExtension
public import PaperLib.Geometry.Lie.Nilmanifold
public import Mathlib.Geometry.Manifold.Instances.Sphere

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected
import TauCeti.Geometry.Lie.Exponential.Circle
import TauCeti.Geometry.Lie.Subgroup.Commutative
import TauCeti.Geometry.Lie.Subgroup.LieAlgebra

/-!
# Rationality of Nilmanifold Lattices and Mal'cev Homomorphism Rigidity

Mal'cev rigidity theory for connected, simply connected nilpotent smooth real Lie groups and
their uniform lattices (building on `PaperLib.Geometry.Lie.HallCompletion`,
`PaperLib.Geometry.Lie.MalcevBasis`, `PaperLib.Geometry.Lie.Nilmanifold`, and
`PaperLib.Geometry.Lie.MalcevCoordinateExtension`), proved unconditionally under standard Lean
axioms (1-to-1):

1. **Global Exponential Diffeomorphism & Adapted Lattice Bases**: re-exports
   `PaperLib.LieGroup.nilpotent_exists_smooth_lieLog`,
   `PaperLib.LieGroup.nilpotent_lowerCentralFiltration_eq_image_lieExp`,
   `PaperLib.LieGroup.exists_adaptedBasis_of_isUniformLattice`, and
   `PaperLib.LieGroup.isolator_lowerCentralFiltration_eq_inf_of_isUniformLattice`.
2. **Mal'cev Rigidity Corollaries**: rational structure constants and smooth global second-kind
   coordinates (`PaperLib.LieGroup.exists_malcevBasis_of_isUniformLattice`), unique smooth
   extension of lattice homomorphisms (`PaperLib.LieGroup.existsUnique_malcev_hom_extension`),
   torsion-freeness and finite generation of uniform lattices, completion isomorphism rigidity,
   surjectivity and injectivity transfer along extensions, and nonsingular twisted-difference
   bijectivity.
3. **Base & Sharpness Witnesses**: Euclidean $\mathbb{Z}^d \le \mathbb{R}^d$ base verification
   and sharpness counterexamples (`Circle` and non-cocompact `{0} ≤ ℝ`).

## Main results

- `PaperLib.LieGroup.nilpotent_lieExp_diffeomorph`: global smooth diffeomorphism `lieExp` and
  lower central series correspondence `γ_i(G) = exp(γ_i(𝔤))`.
- `PaperLib.LieGroup.exists_malcevBasis_of_isUniformLattice`: strong filtration-adapted Mal'cev
  basis with rational strictly upper-triangular structure constants and isolator identity.
- `PaperLib.LieGroup.existsUnique_malcev_hom_extension`: Mal'cev unique smooth extension of
  lattice homomorphisms.
- `PaperLib.LieGroup.isMulTorsionFree_of_isNilpotent_lieGroup`,
  `PaperLib.LieGroup.isMulTorsionFree_of_isUniformLattice`,
  `PaperLib.LieGroup.fg_of_isUniformLattice`,
  `PaperLib.LieGroup.existsUnique_malcev_mulEquiv_extension`,
  `PaperLib.LieGroup.surjective_malcev_extension_of_surjective`,
  `PaperLib.LieGroup.injective_malcev_extension_of_injective`,
  `PaperLib.LieGroup.bijective_mul_inv_of_det_one_sub_ne_zero_of_isNilpotent`: derived rigidity
  corollaries.

## References

- A. I. Mal'cev, *On a class of homogeneous spaces*, Izv. Akad. Nauk SSSR Ser. Mat. **13**
  (1949), 9--32, Theorem 4.
- M. S. Raghunathan, *Discrete Subgroups of Lie Groups*, Springer, 1972, Theorem 2.12.
- V. S. Varadarajan, *Lie Groups, Lie Algebras, and Their Representations*, Graduate Texts in
  Mathematics **102**, Springer, 1984, Theorem 3.6.2.
- L. J. Corwin and F. P. Greenleaf, *Representations of Nilpotent Lie Groups and Their
  Applications*, Cambridge University Press, 1990, Theorems 1.2.1 and 5.1.8, Corollary 1.2.2.
- K. Dekimpe, *Almost-Bieberbach Groups: Affine and Polynomial Structures*, Lecture Notes in
  Mathematics **1639**, Springer, 1996, Lemma 1.2.6.
* Charlotte Deconinck, Karel Dekimpe, *Nielsen numbers of affine n-valued maps on nilmanifolds*,
  arXiv:2304.04438 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Manifold Set TopologicalSpace Topology
open scoped ContDiff Manifold Pointwise commutatorElement

namespace PaperLib

namespace LieGroup

/-! ### 1. Mal'cev Rigidity Corollaries -/

section Corollaries

/-- **Global Exponential Diffeomorphism and Lower Central Correspondence** combining
`nilpotent_exists_smooth_lieLog` and `nilpotent_lowerCentralFiltration_eq_image_lieExp`. -/
theorem nilpotent_lieExp_diffeomorph (d : ℕ) (G : Type*) [Group G] [TopologicalSpace G]
    [T2Space G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [LieGroup (𝓡 d) ∞ G] [SimplyConnectedSpace G] [Group.IsNilpotent G] :
    (∃ log : G → LeftInvariantDerivation (𝓡 d) G,
      ContMDiff (𝓡 d) 𝓘(ℝ, LeftInvariantDerivation (𝓡 d) G) ∞ log ∧
        Function.LeftInverse log (lieExp (I := 𝓡 d) (G := G)) ∧
        Function.RightInverse log (lieExp (I := 𝓡 d) (G := G))) ∧
      ∀ i : ℕ, (Group.lowerCentralFiltration G i : Set G) =
        lieExp (I := 𝓡 d) ''
          (_root_.LieAlgebra.lowerCentralFiltration ℝ
            (LeftInvariantDerivation (𝓡 d) G) i : Set _) :=
  ⟨nilpotent_exists_smooth_lieLog d G, nilpotent_lowerCentralFiltration_eq_image_lieExp d G⟩

private lemma lowerCentral_lieAlgebra_eq_bot_of_isNilpotent (d : ℕ) (G : Type*) [Group G]
    [TopologicalSpace G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    [SimplyConnectedSpace G] [Group.IsNilpotent G] :
    ∃ s : ℕ,
      (_root_.LieAlgebra.lowerCentralFiltration ℝ
        (LeftInvariantDerivation (𝓡 d) G) (s + 1)).toSubmodule = ⊥ := by
  obtain ⟨⟨log, -, hleft, -⟩, hcorr⟩ := nilpotent_lieExp_diffeomorph d G
  obtain ⟨s, hs⟩ :=
    Subgroup.nilpotent_iff_lowerCentralSeries.mp (inferInstance : Group.IsNilpotent G)
  refine ⟨s, ?_⟩
  rw [Submodule.eq_bot_iff]; intro v hv
  have hmem : lieExp (I := 𝓡 d) v ∈ Group.lowerCentralFiltration G (s + 1) := by
    rw [← SetLike.mem_coe, hcorr (s + 1)]; exact ⟨v, hv, rfl⟩
  rw [Group.lowerCentralFiltration_succ, hs, Subgroup.mem_bot] at hmem
  exact hleft.injective (hmem.trans (lieExp_zero (I := 𝓡 d) (G := G)).symm)

/-- **Strong Adapted Mal'cev Basis, Rational Structure Constants, and Lower Central Isolators**:
every uniform lattice $N \le G$ admits a strong adapted basis $\mathcal{X}$ with rational strictly
upper-triangular structure constants, smooth second-kind coordinates,
$N = \psi_{\mathcal{X}}^{-1}(\mathbb{Z}^d)$, and $\sqrt[N]{\gamma_i(N)} = N \cap \gamma_i(G)$. -/
theorem exists_malcevBasis_of_isUniformLattice (d : ℕ) (G : Type*) [Group G]
    [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    [SimplyConnectedSpace G] [Group.IsNilpotent G]
    (N : Subgroup G) [PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice N] :
    ∃ X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G),
      (∀ i : ℕ, ∃ j ≤ d,
        (_root_.LieAlgebra.lowerCentralFiltration ℝ
          (LeftInvariantDerivation (𝓡 d) G) i).toSubmodule =
          QuotientGroup.malcevTailSpan X j) ∧
      ((∀ a b r : Fin d, r ≤ max a b → QuotientGroup.malcevStructConst X a b r = 0) ∧
        (∀ a b r : Fin d, ∃ q : ℚ, QuotientGroup.malcevStructConst X a b r = (q : ℝ))) ∧
      (∃ ψ : G → (Fin d → ℝ),
        ContMDiff (𝓡 d) 𝓘(ℝ, Fin d → ℝ) ∞ ψ ∧
          Function.LeftInverse ψ (QuotientGroup.malcevCoordInv X) ∧
          Function.RightInverse ψ (QuotientGroup.malcevCoordInv X)) ∧
      (N : Set G) =
        QuotientGroup.malcevCoordInv X '' Set.range (fun k : Fin d → ℤ ↦ fun r ↦ (k r : ℝ)) ∧
      ∀ i : ℕ, ((Group.lowerCentralFiltration N i).isolator).map N.subtype =
        N ⊓ Group.lowerCentralFiltration G i := by
  obtain ⟨X, hrange, hN_eq⟩ := exists_adaptedBasis_of_isUniformLattice d G N
  obtain ⟨log, hlog_s, hleft, hright⟩ := nilpotent_exists_smooth_lieLog d G
  obtain ⟨s, hbot⟩ := lowerCentral_lieAlgebra_eq_bot_of_isNilpotent d G
  have hadapt : ∀ i : ℕ, ∃ j ≤ d,
      (_root_.LieAlgebra.lowerCentralFiltration ℝ
        (LeftInvariantDerivation (𝓡 d) G) i).toSubmodule =
        QuotientGroup.malcevTailSpan X j := fun i ↦ by
    obtain ⟨j, hj⟩ := hrange ⟨i, rfl⟩
    exact ⟨j.val, Nat.le_of_lt_succ j.isLt, hj.symm⟩
  have hstrict := _root_.LieGroup.strict_of_adaptedBasis hadapt hbot
  exact ⟨X, hadapt, ⟨hstrict, _root_.LieGroup.rational_malcevStructConst_of_intLattice hstrict
    hleft.injective hN_eq⟩,
    _root_.LieGroup.exists_smooth_malcevCoordPsi hstrict hlog_s hleft hright,
    hN_eq, isolator_lowerCentralFiltration_eq_inf_of_isUniformLattice d G N⟩

/-- **Mal'cev Unique Smooth Extension of Lattice Homomorphisms**: every homomorphism
$\varphi \colon N_1 \to G_2$ from a uniform lattice $N_1 \le G_1$ into $G_2$ extends to a smooth
Lie-group homomorphism $G_1 \to G_2$, unique among all continuous homomorphisms extending
$\varphi$. -/
theorem existsUnique_malcev_hom_extension (d₁ d₂ : ℕ) (G₁ G₂ : Type*)
    [Group G₁] [TopologicalSpace G₁] [T2Space G₁] [SecondCountableTopology G₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin d₁)) G₁] [LieGroup (𝓡 d₁) ∞ G₁]
    [SimplyConnectedSpace G₁] [Group.IsNilpotent G₁]
    [Group G₂] [TopologicalSpace G₂] [T2Space G₂] [SecondCountableTopology G₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin d₂)) G₂] [LieGroup (𝓡 d₂) ∞ G₂]
    [SimplyConnectedSpace G₂] [Group.IsNilpotent G₂]
    (N₁ : Subgroup G₁) [PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice N₁] (φ : N₁ →* G₂) :
    ∃ Φ : G₁ →* G₂, (ContMDiff (𝓡 d₁) (𝓡 d₂) ∞ Φ ∧ ∀ x : N₁, Φ x.val = φ x) ∧
      ∀ Ψ : G₁ →* G₂, Continuous Ψ → (∀ x : N₁, Ψ x.val = φ x) → Ψ = Φ := by
  obtain ⟨X₁, -, ⟨hstrict₁, -⟩, ⟨ψ₁, hψ₁_s, hψ₁_l, hψ₁_r⟩, hN₁_eq, -⟩ :=
    exists_malcevBasis_of_isUniformLattice d₁ G₁ N₁
  obtain ⟨log₂, -, hleft₂, hright₂⟩ := nilpotent_exists_smooth_lieLog d₂ G₂
  obtain ⟨s₂, hbot₂⟩ := lowerCentral_lieAlgebra_eq_bot_of_isNilpotent d₂ G₂
  obtain ⟨X₂, -, hstrict₂⟩ :=
    _root_.LieGroup.exists_strict_basis_of_lowerCentral_eq_bot d₂ G₂ hbot₂
  exact _root_.LieGroup.existsUnique_hom_extension_of_malcevCoord hstrict₁ hψ₁_s hψ₁_l hψ₁_r hN₁_eq
    hstrict₂ hleft₂ hright₂ φ

private lemma lieExp_basis_mem_of_eq {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [T2Space G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    {N : Subgroup G} {X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)}
    (hN_eq : (N : Set G) =
      QuotientGroup.malcevCoordInv X '' Set.range (fun k : Fin d → ℤ ↦ fun r ↦ (k r : ℝ)))
    (r : Fin d) : lieExp (I := 𝓡 d) (X r) ∈ N := by
  classical
  rw [← SetLike.mem_coe, hN_eq]
  refine ⟨Pi.single r (1 : ℝ), ⟨Pi.single r (1 : ℤ), ?_⟩, ?_⟩
  · ext i; by_cases h : i = r <;> simp [h]
  · rw [QuotientGroup.malcevCoordInv_single, one_smul]

/-- Every connected, simply connected, nilpotent, Hausdorff, second-countable smooth real Lie group
is torsion-free (`IsMulTorsionFree`). -/
theorem isMulTorsionFree_of_isNilpotent_lieGroup (d : ℕ) (G : Type*) [Group G]
    [TopologicalSpace G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    [SimplyConnectedSpace G] [Group.IsNilpotent G] :
    IsMulTorsionFree G := by
  obtain ⟨⟨log, -, hleft, hright⟩, -⟩ := nilpotent_lieExp_diffeomorph d G
  rw [Group.isMulTorsionFree_iff_pow_eq_one]; intro n hn g hgn
  obtain ⟨v, rfl⟩ : ∃ v, lieExp (I := 𝓡 d) v = g := ⟨log g, hright g⟩
  rw [← lieExp_nsmul, ← lieExp_zero (I := 𝓡 d) (G := G)] at hgn
  have hnv := hleft.injective hgn
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_eq_zero] at hnv
  rcases hnv with hn0 | hv0
  · exact absurd (Nat.cast_eq_zero.mp hn0) hn.ne'
  · simp [hv0]

/-- Every subgroup $N$ of a connected, simply connected, nilpotent, Hausdorff, second-countable
smooth real Lie group is torsion-free (`IsMulTorsionFree`). -/
theorem isMulTorsionFree_of_isUniformLattice (d : ℕ) (G : Type*) [Group G]
    [TopologicalSpace G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    [SimplyConnectedSpace G] [Group.IsNilpotent G]
    (N : Subgroup G) :
    IsMulTorsionFree N := by
  let _ : IsMulTorsionFree G := isMulTorsionFree_of_isNilpotent_lieGroup d G
  exact N.subtype_injective.isMulTorsionFree N.subtype

/-- Every uniform lattice $N$ in a connected, simply connected, nilpotent, Hausdorff,
second-countable smooth real Lie group is finitely generated (`Group.FG N`). -/
theorem fg_of_isUniformLattice (d : ℕ) (G : Type*) [Group G]
    [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    [SimplyConnectedSpace G] [Group.IsNilpotent G]
    (N : Subgroup G) [PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice N] :
    Group.FG N := by
  obtain ⟨X, -, -, -, hN_eq, -⟩ := exists_malcevBasis_of_isUniformLattice d G N
  let gen : Fin d → N := fun r ↦ ⟨lieExp (I := 𝓡 d) (X r), lieExp_basis_mem_of_eq hN_eq r⟩
  refine Group.fg_iff.mpr ⟨Set.range gen, eq_top_iff.mpr ?_, Set.finite_range gen⟩
  rintro ⟨g, hgN⟩ -
  have hg_set : g ∈ (N : Set G) := hgN; rw [hN_eq] at hg_set
  obtain ⟨_, ⟨k, rfl⟩, rfl⟩ := hg_set
  have hterm : ∀ r : Fin d, lieExp (I := 𝓡 d) ((k r : ℝ) • X r) = ((gen r ^ k r : N) : G) :=
    fun r ↦ by
      induction k r using Int.induction_on with
      | zero => simp
      | succ _ ihm =>
        rw [Int.cast_add, Int.cast_one, lieExp_add_smul, one_smul, ihm, zpow_add_one]; rfl
      | pred _ ihm =>
        rw [Int.cast_sub, Int.cast_one, sub_eq_add_neg, lieExp_add_smul, ihm, zpow_sub_one,
          neg_one_smul, lieExp_neg]; rfl
  have hprod : (⟨QuotientGroup.malcevCoordInv X (fun r ↦ (k r : ℝ)), hgN⟩ : N) =
      (List.ofFn fun r : Fin d ↦ gen r ^ k r).prod := by
    apply Subtype.ext; change QuotientGroup.malcevCoordInv X _ = N.subtype _
    rw [map_list_prod N.subtype, List.map_ofFn, QuotientGroup.malcevCoordInv_def]
    congr 1; exact List.ext_get (by simp) fun i hi₁ hi₂ ↦ by
      have hi : i < d := by simpa using hi₁
      simp only [List.get_eq_getElem, List.getElem_ofFn, Function.comp_apply, Subgroup.coe_subtype]
      exact hterm ⟨i, hi⟩
  rw [hprod]; refine Subgroup.list_prod_mem _ fun u hu ↦ ?_
  obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hu
  exact zpow_mem (Subgroup.subset_closure (Set.mem_range_self r)) (k r)

/-- **Mal'cev Completion Isomorphism Rigidity**: every group isomorphism $e \colon N_1 \simeq_* N_2$
between uniform lattices in connected, simply connected nilpotent real Lie groups extends uniquely
to a smooth Lie-group isomorphism $G_1 \simeq_* G_2$ with smooth inverse. -/
theorem existsUnique_malcev_mulEquiv_extension (d₁ d₂ : ℕ) (G₁ G₂ : Type*)
    [Group G₁] [TopologicalSpace G₁] [T2Space G₁] [SecondCountableTopology G₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin d₁)) G₁] [LieGroup (𝓡 d₁) ∞ G₁]
    [SimplyConnectedSpace G₁] [Group.IsNilpotent G₁]
    [Group G₂] [TopologicalSpace G₂] [T2Space G₂] [SecondCountableTopology G₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin d₂)) G₂] [LieGroup (𝓡 d₂) ∞ G₂]
    [SimplyConnectedSpace G₂] [Group.IsNilpotent G₂]
    (N₁ : Subgroup G₁) [PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice N₁]
      (N₂ : Subgroup G₂) [PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice N₂]
    (e : N₁ ≃* N₂) :
    ∃ E : G₁ ≃* G₂,
      (ContMDiff (𝓡 d₁) (𝓡 d₂) ∞ E ∧ ContMDiff (𝓡 d₂) (𝓡 d₁) ∞ E.symm ∧
        ∀ x : N₁, E x.val = (e x).val) ∧
      ∀ F : G₁ ≃* G₂, Continuous F → (∀ x : N₁, F x.val = (e x).val) → F = E := by
  obtain ⟨Φ, ⟨hΦ_s, hΦ_e⟩, hΦ_u⟩ :=
    existsUnique_malcev_hom_extension d₁ d₂ G₁ G₂ N₁ (N₂.subtype.comp e.toMonoidHom)
  obtain ⟨Ψ, ⟨hΨ_s, hΨ_e⟩, -⟩ :=
    existsUnique_malcev_hom_extension d₂ d₁ G₂ G₁ N₂ (N₁.subtype.comp e.symm.toMonoidHom)
  obtain ⟨_, -, hId₁⟩ := existsUnique_malcev_hom_extension d₁ d₁ G₁ G₁ N₁ N₁.subtype
  obtain ⟨_, -, hId₂⟩ := existsUnique_malcev_hom_extension d₂ d₂ G₂ G₂ N₂ N₂.subtype
  have hΨΦ : Ψ.comp Φ = MonoidHom.id G₁ :=
    (hId₁ (Ψ.comp Φ) (hΨ_s.continuous.comp hΦ_s.continuous) fun x ↦ by
      simp [MonoidHom.comp_apply, hΦ_e x, hΨ_e (e x)]).trans
      (hId₁ (MonoidHom.id G₁) continuous_id fun _ ↦ rfl).symm
  have hΦΨ : Φ.comp Ψ = MonoidHom.id G₂ :=
    (hId₂ (Φ.comp Ψ) (hΦ_s.continuous.comp hΨ_s.continuous) fun y ↦ by
      simp [MonoidHom.comp_apply, hΨ_e y, hΦ_e (e.symm y)]).trans
      (hId₂ (MonoidHom.id G₂) continuous_id fun _ ↦ rfl).symm
  refine ⟨MulEquiv.mk ⟨Φ, Ψ, fun g ↦ DFunLike.congr_fun hΨΦ g,
    fun g ↦ DFunLike.congr_fun hΦΨ g⟩ Φ.map_mul', ⟨hΦ_s, hΨ_s, hΦ_e⟩, fun F hF_c hF_e ↦
      MulEquiv.ext fun g ↦ DFunLike.congr_fun (hΦ_u F.toMonoidHom hF_c hF_e) g⟩

/-- **Surjectivity Preservation for Mal'cev Extensions**: if $\varphi \colon N_1 \to N_2$ is
surjective, then any continuous extension $\Phi \colon G_1 \to G_2$ is surjective. -/
theorem surjective_malcev_extension_of_surjective (d₁ d₂ : ℕ) (G₁ G₂ : Type*)
    [Group G₁] [TopologicalSpace G₁] [T2Space G₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin d₁)) G₁] [LieGroup (𝓡 d₁) ∞ G₁]
    [SimplyConnectedSpace G₁] [Group.IsNilpotent G₁]
    [Group G₂] [TopologicalSpace G₂] [T2Space G₂] [SecondCountableTopology G₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin d₂)) G₂] [LieGroup (𝓡 d₂) ∞ G₂]
    [SimplyConnectedSpace G₂] [Group.IsNilpotent G₂]
    (N₁ : Subgroup G₁) (N₂ : Subgroup G₂) [PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice
      N₂]
    (φ : N₁ →* N₂) (hφ_surj : Function.Surjective φ)
    (Φ : G₁ →* G₂) (hΦ_cont : Continuous Φ) (hΦ_ext : ∀ x : N₁, Φ x.val = (φ x).val) :
    Function.Surjective Φ := by
  obtain ⟨⟨log₁, -, -, hright₁⟩, -⟩ := nilpotent_lieExp_diffeomorph d₁ G₁
  obtain ⟨⟨log₂, -, hleft₂, hright₂⟩, -⟩ := nilpotent_lieExp_diffeomorph d₂ G₂
  obtain ⟨X₂, -, -, -, hN₂_eq, -⟩ := exists_malcevBasis_of_isUniformLattice d₂ G₂ N₂
  have hL_surj :
      Function.Surjective
        (_root_.LieGroup.differentialHom (d₁ := d₁) (d₂ := d₂) Φ hΦ_cont).toLinearMap := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← X₂.span_eq, Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    obtain ⟨x₁, hx₁⟩ := hφ_surj ⟨lieExp (I := 𝓡 d₂) (X₂ r), lieExp_basis_mem_of_eq hN₂_eq r⟩
    refine ⟨log₁ x₁.val, hleft₂.injective ?_⟩
    change lieExp (I := 𝓡 d₂)
      (_root_.LieGroup.differentialHom (d₁ := d₁) (d₂ := d₂) Φ hΦ_cont (log₁ x₁.val)) =
      lieExp (I := 𝓡 d₂) (X₂ r)
    rw [_root_.LieGroup.lieExp_differentialHom, hright₁, hΦ_ext x₁, hx₁]
  intro g₂; obtain ⟨w, hw⟩ := hL_surj (log₂ g₂)
  exact ⟨lieExp (I := 𝓡 d₁) w, by
    rw [← _root_.LieGroup.lieExp_differentialHom (d₁ := d₁) (d₂ := d₂) Φ hΦ_cont,
      show _root_.LieGroup.differentialHom (d₁ := d₁) (d₂ := d₂) Φ hΦ_cont w = log₂ g₂ from hw,
      hright₂]⟩

private lemma exists_nonzero_int_ker {d₁ d₂ : ℕ} (M : Fin d₂ → Fin d₁ → ℚ)
    {v : Fin d₁ → ℝ} (hv_ne : v ≠ 0)
    (hv_ker : ∀ r : Fin d₂, ∑ a : Fin d₁, (M r a : ℝ) * v a = 0) :
    ∃ k : Fin d₁ → ℤ, k ≠ 0 ∧ ∀ r : Fin d₂, ∑ a : Fin d₁, M r a * (k a : ℚ) = 0 := by
  classical
  let T : (Fin d₁ → ℚ) →ₗ[ℚ] (Fin d₂ → ℚ) :=
    { toFun := fun q r ↦ ∑ a : Fin d₁, M r a * q a
      map_add' := fun _ _ ↦ by ext r; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c q ↦ by
        ext r; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by ring }
  have hker_ne : LinearMap.ker T ≠ ⊥ := by
    intro hbot; obtain ⟨G, hG⟩ := T.exists_leftInverse_of_injective hbot
    have hGR : ∀ a : Fin d₁, v a =
        ∑ r : Fin d₂, (G (Pi.single r 1) a : ℝ) * ∑ b : Fin d₁, (M r b : ℝ) * v b := fun a ↦ by
      have hid : ∀ b : Fin d₁,
          ∑ r : Fin d₂, G (Pi.single r 1) a * M r b = if a = b then 1 else 0 := fun b ↦ by
        have hGb : G (T (Pi.single b (1 : ℚ))) a = Pi.single (M := fun _ : Fin d₁ ↦ ℚ) b 1 a :=
          congrFun (LinearMap.congr_fun hG (Pi.single b (1 : ℚ))) a
        have hTb : T (Pi.single b (1 : ℚ)) = ∑ r : Fin d₂, M r b • Pi.single r (1 : ℚ) := by
          ext r; simp [T, Pi.single_apply]
        rw [hTb, map_sum] at hGb
        simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm (M _ b)] at hGb
        simpa [Pi.single_apply, eq_comm] using hGb
      calc v a = ∑ b : Fin d₁, (if a = b then (1 : ℝ) else 0) * v b := by simp
        _ = ∑ b : Fin d₁, (∑ r : Fin d₂, (G (Pi.single r 1) a : ℝ) * (M r b : ℝ)) * v b := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            have hb : ∑ r : Fin d₂, (G (Pi.single r 1) a : ℝ) * (M r b : ℝ) =
                ((if a = b then (1 : ℚ) else 0 : ℚ) : ℝ) := by rw [← hid b]; push_cast; rfl
            rw [hb]; split_ifs <;> simp
        _ = ∑ r : Fin d₂, (G (Pi.single r 1) a : ℝ) * ∑ b : Fin d₁, (M r b : ℝ) * v b := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    exact hv_ne (funext fun a ↦ by simp [hGR a, hv_ker])
  obtain ⟨q, hq_mem, hq_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let D : ℕ := ∏ a : Fin d₁, (q a).den
  have hD_pos : 0 < D := Finset.prod_pos fun a _ ↦ (q a).pos
  let k : Fin d₁ → ℤ := fun a ↦ (q a).num * ↑(D / (q a).den)
  have hk_eq : ∀ a : Fin d₁, (k a : ℚ) = (D : ℚ) * q a := fun a ↦ by
    have hmul : ((D / (q a).den : ℕ) : ℚ) * ((q a).den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ (Finset.mem_univ a))
    have hden_ne : ((q a).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q a).den_nz
    dsimp only [k]; rw [Int.cast_mul, Int.cast_natCast]; nth_rw 1 [← hmul]
    calc ((q a).num : ℚ) * ((D / (q a).den : ℕ) : ℚ)
      _ = ((D / (q a).den : ℕ) : ℚ) * ((q a).den : ℚ) * ((q a).num : ℚ) / ((q a).den : ℚ) := by
          field_simp [hden_ne]
      _ = ((D / (q a).den : ℕ) : ℚ) * ((q a).den : ℚ) * q a := by
          rw [mul_div_assoc, Rat.num_div_den]
  refine ⟨k, fun hk0 ↦ hq_ne ?_, fun r ↦ ?_⟩
  · ext a; have ha0 := hk_eq a; rw [hk0, Pi.zero_apply, Int.cast_zero] at ha0
    exact (mul_eq_zero.mp ha0.symm).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne')
  · have hr0 : T q r = 0 := congrFun hq_mem r
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk] at hr0
    simp_rw [hk_eq, ← mul_assoc, mul_comm (M r _) (D : ℚ), mul_assoc, ← Finset.mul_sum, hr0,
      mul_zero]

/-- **Injectivity Preservation for Mal'cev Extensions**: if $\varphi \colon N_1 \to N_2$ is
injective, then any continuous extension $\Phi \colon G_1 \to G_2$ is injective. -/
theorem injective_malcev_extension_of_injective (d₁ d₂ : ℕ) (G₁ G₂ : Type*)
    [Group G₁] [TopologicalSpace G₁] [T2Space G₁] [SecondCountableTopology G₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin d₁)) G₁] [LieGroup (𝓡 d₁) ∞ G₁]
    [SimplyConnectedSpace G₁] [Group.IsNilpotent G₁]
    [Group G₂] [TopologicalSpace G₂] [T2Space G₂] [SecondCountableTopology G₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin d₂)) G₂] [LieGroup (𝓡 d₂) ∞ G₂]
    [SimplyConnectedSpace G₂] [Group.IsNilpotent G₂]
    (N₁ : Subgroup G₁) [PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice N₁]
      (N₂ : Subgroup G₂) [PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice N₂]
    (φ : N₁ →* N₂) (hφ_inj : Function.Injective φ)
    (Φ : G₁ →* G₂) (hΦ_cont : Continuous Φ) (hΦ_ext : ∀ x : N₁, Φ x.val = (φ x).val) :
    Function.Injective Φ := by
  classical
  have : LocallyCompactSpace G₁ := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d₁)) G₁
  have : LocallyCompactSpace G₂ := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d₂)) G₂
  have : MetrizableSpace G₁ := metrizableSpace_of_t3_secondCountable G₁
  have : MetrizableSpace G₂ := metrizableSpace_of_t3_secondCountable G₂
  let _ : MetricSpace G₁ := metrizableSpaceMetric G₁
  let _ : MetricSpace G₂ := metrizableSpaceMetric G₂
  obtain ⟨⟨log₁, -, hleft₁, hright₁⟩, -⟩ := nilpotent_lieExp_diffeomorph d₁ G₁
  obtain ⟨⟨log₂, -, hleft₂, -⟩, -⟩ := nilpotent_lieExp_diffeomorph d₂ G₂
  obtain ⟨X₁, -, ⟨hstrict₁, hrat₁⟩, -, hN₁_eq, -⟩ :=
    exists_malcevBasis_of_isUniformLattice d₁ G₁ N₁
  obtain ⟨X₂, -, ⟨hstrict₂, hrat₂⟩, -, hN₂_eq, -⟩ :=
    exists_malcevBasis_of_isUniformLattice d₂ G₂ N₂
  obtain ⟨-, hmte₂, -⟩ := _root_.LieGroup.rational_bch_and_malcevToExp hstrict₂ hrat₂
  obtain ⟨-, -, hetm₁⟩ := _root_.LieGroup.rational_bch_and_malcevToExp hstrict₁ hrat₁
  let L := (_root_.LieGroup.differentialHom (d₁ := d₁) (d₂ := d₂) Φ hΦ_cont).toLinearMap
  have hrat_mat : ∀ a : Fin d₁, ∃ m : Fin d₂ → ℚ, ∀ r : Fin d₂, X₂.repr (L (X₁ a)) r = m r := by
    intro a
    have hmem₂ : Φ (lieExp (I := 𝓡 d₁) (X₁ a)) ∈ (N₂ : Set G₂) := by
      rw [hΦ_ext ⟨lieExp (I := 𝓡 d₁) (X₁ a), lieExp_basis_mem_of_eq hN₁_eq a⟩]
      exact Subtype.coe_prop _
    rw [hN₂_eq] at hmem₂; obtain ⟨_, ⟨k, rfl⟩, hk_eq⟩ := hmem₂
    have hlie : L (X₁ a) = ∑ r : Fin d₂,
        QuotientGroup.malcevToExp (QuotientGroup.malcevStructConst X₂) (fun i ↦ (k i : ℝ)) r •
          X₂ r := hleft₂.injective <| by
      change lieExp (I := 𝓡 d₂)
        (_root_.LieGroup.differentialHom (d₁ := d₁) (d₂ := d₂) Φ hΦ_cont (X₁ a)) = _
      rw [_root_.LieGroup.lieExp_differentialHom, ← hk_eq,
        QuotientGroup.lieExp_malcevToExp X₂ hstrict₂]
    choose m hm using fun r ↦ hmte₂ (fun i ↦ (k i : ℚ)) r
    refine ⟨m, fun r ↦ ?_⟩; rw [hlie, map_sum, FunLike.coe_sum, Finset.sum_apply]
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, X₂.repr_self,
      Finsupp.single_apply, mul_ite, mul_one, mul_zero]
    simpa using hm r
  choose M hM using hrat_mat
  have hL_inj : Function.Injective L := by
    by_contra hnot; rw [← LinearMap.ker_eq_bot, ← Ne.eq_def, Submodule.ne_bot_iff] at hnot
    obtain ⟨v, hv_ker, hv_ne⟩ := hnot
    let u : Fin d₁ → ℝ := fun a ↦ X₁.repr v a
    have hu_ne : u ≠ 0 := fun hu ↦ hv_ne (X₁.repr.injective (Finsupp.ext fun a ↦ by
      simpa [u] using congrFun hu a))
    have hu_ker : ∀ r : Fin d₂, ∑ a : Fin d₁, (M a r : ℝ) * u a = 0 := fun r ↦ by
      have hv0 := congrArg (fun y ↦ X₂.repr y r) (LinearMap.mem_ker.mp hv_ker)
      conv_lhs at hv0 =>
        rw [← X₁.sum_repr v, map_sum, map_sum, FunLike.coe_sum, Finset.sum_apply]
      simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hM, map_zero,
        zero_apply] at hv0
      simpa [u, mul_comm] using hv0
    obtain ⟨k, hk_ne, hk_ker⟩ := exists_nonzero_int_ker (fun r a ↦ M a r) hu_ne hu_ker
    let w : LeftInvariantDerivation (𝓡 d₁) G₁ := ∑ a : Fin d₁, (k a : ℝ) • X₁ a
    have hX₁_w : ∀ a : Fin d₁, X₁.repr w a = (k a : ℝ) := fun a ↦ by
      dsimp only [w]; rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
      simp [map_smul, X₁.repr_self, Finsupp.single_apply]
    have hw_ne : w ≠ 0 := fun hw0 ↦ hk_ne (funext fun a ↦ Int.cast_injective (α := ℝ) (by
      rw [← hX₁_w a, hw0, map_zero]; simp))
    have hLw0 : L w = 0 := X₂.repr.injective (Finsupp.ext fun r ↦ by
      dsimp only [w]
      rw [map_sum, map_sum, FunLike.coe_sum, Finset.sum_apply, map_zero, zero_apply]
      simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hM]
      have hq : ((∑ a : Fin d₁, (k a : ℚ) * M a r : ℚ) : ℝ) = 0 := by
        rw [show ∑ a : Fin d₁, (k a : ℚ) * M a r = 0 from by
          simpa [mul_comm] using hk_ker r, Rat.cast_zero]
      simpa using hq)
    choose P hP0 hPeval using fun r ↦ hetm₁ (fun a ↦ (k a : ℚ)) r
    let D : ℕ := ∏ r : Fin d₁, ∏ n ∈ (P r).support, ((P r).coeff n).den
    have hD_pos : 0 < D := Finset.prod_pos fun r _ ↦ Finset.prod_pos fun n _ ↦ ((P r).coeff n).pos
    have hz_int : ∀ r : Fin d₁, ∃ z : ℤ, (P r).eval (D : ℚ) = (z : ℚ) := fun r ↦ by
      rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
      suffices hterm : ∀ n ∈ (P r).support, ∃ m : ℤ, (P r).coeff n * (D : ℚ) ^ n = m by
        choose m hm using hterm
        refine ⟨∑ n ∈ (P r).support.attach, m n.val n.property, ?_⟩
        rw [Int.cast_sum, ← Finset.sum_attach (P r).support fun n ↦ (P r).coeff n * (D : ℚ) ^ n]
        exact Finset.sum_congr rfl fun n _ ↦ hm n.val n.property
      intro n hn
      have hn_ne : n ≠ 0 := fun h0 ↦
        Polynomial.mem_support_iff.mp hn (by rw [h0, hP0 r])
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne
      subst hj
      let q := (P r).coeff (j + 1)
      have hdvd : q.den ∣ D := (Finset.dvd_prod_of_mem (fun n ↦ ((P r).coeff n).den) hn).trans
        (Finset.dvd_prod_of_mem (fun r ↦ ∏ n ∈ (P r).support, ((P r).coeff n).den)
          (Finset.mem_univ r))
      have hmul : ((D / q.den : ℕ) : ℚ) * (q.den : ℚ) = (D : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hq_num : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
      refine ⟨q.num * ↑(D / q.den) * (D : ℤ) ^ j, ?_⟩
      change q * (D : ℚ) ^ (j + 1) = ↑(q.num * ↑(D / q.den) * (D : ℤ) ^ j)
      rw [pow_succ', ← mul_assoc]; nth_rw 1 [← hmul]
      rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_natCast]
      calc q * (((D / q.den : ℕ) : ℚ) * (q.den : ℚ)) * (D : ℚ) ^ j
        _ = (q * (q.den : ℚ)) * ((D / q.den : ℕ) : ℚ) * (D : ℚ) ^ j := by ring
        _ = (q.num : ℚ) * ((D / q.den : ℕ) : ℚ) * (D : ℚ) ^ j := by rw [hq_num]
    choose z hz using hz_int
    let g₀ : G₁ := lieExp (I := 𝓡 d₁) ((D : ℝ) • w)
    have hg₀_mem : g₀ ∈ N₁ := by
      have heq : g₀ = QuotientGroup.malcevCoordInv X₁ (fun r ↦ (z r : ℝ)) := by
        have hsm : (D : ℝ) • w = ∑ a : Fin d₁, ((D : ℝ) * (k a : ℝ)) • X₁ a := by
          dsimp only [w]; rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun a _ ↦ smul_smul _ _ _
        have hconv : (fun r ↦ (z r : ℝ)) = QuotientGroup.expToMalcev
            (QuotientGroup.malcevStructConst X₁) (fun a ↦ (D : ℝ) * (k a : ℝ)) := by
          ext r; simpa [Polynomial.eval_map, Polynomial.eval₂_at_natCast, hz r] using
            (hPeval r (D : ℝ)).symm
        rw [show g₀ = lieExp (I := 𝓡 d₁) ((D : ℝ) • w) from rfl, hsm, hconv,
          QuotientGroup.lieExp_malcevToExp X₁ hstrict₁,
          QuotientGroup.malcevToExp_expToMalcev hstrict₁]
      rw [← SetLike.mem_coe, hN₁_eq, heq]; exact ⟨_, ⟨z, rfl⟩, rfl⟩
    have hg₀_ne : g₀ ≠ 1 := fun hg1 ↦ by
      have hdw : (D : ℝ) • w = 0 := hleft₁.injective (by
        rw [show lieExp (I := 𝓡 d₁) ((D : ℝ) • w) = g₀ from rfl, hg1, lieExp_zero])
      rcases smul_eq_zero.mp hdw with hD0 | hw0
      · exact hD_pos.ne' (Nat.cast_eq_zero.mp hD0)
      · exact hw_ne hw0
    have hΦg₀ : Φ g₀ = 1 := by
      change Φ (lieExp (I := 𝓡 d₁) ((D : ℝ) • w)) = 1
      rw [← _root_.LieGroup.lieExp_differentialHom (d₁ := d₁) (d₂ := d₂) Φ hΦ_cont,
        show _root_.LieGroup.differentialHom (d₁ := d₁) (d₂ := d₂) Φ hΦ_cont ((D : ℝ) • w) =
          (D : ℝ) • L w from map_smul _ _ _, hLw0, smul_zero, lieExp_zero]
    have hφ_eq : φ ⟨g₀, hg₀_mem⟩ = φ 1 := Subtype.ext (by
      rw [← hΦ_ext ⟨g₀, hg₀_mem⟩, ← hΦ_ext 1]; exact hΦg₀.trans (map_one Φ).symm)
    exact hg₀_ne (congrArg Subtype.val (hφ_inj hφ_eq))
  intro x₁ x₂ hx
  suffices h1 : x₁ * x₂⁻¹ = 1 from mul_inv_eq_one.mp h1
  let v := log₁ (x₁ * x₂⁻¹)
  have hv_exp : lieExp (I := 𝓡 d₁) v = x₁ * x₂⁻¹ := hright₁ (x₁ * x₂⁻¹)
  have hLv0 : L v = 0 := hleft₂.injective (by
    change lieExp (I := 𝓡 d₂)
      (_root_.LieGroup.differentialHom (d₁ := d₁) (d₂ := d₂) Φ hΦ_cont v) =
      lieExp (I := 𝓡 d₂) 0
    rw [_root_.LieGroup.lieExp_differentialHom, hv_exp, map_mul, map_inv, hx, mul_inv_cancel,
      lieExp_zero])
  rw [← hv_exp, hL_inj (hLv0.trans (map_zero L).symm), lieExp_zero]

/-- **Mal'cev Nilpotent Twisted-Difference Bijectivity**: for any continuous endomorphism
$\varphi \colon G \to G$ of a connected, simply connected, nilpotent, Hausdorff, second-countable
smooth real Lie group with $\det(\mathrm{id}_{\mathfrak{g}} - \varphi_*) \neq 0$, the map
$x \mapsto \varphi(x) x^{-1}$ is bijective on $G$. -/
theorem bijective_mul_inv_of_det_one_sub_ne_zero_of_isNilpotent (d : ℕ) (G : Type*) [Group G]
    [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    [SimplyConnectedSpace G] [Group.IsNilpotent G]
    (φ : G →* G) (hφ : Continuous φ)
    (hdet : LinearMap.det
      (LinearMap.id - (_root_.LieGroup.differentialEnd (d := d) φ hφ).toLinearMap) ≠ 0) :
    Function.Bijective (fun x : G ↦ φ x * x⁻¹) := by
  obtain ⟨log, hlog_s, hleft, hright⟩ := nilpotent_exists_smooth_lieLog d G
  obtain ⟨s, hbot⟩ := lowerCentral_lieAlgebra_eq_bot_of_isNilpotent d G
  obtain ⟨X, hadapt, hstrict⟩ :=
    _root_.LieGroup.exists_strict_basis_of_lowerCentral_eq_bot d G hbot
  obtain ⟨ψ, -, hψ_l, hψ_r⟩ :=
    _root_.LieGroup.exists_smooth_malcevCoordPsi hstrict hlog_s hleft hright
  exact _root_.LieGroup.bijective_mul_inv_of_det_one_sub_ne_zero X hadapt hstrict
    ⟨hψ_l.injective, hψ_r.surjective⟩ φ hφ hdet

end Corollaries

/-! ### 2. Standard Lean Axioms Base & Sharpness Witnesses -/

section EuclideanAndSharpness

private lemma euclidean_lowerCentralFiltration_lieAlgebra (d i : ℕ) :
    (_root_.LieAlgebra.lowerCentralFiltration ℝ (LeftInvariantDerivation (𝓡 d)
      (Multiplicative (EuclideanSpace ℝ (Fin d)))) i).toSubmodule =
      if i ≤ 1 then ⊤ else ⊥ := by
  let L := LeftInvariantDerivation (𝓡 d) (Multiplicative (EuclideanSpace ℝ (Fin d)))
  have _ : IsLieAbelian L := TauCeti.Lie.isLieAbelian_of_isMulCommutative
  rcases i with _ | _ | k
  · simp
  · simp
  · split_ifs with h
    · omega
    · refine congrArg LieSubmodule.toSubmodule (eq_bot_iff.mpr ?_)
      refine (_root_.LieAlgebra.antitone_lowerCentralFiltration ℝ L (by omega : 2 ≤ k + 2)).trans ?_
      change (_root_.LieAlgebra.lowerCentralFiltration ℝ L 2).toSubmodule ≤ ⊥
      rw [_root_.LieAlgebra.lowerCentralFiltration_succ_of_pos le_rfl,
        LieSubmodule.lieIdeal_oper_eq_linear_span']
      exact Submodule.span_le.mpr fun _ ⟨_, _, _, _, heq⟩ ↦ by simp [← heq, trivial_lie_zero]

private lemma euclidean_lowerCentralFiltration_group (d i : ℕ) :
    Group.lowerCentralFiltration (Multiplicative (EuclideanSpace ℝ (Fin d))) i =
      if i ≤ 1 then ⊤ else ⊥ := by
  rcases i with _ | _ | k
  · simp
  · simp
  · split_ifs with h
    · omega
    · rw [Group.lowerCentralFiltration_succ, eq_bot_iff]
      refine ((⊤ : Subgroup _).lowerCentralSeries_antitone (by omega : 1 ≤ k + 1)).trans ?_
      rw [Subgroup.top_lowerCentralSeries_one]
      exact Subgroup.commutator_le.mpr fun _ _ _ _ ↦ by simp [commutatorElement_def]

/-- **Euclidean base verification (exponential diffeomorphism)** under standard Lean axioms. -/
theorem euclidean_nilpotent_lieExp_diffeomorph (d : ℕ) :
    (∃ log : Multiplicative (EuclideanSpace ℝ (Fin d)) →
        LeftInvariantDerivation (𝓡 d) (Multiplicative (EuclideanSpace ℝ (Fin d))),
      ContMDiff (𝓡 d)
        𝓘(ℝ, LeftInvariantDerivation (𝓡 d) (Multiplicative (EuclideanSpace ℝ (Fin d)))) ∞ log ∧
        Function.LeftInverse log
          (lieExp (I := 𝓡 d) (G := Multiplicative (EuclideanSpace ℝ (Fin d)))) ∧
        Function.RightInverse log
          (lieExp (I := 𝓡 d) (G := Multiplicative (EuclideanSpace ℝ (Fin d))))) ∧
      ∀ i : ℕ, (Group.lowerCentralFiltration (Multiplicative (EuclideanSpace ℝ (Fin d))) i :
          Set (Multiplicative (EuclideanSpace ℝ (Fin d)))) =
        lieExp (I := 𝓡 d) '' (_root_.LieAlgebra.lowerCentralFiltration ℝ
          (LeftInvariantDerivation (𝓡 d)
            (Multiplicative (EuclideanSpace ℝ (Fin d)))) i : Set _) := by
  let e := leftInvariantDerivationLinearIsometryEquivModelVectorSpace
    (I := 𝓡 d) (G := Multiplicative (EuclideanSpace ℝ (Fin d)))
  let log : Multiplicative (EuclideanSpace ℝ (Fin d)) →
      LeftInvariantDerivation (𝓡 d) (Multiplicative (EuclideanSpace ℝ (Fin d))) :=
    fun g ↦ e.symm (Multiplicative.toAdd g)
  have hlog_left : Function.LeftInverse log
      (lieExp (I := 𝓡 d) (G := Multiplicative (EuclideanSpace ℝ (Fin d)))) := fun v ↦ by
    dsimp only [log]
    conv_lhs => rw [← e.symm_apply_apply v, QuotientGroup.lieExp_euclidean_eq]; simp
  have hlog_right : Function.RightInverse log
      (lieExp (I := 𝓡 d) (G := Multiplicative (EuclideanSpace ℝ (Fin d)))) := fun g ↦ by
    dsimp only [log]; rw [QuotientGroup.lieExp_euclidean_eq]; rfl
  refine ⟨⟨log, ?_, hlog_left, hlog_right⟩, fun i ↦ ?_⟩
  · exact e.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp
      (contMDiff_id : ContMDiff (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ Multiplicative.toAdd)
  · rw [euclidean_lowerCentralFiltration_group, show (_root_.LieAlgebra.lowerCentralFiltration ℝ
      (LeftInvariantDerivation (𝓡 d) (Multiplicative (EuclideanSpace ℝ (Fin d)))) i :
        Set (LeftInvariantDerivation (𝓡 d) (Multiplicative (EuclideanSpace ℝ (Fin d))))) =
      ((_root_.LieAlgebra.lowerCentralFiltration ℝ (LeftInvariantDerivation (𝓡 d)
        (Multiplicative (EuclideanSpace ℝ (Fin d)))) i).toSubmodule :
          Set (LeftInvariantDerivation (𝓡 d) (Multiplicative (EuclideanSpace ℝ (Fin d))))) from
      rfl, euclidean_lowerCentralFiltration_lieAlgebra]
    split_ifs
    · simpa using hlog_right.surjective.range_eq.symm
    · simp

/-- **Euclidean base verification (adapted Mal'cev basis)** under standard Lean axioms. -/
theorem euclidean_malcevBasis_properties (d : ℕ) :
    ∃ X : Module.Basis (Fin d) ℝ
        (LeftInvariantDerivation (𝓡 d) (Multiplicative (EuclideanSpace ℝ (Fin d)))),
      (∀ i : ℕ, ∃ j ≤ d,
        (_root_.LieAlgebra.lowerCentralFiltration ℝ (LeftInvariantDerivation (𝓡 d)
          (Multiplicative (EuclideanSpace ℝ (Fin d)))) i).toSubmodule =
          QuotientGroup.malcevTailSpan X j) ∧
      ((∀ a b r : Fin d, r ≤ max a b → QuotientGroup.malcevStructConst X a b r = 0) ∧
        (∀ a b r : Fin d, ∃ q : ℚ, QuotientGroup.malcevStructConst X a b r = (q : ℝ))) ∧
      (∃ ψ : Multiplicative (EuclideanSpace ℝ (Fin d)) → (Fin d → ℝ),
        ContMDiff (𝓡 d) 𝓘(ℝ, Fin d → ℝ) ∞ ψ ∧
          Function.LeftInverse ψ (QuotientGroup.malcevCoordInv X) ∧
          Function.RightInverse ψ (QuotientGroup.malcevCoordInv X)) ∧
      (QuotientGroup.euclideanIntLattice d : Set (Multiplicative (EuclideanSpace ℝ (Fin d)))) =
        QuotientGroup.malcevCoordInv X '' Set.range (fun k : Fin d → ℤ ↦ fun r ↦ (k r : ℝ)) ∧
      ∀ i : ℕ, ((Group.lowerCentralFiltration (QuotientGroup.euclideanIntLattice d) i).isolator).map
          (QuotientGroup.euclideanIntLattice d).subtype =
        QuotientGroup.euclideanIntLattice d ⊓
          Group.lowerCentralFiltration (Multiplicative (EuclideanSpace ℝ (Fin d))) i := by
  let X := QuotientGroup.euclideanMalcevBasis d
  have _ : IsLieAbelian (LeftInvariantDerivation (𝓡 d)
      (Multiplicative (EuclideanSpace ℝ (Fin d)))) := TauCeti.Lie.isLieAbelian_of_isMulCommutative
  let ψ : Multiplicative (EuclideanSpace ℝ (Fin d)) → (Fin d → ℝ) :=
    fun g ↦ (Multiplicative.toAdd g).ofLp
  refine ⟨X, fun i ↦ ?_, ⟨fun _ _ _ _ ↦ by simp [QuotientGroup.malcevStructConst_def,
      trivial_lie_zero], fun _ _ _ ↦ ⟨0, by simp [QuotientGroup.malcevStructConst_def,
      trivial_lie_zero]⟩⟩, ⟨ψ, ?_, fun _ ↦ ?_, fun g ↦ ?_⟩, ?_, fun i ↦ ?_⟩
  · rw [euclidean_lowerCentralFiltration_lieAlgebra]; split_ifs
    · exact ⟨0, Nat.zero_le d, by simp⟩
    · exact ⟨d, le_rfl, by simp⟩
  · exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).contDiff.contMDiff.comp
      (contMDiff_id : ContMDiff (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ Multiplicative.toAdd)
  · dsimp only [X, ψ]; rw [QuotientGroup.malcevCoordInv_euclideanMalcevBasis]; rfl
  · dsimp only [X, ψ]; rw [QuotientGroup.malcevCoordInv_euclideanMalcevBasis]
    rw [WithLp.toLp_ofLp, ofAdd_toAdd]
  · ext g; simp only [SetLike.mem_coe, QuotientGroup.mem_euclideanIntLattice_iff, Set.mem_image,
      Set.mem_range]
    refine ⟨fun hg ↦ by
        choose k hk using hg; refine ⟨_, ⟨k, rfl⟩, ?_⟩
        dsimp only [X]; rw [QuotientGroup.malcevCoordInv_euclideanMalcevBasis]
        apply Multiplicative.toAdd.injective; ext i; exact (hk i).symm,
      fun ⟨_, ⟨k, rfl⟩, hg⟩ i ↦ ⟨k i, by
        rw [← hg]; dsimp only [X]; rw [QuotientGroup.malcevCoordInv_euclideanMalcevBasis]; rfl⟩⟩
  · have hisol_top : (⊤ : Subgroup (QuotientGroup.euclideanIntLattice d)).isolator = ⊤ :=
      eq_top_iff.mpr fun x _ ↦ Subgroup.le_isolator _ trivial
    rcases i with _ | _ | k
    · rw [Group.lowerCentralFiltration_zero, hisol_top, Subgroup.map_top, Subgroup.range_subtype,
        euclidean_lowerCentralFiltration_group]; simp
    · rw [Group.lowerCentralFiltration_one, hisol_top, Subgroup.map_top, Subgroup.range_subtype,
        euclidean_lowerCentralFiltration_group]; simp
    · rw [euclidean_lowerCentralFiltration_group]; split_ifs with h
      · omega
      · rw [inf_bot_eq]
        have hsub : Group.lowerCentralFiltration (QuotientGroup.euclideanIntLattice d) (k + 2) =
            ⊥ := by
          rw [Group.lowerCentralFiltration_succ, eq_bot_iff]
          refine ((⊤ : Subgroup _).lowerCentralSeries_antitone (by omega : 1 ≤ k + 1)).trans ?_
          rw [Subgroup.top_lowerCentralSeries_one]
          exact Subgroup.commutator_le.mpr fun _ _ _ _ ↦ by simp [commutatorElement_def]
        have hisol : (⊥ : Subgroup (QuotientGroup.euclideanIntLattice d)).isolator = ⊥ := by
          rw [eq_bot_iff]; intro x hx
          obtain ⟨n, hn, hxn⟩ := Subgroup.mem_isolator_iff_exists_pow_mem.mp hx
          rw [Subgroup.mem_bot] at hxn ⊢; apply Subtype.ext; apply Multiplicative.toAdd.injective
          have h0 : (n : ℝ) • Multiplicative.toAdd x.val = 0 := by
            simpa [Nat.cast_smul_eq_nsmul] using congrArg (Multiplicative.toAdd ∘ Subtype.val) hxn
          exact (smul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr hn.ne')
        rw [hsub, hisol, Subgroup.map_bot]

/-- **Euclidean base verification (unique smooth extension)** under standard Lean axioms. -/
theorem euclidean_existsUnique_hom_extension (d₁ d₂ : ℕ)
    (φ : QuotientGroup.euclideanIntLattice d₁ →*
      Multiplicative (EuclideanSpace ℝ (Fin d₂))) :
    ∃ Φ : Multiplicative (EuclideanSpace ℝ (Fin d₁)) →*
        Multiplicative (EuclideanSpace ℝ (Fin d₂)),
      (ContMDiff (𝓡 d₁) (𝓡 d₂) ∞ Φ ∧ ∀ x, Φ x.val = φ x) ∧
        ∀ Ψ : Multiplicative (EuclideanSpace ℝ (Fin d₁)) →*
          Multiplicative (EuclideanSpace ℝ (Fin d₂)),
          Continuous Ψ → (∀ x, Ψ x.val = φ x) → Ψ = Φ := by
  let eBasis : Fin d₁ → QuotientGroup.euclideanIntLattice d₁ := fun r ↦
    ⟨Multiplicative.ofAdd (EuclideanSpace.single r 1), fun i ↦ ⟨if i = r then 1 else 0, by
      by_cases h : i = r <;> simp [h]⟩⟩
  let Φ : Multiplicative (EuclideanSpace ℝ (Fin d₁)) →*
      Multiplicative (EuclideanSpace ℝ (Fin d₂)) :=
    { toFun := fun g ↦ Multiplicative.ofAdd
        (∑ r : Fin d₁, (Multiplicative.toAdd g).ofLp r • Multiplicative.toAdd (φ (eBasis r)))
      map_one' := by simp
      map_mul' := fun g₁ g₂ ↦ by
        apply Multiplicative.toAdd.injective; simp [add_smul, Finset.sum_add_distrib] }
  have hΦ_ext : ∀ x : QuotientGroup.euclideanIntLattice d₁, Φ x.val = φ x := fun x ↦ by
    choose k hk using x.property
    have hx_eq : x = ∏ r : Fin d₁, eBasis r ^ k r := by
      apply Subtype.ext; apply Multiplicative.toAdd.injective
      rw [SubmonoidClass.coe_finsetProd, toAdd_prod]; ext i
      simp only [SubgroupClass.coe_zpow, toAdd_zpow, Finset.sum_apply, WithLp.ofLp_sum,
        WithLp.ofLp_smul, zsmul_eq_mul, eBasis, toAdd_ofAdd, PiLp.ofLp_single]
      rw [Finset.sum_eq_single i (fun b _ hb ↦ by simp [Pi.single_eq_of_ne (Ne.symm hb)])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp [hk i]
    conv_rhs => rw [hx_eq, map_prod]
    rw [show Φ x.val = Multiplicative.ofAdd (∑ r : Fin d₁, (k r : ℝ) •
        Multiplicative.toAdd (φ (eBasis r))) from by
      simp only [Φ, MonoidHom.coe_mk, OneHom.coe_mk, hk], ofAdd_sum]
    refine Finset.prod_congr rfl fun r _ ↦ Multiplicative.toAdd.injective (by
      simp [Int.cast_smul_eq_zsmul])
  have hΦ_smooth : ContMDiff (𝓡 d₁) (𝓡 d₂) ∞ Φ := by
    change ContMDiff (𝓡 d₁) 𝓘(ℝ, EuclideanSpace ℝ (Fin d₂)) ∞
      (fun g : EuclideanSpace ℝ (Fin d₁) ↦
        ∑ r : Fin d₁, g.ofLp r • Multiplicative.toAdd (φ (eBasis r)))
    exact (ContDiff.sum fun r _ ↦
      (contDiff_piLp_apply (𝕜 := ℝ) (E := fun _ : Fin d₁ ↦ ℝ) 2 (i := r)).smul
        contDiff_const).contMDiff
  refine ⟨Φ, ⟨hΦ_smooth, hΦ_ext⟩, fun Ψ hΨ_cont hΨ_ext ↦ ?_⟩
  let qMap : (Fin d₁ → ℚ) → Multiplicative (EuclideanSpace ℝ (Fin d₁)) :=
    fun q ↦ Multiplicative.ofAdd (WithLp.toLp 2 fun r ↦ (q r : ℝ))
  have hq_eq : ∀ q : Fin d₁ → ℚ, Ψ (qMap q) = Φ (qMap q) := fun q ↦ by
    let D : ℕ := ∏ r : Fin d₁, (q r).den
    have hD_pos : 0 < D := Finset.prod_pos fun r _ ↦ (q r).pos
    let k : Fin d₁ → ℤ := fun r ↦ (q r).num * ↑(D / (q r).den)
    have hk_eq : ∀ r : Fin d₁, (D : ℝ) * (q r : ℝ) = (k r : ℝ) := fun r ↦ by
      have hmul : ((D / (q r).den : ℕ) : ℝ) * ((q r).den : ℝ) = (D : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ (Finset.mem_univ r))
      have hden_ne : ((q r).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q r).den_nz
      dsimp only [k]; rw [Int.cast_mul, Int.cast_natCast]; nth_rw 1 [← hmul]
      calc ((D / (q r).den : ℕ) : ℝ) * ((q r).den : ℝ) * (q r : ℝ)
        _ = ((D / (q r).den : ℕ) : ℝ) * (((q r).den : ℝ) * (q r : ℝ)) := by ring
        _ = ((q r).num : ℝ) * ((D / (q r).den : ℕ) : ℝ) := by
          rw [Rat.cast_def]; field_simp [hden_ne]
    have hpow_mem : qMap q ^ D ∈ QuotientGroup.euclideanIntLattice d₁ := fun r ↦ ⟨k r, by
      simp [qMap, hk_eq r]⟩
    have hpow_eq : Ψ (qMap q) ^ D = Φ (qMap q) ^ D := by
      rw [← map_pow Ψ, ← map_pow Φ]
      exact (hΨ_ext ⟨_, hpow_mem⟩).trans (hΦ_ext ⟨_, hpow_mem⟩).symm
    apply Multiplicative.toAdd.injective
    have hsm : (D : ℝ) • Multiplicative.toAdd (Ψ (qMap q)) =
        (D : ℝ) • Multiplicative.toAdd (Φ (qMap q)) := by
      simpa [Nat.cast_smul_eq_nsmul] using congrArg Multiplicative.toAdd hpow_eq
    exact smul_right_injective _ (Nat.cast_ne_zero.mpr hD_pos.ne') hsm
  have hdense : DenseRange qMap := by
    let e : (Fin d₁ → ℝ) ≃ₜ Multiplicative (EuclideanSpace ℝ (Fin d₁)) :=
      { toFun := fun t ↦ Multiplicative.ofAdd (WithLp.toLp 2 t)
        invFun := fun g ↦ (Multiplicative.toAdd g).ofLp
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_ofAdd.comp (PiLp.continuous_toLp 2 _)
        continuous_invFun := (PiLp.continuous_ofLp 2 _).comp continuous_toAdd }
    exact e.surjective.denseRange.comp (DenseRange.piMap fun _ ↦ Rat.denseRange_cast) e.continuous
  exact DFunLike.ext' (hΨ_cont.ext_on hdense hΦ_smooth.continuous fun _ ⟨q, hq⟩ ↦ hq ▸ hq_eq q)

/-- **Sharpness of simple connectedness (exponential map on `Circle`)** under standard
Lean axioms. -/
theorem not_injective_lieExp_circle :
    ¬ Function.Injective (lieExp (I := 𝓡 1) (G := Circle)) := fun hinj ↦ by
  have h1 : (2 * Real.pi) • circleExpGenerator = 0 := hinj (by
    rw [lieExp_circleExpGenerator, Circle.exp_two_pi, lieExp_zero])
  rcases smul_eq_zero.mp h1 with hpi | hgen
  · linarith [Real.pi_pos]
  · exact circleExpGenerator_ne_zero hgen

/-- **Sharpness of simple connectedness (non-unique extensions from `⊥ ≤ Circle`)** under
standard Lean axioms. -/
theorem not_unique_extension_circle_bot :
    ¬ SimplyConnectedSpace Circle ∧ (PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice
      (⊥ : Subgroup Circle)) ∧
      ∃ (φ : (⊥ : Subgroup Circle) →* Circle) (Φ₁ Φ₂ : Circle →* Circle),
        Continuous Φ₁ ∧ Continuous Φ₂ ∧
          (∀ x, Φ₁ x.val = φ x) ∧ (∀ x, Φ₂ x.val = φ x) ∧ Φ₁ ≠ Φ₂ := by
  refine ⟨Circle.not_simplyConnectedSpace, inferInstance, 1, 1, MonoidHom.id Circle,
    continuous_const, continuous_id, fun _ ↦ rfl, fun ⟨_, hx⟩ ↦ Subgroup.mem_bot.mp hx,
    fun h ↦ ?_⟩
  have hneg : ((-1 : Circle) : ℂ) = ((1 : Circle) : ℂ) :=
    congrArg Subtype.val (DFunLike.congr_fun h.symm (-1))
  norm_num at hneg

/-- **Sharpness of cocompactness (non-unique extensions from `⊥ ≤ ℝ`)** under standard Lean
axioms. -/
theorem not_unique_extension_euclidean_bot :
    ¬ (PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice (⊥ : Subgroup (Multiplicative
      (EuclideanSpace ℝ (Fin 1))))) ∧
      ∃ (φ : (⊥ : Subgroup (Multiplicative (EuclideanSpace ℝ (Fin 1)))) →*
          Multiplicative (EuclideanSpace ℝ (Fin 1)))
        (Φ₁ Φ₂ : Multiplicative (EuclideanSpace ℝ (Fin 1)) →*
          Multiplicative (EuclideanSpace ℝ (Fin 1))),
        Continuous Φ₁ ∧ Continuous Φ₂ ∧
          (∀ x, Φ₁ x.val = φ x) ∧ (∀ x, Φ₂ x.val = φ x) ∧ Φ₁ ≠ Φ₂ := by
  refine ⟨fun h ↦ ?_, 1, 1, MonoidHom.id _, continuous_const, continuous_id, fun _ ↦ rfl,
    fun ⟨_, hx⟩ ↦ Subgroup.mem_bot.mp hx, fun h ↦ ?_⟩
  · have hc : CompactSpace (Multiplicative (EuclideanSpace ℝ (Fin 1))) :=
      Subgroup.isCocompact_bot_iff.mp h.toIsCocompact
    have hcE : CompactSpace (EuclideanSpace ℝ (Fin 1)) :=
      (⟨Multiplicative.toAdd, continuous_id, continuous_id⟩ :
        Multiplicative (EuclideanSpace ℝ (Fin 1)) ≃ₜ EuclideanSpace ℝ (Fin 1)).compactSpace
    exact (not_compactSpace_iff.mpr inferInstance) hcE
  · have hv := congrFun (congrArg (fun x ↦ (Multiplicative.toAdd x).ofLp)
      (DFunLike.congr_fun h.symm (Multiplicative.ofAdd (EuclideanSpace.single 0 1)))) 0
    simp at hv

end EuclideanAndSharpness
end LieGroup

end PaperLib
