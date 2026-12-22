module

public import PaperLib.Combinatorics.AssociationScheme.JordanConfig
public import PaperLib.Combinatorics.AssociationScheme.RelCoherentConfig
public import PaperLib.Combinatorics.AssociationScheme.ThinCoherentConfig

import PaperLib.Algebra.Loop.HalfHom
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Algebraic J-Automorphisms, Algebraic Fusions, and Autonomy

Theory of algebraic Jordan automorphisms, algebraic fusions, total coherent automorphisms,
Scott's theorem for thin association schemes, and autonomy of relational Jordan configurations:
1. Transposition involution `relTransposePerm`, linear extension `relLinearExt`, algebraic
   Jordan automorphism group `algJAutGroup`, centrality of transposition
   (`relTransposePerm_mem_center_algJAutGroup`), orbit-union fusions (`algFusionRel`, `algFusion`),
   and closure of relational Jordan configurations and schemes under algebraic fusions
   (`isRelJordanConfig_algFusion`, `isRelJordanScheme_algFusion`).
2. Algebraic coherent automorphisms (`algAutGroup`), total automorphisms (`algTotalAutGroup`),
   equality on commutative coherent configurations
   (`algAutGroup_eq_algTotalAutGroup_of_isCommutative`),
   index-`2` law on noncommutative configurations (`algAutGroup_index_eq_two_of_not_isCommutative`,
   `subgroup_inter_algAutGroup_index_eq_two`), coherent closure under $\mathsf{AAut}$-fusions
   (`algFusion_isRelCoherentConfig_of_le_algAutGroup`), Scott's theorem for thin association
   schemes (`algJAutGroup_eq_algTotalAutGroup_of_isThin`), and autonomy vs. non-autonomy
   (`IsNonAutonomous`, `IsAutonomous`, isomorphism invariance).
3. Concrete non-degenerate witnesses (`trivialRelRainbow`, `directedThreeCycleRainbow`, and
   `Equiv.Perm (Fin 3)` regular scheme).

## Main declarations

* `AssociationScheme.relTransposePerm`, `AssociationScheme.relLinearExt`,
  `AssociationScheme.algJAutGroup`, `AssociationScheme.relTransposePerm_mem_algJAutGroup`,
  `AssociationScheme.relLinearExt_jordanMul_iff`,
  `AssociationScheme.relTransposePerm_mem_center_algJAutGroup`, `AssociationScheme.algFusionRel`,
  `AssociationScheme.algFusion`, `AssociationScheme.algFusionRel_symm_or_disjoint`,
  `AssociationScheme.isRelRainbow_algFusion`, `AssociationScheme.isFusion_algFusion`,
  `AssociationScheme.mem_rainbowAlgebra_algFusion_iff`,
  `AssociationScheme.isRelJordanConfig_algFusion`, `AssociationScheme.isRelJordanScheme_algFusion`.
* `AssociationScheme.algAutGroup`, `AssociationScheme.algAutGroup_le_algJAutGroup`,
  `AssociationScheme.algTotalAutGroup`, `AssociationScheme.algTotalAutGroup_le_algJAutGroup`,
  `AssociationScheme.IsRelCoherentConfig.IsCommutative`,
  `AssociationScheme.algAutGroup_eq_algTotalAutGroup_of_isCommutative`,
  `AssociationScheme.algAutGroup_index_eq_two_of_not_isCommutative`,
  `AssociationScheme.subgroup_inter_algAutGroup_index_eq_two`,
  `AssociationScheme.algFusion_isRelCoherentConfig_of_le_algAutGroup`,
  `AssociationScheme.algJAutGroup_eq_algTotalAutGroup_of_isThin`,
  `AssociationScheme.IsNonAutonomous`, `AssociationScheme.IsAutonomous`,
  `AssociationScheme.IsRelCoherentConfig.isNonAutonomous`,
  `AssociationScheme.RelRainbowIso.isNonAutonomous_iff`,
  `AssociationScheme.RelRainbowIso.isAutonomous_iff`.
* `AssociationScheme.isNonAutonomous_trivialRelRainbow`,
  `AssociationScheme.isNonAutonomous_directedThreeCycleRainbow`,
  `AssociationScheme.scott_thin_directedThreeCycleRainbow`,
  `AssociationScheme.exists_nonCommutative_algAutGroup_index_two`.

## References

* Mikhail Muzychuk, Christian Pech, Andrew Woldar, *Classification of thin Jordan schemes*,
  arXiv:2509.04068 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix
namespace AssociationScheme

/-! ### Section 1: Algebraic J-Automorphisms and Algebraic Fusions -/

section JAutAndFusion
universe u v
variable {X : Type u}

/-- The transposition permutation $\tau : s \mapsto s^{\mathsf{T}}$ on the basic relations of a
rainbow $S$. -/
@[expose] def relTransposePerm {S : Set (Set (X × X))} (hS : IsRelRainbow S) : Equiv.Perm S where
  toFun s := ⟨relTranspose s.val, hS.relTranspose_mem s.property⟩
  invFun s := ⟨relTranspose s.val, hS.relTranspose_mem s.property⟩
  left_inv s := Subtype.ext (relTranspose_relTranspose s.val)
  right_inv s := Subtype.ext (relTranspose_relTranspose s.val)

@[simp] lemma relTransposePerm_apply {S : Set (Set (X × X))} (hS : IsRelRainbow S) (s : S) :
    (relTransposePerm hS s).val = relTranspose s.val := rfl

lemma relTransposePerm_mul_self {S : Set (Set (X × X))} (hS : IsRelRainbow S) :
    relTransposePerm hS * relTransposePerm hS = 1 := by
  ext s; simp [Equiv.Perm.mul_apply, relTranspose_relTranspose]

section LinearExt
variable [Fintype X] [DecidableEq X]

private noncomputable def relBasis (F : Type v) [Field F] {S : Set (Set (X × X))}
    (hS : IsRelRainbow S) : Module.Basis S F (rainbowAlgebra F hS).toSubmodule :=
  let hlin : LinearIndependent F (fun s : S ↦ relAdjMatrix F s.val) :=
    linearIndependent_relAdjMatrix_field (fun s ↦ hS.nonempty s.property) fun x y ↦
      ⟨⟨relAt S x y, hS.relAt_mem x y⟩, hS.mem_relAt x y, fun d hd ↦
        Subtype.ext (hS.relAt_unique d.property hd)⟩
  let hsp : Submodule.span F (Set.range fun s : S ↦ relAdjMatrix F s.val) =
      (rainbowAlgebra F hS).toSubmodule := by
    rw [rainbowAlgebra_def]; congr 1; ext M; simp [Set.mem_image]
  (Module.Basis.span hlin).map (LinearEquiv.ofEq _ _ hsp)

private lemma relBasis_apply (F : Type v) [Field F] {S : Set (Set (X × X))}
    (hS : IsRelRainbow S) (s : S) :
    ((relBasis F hS s : (rainbowAlgebra F hS).toSubmodule) : Matrix X X F) =
      relAdjMatrix F s.val := by
  dsimp only [relBasis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply]
  exact congrArg Subtype.val (Module.Basis.span_apply _ s)

/-- Linear extension of a permutation $\varphi \in \mathrm{Sym}(S)$ to a linear automorphism of
the rainbow algebra $\mathcal{A}_F(S)$. -/
noncomputable def relLinearExt (F : Type v) [Field F] {S : Set (Set (X × X))}
    (hS : IsRelRainbow S) (φ : Equiv.Perm S) :
    (rainbowAlgebra F hS).toSubmodule ≃ₗ[F] (rainbowAlgebra F hS).toSubmodule := by
  classical
  let b := relBasis F hS
  refine LinearEquiv.ofLinearMap (b.constr F (fun s ↦ b (φ s)))
    (b.constr F (fun s ↦ b (φ⁻¹ s))) (b.ext fun s ↦ ?_) (b.ext fun s ↦ ?_) <;> simp

private lemma relLinearExt_relBasis (F : Type v) [Field F] {S : Set (Set (X × X))}
    (hS : IsRelRainbow S) (φ : Equiv.Perm S) (s : S) :
    ((relLinearExt F hS φ (relBasis F hS s) :
        (rainbowAlgebra F hS).toSubmodule) : Matrix X X F) = relAdjMatrix F (φ s).val := by
  have h1 : relLinearExt F hS φ (relBasis F hS s) = relBasis F hS (φ s) := by
    change (relBasis F hS).constr F (fun t ↦ relBasis F hS (φ t)) (relBasis F hS s) =
      relBasis F hS (φ s)
    simp
  rw [h1, relBasis_apply]

lemma relLinearExt_relAdjMatrix (F : Type v) [Field F] {S : Set (Set (X × X))}
    (hS : IsRelRainbow S) (φ : Equiv.Perm S) (s : S) :
    ((relLinearExt F hS φ ⟨relAdjMatrix F s.val, relAdjMatrix_mem_rainbowAlgebra F hS s.property⟩ :
        (rainbowAlgebra F hS).toSubmodule) : Matrix X X F) = relAdjMatrix F (φ s).val := by
  classical
  have hb : (⟨relAdjMatrix F s.val, relAdjMatrix_mem_rainbowAlgebra F hS s.property⟩ :
      (rainbowAlgebra F hS).toSubmodule) = relBasis F hS s :=
    Subtype.ext (relBasis_apply F hS s).symm
  rw [hb]
  exact relLinearExt_relBasis F hS φ s

lemma relLinearExt_allOnes (F : Type v) [Field F] {S : Set (Set (X × X))}
    (hS : IsRelRainbow S) (φ : Equiv.Perm S) :
    (relLinearExt F hS φ ⟨allOnes X F, (rainbowAlgebra F hS).allOnes_mem⟩ : Matrix X X F) =
      allOnes X F := by
  classical
  let _ : Fintype S := hS.finite.fintype
  have hsum : (⟨allOnes X F, (rainbowAlgebra F hS).allOnes_mem⟩ :
      (rainbowAlgebra F hS).toSubmodule) = ∑ s : S, relBasis F hS s := by
    apply Subtype.ext; push_cast; simp_rw [relBasis_apply]
    exact (sum_relAdjMatrix_eq_allOnes_field (X := X) F (r := fun s : S ↦ s.val) fun x y ↦
      ⟨⟨relAt S x y, hS.relAt_mem x y⟩, hS.mem_relAt x y, fun d hd ↦
        Subtype.ext (hS.relAt_unique d.property hd)⟩).symm
  rw [hsum, map_sum]; push_cast
  simp_rw [relLinearExt_relBasis]
  rw [Equiv.sum_comp φ fun s : S ↦ relAdjMatrix F s.val]
  exact sum_relAdjMatrix_eq_allOnes_field (X := X) F (r := fun s : S ↦ s.val) fun x y ↦
    ⟨⟨relAt S x y, hS.relAt_mem x y⟩, hS.mem_relAt x y, fun d hd ↦
      Subtype.ext (hS.relAt_unique d.property hd)⟩

end LinearExt

/-- Subgroup $\mathsf{JAut}(\mathfrak{S}) \le \mathrm{Sym}(S)$ of algebraic Jordan
automorphisms of a relational Jordan configuration $(X, S)$: permutations preserving all Jordan
intersection numbers $p_{\{u, v\}}^w$. -/
@[expose] def algJAutGroup {S : Set (Set (X × X))} (_hS : IsRelJordanConfig S) :
    Subgroup (Equiv.Perm S) where
  carrier := {φ : Equiv.Perm S | ∀ u v w : S,
    jordanIntersectionNumber (φ u).val (φ v).val (φ w).val =
        jordanIntersectionNumber u.val v.val w.val}
  mul_mem' {φ ψ} hφ hψ u v w := (hφ (ψ u) (ψ v) (ψ w)).trans (hψ u v w)
  one_mem' _ _ _ := rfl
  inv_mem' {φ} hφ u v w := by simpa using (hφ (φ⁻¹ u) (φ⁻¹ v) (φ⁻¹ w)).symm

lemma mem_algJAutGroup_iff {S : Set (Set (X × X))}
    (hS : IsRelJordanConfig S) {φ : Equiv.Perm S} :
    φ ∈ algJAutGroup hS ↔ ∀ u v w : S,
      jordanIntersectionNumber (φ u).val (φ v).val (φ w).val =
          jordanIntersectionNumber u.val v.val w.val :=
  Iff.rfl

private lemma jordanInterCount_relTranspose (s r : Set (X × X)) (x y : X) :
    jordanInterCount (relTranspose s) (relTranspose r) x y = jordanInterCount s r y x := by
  rw [jordanInterCount_def, jordanInterCount_def, add_comm]
  congr 1 <;>
  · congr 1; ext z; simp [mem_relNbhd_iff, mem_relTranspose_iff, and_comm]

/-- The transposition permutation $\tau : s \mapsto s^{\mathsf{T}}$ belongs to
$\mathsf{JAut}(\mathfrak{S})$. -/
theorem relTransposePerm_mem_algJAutGroup {S : Set (Set (X × X))}
    (hS : IsRelJordanConfig S) : relTransposePerm hS.isRelRainbow ∈ algJAutGroup hS := by
  intro u v w
  obtain ⟨⟨x, y⟩, hxy⟩ := hS.isRelRainbow.nonempty w.property
  have hxy_t : (y, x) ∈ (relTransposePerm hS.isRelRainbow w).val := hxy
  simp only [relTransposePerm_apply] at hxy_t ⊢
  rw [← hS.jordanInterCount_eq (hS.isRelRainbow.relTranspose_mem u.property)
      (hS.isRelRainbow.relTranspose_mem v.property)
          (hS.isRelRainbow.relTranspose_mem w.property) hxy_t,
    ← hS.jordanInterCount_eq u.property v.property w.property hxy]
  exact jordanInterCount_relTranspose u.val v.val y x

private lemma sum_jordanMul {ι A F : Type*} [Fintype A] [Field F]
    (s : Finset ι) (f : ι → Matrix A A F) (B : Matrix A A F) :
    jordanMul (∑ i ∈ s, f i) B = ∑ i ∈ s, jordanMul (f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_jordanMul, ih, Finset.sum_insert ha]

private lemma jordanMul_sum {ι A F : Type*} [Fintype A] [Field F]
    (M : Matrix A A F) (s : Finset ι) (f : ι → Matrix A A F) :
    jordanMul M (∑ i ∈ s, f i) = ∑ i ∈ s, jordanMul M (f i) := by
  rw [jordanMul_comm, sum_jordanMul]
  exact Finset.sum_congr rfl fun i _ ↦ jordanMul_comm (f i) M

/-- The rainbow algebra $\mathbb{C}[S]$ of a relational Jordan configuration is closed under
`jordanMul`. -/
lemma jordanMul_mem_rainbowAlgebra [Fintype X] [DecidableEq X] {S : Set (Set (X × X))}
    (hS : IsRelJordanConfig S) {M N : Matrix X X ℂ}
    (hM : M ∈ (rainbowAlgebra ℂ hS.isRelRainbow).toSubmodule)
    (hN : N ∈ (rainbowAlgebra ℂ hS.isRelRainbow).toSubmodule) :
    jordanMul M N ∈ (rainbowAlgebra ℂ hS.isRelRainbow).toSubmodule := by
  change jordanMul M N ∈ rainbowAlgebra ℂ hS.isRelRainbow
  change M ∈ rainbowAlgebra ℂ hS.isRelRainbow at hM
  change N ∈ rainbowAlgebra ℂ hS.isRelRainbow at hN
  rw [← toRainbowAlgebra_coherentJordanAlgebra ℂ hS, CoherentJordanAlgebra.mem_toRainbowAlgebra]
    at hM hN ⊢
  exact (coherentJordanAlgebra ℂ hS).jordanMul_mem hM hN

/-- Linear extension of a permutation $\varphi \in \mathrm{Sym}(S)$ preserves `jordanMul` on
$\mathbb{C}[S]$ if and only if $\varphi \in \mathsf{JAut}(S)$. -/
theorem relLinearExt_jordanMul_iff [Fintype X] [DecidableEq X] {S : Set (Set (X × X))}
    (hS : IsRelJordanConfig S) (φ : Equiv.Perm S) :
    (∀ M N : (rainbowAlgebra ℂ hS.isRelRainbow).toSubmodule,
      (relLinearExt ℂ hS.isRelRainbow φ
          ⟨jordanMul M.val N.val, jordanMul_mem_rainbowAlgebra hS M.property N.property⟩ : Matrix
              X X ℂ) =
        jordanMul (relLinearExt ℂ hS.isRelRainbow φ M : Matrix X X ℂ)
          (relLinearExt ℂ hS.isRelRainbow φ N : Matrix X X ℂ)) ↔ φ ∈ algJAutGroup hS := by
  classical
  let _ : Fintype S := hS.isRelRainbow.finite.fintype
  have repr_sum : ∀ M : (rainbowAlgebra ℂ hS.isRelRainbow).toSubmodule,
      M = ∑ s : S, (relBasis ℂ hS.isRelRainbow).repr M s •
        ⟨relAdjMatrix ℂ s.val, relAdjMatrix_mem_rainbowAlgebra ℂ hS.isRelRainbow s.property⟩ :=
            fun M ↦ by
    refine ((relBasis ℂ hS.isRelRainbow).sum_repr M).symm.trans (Finset.sum_congr rfl fun s _ ↦ ?_)
    congr 1; exact Subtype.ext (relBasis_apply ℂ hS.isRelRainbow s)
  constructor
  · intro hmul u v w
    have huv := hmul ⟨relAdjMatrix ℂ u.val, relAdjMatrix_mem_rainbowAlgebra ℂ hS.isRelRainbow
        u.property⟩
      ⟨relAdjMatrix ℂ v.val, relAdjMatrix_mem_rainbowAlgebra ℂ hS.isRelRainbow v.property⟩
    have h2 := congr_arg ((2 : ℂ) • ·) huv
    change (2 : ℂ) • (relLinearExt ℂ hS.isRelRainbow φ
        ⟨jordanMul (relAdjMatrix ℂ u.val) (relAdjMatrix ℂ v.val),
          jordanMul_mem_rainbowAlgebra hS
              (relAdjMatrix_mem_rainbowAlgebra ℂ hS.isRelRainbow u.property)
            (relAdjMatrix_mem_rainbowAlgebra ℂ hS.isRelRainbow v.property)⟩ : Matrix X X ℂ) =
      (2 : ℂ) • jordanMul
        (relLinearExt ℂ hS.isRelRainbow φ
          ⟨relAdjMatrix ℂ u.val, relAdjMatrix_mem_rainbowAlgebra ℂ hS.isRelRainbow u.property⟩ :
            Matrix X X ℂ)
        (relLinearExt ℂ hS.isRelRainbow φ
          ⟨relAdjMatrix ℂ v.val, relAdjMatrix_mem_rainbowAlgebra ℂ hS.isRelRainbow v.property⟩ :
            Matrix X X ℂ) at h2
    rw [relLinearExt_relAdjMatrix, relLinearExt_relAdjMatrix,
      two_smul_jordanMul_relAdjMatrix ℂ hS (φ u).property (φ v).property] at h2
    have h2lhs : (2 : ℂ) • (⟨jordanMul (relAdjMatrix ℂ u.val) (relAdjMatrix ℂ v.val),
          jordanMul_mem_rainbowAlgebra hS
              (relAdjMatrix_mem_rainbowAlgebra ℂ hS.isRelRainbow u.property)
            (relAdjMatrix_mem_rainbowAlgebra ℂ hS.isRelRainbow v.property)⟩ :
          (rainbowAlgebra ℂ hS.isRelRainbow).toSubmodule) =
      ∑ t : S, (jordanIntersectionNumber u.val v.val t.val : ℂ) • relBasis ℂ hS.isRelRainbow t := by
      apply Subtype.ext; push_cast; simp_rw [relBasis_apply]
      exact two_smul_jordanMul_relAdjMatrix ℂ hS u.property v.property
    have hmap : (relLinearExt ℂ hS.isRelRainbow φ)
        (∑ t : S, (jordanIntersectionNumber u.val v.val t.val : ℂ) • relBasis ℂ hS.isRelRainbow t) =
      ∑ t : S, (jordanIntersectionNumber u.val v.val t.val : ℂ) •
        relBasis ℂ hS.isRelRainbow (φ t) := by
      simp only [map_sum, map_smul]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      congr 1; exact Subtype.ext (by rw [relBasis_apply, relLinearExt_relBasis])
    have hlhs2 : (2 : ℂ) • (relLinearExt ℂ hS.isRelRainbow φ
        ⟨jordanMul (relAdjMatrix ℂ u.val) (relAdjMatrix ℂ v.val),
          jordanMul_mem_rainbowAlgebra hS
              (relAdjMatrix_mem_rainbowAlgebra ℂ hS.isRelRainbow u.property)
            (relAdjMatrix_mem_rainbowAlgebra ℂ hS.isRelRainbow v.property)⟩ : Matrix X X ℂ) =
      ∑ t : S, (jordanIntersectionNumber u.val v.val t.val : ℂ) • relAdjMatrix ℂ (φ t).val := by
      have hm := congrArg
        (fun z : (rainbowAlgebra ℂ hS.isRelRainbow).toSubmodule ↦ (z : Matrix X X ℂ))
        ((map_smul (relLinearExt ℂ hS.isRelRainbow φ) (2 : ℂ) _).symm.trans
          ((congrArg (relLinearExt ℂ hS.isRelRainbow φ) h2lhs).trans hmap))
      simpa [relBasis_apply] using hm
    rw [hlhs2] at h2
    obtain ⟨⟨x₀, y₀⟩, hp₀⟩ := hS.isRelRainbow.nonempty (φ w).property
    have hev := congr_arg (fun M : Matrix X X ℂ ↦ M x₀ y₀) h2
    rw [Matrix.sum_apply, Matrix.sum_apply,
      Finset.sum_eq_single_of_mem w (Finset.mem_univ _) (fun t _ hne ↦ by
        simp [relAdjMatrix_apply_of_notMem fun hm ↦
          hne (φ.injective (Subtype.ext (hS.isRelRainbow.eq_of_mem (φ t).property
              (φ w).property hm hp₀)))]),
      Finset.sum_eq_single_of_mem (φ w) (Finset.mem_univ _) (fun t _ hne ↦ by
        simp [relAdjMatrix_apply_of_notMem fun hm ↦
          hne (Subtype.ext (hS.isRelRainbow.eq_of_mem t.property (φ w).property hm hp₀))])] at hev
    simp only [Matrix.smul_apply, smul_eq_mul, relAdjMatrix_apply_of_mem hp₀, mul_one] at hev
    exact Nat.cast_injective hev.symm
  · intro hφ M N
    have hspan_eq : ∀ s r : S,
        (relLinearExt ℂ hS.isRelRainbow φ ⟨jordanMul (relAdjMatrix ℂ s.val) (relAdjMatrix ℂ r.val),
          jordanMul_mem_rainbowAlgebra hS
              (relAdjMatrix_mem_rainbowAlgebra ℂ hS.isRelRainbow s.property)
            (relAdjMatrix_mem_rainbowAlgebra ℂ hS.isRelRainbow r.property)⟩ : Matrix X X ℂ) =
        jordanMul (relAdjMatrix ℂ (φ s).val) (relAdjMatrix ℂ (φ r).val) := fun s r ↦ by
      have hwrap : (2 : ℂ) • (⟨jordanMul (relAdjMatrix ℂ s.val) (relAdjMatrix ℂ r.val),
            jordanMul_mem_rainbowAlgebra hS
                (relAdjMatrix_mem_rainbowAlgebra ℂ hS.isRelRainbow s.property)
              (relAdjMatrix_mem_rainbowAlgebra ℂ hS.isRelRainbow r.property)⟩ :
            (rainbowAlgebra ℂ hS.isRelRainbow).toSubmodule) =
          ∑ t : S, (jordanIntersectionNumber s.val r.val t.val : ℂ) •
            ⟨relAdjMatrix ℂ t.val, relAdjMatrix_mem_rainbowAlgebra ℂ hS.isRelRainbow t.property⟩ :=
        Subtype.ext (by simpa using two_smul_jordanMul_relAdjMatrix ℂ hS s.property r.property)
      have hm := congr_arg (fun z : (rainbowAlgebra ℂ hS.isRelRainbow).toSubmodule ↦
        (relLinearExt ℂ hS.isRelRainbow φ z : Matrix X X ℂ)) hwrap
      simp only [map_smul, map_sum] at hm; push_cast at hm
      simp_rw [relLinearExt_relAdjMatrix] at hm
      refine smul_right_injective (Matrix X X ℂ) (two_ne_zero' ℂ) ?_
      dsimp only
      rw [hm, two_smul_jordanMul_relAdjMatrix ℂ hS (φ s).property (φ r).property,
        ← Equiv.sum_comp φ fun t : S ↦
          (jordanIntersectionNumber (φ s).val (φ r).val t.val : ℂ) • relAdjMatrix ℂ t.val]
      refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [hφ s r t]
    let b := relBasis ℂ hS.isRelRainbow
    let c := b.repr M; let d := b.repr N
    have hM_eq : M = ∑ s : S, c s •
        ⟨relAdjMatrix ℂ s.val, relAdjMatrix_mem_rainbowAlgebra ℂ hS.isRelRainbow s.property⟩ :=
            repr_sum M
    have hN_eq : N = ∑ r : S, d r •
        ⟨relAdjMatrix ℂ r.val, relAdjMatrix_mem_rainbowAlgebra ℂ hS.isRelRainbow r.property⟩ :=
            repr_sum N
    have hc : (M : Matrix X X ℂ) = ∑ s : S, c s • relAdjMatrix ℂ s.val := by
      have h := congrArg Subtype.val hM_eq; simpa using h
    have hd : (N : Matrix X X ℂ) = ∑ r : S, d r • relAdjMatrix ℂ r.val := by
      have h := congrArg Subtype.val hN_eq; simpa using h
    have hJM : jordanMul (M : Matrix X X ℂ) (N : Matrix X X ℂ) =
        ∑ s : S, ∑ r : S, (c s * d r) • jordanMul (relAdjMatrix ℂ s.val)
            (relAdjMatrix ℂ r.val) := by
      rw [hc, hd]
      simp_rw [sum_jordanMul, jordanMul_sum, smul_jordanMul, jordanMul_smul, smul_smul]
    have hjwrap : (⟨jordanMul (M : Matrix X X ℂ) (N : Matrix X X ℂ),
        jordanMul_mem_rainbowAlgebra hS M.property N.property⟩ :
          (rainbowAlgebra ℂ hS.isRelRainbow).toSubmodule) =
      ∑ s : S, ∑ r : S, (c s * d r) • ⟨jordanMul (relAdjMatrix ℂ s.val) (relAdjMatrix ℂ r.val),
        jordanMul_mem_rainbowAlgebra hS
            (relAdjMatrix_mem_rainbowAlgebra ℂ hS.isRelRainbow s.property)
          (relAdjMatrix_mem_rainbowAlgebra ℂ hS.isRelRainbow r.property)⟩ :=
      Subtype.ext (by simpa using hJM)
    rw [hjwrap]; simp only [map_sum, map_smul]; push_cast
    simp_rw [hspan_eq]
    rw [hM_eq, hN_eq]; simp only [map_sum, map_smul]; push_cast
    simp_rw [relLinearExt_relAdjMatrix, sum_jordanMul, jordanMul_sum, smul_jordanMul,
      jordanMul_smul, smul_smul]

private lemma relLinearExt_one_of_mem_algJAutGroup [Fintype X] [DecidableEq X]
    {S : Set (Set (X × X))} (hS : IsRelJordanConfig S) {φ : Equiv.Perm S}
    (hφ : φ ∈ algJAutGroup hS) :
    relLinearExt ℂ hS.isRelRainbow φ ⟨1, (rainbowAlgebra ℂ hS.isRelRainbow).one_mem⟩ =
      ⟨1, (rainbowAlgebra ℂ hS.isRelRainbow).one_mem⟩ := by
  let ψ := relLinearExt ℂ hS.isRelRainbow φ
  let one : (rainbowAlgebra ℂ hS.isRelRainbow).toSubmodule :=
    ⟨1, (rainbowAlgebra ℂ hS.isRelRainbow).one_mem⟩
  have hinv := (relLinearExt_jordanMul_iff hS φ).mpr hφ one (ψ.symm one)
  have h1 : (ψ ⟨jordanMul one.val (ψ.symm one).val,
      jordanMul_mem_rainbowAlgebra hS one.property (ψ.symm one).property⟩ : Matrix X X ℂ) =
      (one : Matrix X X ℂ) := by
    simp only [one, one_jordanMul]; exact congrArg Subtype.val (ψ.apply_symm_apply one)
  have h2 : jordanMul (ψ one : Matrix X X ℂ) (ψ (ψ.symm one) : Matrix X X ℂ) =
      (ψ one : Matrix X X ℂ) := by
    rw [ψ.apply_symm_apply one]; exact jordanMul_one _
  exact Subtype.ext (h2.symm.trans (hinv.symm.trans h1))

private lemma diag_mem_iff_map_diag_of_algJAutGroup [Finite X] {S : Set (Set (X × X))}
    (hS : IsRelJordanConfig S) {φ : Equiv.Perm S} (hφ : φ ∈ algJAutGroup hS) (s : S) :
    (φ s).val ⊆ fullDiagRel X ↔ s.val ⊆ fullDiagRel X := by
  cases nonempty_fintype X; classical
  let _ : Fintype S := hS.isRelRainbow.finite.fintype
  have hfwd : ∀ (ψ : Equiv.Perm S), ψ ∈ algJAutGroup hS →
      ∀ t : S, t.val ⊆ fullDiagRel X → (ψ t).val ⊆ fullDiagRel X := fun ψ hψ t ht ↦ by
    have hone : (relLinearExt ℂ hS.isRelRainbow ψ
        ⟨1, (rainbowAlgebra ℂ hS.isRelRainbow).one_mem⟩ : Matrix X X ℂ) = 1 :=
      congrArg Subtype.val (relLinearExt_one_of_mem_algJAutGroup hS hψ)
    let D : Finset S := Finset.univ.filter fun d : S ↦ d.val ⊆ fullDiagRel X
    have hsum1 : (⟨1, (rainbowAlgebra ℂ hS.isRelRainbow).one_mem⟩ :
        (rainbowAlgebra ℂ hS.isRelRainbow).toSubmodule) =
        ∑ d ∈ D, ⟨relAdjMatrix ℂ d.val, relAdjMatrix_mem_rainbowAlgebra ℂ hS.isRelRainbow
            d.property⟩ := by
      apply Subtype.ext; push_cast; ext x y; rw [Matrix.sum_apply]
      by_cases hxy : x = y
      · subst hxy; rw [Matrix.one_apply_eq]
        let d₀ : S := ⟨relAt S x x, hS.isRelRainbow.relAt_mem x x⟩
        have hd₀_sub : d₀.val ⊆ fullDiagRel X :=
          (hS.isRelRainbow.diag_subset_or_disjoint d₀.property).resolve_right fun hdisj ↦
            Set.disjoint_left.mp hdisj (hS.isRelRainbow.mem_relAt x x)
              (mem_fullDiagRel_iff.mpr rfl)
        have hd₀_mem : d₀ ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd₀_sub⟩
        symm
        rw [Finset.sum_eq_single_of_mem d₀ hd₀_mem fun d _ hne ↦
          relAdjMatrix_apply_of_notMem fun hxd ↦
            hne (Subtype.ext (hS.isRelRainbow.relAt_unique d.property hxd))]
        exact relAdjMatrix_apply_of_mem (hS.isRelRainbow.mem_relAt x x)
      · rw [Matrix.one_apply_ne hxy]; symm
        exact Finset.sum_eq_zero fun d hd ↦
          relAdjMatrix_apply_of_notMem fun hxd ↦
            hxy (mem_fullDiagRel_iff.mp ((Finset.mem_filter.mp hd).2 hxd))
    have hmap : (relLinearExt ℂ hS.isRelRainbow ψ
        ⟨1, (rainbowAlgebra ℂ hS.isRelRainbow).one_mem⟩ : Matrix X X ℂ) =
        ∑ d ∈ D, relAdjMatrix ℂ (ψ d).val := by
      rw [hsum1, map_sum]; push_cast
      refine Finset.sum_congr rfl fun d _ ↦ relLinearExt_relAdjMatrix ℂ hS.isRelRainbow ψ d
    rw [hone] at hmap
    obtain ⟨⟨x, y⟩, hxy⟩ := hS.isRelRainbow.nonempty (ψ t).property
    have h1 := congr_fun (congr_fun hmap x) y
    have ht_mem : t ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
    rw [Matrix.sum_apply, Finset.sum_eq_single_of_mem t ht_mem fun d _ hne ↦
      relAdjMatrix_apply_of_notMem fun hm ↦
        hne (ψ.injective (Subtype.ext (hS.isRelRainbow.eq_of_mem (ψ d).property
            (ψ t).property hm hxy))),
      relAdjMatrix_apply_of_mem hxy] at h1
    have hxy_eq : x = y := by
      by_contra hne; rw [Matrix.one_apply_ne hne] at h1; exact zero_ne_one h1
    rcases hS.isRelRainbow.diag_subset_or_disjoint (ψ t).property with hsub | hdisj
    · exact hsub
    · exfalso; exact Set.disjoint_left.mp hdisj hxy (mem_fullDiagRel_iff.mpr hxy_eq)
  exact ⟨fun h ↦ by simpa using hfwd φ⁻¹ ((algJAutGroup hS).inv_mem hφ) (φ s) h,
    hfwd φ hφ s⟩

private lemma eq_relTranspose_iff_exists_diag_jordanInter [Finite X] {S : Set (Set (X × X))}
    (hS : IsRelJordanConfig S) (s r : S) :
    s = relTransposePerm hS.isRelRainbow r ↔
      ∃ d : S, d.val ⊆ fullDiagRel X ∧ 0 < jordanIntersectionNumber s.val r.val d.val := by
  constructor
  · rintro rfl
    obtain ⟨⟨x, y⟩, hxy⟩ := hS.isRelRainbow.nonempty (relTransposePerm hS.isRelRainbow r).property
    let d : S := ⟨relAt S x x, hS.isRelRainbow.relAt_mem x x⟩
    have hd : d.val ⊆ fullDiagRel X :=
      (hS.isRelRainbow.diag_subset_or_disjoint d.property).resolve_right fun hdisj ↦
        Set.disjoint_left.mp hdisj (hS.isRelRainbow.mem_relAt x x) (mem_fullDiagRel_iff.mpr rfl)
    refine ⟨d, hd, ?_⟩
    rw [← hS.jordanInterCount_eq (relTransposePerm hS.isRelRainbow r).property r.property d.property
      (hS.isRelRainbow.mem_relAt x x), jordanInterCount_def]
    have hne_inter : (relNbhd (relTransposePerm hS.isRelRainbow r).val x ∩
        relNbhd (relTranspose r.val) x).Nonempty := ⟨y, hxy, hxy⟩
    exact Nat.add_pos_left hne_inter.ncard_pos _
  · rintro ⟨d, hd, hpos⟩
    obtain ⟨⟨x, y⟩, hxy⟩ := hS.isRelRainbow.nonempty d.property
    obtain rfl : x = y := mem_fullDiagRel_iff.mp (hd hxy)
    rw [← hS.jordanInterCount_eq s.property r.property d.property hxy, jordanInterCount_def] at hpos
    have h1 : (relNbhd s.val x ∩ relNbhd (relTranspose r.val) x).Nonempty ∨
        (relNbhd r.val x ∩ relNbhd (relTranspose s.val) x).Nonempty := by
      by_contra hnot; push Not at hnot
      rw [hnot.1, hnot.2, Set.ncard_empty] at hpos; omega
    rcases h1 with ⟨z, hzs, hzr⟩ | ⟨z, hzr, hzs⟩
    · exact Subtype.ext (hS.isRelRainbow.eq_of_mem s.property
        (relTransposePerm hS.isRelRainbow r).property
        hzs hzr)
    · have hr : r = relTransposePerm hS.isRelRainbow s :=
        Subtype.ext (hS.isRelRainbow.eq_of_mem r.property
            (relTransposePerm hS.isRelRainbow s).property
          hzr hzs)
      rw [hr]; ext p; simp

/-- The transposition permutation $\tau$ lies in the center of
$\mathsf{JAut}(\mathfrak{S})$. -/
theorem relTransposePerm_mem_center_algJAutGroup [Finite X] {S : Set (Set (X × X))}
    (hS : IsRelJordanConfig S) :
    (⟨relTransposePerm hS.isRelRainbow, relTransposePerm_mem_algJAutGroup hS⟩ :
      algJAutGroup hS) ∈ Subgroup.center (algJAutGroup hS) := by
  rw [Subgroup.mem_center_iff]
  rintro ⟨φ, hφ⟩
  have h1 : (fun s ↦ relTransposePerm hS.isRelRainbow (φ s)) =
      fun s ↦ φ (relTransposePerm hS.isRelRainbow s) := by
    have hiff : ∀ u v : S,
        u = relTransposePerm hS.isRelRainbow v ↔
          φ u = relTransposePerm hS.isRelRainbow (φ v) := fun u v ↦ by
      rw [eq_relTranspose_iff_exists_diag_jordanInter hS u v,
        eq_relTranspose_iff_exists_diag_jordanInter hS (φ u) (φ v)]
      constructor
      · rintro ⟨d, hd, hpos⟩
        refine ⟨φ d, (diag_mem_iff_map_diag_of_algJAutGroup hS hφ d).mpr hd, ?_⟩
        rwa [hφ u v d]
      · rintro ⟨d', hd', hpos⟩
        refine ⟨φ⁻¹ d', (diag_mem_iff_map_diag_of_algJAutGroup hS hφ (φ⁻¹ d')).mp (by simpa), ?_⟩
        rw [← hφ u v (φ⁻¹ d'), show φ (φ⁻¹ d') = d' from φ.apply_symm_apply d']
        exact hpos
    funext s
    exact ((hiff (relTransposePerm hS.isRelRainbow s) s).mp rfl).symm
  refine Subtype.ext (Equiv.Perm.ext fun s ↦ ?_)
  exact (congrFun h1 s).symm

lemma algJAutGroup_map_relTranspose [Finite X] {S : Set (Set (X × X))} (hS : IsRelJordanConfig S)
    {φ : Equiv.Perm S} (hφ : φ ∈ algJAutGroup hS) (s : S) :
    (φ (relTransposePerm hS.isRelRainbow s)).val = relTranspose (φ s).val := by
  have hc := Subgroup.mem_center_iff.mp (relTransposePerm_mem_center_algJAutGroup hS) ⟨φ, hφ⟩
  exact congrArg (fun g : algJAutGroup hS ↦ (g.val s).val) hc

/-- Orbit-union relation $\Phi(s) = \bigcup_{\varphi \in \Phi} \varphi(s)$ of a basic relation
$s \in S$ under a subgroup $\Phi \le \mathsf{JAut}(\mathfrak{S})$. -/
@[expose] def algFusionRel {S : Set (Set (X × X))} {hS : IsRelJordanConfig S}
    (Φ : Subgroup (algJAutGroup hS)) (s : S) : Set (X × X) :=
  ⋃ φ : Φ, (φ.val.val s).val

/-- Algebraic fusion ${}^\Phi\mathfrak{S} = \{\Phi(s) \mid s \in S\}$ of a Jordan configuration
along $\Phi \le \mathsf{JAut}(\mathfrak{S})$. -/
@[expose] def algFusion {S : Set (Set (X × X))} {hS : IsRelJordanConfig S}
    (Φ : Subgroup (algJAutGroup hS)) : Set (Set (X × X)) :=
  Set.range (algFusionRel Φ)

lemma mem_algFusionRel_iff {S : Set (Set (X × X))} {hS : IsRelJordanConfig S}
    (Φ : Subgroup (algJAutGroup hS)) {s : S} {p : X × X} :
    p ∈ algFusionRel Φ s ↔ ∃ φ ∈ Φ, p ∈ (φ.val s).val := by
  simp [algFusionRel]

lemma algFusionRel_eq_iff {S : Set (Set (X × X))} {hS : IsRelJordanConfig S}
    (Φ : Subgroup (algJAutGroup hS)) {s₁ s₂ : S} :
    algFusionRel Φ s₁ = algFusionRel Φ s₂ ↔ ∃ φ ∈ Φ, φ.val s₁ = s₂ := by
  constructor
  · intro heq
    obtain ⟨p, hp⟩ := hS.isRelRainbow.nonempty s₁.property
    have hm : p ∈ algFusionRel Φ s₂ := by
      rw [← heq]; exact (mem_algFusionRel_iff Φ).mpr ⟨1, Φ.one_mem, hp⟩
    obtain ⟨φ, hφ, hpφ⟩ := (mem_algFusionRel_iff Φ).mp hm
    refine ⟨φ⁻¹, Φ.inv_mem hφ, ?_⟩
    have hsq : s₁ = φ.val s₂ :=
        Subtype.ext (hS.isRelRainbow.eq_of_mem s₁.property (φ.val s₂).property hp hpφ)
    rw [hsq]; simp
  · rintro ⟨φ, hφ, rfl⟩
    ext p; simp only [mem_algFusionRel_iff]
    exact ⟨fun ⟨ψ, hψ, hp⟩ ↦ ⟨ψ * φ⁻¹, Φ.mul_mem hψ (Φ.inv_mem hφ), by simpa using hp⟩,
      fun ⟨ψ, hψ, hp⟩ ↦ ⟨ψ * φ, Φ.mul_mem hψ hφ, by simpa using hp⟩⟩

lemma relTranspose_algFusionRel [Finite X] {S : Set (Set (X × X))} {hS : IsRelJordanConfig S}
    (Φ : Subgroup (algJAutGroup hS)) (s : S) :
    relTranspose (algFusionRel Φ s) = algFusionRel Φ (relTransposePerm hS.isRelRainbow s) := by
  ext ⟨x, y⟩
  simp only [mem_relTranspose_iff, mem_algFusionRel_iff]
  refine exists_congr fun φ ↦ and_congr_right fun _ ↦ ?_
  rw [algJAutGroup_map_relTranspose hS φ.property s]; rfl

/-- Every orbit relation $\Phi(s)$ of $\Phi \le \mathsf{JAut}(\mathfrak{S})$
is either symmetric ($\Phi(s)^{\mathsf{T}} = \Phi(s)$) or antisymmetric
($\Phi(s)^{\mathsf{T}} \cap \Phi(s) = \emptyset$). -/
theorem algFusionRel_symm_or_disjoint [Finite X] {S : Set (Set (X × X))}
    {hS : IsRelJordanConfig S} (Φ : Subgroup (algJAutGroup hS)) (s : S) :
    relTranspose (algFusionRel Φ s) = algFusionRel Φ s ∨
      Disjoint (relTranspose (algFusionRel Φ s)) (algFusionRel Φ s) := by
  by_cases h : ∃ φ ∈ Φ, φ.val s = relTransposePerm hS.isRelRainbow s
  · left; rw [relTranspose_algFusionRel]
    exact ((algFusionRel_eq_iff Φ).mpr h).symm
  · right; rw [Set.disjoint_left]; intro p hpt hp
    rw [relTranspose_algFusionRel, mem_algFusionRel_iff] at hpt
    rw [mem_algFusionRel_iff] at hp
    obtain ⟨φ₁, hφ₁, hp₁⟩ := hpt; obtain ⟨φ₂, hφ₂, hp₂⟩ := hp
    have heq : φ₁.val (relTransposePerm hS.isRelRainbow s) = φ₂.val s :=
      Subtype.ext (hS.isRelRainbow.eq_of_mem (φ₁.val _).property (φ₂.val _).property hp₁ hp₂)
    refine h ⟨φ₁⁻¹ * φ₂, Φ.mul_mem (Φ.inv_mem hφ₁) hφ₂, ?_⟩
    have hinj := congrArg (fun x : S ↦ (φ₁⁻¹).val x) heq.symm
    change ((φ₁⁻¹ * φ₂).val s) = ((φ₁⁻¹ * φ₁).val (relTransposePerm hS.isRelRainbow s)) at hinj
    rwa [inv_mul_cancel] at hinj

/-- Any algebraic fusion ${}^\Phi S$ of a relational Jordan configuration is a rainbow. -/
theorem isRelRainbow_algFusion [Finite X] {S : Set (Set (X × X))} {hS : IsRelJordanConfig S}
    (Φ : Subgroup (algJAutGroup hS)) : IsRelRainbow (algFusion Φ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨s, rfl⟩
    obtain ⟨p, hp⟩ := hS.isRelRainbow.nonempty s.property
    exact ⟨p, (mem_algFusionRel_iff Φ).mpr ⟨1, Φ.one_mem, hp⟩⟩
  · intro x y
    let s₀ : S := ⟨relAt S x y, hS.isRelRainbow.relAt_mem x y⟩
    refine ⟨algFusionRel Φ s₀,
      ⟨⟨s₀, rfl⟩, (mem_algFusionRel_iff Φ).mpr ⟨1, Φ.one_mem, hS.isRelRainbow.mem_relAt x y⟩⟩,
      ?_⟩
    rintro _ ⟨⟨r, rfl⟩, hr⟩
    obtain ⟨φ, hφ, hmem⟩ := (mem_algFusionRel_iff Φ).mp hr
    have hrs : φ.val r = s₀ := Subtype.ext (hS.isRelRainbow.relAt_unique (φ.val r).property hmem)
    exact (algFusionRel_eq_iff Φ).mpr ⟨φ, hφ, hrs⟩
  · refine ⟨Set.range fun d : {d : S // d.val ⊆ fullDiagRel X} ↦ algFusionRel Φ d.val,
      fun _ ⟨d, hd⟩ ↦ ⟨d.val, hd⟩, Set.Subset.antisymm ?_ ?_⟩
    · rintro ⟨x, y⟩ hxy
      obtain ⟨_, ⟨d, rfl⟩, hmem⟩ := Set.mem_sUnion.mp hxy
      obtain ⟨φ, _, hp⟩ := (mem_algFusionRel_iff Φ).mp hmem
      exact ((diag_mem_iff_map_diag_of_algJAutGroup hS φ.property d.val).mpr d.property) hp
    · rintro ⟨x, y⟩ hxy
      obtain rfl : x = y := mem_fullDiagRel_iff.mp hxy
      let d₀ : S := ⟨relAt S x x, hS.isRelRainbow.relAt_mem x x⟩
      have hd₀ : d₀.val ⊆ fullDiagRel X :=
        (hS.isRelRainbow.diag_subset_or_disjoint d₀.property).resolve_right fun hdisj ↦
          Set.disjoint_left.mp hdisj (hS.isRelRainbow.mem_relAt x x) (mem_fullDiagRel_iff.mpr rfl)
      exact Set.mem_sUnion.mpr ⟨algFusionRel Φ d₀, ⟨⟨d₀, hd₀⟩, rfl⟩,
        (mem_algFusionRel_iff Φ).mpr ⟨1, Φ.one_mem, hS.isRelRainbow.mem_relAt x x⟩⟩
  · rintro _ ⟨s, rfl⟩
    rw [relTranspose_algFusionRel]
    exact ⟨relTransposePerm hS.isRelRainbow s, rfl⟩

lemma isFusion_algFusion [Finite X] {S : Set (Set (X × X))} {hS : IsRelJordanConfig S}
    (Φ : Subgroup (algJAutGroup hS)) : IsFusion (algFusion Φ) S := by
  rw [isFusion_iff_forall_subset (isRelRainbow_algFusion Φ) hS.isRelRainbow]
  intro r hr
  refine ⟨algFusionRel Φ ⟨r, hr⟩, ⟨⟨r, hr⟩, rfl⟩, ?_⟩
  intro p hp; exact (mem_algFusionRel_iff Φ).mpr ⟨1, Φ.one_mem, hp⟩

/-- Fixed-point characterization of the rainbow algebra of an algebraic fusion. -/
theorem mem_rainbowAlgebra_algFusion_iff [Fintype X] [DecidableEq X] {S : Set (Set (X × X))}
    {hS : IsRelJordanConfig S} (Φ : Subgroup (algJAutGroup hS)) (M : Matrix X X ℂ) :
    M ∈ rainbowAlgebra ℂ (isRelRainbow_algFusion Φ) ↔
      ∃ hM : M ∈ rainbowAlgebra ℂ hS.isRelRainbow,
        ∀ φ ∈ Φ, (relLinearExt ℂ hS.isRelRainbow φ.val ⟨M, hM⟩ : Matrix X X ℂ) = M := by
  classical
  let _ : Fintype S := hS.isRelRainbow.finite.fintype
  have hrel_sum : ∀ s : S, relAdjMatrix ℂ (algFusionRel Φ s) =
      ∑ r ∈ Finset.univ.filter (fun r : S ↦ algFusionRel Φ r = algFusionRel Φ s),
        relAdjMatrix ℂ r.val := fun s ↦ by
    ext x y; rw [Matrix.sum_apply]
    let r₀ : S := ⟨relAt S x y, hS.isRelRainbow.relAt_mem x y⟩
    have hr₀ : (x, y) ∈ r₀.val := hS.isRelRainbow.mem_relAt x y
    by_cases hxy : (x, y) ∈ algFusionRel Φ s
    · rw [relAdjMatrix_apply_of_mem hxy]
      obtain ⟨φ, hφ, hmem⟩ := (mem_algFusionRel_iff Φ).mp hxy
      have hr₀_eq : algFusionRel Φ r₀ = algFusionRel Φ s :=
        ((algFusionRel_eq_iff Φ).mpr
          ⟨φ, hφ, Subtype.ext (hS.isRelRainbow.relAt_unique (φ.val s).property hmem)⟩).symm
      have hr₀_mem : r₀ ∈ Finset.univ.filter (fun r : S ↦ algFusionRel Φ r = algFusionRel Φ s) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀_eq⟩
      symm
      rw [Finset.sum_eq_single_of_mem r₀ hr₀_mem fun r _ hne ↦
        relAdjMatrix_apply_of_notMem fun hm ↦
          hne (Subtype.ext (hS.isRelRainbow.relAt_unique r.property hm))]
      exact relAdjMatrix_apply_of_mem hr₀
    · rw [relAdjMatrix_apply_of_notMem hxy]; symm
      refine Finset.sum_eq_zero fun r hr ↦ relAdjMatrix_apply_of_notMem fun hm ↦ hxy ?_
      rw [← (Finset.mem_filter.mp hr).2]
      exact (mem_algFusionRel_iff Φ).mpr ⟨1, Φ.one_mem, hm⟩
  have hle : rainbowAlgebra ℂ (isRelRainbow_algFusion Φ) ≤ rainbowAlgebra ℂ hS.isRelRainbow :=
    (rainbowAlgebra_le_iff_isFusion ℂ (isRelRainbow_algFusion Φ) hS.isRelRainbow).mpr
      (isFusion_algFusion Φ)
  constructor
  · intro hM
    refine ⟨hle hM, fun φ hφ ↦ ?_⟩
    rw [mem_rainbowAlgebra_iff] at hM
    have hle' : ∀ {N : Matrix X X ℂ}, N ∈ Submodule.span ℂ (relAdjMatrix ℂ '' algFusion Φ) →
        N ∈ (rainbowAlgebra ℂ hS.isRelRainbow).toSubmodule := fun hN ↦
      hle ((mem_rainbowAlgebra_iff ℂ (isRelRainbow_algFusion Φ)).mpr hN)
    refine Submodule.span_induction (p := fun N hN ↦
      (relLinearExt ℂ hS.isRelRainbow φ.val ⟨N, hle' hN⟩ : Matrix X X ℂ) = N) ?_ ?_ ?_ ?_ hM
    · rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
      have hN : relAdjMatrix ℂ (algFusionRel Φ s) ∈
          Submodule.span ℂ (relAdjMatrix ℂ '' algFusion Φ) :=
        Submodule.subset_span ⟨_, ⟨s, rfl⟩, rfl⟩
      have hwrap : (⟨relAdjMatrix ℂ (algFusionRel Φ s), hle' hN⟩ :
            (rainbowAlgebra ℂ hS.isRelRainbow).toSubmodule) =
          ∑ r ∈ Finset.univ.filter (fun r : S ↦ algFusionRel Φ r = algFusionRel Φ s),
            ⟨relAdjMatrix ℂ r.val, relAdjMatrix_mem_rainbowAlgebra ℂ hS.isRelRainbow r.property⟩ :=
        Subtype.ext ((hrel_sum s).trans (by push_cast; rfl))
      rw [hwrap, map_sum]; push_cast
      simp_rw [relLinearExt_relAdjMatrix]
      rw [hrel_sum s]
      refine Finset.sum_bij (fun r _ ↦ φ.val r) ?_ ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_filter] at hr ⊢
        exact ⟨Finset.mem_univ _, ((algFusionRel_eq_iff Φ).mpr ⟨φ, hφ, rfl⟩).symm.trans hr.2⟩
      · intro r₁ _ r₂ _ h; exact φ.val.injective h
      · intro r hr
        refine ⟨φ.val⁻¹ r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
        rw [Finset.mem_filter] at hr
        exact ((algFusionRel_eq_iff Φ).mpr ⟨φ⁻¹, Φ.inv_mem hφ, rfl⟩).symm.trans hr.2
      · intro r _; rfl
    · have h0 : (⟨0, hle' (Submodule.zero_mem _)⟩ :
          (rainbowAlgebra ℂ hS.isRelRainbow).toSubmodule) = 0 := rfl
      rw [h0, map_zero]; rfl
    · intro A B hA hB ihA ihB
      have hwrap : (⟨A + B, hle' (Submodule.add_mem _ hA hB)⟩ :
            (rainbowAlgebra ℂ hS.isRelRainbow).toSubmodule) =
          ⟨A, hle' hA⟩ + ⟨B, hle' hB⟩ := rfl
      rw [hwrap, map_add]; exact congrArg₂ (· + ·) ihA ihB
    · intro c A hA ihA
      have hwrap : (⟨c • A, hle' (Submodule.smul_mem _ c hA)⟩ :
            (rainbowAlgebra ℂ hS.isRelRainbow).toSubmodule) =
          c • ⟨A, hle' hA⟩ := rfl
      rw [hwrap, map_smul]; exact congrArg (c • ·) ihA
  · rintro ⟨hM, hfix⟩
    let b := relBasis ℂ hS.isRelRainbow
    let c := b.repr ⟨M, hM⟩
    have hM_wrap : (⟨M, hM⟩ : (rainbowAlgebra ℂ hS.isRelRainbow).toSubmodule) =
        ∑ r : S, c r •
          ⟨relAdjMatrix ℂ r.val, relAdjMatrix_mem_rainbowAlgebra ℂ hS.isRelRainbow r.property⟩ := by
      refine (b.sum_repr ⟨M, hM⟩).symm.trans (Finset.sum_congr rfl fun r _ ↦ ?_)
      congr 1; exact Subtype.ext (relBasis_apply ℂ hS.isRelRainbow r)
    have hc : M = ∑ r : S, c r • relAdjMatrix ℂ r.val := by
      have h := congrArg Subtype.val hM_wrap; simpa using h
    have hconst : ∀ {r₁ r₂ : S}, algFusionRel Φ r₁ = algFusionRel Φ r₂ → c r₁ = c r₂ := by
      intro r₁ r₂ heq
      obtain ⟨φ, hφ, hφr⟩ := (algFusionRel_eq_iff Φ).mp heq
      have hmap : M = ∑ r : S, c r • relAdjMatrix ℂ (φ.val r).val := by
        calc M = (relLinearExt ℂ hS.isRelRainbow φ.val ⟨M, hM⟩ : Matrix X X ℂ) := (hfix φ hφ).symm
          _ = ∑ r : S, c r • relAdjMatrix ℂ (φ.val r).val := by
            rw [hM_wrap, map_sum]; push_cast
            simp_rw [map_smul]; push_cast
            simp_rw [relLinearExt_relAdjMatrix]
      rw [hc] at hmap
      obtain ⟨⟨x₀, y₀⟩, hp₀⟩ := hS.isRelRainbow.nonempty r₂.property
      have hev := congr_arg (fun Z : Matrix X X ℂ ↦ Z x₀ y₀) hmap
      rw [Matrix.sum_apply, Matrix.sum_apply,
        Finset.sum_eq_single_of_mem r₂ (Finset.mem_univ _) (fun r _ hne ↦ by
          simp [relAdjMatrix_apply_of_notMem fun hm ↦
            hne (Subtype.ext (hS.isRelRainbow.eq_of_mem r.property r₂.property hm hp₀))]),
        Finset.sum_eq_single_of_mem r₁ (Finset.mem_univ _) (fun r _ hne ↦ by
          simp [relAdjMatrix_apply_of_notMem fun hm ↦
            hne (φ.val.injective (hφr.symm ▸
              Subtype.ext (hS.isRelRainbow.eq_of_mem
                  (φ.val r).property r₂.property hm hp₀)))])] at hev
      simp only [Matrix.smul_apply, smul_eq_mul, relAdjMatrix_apply_of_mem hp₀,
        relAdjMatrix_apply_of_mem (hφr ▸ hp₀), mul_one] at hev
      exact hev.symm
    let _ : Fintype (algFusion Φ) := (isRelRainbow_algFusion Φ).finite.fintype
    let f : S → algFusion Φ := fun r ↦ ⟨algFusionRel Φ r, ⟨r, rfl⟩⟩
    have hfib : M = ∑ t : algFusion Φ,
        c t.property.choose • relAdjMatrix ℂ t.val := by
      rw [hc, ← Finset.sum_fiberwise Finset.univ f fun r : S ↦ c r • relAdjMatrix ℂ r.val]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hterm : ∀ r ∈ Finset.univ.filter (fun r : S ↦ f r = t),
          c r • relAdjMatrix ℂ r.val = c t.property.choose • relAdjMatrix ℂ r.val := fun r hr ↦ by
        have hfr : algFusionRel Φ r = algFusionRel Φ t.property.choose :=
          (congrArg Subtype.val (Finset.mem_filter.mp hr).2).trans t.property.choose_spec.symm
        rw [hconst hfr]
      rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum]
      congr 1
      rw [← t.property.choose_spec, hrel_sum t.property.choose]
      congr 1; ext r; simp [f, Subtype.ext_iff, t.property.choose_spec]
    rw [hfib]
    exact (rainbowAlgebra ℂ (isRelRainbow_algFusion Φ)).toSubmodule.sum_mem fun t _ ↦
      (rainbowAlgebra ℂ (isRelRainbow_algFusion Φ)).smul_mem _
        (relAdjMatrix_mem_rainbowAlgebra ℂ (isRelRainbow_algFusion Φ) t.property)

/-- Every algebraic fusion ${}^\Phi\mathfrak{S}$ of a relational Jordan
configuration along $\Phi \le \mathsf{JAut}(\mathfrak{S})$ is again a relational Jordan
configuration. -/
theorem isRelJordanConfig_algFusion [Finite X] {S : Set (Set (X × X))} {hS : IsRelJordanConfig S}
    (Φ : Subgroup (algJAutGroup hS)) : IsRelJordanConfig (algFusion Φ) := by
  cases nonempty_fintype X; classical
  rw [isRelJordanConfig_iff_jordanMul_mem_of_charZero ℂ (isRelRainbow_algFusion Φ)]
  intro s hs r hr
  rw [mem_rainbowAlgebra_algFusion_iff]
  obtain ⟨hsS, hfs⟩ := (mem_rainbowAlgebra_algFusion_iff Φ _).mp
    (relAdjMatrix_mem_rainbowAlgebra ℂ (isRelRainbow_algFusion Φ) hs)
  obtain ⟨hrS, hfr⟩ := (mem_rainbowAlgebra_algFusion_iff Φ _).mp
    (relAdjMatrix_mem_rainbowAlgebra ℂ (isRelRainbow_algFusion Φ) hr)
  refine ⟨jordanMul_mem_rainbowAlgebra hS hsS hrS, fun φ hφ ↦ ?_⟩
  have hmul := (relLinearExt_jordanMul_iff hS φ.val).mpr φ.property
    ⟨relAdjMatrix ℂ s, hsS⟩ ⟨relAdjMatrix ℂ r, hrS⟩
  exact hmul.trans (congrArg₂ jordanMul (hfs φ hφ) (hfr φ hφ))

/-- Every algebraic fusion of a relational Jordan scheme is again a relational Jordan scheme. -/
theorem isRelJordanScheme_algFusion [Finite X] {S : Set (Set (X × X))}
    (hS : IsRelJordanScheme S) (Φ : Subgroup (algJAutGroup hS.isRelJordanConfig)) :
    IsRelJordanScheme (algFusion Φ) := by
  refine ⟨isRelJordanConfig_algFusion Φ, ?_⟩
  rw [isHomogeneousRelRainbow_iff]
  let d₀ : S := ⟨fullDiagRel X, hS.isHomogeneous⟩
  have hd_eq : algFusionRel Φ d₀ = fullDiagRel X := by
    ext p; simp only [mem_algFusionRel_iff]; constructor
    · rintro ⟨φ, _, hp⟩
      exact ((diag_mem_iff_map_diag_of_algJAutGroup hS.isRelJordanConfig φ.property d₀).mpr
        (by simp [d₀])) hp
    · intro hp; exact ⟨1, Φ.one_mem, hp⟩
  exact hd_eq ▸ ⟨d₀, rfl⟩

end JAutAndFusion

/-! ### Section 2: Configuration Automorphisms, Total Automorphisms, and Autonomy -/

section ConfigAutAndAutonomy
universe u
variable {X : Type u}

/-- Subgroup $\mathsf{AAut}(\mathfrak{C}) \le \mathrm{Sym}(S)$ of algebraic automorphisms of a
relational coherent configuration $(X, S)$: permutations preserving all intersection numbers
$p_{u, v}^w$. -/
@[expose] def algAutGroup {S : Set (Set (X × X))} (_hC : IsRelCoherentConfig S) :
    Subgroup (Equiv.Perm S) where
  carrier := {φ : Equiv.Perm S | ∀ u v w : S,
    relIntersectionNumber (φ u).val (φ v).val (φ w).val = relIntersectionNumber u.val v.val w.val}
  mul_mem' {φ ψ} hφ hψ u v w := (hφ (ψ u) (ψ v) (ψ w)).trans (hψ u v w)
  one_mem' _ _ _ := rfl
  inv_mem' {φ} hφ u v w := by simpa using (hφ (φ⁻¹ u) (φ⁻¹ v) (φ⁻¹ w)).symm

lemma mem_algAutGroup_iff {S : Set (Set (X × X))}
    (hC : IsRelCoherentConfig S) {φ : Equiv.Perm S} :
    φ ∈ algAutGroup hC ↔ ∀ u v w : S,
      relIntersectionNumber (φ u).val (φ v).val (φ w).val =
          relIntersectionNumber u.val v.val w.val :=
  Iff.rfl

/-- Every algebraic automorphism of a coherent configuration is an algebraic Jordan automorphism. -/
theorem algAutGroup_le_algJAutGroup {S : Set (Set (X × X))}
    (hC : IsRelCoherentConfig S) : algAutGroup hC ≤ algJAutGroup hC.isRelJordanConfig := by
  intro φ hφ u v w
  rw [← hC.relIntersectionNumber_add_swap (φ u).property (φ v).property (φ w).property,
    ← hC.relIntersectionNumber_add_swap u.property v.property w.property, hφ u v w, hφ v u w]

private lemma relInterCount_relTranspose (s r : Set (X × X)) (x y : X) :
    relInterCount (relTranspose s) (relTranspose r) x y = relInterCount r s y x := by
  rw [relInterCount_def, relInterCount_def]; congr 1; ext z
  simp [mem_relNbhd_iff, mem_relTranspose_iff, and_comm]

lemma relIntersectionNumber_relTranspose {S : Set (Set (X × X))}
    (hC : IsRelCoherentConfig S) (u v w : S) :
    relIntersectionNumber (relTranspose u.val) (relTranspose v.val) (relTranspose w.val) =
      relIntersectionNumber v.val u.val w.val := by
  obtain ⟨⟨x, y⟩, hxy⟩ := hC.isRelRainbow.nonempty w.property
  have hxy_t : (y, x) ∈ relTranspose w.val := hxy
  rw [← hC.relInterCount_eq (hC.isRelRainbow.relTranspose_mem u.property)
      (hC.isRelRainbow.relTranspose_mem v.property)
          (hC.isRelRainbow.relTranspose_mem w.property) hxy_t,
    ← hC.relInterCount_eq v.property u.property w.property hxy]
  exact relInterCount_relTranspose u.val v.val y x

private lemma relTransposePerm_conj_mem_algAutGroup [Finite X] {S : Set (Set (X × X))}
    (hC : IsRelCoherentConfig S) {φ : Equiv.Perm S} (hφ : φ ∈ algAutGroup hC) :
    relTransposePerm hC.isRelRainbow * φ = φ * relTransposePerm hC.isRelRainbow := by
  have hJ : φ ∈ algJAutGroup hC.isRelJordanConfig := algAutGroup_le_algJAutGroup hC hφ
  have hcen := Subgroup.mem_center_iff.mp (relTransposePerm_mem_center_algJAutGroup
    hC.isRelJordanConfig) ⟨φ, hJ⟩
  exact (congrArg Subtype.val hcen).symm

/-- Total algebraic automorphism group $\mathsf{TAut}(\mathfrak{C}) \le \mathrm{Sym}(S)$
consisting of all algebraic automorphisms and anti-automorphisms ($\varphi \in \mathsf{AAut}$ or
$\tau \varphi \in \mathsf{AAut}$). -/
@[expose] def algTotalAutGroup [Finite X] {S : Set (Set (X × X))} (hC : IsRelCoherentConfig S) :
    Subgroup (Equiv.Perm S) where
  carrier := {φ : Equiv.Perm S | φ ∈ algAutGroup hC ∨
    relTransposePerm hC.isRelRainbow * φ ∈ algAutGroup hC}
  one_mem' := Or.inl (algAutGroup hC).one_mem
  mul_mem' {φ ψ} hφ hψ := by
    let τ := relTransposePerm hC.isRelRainbow
    have hτ2 : τ * τ = 1 := relTransposePerm_mul_self hC.isRelRainbow
    rcases hφ with hφ | hφ <;> rcases hψ with hψ | hψ
    · exact Or.inl ((algAutGroup hC).mul_mem hφ hψ)
    · right
      have hcomm := relTransposePerm_conj_mem_algAutGroup hC hφ
      rw [← mul_assoc, hcomm, mul_assoc]
      exact (algAutGroup hC).mul_mem hφ hψ
    · right; rw [← mul_assoc]
      exact (algAutGroup hC).mul_mem hφ hψ
    · left
      have hφτ : φ * τ ∈ algAutGroup hC := by
        have hJ := algAutGroup_le_algJAutGroup hC hφ
        have hcen := Subgroup.mem_center_iff.mp (relTransposePerm_mem_center_algJAutGroup
          hC.isRelJordanConfig) ⟨τ * φ, hJ⟩
        have hceq : τ * (τ * φ) = (τ * φ) * τ := (congrArg Subtype.val hcen).symm
        rw [← mul_assoc, hτ2, one_mul] at hceq
        have hft : φ * τ = τ * φ := by
          calc φ * τ = ((τ * φ) * τ) * τ := congrArg (· * τ) hceq
            _ = τ * φ := by rw [mul_assoc, hτ2, mul_one]
        rwa [hft]
      rw [show φ * ψ = (φ * τ) * (τ * ψ) by rw [mul_assoc, ← mul_assoc τ, hτ2, one_mul]]
      exact (algAutGroup hC).mul_mem hφτ hψ
  inv_mem' {φ} hφ := by
    let τ := relTransposePerm hC.isRelRainbow
    have hτ2 : τ * τ = 1 := relTransposePerm_mul_self hC.isRelRainbow
    have hτinv : τ⁻¹ = τ := by rw [inv_eq_iff_mul_eq_one, hτ2]
    rcases hφ with hφ | hφ
    · exact Or.inl ((algAutGroup hC).inv_mem hφ)
    · right
      have hinv := (algAutGroup hC).inv_mem hφ
      rw [mul_inv_rev, hτinv] at hinv
      have hcen := Subgroup.mem_center_iff.mp (relTransposePerm_mem_center_algJAutGroup
        hC.isRelJordanConfig) ⟨φ⁻¹ * τ, algAutGroup_le_algJAutGroup hC hinv⟩
      have heq : τ * (φ⁻¹ * τ) = (φ⁻¹ * τ) * τ := (congrArg Subtype.val hcen).symm
      have hcomm : τ * φ⁻¹ = φ⁻¹ * τ := by
        calc τ * φ⁻¹ = (τ * (φ⁻¹ * τ)) * τ := by rw [mul_assoc, mul_assoc, hτ2, mul_one]
          _ = ((φ⁻¹ * τ) * τ) * τ := congrArg (· * τ) heq
          _ = φ⁻¹ * τ := by rw [mul_assoc, hτ2, mul_one]
      rwa [hcomm]

@[simp, grind =] lemma mem_algTotalAutGroup_iff [Finite X] {S : Set (Set (X × X))}
    (hC : IsRelCoherentConfig S) {φ : Equiv.Perm S} :
    φ ∈ algTotalAutGroup hC ↔ φ ∈ algAutGroup hC ∨
      relTransposePerm hC.isRelRainbow * φ ∈ algAutGroup hC := Iff.rfl

lemma algAutGroup_le_algTotalAutGroup [Finite X] {S : Set (Set (X × X))}
    (hC : IsRelCoherentConfig S) : algAutGroup hC ≤ algTotalAutGroup hC := fun _ h ↦ Or.inl h

lemma relTransposePerm_mem_algTotalAutGroup [Finite X] {S : Set (Set (X × X))}
    (hC : IsRelCoherentConfig S) :
    relTransposePerm hC.isRelRainbow ∈ algTotalAutGroup hC := by
  right; rw [relTransposePerm_mul_self]; exact (algAutGroup hC).one_mem

/-- $\mathsf{TAut}(\mathfrak{C}) \le \mathsf{JAut}(\mathfrak{C})$ for every relational coherent
configuration $\mathfrak{C}$. -/
theorem algTotalAutGroup_le_algJAutGroup [Finite X] {S : Set (Set (X × X))}
    (hC : IsRelCoherentConfig S) : algTotalAutGroup hC ≤ algJAutGroup hC.isRelJordanConfig := by
  intro φ hφ
  rcases hφ with hφ | hφ
  · exact algAutGroup_le_algJAutGroup hC hφ
  · have hJ := algAutGroup_le_algJAutGroup hC hφ
    have hτ := relTransposePerm_mem_algJAutGroup hC.isRelJordanConfig
    have hprod := (algJAutGroup hC.isRelJordanConfig).mul_mem hτ hJ
    rw [← mul_assoc, relTransposePerm_mul_self, one_mul] at hprod
    exact hprod

/-- A relational coherent configuration is *commutative* if $p_{u, v}^w = p_{v, u}^w$ for all
basic relations $u, v, w \in S$. -/
@[expose] def IsRelCoherentConfig.IsCommutative {S : Set (Set (X × X))}
    (_hC : IsRelCoherentConfig S) : Prop :=
  ∀ u v w : S, relIntersectionNumber u.val v.val w.val = relIntersectionNumber v.val u.val w.val

lemma relTransposePerm_mem_algAutGroup_iff_isCommutative {S : Set (Set (X × X))}
    (hC : IsRelCoherentConfig S) :
    relTransposePerm hC.isRelRainbow ∈ algAutGroup hC ↔ hC.IsCommutative := by
  refine ⟨fun hτ u v w ↦ ?_, fun hcomm u v w ↦ ?_⟩
  · have h := hτ u v w
    rw [relTransposePerm_apply, relTransposePerm_apply, relTransposePerm_apply] at h
    rw [relIntersectionNumber_relTranspose hC u v w] at h
    exact h.symm
  · change relIntersectionNumber (relTranspose u.val) (relTranspose v.val) (relTranspose w.val) = _
    rw [relIntersectionNumber_relTranspose hC u v w, hcomm v u w]

/-- If $\mathfrak{C}$ is commutative, then $\mathsf{AAut}(\mathfrak{C}) =
\mathsf{TAut}(\mathfrak{C})$. -/
theorem algAutGroup_eq_algTotalAutGroup_of_isCommutative [Finite X] {S : Set (Set (X × X))}
    (hC : IsRelCoherentConfig S) (hcomm : hC.IsCommutative) :
    algAutGroup hC = algTotalAutGroup hC := by
  refine le_antisymm (algAutGroup_le_algTotalAutGroup hC) fun φ hφ ↦ ?_
  rcases hφ with hφ | hφ
  · exact hφ
  · have hτ := (relTransposePerm_mem_algAutGroup_iff_isCommutative hC).mpr hcomm
    have hmul := (algAutGroup hC).mul_mem hτ hφ
    rwa [← mul_assoc, relTransposePerm_mul_self, one_mul] at hmul

private noncomputable def tautParityHom [Finite X] {S : Set (Set (X × X))}
    (hC : IsRelCoherentConfig S) (hnc : ¬ hC.IsCommutative) :
    algTotalAutGroup hC →* Multiplicative (ZMod 2) where
  toFun φ := @ite _ (φ.val ∈ algAutGroup hC) (Classical.propDecidable _) 1 (Multiplicative.ofAdd 1)
  map_one' := by simp [(algAutGroup hC).one_mem]
  map_mul' φ ψ := by
    classical
    let τ := relTransposePerm hC.isRelRainbow
    have hτ_not : τ ∉ algAutGroup hC :=
      fun h ↦ hnc ((relTransposePerm_mem_algAutGroup_iff_isCommutative hC).mp h)
    have hnot_iff : ∀ g ∈ algTotalAutGroup hC, g ∈ algAutGroup hC ↔ τ * g ∉ algAutGroup hC :=
      fun g hg ↦ ⟨fun h1 h2 ↦ hτ_not (by
          simpa using (algAutGroup hC).mul_mem h2 ((algAutGroup hC).inv_mem h1)),
        fun h2 ↦ (mem_algTotalAutGroup_iff hC).mp hg |>.resolve_right h2⟩
    have not_of_tau : ∀ {g : algTotalAutGroup hC}, τ * g.val ∈ algAutGroup hC →
        g.val ∉ algAutGroup hC := fun {g} hg ↦ mt (hnot_iff g.val g.property).mp (not_not.mpr hg)
    have not_of_prod : ∀ h ∈ algTotalAutGroup hC, τ * h ∈ algAutGroup hC →
        h ∉ algAutGroup hC := fun h hm hh ↦ mt (hnot_iff h hm).mp (not_not.mpr hh)
    rcases (mem_algTotalAutGroup_iff hC).mp φ.property with hφ | hφ <;>
      rcases (mem_algTotalAutGroup_iff hC).mp ψ.property with hψ | hψ
    · simp [hφ, hψ, (algAutGroup hC).mul_mem hφ hψ]
    · have hprod : φ.val * ψ.val ∉ algAutGroup hC := not_of_prod _ ((algTotalAutGroup hC).mul_mem
          φ.property ψ.property) (by
        rw [← mul_assoc, relTransposePerm_conj_mem_algAutGroup hC hφ, mul_assoc]
        exact (algAutGroup hC).mul_mem hφ hψ)
      simp [hφ, not_of_tau hψ, hprod]
    · have hprod : φ.val * ψ.val ∉ algAutGroup hC := not_of_prod _ ((algTotalAutGroup hC).mul_mem
          φ.property ψ.property) (by rw [← mul_assoc]; exact (algAutGroup hC).mul_mem hφ hψ)
      simp [not_of_tau hφ, hψ, hprod]
    · have hprod : φ.val * ψ.val ∈ algAutGroup hC := by
        have h1 : φ.val * τ ∈ algAutGroup hC := by
          have hc := congrArg (τ * ·) (relTransposePerm_conj_mem_algAutGroup hC hφ)
          rw [← mul_assoc, ← mul_assoc, relTransposePerm_mul_self, one_mul, mul_assoc] at hc
          rwa [hc] at hφ
        rw [show φ.val * ψ.val = (φ.val * τ) * (τ * ψ.val) by
          rw [mul_assoc, ← mul_assoc τ, relTransposePerm_mul_self, one_mul]]
        exact (algAutGroup hC).mul_mem h1 hψ
      simp only [Subgroup.coe_mul, not_of_tau hφ, not_of_tau hψ, hprod, ↓reduceIte]
      exact (congrArg Multiplicative.ofAdd (by decide : (0 : ZMod 2) = 1 + 1)).trans
        (ofAdd_add (1 : ZMod 2) 1)

private lemma tautParityHom_eq_one_iff [Finite X] {S : Set (Set (X × X))}
    (hC : IsRelCoherentConfig S) (hnc : ¬ hC.IsCommutative) (φ : algTotalAutGroup hC) :
    tautParityHom hC hnc φ = 1 ↔ φ.val ∈ algAutGroup hC := by
  classical
  change @ite _ (φ.val ∈ algAutGroup hC) (Classical.propDecidable _) 1
    (Multiplicative.ofAdd (1 : ZMod 2)) = 1 ↔ _
  by_cases h : φ.val ∈ algAutGroup hC <;> simp [h]

/-- If $\mathfrak{C}$ is noncommutative, then $\mathsf{AAut}(\mathfrak{C})$ has index `2` in
$\mathsf{TAut}(\mathfrak{C})$. -/
theorem algAutGroup_index_eq_two_of_not_isCommutative [Finite X] {S : Set (Set (X × X))}
    (hC : IsRelCoherentConfig S) (hnc : ¬ hC.IsCommutative) :
    ((algAutGroup hC).subgroupOf (algTotalAutGroup hC)).index = 2 := by
  classical
  let θ := tautParityHom hC hnc
  have hker : θ.ker = (algAutGroup hC).subgroupOf (algTotalAutGroup hC) := by
    ext φ; exact tautParityHom_eq_one_iff hC hnc φ
  have hsurj : Function.Surjective θ := by
    intro y
    obtain ⟨c, rfl⟩ : ∃ c : ZMod 2, Multiplicative.ofAdd c = y := ⟨Multiplicative.toAdd y, rfl⟩
    fin_cases c
    · exact ⟨1, map_one θ⟩
    · refine ⟨⟨relTransposePerm hC.isRelRainbow, relTransposePerm_mem_algTotalAutGroup hC⟩, ?_⟩
      have hτ_not : relTransposePerm hC.isRelRainbow ∉ algAutGroup hC :=
        fun h ↦ hnc ((relTransposePerm_mem_algAutGroup_iff_isCommutative hC).mp h)
      simp only [θ, tautParityHom, MonoidHom.coe_mk, OneHom.coe_mk, hτ_not, ↓reduceIte]
      rfl
  rw [← hker, Subgroup.index_eq_card]
  have heq := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective θ hsurj).toEquiv
  rw [heq]
  exact (Nat.card_congr Multiplicative.toAdd).trans (by simp)

/-- Any subgroup $\Phi \le \mathsf{TAut}(\mathfrak{C})$ has intersection $\Phi \cap
\mathsf{AAut}(\mathfrak{C})$ of index $2$ whenever $\Phi \not\le \mathsf{AAut}(\mathfrak{C})$. -/
theorem subgroup_inter_algAutGroup_index_eq_two [Finite X] {S : Set (Set (X × X))}
    (hC : IsRelCoherentConfig S) {Φ : Subgroup (algJAutGroup hC.isRelJordanConfig)}
    (hΦ : ∀ φ ∈ Φ, φ.val ∈ algTotalAutGroup hC)
    (hnot : ∃ φ ∈ Φ, φ.val ∉ algAutGroup hC) :
    let Φ₀ : Subgroup Φ :=
      { carrier := {φ : Φ | φ.val.val ∈ algAutGroup hC}
        one_mem' := (algAutGroup hC).one_mem
        mul_mem' := fun ha hb ↦ (algAutGroup hC).mul_mem ha hb
        inv_mem' := fun ha ↦ (algAutGroup hC).inv_mem ha }
    Φ₀.index = 2 := by
  classical
  have hnc : ¬ hC.IsCommutative := fun hcomm ↦ by
    obtain ⟨φ, hφ, hna⟩ := hnot
    exact hna ((algAutGroup_eq_algTotalAutGroup_of_isCommutative hC hcomm) ▸ hΦ φ hφ)
  let ι : Φ →* algTotalAutGroup hC :=
    { toFun := fun φ ↦ ⟨φ.val.val, hΦ φ.val φ.property⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  let θ := (tautParityHom hC hnc).comp ι
  intro Φ₀
  have hker : θ.ker = Φ₀ := by
    ext ⟨φ, hφ⟩
    exact tautParityHom_eq_one_iff hC hnc (ι ⟨φ, hφ⟩)
  have hsurj : Function.Surjective θ := by
    intro y
    obtain ⟨c, rfl⟩ : ∃ c : ZMod 2, Multiplicative.ofAdd c = y := ⟨Multiplicative.toAdd y, rfl⟩
    fin_cases c
    · exact ⟨1, map_one θ⟩
    · obtain ⟨φ, hφ, hna⟩ := hnot
      refine ⟨⟨φ, hφ⟩, ?_⟩
      simp only [θ, MonoidHom.comp_apply, ι, MonoidHom.coe_mk, OneHom.coe_mk,
        tautParityHom, hna, ↓reduceIte]
      rfl
  rw [← hker, Subgroup.index_eq_card]
  have heq := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective θ hsurj).toEquiv
  rw [heq]
  exact (Nat.card_congr Multiplicative.toAdd).trans (by simp)

/-- An algebraic fusion along $\Phi \le \mathsf{AAut}(\mathfrak{C})$ is again a relational
coherent configuration. -/
theorem algFusion_isRelCoherentConfig_of_le_algAutGroup [Finite X] {S : Set (Set (X × X))}
    (hC : IsRelCoherentConfig S) (Φ : Subgroup (algJAutGroup hC.isRelJordanConfig))
    (hΦ : ∀ φ ∈ Φ, φ.val ∈ algAutGroup hC) : IsRelCoherentConfig (algFusion Φ) := by
  cases nonempty_fintype X; classical
  rw [isRelCoherentConfig_iff_mul_mem (isRelRainbow_algFusion Φ)]
  intro s hs r hr
  rw [mem_rainbowAlgebra_algFusion_iff]
  obtain ⟨hsS, hfs⟩ := (mem_rainbowAlgebra_algFusion_iff Φ _).mp
    (relAdjMatrix_mem_rainbowAlgebra ℂ (isRelRainbow_algFusion Φ) hs)
  obtain ⟨hrS, hfr⟩ := (mem_rainbowAlgebra_algFusion_iff Φ _).mp
    (relAdjMatrix_mem_rainbowAlgebra ℂ (isRelRainbow_algFusion Φ) hr)
  have hmul_mem_ra : ∀ {A B : Matrix X X ℂ},
      A ∈ (rainbowAlgebra ℂ hC.isRelRainbow).toSubmodule →
      B ∈ (rainbowAlgebra ℂ hC.isRelRainbow).toSubmodule →
      A * B ∈ (rainbowAlgebra ℂ hC.isRelRainbow).toSubmodule := fun hA hB ↦
    (hC.mem_coherentAlgebra_iff).mp (hC.coherentAlgebra.mul_mem
      ((hC.mem_coherentAlgebra_iff).mpr hA) ((hC.mem_coherentAlgebra_iff).mpr hB))
  have hmul_mem : relAdjMatrix ℂ s * relAdjMatrix ℂ r ∈ rainbowAlgebra ℂ hC.isRelRainbow :=
    hmul_mem_ra hsS hrS
  refine ⟨hmul_mem, fun φ hφ ↦ ?_⟩
  have hφ_aut := hΦ φ hφ
  have hmul_ext : ∀ M N : (rainbowAlgebra ℂ hC.isRelRainbow).toSubmodule,
      (relLinearExt ℂ hC.isRelRainbow φ.val ⟨M.val * N.val, hmul_mem_ra M.property N.property⟩ :
          Matrix X X ℂ) =
      (relLinearExt ℂ hC.isRelRainbow φ.val M : Matrix X X ℂ) *
        (relLinearExt ℂ hC.isRelRainbow φ.val N : Matrix X X ℂ) := fun M N ↦ by
    let _ : Fintype S := hC.isRelRainbow.finite.fintype
    let b := relBasis ℂ hC.isRelRainbow
    let c := b.repr M; let d := b.repr N
    have repr_sum : ∀ K : (rainbowAlgebra ℂ hC.isRelRainbow).toSubmodule,
        K = ∑ u : S, b.repr K u •
          ⟨relAdjMatrix ℂ u.val, relAdjMatrix_mem_rainbowAlgebra ℂ hC.isRelRainbow u.property⟩ :=
              fun K ↦
      (b.sum_repr K).symm.trans (Finset.sum_congr rfl fun u _ ↦
        congrArg (_ • ·) (Subtype.ext (relBasis_apply ℂ hC.isRelRainbow u)))
    have hM_eq : M = ∑ u : S, c u •
        ⟨relAdjMatrix ℂ u.val, relAdjMatrix_mem_rainbowAlgebra ℂ hC.isRelRainbow u.property⟩ :=
            repr_sum M
    have hN_eq : N = ∑ v : S, d v •
        ⟨relAdjMatrix ℂ v.val, relAdjMatrix_mem_rainbowAlgebra ℂ hC.isRelRainbow v.property⟩ :=
            repr_sum N
    have hc : (M : Matrix X X ℂ) = ∑ u : S, c u • relAdjMatrix ℂ u.val := by
      have h := congrArg Subtype.val hM_eq; simpa using h
    have hd : (N : Matrix X X ℂ) = ∑ v : S, d v • relAdjMatrix ℂ v.val := by
      have h := congrArg Subtype.val hN_eq; simpa using h
    have hgen : ∀ u v : S,
        (relLinearExt ℂ hC.isRelRainbow φ.val ⟨relAdjMatrix ℂ u.val * relAdjMatrix ℂ v.val,
          hmul_mem_ra (relAdjMatrix_mem_rainbowAlgebra ℂ hC.isRelRainbow u.property)
            (relAdjMatrix_mem_rainbowAlgebra ℂ hC.isRelRainbow v.property)⟩ : Matrix X X ℂ) =
        relAdjMatrix ℂ (φ.val u).val * relAdjMatrix ℂ (φ.val v).val := fun u v ↦ by
      have hwrap : (⟨relAdjMatrix ℂ u.val * relAdjMatrix ℂ v.val,
            hmul_mem_ra (relAdjMatrix_mem_rainbowAlgebra ℂ hC.isRelRainbow u.property)
              (relAdjMatrix_mem_rainbowAlgebra ℂ hC.isRelRainbow v.property)⟩ :
            (rainbowAlgebra ℂ hC.isRelRainbow).toSubmodule) =
          ∑ w : S, (relIntersectionNumber u.val v.val w.val : ℂ) •
            ⟨relAdjMatrix ℂ w.val, relAdjMatrix_mem_rainbowAlgebra ℂ hC.isRelRainbow w.property⟩ :=
        Subtype.ext (by simpa using hC.mul_relAdjMatrix ℂ u.property v.property)
      rw [hwrap, map_sum]; push_cast
      simp_rw [map_smul]; push_cast
      simp_rw [relLinearExt_relAdjMatrix]
      rw [hC.mul_relAdjMatrix ℂ (φ.val u).property (φ.val v).property,
        ← Equiv.sum_comp φ.val fun w : S ↦
          (relIntersectionNumber (φ.val u).val (φ.val v).val w.val : ℂ) • relAdjMatrix ℂ w.val]
      refine Finset.sum_congr rfl fun w _ ↦ ?_; rw [hφ_aut u v w]
    have hMN : M.val * N.val =
        ∑ u : S, ∑ v : S, (c u * d v) • (relAdjMatrix ℂ u.val * relAdjMatrix ℂ v.val) := by
      rw [hc, hd, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hwrap : (⟨M.val * N.val, hmul_mem_ra M.property N.property⟩ :
        (rainbowAlgebra ℂ hC.isRelRainbow).toSubmodule) =
      ∑ u : S, ∑ v : S, (c u * d v) • ⟨relAdjMatrix ℂ u.val * relAdjMatrix ℂ v.val,
        hmul_mem_ra (relAdjMatrix_mem_rainbowAlgebra ℂ hC.isRelRainbow u.property)
          (relAdjMatrix_mem_rainbowAlgebra ℂ hC.isRelRainbow v.property)⟩ :=
      Subtype.ext (by simpa using hMN)
    rw [hwrap]; simp only [map_sum, map_smul]; push_cast
    simp_rw [hgen]
    rw [hM_eq, hN_eq]; simp only [map_sum, map_smul]; push_cast
    simp_rw [relLinearExt_relAdjMatrix, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
  rw [hmul_ext ⟨relAdjMatrix ℂ s, hsS⟩ ⟨relAdjMatrix ℂ r, hrS⟩, hfs φ hφ, hfr φ hφ]

/-- **Scott's theorem for thin association schemes**: for every thin homogeneous relational
coherent configuration $\mathfrak{C} = (X, S)$, $\mathsf{JAut}(\mathfrak{C}) =
\mathsf{TAut}(\mathfrak{C})$. -/
theorem algJAutGroup_eq_algTotalAutGroup_of_isThin [Finite X] {S : Set (Set (X × X))}
    (hC : IsRelCoherentConfig S) (hhom : IsHomogeneousRelRainbow S)
    (hthin : IsThinRelRainbow S) :
    algJAutGroup hC.isRelJordanConfig = algTotalAutGroup hC := by
  refine le_antisymm ?_ (algTotalAutGroup_le_algJAutGroup hC)
  intro φ hφ
  rcases isEmpty_or_nonempty X with hemp | hne
  · left; intro u v w
    have hempty : ∀ s : Set (X × X), s = ∅ := fun s ↦ Set.eq_empty_iff_forall_notMem.mpr fun p _ ↦
      hemp.elim p.1
    rw [hempty u.val, hempty (φ u).val, hempty v.val, hempty (φ v).val, hempty w.val, hempty
        (φ w).val]
  · have hreg : IsRegularRelRainbow S := fun s hs ↦ by
      refine ⟨relIntersectionNumber s (relTranspose s) (fullDiagRel X), fun x ↦ ?_⟩
      have heq := hC.relInterCount_eq hs (hC.isRelRainbow.relTranspose_mem hs) hhom
        (mem_fullDiagRel_iff.mpr rfl : (x, x) ∈ fullDiagRel X)
      rwa [relInterCount_def, relTranspose_relTranspose, Set.inter_self] at heq
    have hperm_of : ∀ s : S, ∃! σ : Equiv.Perm X, s.val = {p : X × X | σ p.1 = p.2} := fun s ↦
      (hthin s.val s.property).existsUnique_perm_of_isRegularRel
        (hreg s.val s.property) (hC.isRelRainbow.nonempty s.property)
    choose permOf hpermOf using hperm_of
    have hcomp_mem : ∀ s r : S, relComp s.val r.val ∈ S := fun s r ↦ by
      obtain ⟨x₀⟩ := hne
      let y₀ := (permOf r) ((permOf s) x₀)
      let t : S := ⟨relAt S x₀ y₀, hC.isRelRainbow.relAt_mem x₀ y₀⟩
      have hcnt : relInterCount s.val r.val x₀ y₀ = 1 := by
        have hset : (relNbhd s.val x₀ ∩ relNbhd (relTranspose r.val) y₀) = {(permOf s) x₀} := by
          ext z; simp only [Set.mem_inter_iff, mem_relNbhd_iff, mem_relTranspose_iff,
            Set.mem_singleton_iff, (hpermOf s).1, (hpermOf r).1, Set.mem_ofPred_eq]
          exact ⟨fun ⟨hz1, _⟩ ↦ hz1.symm, fun hz ↦ ⟨hz.symm, hz ▸ rfl⟩⟩
        rw [relInterCount_def, hset, Set.ncard_singleton]
      have hp1 : relIntersectionNumber s.val r.val t.val = 1 := by
        rw [← hC.relInterCount_eq s.property r.property t.property
            (hC.isRelRainbow.mem_relAt x₀ y₀), hcnt]
      have hsub : t.val ⊆ relComp s.val r.val := fun ⟨x, y⟩ hxy ↦ by
        have hx := hC.relInterCount_eq s.property r.property t.property hxy
        rw [hp1, relInterCount_def] at hx
        obtain ⟨z, hzs, hzr⟩ := Set.nonempty_of_ncard_ne_zero (hx ▸ one_ne_zero)
        exact ⟨z, hzs, hzr⟩
      have heq_set : t.val = relComp s.val r.val :=
        Set.Subset.antisymm hsub fun ⟨x, y⟩ ⟨z, hzs, hzr⟩ ↦ by
          have hy_uniq : ∀ a b : X, (a, b) ∈ t.val → b = (permOf r) ((permOf s) a) :=
            fun a b hab ↦ by
              obtain ⟨w, hws, hwr⟩ := hsub hab
              rw [(hpermOf s).1] at hws; rw [(hpermOf r).1] at hwr
              exact hwr.symm.trans (congrArg (permOf r) hws.symm)
          have ht1 : t.val = {p : X × X | (permOf t) p.1 = p.2} := (hpermOf t).1
          have hperm_eq : permOf t = (permOf r) * (permOf s) := Equiv.ext fun a ↦ by
            have ha : (a, permOf t a) ∈ t.val := by rw [ht1]; rfl
            exact hy_uniq a (permOf t a) ha
          rw [(hpermOf s).1] at hzs; rw [(hpermOf r).1] at hzr
          rw [ht1, hperm_eq]; change (permOf r) ((permOf s) x) = y
          exact (congrArg (permOf r) hzs).trans hzr
      exact heq_set ▸ t.property
    let _ : Mul S := ⟨fun s r ↦ ⟨relComp s.val r.val, hcomp_mem s r⟩⟩
    let _ : One S := ⟨⟨fullDiagRel X, hhom⟩⟩
    let _ : Inv S := ⟨relTransposePerm hC.isRelRainbow⟩
    have hmul_eq : ∀ s r : S, (s * r).val = relComp s.val r.val := fun _ _ ↦ rfl
    have hone_eq : (1 : S).val = fullDiagRel X := rfl
    have hinv_eq : ∀ s : S, (s⁻¹).val = relTranspose s.val := fun _ ↦ rfl
    have hinv_mul : ∀ s : S, s⁻¹ * s = 1 := fun s ↦ Subtype.ext <| by
      rw [hmul_eq, hone_eq, hinv_eq, (hpermOf s).1]
      ext ⟨x, y⟩; simp only [mem_relComp_iff, mem_relTranspose_iff, Set.mem_ofPred_eq,
        mem_fullDiagRel_iff]
      exact ⟨fun ⟨z, hz1, hz2⟩ ↦ hz1.symm.trans hz2,
        fun h ↦ ⟨(permOf s).symm x, (permOf s).apply_symm_apply x,
          h ▸ (permOf s).apply_symm_apply x⟩⟩
    let _ : Group S :=
      { mul := (· * ·)
        mul_assoc := fun a b c ↦ Subtype.ext (relComp_assoc a.val b.val c.val)
        one := 1
        one_mul := fun a ↦ Subtype.ext (fullDiagRel_relComp a.val)
        mul_one := fun a ↦ Subtype.ext (relComp_fullDiagRel a.val)
        inv := (·⁻¹)
        inv_mul_cancel := hinv_mul }
    have hrel_num : ∀ u v w : S,
        relIntersectionNumber u.val v.val w.val = if w = u * v then 1 else 0 := fun u v w ↦ by
      obtain ⟨⟨x, y⟩, hxy⟩ := hC.isRelRainbow.nonempty w.property
      rw [← hC.relInterCount_eq u.property v.property w.property hxy, relInterCount_def]
      split_ifs with hw
      · subst hw
        have hy' : y = permOf v (permOf u x) := by
          obtain ⟨z, hzu, hzv⟩ := hxy
          rw [(hpermOf u).1] at hzu; rw [(hpermOf v).1] at hzv
          exact hzv.symm.trans (congrArg (permOf v) hzu.symm)
        have hset : relNbhd u.val x ∩ relNbhd (relTranspose v.val) y = {permOf u x} := by
          ext z; simp only [Set.mem_inter_iff, mem_relNbhd_iff, mem_relTranspose_iff,
            Set.mem_singleton_iff, (hpermOf u).1, (hpermOf v).1, Set.mem_ofPred_eq, hy']
          exact ⟨fun ⟨hz1, _⟩ ↦ hz1.symm, fun hz ↦ ⟨hz.symm, hz ▸ rfl⟩⟩
        rw [hset, Set.ncard_singleton]
      · have hdisj : relNbhd u.val x ∩ relNbhd (relTranspose v.val) y = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzu, hzv⟩ ↦
            hw (Subtype.ext (hC.isRelRainbow.eq_of_mem w.property
                (u * v).property hxy ⟨z, hzu, hzv⟩))
        rw [hdisj, Set.ncard_empty]
    have hj_pos : ∀ u v w : S, 0 < jordanIntersectionNumber u.val v.val w.val ↔
        w = u * v ∨ w = v * u := fun u v w ↦ by
      rw [← hC.relIntersectionNumber_add_swap u.property v.property w.property, hrel_num u v w,
          hrel_num v u w]
      by_cases h1 : w = u * v <;> by_cases h2 : w = v * u <;> simp [h1, h2]
    have hhalf : IsHalfHom (φ : S → S) := fun u v ↦ by
      have hp := hφ u v (u * v)
      have hpos : 0 < jordanIntersectionNumber u.val v.val (u * v).val :=
        (hj_pos u v (u * v)).mpr (Or.inl rfl)
      rw [← hp, hj_pos] at hpos
      exact hpos
    rcases hhalf.hom_or_antiHom with hhom_m | hanti_m
    · left; intro u v w
      rw [hrel_num, hrel_num]
      by_cases hw : w = u * v
      · subst hw; rw [hhom_m u v]; simp
      · have hφw : φ w ≠ φ u * φ v := fun h ↦ hw (φ.injective (h.trans (hhom_m u v).symm))
        simp [hw, hφw]
    · right; intro u v w
      let τφ := relTransposePerm hC.isRelRainbow * φ
      have hanti_inv : ∀ x y : S, τφ (x * y) = τφ x * τφ y := fun x y ↦ by
        change (φ (x * y))⁻¹ = (φ x)⁻¹ * (φ y)⁻¹
        rw [hanti_m x y, mul_inv_rev]
      rw [hrel_num, hrel_num]
      change (if τφ w = τφ u * τφ v then 1 else 0) = if w = u * v then 1 else 0
      by_cases hw : w = u * v
      · subst hw; rw [hanti_inv u v]; simp
      · have hφw : τφ w ≠ τφ u * τφ v := fun h ↦ hw (τφ.injective (h.trans (hanti_inv u v).symm))
        simp [hw, hφw]

/-- A relational Jordan configuration $(X, S)$ is *non-autonomous* if it is an algebraic fusion
${}^\Phi\mathfrak{C}$ of a relational coherent configuration $(X, C)$ on the same vertex set. -/
@[expose] def IsNonAutonomous (S : Set (Set (X × X))) : Prop :=
  IsRelJordanConfig S ∧ ∃ (C : Set (Set (X × X))) (hC : IsRelCoherentConfig C)
    (Φ : Subgroup (algJAutGroup hC.isRelJordanConfig)), S = algFusion Φ

/-- A relational Jordan configuration $(X, S)$ is *autonomous* if it cannot be realized as an
algebraic fusion of any coherent configuration on $X$. -/
@[expose] def IsAutonomous (S : Set (Set (X × X))) : Prop :=
  IsRelJordanConfig S ∧ ¬ IsNonAutonomous S

lemma isNonAutonomous_def (S : Set (Set (X × X))) :
    IsNonAutonomous S = (IsRelJordanConfig S ∧ ∃ (C : Set (Set (X × X)))
      (hC : IsRelCoherentConfig C) (Φ : Subgroup (algJAutGroup hC.isRelJordanConfig)),
      S = algFusion Φ) := rfl

lemma isAutonomous_def (S : Set (Set (X × X))) :
    IsAutonomous S = (IsRelJordanConfig S ∧ ¬ IsNonAutonomous S) := rfl

/-- Every relational coherent configuration is non-autonomous (via the trivial fusion $\Phi =
\perp$). -/
theorem IsRelCoherentConfig.isNonAutonomous {S : Set (Set (X × X))}
    (hC : IsRelCoherentConfig S) : IsNonAutonomous S := by
  refine ⟨hC.isRelJordanConfig, S, hC, ⊥, ?_⟩
  ext r; simp only [algFusion, Set.mem_range]
  constructor
  · intro hr; refine ⟨⟨r, hr⟩, ?_⟩
    ext p; simp [mem_algFusionRel_iff]
  · rintro ⟨s, rfl⟩
    have heq : algFusionRel (⊥ : Subgroup (algJAutGroup hC.isRelJordanConfig)) s = s.val := by
      ext p; simp [mem_algFusionRel_iff]
    exact heq ▸ s.property

private lemma isNonAutonomous_mp {A B : Type*} [Finite A] [Finite B]
    {R₁ : Set (Set (A × A))} {R₂ : Set (Set (B × B))} (ψ : RelRainbowIso R₁ R₂)
    (hNA : IsNonAutonomous R₁) : IsNonAutonomous R₂ := by
  rcases hNA with ⟨hJ₁, C, hC, Φ, hS⟩
  let C' : Set (Set (_ × _)) := (fun s ↦ Prod.map ψ.toEquiv ψ.toEquiv '' s) '' C
  let eC : RelRainbowIso C C' := ⟨ψ.toEquiv, rfl⟩
  have hC' : IsRelCoherentConfig C' := eC.isRelCoherentConfig_iff.mp hC
  let eqv : C ≃ C' :=
    ⟨fun s ↦ ⟨Prod.map ψ.toEquiv ψ.toEquiv '' s.val, ⟨s.val, s.property, rfl⟩⟩,
     fun s' ↦ ⟨Prod.map ψ.toEquiv.symm ψ.toEquiv.symm '' s'.val, by
       obtain ⟨s, hs, hss⟩ := s'.property
       have him : Prod.map ψ.toEquiv.symm ψ.toEquiv.symm '' s'.val = s := by
         rw [← hss]; ext ⟨a, b⟩; simp
       exact him ▸ hs⟩,
     fun s ↦ Subtype.ext (by ext ⟨a, b⟩; simp),
     fun s' ↦ Subtype.ext (by ext ⟨a, b⟩; simp)⟩
  have hj_pres : ∀ s r t : C, jordanIntersectionNumber (eqv s).val (eqv r).val (eqv t).val =
      jordanIntersectionNumber s.val r.val t.val := fun s r t ↦ by
    obtain ⟨⟨x₀, y₀⟩, hxy₀⟩ := hC.isRelRainbow.nonempty t.property
    have hxy' : (ψ.toEquiv x₀, ψ.toEquiv y₀) ∈ (eqv t).val := ⟨(x₀, y₀), hxy₀, rfl⟩
    rw [← hC'.isRelJordanConfig.jordanInterCount_eq (eqv s).property (eqv r).property
        (eqv t).property hxy',
      ← hC.isRelJordanConfig.jordanInterCount_eq s.property r.property t.property hxy₀]
    cases nonempty_fintype A; cases nonempty_fintype B; classical
    rw [jordanInterCount_eq_card_filter, jordanInterCount_eq_card_filter]
    have card_eq : ∀ a b : Set (_ × _),
        (Finset.univ.filter fun w ↦
          (ψ.toEquiv x₀, w) ∈ Prod.map ψ.toEquiv ψ.toEquiv '' a ∧
          (w, ψ.toEquiv y₀) ∈ Prod.map ψ.toEquiv ψ.toEquiv '' b).card =
        (Finset.univ.filter fun z ↦ (x₀, z) ∈ a ∧ (z, y₀) ∈ b).card := fun a b ↦
      Finset.card_bij (fun w _ ↦ ψ.toEquiv.symm w) (fun w hw ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, Set.mem_image, Prod.exists,
          Prod.map_apply, Prod.mk.injEq, true_and] at hw ⊢
        obtain ⟨⟨u₁, u₂, hua, hu₁, hu₂⟩, ⟨v₁, v₂, hvb, hv₁, hv₂⟩⟩ := hw
        rw [ψ.toEquiv.injective hu₁, ψ.toEquiv.eq_symm_apply.mpr hu₂] at hua
        rw [ψ.toEquiv.eq_symm_apply.mpr hv₁, ψ.toEquiv.injective hv₂] at hvb
        exact ⟨hua, hvb⟩)
        (fun _ _ _ _ h ↦ ψ.toEquiv.symm.injective h)
        (fun z hz ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
          refine ⟨ψ.toEquiv z, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨(x₀, z), hz.1, rfl⟩, ⟨(z, y₀), hz.2, rfl⟩⟩, ψ.toEquiv.symm_apply_apply z⟩)
    exact congrArg₂ (· + ·) (card_eq s.val r.val) (card_eq r.val s.val)
  let conj : algJAutGroup hC.isRelJordanConfig →* algJAutGroup hC'.isRelJordanConfig :=
    { toFun := fun φ ↦ ⟨Equiv.permCongr eqv φ.val, fun u' v' w' ↦ by
        simp only [Equiv.permCongr_apply]
        rw [hj_pres, φ.property (eqv.symm u') (eqv.symm v') (eqv.symm w'),
          ← hj_pres (eqv.symm u') (eqv.symm v') (eqv.symm w'), eqv.apply_symm_apply,
          eqv.apply_symm_apply, eqv.apply_symm_apply]⟩
      map_one' := Subtype.ext (by ext s'; simp)
      map_mul' := fun φ₁ φ₂ ↦ Subtype.ext (by ext s'; simp) }
  refine ⟨ψ.isRelJordanConfig_iff.mp hJ₁, C', hC', Φ.map conj, ?_⟩
  have him : (fun s ↦ Prod.map ψ.toEquiv ψ.toEquiv '' s) '' algFusion Φ = R₂ :=
    (congrArg ((fun s ↦ Prod.map ψ.toEquiv ψ.toEquiv '' s) '' ·) hS).symm.trans ψ.image_eq'
  rw [← him]
  have him_rel : ∀ s : C, Prod.map ψ.toEquiv ψ.toEquiv '' algFusionRel Φ s =
      algFusionRel (Φ.map conj) (eqv s) := fun s ↦ by
    ext ⟨y₁, y₂⟩
    simp only [Set.mem_image, Prod.exists, Prod.map_apply, Prod.mk.injEq,
      mem_algFusionRel_iff, Subgroup.mem_map]
    constructor
    · rintro ⟨x₁, x₂, ⟨φ, hφ, hx⟩, rfl, rfl⟩
      refine ⟨conj φ, ⟨φ, hφ, rfl⟩, ?_⟩
      rw [show (conj φ).val (eqv s) = eqv (φ.val s) from by simp [conj, Equiv.permCongr_apply]]
      exact ⟨(x₁, x₂), hx, rfl⟩
    · rintro ⟨g, ⟨φ, hφ, rfl⟩, hp⟩
      rw [show (conj φ).val (eqv s) =
          eqv (φ.val s) from by simp [conj, Equiv.permCongr_apply]] at hp
      obtain ⟨⟨x₁, x₂⟩, hx, hxy⟩ := hp
      exact ⟨x₁, x₂, ⟨φ, hφ, hx⟩, (Prod.mk.inj hxy).1, (Prod.mk.inj hxy).2⟩
  ext u'; simp only [Set.mem_image, algFusion, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩; exact ⟨eqv s, (him_rel s).symm⟩
  · rintro ⟨s', rfl⟩
    exact ⟨algFusionRel Φ (eqv.symm s'), ⟨eqv.symm s', rfl⟩,
      (him_rel (eqv.symm s')).trans (by rw [eqv.apply_symm_apply])⟩

/-- Combinatorial rainbow isomorphisms preserve `IsNonAutonomous`. -/
theorem RelRainbowIso.isNonAutonomous_iff [Finite X] {Y : Type*} [Finite Y]
    {S : Set (Set (X × X))} {S' : Set (Set (Y × Y))} (e : RelRainbowIso S S') :
    IsNonAutonomous S ↔ IsNonAutonomous S' :=
  ⟨isNonAutonomous_mp e, isNonAutonomous_mp e.symm⟩

/-- Combinatorial rainbow isomorphisms preserve `IsAutonomous`. -/
theorem RelRainbowIso.isAutonomous_iff [Finite X] {Y : Type*} [Finite Y]
    {S : Set (Set (X × X))} {S' : Set (Set (Y × Y))} (e : RelRainbowIso S S') :
    IsAutonomous S ↔ IsAutonomous S' :=
  and_congr e.isRelJordanConfig_iff e.isNonAutonomous_iff.not

end ConfigAutAndAutonomy

/-! ### Section 3: Concrete Non-Degenerate Witnesses -/

section Witnesses

/-- On any finite type `X`, `trivialRelRainbow X` is non-autonomous. -/
theorem isNonAutonomous_trivialRelRainbow (X : Type*) [Finite X] :
    IsNonAutonomous (trivialRelRainbow X) :=
  (isRelCoherentConfig_trivialRelRainbow X).isNonAutonomous

/-- The directed $3$-cycle rainbow `directedThreeCycleRainbow` on `ZMod 3` is non-autonomous. -/
theorem isNonAutonomous_directedThreeCycleRainbow :
    IsNonAutonomous directedThreeCycleRainbow :=
  isRelCoherentConfig_directedThreeCycleRainbow.isNonAutonomous

/-- Witness of Scott's theorem for thin association schemes on `directedThreeCycleRainbow`. -/
theorem scott_thin_directedThreeCycleRainbow :
    algJAutGroup isThinRelJordanScheme_directedThreeCycleRainbow.1.isRelJordanConfig =
      algTotalAutGroup isRelCoherentConfig_directedThreeCycleRainbow := by
  have h1 := algJAutGroup_eq_algTotalAutGroup_of_isThin
    isRelCoherentConfig_directedThreeCycleRainbow
    isHomogeneousRelRainbow_directedThreeCycleRainbow
    isThinRelRainbow_directedThreeCycleRainbow
  exact h1

/-- Non-commutative witness: the regular coherent configuration of `Equiv.Perm (Fin 3)` is
noncommutative, so `algAutGroup` has index `2` inside `algTotalAutGroup`. -/
theorem exists_nonCommutative_algAutGroup_index_two :
    ∃ (X : Type) (_ : Finite X) (S : Set (Set (X × X))) (hC : IsRelCoherentConfig S),
      ¬ hC.IsCommutative ∧ ((algAutGroup hC).subgroupOf (algTotalAutGroup hC)).index = 2 := by
  classical
  let G := Equiv.Perm (Fin 3)
  let R : Set (Set (G × G)) := Set.range fun g : G ↦ matrixRel (regularSchemeMatrix G g)
  have hC : IsRelCoherentConfig R :=
    isRelCoherentConfig_range_matrixRel
      (isThinAssociationScheme_regularSchemeMatrix G).1.isCoherentConfig
  let g₁ : G := Equiv.swap 0 1
  let g₂ : G := Equiv.swap 1 2
  let u : R := ⟨matrixRel (regularSchemeMatrix G g₁), ⟨g₁, rfl⟩⟩
  let v : R := ⟨matrixRel (regularSchemeMatrix G g₂), ⟨g₂, rfl⟩⟩
  let w : R := ⟨matrixRel (regularSchemeMatrix G (g₁ * g₂)), ⟨g₁ * g₂, rfl⟩⟩
  have hw : (1, g₁ * g₂) ∈ w.val := by
    simp [w, mem_matrixRel_iff, regularSchemeMatrix_apply]
  have hc1 : relInterCount u.val v.val 1 (g₁ * g₂) = 1 := by
    rw [relInterCount_eq_card_filter]
    have hfilt : (Finset.univ.filter fun z : G ↦ (1, z) ∈ u.val ∧ (z, g₁ * g₂) ∈ v.val) = {g₁} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, u, v,
        mem_matrixRel_iff, regularSchemeMatrix_apply, one_mul, ite_eq_left_iff, zero_ne_one,
        imp_false, not_not]
      exact ⟨fun ⟨hz, _⟩ ↦ hz.symm, fun hz ↦ ⟨hz.symm, hz ▸ rfl⟩⟩
    rw [hfilt, Finset.card_singleton]
  have hc2 : relInterCount v.val u.val 1 (g₁ * g₂) = 0 := by
    rw [relInterCount_eq_card_filter]
    have hne : g₂ * g₁ ≠ g₁ * g₂ := fun h ↦ by
      exact absurd (congr_arg (· (0 : Fin 3)) h) (by decide)
    have hfilt : (Finset.univ.filter fun z : G ↦ (1, z) ∈ v.val ∧ (z, g₁ * g₂) ∈ u.val) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro z _ ⟨hz1, hz2⟩
      simp only [v, u, mem_matrixRel_iff, regularSchemeMatrix_apply, one_mul, ite_eq_left_iff,
        zero_ne_one, imp_false, not_not] at hz1 hz2
      exact hne (hz1.symm ▸ hz2)
    rw [hfilt, Finset.card_empty]
  have hnc : ¬ hC.IsCommutative := fun hcomm ↦ by
    have h := hcomm u v w
    rw [← hC.relInterCount_eq u.property v.property w.property hw, ← hC.relInterCount_eq
        v.property u.property w.property hw,
      hc1, hc2] at h
    exact one_ne_zero h
  exact ⟨G, inferInstance, R, hC, hnc, algAutGroup_index_eq_two_of_not_isCommutative hC hnc⟩

end Witnesses
end AssociationScheme
