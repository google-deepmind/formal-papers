module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.GenericRigidity
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import PaperLib.Combinatorics.FrameworkGlobalRigidity.GortlerHealyThurston
import TauCeti.Analysis.Calculus.ConstantRank
import TauCeti.Combinatorics.SimpleGraph.Connectivity.CommonCycle

/-!
# Asimow--Roth Generic Rigidity, Maxwell Sparsity, 1D Global Rigidity, and General-$d$ Hendrickson

Graph-level $d$-rigidity and minimal $d$-rigidity, the Asimow--Roth equivalence for generic
bar-and-joint frameworks in $\mathbb{R}^d$, general $(d, \binom{d + 1}{2})$-sparsity and Maxwell's
necessary conditions (with a non-generic sharpness counterexample), complete 1-dimensional
characterizations of independence, rigidity, minimal rigidity, and generic global rigidity, and
Hendrickson's necessary conditions for generic global rigidity in arbitrary dimension $d \ge 1$.
-/

@[expose] public section

open scoped EuclideanGeometry InnerProductSpace Matrix Topology

/-! ### Section 1: Trivial Flex Dimension, Complete-Graph Rigidity, and Asimow--Roth Theorem -/

namespace EuclideanGeometry

section TrivialFlexDimension

private lemma starProjection_orth_eq_zero_of_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (W : Submodule ℝ E) {w : E} (hw : w ∈ W) :
    Wᗮ.starProjection w = 0 := by
  have h := Wᗮ.starProjection_inner_eq_zero w (Wᗮ.starProjection w) (Wᗮ.starProjection_apply_mem w)
  have h0 : ⟪w, Wᗮ.starProjection w⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal W _).mp (Wᗮ.starProjection_apply_mem w) w hw
  rw [inner_sub_left, h0, zero_sub, neg_eq_zero, inner_self_eq_zero] at h; exact h

private lemma inner_orth_eq_inner_proj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (W : Submodule ℝ E) (z : Wᗮ) (x : E) :
    ⟪(z : E), x⟫_ℝ = ⟪z, Wᗮ.orthogonalProjectionOnto x⟫_ℝ := by
  have h := Wᗮ.starProjection_inner_eq_zero x (z : E) z.property
  rw [inner_sub_left, sub_eq_zero] at h; rw [real_inner_comm x (z : E), h, real_inner_comm]; rfl

private lemma skew_conj {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] (f : E₁ ≃ₗᵢ[ℝ] E₂)
    (A : skewSymmetricLinearSubmodule E₁) :
    IsSkewSymmetricLinearMap (f.toLinearMap.comp (A.val.comp f.symm.toLinearMap)) := fun x y ↦ by
  change ⟪f (A.val (f.symm x)), y⟫_ℝ + ⟪x, f (A.val (f.symm y))⟫_ℝ = 0
  rw [show ⟪f (A.val (f.symm x)), y⟫_ℝ = ⟪A.val (f.symm x), f.symm y⟫_ℝ by
        simpa using f.inner_map_map (A.val (f.symm x)) (f.symm y),
      show ⟪x, f (A.val (f.symm y))⟫_ℝ = ⟪f.symm x, A.val (f.symm y)⟫_ℝ by
        simpa using f.inner_map_map (f.symm x) (A.val (f.symm y))]
  exact A.property (f.symm x) (f.symm y)

private lemma finrank_skewSymmetricLinearSubmodule_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    Module.finrank ℝ (skewSymmetricLinearSubmodule E) = (Module.finrank ℝ E).choose 2 := by
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := (stdOrthonormalBasis ℝ E).repr
  let Φ : skewSymmetricLinearSubmodule E ≃ₗ[ℝ]
      skewSymmetricLinearSubmodule (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    { toFun := fun A ↦ ⟨e.toLinearMap.comp (A.val.comp e.symm.toLinearMap), skew_conj e A⟩
      map_add' := fun _ _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ by simp
      invFun := fun B ↦ ⟨e.symm.toLinearMap.comp (B.val.comp e.toLinearMap), skew_conj e.symm B⟩
      left_inv := fun _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ by simp
      right_inv := fun _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ by simp }
  rw [Φ.finrank_eq, finrank_skewSymmetricLinearSubmodule]

private lemma finrank_infinitesimalRigidMotionSubmodule_eq_choose_general {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    Module.finrank ℝ (infinitesimalRigidMotionSubmodule E) = (Module.finrank ℝ E + 1).choose 2 := by
  rw [(infinitesimalRigidMotionLinearEquiv E).finrank_eq, Module.finrank_prod,
    finrank_skewSymmetricLinearSubmodule_eq, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- Exact dimension formula for the trivial infinitesimal flex space $T_p$ of any configuration
$p \colon V \to \mathbb{R}^d$ on a nonempty vertex set $V$:
$\dim_{\mathbb{R}} T_p + \binom{d - k}{2} = \binom{d + 1}{2}$, where
$k = \dim_{\mathbb{R}} \mathrm{dir}(\mathrm{aff}(p(V)))$. -/
theorem finrank_trivialFlexSubmodule_add_choose {V : Type*} [Nonempty V] {d : ℕ}
    (p : V → EuclideanSpace ℝ (Fin d)) :
    Module.finrank ℝ (trivialFlexSubmodule p) +
        (d - Module.finrank ℝ (affineSpan ℝ (Set.range p)).direction).choose 2 =
      (d + 1).choose 2 := by
  let E := EuclideanSpace ℝ (Fin d); let i₀ : V := Classical.arbitrary V
  let W : Submodule ℝ E := (affineSpan ℝ (Set.range p)).direction
  have hW_eq : W = Submodule.span ℝ (Set.range fun j : V ↦ p j - p i₀) :=
    direction_affineSpan_range_eq_span_sub p i₀
  let R := (restrictToConfig p).domRestrict (infinitesimalRigidMotionSubmodule E)
  have _ : Module.Finite ℝ (skewSymmetricLinearSubmodule E) :=
    Module.Finite.equiv ((Matrix.skewStrictUpperLinearEquiv (Fin d)).symm.trans
      (skewSymmetricLinearEquivSkewAdjointMatrix d).symm)
  have _ : Module.Finite ℝ (infinitesimalRigidMotionSubmodule E) :=
    Module.Finite.equiv (infinitesimalRigidMotionLinearEquiv E).symm
  let linPart (v : LinearMap.ker R) : skewSymmetricLinearSubmodule E :=
    linearPartOfInfinitesimalRigidMotion
        (mem_infinitesimalRigidMotionSubmodule_iff.mp v.val.property)
  have hvanish_W : ∀ (v : LinearMap.ker R), ∀ w ∈ W, (linPart v : E →ₗ[ℝ] E) w = 0 := by
    intro v w hw; rw [hW_eq] at hw
    refine Submodule.span_induction (fun _ ⟨j, hj⟩ ↦ ?_) (map_zero _)
      (fun _ _ _ _ ih₁ ih₂ ↦ by rw [map_add, ih₁, ih₂, add_zero])
      (fun r _ _ ih ↦ by rw [map_smul, ih, smul_zero]) hw
    have hj0 : v.val.val (p j) = 0 := congr_fun (LinearMap.mem_ker.mp v.property) j
    have hi0 : v.val.val (p i₀) = 0 := congr_fun (LinearMap.mem_ker.mp v.property) i₀
    rw [← hj, map_sub, linearPartOfInfinitesimalRigidMotion_apply,
      linearPartOfInfinitesimalRigidMotion_apply, hj0, hi0, sub_self]
  have hmap_orth : ∀ (v : LinearMap.ker R) (z : Wᗮ), (linPart v : E →ₗ[ℝ] E) z.val ∈ Wᗮ := by
    intro v z; rw [Submodule.mem_orthogonal']; intro w hw
    have hsk := (linPart v).property z.val w; rwa [hvanish_W v w hw, inner_zero_right, add_zero]
        at hsk
  let kerEquiv : LinearMap.ker R ≃ₗ[ℝ] skewSymmetricLinearSubmodule Wᗮ :=
    { toFun := fun v ↦
        ⟨{ toFun := fun z ↦ ⟨(linPart v : E →ₗ[ℝ] E) z.val, hmap_orth v z⟩
           map_add' := fun x y ↦ Subtype.ext (map_add _ x.val y.val)
           map_smul' := fun c x ↦ Subtype.ext (map_smul _ c x.val) },
         fun x y ↦ (linPart v).property x.val y.val⟩
      map_add' := fun u v ↦ Subtype.ext <| LinearMap.ext fun z ↦ Subtype.ext <| by
        change (u.val.val z.val + v.val.val z.val) - (u.val.val 0 + v.val.val 0) =
          (u.val.val z.val - u.val.val 0) + (v.val.val z.val - v.val.val 0); abel
      map_smul' := fun c v ↦ Subtype.ext <| LinearMap.ext fun z ↦ Subtype.ext <| by
        change c • v.val.val z.val - c • v.val.val 0 =
            c • (v.val.val z.val - v.val.val 0); exact (smul_sub c _ _).symm
      invFun := fun B ↦
        let A : E →ₗ[ℝ] E := Wᗮ.subtype.comp (B.val.comp Wᗮ.orthogonalProjectionOnto.toLinearMap)
        have hAskew : IsSkewSymmetricLinearMap A := fun x y ↦ by
          change ⟪(B.val (Wᗮ.orthogonalProjectionOnto x) : E), y⟫_ℝ +
            ⟪x, (B.val (Wᗮ.orthogonalProjectionOnto y) : E)⟫_ℝ = 0
          rw [inner_orth_eq_inner_proj W _ y, real_inner_comm (B.val _ : E) x,
            inner_orth_eq_inner_proj W _ x,
            real_inner_comm (Wᗮ.orthogonalProjectionOnto x) (B.val _)]
          exact B.property _ _
        ⟨⟨fun x ↦ A x + (-A (p i₀)),
            isInfinitesimalRigidMotion_of_skewSymmetric_add_const hAskew (-A (p i₀))⟩, by
          rw [LinearMap.mem_ker]; funext j; change A (p j) + (-A (p i₀)) = 0
          have h0 : Wᗮ.orthogonalProjectionOnto (p j - p i₀) = 0 := Subtype.ext
            (starProjection_orth_eq_zero_of_mem W (hW_eq ▸ Submodule.subset_span ⟨j, rfl⟩))
          rw [← sub_eq_add_neg, ← map_sub]; simp [A, h0]⟩
      left_inv := fun v ↦ Subtype.ext <| Subtype.ext <| funext fun x ↦ by
        have hv0 : v.val.val (p i₀) = 0 := congr_fun (LinearMap.mem_ker.mp v.property) i₀
        have hvx : v.val.val x = (linPart v : E →ₗ[ℝ] E) (x - p i₀) := by
          rw [map_sub, linearPartOfInfinitesimalRigidMotion_apply,
            linearPartOfInfinitesimalRigidMotion_apply, hv0]; abel
        have hdec : x - p i₀ = W.starProjection (x - p i₀) + Wᗮ.starProjection (x - p i₀) := by simp
        change (linPart v : E →ₗ[ℝ] E) (Wᗮ.orthogonalProjectionOnto x).val +
          -((linPart v : E →ₗ[ℝ] E) (Wᗮ.orthogonalProjectionOnto (p i₀)).val) = v.val.val x
        rw [← sub_eq_add_neg, ← map_sub, ← Submodule.coe_sub, ← map_sub, hvx]
        conv_rhs => rw [hdec, map_add, hvanish_W v _ (W.starProjection_apply_mem _), zero_add]
        rfl
      right_inv := fun B ↦ Subtype.ext <| LinearMap.ext fun z ↦ Subtype.ext <| by
        have hz : Wᗮ.orthogonalProjectionOnto (z : E) = z :=
          Subtype.ext (Wᗮ.starProjection_eq_self_iff.mpr z.property)
        change (B.val (Wᗮ.orthogonalProjectionOnto z.val)).val + -(B.val _).val -
          ((B.val (Wᗮ.orthogonalProjectionOnto 0)).val + -(B.val _).val) = (B.val z).val
        simp [hz] }
  have hrn := LinearMap.finrank_range_add_finrank_ker R
  rw [LinearMap.range_domRestrict, ← trivialFlexSubmodule_def,
    finrank_infinitesimalRigidMotionSubmodule_eq_choose, kerEquiv.finrank_eq,
    finrank_skewSymmetricLinearSubmodule_eq] at hrn
  have horth := W.finrank_add_finrank_orthogonal; rw [finrank_euclideanSpace_fin] at horth
  rwa [show Module.finrank ℝ Wᗮ = d - Module.finrank ℝ W by omega] at hrn

/-- For any generic configuration $p \colon V \to \mathbb{R}^d$ on $|V| \ge d$ vertices, the space
$T_p$ of trivial infinitesimal flexes has dimension $\binom{d + 1}{2}$. -/
theorem finrank_trivialFlexSubmodule_of_isGenericConfig {V : Type*} [Fintype V] {d : ℕ}
    (hV : d ≤ Fintype.card V) {p : V → EuclideanSpace ℝ (Fin d)} (hp : IsGenericConfig p) :
    Module.finrank ℝ (trivialFlexSubmodule p) = (d + 1).choose 2 := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have _ : Subsingleton (V → EuclideanSpace ℝ (Fin 0)) := inferInstance
    simpa using Submodule.finrank_eq_zero.mpr (Subsingleton.elim (trivialFlexSubmodule p) ⊥)
  · have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨T, -, hTcard⟩ := Finset.exists_subset_card_eq hV
    obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    have hli : LinearIndependent ℝ (fun x : {t : T // t ≠ ⟨t₀, ht₀⟩} ↦ p x.val.val - p t₀) :=
      (affineIndependent_iff_linearIndependent_vsub ℝ (fun t : T ↦ p t.val) ⟨t₀, ht₀⟩).mp
        (hp.inGeneralPosition T (by omega))
    have hle_dir : Submodule.span ℝ (Set.range fun x : {t : T // t ≠ ⟨t₀, ht₀⟩} ↦ p x.val.val -
        p t₀) ≤
        (affineSpan ℝ (Set.range p)).direction := by
      rw [direction_affineSpan_range_eq_span_sub p t₀]
      exact Submodule.span_mono fun _ ⟨x, hx⟩ ↦ ⟨x.val.val, hx⟩
    have hcard_sub : Fintype.card {t : T // t ≠ ⟨t₀, ht₀⟩} = d - 1 := by
      have h1 : Fintype.card {t : T // t = ⟨t₀, ht₀⟩} = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨⟨⟨t₀, ht₀⟩, rfl⟩, fun x ↦ Subtype.ext x.property⟩
      have h2 := Fintype.card_subtype_compl (fun t : T ↦ t = ⟨t₀, ht₀⟩)
      rwa [h1, Fintype.card_coe, hTcard] at h2
    have hdim_ge : d - 1 ≤ Module.finrank ℝ (affineSpan ℝ (Set.range p)).direction :=
      hcard_sub ▸ (finrank_span_eq_card hli).symm ▸ Submodule.finrank_mono hle_dir
    have hform := finrank_trivialFlexSubmodule_add_choose p
    have hch0 : (d - Module.finrank ℝ (affineSpan ℝ (Set.range p)).direction).choose 2 = 0 :=
      Nat.choose_eq_zero_of_lt (by omega)
    omega

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]

private lemma card_mul_add_choose_eq {n d : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d + 1) :
    n * d + (d + 1 - n).choose 2 = (d + 1).choose 2 + n.choose 2 := by
  have h1 := two_mul_choose_two (d + 1); have h2 := two_mul_choose_two (d + 1 - n)
  have h3 := two_mul_choose_two n; simp only [Nat.add_sub_cancel] at h1
  by_cases h : n = d + 1
  · subst h; simp only [Nat.sub_self, show (0 : ℕ).choose 2 = 0 by decide]; linarith
  · have hm1 : 1 ≤ d + 1 - n := by omega
    have hid : 2 * (n * d) + (d + 1 - n) * (d + 1 - n - 1) = (d + 1) * d + n * (n - 1) := by
      zify [hn, hm1, hnd]; ring
    linarith

/-- For any affinely independent configuration $p \colon V \to \mathbb{R}^d$ on a finite vertex
set $V$, the complete framework $(K_V, p)$ is infinitesimally rigid. -/
theorem isInfinitesimallyRigid_top_of_affineIndependent {V : Type*} [Finite V] {d : ℕ}
    {p : V → EuclideanSpace ℝ (Fin d)} (hp : AffineIndependent ℝ p) :
    IsInfinitesimallyRigid (⊤ : SimpleGraph V) p := by
  have _ : Fintype V := Fintype.ofFinite V; classical
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · have _ : IsEmpty V := Fintype.card_eq_zero_iff.mp h0
    rw [isInfinitesimallyRigid_iff]; exact Subsingleton.elim _ _
  · have _ : Nonempty V := Fintype.card_pos_iff.mp hpos; let i₀ : V := Classical.arbitrary V
    have hS_bot : equilibriumStressSubmodule (⊤ : SimpleGraph V) p = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro ω hω; ext i j
      have hωii : ω i i = 0 := hω.1.eq_zero_of_not_adj (SimpleGraph.irrefl _)
      by_cases hij : j = i
      · subst hij; exact hωii
      · let w : V → ℝ := fun k ↦ if k = i then ∑ l, ω i l else -ω i k
        have hwsum : ∑ k : V, w k = 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), show w i = ∑ l, ω i l by simp [w]]
          have hrest : ∑ k ∈ Finset.univ.erase i, w k = -∑ k ∈ Finset.univ.erase i, ω i k := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun k hk ↦ by simp [w, (Finset.mem_erase.mp hk).1]
          rw [hrest, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hωii, zero_add, add_neg_cancel]
        have hcomb : ∑ k : V, w k • p k = 0 := by
          have h1 := hω.2 i
          simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul] at h1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), show w i = ∑ l, ω i l by simp [w]]
          have hrest : ∑ k ∈ Finset.univ.erase i, w k • p k = -∑ k, ω i k • p k := by
            rw [← Finset.add_sum_erase _ (fun k ↦ ω i k • p k) (Finset.mem_univ i), hωii,
              zero_smul, zero_add, ← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun k hk ↦ by simp [w, (Finset.mem_erase.mp hk).1]
          rw [hrest, ← sub_eq_add_neg, h1]
        have hj0 : w j = 0 :=
          affineIndependent_iff.mp hp Finset.univ w hwsum hcomb j (Finset.mem_univ j)
        simpa only [w, hij, ↓reduceIte, neg_eq_zero, Pi.zero_apply] using hj0
    have hduality :=
      SimpleGraph.finrank_equilibriumStressSubmodule_add_finrank_range_asimowRothRigidityMap ⊤ p
    rw [hS_bot, finrank_bot, zero_add, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two] at hduality
    have hdir : Module.finrank ℝ (affineSpan ℝ (Set.range p)).direction = Fintype.card V - 1 := by
      rw [direction_affineSpan, vectorSpan_range_eq_span_range_vsub_right_ne ℝ p i₀,
        finrank_span_eq_card ((affineIndependent_iff_linearIndependent_vsub ℝ p i₀).mp hp)]
      have h1 : Fintype.card {v : V // v = i₀} = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨⟨i₀, rfl⟩, fun x ↦ Subtype.ext x.property⟩
      have h2 := Fintype.card_subtype_compl (fun v : V ↦ v = i₀); rw [h1] at h2; exact h2
    have hle_d : Module.finrank ℝ (affineSpan ℝ (Set.range p)).direction ≤ d :=
      (Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin
    have hform := finrank_trivialFlexSubmodule_add_choose p
    rw [hdir, show d - (Fintype.card V - 1) = d + 1 - Fintype.card V by omega] at hform
    have hid := card_mul_add_choose_eq hpos (by omega : Fintype.card V ≤ d + 1)
    have hrn := LinearMap.finrank_range_add_finrank_ker
      (asimowRothRigidityMap (⊤ : SimpleGraph V) p)
    simp only [Module.finrank_pi_fintype, finrank_euclideanSpace_fin, Finset.sum_const,
      Finset.card_univ, smul_eq_mul] at hrn
    exact isInfinitesimallyRigid_iff.mpr
      (Submodule.eq_of_le_of_finrank_eq (trivialFlexSubmodule_le_ker_asimowRothRigidityMap ⊤ p)
        (by omega)).symm

/-- Every generic complete framework $(K_V, p)$ in $\mathbb{R}^d$ (for arbitrary finite $|V|$ and
$d$) is infinitesimally rigid. -/
theorem IsGenericConfig.isInfinitesimallyRigid_top {V : Type*} [Finite V] {d : ℕ}
    {p : V → EuclideanSpace ℝ (Fin d)} (hp : IsGenericConfig p) :
    IsInfinitesimallyRigid (⊤ : SimpleGraph V) p := by
  have _ : Fintype V := Fintype.ofFinite V
  by_cases hV : d + 1 ≤ Fintype.card V
  · exact isInfinitesimallyRigid_top_of_affineSpan_eq_top p (hp.affineSpan_eq_top hV)
  · exact isInfinitesimallyRigid_top_of_affineIndependent
      (hp.inGeneralPosition.affineIndependent_of_card_le (by omega))

private lemma card_le_finrank_direction_add_one_of_isInfinitesimallyRigid {V : Type*} [Fintype V]
    [Nonempty V] {d : ℕ} {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin d)}
    (hrig : IsInfinitesimallyRigid G p) :
    let k := Module.finrank ℝ (affineSpan ℝ (Set.range p)).direction
    k = d ∨ Fintype.card V ≤ k + 1 := by
  let E := EuclideanSpace ℝ (Fin d); let i₀ : V := Classical.arbitrary V
  let W : Submodule ℝ E := (affineSpan ℝ (Set.range p)).direction
  have hW_eq : W = Submodule.span ℝ (Set.range fun j : V ↦ p j - p i₀) :=
    direction_affineSpan_range_eq_span_sub p i₀
  let k := Module.finrank ℝ W
  have hk_le : k ≤ d := (Submodule.finrank_le W).trans_eq finrank_euclideanSpace_fin
  let U₁ : Submodule ℝ (V → E) := Submodule.pi Set.univ fun _ ↦ Wᗮ
  let q : V → W := fun j ↦ ⟨p j - p i₀, hW_eq ▸ Submodule.subset_span ⟨j, rfl⟩⟩
  let embedW : (V → W) →ₗ[ℝ] (V → E) :=
    { toFun := fun u j ↦ (u j : E), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hembed_inj : Function.Injective embedW := fun _ _ h ↦
    funext fun j ↦ Subtype.ext (congr_fun h j)
  let U₂ : Submodule ℝ (V → E) := (trivialFlexSubmodule q).map embedW
  have hU₁_le : U₁ ≤ LinearMap.ker (asimowRothRigidityMap G p) := fun u hu ↦ by
    rw [← infinitesimalFlexSubmodule_def, mem_infinitesimalFlexSubmodule_iff]; intro i j _
    have hpij : p i - p j ∈ W := by
      rw [show p i - p j = (p i - p i₀) - (p j - p i₀) by abel]
      exact W.sub_mem (hW_eq ▸ Submodule.subset_span ⟨i, rfl⟩)
        (hW_eq ▸ Submodule.subset_span ⟨j, rfl⟩)
    exact (Submodule.mem_orthogonal W _).mp (Wᗮ.sub_mem (hu i trivial) (hu j trivial)) _ hpij
  have hU₂_le : U₂ ≤ LinearMap.ker (asimowRothRigidityMap G p) := by
    rintro _ ⟨u, ⟨v, hv, rfl⟩, rfl⟩
    rw [← infinitesimalFlexSubmodule_def, mem_infinitesimalFlexSubmodule_iff]; intro i j _
    have hqsub : (q i - q j : W).val = p i - p j := by
      change (p i - p i₀) - (p j - p i₀) = p i - p j; abel
    change ⟪p i - p j, (v (q i) : E) - (v (q j) : E)⟫_ℝ = 0
    rw [← hqsub, show (v (q i) : E) - (v (q j) : E) = (v (q i) - v (q j) : W).val from rfl,
      real_inner_comm]
    exact hv (q i) (q j)
  have hdisj : Disjoint U₁ U₂ := by
    rw [Submodule.disjoint_def]; rintro u hu₁ ⟨w, -, rfl⟩; funext i
    exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal' W _).mp (hu₁ i trivial) _
        (w i).property)
  have hq_span : affineSpan ℝ (Set.range q) = ⊤ := by
    have hdir : (affineSpan ℝ (Set.range q)).direction = ⊤ := by
      rw [direction_affineSpan_range_eq_span_sub q i₀, eq_top_iff]; intro w _
      have hmap : Submodule.map W.subtype
          (Submodule.span ℝ (Set.range fun j : V ↦ q j - q i₀)) = W := by
        rw [Submodule.map_span, ← Set.range_comp]
        refine (congrArg (Submodule.span ℝ) ?_).trans hW_eq.symm
        ext x; simp [q]
      have hwW : w.val ∈ Submodule.map W.subtype
          (Submodule.span ℝ (Set.range fun j : V ↦ q j - q i₀)) := hmap.symm ▸ w.property
      obtain ⟨w', hw', hww'⟩ := hwW; exact Subtype.ext hww' ▸ hw'
    exact AffineSubspace.ext_of_direction_eq (hdir.trans (AffineSubspace.direction_top ℝ W W).symm)
      ⟨q i₀, mem_affineSpan ℝ ⟨i₀, rfl⟩, AffineSubspace.mem_top _ _ _⟩
  have hU₁_dim : Module.finrank ℝ U₁ = (d - k) * Fintype.card V := by
    let eU₁ : U₁ ≃ₗ[ℝ] (V → Wᗮ) :=
      { toFun := fun u i ↦ ⟨u.val i, u.property i trivial⟩, map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl, invFun := fun f ↦ ⟨fun i ↦ (f i : E), fun i _ ↦ (f i).property⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have horth := W.finrank_add_finrank_orthogonal; rw [finrank_euclideanSpace_fin] at horth
    rw [eU₁.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      show Module.finrank ℝ Wᗮ = d - k by omega, mul_comm]
  have hU₂_dim : Module.finrank ℝ U₂ = (k + 1).choose 2 := by
    rw [← (Submodule.equivMapOfInjective embedW hembed_inj (trivialFlexSubmodule q)).finrank_eq,
      ← (trivialFlexLinearEquivOfAffineSpanEqTop hq_span).finrank_eq,
      finrank_infinitesimalRigidMotionSubmodule_eq_choose_general]
  have hdim_le : (d - k) * Fintype.card V + (k + 1).choose 2 ≤
      Module.finrank ℝ (trivialFlexSubmodule p) := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq U₁ U₂
    rw [hdisj.eq_bot, finrank_bot, add_zero, hU₁_dim, hU₂_dim] at hadd; rw [← hadd]
    exact Submodule.finrank_mono
      (sup_le hU₁_le hU₂_le |>.trans_eq (isInfinitesimallyRigid_iff.mp hrig))
  have htriv : Module.finrank ℝ (trivialFlexSubmodule p) + (d - k).choose 2 = (d + 1).choose 2 :=
    finrank_trivialFlexSubmodule_add_choose p
  have hch_d := two_mul_choose_two (d + 1); have hch_k := two_mul_choose_two (k + 1)
  have hch_dk := two_mul_choose_two (d - k); simp only [Nat.add_sub_cancel] at hch_d hch_k
  by_cases hkd : k = d
  · exact Or.inl hkd
  · right
    have hm : 1 ≤ d - k := by omega
    have hid : (k + 1) * k + (d - k) * (d - k - 1) + 2 * ((d - k) * (k + 1)) = (d + 1) * d := by
      zify [hk_le, hm]; ring
    exact Nat.le_of_mul_le_mul_left (show (d - k) * Fintype.card V ≤ (d - k) * (k + 1) by omega)
      (by omega)

/-- If a framework $(G, p)$ in $\mathbb{R}^d$ on $|V| \ge d$ vertices is infinitesimally rigid
(even at a non-generic configuration $p$), then
$\mathrm{rank}(R_{G, p}) + \binom{d + 1}{2} = d\,|V|$. -/
theorem finrank_range_add_choose_of_isInfinitesimallyRigid {V : Type*} [Fintype V] {d : ℕ}
    (hV : d ≤ Fintype.card V) {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin d)}
    (hrig : IsInfinitesimallyRigid G p) :
    Module.finrank ℝ (LinearMap.range (asimowRothRigidityMap G p)) + (d + 1).choose 2 =
      d * Fintype.card V := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (asimowRothRigidityMap G p)
  rw [isInfinitesimallyRigid_iff.mp hrig] at hrn
  simp only [Module.finrank_pi_fintype, finrank_euclideanSpace_fin, Finset.sum_const,
    Finset.card_univ, smul_eq_mul] at hrn
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have _ : Subsingleton (V → EuclideanSpace ℝ (Fin 0)) := inferInstance
    have h1 : Module.finrank ℝ (trivialFlexSubmodule p) = 0 :=
      Submodule.finrank_eq_zero.mpr (Subsingleton.elim _ _)
    have hch : Nat.choose 1 2 = 0 := by decide
    simp only [Nat.zero_add, Nat.zero_mul, mul_zero, hch] at hrn ⊢; omega
  · have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hcase := card_le_finrank_direction_add_one_of_isInfinitesimallyRigid hrig
    have hform := finrank_trivialFlexSubmodule_add_choose p
    have hch0 : (d - Module.finrank ℝ (affineSpan ℝ (Set.range p)).direction).choose 2 = 0 := by
      rcases hcase with h | h <;> exact Nat.choose_eq_zero_of_lt (by omega)
    rw [mul_comm (Fintype.card V) d] at hrn; omega

/-- On $|V| \le d$ vertices, only the complete graph $K_V$ can be infinitesimally rigid at any
configuration in $\mathbb{R}^d$. -/
theorem eq_top_of_isInfinitesimallyRigid_of_card_le {V : Type*} [Fintype V] {d : ℕ}
    (hV : Fintype.card V ≤ d) {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin d)}
    (hrig : IsInfinitesimallyRigid G p) : G = ⊤ := by
  classical
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · have _ : IsEmpty V := Fintype.card_eq_zero_iff.mp h0; ext u; exact (IsEmpty.false u).elim
  · have _ : Nonempty V := Fintype.card_pos_iff.mp hpos; let i₀ : V := Classical.arbitrary V
    have hk_le : Module.finrank ℝ (affineSpan ℝ (Set.range p)).direction ≤ Fintype.card V - 1 := by
      rw [show (affineSpan ℝ (Set.range p)).direction =
            Submodule.span ℝ (Set.range fun x : {v : V // v ≠ i₀} ↦ p x.val - p i₀) by
          rw [direction_affineSpan, vectorSpan_range_eq_span_range_vsub_right_ne ℝ p i₀]; rfl]
      have h1 : Fintype.card {v : V // v = i₀} = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨⟨i₀, rfl⟩, fun x ↦ Subtype.ext x.property⟩
      have h2 := Fintype.card_subtype_compl (fun v : V ↦ v = i₀); rw [h1] at h2
      exact (finrank_range_le_card _).trans_eq h2
    have hch_mono : (d + 1 - Fintype.card V).choose 2 ≤
        (d - Module.finrank ℝ (affineSpan ℝ (Set.range p)).direction).choose 2 :=
      Nat.choose_le_choose 2 (by omega)
    have hform := finrank_trivialFlexSubmodule_add_choose p
    have hrn := LinearMap.finrank_range_add_finrank_ker (asimowRothRigidityMap G p)
    rw [isInfinitesimallyRigid_iff.mp hrig] at hrn
    simp only [Module.finrank_pi_fintype, finrank_euclideanSpace_fin, Finset.sum_const,
      Finset.card_univ, smul_eq_mul] at hrn
    have hle_edge := finrank_range_asimowRothRigidityMap_le_card_edgeSet G p
    have hid := card_mul_add_choose_eq hpos (by omega : Fintype.card V ≤ d + 1)
    have hedge_ge : (Fintype.card V).choose 2 ≤ Nat.card G.edgeSet := by omega
    have hedge_eq : G.edgeFinset.card = (⊤ : SimpleGraph V).edgeFinset.card := by
      have htop_card := SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := V)
      have hG_le := Finset.card_le_card (SimpleGraph.edgeFinset_mono (le_top : G ≤ ⊤))
      rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet] at hedge_ge; omega
    have hfin_eq := Finset.eq_of_subset_of_card_le (SimpleGraph.edgeFinset_mono le_top) hedge_eq.ge
    ext u v; simpa [SimpleGraph.mem_edgeFinset] using Finset.ext_iff.mp hfin_eq s(u, v)

end TrivialFlexDimension

section AsimowRothTheorem

private lemma contDiff_half_norm_sub_sq {V : Type*} [Fintype V] {d : ℕ} (i j : V) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun q : V → EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖q i - q j‖ ^ 2) := by
  have hsub : ContDiff ℝ (⊤ : ℕ∞) (fun q : V → EuclideanSpace ℝ (Fin d) ↦ q i - q j) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ EuclideanSpace ℝ (Fin d)) i -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ EuclideanSpace ℝ (Fin d)) j).contDiff
  have hnorm : (fun q : V → EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖q i - q j‖ ^ 2) =
      fun q ↦ (1 / 2 : ℝ) * ⟪q i - q j, q i - q j⟫_ℝ :=
    funext fun q ↦ by rw [real_inner_self_eq_norm_sq]
  exact hnorm ▸ contDiff_const.mul (hsub.inner ℝ hsub)

/-- **Asimow--Roth Theorem (generic local-to-infinitesimal rigidity)**: every locally rigid generic
bar-and-joint framework $(G, p)$ in $\mathbb{R}^d$ (on any finite vertex set $V$ and any
$d \in \mathbb{N}$) is infinitesimally rigid. -/
theorem IsGenericConfig.isInfinitesimallyRigid_of_isLocallyRigid {V : Type*} [Finite V] {d : ℕ}
    {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin d)} (hp : IsGenericConfig p)
    (hloc : IsLocallyRigid G p) : IsInfinitesimallyRigid G p := by
  have _ : Fintype V := Fintype.ofFinite V; classical
  let Edir := {e : V × V // G.Adj e.1 e.2}
  let fG : (V → EuclideanSpace ℝ (Fin d)) → (Edir → ℝ) :=
    fun q e ↦ (1 / 2 : ℝ) * ‖q e.val.1 - q e.val.2‖ ^ 2
  have hfG_deriv : ∀ q, HasFDerivAt fG (asimowRothRigidityMap G q).toContinuousLinearMap q :=
    fun q ↦
      (hasFDerivAt_pi.mpr fun e : Edir ↦ hasFDerivAt_half_norm_sub_sq q e.val.1 e.val.2 :
        HasFDerivAt fG (ContinuousLinearMap.pi fun e : Edir ↦ edgeLengthSqDerivCLM q e.val.1
            e.val.2)
          q).congr_fderiv (by ext u e; rfl)
  have hfG_rank : ∀ q ∈ (Set.univ : Set (V → EuclideanSpace ℝ (Fin d))),
      Module.finrank ℝ (LinearMap.range (fderiv ℝ fG q).toLinearMap) ≤
        Module.finrank ℝ (LinearMap.range (fderiv ℝ fG p).toLinearMap) := fun q _ ↦ by
    rw [(hfG_deriv q).fderiv, (hfG_deriv p).fderiv]
    change Module.finrank ℝ (LinearMap.range (asimowRothRigidityMap G q)) ≤
      Module.finrank ℝ (LinearMap.range (asimowRothRigidityMap G p))
    rw [← G.rigidityRank_eq_finrank_range_of_isGenericConfig hp]
    exact G.finrank_range_asimowRothRigidityMap_le_rigidityRank q
  obtain ⟨φ, hp_src, _, hφp, hφd, _, hφsymmC, hφ_level⟩ :=
    (contDiff_pi.mpr fun e : Edir ↦ contDiff_half_norm_sub_sq (d := d) e.val.1 e.val.2).contDiffOn
      |>.exists_openPartialHomeomorph_apply_eq_iff_mem_ker
      isOpen_univ (Set.mem_univ p) (by simp) hfG_rank
  rw [isInfinitesimallyRigid_iff]; by_contra hne
  obtain ⟨u, hu_ker, hu_not_triv⟩ := exists_mem_notMem_of_lt
    (lt_of_le_of_ne (trivialFlexSubmodule_le_ker_asimowRothRigidityMap G p) (Ne.symm hne))
  have hu_not_top : u ∉ LinearMap.ker (asimowRothRigidityMap (⊤ : SimpleGraph V) p) := by
    rwa [isInfinitesimallyRigid_iff.mp hp.isInfinitesimallyRigid_top]
  rw [← infinitesimalFlexSubmodule_def, mem_infinitesimalFlexSubmodule_iff] at hu_not_top
  push Not at hu_not_top; obtain ⟨i, j, _, hij_ne⟩ := hu_not_top
  have h0_tgt : (0 : V → EuclideanSpace ℝ (Fin d)) ∈ φ.target := hφp ▸ φ.map_source hp_src
  have hφsymm0 : φ.symm 0 = p := by rw [← hφp, φ.left_inv hp_src]
  have hφsymm_d0 : HasFDerivAt φ.symm (fderiv ℝ φ.symm 0) 0 :=
    ((hφsymmC.differentiableOn (by simp)).differentiableAt
      (φ.open_target.mem_nhds h0_tgt)).hasFDerivAt
  have hcomp_d : (ContinuousLinearMap.id ℝ (V → EuclideanSpace ℝ (Fin d))).comp
      (fderiv ℝ φ.symm 0) = ContinuousLinearMap.id ℝ _ :=
    ((by rwa [hφsymm0] : HasFDerivAt φ (ContinuousLinearMap.id ℝ _) (φ.symm 0)).comp 0
      hφsymm_d0).unique ((hasFDerivAt_id 0).congr_of_eventuallyEq
      (Filter.eventually_of_mem (φ.open_target.mem_nhds h0_tgt) fun z hz ↦ φ.right_inv hz))
  rw [ContinuousLinearMap.id_comp] at hcomp_d
  have hφsymm_d : HasFDerivAt φ.symm
      (ContinuousLinearMap.id ℝ (V → EuclideanSpace ℝ (Fin d))) 0 := hcomp_d ▸ hφsymm_d0
  let γ : ℝ → (V → EuclideanSpace ℝ (Fin d)) := fun t ↦ φ.symm (t • u)
  have hγ0 : γ 0 = p := by simp [γ, hφsymm0]
  have hγ_d : HasDerivAt γ u 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ t • u) u 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const u
    have hφ0 : HasFDerivAt φ.symm
        (ContinuousLinearMap.id ℝ (V → EuclideanSpace ℝ (Fin d))) ((0 : ℝ) • u) := by
      rwa [zero_smul]
    exact hφ0.comp_hasDerivAt (0 : ℝ) hline
  have hev_tgt : ∀ᶠ t : ℝ in 𝓝 0, t • u ∈ φ.target :=
    (continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds
      (by simpa using φ.open_target.mem_nhds h0_tgt)
  have hev_loc : ∀ᶠ t : ℝ in 𝓝 0,
      AreFrameworkEquivalent G p (γ t) → AreFrameworkCongruent p (γ t) :=
    (hγ0 ▸ hγ_d.continuousAt.tendsto : Filter.Tendsto γ (𝓝 0) (𝓝 p)).eventually hloc
  have hev_eq : ∀ᶠ t : ℝ in 𝓝 0,
      (1 / 2 : ℝ) * ‖γ t i - γ t j‖ ^ 2 = (1 / 2 : ℝ) * ‖p i - p j‖ ^ 2 :=
    (hev_tgt.and hev_loc).mono fun t ⟨ht, hloc_t⟩ ↦ by
      have hfG_eq : fG (γ t) = fG p := (hφ_level (γ t) (φ.map_target ht)).mpr <| by
        rw [φ.right_inv ht, (hfG_deriv p).fderiv]; exact Submodule.smul_mem _ t hu_ker
      have hequiv : AreFrameworkEquivalent G p (γ t) :=
        areFrameworkEquivalent_iff_norm_sub_sq_eq.mpr fun a b hab ↦ by
          have hval := congr_fun hfG_eq ⟨(a, b), hab⟩; dsimp only [fG] at hval; linarith
      rw [(areFrameworkCongruent_iff_norm_sub_sq_eq.mp (hloc_t hequiv)) i j]
  have h1 : HasFDerivAt (fun q : V → EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖q i - q j‖ ^ 2)
      (edgeLengthSqDerivCLM p i j) (γ 0) := by
    rw [hγ0]; exact hasFDerivAt_half_norm_sub_sq p i j
  exact hij_ne ((h1.comp_hasDerivAt 0 hγ_d).unique
    ((hasDerivAt_const 0 _).congr_of_eventuallyEq hev_eq))

/-- At any generic configuration $p \colon V \to \mathbb{R}^d$ on a finite vertex set $V$, local
rigidity and infinitesimal rigidity of $(G, p)$ coincide. -/
theorem IsGenericConfig.isLocallyRigid_iff_isInfinitesimallyRigid {V : Type*} [Finite V] {d : ℕ}
    {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin d)} (hp : IsGenericConfig p) :
    IsLocallyRigid G p ↔ IsInfinitesimallyRigid G p :=
  ⟨hp.isInfinitesimallyRigid_of_isLocallyRigid, IsInfinitesimallyRigid.isLocallyRigid⟩

/-- **Asimow--Roth Theorem (four-way generic equivalence)**: for $d \le |V|$ and a generic
configuration $p \colon V \to \mathbb{R}^d$, local rigidity, infinitesimal rigidity, maximal
rigidity-matrix rank, and maximal generic rigidity-matroid rank are all equivalent. -/
theorem IsGenericConfig.asimowRoth_tfae {V : Type*} [Fintype V] {d : ℕ} (hV : d ≤ Fintype.card V)
    (G : SimpleGraph V) {p : V → EuclideanSpace ℝ (Fin d)} (hp : IsGenericConfig p) :
    List.TFAE
      [IsLocallyRigid G p,
       IsInfinitesimallyRigid G p,
       Module.finrank ℝ (LinearMap.range (asimowRothRigidityMap G p)) + (d + 1).choose 2 =
         d * Fintype.card V,
       G.rigidityRank d + (d + 1).choose 2 = d * Fintype.card V] := by
  tfae_have 1 ↔ 2 := hp.isLocallyRigid_iff_isInfinitesimallyRigid
  tfae_have 2 ↔ 3 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (asimowRothRigidityMap G p)
    simp only [Module.finrank_pi_fintype, finrank_euclideanSpace_fin, Finset.sum_const,
      Finset.card_univ, smul_eq_mul] at hrn
    rw [mul_comm (Fintype.card V) d] at hrn
    have htriv := finrank_trivialFlexSubmodule_of_isGenericConfig hV hp
    have hle := trivialFlexSubmodule_le_ker_asimowRothRigidityMap G p
    rw [isInfinitesimallyRigid_iff]
    exact ⟨fun h ↦ by rw [h, htriv] at hrn; exact hrn,
      fun h ↦ (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm⟩
  tfae_have 3 ↔ 4 := by rw [G.rigidityRank_eq_finrank_range_of_isGenericConfig hp]
  tfae_finish

end AsimowRothTheorem

end EuclideanGeometry

/-! ### Section 2: Graph-Level $d$-Rigidity and Minimal $d$-Rigidity -/

namespace SimpleGraph

section GraphRigidity

/-- A simple graph $G$ on $V$ is generically $d$-rigid (`SimpleGraph.IsRigidGraph G d`) if there
exists a configuration $p \colon V \to \mathbb{R}^d$ at which $(G, p)$ is infinitesimally rigid. -/
def IsRigidGraph {V : Type*} (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ p : V → EuclideanSpace ℝ (Fin d), EuclideanGeometry.IsInfinitesimallyRigid G p

/-- Definitional unfolding of `SimpleGraph.IsRigidGraph`. -/
theorem isRigidGraph_def {V : Type*} (G : SimpleGraph V) (d : ℕ) :
    G.IsRigidGraph d =
      ∃ p : V → EuclideanSpace ℝ (Fin d), EuclideanGeometry.IsInfinitesimallyRigid G p := rfl

/-- Unfolding characterization of `SimpleGraph.IsRigidGraph`. -/
@[grind =] theorem isRigidGraph_iff {V : Type*} {G : SimpleGraph V} {d : ℕ} :
    G.IsRigidGraph d ↔
      ∃ p : V → EuclideanSpace ℝ (Fin d), EuclideanGeometry.IsInfinitesimallyRigid G p := Iff.rfl

/-- Spanning-subgraph monotonicity of $d$-rigidity ($G \le H$). -/
theorem IsRigidGraph.mono {V : Type*} {G H : SimpleGraph V} (hle : G ≤ H) {d : ℕ}
    (hG : G.IsRigidGraph d) : H.IsRigidGraph d := let ⟨p, hp⟩ := hG; ⟨p, hp.mono hle⟩

/-- Graph isomorphisms preserve $d$-rigidity. -/
theorem Iso.isRigidGraph_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (σ : G ≃g H) (d : ℕ) : G.IsRigidGraph d ↔ H.IsRigidGraph d :=
  ⟨fun ⟨p, hp⟩ ↦ ⟨p ∘ σ.symm,
      (EuclideanGeometry.isInfinitesimallyRigid_comp_iso_iff σ.symm p).mpr hp⟩,
    fun ⟨q, hq⟩ ↦ ⟨q ∘ σ, (EuclideanGeometry.isInfinitesimallyRigid_comp_iso_iff σ q).mpr hq⟩⟩

/-- Every finite complete graph $K_V$ is $d$-rigid for every $d \in \mathbb{N}$. -/
@[simp] theorem isRigidGraph_top {V : Type*} [Finite V] (d : ℕ) :
    (⊤ : SimpleGraph V).IsRigidGraph d :=
  let ⟨p, hp⟩ := @EuclideanGeometry.exists_isGenericConfig V Finite.to_countable d
  ⟨p, hp.isInfinitesimallyRigid_top⟩

/-- Maxwell's rank bound for all $|V| \ge d$: $r_d(G) + \binom{d + 1}{2} \le d\,|V|$. -/
theorem rigidityRank_add_choose_le_of_le {V : Type*} [Fintype V] (G : SimpleGraph V) {d : ℕ}
    (hV : d ≤ Fintype.card V) : G.rigidityRank d + (d + 1).choose 2 ≤ d * Fintype.card V := by
  obtain ⟨p, hp⟩ := EuclideanGeometry.exists_isGenericConfig V d
  have hrn := LinearMap.finrank_range_add_finrank_ker (EuclideanGeometry.asimowRothRigidityMap G p)
  simp only [Module.finrank_pi_fintype, finrank_euclideanSpace_fin, Finset.sum_const,
    Finset.card_univ, smul_eq_mul] at hrn
  have htriv := EuclideanGeometry.finrank_trivialFlexSubmodule_of_isGenericConfig hV hp
  have hmono := Submodule.finrank_mono
    (EuclideanGeometry.trivialFlexSubmodule_le_ker_asimowRothRigidityMap G p)
  rw [G.rigidityRank_eq_finrank_range_of_isGenericConfig hp, mul_comm d (Fintype.card V)]; omega

/-- Rank characterization of $d$-rigidity for $|V| \ge d$:
`G.IsRigidGraph d ↔ G.rigidityRank d + (d + 1).choose 2 = d * Fintype.card V`. -/
theorem isRigidGraph_iff_rigidityRank {V : Type*} [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (hV : d ≤ Fintype.card V) :
    G.IsRigidGraph d ↔ G.rigidityRank d + (d + 1).choose 2 = d * Fintype.card V := by
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun hrk ↦ ?_⟩
  · have := EuclideanGeometry.finrank_range_add_choose_of_isInfinitesimallyRigid hV hq
    have := G.finrank_range_asimowRothRigidityMap_le_rigidityRank q
    have := G.rigidityRank_add_choose_le_of_le hV; omega
  · obtain ⟨p, hp⟩ := EuclideanGeometry.exists_isGenericConfig V d
    exact ⟨p, ((hp.asimowRoth_tfae hV G).out 2 4).mpr hrk⟩

/-- Small-graph characterization of $d$-rigidity: on $|V| \le d$ vertices, $G$ is $d$-rigid if and
only if $G = K_V$. -/
theorem isRigidGraph_iff_eq_top_of_card_le {V : Type*} [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (hV : Fintype.card V ≤ d) : G.IsRigidGraph d ↔ G = ⊤ :=
  ⟨fun ⟨_, hq⟩ ↦ EuclideanGeometry.eq_top_of_isInfinitesimallyRigid_of_card_le hV hq,
    fun htop ↦ htop ▸ isRigidGraph_top d⟩

/-- Generic invariance of $d$-rigidity: on any finite vertex set $V$ and any $d \in \mathbb{N}$,
$G$ is $d$-rigid if and only if $(G, p)$ is infinitesimally rigid at every generic configuration
$p \colon V \to \mathbb{R}^d$. -/
theorem isRigidGraph_iff_forall_isGenericConfig {V : Type*} [Finite V] {G : SimpleGraph V}
    {d : ℕ} :
    G.IsRigidGraph d ↔
      ∀ p : V → EuclideanSpace ℝ (Fin d),
        EuclideanGeometry.IsGenericConfig p → EuclideanGeometry.IsInfinitesimallyRigid G p := by
  have _ : Fintype V := Fintype.ofFinite V
  refine ⟨fun hG p hp ↦ ?_, fun hall ↦ ?_⟩
  · by_cases hV : d ≤ Fintype.card V
    · exact ((hp.asimowRoth_tfae hV G).out 2 4).mpr ((isRigidGraph_iff_rigidityRank hV).mp hG)
    · exact (isRigidGraph_iff_eq_top_of_card_le (by omega)).mp hG ▸ hp.isInfinitesimallyRigid_top
  · obtain ⟨p, hp⟩ := EuclideanGeometry.exists_isGenericConfig V d; exact ⟨p, hall p hp⟩

end GraphRigidity

end SimpleGraph

namespace EuclideanGeometry

section MinimalRigidFramework

/-- A bar-and-joint framework $(G, p)$ in a normed space $V$ is minimally rigid if $(G, p)$ is
locally rigid and removing any single edge $e \in E_G$ destroys local rigidity. -/
def IsMinimallyRigidFramework {ι V : Type*} [NormedAddCommGroup V] (G : SimpleGraph ι)
    (p : ι → V) : Prop :=
  IsLocallyRigid G p ∧ ∀ e ∈ G.edgeSet, ¬ IsLocallyRigid (G.deleteEdges {e}) p

/-- Definitional unfolding of `EuclideanGeometry.IsMinimallyRigidFramework`. -/
theorem isMinimallyRigidFramework_def {ι V : Type*} [NormedAddCommGroup V] (G : SimpleGraph ι)
    (p : ι → V) :
    IsMinimallyRigidFramework G p =
      (IsLocallyRigid G p ∧ ∀ e ∈ G.edgeSet, ¬ IsLocallyRigid (G.deleteEdges {e}) p) := rfl

/-- Unfolding characterization of `EuclideanGeometry.IsMinimallyRigidFramework`. -/
@[grind =] theorem isMinimallyRigidFramework_iff {ι V : Type*} [NormedAddCommGroup V]
    {G : SimpleGraph ι} {p : ι → V} :
    IsMinimallyRigidFramework G p ↔
      IsLocallyRigid G p ∧ ∀ e ∈ G.edgeSet, ¬ IsLocallyRigid (G.deleteEdges {e}) p := Iff.rfl

/-- Every minimally rigid framework is locally rigid. -/
theorem IsMinimallyRigidFramework.isLocallyRigid {ι V : Type*} [NormedAddCommGroup V]
    {G : SimpleGraph ι} {p : ι → V} (h : IsMinimallyRigidFramework G p) :
    IsLocallyRigid G p := h.1

/-- Deleting any edge of a minimally rigid framework destroys local rigidity. -/
theorem IsMinimallyRigidFramework.not_isLocallyRigid_deleteEdges_singleton {ι V : Type*}
    [NormedAddCommGroup V] {G : SimpleGraph ι} {p : ι → V} (h : IsMinimallyRigidFramework G p)
    {e : Sym2 ι} (he : e ∈ G.edgeSet) : ¬ IsLocallyRigid (G.deleteEdges {e}) p := h.2 e he

private def deleteEdgesSingletonIso {ι ι' : Type*} {G' : SimpleGraph ι'} {G : SimpleGraph ι}
    (σ : G' ≃g G) (e' : Sym2 ι') : G'.deleteEdges {e'} ≃g G.deleteEdges {Sym2.map σ e'} where
  toEquiv := σ.toEquiv
  map_rel_iff' := fun {a b} ↦ by
    simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
    exact and_congr σ.map_rel_iff ⟨fun hne h ↦ hne (congrArg (Sym2.map σ) h),
      fun hne h ↦ hne (Sym2.map.injective σ.injective h)⟩

private lemma sym2_map_mem_edgeSet {ι ι' : Type*} {G' : SimpleGraph ι'} {G : SimpleGraph ι}
    (σ : G' ≃g G) {e' : Sym2 ι'} (he' : e' ∈ G'.edgeSet) : Sym2.map σ e' ∈ G.edgeSet := by
  induction e' using Sym2.inductionOn with | _ _ _ => simpa [σ.map_rel_iff] using he'

private lemma isMinimallyRigidFramework_comp_iso_imp {ι ι' V : Type*} [NormedAddCommGroup V]
    {G' : SimpleGraph ι'} {G : SimpleGraph ι} (σ : G' ≃g G) (p : ι → V)
    (hp : IsMinimallyRigidFramework G p) : IsMinimallyRigidFramework G' (p ∘ σ) := by
  refine ⟨(isLocallyRigid_comp_iso_iff σ p).mpr hp.1, fun e he ↦ ?_⟩
  have hcoe : p ∘ (deleteEdgesSingletonIso σ e : ι' → ι) = p ∘ σ := rfl
  rw [← hcoe, isLocallyRigid_comp_iso_iff]; exact hp.2 _ (sym2_map_mem_edgeSet σ he)

/-- Minimal framework rigidity is invariant under relabeling along a graph isomorphism. -/
@[simp] theorem isMinimallyRigidFramework_comp_iso_iff {ι ι' V : Type*} [NormedAddCommGroup V]
    {G' : SimpleGraph ι'} {G : SimpleGraph ι} (σ : G' ≃g G) (p : ι → V) :
    IsMinimallyRigidFramework G' (p ∘ σ) ↔ IsMinimallyRigidFramework G p :=
  ⟨fun h ↦ by
      simpa [Function.comp_assoc, σ.apply_symm_apply] using
        isMinimallyRigidFramework_comp_iso_imp σ.symm (p ∘ σ) h,
    isMinimallyRigidFramework_comp_iso_imp σ p⟩

/-- Minimal framework rigidity is invariant under post-composing $p$ with an ambient affine
isometry. -/
@[simp] theorem isMinimallyRigidFramework_comp_affineIsometryEquiv_iff {ι V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (G : SimpleGraph ι) (Ψ : V ≃ᵃⁱ[ℝ] V)
    (p : ι → V) : IsMinimallyRigidFramework G (Ψ ∘ p) ↔ IsMinimallyRigidFramework G p := by
  simp only [isMinimallyRigidFramework_iff, isLocallyRigid_comp_affineIsometryEquiv_iff]

end MinimalRigidFramework

end EuclideanGeometry

namespace SimpleGraph

section MinimalRigidGraph

/-- A simple graph $G$ is minimally $d$-rigid (`SimpleGraph.IsMinimallyRigidGraph G d`) if $G$ is
$d$-rigid and deleting any single edge $e \in E_G$ destroys $d$-rigidity. -/
def IsMinimallyRigidGraph {V : Type*} (G : SimpleGraph V) (d : ℕ) : Prop :=
  G.IsRigidGraph d ∧ ∀ e ∈ G.edgeSet, ¬ (G.deleteEdges {e}).IsRigidGraph d

/-- Definitional unfolding of `SimpleGraph.IsMinimallyRigidGraph`. -/
theorem isMinimallyRigidGraph_def {V : Type*} (G : SimpleGraph V) (d : ℕ) :
    G.IsMinimallyRigidGraph d =
      (G.IsRigidGraph d ∧ ∀ e ∈ G.edgeSet, ¬ (G.deleteEdges {e}).IsRigidGraph d) := rfl

/-- Unfolding characterization of `SimpleGraph.IsMinimallyRigidGraph`. -/
@[grind =] theorem isMinimallyRigidGraph_iff {V : Type*} {G : SimpleGraph V} {d : ℕ} :
    G.IsMinimallyRigidGraph d ↔
      G.IsRigidGraph d ∧ ∀ e ∈ G.edgeSet, ¬ (G.deleteEdges {e}).IsRigidGraph d := Iff.rfl

/-- Every minimally $d$-rigid graph is $d$-rigid. -/
theorem IsMinimallyRigidGraph.isRigidGraph {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (h : G.IsMinimallyRigidGraph d) : G.IsRigidGraph d := h.1

/-- Deleting any edge of a minimally $d$-rigid graph destroys $d$-rigidity. -/
theorem IsMinimallyRigidGraph.not_isRigidGraph_deleteEdges_singleton {V : Type*}
    {G : SimpleGraph V} {d : ℕ} (h : G.IsMinimallyRigidGraph d) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ¬ (G.deleteEdges {e}).IsRigidGraph d := h.2 e he

private lemma Iso.isMinimallyRigidGraph_imp {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (σ : G ≃g H) {d : ℕ} (hH : H.IsMinimallyRigidGraph d) : G.IsMinimallyRigidGraph d :=
  ⟨(σ.isRigidGraph_iff d).mpr hH.1, fun e he ↦ by
    rw [(EuclideanGeometry.deleteEdgesSingletonIso σ e).isRigidGraph_iff d]
    exact hH.2 _ (EuclideanGeometry.sym2_map_mem_edgeSet σ he)⟩

/-- Graph isomorphisms preserve minimal $d$-rigidity. -/
theorem Iso.isMinimallyRigidGraph_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (σ : G ≃g H) (d : ℕ) : G.IsMinimallyRigidGraph d ↔ H.IsMinimallyRigidGraph d :=
  ⟨σ.symm.isMinimallyRigidGraph_imp, σ.isMinimallyRigidGraph_imp⟩

private lemma natCard_edgeSet_deleteEdges_singleton_add_one {V : Type*} [Finite V]
    (G : SimpleGraph V) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    Nat.card (G.deleteEdges {e}).edgeSet + 1 = Nat.card G.edgeSet := by
  have _ : Fintype V := Fintype.ofFinite V; classical
  have heq : (G.deleteEdges {e}).edgeFinset = G.edgeFinset.erase e := by
    ext x; simp [edgeSet_deleteEdges, Finset.mem_erase, and_comm]
  rw [Nat.card_eq_fintype_card, card_edgeSet, heq,
    Finset.card_erase_add_one (G.mem_edgeFinset.mpr he), Nat.card_eq_fintype_card, card_edgeSet]

private lemma finrank_range_deleteEdges_eq_of_stress_ne_zero {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {G : SimpleGraph V}
    {p : V → E} {ω : V → V → ℝ} (hω : EuclideanGeometry.IsEquilibriumStress G p ω)
    {u v : V} (huv : G.Adj u v) (hωuv : ω u v ≠ 0) :
    Module.finrank ℝ (LinearMap.range
        (EuclideanGeometry.asimowRothRigidityMap (G.deleteEdges {s(u, v)}) p)) =
      Module.finrank ℝ (LinearMap.range (EuclideanGeometry.asimowRothRigidityMap G p)) := by
  have hle : G.deleteEdges {s(u, v)} ≤ G := G.deleteEdges_le {s(u, v)}
  have hS_lt : EuclideanGeometry.equilibriumStressSubmodule (G.deleteEdges {s(u, v)}) p <
      EuclideanGeometry.equilibriumStressSubmodule G p :=
    lt_of_le_of_ne (fun _ h ↦ h.mono hle) fun heq ↦ by
      have hω' : ω ∈ EuclideanGeometry.equilibriumStressSubmodule (G.deleteEdges {s(u, v)}) p :=
        heq.symm ▸ (show ω ∈ EuclideanGeometry.equilibriumStressSubmodule G p from hω)
      exact hωuv (hω'.1.eq_zero_of_not_adj (by simp [deleteEdges_adj]))
  have hS_fin := Submodule.finrank_lt_finrank_of_lt hS_lt
  have hd1 := finrank_equilibriumStressSubmodule_add_finrank_range_asimowRothRigidityMap
    (G.deleteEdges {s(u, v)}) p
  have hd2 := finrank_equilibriumStressSubmodule_add_finrank_range_asimowRothRigidityMap G p
  have hcard := natCard_edgeSet_deleteEdges_singleton_add_one G (G.mem_edgeSet.mpr huv)
  have hker_le : LinearMap.ker (EuclideanGeometry.asimowRothRigidityMap G p) ≤
      LinearMap.ker (EuclideanGeometry.asimowRothRigidityMap (G.deleteEdges {s(u, v)}) p) :=
    fun x hx ↦ by
      rw [← EuclideanGeometry.infinitesimalFlexSubmodule_def,
        EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff] at hx ⊢
      exact fun a b hab ↦ hx a b (hle hab)
  have hrn1 := LinearMap.finrank_range_add_finrank_ker
    (EuclideanGeometry.asimowRothRigidityMap (G.deleteEdges {s(u, v)}) p)
  have hrn2 := LinearMap.finrank_range_add_finrank_ker (EuclideanGeometry.asimowRothRigidityMap G p)
  have hker_mono := Submodule.finrank_mono hker_le; omega

/-- On $|V| \ge d$ vertices, minimal $d$-rigidity is equivalent to being $d$-rigid and
$\mathcal{R}_d$-independent. -/
theorem isMinimallyRigidGraph_iff_isRigidGraph_and_isRigidityIndep {V : Type*} [Fintype V]
    {G : SimpleGraph V} {d : ℕ} (hV : d ≤ Fintype.card V) :
    G.IsMinimallyRigidGraph d ↔ G.IsRigidGraph d ∧ G.IsRigidityIndep d := by
  rw [isMinimallyRigidGraph_iff]; refine and_congr_right fun hrig ↦ ?_
  have hrk := (isRigidGraph_iff_rigidityRank hV).mp hrig
  refine ⟨fun hmin ↦ ?_, fun hind e he hdel ↦ ?_⟩
  · obtain ⟨p, hp⟩ := EuclideanGeometry.exists_isGenericConfig V d
    rw [G.isRigidityIndep_iff_forall_isEquilibriumStress_eq_zero hp]
    intro ω hω; by_contra hne
    obtain ⟨u, v, hωuv⟩ : ∃ u v : V, ω u v ≠ 0 := by by_contra! hall; exact hne (funext₂ hall)
    have huv : G.Adj u v := by by_contra hnot; exact hωuv (hω.1.eq_zero_of_not_adj hnot)
    have hfr := finrank_range_deleteEdges_eq_of_stress_ne_zero hω huv hωuv
    rw [← (G.deleteEdges {s(u, v)}).rigidityRank_eq_finrank_range_of_isGenericConfig hp,
      ← G.rigidityRank_eq_finrank_range_of_isGenericConfig hp] at hfr
    exact hmin s(u, v) (G.mem_edgeSet.mpr huv) ((isRigidGraph_iff_rigidityRank hV).mpr (by omega))
  · have := (G.isRigidityBridge_iff d e).mp (hind.isRigidityBridge he)
    have := (isRigidGraph_iff_rigidityRank hV).mp hdel; omega

/-- On $|V| \ge d$ vertices, minimal $d$-rigidity is equivalent to being $d$-rigid with exactly
$d\,|V| - \binom{d + 1}{2}$ edges. -/
theorem isMinimallyRigidGraph_iff_isRigidGraph_and_card_edgeSet {V : Type*} [Fintype V]
    {G : SimpleGraph V} {d : ℕ} (hV : d ≤ Fintype.card V) :
    G.IsMinimallyRigidGraph d ↔
      G.IsRigidGraph d ∧ Nat.card G.edgeSet + (d + 1).choose 2 = d * Fintype.card V := by
  rw [isMinimallyRigidGraph_iff_isRigidGraph_and_isRigidityIndep hV,
    isRigidityIndep_iff_rigidityRank_eq_card_edgeSet]
  refine and_congr_right fun hrig ↦ ?_
  have := (isRigidGraph_iff_rigidityRank hV).mp hrig; omega

/-- At any generic configuration $p \colon V \to \mathbb{R}^d$ on a finite vertex set $V$, minimal
$d$-rigidity of $G$ coincides with minimal local rigidity of $(G, p)$. -/
theorem isMinimallyRigidGraph_iff_isMinimallyRigidFramework_of_isGenericConfig {V : Type*}
    [Finite V] {G : SimpleGraph V} {d : ℕ} {p : V → EuclideanSpace ℝ (Fin d)}
    (hp : EuclideanGeometry.IsGenericConfig p) :
    G.IsMinimallyRigidGraph d ↔ EuclideanGeometry.IsMinimallyRigidFramework G p := by
  have hiff : ∀ H : SimpleGraph V, H.IsRigidGraph d ↔ EuclideanGeometry.IsLocallyRigid H p :=
    fun H ↦ by
      rw [hp.isLocallyRigid_iff_isInfinitesimallyRigid]
      exact ⟨fun h ↦ (isRigidGraph_iff_forall_isGenericConfig.mp h) p hp, fun h ↦ ⟨p, h⟩⟩
  rw [isMinimallyRigidGraph_iff, EuclideanGeometry.isMinimallyRigidFramework_iff, hiff G]
  exact and_congr_right fun _ ↦ forall₂_congr fun e _ ↦ not_congr (hiff (G.deleteEdges {e}))

end MinimalRigidGraph

end SimpleGraph

/-! ### Section 3: General $(d, \binom{d + 1}{2})$-Sparsity, Tightness, and Maxwell's Lemma -/

namespace SimpleGraph

section RigiditySparsity

/-- A simple graph $G$ on $V$ is $(d, \binom{d + 1}{2})$-sparse
(`SimpleGraph.IsRigiditySparse G d`) if every finite vertex subset $s \subseteq V$ with
$|s| \ge d$ spans at most $d\,|s| - \binom{d + 1}{2}$ edges. -/
def IsRigiditySparse {V : Type*} (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ s : Finset V, d ≤ s.card →
    Nat.card (G.induce (s : Set V)).edgeSet + (d + 1).choose 2 ≤ d * s.card

/-- Definitional unfolding of `SimpleGraph.IsRigiditySparse`. -/
theorem isRigiditySparse_def {V : Type*} (G : SimpleGraph V) (d : ℕ) :
    G.IsRigiditySparse d = ∀ s : Finset V, d ≤ s.card →
      Nat.card (G.induce (s : Set V)).edgeSet + (d + 1).choose 2 ≤ d * s.card := rfl

/-- Unfolding characterization of `SimpleGraph.IsRigiditySparse`. -/
@[simp, grind =] theorem isRigiditySparse_iff {V : Type*} {G : SimpleGraph V} {d : ℕ} :
    G.IsRigiditySparse d ↔ ∀ s : Finset V, d ≤ s.card →
      Nat.card (G.induce (s : Set V)).edgeSet + (d + 1).choose 2 ≤ d * s.card := Iff.rfl

/-- Downward monotonicity of $(d, \binom{d + 1}{2})$-sparsity along spanning subgraphs. -/
theorem IsRigiditySparse.mono {V : Type*} {G H : SimpleGraph V} (hle : G ≤ H) {d : ℕ}
    (hH : H.IsRigiditySparse d) : G.IsRigiditySparse d := fun s hs ↦
  (Nat.add_le_add_right (Nat.card_mono (Set.toFinite _)
    (edgeSet_mono (show G.induce (s : Set V) ≤ H.induce (s : Set V) from fun _ _ h ↦ hle h)))
    _).trans (hH s hs)

private lemma Iso.isRigiditySparse_imp {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (σ : G ≃g H) {d : ℕ} (hG : G.IsRigiditySparse d) : H.IsRigiditySparse d := by
  intro t ht; let s : Finset V := t.map σ.toEquiv.symm.toEmbedding
  have hcard : s.card = t.card := Finset.card_map _
  let iso : G.induce (s : Set V) ≃g H.induce (t : Set W) :=
    { toFun := fun x ↦ ⟨σ x.val, by
        obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp (Finset.mem_coe.mp x.property)
        exact Finset.mem_coe.mpr ((by rw [← hyx]; exact σ.apply_symm_apply y : σ x.val = y) ▸ hy)⟩
      invFun := fun y ↦ ⟨σ.symm y.val, Finset.mem_coe.mpr
          (Finset.mem_map.mpr ⟨y.val, y.property, rfl⟩)⟩
      left_inv := fun x ↦ Subtype.ext (σ.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (σ.apply_symm_apply y.val), map_rel_iff' := σ.map_rel_iff' }
  rw [← Nat.card_congr iso.mapEdgeSet, ← hcard]; exact hG s (hcard ▸ ht)

/-- Graph isomorphisms preserve $(d, \binom{d + 1}{2})$-sparsity. -/
theorem Iso.isRigiditySparse_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (σ : G ≃g H) (d : ℕ) : G.IsRigiditySparse d ↔ H.IsRigiditySparse d :=
  ⟨σ.isRigiditySparse_imp, σ.symm.isRigiditySparse_imp⟩

/-- A finite simple graph $G$ on $V$ is $(d, \binom{d + 1}{2})$-tight
(`SimpleGraph.IsRigidityTight G d`) if it is $(d, \binom{d + 1}{2})$-sparse and has
$|E_G| + \binom{d + 1}{2} = d\,|V|$. -/
def IsRigidityTight {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) : Prop :=
  G.IsRigiditySparse d ∧ Nat.card G.edgeSet + (d + 1).choose 2 = d * Fintype.card V

/-- Definitional unfolding of `SimpleGraph.IsRigidityTight`. -/
theorem isRigidityTight_def {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) :
    G.IsRigidityTight d =
      (G.IsRigiditySparse d ∧ Nat.card G.edgeSet + (d + 1).choose 2 = d * Fintype.card V) := rfl

/-- Unfolding characterization of `SimpleGraph.IsRigidityTight`. -/
@[simp, grind =] theorem isRigidityTight_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {d : ℕ} :
    G.IsRigidityTight d ↔
      G.IsRigiditySparse d ∧ Nat.card G.edgeSet + (d + 1).choose 2 = d * Fintype.card V := Iff.rfl

/-- Graph isomorphisms preserve $(d, \binom{d + 1}{2})$-tightness. -/
theorem Iso.isRigidityTight_iff {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (σ : G ≃g H) (d : ℕ) : G.IsRigidityTight d ↔ H.IsRigidityTight d := by
  rw [SimpleGraph.isRigidityTight_iff, SimpleGraph.isRigidityTight_iff, σ.isRigiditySparse_iff d,
    Fintype.card_congr σ.toEquiv, Nat.card_congr σ.mapEdgeSet]

/-- In dimension $d = 2$, $(2, 3)$-sparsity coincides with `SimpleGraph.IsLamanSparse`. -/
theorem isRigiditySparse_two_iff_isLamanSparse {V : Type*} {G : SimpleGraph V} :
    G.IsRigiditySparse 2 ↔ G.IsLamanSparse := by
  have hch : (2 + 1).choose 2 = 3 := by decide
  rw [isRigiditySparse_iff, isLamanSparse_iff, hch]; exact forall₂_congr fun _ _ ↦ by omega

/-- In dimension $d = 2$, $(2, 3)$-tightness coincides with `SimpleGraph.IsLamanGraph`. -/
theorem isRigidityTight_two_iff_isLamanGraph {V : Type*} [Fintype V] {G : SimpleGraph V} :
    G.IsRigidityTight 2 ↔ G.IsLamanGraph := by
  have hch : (2 + 1).choose 2 = 3 := by decide
  rw [isRigidityTight_iff, isLamanGraph_iff, isRigiditySparse_two_iff_isLamanSparse, hch]
  exact ⟨fun ⟨hs, he⟩ ↦ ⟨by omega, hs, by omega⟩, fun ⟨_, hs, he⟩ ↦ ⟨hs, by omega⟩⟩

/-- **Maxwell's Sparsity Theorem**: every $\mathcal{R}_d$-independent finite graph is
$(d, \binom{d + 1}{2})$-sparse. -/
theorem IsRigidityIndep.isRigiditySparse {V : Type*} [Finite V] {G : SimpleGraph V} {d : ℕ}
    (hG : G.IsRigidityIndep d) : G.IsRigiditySparse d := by
  have _ : Fintype V := Fintype.ofFinite V; classical
  intro s hs
  obtain ⟨p, hp⟩ := EuclideanGeometry.exists_isGenericConfig V d
  have hps : EuclideanGeometry.IsGenericConfig (fun x : (s : Set V) ↦ p x.val) :=
    hp.comp_injective Subtype.val_injective
  have hind_s : (G.induce (s : Set V)).IsRigidityIndep d := by
    rw [(G.induce (s : Set V)).isRigidityIndep_iff_forall_isEquilibriumStress_eq_zero hps]
    intro ωs hωs
    let ω : V → V → ℝ := fun i j ↦
      if hi : i ∈ s then if hj : j ∈ s then ωs ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0
    have hω_eq : EuclideanGeometry.IsEquilibriumStress G p ω := by
      refine ⟨⟨fun i j ↦ ?_, fun i j hnot ↦ ?_⟩, fun i ↦ ?_⟩
      · by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [ω, hi, hj, hωs.1.symm]
      · by_cases hi : i ∈ s
        · by_cases hj : j ∈ s
          · simpa only [ω, hi, hj, ↓reduceDIte] using
              hωs.1.eq_zero_of_not_adj (show ¬ (G.induce (s : Set V)).Adj ⟨i, hi⟩ ⟨j, hj⟩ from hnot)
          · simp [ω, hi, hj]
        · simp [ω, hi]
      · by_cases hi : i ∈ s
        · rw [← Finset.sum_subset (Finset.subset_univ s) (fun j _ hjs ↦ by simp [ω, hi, hjs]),
            ← Finset.sum_coe_sort s (fun j ↦ ω i j • (p i - p j))]
          simpa [ω, hi] using hωs.2 ⟨i, hi⟩
        · simp [ω, hi]
    have hω0 := (G.isRigidityIndep_iff_forall_isEquilibriumStress_eq_zero hp).mp hG ω hω_eq
    ext ⟨i, hi⟩ ⟨j, hj⟩
    simpa [ω, Finset.mem_coe.mp hi, Finset.mem_coe.mp hj] using congr_fun (congr_fun hω0 i) j
  have hrk := (isRigidityIndep_iff_rigidityRank_eq_card_edgeSet (G.induce (s : Set V)) d).mp hind_s
  simpa [Fintype.card_coe, hrk] using
    (G.induce (s : Set V)).rigidityRank_add_choose_le_of_le (d := d)
      (by simpa [Fintype.card_coe] using hs)

/-- **Maxwell's Tightness Theorem (graph form)**: every minimally $d$-rigid graph on $|V| \ge d$
vertices is $(d, \binom{d + 1}{2})$-tight. -/
theorem IsMinimallyRigidGraph.isRigidityTight {V : Type*} [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (hV : d ≤ Fintype.card V) (hG : G.IsMinimallyRigidGraph d) : G.IsRigidityTight d :=
  ⟨((isMinimallyRigidGraph_iff_isRigidGraph_and_isRigidityIndep hV).mp hG).2.isRigiditySparse,
   ((isMinimallyRigidGraph_iff_isRigidGraph_and_card_edgeSet hV).mp hG).2⟩

end RigiditySparsity

end SimpleGraph

namespace EuclideanGeometry

section MaxwellFramework

/-- **Maxwell's Tightness Theorem (generic framework form)**: if $d \le |V|$ and $(G, p)$ is a
generic minimally locally rigid framework in $\mathbb{R}^d$, then $G$ is
$(d, \binom{d + 1}{2})$-tight. -/
theorem IsGenericConfig.isRigidityTight_of_isMinimallyRigidFramework {V : Type*} [Fintype V]
    {d : ℕ} (hV : d ≤ Fintype.card V) {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin d)}
    (hp : IsGenericConfig p) (hmin : IsMinimallyRigidFramework G p) : G.IsRigidityTight d :=
  ((G.isMinimallyRigidGraph_iff_isMinimallyRigidFramework_of_isGenericConfig hp).mpr
    hmin).isRigidityTight hV

/-- **Maxwell's Tightness Theorem (arbitrary-configuration infinitesimal form)**: if $d \le |V|$ and
$(G, p)$ is an infinitesimally rigid framework in $\mathbb{R}^d$ (not assumed generic) such that
deleting any single edge destroys infinitesimal rigidity, then $G$ is
$(d, \binom{d + 1}{2})$-tight. -/
theorem isRigidityTight_of_isInfinitesimallyRigid_minimal {V : Type*} [Fintype V] {d : ℕ}
    (hV : d ≤ Fintype.card V) {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin d)}
    (hrig : IsInfinitesimallyRigid G p)
    (hmin : ∀ e ∈ G.edgeSet, ¬ IsInfinitesimallyRigid (G.deleteEdges {e}) p) :
    G.IsRigidityTight d := by
  have hdim := finrank_range_add_choose_of_isInfinitesimallyRigid hV hrig
  have hS_bot : equilibriumStressSubmodule G p = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro ω hω; by_contra hne
    obtain ⟨u, v, hωuv⟩ : ∃ u v : V, ω u v ≠ 0 := by by_contra! hall; exact hne (funext₂ hall)
    have huv : G.Adj u v := by by_contra hnot; exact hωuv (hω.1.eq_zero_of_not_adj hnot)
    have hfr := SimpleGraph.finrank_range_deleteEdges_eq_of_stress_ne_zero hω huv hωuv
    have hrn1 := LinearMap.finrank_range_add_finrank_ker
      (asimowRothRigidityMap (G.deleteEdges {s(u, v)}) p)
    have hrn2 := LinearMap.finrank_range_add_finrank_ker (asimowRothRigidityMap G p)
    rw [isInfinitesimallyRigid_iff.mp hrig] at hrn2
    exact hmin s(u, v) (G.mem_edgeSet.mpr huv) (isInfinitesimallyRigid_iff.mpr
      (Submodule.eq_of_le_of_finrank_eq (trivialFlexSubmodule_le_ker_asimowRothRigidityMap _ p)
        (by omega)).symm)
  have hduality :=
    SimpleGraph.finrank_equilibriumStressSubmodule_add_finrank_range_asimowRothRigidityMap G p
  rw [hS_bot, finrank_bot, zero_add] at hduality
  have hind : G.IsRigidityIndep d := by
    obtain ⟨p₀, hp₀⟩ := exists_isGenericConfig V d
    exact (G.rigidityMatroid_indep_iff_of_isGenericConfig hp₀).mpr ⟨Set.Subset.rfl,
      linearIndepOn_undirectedRigidityRow_of_isGenericConfig hp₀
        ((finrank_range_asimowRothRigidityMap_eq_card_edgeSet_iff G p).mp hduality)⟩
  exact ⟨hind.isRigiditySparse, by omega⟩

private lemma not_isLocallyRigid_of_leaf_collinearStep {H : SimpleGraph (Fin 4)} {v u z : Fin 4}
    (hleaf : ∀ w : Fin 4, H.Adj v w → w = u) (hvu : v ≠ u) (hzu : z ≠ u) (hvz : z ≠ v) :
    ¬ IsLocallyRigid H collinearStepConfig := by
  intro hloc
  have ha : (v.val : ℝ) - (u.val : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_ne_of_ne hvu))
  have hb : (z.val : ℝ) - (u.val : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_ne_of_ne hzu))
  let q : ℝ → Fin 4 → EuclideanSpace ℝ (Fin 2) := fun t w ↦
    if w = v then !₂[(u.val : ℝ) + ((v.val : ℝ) - u.val) * Real.cos t,
      ((v.val : ℝ) - u.val) * Real.sin t] else collinearStepConfig w
  have hcont : Continuous q := continuous_pi fun w ↦ by
    by_cases hw : w = v
    · simp only [q, hw, ↓reduceIte]
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun r ↦ ?_)
      fin_cases r
      · simpa only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero] using
          (by fun_prop : Continuous fun t : ℝ ↦ (u.val : ℝ) + ((v.val : ℝ) - u.val) * Real.cos t)
      · simpa only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one] using
          (by fun_prop : Continuous fun t : ℝ ↦ ((v.val : ℝ) - u.val) * Real.sin t)
    · simp only [q, hw, ↓reduceIte]; exact continuous_const
  have hq0 : q 0 = collinearStepConfig := by
    ext w r; by_cases hw : w = v <;> [subst hw; skip] <;> [fin_cases r <;> simp [q]; simp [q, hw]]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    ((hq0 ▸ hcont.continuousAt.tendsto : Filter.Tendsto q (𝓝 0) _).eventually hloc)
  let t₀ : ℝ := min (δ / 2) 1
  have ht₀_pos : 0 < t₀ := lt_min (half_pos hδ_pos) zero_lt_one
  have ht₀_lt_pi : t₀ < Real.pi :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.two_le_pi])
  have ht₀_dist : dist t₀ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hsc : Real.sin t₀ ^ 2 + Real.cos t₀ ^ 2 = 1 := Real.sin_sq_add_cos_sq t₀
  have hnorm_vu : ‖q t₀ v - q t₀ u‖ ^ 2 = ‖collinearStepConfig v - collinearStepConfig u‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs,
      sq_abs, q, ↓reduceIte, hvu.symm, collinearStepConfig_apply_zero,
      collinearStepConfig_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
    linear_combination ((v.val : ℝ) - u.val) ^ 2 * hsc
  have heq : AreFrameworkEquivalent H collinearStepConfig (q t₀) :=
    areFrameworkEquivalent_iff_norm_sub_sq_eq.mpr fun x y hxy ↦ by
      by_cases hxv : x = v
      · subst hxv; rw [hleaf y hxy]; exact hnorm_vu.symm
      · by_cases hyv : y = v
        · subst hyv; rw [hleaf x hxy.symm, norm_sub_rev (collinearStepConfig u),
            norm_sub_rev (q t₀ u)]; exact hnorm_vu.symm
        · simp [q, hxv, hyv]
  have hsq : ‖collinearStepConfig v - collinearStepConfig z‖ ^ 2 = ‖q t₀ v - q t₀ z‖ ^ 2 :=
    congrArg (· ^ 2) (hδ ht₀_dist heq v z)
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs,
    sq_abs, q, ↓reduceIte, hvz, collinearStepConfig_apply_zero, collinearStepConfig_apply_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at hsq
  have hcos_ne : Real.cos t₀ ≠ 1 := fun h1 ↦
    (Real.sin_pos_of_pos_of_lt_pi ht₀_pos ht₀_lt_pi).ne' (by nlinarith)
  have hdiff : ((v.val : ℝ) - u.val) * ((z.val : ℝ) - u.val) * (1 - Real.cos t₀) = 0 := by
    linear_combination (-hsq - ((v.val : ℝ) - u.val) ^ 2 * hsc) / 2
  exact (mul_ne_zero (mul_ne_zero ha hb) (sub_ne_zero.mpr hcos_ne.symm)) hdiff

/-- Non-generic sharpness counterexample for Maxwell's tightness theorem: on the collinear
unit-step $4$-cycle $(C_4, p)$ in $\mathbb{R}^2$, the framework is minimally locally rigid, yet
$C_4$ has only $4 < 2 \cdot 4 - 3 = 5$ edges and is not $(2, 3)$-tight. -/
theorem exists_isMinimallyRigidFramework_not_isRigidityTight :
    ∃ (G : SimpleGraph (Fin 4)) (p : Fin 4 → EuclideanSpace ℝ (Fin 2)),
      IsMinimallyRigidFramework G p ∧ ¬ G.IsRigidityTight 2 := by
  refine ⟨SimpleGraph.cycleGraph 4, collinearStepConfig,
    ⟨isGloballyRigid_cycleGraph_four_collinearStepConfig.isLocallyRigid, fun e he ↦ ?_⟩,
    by rw [SimpleGraph.isRigidityTight_two_iff_isLamanGraph]
       exact SimpleGraph.not_isLamanGraph_cycleGraph_four⟩
  induction e using Sym2.inductionOn with | _ x y =>
  have hxy : (SimpleGraph.cycleGraph 4).Adj x y := he
  have hleaf : ∃ v u z : Fin 4,
      (∀ w, ((SimpleGraph.cycleGraph 4).deleteEdges {s(x, y)}).Adj v w → w = u) ∧
        v ≠ u ∧ z ≠ u ∧ z ≠ v := by revert x y hxy; decide
  obtain ⟨v, u, z, hv, hvu, hzu, hvz⟩ := hleaf
  exact not_isLocallyRigid_of_leaf_collinearStep hv hvu hzu hvz

end MaxwellFramework

end EuclideanGeometry

/-! ### Section 4: 1-Dimensional Rigidity and Global Rigidity -/

namespace SimpleGraph

section OneDimRigidity

private lemma mem_ker_asimowRothRigidityMap_one_iff {V : Type*} {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 1)} (hp : Function.Injective p)
    {u : V → EuclideanSpace ℝ (Fin 1)} :
    u ∈ LinearMap.ker (EuclideanGeometry.asimowRothRigidityMap G p) ↔
      ∀ i j : V, G.Adj i j → u i 0 = u j 0 := by
  rw [← EuclideanGeometry.infinitesimalFlexSubmodule_def,
    EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff]
  refine forall₂_congr fun i j ↦ imp_congr_right fun hij ↦ ?_
  have hpne : p i 0 - p j 0 ≠ 0 := sub_ne_zero.mpr fun heq ↦
    hij.ne (hp (by ext k; fin_cases k; exact heq))
  simp only [PiLp.inner_apply, Fin.sum_univ_one, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
  exact ⟨fun h ↦ sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hpne),
    fun h ↦ by rw [h, sub_self, zero_mul]⟩

private lemma eq_of_reachable_of_adj_eq {V : Type*} {G : SimpleGraph V} {f : V → ℝ}
    (hf : ∀ i j : V, G.Adj i j → f i = f j) {u v : V} (h : G.Reachable u v) : f u = f v := by
  obtain ⟨w⟩ := h; induction w with | nil => rfl | cons hadj _ ih => exact (hf _ _ hadj).trans ih

/-- In dimension $d = 1$, the generic rigidity rank of any finite simple graph $G$ satisfies
$r_1(G) + c(G) = |V|$, where $c(G)$ is the number of connected components of $G$. -/
theorem rigidityRank_one_add_card_connectedComponent {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.rigidityRank 1 + Nat.card G.ConnectedComponent = Nat.card V := by
  have _ : Fintype V := Fintype.ofFinite V
  have _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  obtain ⟨p, hp⟩ := EuclideanGeometry.exists_isGenericConfig V 1
  have hpinj : Function.Injective p := hp.injective zero_lt_one
  let eKer : LinearMap.ker (EuclideanGeometry.asimowRothRigidityMap G p) ≃ₗ[ℝ]
      (G.ConnectedComponent → ℝ) :=
    { toFun := fun u C ↦ Quot.lift (fun v : V ↦ u.val v 0)
        (fun _ _ hab ↦ eq_of_reachable_of_adj_eq
          ((mem_ker_asimowRothRigidityMap_one_iff hpinj).mp u.property) hab) C
      map_add' := fun _ _ ↦ funext fun C ↦ Quot.inductionOn C fun _ ↦ rfl
      map_smul' := fun _ _ ↦ funext fun C ↦ Quot.inductionOn C fun _ ↦ rfl
      invFun := fun f ↦
        ⟨fun v ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ f (G.connectedComponentMk v)),
          (mem_ker_asimowRothRigidityMap_one_iff hpinj).mpr fun _ _ hij ↦
            congrArg f (ConnectedComponent.sound hij.reachable)⟩
      left_inv := fun _ ↦ Subtype.ext <| funext fun _ ↦ by ext k; fin_cases k; rfl
      right_inv := fun _ ↦ funext fun C ↦ Quot.inductionOn C fun _ ↦ rfl }
  have hrn := LinearMap.finrank_range_add_finrank_ker (EuclideanGeometry.asimowRothRigidityMap G p)
  simp only [Module.finrank_pi_fintype, finrank_euclideanSpace_fin, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one] at hrn
  rw [← G.rigidityRank_eq_finrank_range_of_isGenericConfig hp, eKer.finrank_eq,
    Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    at hrn
  exact hrn

/-- In dimension $d = 1$, a finite simple graph is $\mathcal{R}_1$-independent if and only if it is
acyclic (a forest). -/
theorem isRigidityIndep_one_iff_isAcyclic {V : Type*} [Finite V] {G : SimpleGraph V} :
    G.IsRigidityIndep 1 ↔ G.IsAcyclic := by
  rw [isRigidityIndep_iff_rigidityRank_eq_card_edgeSet]
  have hrk := G.rigidityRank_one_add_card_connectedComponent
  refine ⟨fun hind ↦ ?_, fun hacyc ↦ ?_⟩
  · obtain ⟨F, hFle, hFacyc, hFreach⟩ := G.exists_isAcyclic_reachable_eq_le
    have hcomp_eq : Nat.card F.ConnectedComponent = Nat.card G.ConnectedComponent :=
      Nat.card_congr
        { toFun := Quot.lift (fun v ↦ G.connectedComponentMk v)
            (fun _ _ hab ↦ ConnectedComponent.eq.mpr (hFreach ▸ hab))
          invFun := Quot.lift (fun v ↦ F.connectedComponentMk v)
            (fun _ _ hab ↦ ConnectedComponent.eq.mpr (hFreach.symm ▸ hab))
          left_inv := fun C ↦ Quot.inductionOn C fun _ ↦ rfl
          right_inv := fun C ↦ Quot.inductionOn C fun _ ↦ rfl }
    have hFcard := hFacyc.ncard_edgeSet_add_card_connectedComponent
    rw [← Nat.card_coe_set_eq, hcomp_eq] at hFcard
    have hedge_eq : F.edgeSet = G.edgeSet :=
      Set.eq_of_subset_of_ncard_le (edgeSet_mono hFle)
        (by rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; omega) (Set.toFinite G.edgeSet)
    exact edgeSet_injective hedge_eq ▸ hFacyc
  · have hcard := hacyc.ncard_edgeSet_add_card_connectedComponent
    rw [← Nat.card_coe_set_eq] at hcard; omega

/-- In dimension $d = 1$, a nonempty finite simple graph is $1$-rigid if and only if it is
connected. -/
theorem isRigidGraph_one_iff_connected {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V} :
    G.IsRigidGraph 1 ↔ G.Connected := by
  have _ : Fintype V := Fintype.ofFinite V
  rw [isRigidGraph_iff_rigidityRank (show 1 ≤ Fintype.card V from Fintype.card_pos)]
  have hrk := G.rigidityRank_one_add_card_connectedComponent
  have hch : (1 + 1).choose 2 = 1 := by decide
  rw [hch, one_mul, ← Nat.card_eq_fintype_card,
    show G.rigidityRank 1 + 1 = Nat.card V ↔ Nat.card G.ConnectedComponent = 1 by omega]
  exact ⟨fun h ↦ by
      have _ : Subsingleton G.ConnectedComponent := (Nat.card_eq_one_iff_unique.mp h).1
      exact ⟨fun _ _ ↦ ConnectedComponent.eq.mp (Subsingleton.elim _ _)⟩,
    fun h ↦ by
      have _ : Unique G.ConnectedComponent :=
        ⟨⟨G.connectedComponentMk (Classical.arbitrary V)⟩,
          fun C ↦ Quot.inductionOn C fun _ ↦ ConnectedComponent.eq.mpr (h.preconnected _ _)⟩
      exact Nat.card_unique⟩

/-- In dimension $d = 1$, a nonempty finite simple graph is minimally $1$-rigid if and only if it is
a tree. -/
theorem isMinimallyRigidGraph_one_iff_isTree {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} : G.IsMinimallyRigidGraph 1 ↔ G.IsTree := by
  have _ : Fintype V := Fintype.ofFinite V
  rw [isMinimallyRigidGraph_iff_isRigidGraph_and_isRigidityIndep
      (show 1 ≤ Fintype.card V from Fintype.card_pos),
    isRigidGraph_one_iff_connected, isRigidityIndep_one_iff_isAcyclic, isTree_iff]

end OneDimRigidity

end SimpleGraph

namespace EuclideanGeometry

section OneDimGlobalRigidity

private noncomputable def walkSignPoly {V : Type*} {G : SimpleGraph V} (s : Sym2 V → ℚ) :
    ∀ {u v : V}, G.Walk u v → MvPolynomial (V × Fin 1) ℚ
  | _, _, .nil => 0
  | a, _, .cons (v := b) _ w =>
      MvPolynomial.C (s s(a, b)) * (MvPolynomial.X (a, 0) - MvPolynomial.X (b, 0)) +
        walkSignPoly s w

private lemma aeval_walkSignPoly {V : Type*} {G : SimpleGraph V}
    {p q : V → EuclideanSpace ℝ (Fin 1)} {s : Sym2 V → ℚ}
    (hs : ∀ ⦃a b : V⦄, G.Adj a b → (s s(a, b) : ℝ) * (p a 0 - p b 0) = q a 0 - q b 0) :
    ∀ {u v : V} (w : G.Walk u v),
      MvPolynomial.aeval (fun x : V × Fin 1 ↦ p x.1 x.2) (walkSignPoly s w) = q u 0 - q v 0
  | _, _, .nil => by simp [walkSignPoly]
  | a, _, .cons (v := b) hab w => by
      simp only [walkSignPoly, map_add, map_mul, MvPolynomial.aeval_C, map_sub,
        MvPolynomial.aeval_X, eq_ratCast]
      rw [hs hab, aeval_walkSignPoly hs w]; ring

private lemma coeff_walkSignPoly_cons {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (s : Sym2 V → ℚ) {a b v : V} (hab : G.Adj a b) (w : G.Walk b v) (x : V) :
    (walkSignPoly s (SimpleGraph.Walk.cons hab w)).coeff (Finsupp.single (x, (0 : Fin 1)) 1) =
      (if x = a then s s(a, b) else 0) - (if x = b then s s(a, b) else 0) +
        (walkSignPoly s w).coeff (Finsupp.single (x, (0 : Fin 1)) 1) := by
  simp [walkSignPoly, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, Finsupp.single_eq_single_iff,
    eq_comm]
  split_ifs <;> ring

private lemma coeff_walkSignPoly_eq_zero_of_notMem {V : Type*} {G : SimpleGraph V}
    (s : Sym2 V → ℚ) {x : V} :
    ∀ {u v : V} (w : G.Walk u v), x ∉ w.support →
      (walkSignPoly s w).coeff (Finsupp.single (x, (0 : Fin 1)) 1) = 0
  | _, _, .nil, _ => by simp [walkSignPoly]
  | a, _, .cons (v := b) hab w, hx => by
      classical
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hx
      have hxb : x ≠ b := fun h ↦ hx.2 (h ▸ w.start_mem_support)
      rw [coeff_walkSignPoly_cons, coeff_walkSignPoly_eq_zero_of_notMem s w hx.2]
      simp [hx.1, hxb]

private lemma sign_eq_of_isPath_coeff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (s : Sym2 V → ℚ) (r : ℚ) :
    ∀ {u v : V} (w : G.Walk u v), w.IsPath →
      (∀ x ∈ w.support, x ≠ v →
        (walkSignPoly s w).coeff (Finsupp.single (x, (0 : Fin 1)) 1) = if x = u then r else 0) →
      ∀ e ∈ w.edges, s e = r
  | _, _, .nil, _, _ => by simp
  | a, v, .cons (v := b) hab w, hw, hcoeff => by
      have ha_not : a ∉ w.support := (List.nodup_cons.mp hw.support_nodup).1
      have ha_eq := hcoeff a (by simp) (fun h ↦ ha_not (h ▸ w.end_mem_support))
      rw [coeff_walkSignPoly_cons, coeff_walkSignPoly_eq_zero_of_notMem s w ha_not] at ha_eq
      simp only [↓reduceIte, hab.ne, sub_zero, add_zero] at ha_eq
      have hcoeff' : ∀ x ∈ w.support, x ≠ v →
          (walkSignPoly s w).coeff (Finsupp.single (x, (0 : Fin 1)) 1) = if x = b then r else 0 :=
        fun x hxw hxv ↦ by
          have hxa : x ≠ a := fun h ↦ ha_not (h ▸ hxw)
          have hx0 := hcoeff x (by simp [hxw]) hxv
          rw [coeff_walkSignPoly_cons] at hx0; simp only [hxa, ↓reduceIte, zero_sub] at hx0
          by_cases hxb : x = b
          · simp only [hxb, ↓reduceIte, ha_eq] at hx0 ⊢; linarith
          · simp only [hxb, ↓reduceIte, neg_zero, zero_add] at hx0 ⊢; exact hx0
      intro e he; rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
      exact he.elim (fun h ↦ h ▸ ha_eq)
        (sign_eq_of_isPath_coeff s r w (SimpleGraph.Walk.IsPath.of_cons hw) hcoeff' e)

private lemma sign_const_on_cycle {V : Type*} {G : SimpleGraph V}
    {p q : V → EuclideanSpace ℝ (Fin 1)} (hp : IsGenericConfig p) {s : Sym2 V → ℚ}
    (hs : ∀ ⦃a b : V⦄, G.Adj a b → (s s(a, b) : ℝ) * (p a 0 - p b 0) = q a 0 - q b 0)
    {v₀ : V} {c : G.Walk v₀ v₀} (hc : c.IsCycle) {e₁ e₂ : Sym2 V}
    (he₁ : e₁ ∈ c.edges) (he₂ : e₂ ∈ c.edges) : s e₁ = s e₂ := by
  classical
  cases c with
  | nil => exact (hc.ne_nil rfl).elim
  | @cons _ b _ hab w =>
      have hpoly0 : walkSignPoly s (SimpleGraph.Walk.cons hab w) = 0 :=
        algebraicIndependent_iff.mp hp _ (by rw [aeval_walkSignPoly hs, sub_self])
      have hcoeff : ∀ x ∈ w.support, x ≠ v₀ →
          (walkSignPoly s w).coeff (Finsupp.single (x, (0 : Fin 1)) 1) =
            if x = b then s s(v₀, b) else 0 := fun x _ hxv ↦ by
        have h0 : (walkSignPoly s (SimpleGraph.Walk.cons hab w)).coeff
            (Finsupp.single (x, (0 : Fin 1)) 1) = 0 := by rw [hpoly0]; simp
        rw [coeff_walkSignPoly_cons] at h0; simp only [hxv, ↓reduceIte, zero_sub] at h0
        by_cases hxb : x = b
        · simp only [hxb, ↓reduceIte] at h0 ⊢; linarith
        · simp only [hxb, ↓reduceIte, neg_zero, zero_add] at h0 ⊢; exact h0
      have hall : ∀ e ∈ (SimpleGraph.Walk.cons hab w).edges, s e = s s(v₀, b) := fun e he ↦ by
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
        exact he.elim (fun h ↦ h ▸ rfl)
          (sign_eq_of_isPath_coeff s (s s(v₀, b)) w (SimpleGraph.Walk.IsPath.mk' hc.support_nodup)
            hcoeff e)
      exact (hall e₁ he₁).trans (hall e₂ he₂).symm

/-- **1-dimensional generic global rigidity characterization**: for $|V| \ge 3$ and a generic
configuration $p \colon V \to \mathbb{R}^1$, $(G, p)$ is globally rigid in $\mathbb{R}^1$ if and
only if $G$ is $2$-vertex-connected. -/
theorem IsGenericConfig.isGloballyRigid_one_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 1)} (hV : 3 ≤ Fintype.card V) (hp : IsGenericConfig p) :
    IsGloballyRigid G p ↔ G.IsVertexConnected 2 := by
  classical
  refine ⟨fun hglob ↦ ?_, fun hconn q heq ↦ ?_⟩
  · have h2 : (1 + 1 : ℕ∞) = 2 := by norm_num
    rw [← h2]; exact hglob.isVertexConnected le_rfl (by omega) hp.inGeneralPosition
  · have hGconn : G.Connected := hconn.connected (by decide)
    let s : Sym2 V → ℚ := Sym2.lift
      ⟨fun a b ↦ if q a 0 - q b 0 = p a 0 - p b 0 then 1 else -1, fun a b ↦ by
        simp only [show (q a 0 - q b 0 = p a 0 - p b 0) ↔ (q b 0 - q a 0 = p b 0 - p a 0) from
          ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩]⟩
    have hs_eq : ∀ ⦃a b : V⦄, G.Adj a b → (s s(a, b) : ℝ) * (p a 0 - p b 0) = q a 0 - q b 0 :=
      fun a b hab ↦ by
        have hsq : ‖p a - p b‖ ^ 2 = ‖q a - q b‖ ^ 2 := by rw [heq hab]
        simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, PiLp.sub_apply, Real.norm_eq_abs,
          sq_abs] at hsq
        simp only [s, Sym2.lift_mk]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq.symm with h | h
        · simp [h]
        · by_cases hpos : q a 0 - q b 0 = p a 0 - p b 0
          · simp [hpos]
          · simp only [hpos, ↓reduceIte, Rat.cast_neg, Rat.cast_one, neg_one_mul]; linarith
    obtain ⟨u₀, v₀, huv₀⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
    obtain ⟨w₀⟩ := hGconn.preconnected u₀ v₀
    cases w₀ with
    | nil => exact (huv₀ rfl).elim
    | @cons _ a₀ _ hadj₀ _ =>
        let e₀ : Sym2 V := s(u₀, a₀); have he₀ : e₀ ∈ G.edgeSet := G.mem_edgeSet.mpr hadj₀
        have hs_all : ∀ e ∈ G.edgeSet, s e = s e₀ := fun e he ↦ by
          obtain ⟨c, hc, he₀c, hec⟩ :=
            hconn.exists_isCycle_mem_edges_mem_edges he₀ he (Sym2.mem_mk_left u₀ a₀)
          exact sign_const_on_cycle hp hs_eq hc hec he₀c
        have hwalk_eq : ∀ {u v : V}, G.Walk u v →
            q u 0 - q v 0 = (s e₀ : ℝ) * (p u 0 - p v 0) := by
          intro u v w; induction w with
          | nil => simp
          | @cons x y _ hab _ ih =>
              have h1 := hs_eq hab; rw [hs_all s(x, y) (G.mem_edgeSet.mpr hab)] at h1; linarith
        have hs_abs : |(s e₀ : ℝ)| = 1 := by simp only [e₀, s, Sym2.lift_mk]; split_ifs <;> norm_num
        intro u v; obtain ⟨w⟩ := hGconn.preconnected u v
        have hsq : ‖p u - p v‖ ^ 2 = ‖q u - q v‖ ^ 2 := by
          simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, PiLp.sub_apply, Real.norm_eq_abs,
            sq_abs]
          rw [hwalk_eq w, mul_pow, ← sq_abs (s e₀ : ℝ), hs_abs, one_pow, one_mul]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

end OneDimGlobalRigidity

end EuclideanGeometry

/-! ### Section 5: General-$d$ Hendrickson Necessary Conditions -/

namespace EuclideanGeometry

section GeneralHendrickson

/-- **Hendrickson's Redundant Rigidity Theorem (general dimension $d \ge 1$)**: for $d \ge 1$,
$|V| \ge d + 2$, and a generic configuration $p \colon V \to \mathbb{R}^d$, if $(G, p)$ is globally
rigid in $\mathbb{R}^d$, then $G$ is redundantly $d$-rigid. -/
theorem IsGenericConfig.isRedundantlyRigidGraph_of_isGloballyRigid {V : Type*} [Fintype V]
    {d : ℕ} (hd : 1 ≤ d) (hV : d + 2 ≤ Fintype.card V) {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin d)} (hp : IsGenericConfig p) (hglob : IsGloballyRigid G p) :
    G.IsRedundantlyRigidGraph d := by
  classical
  have hrk : G.rigidityRank d + (d + 1).choose 2 = d * Fintype.card V :=
    ((hp.asimowRoth_tfae (by omega) G).out 1 4).mp hglob.isLocallyRigid
  obtain ⟨ω, hω, hrank⟩ := gortlerHealyThurston_exists_stressMatrix_rank hd hV hp hglob
  refine ⟨by omega, hrk, fun e he ↦ ?_⟩
  induction e using Sym2.inductionOn with | _ u v =>
  have huv : G.Adj u v := G.mem_edgeSet.mp he
  by_cases hωuv : ω u v = 0
  · have hω_del : IsEquilibriumStress (G.deleteEdges {s(u, v)}) p ω := by
      refine ⟨⟨hω.1.1, fun i j hnot ↦ ?_⟩, hω.2⟩
      by_cases hij : G.Adj i j
      · have hs : s(i, j) = s(u, v) := by
          by_contra hne; exact hnot (by simp [SimpleGraph.deleteEdges_adj, hij, hne])
        rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hωuv
        · rw [hω.1.symm]; exact hωuv
      · exact hω.1.eq_zero_of_not_adj hij
    have hglob_del := connelly_isGloballyRigid_of_stressMatrix_rank hd hV hp hω_del hrank
    exact ((hp.asimowRoth_tfae (by omega) (G.deleteEdges {s(u, v)})).out 1 4).mp
      hglob_del.isLocallyRigid
  · have hfr := SimpleGraph.finrank_range_deleteEdges_eq_of_stress_ne_zero hω huv hωuv
    rw [← (G.deleteEdges {s(u, v)}).rigidityRank_eq_finrank_range_of_isGenericConfig hp,
      ← G.rigidityRank_eq_finrank_range_of_isGenericConfig hp] at hfr
    omega

/-- **Hendrickson's Necessary Conditions (all dimensions $d \ge 1$, all vertex counts)**: for
$d \ge 1$ and a generic globally rigid framework $(G, p)$ in $\mathbb{R}^d$, either $|V| \le d + 1$
and $G = K_V$, or $|V| \ge d + 2$ and $G$ is both $(d + 1)$-vertex-connected and redundantly
$d$-rigid. -/
theorem IsGenericConfig.hendrickson_necessary {V : Type*} [Fintype V] {d : ℕ} (hd : 1 ≤ d)
    {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin d)} (hp : IsGenericConfig p)
    (hglob : IsGloballyRigid G p) :
    (Fintype.card V ≤ d + 1 ∧ G = ⊤) ∨
      (d + 2 ≤ Fintype.card V ∧ G.IsVertexConnected (d + 1) ∧ G.IsRedundantlyRigidGraph d) := by
  by_cases hV : Fintype.card V ≤ d + 1
  · exact Or.inl ⟨hV, (isGloballyRigid_iff_eq_top_of_card_le hp hV).mp hglob⟩
  · have hV2 : d + 2 ≤ Fintype.card V := by omega
    exact Or.inr ⟨hV2, hglob.isVertexConnected hd hV2 hp.inGeneralPosition,
      hp.isRedundantlyRigidGraph_of_isGloballyRigid hd hV2 hglob⟩

end GeneralHendrickson

end EuclideanGeometry

/-! ### Section 6: Nontrivial Non-Vacuity Witnesses -/

namespace SimpleGraph

section NonVacuityWitnesses

/-- Non-vacuity and non-tautology witnesses for `SimpleGraph.IsRigidGraph` on the nontrivial type
`Fin 4` in dimension $d = 2$: $K_4$ is $2$-rigid whereas $C_4$ is not. -/
theorem exists_nontrivial_isRigidGraph_and_not :
    ∃ (V : Type) (_ : Nontrivial V) (_ : Fintype V),
      (∃ G : SimpleGraph V, G.IsRigidGraph 2) ∧ ∃ H : SimpleGraph V, ¬ H.IsRigidGraph 2 := by
  refine ⟨Fin 4, inferInstance, inferInstance, ⟨⊤, isRigidGraph_top 2⟩, ⟨cycleGraph 4, ?_⟩⟩
  rw [isRigidGraph_iff_rigidityRank (by decide)]
  have hle := (cycleGraph 4).rigidityRank_le_card_edgeSet 2
  have hcard : Nat.card (cycleGraph 4).edgeSet = 4 := by
    rw [Nat.card_eq_fintype_card, card_edgeSet]; decide
  have hch : (2 + 1).choose 2 = 3 := by decide
  rw [Fintype.card_fin, hch]; omega

/-- Non-vacuity and non-tautology witnesses for `SimpleGraph.IsMinimallyRigidGraph` on the
nontrivial type `Fin 4` in dimension $d = 2$: the planar diamond graph is minimally $2$-rigid
whereas $K_4$ is not. -/
theorem exists_nontrivial_isMinimallyRigidGraph_and_not :
    ∃ (V : Type) (_ : Nontrivial V) (_ : Fintype V),
      (∃ G : SimpleGraph V, G.IsMinimallyRigidGraph 2) ∧
        ∃ H : SimpleGraph V, ¬ H.IsMinimallyRigidGraph 2 := by
  refine ⟨Fin 4, inferInstance, inferInstance, ⟨EuclideanGeometry.planarDiamondGraph, ?_⟩, ⟨⊤, ?_⟩⟩
  · rw [isMinimallyRigidGraph_iff_isRigidGraph_and_isRigidityIndep (by decide)]
    exact ⟨(isRigidGraph_iff_rigidityRank (by decide)).mpr
        (by rw [EuclideanGeometry.rigidityRank_two_planarDiamondGraph, Fintype.card_fin]; decide),
      EuclideanGeometry.isRigidityIndep_two_planarDiamondGraph⟩
  · rw [isMinimallyRigidGraph_iff_isRigidGraph_and_isRigidityIndep (by decide)]
    exact fun h ↦ not_isRigidityIndep_top_fin_four_two h.2

/-- Non-vacuity and non-tautology witnesses for `SimpleGraph.IsRigiditySparse` on the nontrivial
type `Fin 4` in dimension $d = 2$. -/
theorem exists_nontrivial_isRigiditySparse_and_not :
    ∃ (V : Type) (_ : Nontrivial V) (_ : Fintype V),
      (∃ G : SimpleGraph V, G.IsRigiditySparse 2) ∧ ∃ H : SimpleGraph V, ¬ H.IsRigiditySparse 2 :=
  ⟨Fin 4, inferInstance, inferInstance,
    ⟨EuclideanGeometry.planarDiamondGraph,
      isRigiditySparse_two_iff_isLamanSparse.mpr isLamanSparse_diamond_fin_four⟩,
    ⟨⊤, mt isRigiditySparse_two_iff_isLamanSparse.mp not_isLamanSparse_top_fin_four⟩⟩

/-- Non-vacuity and non-tautology witnesses for `SimpleGraph.IsRigidityTight` on the nontrivial
type `Fin 4` in dimension $d = 2$. -/
theorem exists_nontrivial_isRigidityTight_and_not :
    ∃ (V : Type) (_ : Nontrivial V) (_ : Fintype V),
      (∃ G : SimpleGraph V, G.IsRigidityTight 2) ∧ ∃ H : SimpleGraph V, ¬ H.IsRigidityTight 2 :=
  ⟨Fin 4, inferInstance, inferInstance,
    ⟨EuclideanGeometry.planarDiamondGraph,
      isRigidityTight_two_iff_isLamanGraph.mpr isLamanGraph_diamond_fin_four⟩,
    ⟨⊤, mt isRigidityTight_two_iff_isLamanGraph.mp not_isLamanGraph_top_fin_four⟩⟩

end NonVacuityWitnesses

end SimpleGraph

namespace EuclideanGeometry

section NonVacuityWitnesses

/-- Non-vacuity and non-tautology witnesses for `EuclideanGeometry.IsMinimallyRigidFramework` on
the nontrivial type `Fin 4` in $\mathbb{R}^2$: the collinear $4$-cycle framework is minimally
locally rigid, whereas $(K_4, p)$ on the unit square is not. -/
theorem exists_nontrivial_isMinimallyRigidFramework_and_not :
    ∃ (V : Type) (_ : Nontrivial V) (_ : Fintype V),
      (∃ (G : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin 2)), IsMinimallyRigidFramework G p) ∧
        ∃ (H : SimpleGraph V) (q : V → EuclideanSpace ℝ (Fin 2)),
          ¬ IsMinimallyRigidFramework H q := by
  obtain ⟨G, p, hmin, -⟩ := exists_isMinimallyRigidFramework_not_isRigidityTight
  refine ⟨Fin 4, inferInstance, inferInstance, ⟨G, p, hmin⟩, ⟨⊤, unitSquareConfig, fun h ↦ ?_⟩⟩
  exact h.not_isLocallyRigid_deleteEdges_singleton (by decide : s((0 : Fin 4), 2) ∈ _)
    isLocallyRigid_planarDiamondGraph_unitSquareConfig

end NonVacuityWitnesses

end EuclideanGeometry
