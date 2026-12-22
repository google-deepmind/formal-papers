module

public import PaperLib.Combinatorics.StructuralDecomposition.PolyhedralSkeleton

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Necessity Direction of Steinitz's Polyhedral Realization Theorem

Proves that the $1$-skeleton of every convex $3$-polytope in $\mathbb{R}^3$ is
$3$-vertex-connected (Balinski's theorem) and topologically planar (via radial projection onto
$S^2$ followed by stereographic projection to $\mathbb{C}$).
-/

@[expose] public section

namespace SimpleGraph

section PolyhedralNecessity

open scoped RealInnerProductSpace Pointwise

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### 1. Finite Subspace Avoidance, Orthonormal Triples, Interior, and Translation -/

private lemma exists_notMem_finset_submodules {ι : Type*} (I : Finset ι)
    (M : ι → Submodule ℝ E3) (hM : ∀ i ∈ I, M i ≠ ⊤) :
    ∃ v : E3, ∀ i ∈ I, v ∉ M i := by
  classical
  induction I using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | @insert j S hjS ih =>
    obtain ⟨u, hu⟩ := ih fun i hi ↦ hM i (Finset.mem_insert_of_mem hi)
    by_cases huM : u ∈ M j
    · have hMne : M j ≠ ⊤ := hM j (Finset.mem_insert_self j S)
      have ⟨w, hwM⟩ : ∃ w : E3, w ∉ M j := by
        by_contra h
        push Not at h
        exact hMne (eq_top_iff.mpr fun x _ ↦ h x)
      let bad : Set ℝ := ⋃ i ∈ S, {t : ℝ | w + t • u ∈ M i}
      have hbad_fin : bad.Finite := by
        refine S.finite_toSet.biUnion fun i hi ↦ Set.Subsingleton.finite fun t₁ ht₁ t₂ ht₂ ↦ ?_
        by_contra hne
        have hsub : (t₁ - t₂) • u ∈ M i := by
          have := (M i).sub_mem ht₁ ht₂
          rwa [add_sub_add_left_eq_sub, ← sub_smul] at this
        have huN : u ∈ M i := by
          have := (M i).smul_mem (t₁ - t₂)⁻¹ hsub
          rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at this
        exact hu i hi huN
      obtain ⟨t, ht⟩ : (Set.univ \ bad).Nonempty :=
        (Set.infinite_univ.sdiff hbad_fin).nonempty
      refine ⟨w + t • u, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hiS
      · intro hmem
        have : w ∈ M i := by
          have := (M i).sub_mem hmem ((M i).smul_mem t huM)
          rwa [add_sub_cancel_right] at this
        exact hwM this
      · intro hmem
        exact ht.2 (Set.mem_biUnion hiS hmem)
    · refine ⟨u, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hiS
      · exact huM
      · exact hu i hiS

private lemma finrank_span_pair_le_two (a b : E3) :
    Module.finrank ℝ (Submodule.span ℝ ({a, b} : Set E3)) ≤ 2 := by
  let L : (Fin 2 → ℝ) →ₗ[ℝ] E3 :=
    { toFun := fun c ↦ c 0 • a + c 1 • b
      map_add' := fun c d ↦ by simp [add_smul]; abel
      map_smul' := fun r c ↦ by simp [smul_add, mul_smul] }
  have hle : Submodule.span ℝ ({a, b} : Set E3) ≤ LinearMap.range L := by
    refine Submodule.span_le.mpr ?_
    rintro x (rfl | rfl)
    · exact ⟨![1, 0], by simp [L]⟩
    · exact ⟨![0, 1], by simp [L]⟩
  calc Module.finrank ℝ (Submodule.span ℝ ({a, b} : Set E3))
      ≤ Module.finrank ℝ (LinearMap.range L) := Submodule.finrank_mono hle
    _ ≤ Module.finrank ℝ (Fin 2 → ℝ) := LinearMap.finrank_range_le L
    _ = 2 := by simp

private lemma exists_nonzero_orth_of_finrank_lt_three (U : Submodule ℝ E3)
    (hU : Module.finrank ℝ U < 3) : ∃ w : E3, w ≠ 0 ∧ ∀ x ∈ U, ⟪x, w⟫ = 0 := by
  have hne : Uᗮ ≠ ⊥ := by
    intro hbot
    have hsum := U.finrank_add_finrank_orthogonal
    rw [hbot, finrank_bot, add_zero, finrank_euclideanSpace_fin] at hsum
    omega
  obtain ⟨w, hwU, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨w, hw0, fun x hx ↦ (Submodule.mem_orthogonal U w).mp hwU x hx⟩

private lemma exists_orth_unit_triple (p₀ : E3) (hp₀ : ‖p₀‖ = 1) :
    ∃ e₀ e₁ : E3, ‖e₀‖ = 1 ∧ ‖e₁‖ = 1 ∧ ⟪e₀, p₀⟫ = 0 ∧ ⟪e₁, p₀⟫ = 0 ∧ ⟪e₁, e₀⟫ = 0 ∧
      (∀ x : E3, x = ⟪x, e₀⟫ • e₀ + ⟪x, e₁⟫ • e₁ + ⟪x, p₀⟫ • p₀) ∧
      (∀ x : E3, ‖x‖ ^ 2 = ⟪x, e₀⟫ ^ 2 + ⟪x, e₁⟫ ^ 2 + ⟪x, p₀⟫ ^ 2) := by
  have h1 : Module.finrank ℝ (Submodule.span ℝ ({p₀, p₀} : Set E3)) < 3 :=
    lt_of_le_of_lt (finrank_span_pair_le_two p₀ p₀) (by omega)
  obtain ⟨w₁, hw₁0, hw₁⟩ := exists_nonzero_orth_of_finrank_lt_three _ h1
  let e₀ : E3 := ‖w₁‖⁻¹ • w₁
  have he₀_norm : ‖e₀‖ = 1 := by
    simp [e₀, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₁0)]
  have he₀_p₀ : ⟪e₀, p₀⟫ = 0 := by
    rw [real_inner_comm]
    have hp := hw₁ p₀ (Submodule.subset_span (by simp))
    simp [e₀, inner_smul_right, hp]
  have h2 : Module.finrank ℝ (Submodule.span ℝ ({p₀, e₀} : Set E3)) < 3 :=
    lt_of_le_of_lt (finrank_span_pair_le_two p₀ e₀) (by omega)
  obtain ⟨w₂, hw₂0, hw₂⟩ := exists_nonzero_orth_of_finrank_lt_three _ h2
  let e₁ : E3 := ‖w₂‖⁻¹ • w₂
  have he₁_norm : ‖e₁‖ = 1 := by
    simp [e₁, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₂0)]
  have he₁_p₀ : ⟪e₁, p₀⟫ = 0 := by
    rw [real_inner_comm]
    have hp := hw₂ p₀ (Submodule.subset_span (by simp))
    simp [e₁, inner_smul_right, hp]
  have he₁_e₀ : ⟪e₁, e₀⟫ = 0 := by
    rw [real_inner_comm]
    have hp := hw₂ e₀ (Submodule.subset_span (by simp))
    simp [e₁, inner_smul_right, hp]
  have he₀_e₁ : ⟪e₀, e₁⟫ = 0 := by rw [real_inner_comm]; exact he₁_e₀
  have hp₀_e₀ : ⟪p₀, e₀⟫ = 0 := by rw [real_inner_comm]; exact he₀_p₀
  have hp₀_e₁ : ⟪p₀, e₁⟫ = 0 := by rw [real_inner_comm]; exact he₁_p₀
  let f : Fin 3 → E3 := fun i ↦ match i with
    | 0 => e₀
    | 1 => e₁
    | 2 => p₀
  have hli : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hinner : ∀ j : Fin 3, ⟪∑ k : Fin 3, g k • f k, f j⟫ = 0 := fun j ↦ by
      rw [hg, inner_zero_left]
    have h0 := hinner 0
    have h1' := hinner 1
    have h2' := hinner 2
    simp only [Fin.sum_univ_three, f, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, he₀_norm, he₁_norm, hp₀, one_pow, mul_one,
      he₀_p₀, he₁_p₀, he₁_e₀, he₀_e₁, hp₀_e₀, hp₀_e₁, mul_zero, add_zero, zero_add] at h0 h1' h2'
    fin_cases i
    · exact h0
    · exact h1'
    · exact h2'
  have hspan : Submodule.span ℝ (Set.range f) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_euclideanSpace_fin]
  let b : Module.Basis (Fin 3) ℝ E3 := Module.Basis.mk hli (le_of_eq hspan.symm)
  have hexp : ∀ x : E3, x = ⟪x, e₀⟫ • e₀ + ⟪x, e₁⟫ • e₁ + ⟪x, p₀⟫ • p₀ := by
    intro x
    have hx : x = ∑ k : Fin 3, b.repr x k • f k := by
      have := (b.sum_repr x).symm
      simpa [b] using this
    conv_rhs => rw [hx]
    conv_lhs => rw [hx]
    simp only [Fin.sum_univ_three, f, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, he₀_norm, he₁_norm, hp₀, one_pow, mul_one,
      he₀_p₀, he₁_p₀, he₁_e₀, he₀_e₁, hp₀_e₀, hp₀_e₁, mul_zero, add_zero, zero_add]
  have hnorm : ∀ x : E3, ‖x‖ ^ 2 = ⟪x, e₀⟫ ^ 2 + ⟪x, e₁⟫ ^ 2 + ⟪x, p₀⟫ ^ 2 := by
    intro x
    have hsq : ‖x‖ ^ 2 = ⟪x, x⟫ := (real_inner_self_eq_norm_sq x).symm
    conv_lhs => rw [hsq, hexp x]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, he₀_norm, he₁_norm, hp₀, one_pow,
      he₀_p₀, he₁_p₀, he₁_e₀, he₀_e₁, hp₀_e₀, hp₀_e₁]
    ring
  exact ⟨e₀, e₁, he₀_norm, he₁_norm, he₀_p₀, he₁_p₀, he₁_e₀, hexp, hnorm⟩

/-- Every convex $3$-polytope has a nonempty topological interior in $\mathbb{R}^3$. -/
theorem IsConvexThreePolytope.exists_mem_interior {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : IsConvexThreePolytope P) : ∃ o : EuclideanSpace ℝ (Fin 3), o ∈ interior P := by
  classical
  obtain ⟨x₀, hx₀⟩ := hP.nonempty
  have hspan_top : Submodule.span ℝ ((fun y ↦ y - x₀) '' P) = ⊤ := by
    have hdir : vectorSpan ℝ P = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rcases hP with ⟨_, _, hdim⟩
      rw [hdim, finrank_euclideanSpace_fin]
    rw [eq_top_iff, ← hdir, vectorSpan_def]
    refine Submodule.span_le.mpr ?_
    rintro v ⟨a, ha, b, hb, rfl⟩
    have h1 : a - x₀ ∈ Submodule.span ℝ ((fun y ↦ y - x₀) '' P) :=
      Submodule.subset_span ⟨a, ha, rfl⟩
    have h2 : b - x₀ ∈ Submodule.span ℝ ((fun y ↦ y - x₀) '' P) :=
      Submodule.subset_span ⟨b, hb, rfl⟩
    change a -ᵥ b ∈ Submodule.span ℝ ((fun y ↦ y - x₀) '' P)
    have heq : a -ᵥ b = (a - x₀) - (b - x₀) := by simp [vsub_eq_sub]
    rw [heq]
    exact Submodule.sub_mem _ h1 h2
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℝ ((fun y ↦ y - x₀) '' P)
  have hs_top : Submodule.span ℝ s = ⊤ := by rw [hs_span, hspan_top]
  have hs_card : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  have hs_fin : s.Finite := hs_li.finite
  let b_s : Module.Basis s ℝ E3 :=
    Module.Basis.mk hs_li (by rw [Subtype.range_coe, hs_top])
  have hcard_s : Fintype.card hs_fin.toFinset = 3 := by
    let : Fintype s := hs_fin.fintype
    have h1 := Module.finrank_eq_card_basis b_s
    rw [hs_card] at h1
    have h2 : Fintype.card s = Fintype.card hs_fin.toFinset :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ (Set.Finite.mem_toFinset hs_fin).symm)
    omega
  let e : Fin 3 ≃ s :=
    (Fintype.equivFinOfCardEq hcard_s).symm.trans
      (Equiv.subtypeEquivRight fun _ ↦ Set.Finite.mem_toFinset hs_fin)
  let b : Module.Basis (Fin 3) ℝ E3 := b_s.reindex e.symm
  have hb_mem : ∀ i : Fin 3, b i + x₀ ∈ P := fun i ↦ by
    have hbi : b i ∈ (fun y ↦ y - x₀) '' P := by
      have : b i = (e i : E3) := by simp [b, b_s]
      rw [this]
      exact hs_sub (e i).property
    rcases hbi with ⟨y, hy, hyEq⟩
    simpa [← hyEq] using hy
  let p : Fin 3 → E3 := fun i ↦ b i + x₀
  let o : E3 := (1 / 4 : ℝ) • x₀ + ∑ i : Fin 3, (1 / 4 : ℝ) • p i
  let L : E3 ≃L[ℝ] (Fin 3 → ℝ) := b.equivFun.toContinuousLinearEquiv
  let U : Set E3 := {y : E3 | (∀ i : Fin 3, 0 < L (y - x₀) i) ∧ ∑ i : Fin 3, L (y - x₀) i < 1}
  have hU_open : IsOpen U := by
    have hcont : Continuous (fun y : E3 ↦ L (y - x₀)) :=
      L.continuous.comp (continuous_id.sub continuous_const)
    have h1 : IsOpen {y : E3 | ∀ i : Fin 3, 0 < L (y - x₀) i} := by
      have : {y : E3 | ∀ i : Fin 3, 0 < L (y - x₀) i} =
          ⋂ i : Fin 3, (fun y ↦ L (y - x₀) i) ⁻¹' Set.Ioi 0 := by ext; simp
      rw [this]
      exact isOpen_iInter_of_finite fun i ↦
        isOpen_Ioi.preimage ((continuous_apply i).comp hcont)
    have h2 : IsOpen {y : E3 | ∑ i : Fin 3, L (y - x₀) i < 1} := by
      have hsum_cont : Continuous (fun y : E3 ↦ ∑ i : Fin 3, L (y - x₀) i) := by
        simp_rw [Fin.sum_univ_three]
        exact (((continuous_apply 0).comp hcont).add ((continuous_apply 1).comp hcont)).add
          ((continuous_apply 2).comp hcont)
      exact isOpen_Iio.preimage hsum_cont
    exact h1.inter h2
  have ho_sub : o - x₀ = ∑ i : Fin 3, (1 / 4 : ℝ) • b i := by
    simp only [o, p, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    rw [show (3 : ℝ) * (1 / 4 : ℝ) = 3 / 4 by norm_num]
    module
  have hLo : ∀ i : Fin 3, L (o - x₀) i = 1 / 4 := fun i ↦ by
    rw [ho_sub, map_sum]
    simp [L, b.equivFun_apply, Finsupp.single_apply]
  have hoU : o ∈ U := by
    refine ⟨fun i ↦ by rw [hLo i]; norm_num, ?_⟩
    simp only [hLo, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hUP : U ⊆ P := by
    intro y hy
    let c : Fin 3 → ℝ := fun i ↦ L (y - x₀) i
    have hy_eq : y - x₀ = ∑ i : Fin 3, c i • b i := by
      have := (b.sum_repr (y - x₀)).symm
      simpa [c, L, b.equivFun_apply] using this
    have hy_comb : y = (1 - ∑ i : Fin 3, c i) • x₀ + ∑ i : Fin 3, c i • p i := by
      have h1 : ∑ i : Fin 3, c i • p i = (∑ i : Fin 3, c i • b i) + (∑ i : Fin 3, c i) • x₀ := by
        simp [p, smul_add, Finset.sum_add_distrib, Finset.sum_smul]
      rw [h1, ← hy_eq]
      module
    let w : Fin 4 → ℝ := Fin.cons (1 - ∑ i : Fin 3, c i) c
    let q : Fin 4 → E3 := Fin.cons x₀ p
    have hw0 : ∀ j : Fin 4, 0 ≤ w j := by
      intro j
      refine Fin.cases ?_ (fun i ↦ le_of_lt (hy.1 i)) j
      simp [w]; linarith [hy.2]
    have hw1 : ∑ j : Fin 4, w j = 1 := by
      rw [Fin.sum_univ_succ]
      simp [w]
    have hqP : ∀ j : Fin 4, q j ∈ P := by
      intro j
      refine Fin.cases hx₀ hb_mem j
    have hy_sum : ∑ j : Fin 4, w j • q j = y := by
      rw [Fin.sum_univ_succ]
      simpa [w, q] using hy_comb.symm
    rw [← hy_sum]
    exact hP.convex.sum_mem (fun j _ ↦ hw0 j) hw1 (fun j _ ↦ hqP j)
  exact ⟨o, mem_interior.mpr ⟨U, hUP, hU_open, hoU⟩⟩

/-- Translation preserves `SimpleGraph.IsConvexThreePolytope`. -/
theorem IsConvexThreePolytope.translate {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : IsConvexThreePolytope P) (t : EuclideanSpace ℝ (Fin 3)) :
    IsConvexThreePolytope ((· + t) '' P) := by
  classical
  rcases hP with ⟨X, rfl, hdim⟩
  refine ⟨X.image (· + t), ?_, ?_⟩
  · have himg : ((X.image (· + t) : Finset E3) : Set E3) = (· + t) '' (X : Set E3) := by
      ext y; simp
    rw [himg]
    let f : E3 →ᵃ[ℝ] E3 := AffineMap.id ℝ E3 + AffineMap.const ℝ E3 t
    have hf : (f : E3 → E3) = (· + t) := by ext x; simp [f]
    rw [← hf, ← AffineMap.image_convexHull]
  · have hvs : vectorSpan ℝ ((· + t) '' convexHull ℝ (X : Set E3)) =
        vectorSpan ℝ (convexHull ℝ (X : Set E3)) := by
      have : (· + t) '' convexHull ℝ (X : Set E3) = t +ᵥ convexHull ℝ (X : Set E3) := by
        ext y
        simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
        exact ⟨fun ⟨z, hz, hy⟩ ↦ ⟨z, hz, by rw [add_comm, hy]⟩,
          fun ⟨z, hz, hy⟩ ↦ ⟨z, hz, by rw [add_comm, hy]⟩⟩
      rw [this, vectorSpan_vadd]
    rw [hvs, hdim]

private lemma isSupportingHyperplaneFace_translate_iff {P F : Set E3} {t : E3} :
    IsSupportingHyperplaneFace ((· + t) '' P) ((· + t) '' F) ↔
      IsSupportingHyperplaneFace P F := by
  constructor
  · rintro ⟨ℓ, c, hℓ, hle, hEq⟩
    refine ⟨ℓ, c - ℓ t, hℓ, fun x hx ↦ ?_, ?_⟩
    · have := hle (x + t) ⟨x, hx, rfl⟩
      rw [map_add] at this; linarith
    · ext x
      constructor
      · intro hxF
        have hmem : x + t ∈ (· + t) '' F := ⟨x, hxF, rfl⟩
        rw [hEq] at hmem
        rcases hmem with ⟨⟨y, hyP, hyEq⟩, hℓEq⟩
        have hxy : y = x := add_right_cancel hyEq
        rw [map_add] at hℓEq
        exact ⟨hxy ▸ hyP, by linarith⟩
      · rintro ⟨hxP, hℓEq⟩
        have hmem : x + t ∈ {y ∈ (· + t) '' P | ℓ y = c} :=
          ⟨⟨x, hxP, rfl⟩, by rw [map_add]; linarith⟩
        rw [← hEq] at hmem
        rcases hmem with ⟨y, hyF, hyEq⟩
        exact add_right_cancel hyEq ▸ hyF
  · rintro ⟨ℓ, c, hℓ, hle, hEq⟩
    refine ⟨ℓ, c + ℓ t, hℓ, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      rw [map_add]; linarith [hle x hx]
    · ext y
      constructor
      · rintro ⟨x, hxF, rfl⟩
        rw [hEq] at hxF
        exact ⟨⟨x, hxF.1, rfl⟩, by rw [map_add, hxF.2]⟩
      · rintro ⟨⟨x, hxP, rfl⟩, hℓEq⟩
        rw [map_add] at hℓEq
        refine ⟨x, ?_, rfl⟩
        rw [hEq]
        exact ⟨hxP, by linarith⟩

/-- Translation preserves and reflects polytope $0$-faces. -/
theorem isPolytopeZeroFace_translate_iff {P : Set (EuclideanSpace ℝ (Fin 3))}
    {v t : EuclideanSpace ℝ (Fin 3)} :
    IsPolytopeZeroFace ((· + t) '' P) (v + t) ↔ IsPolytopeZeroFace P v := by
  have : ({v + t} : Set E3) = (· + t) '' {v} := by ext; simp
  rw [isPolytopeZeroFace_iff, isPolytopeZeroFace_iff, this]
  exact isSupportingHyperplaneFace_translate_iff

/-- Translation preserves and reflects polytope $1$-faces. -/
theorem isPolytopeOneFace_translate_iff {P : Set (EuclideanSpace ℝ (Fin 3))}
    {u v t : EuclideanSpace ℝ (Fin 3)} :
    IsPolytopeOneFace ((· + t) '' P) (u + t) (v + t) ↔ IsPolytopeOneFace P u v := by
  have hseg : segment ℝ (u + t) (v + t) = (· + t) '' segment ℝ u v := by
    ext y
    constructor
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      refine ⟨a • u + b • v, ⟨a, b, ha, hb, hab, rfl⟩, ?_⟩
      calc (a • u + b • v) + t = (a • u + b • v) + (a + b) • t := by rw [hab, one_smul]
        _ = a • (u + t) + b • (v + t) := by module
    · rintro ⟨x, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩
      refine ⟨a, b, ha, hb, hab, ?_⟩
      calc a • (u + t) + b • (v + t) = (a • u + b • v) + (a + b) • t := by module
        _ = (a • u + b • v) + t := by rw [hab, one_smul]
  rw [isPolytopeOneFace_iff, isPolytopeOneFace_iff, hseg,
    isSupportingHyperplaneFace_translate_iff]
  constructor
  · rintro ⟨hne, h⟩; exact ⟨fun h' ↦ hne (by rw [h']), h⟩
  · rintro ⟨hne, h⟩; exact ⟨fun h' ↦ hne (add_right_cancel h'), h⟩

/-- Translation induces a graph isomorphism between polyhedral $1$-skeletons. -/
noncomputable def polytopeOneSkeletonTranslateIso (P : Set (EuclideanSpace ℝ (Fin 3)))
    (t : EuclideanSpace ℝ (Fin 3)) :
    polytopeOneSkeleton P ≃g polytopeOneSkeleton ((· + t) '' P) where
  toFun v := ⟨v.val + t, isPolytopeZeroFace_translate_iff.mpr v.property⟩
  invFun w := ⟨w.val - t, by
    have : (w.val - t) + t = w.val := sub_add_cancel w.val t
    exact isPolytopeZeroFace_translate_iff.mp (this.symm ▸ w.property)⟩
  left_inv v := by ext; simp
  right_inv w := by ext; simp
  map_rel_iff' := isPolytopeOneFace_translate_iff

/-! ### 2. Vertex-Figure Edge-Climbing and Balinski's Theorem -/

private lemma exists_adj_lt_of_lt_on_face {P : Set E3} (hP : IsConvexThreePolytope P)
    (ℓ₀ : StrongDual ℝ E3) (c₀ : ℝ) (hle : ∀ x ∈ P, ℓ₀ x ≤ c₀)
    {v : E3} (hv : IsPolytopeZeroFace P v) (hvF : ℓ₀ v = c₀)
    (ψ : StrongDual ℝ E3) (hnotmax : ∃ w : E3, IsPolytopeZeroFace P w ∧ ℓ₀ w = c₀ ∧ ψ v < ψ w) :
    ∃ u : E3, IsPolytopeZeroFace P u ∧ ℓ₀ u = c₀ ∧ IsPolytopeOneFace P v u ∧ ψ v < ψ u := by
  classical
  have hv_mem : v ∈ P := hv.mem
  let Z : Set E3 := {w | IsPolytopeZeroFace P w}
  have hZfin : Z.Finite := hP.finite_isPolytopeZeroFace
  let Zf : Finset E3 := hZfin.toFinset
  have hvZf : v ∈ Zf := (Set.Finite.mem_toFinset hZfin).mpr hv
  have hZcard : 4 ≤ Zf.card := by
    have h := four_le_ncard_zeroFaces_of_isConvexThreePolytope hP
    rwa [Set.ncard_eq_toFinset_card Z hZfin] at h
  obtain ⟨φ, cφ, _, hφle, hφEq⟩ := hv
  have hφv : φ v = cφ := by
    have : v ∈ ({x ∈ P | φ x = cφ} : Set E3) := hφEq ▸ Set.mem_singleton v
    exact this.2
  have hφ_lt : ∀ w ∈ Zf.erase v, φ w < φ v := fun w hw ↦ by
    have hwZ : IsPolytopeZeroFace P w :=
      (Set.Finite.mem_toFinset hZfin).mp (Finset.mem_of_mem_erase hw)
    have hne : w ≠ v := Finset.ne_of_mem_erase hw
    refine lt_of_le_of_ne (hφv ▸ hφle w hwZ.mem) fun heq ↦ hne ?_
    have : w ∈ ({x ∈ P | φ x = cφ} : Set E3) := ⟨hwZ.mem, heq.trans hφv⟩
    rw [← hφEq] at this
    exact Set.mem_singleton_iff.mp this
  let Z' : Finset E3 := Zf.erase v
  have hZ'ne : Z'.Nonempty := by
    have : 3 ≤ Z'.card := by rw [Finset.card_erase_of_mem hvZf]; omega
    exact Finset.card_pos.mp (by omega)
  let δ : ℝ := (Z'.image (fun w ↦ φ v - φ w)).min' (hZ'ne.image (fun w ↦ φ v - φ w))
  have hδ_pos : 0 < δ := by
    obtain ⟨w, hw, hEq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hZ'ne.image (fun w ↦ φ v - φ w)))
    dsimp only [δ]; rw [← hEq]; linarith [hφ_lt w hw]
  have hδ_le : ∀ w ∈ Z', δ ≤ φ v - φ w := fun w hw ↦
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ hw)
  let q : E3 → E3 := fun w ↦ v + (δ / (φ v - φ w)) • (w - v)
  have hq_φ : ∀ w ∈ Z', φ (q w) = φ v - δ := fun w hw ↦ by
    have hpos : 0 < φ v - φ w := sub_pos.mpr (hφ_lt w hw)
    simp only [q, map_add, map_smul, map_sub, smul_eq_mul]
    have hne : φ v - φ w ≠ 0 := hpos.ne'
    field_simp [hne]
    ring
  have hq_memP : ∀ w ∈ Z', q w ∈ P := fun w hw ↦ by
    have hpos : 0 < φ v - φ w := sub_pos.mpr (hφ_lt w hw)
    have ht0 : 0 ≤ δ / (φ v - φ w) := le_of_lt (div_pos hδ_pos hpos)
    have ht1 : δ / (φ v - φ w) ≤ 1 := (div_le_one hpos).mpr (hδ_le w hw)
    have hwP : w ∈ P := ((Set.Finite.mem_toFinset hZfin).mp (Finset.mem_of_mem_erase hw)).mem
    have hcomb : q w = (1 - δ / (φ v - φ w)) • v + (δ / (φ v - φ w)) • w := by
      simp only [q]; module
    rw [hcomb]
    exact hP.convex hv_mem hwP (by linarith) ht0 (by ring)
  have hq_inj : Set.InjOn q (Z' : Set E3) := by
    intro w₁ hw₁ w₂ hw₂ hEq
    rw [Finset.mem_coe] at hw₁ hw₂
    have hpos₁ : 0 < φ v - φ w₁ := sub_pos.mpr (hφ_lt w₁ hw₁)
    have hpos₂ : 0 < φ v - φ w₂ := sub_pos.mpr (hφ_lt w₂ hw₂)
    set t₁ := δ / (φ v - φ w₁)
    set t₂ := δ / (φ v - φ w₂)
    have ht₁ : 0 < t₁ := div_pos hδ_pos hpos₁
    have ht₂ : 0 < t₂ := div_pos hδ_pos hpos₂
    have hvec : t₁ • (w₁ - v) = t₂ • (w₂ - v) := add_left_cancel hEq
    have hw₁_ext : w₁ ∈ P.extremePoints ℝ :=
      ((Set.Finite.mem_toFinset hZfin).mp (Finset.mem_of_mem_erase hw₁)).mem_extremePoints
    have hw₂_ext : w₂ ∈ P.extremePoints ℝ :=
      ((Set.Finite.mem_toFinset hZfin).mp (Finset.mem_of_mem_erase hw₂)).mem_extremePoints
    rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
    · exfalso
      have hcomb : w₂ = (1 - t₁ / t₂) • v + (t₁ / t₂) • w₁ := by
        have h1 : w₂ - v = (t₁ / t₂) • (w₁ - v) := by
          rw [div_eq_inv_mul, mul_smul, hvec, inv_smul_smul₀ ht₂.ne']
        calc w₂ = v + (w₂ - v) := by abel
          _ = v + (t₁ / t₂) • (w₁ - v) := by rw [h1]
          _ = (1 - t₁ / t₂) • v + (t₁ / t₂) • w₁ := by module
      have hopen : w₂ ∈ openSegment ℝ v w₁ := by
        refine ⟨1 - t₁ / t₂, t₁ / t₂, ?_, div_pos ht₁ ht₂, by ring, hcomb.symm⟩
        have : t₁ / t₂ < 1 := (div_lt_one ht₂).mpr hlt
        linarith
      exact (Finset.ne_of_mem_erase hw₂) (hw₂_ext.2 hv_mem hw₁_ext.1 hopen).symm
    · have hsub : w₁ - v = w₂ - v := smul_right_injective E3 ht₁.ne' (by rwa [← heq] at hvec)
      exact sub_left_injective hsub
    · exfalso
      have hcomb : w₁ = (1 - t₂ / t₁) • v + (t₂ / t₁) • w₂ := by
        have h1 : w₁ - v = (t₂ / t₁) • (w₂ - v) := by
          rw [div_eq_inv_mul, mul_smul, ← hvec, inv_smul_smul₀ ht₁.ne']
        calc w₁ = v + (w₁ - v) := by abel
          _ = v + (t₂ / t₁) • (w₂ - v) := by rw [h1]
          _ = (1 - t₂ / t₁) • v + (t₂ / t₁) • w₂ := by module
      have hopen : w₁ ∈ openSegment ℝ v w₂ := by
        refine ⟨1 - t₂ / t₁, t₂ / t₁, ?_, div_pos ht₂ ht₁, by ring, hcomb.symm⟩
        have : t₂ / t₁ < 1 := (div_lt_one ht₁).mpr hgt
        linarith
      exact (Finset.ne_of_mem_erase hw₁) (hw₁_ext.2 hv_mem hw₂_ext.1 hopen).symm
  -- Define slice polytope Qv and its face Fv
  let Sf : Finset E3 := Z'.image q
  let Qv : Set E3 := convexHull ℝ (Sf : Set E3)
  have hQv_sub : Qv ⊆ P := convexHull_min (fun x hx ↦ by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact hq_memP w hw) hP.convex
  let Fv : Set E3 := Qv ∩ {y : E3 | ℓ₀ y = c₀}
  have hFv_ext : IsExtreme ℝ Qv Fv := by
    have hExp : IsExposed ℝ Qv Fv := by
      rintro ⟨y₀, hy₀Q, hy₀c⟩
      refine ⟨ℓ₀, ?_⟩
      ext y
      simp only [Fv, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨hyQ, hyc⟩ ↦ ⟨hyQ, fun z hzQ ↦ (hle z (hQv_sub hzQ)).trans_eq hyc.symm⟩,
        fun ⟨hyQ, hmax⟩ ↦ ⟨hyQ, le_antisymm (hle y (hQv_sub hyQ)) (hy₀c ▸ hmax y₀ hy₀Q)⟩⟩
    exact hExp.isExtreme
  obtain ⟨w₀, hw₀Z, hw₀F, hw₀ψ⟩ := hnotmax
  have hw₀Z' : w₀ ∈ Z' := Finset.mem_erase.mpr
    ⟨fun h ↦ lt_irrefl _ (h ▸ hw₀ψ), (Set.Finite.mem_toFinset hZfin).mpr hw₀Z⟩
  have hqw₀_Fv : q w₀ ∈ Fv := by
    refine ⟨subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem q hw₀Z')), ?_⟩
    simp [q, hvF, hw₀F]
  have hqw₀_ψ : ψ v < ψ (q w₀) := by
    have hpos : 0 < δ / (φ v - φ w₀) := div_pos hδ_pos (sub_pos.mpr (hφ_lt w₀ hw₀Z'))
    simp only [q, map_add, map_smul, map_sub, smul_eq_mul]
    nlinarith
  have hFv_comp : IsCompact Fv := by
    have hQv_comp : IsCompact Qv := Sf.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
    exact hQv_comp.inter_right (isClosed_eq ℓ₀.continuous continuous_const)
  have hFv_conv : Convex ℝ Fv := by
    refine (convex_convexHull ℝ _).inter ?_
    intro x hx y hy a b _ _ hab
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hx, hy, ← add_mul, hab, one_mul]
  obtain ⟨ymax, hymax_Fv, hymax_max⟩ :=
    hFv_comp.exists_isMaxOn ⟨q w₀, hqw₀_Fv⟩ ψ.continuous.continuousOn
  let M : Set E3 := Fv ∩ {y : E3 | ψ y = ψ ymax}
  have hM_ne : M.Nonempty := ⟨ymax, hymax_Fv, rfl⟩
  have hM_comp : IsCompact M :=
    hFv_comp.inter_right (isClosed_eq ψ.continuous continuous_const)
  have hM_conv : Convex ℝ M := by
    refine hFv_conv.inter ?_
    intro x hx y hy a b _ _ hab
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hx, hy, ← add_mul, hab, one_mul]
  have hM_ext : IsExtreme ℝ Fv M := by
    have hExp : IsExposed ℝ Fv M := by
      rintro ⟨y₀, hy₀F, hy₀ψ⟩
      refine ⟨ψ, ?_⟩
      ext y
      simp only [M, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨hyF, hyψ⟩ ↦ ⟨hyF, fun z hzF ↦ (hymax_max hzF).trans_eq hyψ.symm⟩,
        fun ⟨hyF, hmax⟩ ↦ ⟨hyF, le_antisymm (hymax_max hyF) (hy₀ψ ▸ hmax y₀ hy₀F)⟩⟩
    exact hExp.isExtreme
  have hM_extPt_ne : (M.extremePoints ℝ).Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hcl := closure_convexHull_extremePoints hM_comp hM_conv
    rw [hne, convexHull_empty, closure_empty] at hcl
    exact Set.not_nonempty_empty (hcl ▸ hM_ne)
  obtain ⟨yStar, hyStar_M⟩ := hM_extPt_ne
  have hyStar_Qv : yStar ∈ Qv.extremePoints ℝ :=
    isExtreme_singleton.mp ((hFv_ext.trans hM_ext).trans (isExtreme_singleton.mpr hyStar_M))
  have hyStar_Sf : yStar ∈ Sf := extremePoints_convexHull_subset hyStar_Qv
  obtain ⟨u, huZ', huEq⟩ := Finset.mem_image.mp hyStar_Sf
  have huZ : IsPolytopeZeroFace P u :=
    (Set.Finite.mem_toFinset hZfin).mp (Finset.mem_of_mem_erase huZ')
  have hu_ne : v ≠ u := (Finset.ne_of_mem_erase huZ').symm
  have hqu_M : q u ∈ M := huEq ▸ hyStar_M.1
  have huF : ℓ₀ u = c₀ := by
    have h1 : ℓ₀ (q u) = c₀ := hqu_M.1.2
    have hpos : 0 < δ / (φ v - φ u) := div_pos hδ_pos (sub_pos.mpr (hφ_lt u huZ'))
    simp only [q, map_add, map_smul, map_sub, smul_eq_mul, hvF] at h1
    have hmul : δ / (φ v - φ u) * (ℓ₀ u - c₀) = 0 := by linarith
    have hsub := (mul_eq_zero.mp hmul).resolve_left hpos.ne'
    linarith
  have huψ : ψ v < ψ u := by
    have h1 : ψ (q w₀) ≤ ψ (q u) := by
      have hle' : ψ (q w₀) ≤ ψ ymax := hymax_max hqw₀_Fv
      have heq' : ψ (q u) = ψ ymax := hqu_M.2
      linarith
    have hlt : ψ v < ψ (q u) := lt_of_lt_of_le hqw₀_ψ h1
    have hpos : 0 < δ / (φ v - φ u) := div_pos hδ_pos (sub_pos.mpr (hφ_lt u huZ'))
    simp only [q, map_add, map_smul, map_sub, smul_eq_mul] at hlt
    nlinarith
  -- Now prove IsPolytopeOneFace P v u from q u ∈ Qv.extremePoints ℝ
  have hqu_ext : q u ∈ Qv.extremePoints ℝ := huEq ▸ hyStar_Qv
  have hSdiff : Convex ℝ (Qv \ {q u}) :=
    (isExtreme_singleton.mpr hqu_ext).convex_sdiff (convex_convexHull ℝ _)
  let R : Set E3 := convexHull ℝ ((Sf.erase (q u) : Finset E3) : Set E3)
  have hRsub : R ⊆ Qv \ {q u} :=
    convexHull_min (fun x hx ↦ by
      rw [Finset.mem_coe, Finset.mem_erase] at hx
      exact ⟨subset_convexHull ℝ _ (Finset.mem_coe.mpr hx.2), hx.1⟩) hSdiff
  have hqu_notMem_R : q u ∉ R := fun h ↦ (hRsub h).2 rfl
  obtain ⟨η, μ, hltR, hltqu⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    ((Sf.erase (q u)).finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed hqu_notMem_R
  have hη_lt : ∀ w ∈ Z', w ≠ u → η (q w) < η (q u) := fun w hw hwu ↦ by
    have hqne : q w ≠ q u := fun h ↦ hwu (hq_inj hw huZ' h)
    have hmem : q w ∈ R := subset_convexHull ℝ _
      (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hqne, Finset.mem_image_of_mem q hw⟩))
    exact lt_trans (hltR (q w) hmem) hltqu
  let a : ℝ := (η (q u) - η v) / δ
  let η' : StrongDual ℝ E3 := η + a • φ
  have hη'_qu : η' (q u) = η' v := by
    simp only [η', add_apply, smul_apply, smul_eq_mul, hq_φ u huZ', a]
    have hδne : δ ≠ 0 := hδ_pos.ne'
    field_simp [hδne]
    ring
  have hη'_u : η' u = η' v := by
    have hpos : 0 < δ / (φ v - φ u) := div_pos hδ_pos (sub_pos.mpr (hφ_lt u huZ'))
    have h1 : η' (q u) - η' v = (δ / (φ v - φ u)) * (η' u - η' v) := by
      simp only [q, map_add, map_smul, map_sub, smul_eq_mul]; ring
    rw [hη'_qu, sub_self] at h1
    have hsub := (mul_eq_zero.mp h1.symm).resolve_left hpos.ne'
    linarith
  have hη'_lt_other : ∀ w ∈ Zf, w ≠ v → w ≠ u → η' w < η' v := fun w hw hwv hwu ↦ by
    have hwZ' : w ∈ Z' := Finset.mem_erase.mpr ⟨hwv, hw⟩
    have hlt_q : η' (q w) < η' (q u) := by
      simp only [η', add_apply, smul_apply, smul_eq_mul, hq_φ w hwZ', hq_φ u huZ']
      linarith [hη_lt w hwZ' hwu]
    rw [hη'_qu] at hlt_q
    have hpos : 0 < δ / (φ v - φ w) := div_pos hδ_pos (sub_pos.mpr (hφ_lt w hwZ'))
    have h1 : η' (q w) - η' v = (δ / (φ v - φ w)) * (η' w - η' v) := by
      simp only [q, map_add, map_smul, map_sub, smul_eq_mul]; ring
    nlinarith
  have hη'_le_Zf : ∀ w ∈ Zf, η' w ≤ η' v := fun w hw ↦ by
    by_cases hwv : w = v
    · exact hwv ▸ le_rfl
    · by_cases hwu : w = u
      · exact hwu ▸ le_of_eq hη'_u
      · exact le_of_lt (hη'_lt_other w hw hwv hwu)
  have hother_exists : ∃ w ∈ Zf, w ≠ v ∧ w ≠ u := by
    have hcard_er : ((Zf.erase v).erase u).card ≥ 2 := by
      rw [Finset.card_erase_of_mem huZ', Finset.card_erase_of_mem hvZf]; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < ((Zf.erase v).erase u).card)
    exact ⟨w, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw),
      Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw), Finset.ne_of_mem_erase hw⟩
  have hη'_ne : η' ≠ 0 := by
    intro h0
    obtain ⟨w, hw, hwv, hwu⟩ := hother_exists
    have hlt := hη'_lt_other w hw hwv hwu
    rw [h0] at hlt
    simp at hlt
  have hPeq : P = convexHull ℝ (Zf : Set E3) := by
    simpa [Zf, Z] using hP.convexHull_zeroFaces_eq.symm
  have hη'_leP : ∀ x ∈ P, η' x ≤ η' v := by
    rw [hPeq]
    exact convexHull_min (fun w hw ↦ hη'_le_Zf w hw) (convex_halfSpace_le η'.isLinear (η' v))
  have hone : IsPolytopeOneFace P v u := by
    refine ⟨hu_ne, η', η' v, hη'_ne, hη'_leP, ?_⟩
    ext y
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      refine ⟨hP.convex hv_mem huZ.mem ha hb hab, ?_⟩
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hη'_u, ← add_mul, hab, one_mul]
    · rintro ⟨hyP, hyEq⟩
      rw [hPeq] at hyP
      obtain ⟨w, hw0, hw1, hwy⟩ := Finset.mem_convexHull'.mp hyP
      have hdiff : ∑ x ∈ Zf, w x * (η' v - η' x) = 0 := by
        have hmap : η' y = ∑ x ∈ Zf, w x * η' x := by
          rw [← hwy, map_sum]
          exact Finset.sum_congr rfl fun x _ ↦ by rw [map_smul, smul_eq_mul]
        calc ∑ x ∈ Zf, w x * (η' v - η' x)
            = (∑ x ∈ Zf, w x) * η' v - ∑ x ∈ Zf, w x * η' x := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = 0 := by rw [hw1, one_mul, ← hmap, hyEq, sub_self]
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun x hx ↦
        mul_nonneg (hw0 x hx) (sub_nonneg.mpr (hη'_le_Zf x hx))).mp hdiff
      have hw_zero : ∀ x ∈ Zf, x ≠ v → x ≠ u → w x = 0 := fun x hx hxv hxu ↦
        (mul_eq_zero.mp (hterm x hx)).resolve_right
          (sub_pos.mpr (hη'_lt_other x hx hxv hxu)).ne'
      have huZf : u ∈ Zf := Finset.mem_of_mem_erase huZ'
      have hsum1 : w v + w u = 1 := by
        rw [← hw1, ← Finset.add_sum_erase Zf w hvZf,
          ← Finset.add_sum_erase (Zf.erase v) w huZ',
          Finset.sum_eq_zero fun x hx ↦
            hw_zero x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
              (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx),
          add_zero]
      have hsumy : w v • v + w u • u = y := by
        rw [← hwy, ← Finset.add_sum_erase Zf (fun x ↦ w x • x) hvZf,
          ← Finset.add_sum_erase (Zf.erase v) (fun x ↦ w x • x) huZ',
          Finset.sum_eq_zero fun x hx ↦ by
            rw [hw_zero x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
              (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx),
              zero_smul],
          add_zero]
      exact ⟨w v, w u, hw0 v hvZf, hw0 u huZf, hsum1, hsumy⟩
  exact ⟨u, huZ, huF, hone, huψ⟩

private lemma exists_injective_functional_on_finset (X : Finset E3) :
    ∃ ψ : StrongDual ℝ E3, Set.InjOn ψ (X : Set E3) := by
  classical
  let pairs : Finset (E3 × E3) := (X ×ˢ X).filter fun p ↦ p.1 ≠ p.2
  have hproper : ∀ p ∈ pairs, (ℝ ∙ (p.1 - p.2))ᗮ ≠ ⊤ := by
    intro p hp htop
    have hne : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr (Finset.mem_filter.mp hp).2
    have hmem : p.1 - p.2 ∈ (ℝ ∙ (p.1 - p.2))ᗮ := htop ▸ Submodule.mem_top
    have h0 : ⟪p.1 - p.2, p.1 - p.2⟫ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hmem _ (Submodule.subset_span (Set.mem_singleton _))
    exact hne (inner_self_eq_zero.mp h0)
  obtain ⟨w, hw⟩ := exists_notMem_finset_submodules pairs (fun p ↦ (ℝ ∙ (p.1 - p.2))ᗮ) hproper
  refine ⟨innerSL ℝ w, fun x hx y hy hEq ↦ ?_⟩
  by_contra hxy
  have hp : (x, y) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩
  apply hw (x, y) hp
  rw [Submodule.mem_orthogonal]
  intro z hz
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
  rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm]
  have h0 : ⟪w, x - y⟫ = 0 := by
    rw [inner_sub_right]
    exact sub_eq_zero.mpr hEq
  rw [h0, mul_zero]

private lemma reachable_in_face {P : Set E3} (hP : IsConvexThreePolytope P)
    (ℓ₀ : StrongDual ℝ E3) (c₀ : ℝ) (hle : ∀ x ∈ P, ℓ₀ x ≤ c₀)
    {u v : {w : E3 // IsPolytopeZeroFace P w}} (hu : ℓ₀ u.val = c₀) (hv : ℓ₀ v.val = c₀) :
    ((polytopeOneSkeleton P).induce {w | ℓ₀ w.val = c₀}).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  classical
  let Z : Set E3 := {w | IsPolytopeZeroFace P w}
  have hZfin : Z.Finite := hP.finite_isPolytopeZeroFace
  let Zf : Finset E3 := hZfin.toFinset
  let Ff : Finset E3 := Zf.filter fun w ↦ ℓ₀ w = c₀
  obtain ⟨ψ, hψ_inj⟩ := exists_injective_functional_on_finset Zf
  have hFf_ne : Ff.Nonempty :=
    ⟨u.val, Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset hZfin).mpr u.property, hu⟩⟩
  obtain ⟨vmax, hvmax_mem, hvmax_max⟩ := Finset.exists_max_image Ff ψ hFf_ne
  have hvmax_Z : IsPolytopeZeroFace P vmax :=
    (Set.Finite.mem_toFinset hZfin).mp (Finset.mem_filter.mp hvmax_mem).1
  have hvmax_F : ℓ₀ vmax = c₀ := (Finset.mem_filter.mp hvmax_mem).2
  let target : {w : {x : E3 // IsPolytopeZeroFace P x} // ℓ₀ w.val = c₀} :=
    ⟨⟨vmax, hvmax_Z⟩, hvmax_F⟩
  have hreach_max : ∀ n : ℕ, ∀ w : {x : {y : E3 // IsPolytopeZeroFace P y} // ℓ₀ x.val = c₀},
      (Ff.filter fun z ↦ ψ w.val.val < ψ z).card ≤ n →
        ((polytopeOneSkeleton P).induce {x | ℓ₀ x.val = c₀}).Reachable w target := by
    intro n
    induction n with
    | zero =>
      intro w hcard
      have hemp : (Ff.filter fun z ↦ ψ w.val.val < ψ z) = ∅ :=
        Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      have hw_ge : ψ vmax ≤ ψ w.val.val := by
        by_contra hlt
        push Not at hlt
        have hmem : vmax ∈ Ff.filter fun z ↦ ψ w.val.val < ψ z :=
          Finset.mem_filter.mpr ⟨hvmax_mem, hlt⟩
        rw [hemp] at hmem
        exact Finset.notMem_empty _ hmem
      have hw_Ff : w.val.val ∈ Ff :=
        Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset hZfin).mpr w.val.property, w.property⟩
      have hψ_eq : ψ w.val.val = ψ vmax := le_antisymm (hvmax_max w.val.val hw_Ff) hw_ge
      have hval_eq : w.val.val = vmax :=
        hψ_inj ((Set.Finite.mem_toFinset hZfin).mpr w.val.property)
          ((Set.Finite.mem_toFinset hZfin).mpr hvmax_Z) hψ_eq
      have : w = target := Subtype.ext (Subtype.ext hval_eq)
      rw [this]
    | succ n ih =>
      intro w hcard
      by_cases hlt : ψ w.val.val < ψ vmax
      · obtain ⟨u', hu'Z, hu'F, hu'adj, hu'ψ⟩ :=
          exists_adj_lt_of_lt_on_face hP ℓ₀ c₀ hle w.val.property w.property ψ ⟨vmax, hvmax_Z,
              hvmax_F, hlt⟩
        let w' : {x : {y : E3 // IsPolytopeZeroFace P y} // ℓ₀ x.val = c₀} :=
          ⟨⟨u', hu'Z⟩, hu'F⟩
        have hss : (Ff.filter fun z ↦ ψ w'.val.val < ψ z) ⊂
            (Ff.filter fun z ↦ ψ w.val.val < ψ z) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun z hz ↦ ?_, fun hEq ↦ ?_⟩
          · rw [Finset.mem_filter] at hz ⊢
            exact ⟨hz.1, lt_trans hu'ψ hz.2⟩
          · have hmem : u' ∈ Ff.filter fun z ↦ ψ w.val.val < ψ z :=
              Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset hZfin).mpr hu'Z, hu'F⟩, hu'ψ⟩
            rw [← hEq, Finset.mem_filter] at hmem
            exact lt_irrefl _ hmem.2
        have hcard' : (Ff.filter fun z ↦ ψ w'.val.val < ψ z).card ≤ n :=
          Nat.lt_succ_iff.mp (lt_of_lt_of_le (Finset.card_lt_card hss) hcard)
        have hadj : ((polytopeOneSkeleton P).induce {x | ℓ₀ x.val = c₀}).Adj w w' := hu'adj
        exact hadj.reachable.trans (ih w' hcard')
      · push Not at hlt
        have hw_Ff : w.val.val ∈ Ff :=
          Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset hZfin).mpr w.val.property, w.property⟩
        have hψ_eq : ψ w.val.val = ψ vmax := le_antisymm (hvmax_max w.val.val hw_Ff) hlt
        have hval_eq : w.val.val = vmax :=
          hψ_inj ((Set.Finite.mem_toFinset hZfin).mpr w.val.property)
            ((Set.Finite.mem_toFinset hZfin).mpr hvmax_Z) hψ_eq
        have : w = target := Subtype.ext (Subtype.ext hval_eq)
        rw [this]
  exact (hreach_max _ ⟨u, hu⟩ le_rfl).trans (hreach_max _ ⟨v, hv⟩ le_rfl).symm

/-- **Balinski's Theorem** in dimension $3$: the $1$-skeleton of every convex $3$-polytope is
$3$-vertex-connected. -/
theorem IsConvexThreePolytope.isVertexConnected_three {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : IsConvexThreePolytope P) : (polytopeOneSkeleton P).IsVertexConnected 3 := by
  classical
  let V := {v : E3 // IsPolytopeZeroFace P v}
  have hZfin : {v : E3 | IsPolytopeZeroFace P v}.Finite := hP.finite_isPolytopeZeroFace
  let : Fintype V := hZfin.fintype
  have hcard4 : 4 ≤ Fintype.card V := by
    have h := four_le_ncard_zeroFaces_of_isConvexThreePolytope hP
    rw [Set.ncard_eq_toFinset_card _ hZfin] at h
    have hEq : hZfin.toFinset.card = Fintype.card V :=
      Set.Finite.card_toFinset hZfin
    omega
  rw [isVertexConnected_iff]
  refine ⟨?_, ?_⟩
  · rw [ENat.card_eq_coe_fintype_card]
    exact_mod_cast hcard4
  · intro S hS
    have hSfin : S.Finite := Set.toFinite S
    have hScard : S.ncard ≤ 2 := by
      have : S.encard < 3 := hS
      rw [← hSfin.cast_ncard_eq] at this
      have : S.ncard < 3 := by exact_mod_cast this
      omega
    have hcompl_ne : Sᶜ.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
      have hEq : S.ncard = Fintype.card V := by rw [hemp, Set.ncard_univ, Nat.card_eq_fintype_card]
      omega
    obtain ⟨v₀, hv₀⟩ := hcompl_ne
    -- Build a nonzero functional constant on S ∪ {v₀}
    let U : Submodule ℝ E3 := Submodule.span ℝ ((fun x : V ↦ x.val - v₀.val) '' S)
    have hUdim : Module.finrank ℝ U < 3 := by
      have hcard_img : ((fun x : V ↦ x.val - v₀.val) '' S).ncard ≤ 2 :=
        (Set.ncard_image_le hSfin).trans hScard
      have hfin_img : ((fun x : V ↦ x.val - v₀.val) '' S).Finite := hSfin.image _
      have hle : Module.finrank ℝ U ≤ hfin_img.toFinset.card := by
        have := finrank_span_le_card (R := ℝ) ((fun x : V ↦ x.val - v₀.val) '' S)
        simpa [U, Nat.card_eq_fintype_card, Set.Finite.card_toFinset] using this
      rw [← Set.ncard_eq_toFinset_card _ hfin_img] at hle
      omega
    obtain ⟨w₀, hw₀ne, hw₀orth⟩ := exists_nonzero_orth_of_finrank_lt_three U hUdim
    let ℓ₁ : StrongDual ℝ E3 := innerSL ℝ w₀
    have hℓ₁_ne : ℓ₁ ≠ 0 := by
      intro h0
      have h1 : ℓ₁ w₀ = 0 := by rw [h0]; rfl
      exact hw₀ne (inner_self_eq_zero.mp h1)
    have hℓ₁_S : ∀ s ∈ S, ℓ₁ s.val = ℓ₁ v₀.val := fun s hs ↦ by
      have h0 : ⟪s.val - v₀.val, w₀⟫ = 0 :=
        hw₀orth (s.val - v₀.val) (Submodule.subset_span ⟨s, hs, rfl⟩)
      rw [real_inner_comm, inner_sub_right] at h0
      exact sub_eq_zero.mp h0
    -- Since ℓ₁ ≠ 0 and affineSpan ℝ P = ⊤, ℓ₁ is not constant on vertices
    have hnotconst : ∃ u : V, ℓ₁ u.val ≠ ℓ₁ v₀.val := by
      by_contra hall
      push Not at hall
      have hconstP : ∀ x ∈ P, ℓ₁ x = ℓ₁ v₀.val := by
        intro x hx
        have hx' : x ∈ convexHull ℝ {v : E3 | IsPolytopeZeroFace P v} := by
          rwa [hP.convexHull_zeroFaces_eq]
        refine convexHull_min (t := {y : E3 | ℓ₁ y = ℓ₁ v₀.val}) (fun z hz ↦ hall ⟨z, hz⟩) ?_ hx'
        intro a ha b hb r s _ _ hrs
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ha, hb, ← add_mul, hrs, one_mul]
      have hzero_vs : vectorSpan ℝ P ≤ LinearMap.ker ℓ₁.toLinearMap := by
        rw [vectorSpan_def]
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨a, ha, b, hb, rfl⟩
        change ℓ₁ (a - b) = 0
        rw [map_sub, hconstP a ha, hconstP b hb, sub_self]
      have hvs_top : vectorSpan ℝ P = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rcases hP with ⟨_, _, hdim⟩
        rw [hdim, finrank_euclideanSpace_fin]
      apply hℓ₁_ne
      ext y
      exact hzero_vs (hvs_top ▸ Submodule.mem_top)
    obtain ⟨u_nc, hu_nc⟩ := hnotconst
    -- Pick sign of ℓ so that max ℓ > ℓ v₀
    let ℓ : StrongDual ℝ E3 := if ℓ₁ v₀.val < ℓ₁ u_nc.val then ℓ₁ else -ℓ₁
    have hℓ_S : ∀ s ∈ S, ℓ s.val = ℓ v₀.val := fun s hs ↦ by
      dsimp [ℓ]; split_ifs
      · exact hℓ₁_S s hs
      · simp [hℓ₁_S s hs]
    have hℓ_gt : ∃ u : V, ℓ v₀.val < ℓ u.val := by
      dsimp [ℓ]
      split_ifs with hlt
      · exact ⟨u_nc, hlt⟩
      · refine ⟨u_nc, ?_⟩
        have hlt' : ℓ₁ u_nc.val < ℓ₁ v₀.val := lt_of_le_of_ne (not_lt.mp hlt) hu_nc
        simp; linarith
    -- Helper: climbing along any functional ψ with ψ(s) = ψ(v₀) for s ∈ S
    have hclimb : ∀ (ψ : StrongDual ℝ E3), (∀ s ∈ S, ψ s.val = ψ v₀.val) →
        (∃ u : V, ψ v₀.val < ψ u.val) →
          ∃ vmax : {x : V // x ∈ Sᶜ}, ∀ (v : {x : V // x ∈ Sᶜ}), ψ v₀.val ≤ ψ v.val.val →
            ((polytopeOneSkeleton P).induce Sᶜ).Reachable v vmax := by
      intro ψ hψS ⟨u₁, hu₁⟩
      obtain ⟨vmax, _, hvmax_max⟩ :=
        Finset.exists_max_image (Finset.univ : Finset V) (fun z ↦ ψ z.val) ⟨v₀, Finset.mem_univ _⟩
      have hvmax_gt : ψ v₀.val < ψ vmax.val := lt_of_lt_of_le hu₁ (hvmax_max u₁ (Finset.mem_univ _))
      have hvmax_c : vmax ∈ Sᶜ := fun hm ↦ by linarith [hψS vmax hm]
      have hψleP : ∀ x ∈ P, ψ x ≤ ψ vmax.val := by
        intro x hx
        have hx' : x ∈ convexHull ℝ {v : E3 | IsPolytopeZeroFace P v} := by
          rwa [hP.convexHull_zeroFaces_eq]
        exact convexHull_min (fun z hz ↦ hvmax_max ⟨z, hz⟩ (Finset.mem_univ _))
          (convex_halfSpace_le ψ.isLinear (ψ vmax.val)) hx'
      have hface_reach : ∀ (w : V) (hw : ψ w.val = ψ vmax.val),
          ((polytopeOneSkeleton P).induce Sᶜ).Reachable
            ⟨w, fun hm ↦ by linarith [hψS w hm]⟩ ⟨vmax, hvmax_c⟩ := by
        intro w hw
        have hr := reachable_in_face hP ψ (ψ vmax.val) hψleP hw rfl
        rcases hr with ⟨walk⟩
        let f : ((polytopeOneSkeleton P).induce {x | ψ x.val = ψ vmax.val}) →g
            ((polytopeOneSkeleton P).induce Sᶜ) :=
          ⟨fun x ↦ ⟨x.val, fun hm ↦ by
            have hx2 : ψ x.val.val = ψ vmax.val := x.property
            linarith [hψS x.val hm, hx2]⟩, fun h ↦ h⟩
        exact ⟨walk.map f⟩
      have hind : ∀ n : ℕ, ∀ (v : V) (hv : v ∈ Sᶜ), ψ v₀.val ≤ ψ v.val →
          (Finset.univ.filter fun z : V ↦ ψ v.val < ψ z.val).card ≤ n →
            ((polytopeOneSkeleton P).induce Sᶜ).Reachable ⟨v, hv⟩ ⟨vmax, hvmax_c⟩ := by
        intro n
        induction n with
        | zero =>
          intro v hv _ hcard
          have hemp : (Finset.univ.filter fun z : V ↦ ψ v.val < ψ z.val) = ∅ :=
            Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
          have hEq : ψ v.val = ψ vmax.val := by
            refine le_antisymm (hvmax_max v (Finset.mem_univ _)) ?_
            by_contra hlt
            push Not at hlt
            have hm : vmax ∈ Finset.univ.filter fun z : V ↦ ψ v.val < ψ z.val :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
            rw [hemp] at hm
            exact Finset.notMem_empty _ hm
          exact hface_reach v hEq
        | succ n ih =>
          intro v hv hge hcard
          by_cases hlt : ψ v.val < ψ vmax.val
          · obtain ⟨u', hu'Z, _, hu'adj, hu'ψ⟩ :=
              exists_adj_lt_of_lt_on_face hP 0 0 (fun _ _ ↦ le_rfl) v.property rfl ψ
                ⟨vmax.val, vmax.property, rfl, hlt⟩
            let v' : V := ⟨u', hu'Z⟩
            have hv'_gt : ψ v₀.val < ψ v'.val := lt_of_le_of_lt hge hu'ψ
            have hv'_c : v' ∈ Sᶜ := fun hm ↦ by linarith [hψS v' hm]
            have hss : (Finset.univ.filter fun z : V ↦ ψ v'.val < ψ z.val) ⊂
                (Finset.univ.filter fun z : V ↦ ψ v.val < ψ z.val) := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun z hz ↦ ?_, fun hEq ↦ ?_⟩
              · rw [Finset.mem_filter] at hz ⊢
                exact ⟨Finset.mem_univ _, lt_trans hu'ψ hz.2⟩
              · have hm : v' ∈ Finset.univ.filter fun z : V ↦ ψ v.val < ψ z.val :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'ψ⟩
                rw [← hEq, Finset.mem_filter] at hm
                exact lt_irrefl _ hm.2
            have hcard' : (Finset.univ.filter fun z : V ↦ ψ v'.val < ψ z.val).card ≤ n :=
              Nat.lt_succ_iff.mp (lt_of_lt_of_le (Finset.card_lt_card hss) hcard)
            have hadj : ((polytopeOneSkeleton P).induce Sᶜ).Adj ⟨v, hv⟩ ⟨v', hv'_c⟩ := hu'adj
            exact hadj.reachable.trans (ih v' hv'_c (le_of_lt hv'_gt) hcard')
          · push Not at hlt
            exact hface_reach v (le_antisymm (hvmax_max v (Finset.mem_univ _)) hlt)
      exact ⟨⟨vmax, hvmax_c⟩, fun v hge ↦ hind _ v.val v.property hge le_rfl⟩
    obtain ⟨vmax, hreach_up⟩ := hclimb ℓ hℓ_S hℓ_gt
    have hv₀_up := hreach_up ⟨v₀, hv₀⟩ le_rfl
    intro a b
    have hto_v₀ : ∀ x : {x : V // x ∈ Sᶜ},
        ((polytopeOneSkeleton P).induce Sᶜ).Reachable x ⟨v₀, hv₀⟩ := by
      intro x
      by_cases hge : ℓ v₀.val ≤ ℓ x.val.val
      · exact (hreach_up x hge).trans hv₀_up.symm
      · push Not at hge
        have hneg_S : ∀ s ∈ S, (-ℓ) s.val = (-ℓ) v₀.val := fun s hs ↦ by simp [hℓ_S s hs]
        have hneg_gt : ∃ u : V, (-ℓ) v₀.val < (-ℓ) u.val := ⟨x.val, by simp; linarith⟩
        obtain ⟨vmin, hreach_dn⟩ := hclimb (-ℓ) hneg_S hneg_gt
        have hx_dn := hreach_dn x (by simp; linarith)
        have hv₀_dn := hreach_dn ⟨v₀, hv₀⟩ le_rfl
        exact hx_dn.trans hv₀_dn.symm
    exact (hto_v₀ a).trans (hto_v₀ b).symm

/-! ### 3. Radial and Stereographic Planarity -/

private lemma supportingHyperplaneFace_disjoint_interior {P F : Set E3}
    (hF : IsSupportingHyperplaneFace P F) : Disjoint F (interior P) := by
  rw [Set.disjoint_left]
  rintro x hxF hxInt
  rcases hF with ⟨ℓ, c, hℓne, hle, rfl⟩
  have hℓx : ℓ x = c := hxF.2
  have ⟨v, hv⟩ : ∃ v : E3, 0 < ℓ v := by
    by_contra h
    push Not at h
    apply hℓne
    ext v
    have h1 := h v
    have h2 := h (-v)
    rw [map_neg] at h2
    simp only [zero_apply]
    linarith
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxInt)
  have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hv; exact lt_irrefl 0 hv
  let t : ℝ := r / (2 * ‖v‖)
  have ht_pos : 0 < t := div_pos hr_pos (mul_pos two_pos (norm_pos_iff.mpr hv_ne))
  have hmem : x + t • v ∈ P := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (le_of_lt ht_pos)]
    dsimp [t]
    have hnv : ‖v‖ ≠ 0 := (norm_pos_iff.mpr hv_ne).ne'
    have : r / (2 * ‖v‖) * ‖v‖ = r / 2 := by field_simp [hnv]
    rw [this]; linarith
  have hle' := hle (x + t • v) hmem
  rw [map_add, map_smul, smul_eq_mul, hℓx] at hle'
  nlinarith

private lemma smul_mem_interior_of_zero_mem_interior {P : Set E3} (hP : Convex ℝ P)
    (h0 : (0 : E3) ∈ interior P) {y : E3} (hy : y ∈ P) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    t • y ∈ interior P := by
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨(1 - t) * r, mul_pos (sub_pos.mpr ht1) hr_pos, fun z hz ↦ ?_⟩
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  let w : E3 := (1 - t)⁻¹ • (z - t • y)
  have hwP : w ∈ P := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1t.le)]
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have : (1 - t)⁻¹ * ‖z - t • y‖ < (1 - t)⁻¹ * ((1 - t) * r) :=
      mul_lt_mul_of_pos_left hz (inv_pos.mpr h1t)
    rwa [← mul_assoc, inv_mul_cancel₀ h1t.ne', one_mul] at this
  have hz_eq : z = (1 - t) • w + t • y := by
    simp only [w, smul_smul, mul_inv_cancel₀ h1t.ne', one_smul, sub_add_cancel]
  rw [hz_eq]
  exact hP hwP hy h1t.le ht0 (by ring)

private lemma radial_injective_on_sdiff_interior {P : Set E3} (hP : Convex ℝ P)
    (h0 : (0 : E3) ∈ interior P) {x y : E3} (hx : x ∈ P) (hxInt : x ∉ interior P)
    (hy : y ∈ P) (hyInt : y ∉ interior P)
    (hEq : ‖x‖⁻¹ • x = ‖y‖⁻¹ • y) : x = y := by
  have hx0 : x ≠ 0 := fun h ↦ hxInt (h ▸ h0)
  have hy0 : y ≠ 0 := fun h ↦ hyInt (h ▸ h0)
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  rcases lt_trichotomy ‖x‖ ‖y‖ with hlt | heq | hgt
  · exfalso
    have hx_eq : x = (‖x‖ / ‖y‖) • y := by
      calc x = ‖x‖ • (‖x‖⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hnx.ne', one_smul]
        _ = ‖x‖ • (‖y‖⁻¹ • y) := by rw [hEq]
        _ = (‖x‖ / ‖y‖) • y := by rw [smul_smul, div_eq_mul_inv]
    exact hxInt (hx_eq ▸ smul_mem_interior_of_zero_mem_interior hP h0 hy
      (le_of_lt (div_pos hnx hny)) ((div_lt_one hny).mpr hlt))
  · calc x = ‖x‖ • (‖x‖⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hnx.ne', one_smul]
      _ = ‖y‖ • (‖y‖⁻¹ • y) := by rw [hEq, heq]
      _ = y := by rw [smul_smul, mul_inv_cancel₀ hny.ne', one_smul]
  · exfalso
    have hy_eq : y = (‖y‖ / ‖x‖) • x := by
      calc y = ‖y‖ • (‖y‖⁻¹ • y) := by rw [smul_smul, mul_inv_cancel₀ hny.ne', one_smul]
        _ = ‖y‖ • (‖x‖⁻¹ • x) := by rw [hEq]
        _ = (‖y‖ / ‖x‖) • x := by rw [smul_smul, div_eq_mul_inv]
    exact hyInt (hy_eq ▸ smul_mem_interior_of_zero_mem_interior hP h0 hx
      (le_of_lt (div_pos hny hnx)) ((div_lt_one hnx).mpr hgt))

private lemma openSegment_disjoint_of_ne_edge {P : Set E3}
    {u v u' v' : E3} (hu : IsPolytopeZeroFace P u) (hv : IsPolytopeZeroFace P v)
    (hu' : IsPolytopeZeroFace P u') (hv' : IsPolytopeZeroFace P v')
    (h1 : IsPolytopeOneFace P u v) (h2 : IsPolytopeOneFace P u' v')
    (hne : s(u, v) ≠ s(u', v')) :
    Disjoint (openSegment ℝ u v) (openSegment ℝ u' v') := by
  rw [Set.disjoint_left]
  rintro x hx1 hx2
  rcases h1.2 with ⟨ℓ, c, _, hle, hEq⟩
  have hℓx : ℓ x = c := by
    have : x ∈ segment ℝ u v := openSegment_subset_segment ℝ u v hx1
    rw [hEq] at this
    exact this.2
  rcases hx2 with ⟨a, b, ha, hb, hab, hxEq⟩
  have hℓu' : ℓ u' ≤ c := hle u' hu'.mem
  have hℓv' : ℓ v' ≤ c := hle v' hv'.mem
  have hlin : a * ℓ u' + b * ℓ v' = c := by
    have := congrArg ℓ hxEq
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hℓx] at this
    exact this
  have hsum0 : a * (c - ℓ u') + b * (c - ℓ v') = 0 := by linear_combination -hlin + c * hab
  have ha0 : 0 ≤ a * (c - ℓ u') := mul_nonneg ha.le (sub_nonneg.mpr hℓu')
  have hb0 : 0 ≤ b * (c - ℓ v') := mul_nonneg hb.le (sub_nonneg.mpr hℓv')
  have hu'_eq : ℓ u' = c := by nlinarith
  have hv'_eq : ℓ v' = c := by nlinarith
  have hu'_seg : u' ∈ segment ℝ u v := by rw [hEq]; exact ⟨hu'.mem, hu'_eq⟩
  have hv'_seg : v' ∈ segment ℝ u v := by rw [hEq]; exact ⟨hv'.mem, hv'_eq⟩
  have hmem_end : ∀ {w : E3}, IsPolytopeZeroFace P w → w ∈ segment ℝ u v → w = u ∨ w = v := by
    intro w hw hseg
    rcases hseg with ⟨r, s, hr, hs, hrs, hwr⟩
    rcases hr.eq_or_lt with rfl | hrpos
    · have hs1 : s = 1 := by linarith
      rw [hs1, zero_smul, one_smul, zero_add] at hwr
      exact Or.inr hwr.symm
    · rcases hs.eq_or_lt with rfl | hspos
      · have hr1 : r = 1 := by linarith
        rw [hr1, one_smul, zero_smul, add_zero] at hwr
        exact Or.inl hwr.symm
      · exact Or.inl (hw.mem_extremePoints.2 hu.mem hv.mem ⟨r, s, hrpos, hspos, hrs, hwr⟩).symm
  rcases hmem_end hu' hu'_seg with rfl | rfl <;> rcases hmem_end hv' hv'_seg with rfl | rfl
  · exact h2.ne rfl
  · exact hne rfl
  · exact hne Sym2.eq_swap
  · exact h2.ne rfl

private lemma inner_lt_one_of_norm_one_ne {u p₀ : E3} (hu : ‖u‖ = 1) (hp₀ : ‖p₀‖ = 1)
    (hne : u ≠ p₀) : ⟪u, p₀⟫ < 1 := by
  have hcs : ⟪u, p₀⟫ ≤ 1 := by
    calc ⟪u, p₀⟫ ≤ ‖u‖ * ‖p₀‖ := real_inner_le_norm u p₀
      _ = 1 := by rw [hu, hp₀, mul_one]
  refine lt_of_le_of_ne hcs fun hEq ↦ hne ?_
  have hsq : ‖u - p₀‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hu, hp₀, hEq]; ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- The $1$-skeleton of a convex $3$-polytope containing $0$ in its interior is topologically
planar. -/
private lemma isTopologicallyPlanar_of_zero_mem_interior {P : Set E3}
    (hP : IsConvexThreePolytope P) (h0 : (0 : E3) ∈ interior P) :
    (polytopeOneSkeleton P).IsTopologicallyPlanar := by
  classical
  let V := {v : E3 // IsPolytopeZeroFace P v}
  have hZfin : {v : E3 | IsPolytopeZeroFace P v}.Finite := hP.finite_isPolytopeZeroFace
  let : Fintype V := hZfin.fintype
  -- Choose a unit vector p₀ avoiding the finite union of 2-planes spanned by pairs of vertices
  have hproper : ∀ p ∈ (Finset.univ : Finset (V × V)),
      Submodule.span ℝ ({p.1.val, p.2.val} : Set E3) ≠ ⊤ := by
    intro p _ htop
    have hle := finrank_span_pair_le_two p.1.val p.2.val
    rw [htop, finrank_top, finrank_euclideanSpace_fin] at hle
    omega
  obtain ⟨q₀, hq₀⟩ := exists_notMem_finset_submodules (Finset.univ : Finset (V × V))
    (fun p ↦ Submodule.span ℝ ({p.1.val, p.2.val} : Set E3)) hproper
  have hq₀_ne : q₀ ≠ 0 := by
    intro hEq
    have hne : Nonempty V := by
      have h4 := four_le_ncard_zeroFaces_of_isConvexThreePolytope hP
      have hne' : {v : E3 | IsPolytopeZeroFace P v}.Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, Set.ncard_empty] at h4
        omega
      exact hne'.to_subtype
    obtain ⟨v⟩ := hne
    exact hq₀ (v, v) (Finset.mem_univ _) (hEq ▸ Submodule.zero_mem _)
  let p₀ : E3 := ‖q₀‖⁻¹ • q₀
  have hp₀_norm : ‖p₀‖ = 1 := by
    simp [p₀, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq₀_ne)]
  have hp₀_avoid : ∀ (u v : V) {x : E3}, x ∈ segment ℝ u.val v.val → x ≠ 0 → ‖x‖⁻¹ • x ≠ p₀ := by
    intro u v x hx hx0 hEq
    have hx_span : x ∈ Submodule.span ℝ ({u.val, v.val} : Set E3) := by
      rcases hx with ⟨a, b, _, _, _, rfl⟩
      exact Submodule.add_mem _
        (Submodule.smul_mem _ a (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ b (Submodule.subset_span (by simp)))
    have hq_span : q₀ ∈ Submodule.span ℝ ({u.val, v.val} : Set E3) := by
      have : q₀ = (‖q₀‖ * ‖x‖⁻¹) • x := by
        calc q₀ = ‖q₀‖ • p₀ := by
              simp [p₀, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hq₀_ne)]
          _ = ‖q₀‖ • (‖x‖⁻¹ • x) := by rw [← hEq]
          _ = (‖q₀‖ * ‖x‖⁻¹) • x := by rw [smul_smul]
      rw [this]
      exact Submodule.smul_mem _ _ hx_span
    exact hq₀ (u, v) (Finset.mem_univ _) hq_span
  obtain ⟨e₀, e₁, _, _, _, _, _, hexp, hnorm⟩ := exists_orth_unit_triple p₀ hp₀_norm
  let r : E3 → E3 := fun x ↦ ‖x‖⁻¹ • x
  let stereo : E3 → ℂ := fun x ↦
    ⟨⟪r x, e₀⟫ / (1 - ⟪r x, p₀⟫), ⟪r x, e₁⟫ / (1 - ⟪r x, p₀⟫)⟩
  have hstereo_inj_unit : ∀ {a b : E3}, ‖a‖ = 1 → ‖b‖ = 1 → a ≠ p₀ → b ≠ p₀ →
      ⟪a, e₀⟫ / (1 - ⟪a, p₀⟫) = ⟪b, e₀⟫ / (1 - ⟪b, p₀⟫) →
      ⟪a, e₁⟫ / (1 - ⟪a, p₀⟫) = ⟪b, e₁⟫ / (1 - ⟪b, p₀⟫) → a = b := by
    intro a b ha hb hap hbp hre him
    have hda : 0 < 1 - ⟪a, p₀⟫ := sub_pos.mpr (inner_lt_one_of_norm_one_ne ha hp₀_norm hap)
    have hdb : 0 < 1 - ⟪b, p₀⟫ := sub_pos.mpr (inner_lt_one_of_norm_one_ne hb hp₀_norm hbp)
    have ha_sq : ⟪a, e₀⟫ ^ 2 + ⟪a, e₁⟫ ^ 2 = 1 - ⟪a, p₀⟫ ^ 2 := by
      have := hnorm a; rw [ha, one_pow] at this; linarith
    have hb_sq : ⟪b, e₀⟫ ^ 2 + ⟪b, e₁⟫ ^ 2 = 1 - ⟪b, p₀⟫ ^ 2 := by
      have := hnorm b; rw [hb, one_pow] at this; linarith
    have hsum_eq : (⟪a, e₀⟫ / (1 - ⟪a, p₀⟫)) ^ 2 + (⟪a, e₁⟫ / (1 - ⟪a, p₀⟫)) ^ 2 =
        (⟪b, e₀⟫ / (1 - ⟪b, p₀⟫)) ^ 2 + (⟪b, e₁⟫ / (1 - ⟪b, p₀⟫)) ^ 2 := by
      rw [hre, him]
    have hfrac_a : (⟪a, e₀⟫ / (1 - ⟪a, p₀⟫)) ^ 2 + (⟪a, e₁⟫ / (1 - ⟪a, p₀⟫)) ^ 2 =
        (1 + ⟪a, p₀⟫) / (1 - ⟪a, p₀⟫) := by
      have hne : 1 - ⟪a, p₀⟫ ≠ 0 := hda.ne'
      rw [div_pow, div_pow, ← add_div, ha_sq]
      field_simp [hne]; ring
    have hfrac_b : (⟪b, e₀⟫ / (1 - ⟪b, p₀⟫)) ^ 2 + (⟪b, e₁⟫ / (1 - ⟪b, p₀⟫)) ^ 2 =
        (1 + ⟪b, p₀⟫) / (1 - ⟪b, p₀⟫) := by
      have hne : 1 - ⟪b, p₀⟫ ≠ 0 := hdb.ne'
      rw [div_pow, div_pow, ← add_div, hb_sq]
      field_simp [hne]; ring
    rw [hfrac_a, hfrac_b, div_eq_div_iff hda.ne' hdb.ne'] at hsum_eq
    have hp_eq : ⟪a, p₀⟫ = ⟪b, p₀⟫ := by linarith
    have he0_eq : ⟪a, e₀⟫ = ⟪b, e₀⟫ := by
      rw [hp_eq] at hre
      exact (div_left_inj₀ hdb.ne').mp hre
    have he1_eq : ⟪a, e₁⟫ = ⟪b, e₁⟫ := by
      rw [hp_eq] at him
      exact (div_left_inj₀ hdb.ne').mp him
    rw [hexp a, hexp b, he0_eq, he1_eq, hp_eq]
  have hstereo_inj : ∀ {x y : E3}, x ∈ P → x ∉ interior P → r x ≠ p₀ →
      y ∈ P → y ∉ interior P → r y ≠ p₀ → stereo x = stereo y → x = y := by
    intro x y hx hxInt hxp hy hyInt hyp hEq
    have hx0 : x ≠ 0 := fun h ↦ hxInt (h ▸ h0)
    have hy0 : y ≠ 0 := fun h ↦ hyInt (h ▸ h0)
    have hrx_norm : ‖r x‖ = 1 := by
      simp [r, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
    have hry_norm : ‖r y‖ = 1 := by
      simp [r, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0)]
    have hre : ⟪r x, e₀⟫ / (1 - ⟪r x, p₀⟫) = ⟪r y, e₀⟫ / (1 - ⟪r y, p₀⟫) :=
      congrArg Complex.re hEq
    have him : ⟪r x, e₁⟫ / (1 - ⟪r x, p₀⟫) = ⟪r y, e₁⟫ / (1 - ⟪r y, p₀⟫) :=
      congrArg Complex.im hEq
    have hr_eq : r x = r y := hstereo_inj_unit hrx_norm hry_norm hxp hyp hre him
    exact radial_injective_on_sdiff_interior hP.convex h0 hx hxInt hy hyInt hr_eq
  have hvert_notInt : ∀ v : V, v.val ∉ interior P := fun v ↦
    Set.disjoint_left.mp (supportingHyperplaneFace_disjoint_interior v.property)
        (Set.mem_singleton v.val)
  have hvert_avoid : ∀ v : V, r v.val ≠ p₀ := fun v ↦
    hp₀_avoid v v (left_mem_segment ℝ v.val v.val) (fun h ↦ hvert_notInt v (h ▸ h0))
  have hedge_notInt : ∀ {u v : V}, (polytopeOneSkeleton P).Adj u v →
      ∀ x ∈ segment ℝ u.val v.val, x ∉ interior P := fun h x hx ↦
    Set.disjoint_left.mp (supportingHyperplaneFace_disjoint_interior h.2) hx
  let ν : V → ℂ := fun v ↦ stereo v.val
  have hν_inj : Function.Injective ν := fun u v hEq ↦
    Subtype.ext (hstereo_inj u.property.mem (hvert_notInt u) (hvert_avoid u)
      v.property.mem (hvert_notInt v) (hvert_avoid v) hEq)
  let segPt : V → V → unitInterval → E3 := fun u v t ↦ (1 - (t : ℝ)) • u.val + (t : ℝ) • v.val
  have hsegPt_mem : ∀ (u v : V) (t : unitInterval), segPt u v t ∈ segment ℝ u.val v.val :=
      fun u v t ↦
    ⟨1 - (t : ℝ), (t : ℝ), sub_nonneg.mpr t.property.2, t.property.1, sub_add_cancel _ _, rfl⟩
  have hsegPt_open : ∀ {u v : V} {t : unitInterval}, t ∈ Set.Ioo (0 : unitInterval) 1 →
      segPt u v t ∈ openSegment ℝ u.val v.val := fun {u v t} ht ↦
    ⟨1 - (t : ℝ), (t : ℝ), sub_pos.mpr ht.2, ht.1, sub_add_cancel _ _, rfl⟩
  let γ : ∀ ⦃u v : V⦄, (polytopeOneSkeleton P).Adj u v → _root_.Path (ν u) (ν v) := fun u v h ↦
    { toFun := fun t ↦ stereo (segPt u v t)
      continuous_toFun := by
        have hseg_cont : Continuous (segPt u v) :=
          ((continuous_const.sub continuous_subtypeVal).smul continuous_const).add
            (continuous_subtypeVal.smul continuous_const)
        have hseg_ne : ∀ t : unitInterval, segPt u v t ≠ 0 := fun t hzero ↦
          hedge_notInt h (segPt u v t) (hsegPt_mem u v t) (hzero ▸ h0)
        have hr_cont : Continuous (fun t : unitInterval ↦ r (segPt u v t)) :=
          (hseg_cont.norm.inv₀ fun t ↦ norm_ne_zero_iff.mpr (hseg_ne t)).smul hseg_cont
        have hden_ne : ∀ t : unitInterval, 1 - ⟪r (segPt u v t), p₀⟫ ≠ 0 := fun t ↦ by
          have hrn : ‖r (segPt u v t)‖ = 1 := by
            simp [r, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hseg_ne t))]
          have hav : r (segPt u v t) ≠ p₀ := hp₀_avoid u v (hsegPt_mem u v t) (hseg_ne t)
          exact (sub_pos.mpr (inner_lt_one_of_norm_one_ne hrn hp₀_norm hav)).ne'
        have hre_cont : Continuous (fun t : unitInterval ↦
            ⟪r (segPt u v t), e₀⟫ / (1 - ⟪r (segPt u v t), p₀⟫)) :=
          (hr_cont.inner continuous_const).div
            (continuous_const.sub (hr_cont.inner continuous_const)) hden_ne
        have him_cont : Continuous (fun t : unitInterval ↦
            ⟪r (segPt u v t), e₁⟫ / (1 - ⟪r (segPt u v t), p₀⟫)) :=
          (hr_cont.inner continuous_const).div
            (continuous_const.sub (hr_cont.inner continuous_const)) hden_ne
        have hmk : (fun t : unitInterval ↦ stereo (segPt u v t)) = fun t ↦
            Complex.ofReal (⟪r (segPt u v t), e₀⟫ / (1 - ⟪r (segPt u v t), p₀⟫)) +
              Complex.ofReal (⟪r (segPt u v t), e₁⟫ / (1 - ⟪r (segPt u v t), p₀⟫)) * Complex.I := by
          funext t
          apply Complex.ext <;>
            simp only [stereo, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring
        rw [hmk]
        exact (Complex.continuous_ofReal.comp hre_cont).add
          ((Complex.continuous_ofReal.comp him_cont).mul continuous_const)
      source' := by simp [segPt, ν]
      target' := by simp [segPt, ν] }
  refine IsPlanarDrawing.of_unsymmetrized hν_inj γ ?_ ?_ ?_
  · intro u v h t₁ t₂ hEq
    have h1 := hsegPt_mem u v t₁
    have h2 := hsegPt_mem u v t₂
    have hne1 : segPt u v t₁ ≠ 0 := fun hz ↦ hedge_notInt h _ h1 (hz ▸ h0)
    have hne2 : segPt u v t₂ ≠ 0 := fun hz ↦ hedge_notInt h _ h2 (hz ▸ h0)
    have hpt_eq : segPt u v t₁ = segPt u v t₂ :=
      hstereo_inj (h.2.subset h1) (hedge_notInt h _ h1) (hp₀_avoid u v h1 hne1)
        (h.2.subset h2) (hedge_notInt h _ h2) (hp₀_avoid u v h2 hne2) hEq
    have hdiff : ((t₁ : ℝ) - (t₂ : ℝ)) • (v.val - u.val) = 0 := by
      have : segPt u v t₁ - segPt u v t₂ = ((t₁ : ℝ) - (t₂ : ℝ)) • (v.val - u.val) := by
        simp only [segPt]; module
      rw [← this, hpt_eq, sub_self]
    have hvu : v.val - u.val ≠ 0 := sub_ne_zero.mpr (IsPolytopeOneFace.ne h).symm
    have htr : (t₁ : ℝ) = (t₂ : ℝ) := sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hvu)
    exact Subtype.ext htr
  · intro u v h w ⟨t, ht, hEq⟩
    have hm := hsegPt_mem u v t
    have hne : segPt u v t ≠ 0 := fun hz ↦ hedge_notInt h _ hm (hz ▸ h0)
    have hpt_eq : segPt u v t = w.val :=
      hstereo_inj (h.2.subset hm) (hedge_notInt h _ hm) (hp₀_avoid u v hm hne)
        w.property.mem (hvert_notInt w) (hvert_avoid w) hEq
    have hopen : w.val ∈ openSegment ℝ u.val v.val := hpt_eq ▸ hsegPt_open ht
    have hsame1 : u.val = w.val :=
        w.property.mem_extremePoints.2 u.property.mem v.property.mem hopen
    have hsame2 : v.val = w.val :=
      w.property.mem_extremePoints.2 v.property.mem u.property.mem
          (openSegment_symm ℝ u.val v.val ▸ hopen)
    exact IsPolytopeOneFace.ne h (hsame1.trans hsame2.symm)
  · intro u v u' v' h h' hne
    rw [Set.disjoint_left]
    rintro _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, hEq⟩
    have hm1 := hsegPt_mem u v t₁
    have hm2 := hsegPt_mem u' v' t₂
    have hne1 : segPt u v t₁ ≠ 0 := fun hz ↦ hedge_notInt h _ hm1 (hz ▸ h0)
    have hne2 : segPt u' v' t₂ ≠ 0 := fun hz ↦ hedge_notInt h' _ hm2 (hz ▸ h0)
    have hpt_eq : segPt u' v' t₂ = segPt u v t₁ :=
      hstereo_inj (h'.2.subset hm2) (hedge_notInt h' _ hm2) (hp₀_avoid u' v' hm2 hne2)
        (h.2.subset hm1) (hedge_notInt h _ hm1) (hp₀_avoid u v hm1 hne1) hEq
    have hne_val : s(u.val, v.val) ≠ s(u'.val, v'.val) := fun hval ↦ hne (by
      rcases Sym2.eq_iff.mp hval with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Subtype.ext h1, Subtype.ext h2]
      · rw [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap])
    exact Set.disjoint_left.mp
      (openSegment_disjoint_of_ne_edge u.property v.property u'.property v'.property h h' hne_val)
      (hsegPt_open ht₁) (hpt_eq ▸ hsegPt_open ht₂)

/-- The $1$-skeleton of every convex $3$-polytope is topologically planar. -/
theorem IsConvexThreePolytope.isTopologicallyPlanar {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : IsConvexThreePolytope P) : (polytopeOneSkeleton P).IsTopologicallyPlanar := by
  obtain ⟨o, ho⟩ := hP.exists_mem_interior
  let P' : Set E3 := (· + (-o)) '' P
  have hP' : IsConvexThreePolytope P' := hP.translate (-o)
  have h0' : (0 : E3) ∈ interior P' := by
    obtain ⟨U, hUP, hUopen, hoU⟩ := mem_interior.mp ho
    refine mem_interior.mpr ⟨(· + (-o)) '' U, Set.image_mono hUP, ?_, ⟨o, hoU, by simp⟩⟩
    have hhomeo : Homeomorph.addRight (-o) '' U = (· + (-o)) '' U := rfl
    rw [← hhomeo]
    exact (Homeomorph.addRight (-o)).isOpenMap U hUopen
  have hplan' : (polytopeOneSkeleton P').IsTopologicallyPlanar :=
    isTopologicallyPlanar_of_zero_mem_interior hP' h0'
  exact (polytopeOneSkeletonTranslateIso P (-o)).toCopy.isTopologicallyPlanar hplan'

/-- Forward direction of Steinitz's theorem: every polyhedrally realizable simple graph is
$3$-vertex-connected and topologically planar. -/
theorem IsPolyhedralRealizable.isVertexConnected_three_and_isTopologicallyPlanar
    {V : Type*} {G : SimpleGraph V} (hG : G.IsPolyhedralRealizable) :
    G.IsVertexConnected 3 ∧ G.IsTopologicallyPlanar := by
  rcases hG with ⟨P, hP, ⟨e⟩⟩
  exact ⟨(e.isVertexConnected_iff).mp hP.isVertexConnected_three,
    e.toCopy.isTopologicallyPlanar hP.isTopologicallyPlanar⟩

end PolyhedralNecessity

end SimpleGraph
