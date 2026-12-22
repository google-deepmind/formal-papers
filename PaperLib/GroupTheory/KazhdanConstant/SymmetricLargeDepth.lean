module

public import PaperLib.GroupTheory.KazhdanConstant.Basic
public import PaperLib.GroupTheory.KazhdanConstant.RimHookRatio
public import TauCeti.RepresentationTheory.Symmetric.Specht.Complex

import PaperLib.GroupTheory.PropertyTau.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.RepresentationTheory.Continuous.Invariants
import TauCeti.RepresentationTheory.FDRep.Basic
import TauCeti.RepresentationTheory.Symmetric.Specht.HookLength
import TauCeti.RepresentationTheory.Symmetric.Specht.MurnaghanNakayama
import TauCeti.RepresentationTheory.Symmetric.Specht.SignTranspose

/-!
# Schur Unitary Intertwiners, Pascal Murnaghan–Nakayama Bounds, and Conjugate Contraction

This module establishes the representation-theoretic and Young-diagram estimates for intermediate
and large partition depths in Kassabov's uniform expansion theorem for symmetric groups.

## Main declarations

* `ContRepresentation.eq_trace_div_finrank_smul_of_irreducible`,
  `ContRepresentation.finrank_intertwiningMap_self_eq_one`,
  `ContRepresentation.schur_conj_sum_eq_trace_smul`,
  `ContRepresentation.exists_linearIsometry_of_finrank_intertwiningMap_pos`,
  `ContRepresentation.exists_linearIsometry_of_irreducible_char_eq`
* `YoungDiagram.standardCount_le_of_le`, `YoungDiagram.standardCount_mul_pow_le_of_le`,
  `Equiv.Perm.natAbs_spechtChar_mul_pow_le_of_sum_parts_lt`
* `ContRepresentation.finrank_invariants_le_avg_norm_trace`,
  `ContRepresentation.exists_conjugates_displacement_of_sum_lt_one`

## References

* Sean Eberhard, Luca Sabatini, *Expanding groups with large diameter*, arXiv:2602.13582 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators InnerProductSpace

/-! ### 1. Schur's lemma and unitary intertwiners -/

namespace ContRepresentation

/-- Every equivariant endomorphism of an irreducible finite-dimensional complex representation `ρ`
equals `(trace f / finrank ℂ U) • id`. -/
theorem eq_trace_div_finrank_smul_of_irreducible {G U : Type*} [Group G]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U] [Nontrivial U]
    (ρ : Representation ℂ G U)
    (hirr : ∀ W : Submodule ℂ U, (∀ g : G, ∀ w ∈ W, ρ g w ∈ W) → W = ⊥ ∨ W = ⊤)
    (f : U →ₗ[ℂ] U) (hcomm : ∀ g : G, f ∘ₗ ρ g = ρ g ∘ₗ f) :
    f = (LinearMap.trace ℂ U f / (Module.finrank ℂ U : ℂ)) • LinearMap.id := by
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := hc.exists_hasEigenvector
  let W : Submodule ℂ U := LinearMap.ker (f - c • LinearMap.id)
  have hv₀_W : v₀ ∈ W := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero]
    exact Module.End.mem_eigenspace_iff.mp hv₀_mem
  have hW_ne : W ≠ ⊥ := fun hb ↦ hv₀_ne ((Submodule.mem_bot ℂ).mp (hb ▸ hv₀_W))
  have hW_top : W = ⊤ := (hirr W fun g w hw ↦ by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] at hw ⊢
    have hgw := LinearMap.congr_fun (hcomm g) w
    simp only [LinearMap.comp_apply] at hgw
    rw [hgw, hw, map_smul]).resolve_left hW_ne
  have hf_eq : f = c • LinearMap.id := LinearMap.ext fun x ↦ by
    have hx : x ∈ W := hW_top ▸ Submodule.mem_top
    rwa [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hx
  have hdim_ne : (Module.finrank ℂ U : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [hf_eq, map_smul, LinearMap.trace_id, smul_eq_mul, mul_div_cancel_right₀ c hdim_ne]

private theorem apply_mul_apply {G U : Type*} [Group G] [NormedAddCommGroup U]
    [NormedSpace ℂ U] (π : ContRepresentation ℂ G U) (a b : G) (u : U) :
    π (a * b) u = π a (π b u) := by
  rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]

private theorem isUnitary_inner_map {G U : Type*} [Group G] [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] {π : ContRepresentation ℂ G U} (hπ : π.IsUnitary)
    (g : G) (u v : U) : ⟪π g u, π g v⟫_ℂ = ⟪u, v⟫_ℂ :=
  ({ toLinearMap := (π g).toLinearMap, norm_map' := hπ.norm_map g } : U →ₗᵢ[ℂ] U).inner_map_map u v

/-- The self-intertwiner space of an irreducible finite-dimensional complex representation is
one-dimensional. -/
theorem finrank_intertwiningMap_self_eq_one {G U : Type*} [Group G]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U] [Nontrivial U]
    (ρ : Representation ℂ G U)
    (hirr : ∀ W : Submodule ℂ U, (∀ g : G, ∀ w ∈ W, ρ g w ∈ W) → W = ⊥ ∨ W = ⊤) :
    Module.finrank ℂ (ρ.IntertwiningMap ρ) = 1 := by
  let idInt : ρ.IntertwiningMap ρ := ⟨LinearMap.id, fun _ ↦ rfl⟩
  have hdim_ne : (Module.finrank ℂ U : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  let equiv : ℂ ≃ₗ[ℂ] ρ.IntertwiningMap ρ :=
    { toFun := fun c ↦ c • idInt
      invFun := fun f ↦ LinearMap.trace ℂ U f.toLinearMap / (Module.finrank ℂ U : ℂ)
      left_inv := fun c ↦ by
        change LinearMap.trace ℂ U (c • (LinearMap.id : U →ₗ[ℂ] U)) / (Module.finrank ℂ U : ℂ) = c
        rw [map_smul, LinearMap.trace_id, smul_eq_mul, mul_div_cancel_right₀ c hdim_ne]
      right_inv := fun f ↦ by
        have hf := eq_trace_div_finrank_smul_of_irreducible ρ hirr f.toLinearMap f.isIntertwining'
        ext x
        exact (LinearMap.congr_fun hf x).symm
      map_add' := fun a b ↦ add_smul a b idInt
      map_smul' := fun a b ↦ by simp only [RingHom.id_apply, smul_eq_mul, mul_smul] }
  rw [← equiv.finrank_eq, Module.finrank_self]

/-- **Schur conjugation-sum identity.** Summing `π (w * g * w⁻¹)` over a finite group `G` on an
irreducible complex representation yields `((|G| * trace (π g)) / finrank ℂ U) • id`. -/
theorem schur_conj_sum_eq_trace_smul {G U : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U] [Nontrivial U]
    (π : ContRepresentation ℂ G U)
    (hirr : ∀ W : Submodule ℂ U, (∀ g : G, ∀ w ∈ W, π g w ∈ W) → W = ⊥ ∨ W = ⊤) (g : G) :
    (∑ w : G, (π (w * g * w⁻¹)).toLinearMap) =
      (((Fintype.card G : ℂ) * LinearMap.trace ℂ U (π g).toLinearMap) /
        (Module.finrank ℂ U : ℂ)) • LinearMap.id := by
  let S : U →ₗ[ℂ] U := ∑ w : G, (π (w * g * w⁻¹)).toLinearMap
  have hcomm : ∀ x : G, S ∘ₗ (π x).toLinearMap = (π x).toLinearMap ∘ₗ S := fun x ↦ by
    ext u
    simp only [S, LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
    have hterm (w : G) : (π x).toLinearMap ((π (w * g * w⁻¹)).toLinearMap u) =
        (π ((x * w) * g * (x * w)⁻¹)).toLinearMap (π x u) := by
      change π x (π (w * g * w⁻¹) u) = π ((x * w) * g * (x * w)⁻¹) (π x u)
      rw [← apply_mul_apply, ← apply_mul_apply]
      exact congrArg (fun z ↦ π z u) (by group)
    rw [Finset.sum_congr rfl fun w _ ↦ hterm w]
    exact (Fintype.sum_equiv (Equiv.mulLeft x)
      (fun w : G ↦ (π ((x * w) * g * (x * w)⁻¹)).toLinearMap (π x u))
      (fun w : G ↦ (π (w * g * w⁻¹)).toLinearMap (π x u)) (fun _ ↦ rfl)).symm
  have hS := eq_trace_div_finrank_smul_of_irreducible (π.toRepresentation ℂ G U) hirr S hcomm
  have htr_term (w : G) : LinearMap.trace ℂ U (π (w * g * w⁻¹)).toLinearMap =
      LinearMap.trace ℂ U (π g).toLinearMap := by
    let e : U ≃ₗ[ℂ] U :=
      { toFun := π w, invFun := π w⁻¹,
        left_inv := fun v ↦ by rw [← apply_mul_apply, inv_mul_cancel, map_one, one_apply_eq_self],
        right_inv := fun v ↦ by rw [← apply_mul_apply, mul_inv_cancel, map_one, one_apply_eq_self],
        map_add' := map_add (π w), map_smul' := map_smul (π w) }
    have hconj : (π (w * g * w⁻¹)).toLinearMap = e.conj (π g).toLinearMap :=
      LinearMap.ext fun v ↦ by
        change π (w * g * w⁻¹) v = π w (π g (π w⁻¹ v))
        rw [mul_assoc, apply_mul_apply, apply_mul_apply]
    rw [hconj, LinearMap.trace_conj']
  have htr_S :
      LinearMap.trace ℂ U S = (Fintype.card G : ℂ) * LinearMap.trace ℂ U (π g).toLinearMap := by
    dsimp only [S]
    rw [map_sum]
    simp_rw [htr_term]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rwa [htr_S] at hS

/-- **Schur unitary linear isometry from a nonzero intertwiner.** -/
theorem exists_linearIsometry_of_finrank_intertwiningMap_pos {G U W : Type*} [Group G]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U] [Nontrivial U]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (π : ContRepresentation ℂ G U) (hπ : π.IsUnitary)
    (hirr : ∀ S : Submodule ℂ U, (∀ g : G, ∀ u ∈ S, π g u ∈ S) → S = ⊥ ∨ S = ⊤)
    (πW : ContRepresentation ℂ G W) (hπW : πW.IsUnitary)
    (hpos : 0 < Module.finrank ℂ
      ((π.toRepresentation ℂ G U).IntertwiningMap (πW.toRepresentation ℂ G W))) :
    ∃ Φ : U →ₗᵢ[ℂ] W, ∀ (g : G) (u : U), Φ (π g u) = πW g (Φ u) := by
  let ρU := π.toRepresentation ℂ G U
  let ρW := πW.toRepresentation ℂ G W
  have _ : Nontrivial (ρU.IntertwiningMap ρW) := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨f, hf_ne⟩ := exists_ne (0 : ρU.IntertwiningMap ρW)
  have hex_u₀ : ∃ u₀ : U, f.toLinearMap u₀ ≠ 0 := by
    by_contra! hall
    exact hf_ne (Representation.IntertwiningMap.ext (LinearMap.ext hall))
  obtain ⟨u₀, hfu₀⟩ := hex_u₀
  have hu₀ : u₀ ≠ 0 := fun h0 ↦ hfu₀ (by rw [h0, map_zero])
  let T_op : U →ₗ[ℂ] U := (LinearMap.adjoint f.toLinearMap) ∘ₗ f.toLinearMap
  have hadj_comm : ∀ g : G, T_op ∘ₗ ρU g = ρU g ∘ₗ T_op := fun g ↦
    LinearMap.ext fun u ↦ ext_inner_right ℂ fun v ↦ by
      simp only [T_op, LinearMap.comp_apply, LinearMap.adjoint_inner_left]
      have hfg : f.toLinearMap (ρU g u) = ρW g (f.toLinearMap u) :=
        LinearMap.congr_fun (f.isIntertwining' g) u
      have hfg_inv : f.toLinearMap (ρU g⁻¹ v) = ρW g⁻¹ (f.toLinearMap v) :=
        LinearMap.congr_fun (f.isIntertwining' g⁻¹) v
      have hlhs : ⟪f.toLinearMap (ρU g u), f.toLinearMap v⟫_ℂ =
          ⟪f.toLinearMap u, f.toLinearMap (ρU g⁻¹ v)⟫_ℂ := by
        rw [hfg, hfg_inv]
        have hw := isUnitary_inner_map hπW g (f.toLinearMap u) (πW g⁻¹ (f.toLinearMap v))
        have hc : πW g (πW g⁻¹ (f.toLinearMap v)) = f.toLinearMap v := by
          rw [← apply_mul_apply, mul_inv_cancel, map_one, one_apply_eq_self]
        rwa [hc] at hw
      have hrhs : ⟪ρU g (LinearMap.adjoint f.toLinearMap (f.toLinearMap u)), v⟫_ℂ =
          ⟪f.toLinearMap u, f.toLinearMap (ρU g⁻¹ v)⟫_ℂ := by
        change ⟪π g (LinearMap.adjoint f.toLinearMap (f.toLinearMap u)), v⟫_ℂ = _
        have hu_step := isUnitary_inner_map hπ g⁻¹
          (π g (LinearMap.adjoint f.toLinearMap (f.toLinearMap u))) v
        have hc : π g⁻¹ (π g (LinearMap.adjoint f.toLinearMap (f.toLinearMap u))) =
            LinearMap.adjoint f.toLinearMap (f.toLinearMap u) := by
          rw [← apply_mul_apply, inv_mul_cancel, map_one, one_apply_eq_self]
        rw [hc, LinearMap.adjoint_inner_left] at hu_step
        exact hu_step.symm
      exact hlhs.trans hrhs.symm
  have hT_smul := eq_trace_div_finrank_smul_of_irreducible ρU hirr T_op hadj_comm
  set c : ℂ := LinearMap.trace ℂ U T_op / (Module.finrank ℂ U : ℂ)
  have hinner_T (u : U) : ((‖f.toLinearMap u‖ ^ 2 : ℝ) : ℂ) = c * ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : ⟪u, T_op u⟫_ℂ = ((‖f.toLinearMap u‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [T_op]
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      simp
    have h2 : ⟪u, T_op u⟫_ℂ = c * ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [hT_smul, LinearMap.smul_apply, LinearMap.id_apply, inner_smul_right,
        inner_self_eq_norm_sq_to_K]
      simp
    exact h1.symm.trans h2
  let r : ℝ := ‖f.toLinearMap u₀‖ / ‖u₀‖
  have hr_pos : 0 < r := div_pos (norm_pos_iff.mpr hfu₀) (norm_pos_iff.mpr hu₀)
  have hc_eq : c = ((r ^ 2 : ℝ) : ℂ) := by
    have hu₀_sq_ne : ((‖u₀‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hu₀)
    rw [eq_div_of_mul_eq hu₀_sq_ne (hinner_T u₀).symm]
    dsimp only [r]
    push_cast
    rw [div_pow]
  have hnorm_f (u : U) : ‖f.toLinearMap u‖ = r * ‖u‖ := by
    have h1 := hinner_T u
    rw [hc_eq] at h1
    have hsq_real : ‖f.toLinearMap u‖ ^ 2 = (r * ‖u‖) ^ 2 := by
      rw [mul_pow]
      exact_mod_cast h1
    exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hr_pos.le (norm_nonneg _))).mp hsq_real
  refine ⟨{ toLinearMap := ((r⁻¹ : ℝ) : ℂ) • f.toLinearMap
            norm_map' := fun u ↦ by
              rw [LinearMap.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos (inv_pos.mpr hr_pos), hnorm_f u, inv_mul_cancel_left₀ hr_pos.ne'] },
    fun g u ↦ ?_⟩
  have hfg : f.toLinearMap (π g u) = πW g (f.toLinearMap u) :=
    LinearMap.congr_fun (f.isIntertwining' g) u
  change ((r⁻¹ : ℝ) : ℂ) • f.toLinearMap (π g u) = πW g (((r⁻¹ : ℝ) : ℂ) • f.toLinearMap u)
  rw [hfg, map_smul]

/-- **Unitary intertwiner between equal-character representations.** -/
theorem exists_linearIsometry_of_irreducible_char_eq {G U W : Type*} [Group G] [Finite G]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U] [Nontrivial U]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (π : ContRepresentation ℂ G U) (hπ : π.IsUnitary)
    (hirr : ∀ S : Submodule ℂ U, (∀ g : G, ∀ u ∈ S, π g u ∈ S) → S = ⊥ ∨ S = ⊤)
    (πW : ContRepresentation ℂ G W) (hπW : πW.IsUnitary)
    (hchar : ∀ g : G, LinearMap.trace ℂ U (π g).toLinearMap =
      LinearMap.trace ℂ W (πW g).toLinearMap) :
    ∃ Φ : U →ₗᵢ[ℂ] W, ∀ (g : G) (u : U), Φ (π g u) = πW g (Φ u) := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let ρU := π.toRepresentation ℂ G U
  let ρW := πW.toRepresentation ℂ G W
  have h1 := Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρU ρW
  have h2 := Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρU ρU
  have hsum : (∑ g : G, ρW.character g * ρU.character g⁻¹) =
      ∑ g : G, ρU.character g * ρU.character g⁻¹ :=
    Finset.sum_congr rfl fun g _ ↦ congrArg (· * ρU.character g⁻¹) (hchar g).symm
  rw [hsum, h2, finrank_intertwiningMap_self_eq_one ρU hirr] at h1
  have hfin : Module.finrank ℂ (ρU.IntertwiningMap ρW) = 1 := by exact_mod_cast h1.symm
  exact exists_linearIsometry_of_finrank_intertwiningMap_pos π hπ hirr πW hπW (hfin ▸ Nat.one_pos)

end ContRepresentation

/-! ### 2. Hook-length tail bounds and Pascal Murnaghan–Nakayama character contraction -/

namespace YoungDiagram

private def botDiagram (D : YoungDiagram) : YoungDiagram where
  cells := (D.cells.filter fun c ↦ 1 ≤ c.1).image fun c ↦ (c.1 - 1, c.2)
  isLowerSet := by
    rintro ⟨r₂, c₂⟩ ⟨r₁, c₁⟩ hle hmem
    obtain ⟨⟨r₀, c₀⟩, hf, heq⟩ := Finset.mem_image.mp hmem
    obtain ⟨hc₀, hr₀⟩ := Finset.mem_filter.mp hf
    rw [Prod.mk.injEq] at heq
    have hle_prod := Prod.mk_le_mk.mp hle
    have hmem₁ : (r₁ + 1, c₁) ∈ D.cells :=
      (D.mem_cells _).mpr (D.isLowerSet
        (Prod.mk_le_mk.mpr ⟨by omega, by omega⟩) ((D.mem_cells _).mp hc₀))
    exact Finset.mem_image.mpr ⟨(r₁ + 1, c₁), Finset.mem_filter.mpr ⟨hmem₁, by omega⟩, by simp⟩

private theorem mem_botDiagram_iff {D : YoungDiagram} {r c : ℕ} :
    (r, c) ∈ botDiagram D ↔ (r + 1, c) ∈ D := by
  rw [← mem_cells, botDiagram]
  change (r, c) ∈ (D.cells.filter fun x ↦ 1 ≤ x.1).image (fun x ↦ (x.1 - 1, x.2)) ↔ (r + 1, c) ∈ D
  simp only [Finset.mem_image, Finset.mem_filter, mem_cells]
  refine ⟨fun ⟨⟨r₀, c₀⟩, ⟨hm, hr1⟩, heq⟩ ↦ ?_, fun hm ↦ ⟨(r + 1, c), ⟨hm, by omega⟩, by simp⟩⟩
  rw [Prod.mk.injEq] at heq
  have hr_eq : r + 1 = r₀ := by omega
  rwa [hr_eq, heq.2.symm]

private theorem botDiagram_mono {D₁ D₂ : YoungDiagram} (h : D₁ ≤ D₂) :
    botDiagram D₁ ≤ botDiagram D₂ := by
  rintro ⟨_, _⟩ hm
  exact mem_botDiagram_iff.mpr (h (mem_botDiagram_iff.mp hm))

private theorem cells_eq_rowZero_union_botDiagram (D : YoungDiagram) :
    D.cells = ((Finset.range (D.rowLen 0)).image fun j ↦ (0, j)) ∪
      ((botDiagram D).cells.image fun c ↦ (c.1 + 1, c.2)) := by
  ext ⟨r, c⟩
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, mem_cells]
  rcases r with _ | r'
  · simp only [mem_iff_lt_rowLen, Prod.mk.injEq, true_and, exists_eq_right]
    exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨a, _, hp⟩ ↦ absurd hp.1 (Nat.succ_ne_zero a.1)⟩
  · refine ⟨fun hm ↦ Or.inr ⟨(r', c), mem_botDiagram_iff.mpr hm, rfl⟩, ?_⟩
    rintro (⟨_, _, hp⟩ | ⟨⟨r₀, c₀⟩, hbot, hp⟩)
    · cases hp
    · rw [Prod.mk.injEq] at hp
      have hrc : r' = r₀ ∧ c = c₀ := ⟨by omega, hp.2.symm⟩
      rwa [hrc.1, hrc.2, ← mem_botDiagram_iff]

private theorem disjoint_rowZero_botDiagram (D : YoungDiagram) :
    Disjoint ((Finset.range (D.rowLen 0)).image fun j ↦ (0, j))
      ((botDiagram D).cells.image fun c ↦ (c.1 + 1, c.2)) :=
  Finset.disjoint_left.mpr fun _ hx₀ hx₁ ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx₀
    obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hx₁
    cases heq

private theorem rowLen_zero_add_card_botDiagram (D : YoungDiagram) :
    D.rowLen 0 + (botDiagram D).card = D.card := by
  have hc := congrArg Finset.card (cells_eq_rowZero_union_botDiagram D)
  rw [Finset.card_union_of_disjoint (disjoint_rowZero_botDiagram D),
    Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h), Finset.card_range,
    Finset.card_image_of_injective _ (fun a b h ↦ by
      rw [Prod.mk.injEq] at h
      exact Prod.ext (by omega) h.2)] at hc
  exact hc.symm

private theorem rowLen_botDiagram (D : YoungDiagram) (r : ℕ) :
    (botDiagram D).rowLen r = D.rowLen (r + 1) := by
  refine le_antisymm ?_ ?_
  · by_contra! hlt
    exact (mem_iff_lt_rowLen.mp (mem_botDiagram_iff.mp (mem_iff_lt_rowLen.mpr hlt))).false
  · by_contra! hlt
    exact (mem_iff_lt_rowLen.mp (mem_botDiagram_iff.mpr (mem_iff_lt_rowLen.mpr hlt))).false

private theorem colLen_botDiagram_add_one {D : YoungDiagram} {r c : ℕ}
    (hm : (r, c) ∈ botDiagram D) :
    (botDiagram D).colLen c + 1 = D.colLen c := by
  have hc_pos : 1 ≤ D.colLen c :=
    mem_iff_lt_colLen.mp (D.up_left_mem (Nat.zero_le _) le_rfl (mem_botDiagram_iff.mp hm))
  refine le_antisymm ?_ ?_
  · by_contra! hlt
    have hb : (D.colLen c - 1, c) ∈ botDiagram D := mem_iff_lt_colLen.mpr (by omega)
    have hd : (D.colLen c, c) ∈ D := by
      simpa [Nat.sub_add_cancel hc_pos] using mem_botDiagram_iff.mp hb
    exact (mem_iff_lt_colLen.mp hd).false
  · by_contra! hlt
    exact (mem_iff_lt_colLen.mp (mem_botDiagram_iff.mpr (mem_iff_lt_colLen.mpr hlt))).false

private theorem hookLength_botDiagram {D : YoungDiagram} {r c : ℕ}
    (hm : (r, c) ∈ botDiagram D) :
    (botDiagram D).hookLength (r, c) = D.hookLength (r + 1, c) := by
  have hcol := colLen_botDiagram_add_one hm
  simp only [hookLength_def, armLength_def, legLength_def, rowLen_botDiagram]
  omega

/-- **Corner monotonicity of `TauCeti.standardCount`.** Whenever `D₁ ≤ D₂`, `D₁` admits at most as
many standard Young tableaux as `D₂`. -/
theorem standardCount_le_of_le {D₁ D₂ : YoungDiagram} (hle : D₁ ≤ D₂) :
    TauCeti.standardCount D₁ ≤ TauCeti.standardCount D₂ := by
  suffices haux : ∀ (k : ℕ) (E : YoungDiagram), D₁ ≤ E → E.card - D₁.card = k →
      TauCeti.standardCount D₁ ≤ TauCeti.standardCount E from haux _ D₂ hle rfl
  intro k
  induction k with
  | zero =>
    intro E hE hk0
    have hsub : D₁.cells ⊆ E.cells := fun c hc ↦ (E.mem_cells _).mpr (hE ((D₁.mem_cells _).mp hc))
    have hcard_le : D₁.cells.card ≤ E.cells.card := Finset.card_le_card hsub
    dsimp only [YoungDiagram.card] at hk0
    rw [YoungDiagram.ext (Finset.eq_of_subset_of_card_le hsub (by omega))]
  | succ k ih =>
    intro E hE hk
    have hsdiff_ne : (E.cells \ D₁.cells).Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hrev
      have hle_rev : E.cells.card ≤ D₁.cells.card := Finset.card_le_card hrev
      dsimp only [YoungDiagram.card] at hk
      omega
    obtain ⟨c₀, hc₀_mem, hc₀_max⟩ :=
      Finset.exists_max_image (E.cells \ D₁.cells) (fun c ↦ c.1 + c.2) hsdiff_ne
    obtain ⟨hc₀_E_cells, hc₀_not_D₁⟩ := Finset.mem_sdiff.mp hc₀_mem
    have hc₀_corner : E.IsCorner c₀ := by
      rw [isCorner_def]
      refine ⟨(E.mem_cells _).mp hc₀_E_cells, fun hr_mem ↦ ?_, fun hd_mem ↦ ?_⟩
      · by_cases hr_D₁ : (c₀.1, c₀.2 + 1) ∈ D₁.cells
        · exact hc₀_not_D₁ ((D₁.mem_cells _).mpr
            (D₁.up_left_mem le_rfl (Nat.le_succ _) ((D₁.mem_cells _).mp hr_D₁)))
        · have hmax := hc₀_max (c₀.1, c₀.2 + 1)
            (Finset.mem_sdiff.mpr ⟨(E.mem_cells _).mpr hr_mem, hr_D₁⟩)
          omega
      · by_cases hd_D₁ : (c₀.1 + 1, c₀.2) ∈ D₁.cells
        · exact hc₀_not_D₁ ((D₁.mem_cells _).mpr
            (D₁.up_left_mem (Nat.le_succ _) le_rfl ((D₁.mem_cells _).mp hd_D₁)))
        · have hmax := hc₀_max (c₀.1 + 1, c₀.2)
            (Finset.mem_sdiff.mpr ⟨(E.mem_cells _).mpr hd_mem, hd_D₁⟩)
          omega
    have hD₁_le_erase : D₁ ≤ E.erase c₀ := fun x hx ↦
      hc₀_corner.mem_erase_iff.mpr ⟨hE hx, fun heq ↦ hc₀_not_D₁ (heq ▸ (D₁.mem_cells _).mpr hx)⟩
    have herase_card : (E.erase c₀).card + 1 = E.card := hc₀_corner.card_erase
    have hih := ih (E.erase c₀) hD₁_le_erase (by omega)
    rw [TauCeti.standardCount_eq_sum_corners (by omega : 0 < E.card)]
    exact hih.trans (Finset.single_le_sum (f := fun c ↦ TauCeti.standardCount (E.erase c))
      (fun _ _ ↦ Nat.zero_le _) (mem_corners.mpr hc₀_corner))

private theorem standardCount_pos (D : YoungDiagram) : 0 < TauCeti.standardCount D := by
  have h := TauCeti.standardCount_mul_prod_hookLength D
  by_contra h0
  rw [Nat.eq_zero_of_not_pos h0, zero_mul] at h
  exact (Nat.factorial_pos D.card).ne' h.symm

private theorem prod_hookLength_cells_eq (D : YoungDiagram) :
    (∏ c ∈ D.cells, D.hookLength c) =
      (∏ j ∈ Finset.range (D.rowLen 0), D.hookLength (0, j)) *
        (∏ c ∈ (botDiagram D).cells, (botDiagram D).hookLength c) := by
  conv_lhs => rw [cells_eq_rowZero_union_botDiagram D]
  rw [Finset.prod_union (disjoint_rowZero_botDiagram D),
    Finset.prod_image (fun _ _ _ _ h ↦ by injection h),
    Finset.prod_image (fun a _ b _ h ↦ by
      rw [Prod.mk.injEq] at h
      exact Prod.ext (by omega) h.2)]
  exact congrArg ((∏ j ∈ Finset.range (D.rowLen 0), D.hookLength (0, j)) * ·)
    (Finset.prod_congr rfl fun ⟨r, c⟩ hm ↦
      (hookLength_botDiagram (((botDiagram D).mem_cells _).mp hm)).symm)

private theorem prod_range_sub_eq_factorial (m : ℕ) :
    (∏ j ∈ Finset.range m, (m - j)) = m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ', Nat.sub_zero, Nat.factorial_succ, mul_comm (m + 1)]
    exact congrArg (· * (m + 1))
      ((Finset.prod_congr rfl fun k _ ↦ Nat.succ_sub_succ m k).trans ih)

/-- **Multiplicative hook-length tail bound for `D_ν ≤ D_μ` at depth `D`.** -/
theorem standardCount_mul_pow_le_of_le {D_ν D_μ : YoungDiagram} {N D f : ℕ}
    (hle : D_ν ≤ D_μ) (hN : D_μ.card = N) (hrow : D_μ.rowLen 0 = N - D)
    (h2D : 2 * D ≤ N) (hf : D_ν.card = f) :
    TauCeti.standardCount D_ν * (N - 2 * D) ^ (2 * D) ≤
      TauCeti.standardCount D_μ * (N * max D f) ^ D := by
  set d_ν := (botDiagram D_ν).card
  have hbot_μ_card : (botDiagram D_μ).card = D := by
    have h := rowLen_zero_add_card_botDiagram D_μ
    omega
  have hd_le_D : d_ν ≤ D := hbot_μ_card ▸ Finset.card_le_card fun c hc ↦
    ((botDiagram D_μ).mem_cells _).mpr (botDiagram_mono hle (((botDiagram D_ν).mem_cells _).mp hc))
  have hd_le_f : d_ν ≤ f := by
    have h := rowLen_zero_add_card_botDiagram D_ν
    omega
  let P₀_ν := ∏ j ∈ Finset.range (D_ν.rowLen 0), D_ν.hookLength (0, j)
  let Pb_ν := ∏ c ∈ (botDiagram D_ν).cells, (botDiagram D_ν).hookLength c
  have hν_choose : TauCeti.standardCount D_ν ≤
      TauCeti.standardCount (botDiagram D_ν) * f.choose d_ν := by
    have hr0_ν : D_ν.rowLen 0 = f - d_ν := by
      have h := rowLen_zero_add_card_botDiagram D_ν
      omega
    have hrow0_ge : (f - d_ν).factorial ≤ P₀_ν := by
      dsimp only [P₀_ν]
      rw [hr0_ν, ← prod_range_sub_eq_factorial (f - d_ν)]
      refine Finset.prod_le_prod fun j hj ↦ ?_
      have hj_lt := Finset.mem_range.mp hj
      simp only [hookLength_def, armLength_def, hr0_ν]
      omega
    have hf_hl : TauCeti.standardCount D_ν * (P₀_ν * Pb_ν) = f.factorial := by
      have h := TauCeti.standardCount_mul_prod_hookLength D_ν
      rwa [hf, prod_hookLength_cells_eq] at h
    have hb_hl := TauCeti.standardCount_mul_prod_hookLength (botDiagram D_ν)
    have hch := Nat.choose_mul_factorial_mul_factorial hd_le_f
    refine Nat.le_of_mul_le_mul_right ?_
      (Nat.mul_pos (Nat.factorial_pos (f - d_ν)) (Nat.factorial_pos d_ν))
    calc
      TauCeti.standardCount D_ν * ((f - d_ν).factorial * d_ν.factorial) =
          TauCeti.standardCount D_ν * (f - d_ν).factorial *
            (TauCeti.standardCount (botDiagram D_ν) * Pb_ν) := by rw [hb_hl, mul_assoc]
      _ ≤ TauCeti.standardCount D_ν * P₀_ν * (TauCeti.standardCount (botDiagram D_ν) * Pb_ν) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hrow0_ge)
      _ = TauCeti.standardCount (botDiagram D_ν) * (TauCeti.standardCount D_ν * (P₀_ν * Pb_ν)) := by
        ring
      _ = (TauCeti.standardCount (botDiagram D_ν) * f.choose d_ν) *
            ((f - d_ν).factorial * d_ν.factorial) := by
        rw [hf_hl, ← hch]
        ring
  let P₀_μ := ∏ j ∈ Finset.range (D_μ.rowLen 0), D_μ.hookLength (0, j)
  let Pb_μ := ∏ c ∈ (botDiagram D_μ).cells, (botDiagram D_μ).hookLength c
  have hlower_μ : TauCeti.standardCount (botDiagram D_μ) * N.factorial ≤
      TauCeti.standardCount D_μ * N ^ D * (N - 2 * D).factorial * D.factorial := by
    have hrow0_le : P₀_μ ≤ N ^ D * (N - 2 * D).factorial := by
      dsimp only [P₀_μ]
      have hsplit : Finset.range (N - D) = Finset.range D ∪ Finset.Ico D (N - D) := by
        ext j
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      have hdisj : Disjoint (Finset.range D) (Finset.Ico D (N - D)) :=
        Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ by
          rw [Finset.mem_range] at hj₁
          rw [Finset.mem_Ico] at hj₂
          omega
      rw [hrow, hsplit, Finset.prod_union hdisj]
      have hhead : (∏ j ∈ Finset.range D, D_μ.hookLength (0, j)) ≤ N ^ D := by
        rw [show N ^ D = ∏ _j ∈ Finset.range D, N by rw [Finset.prod_const, Finset.card_range]]
        refine Finset.prod_le_prod fun j hj ↦ ?_
        have hj_lt := Finset.mem_range.mp hj
        have hmem0 : (0, j) ∈ D_μ := mem_iff_lt_rowLen.mpr (by
          rw [hrow]
          omega)
        exact (D_μ.card_hook (0, j)).symm.trans_le
          ((Finset.card_le_card (D_μ.hook_subset_cells hmem0)).trans_eq hN)
      have htail : (∏ j ∈ Finset.Ico D (N - D), D_μ.hookLength (0, j)) = (N - 2 * D).factorial := by
        have himg : (Finset.range (N - 2 * D)).image (fun u ↦ D + u) = Finset.Ico D (N - D) := by
          ext j
          simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
          exact ⟨fun ⟨_, hu, heq⟩ ↦ ⟨by omega, by omega⟩, fun hj ↦ ⟨j - D, by omega, by omega⟩⟩
        rw [← himg, Finset.prod_image (fun _ _ _ _ h ↦ by omega),
          ← prod_range_sub_eq_factorial (N - 2 * D)]
        refine Finset.prod_congr rfl fun u hu ↦ ?_
        have hu_lt := Finset.mem_range.mp hu
        have hrl1_le : D_μ.rowLen 1 ≤ D := by
          rw [← rowLen_botDiagram D_μ 0, ← hbot_μ_card]
          have hr1 := PaperLib.YoungDiagram.mul_rowLen_le_card (botDiagram D_μ) 0
          omega
        have hcol1 : D_μ.colLen (D + u) ≤ 1 := by
          by_contra! hgt
          have hlt1 := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hgt : (1, D + u) ∈ D_μ)
          omega
        simp only [hookLength_def, armLength_def, legLength_def, hrow]
        omega
      rw [htail]
      exact Nat.mul_le_mul_right _ hhead
    have hμ_hl : TauCeti.standardCount D_μ * (P₀_μ * Pb_μ) = N.factorial := by
      have h := TauCeti.standardCount_mul_prod_hookLength D_μ
      rwa [hN, prod_hookLength_cells_eq] at h
    have hb_hl : TauCeti.standardCount (botDiagram D_μ) * Pb_μ = D.factorial := by
      have h := TauCeti.standardCount_mul_prod_hookLength (botDiagram D_μ)
      rwa [hbot_μ_card] at h
    calc
      TauCeti.standardCount (botDiagram D_μ) * N.factorial =
          TauCeti.standardCount D_μ * P₀_μ * D.factorial := by
        rw [← hμ_hl, ← hb_hl]
        ring
      _ ≤ TauCeti.standardCount D_μ * (N ^ D * (N - 2 * D).factorial) * D.factorial :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hrow0_le)
      _ = TauCeti.standardCount D_μ * N ^ D * (N - 2 * D).factorial * D.factorial := by ring
  have hfac_pow : ∀ a b : ℕ, a ≤ b → b.factorial ≤ a.factorial * b ^ (b - a) := by
    intro a b hab
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    rw [Nat.add_sub_cancel_left]
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        (a + (k + 1)).factorial = (a + k + 1) * (a + k).factorial := by
          rw [← add_assoc, Nat.factorial_succ]
        _ ≤ (a + (k + 1)) * (a.factorial * (a + (k + 1)) ^ k) :=
          Nat.mul_le_mul (by omega)
            (ih.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) k)))
        _ = a.factorial * (a + (k + 1)) ^ (k + 1) := by
          rw [pow_succ]
          ring
  have hDf_pow : D.factorial * f.choose d_ν ≤ (max D f) ^ D := by
    have hd_ch : d_ν.factorial * f.choose d_ν ≤ f ^ d_ν :=
      Nat.descFactorial_eq_factorial_mul_choose f d_ν ▸ Nat.descFactorial_le_pow f d_ν
    calc
      D.factorial * f.choose d_ν ≤ D ^ (D - d_ν) * (d_ν.factorial * f.choose d_ν) := by
        have hm := Nat.mul_le_mul_right (f.choose d_ν) (hfac_pow d_ν D hd_le_D)
        linarith
      _ ≤ (max D f) ^ (D - d_ν) * (max D f) ^ d_ν :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left D f) _)
          (hd_ch.trans (Nat.pow_le_pow_left (le_max_right D f) _))
      _ = (max D f) ^ D := by rw [← pow_add, Nat.sub_add_cancel hd_le_D]
  have hN_pow : (N - 2 * D).factorial * (N - 2 * D) ^ (2 * D) ≤ N.factorial := by
    have hstep : ∀ k m : ℕ, m.factorial * m ^ k ≤ (m + k).factorial := fun k m ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ← mul_assoc, ← add_assoc, Nat.factorial_succ, mul_comm (m + k + 1)]
        exact Nat.mul_le_mul ih (by omega)
    simpa [Nat.sub_add_cancel h2D] using hstep (2 * D) (N - 2 * D)
  let K := TauCeti.standardCount (botDiagram D_μ) * (N - 2 * D).factorial * D.factorial
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.mul_pos
    (Nat.mul_pos (standardCount_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _) : 0 < K)
  have h1 : TauCeti.standardCount D_ν * D.factorial ≤
      TauCeti.standardCount (botDiagram D_μ) * (max D f) ^ D :=
    (by linarith [Nat.mul_le_mul_right D.factorial hν_choose] :
      TauCeti.standardCount D_ν * D.factorial ≤
        TauCeti.standardCount (botDiagram D_ν) * (D.factorial * f.choose d_ν)).trans
      (Nat.mul_le_mul (standardCount_le_of_le (botDiagram_mono hle)) hDf_pow)
  calc
    TauCeti.standardCount D_ν * (N - 2 * D) ^ (2 * D) * K =
        (TauCeti.standardCount D_ν * D.factorial) *
          (TauCeti.standardCount (botDiagram D_μ) *
            ((N - 2 * D).factorial * (N - 2 * D) ^ (2 * D))) := by
      dsimp only [K]
      ring
    _ ≤ (TauCeti.standardCount (botDiagram D_μ) * (max D f) ^ D) *
          (TauCeti.standardCount D_μ * N ^ D * (N - 2 * D).factorial * D.factorial) :=
      Nat.mul_le_mul h1 ((Nat.mul_le_mul_left _ hN_pow).trans hlower_μ)
    _ = TauCeti.standardCount D_μ * (N * max D f) ^ D * K := by
      dsimp only [K]
      rw [mul_pow]
      ring

end YoungDiagram

namespace Equiv.Perm

section IntermediateDepthCharBound

private theorem min_rimHookRows_eq_aux {μ τ : YoungDiagram} {a b : ℕ}
    (h : μ.IsRimHook τ) (hab : μ.rimHookRows τ = Finset.Icc a b) :
    (μ.rimHookRows τ).min' h.rimHookRows_nonempty = a :=
  le_antisymm
    (Finset.min'_le _ a (hab ▸ Finset.left_mem_Icc.mpr (h.le_of_rimHookRows_eq_Icc hab)))
    (Finset.le_min' _ _ _ fun _ hx ↦ (Finset.mem_Icc.mp (hab ▸ hx)).1)

private theorem spechtCharValue_pascal_mn {D_μ : YoungDiagram} {N D L f : ℕ}
    (hL : 1 ≤ L) (hN : D_μ.card = N) (hrow : D_μ.rowLen 0 = N - D) (h2D : 2 * D ≤ N) :
    ∀ (s m : ℕ) (τ σ : m.Partition),
      YoungDiagram.ofPartition τ ≤ D_μ →
      (σ.parts.filter (L ≤ ·)).card = s →
      (σ.parts.filter (· < L)).sum ≤ f →
      (TauCeti.spechtCharValue τ σ).natAbs * (N - 2 * D) ^ (2 * D) ≤
        (s + (YoungDiagram.botDiagram (YoungDiagram.ofPartition τ)).card / L).choose
          ((YoungDiagram.botDiagram (YoungDiagram.ofPartition τ)).card / L) *
          D ^ ((YoungDiagram.botDiagram (YoungDiagram.ofPartition τ)).card / L) *
          (N * max D f) ^ D * TauCeti.standardCount D_μ := by
  have hbot_μ_card : (YoungDiagram.botDiagram D_μ).card = D := by
    have h := YoungDiagram.rowLen_zero_add_card_botDiagram D_μ
    omega
  have hcol_μ_le : D_μ.colLen 0 ≤ D + 1 := by
    by_contra! hgt
    have hsub : (Finset.range (D + 1)).image (fun r ↦ (r, 0)) ⊆
        (YoungDiagram.botDiagram D_μ).cells := fun x hx ↦ by
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
      rw [YoungDiagram.mem_cells, YoungDiagram.mem_botDiagram_iff, YoungDiagram.mem_iff_lt_colLen]
      have hr_lt := Finset.mem_range.mp hr
      omega
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h),
      Finset.card_range] at hcard_le
    change D + 1 ≤ (YoungDiagram.botDiagram D_μ).card at hcard_le
    omega
  intro s
  induction s with
  | zero =>
    intro m τ σ hτ_le hs0 hsum_le
    have hall_lt : ∀ x ∈ σ.parts, x < L := fun x hx ↦ by
      by_contra hnot
      have hmem : x ∈ σ.parts.filter (L ≤ ·) := Multiset.mem_filter.mpr ⟨hx, Nat.not_lt.mp hnot⟩
      exact (Multiset.card_pos_iff_exists_mem.mpr ⟨x, hmem⟩).ne' hs0
    have hm_le_f : m ≤ f := by
      rw [← σ.parts_sum, ← Multiset.filter_eq_self.mpr hall_lt]
      exact hsum_le
    set q := (YoungDiagram.botDiagram (YoungDiagram.ofPartition τ)).card / L
    have hbot_le : (YoungDiagram.botDiagram (YoungDiagram.ofPartition τ)).card ≤ D :=
      hbot_μ_card ▸ Finset.card_le_card fun c hc ↦ ((YoungDiagram.botDiagram D_μ).mem_cells _).mpr
        (YoungDiagram.botDiagram_mono hτ_le
          (((YoungDiagram.botDiagram (YoungDiagram.ofPartition τ)).mem_cells _).mp hc))
    have h1_le_pq : 1 ≤ (0 + q).choose q * D ^ q := by
      rw [zero_add, Nat.choose_self, one_mul]
      by_cases hq0 : q = 0
      · simp [hq0]
      · refine Nat.pow_pos (Nat.pos_of_ne_zero fun hd0 ↦ hq0 ?_)
        have h0 : (YoungDiagram.botDiagram (YoungDiagram.ofPartition τ)).card = 0 := by omega
        dsimp only [q]
        rw [h0, Nat.zero_div]
    calc
      (TauCeti.spechtCharValue τ σ).natAbs * (N - 2 * D) ^ (2 * D) ≤
          TauCeti.standardCount (YoungDiagram.ofPartition τ) * (N - 2 * D) ^ (2 * D) :=
        Nat.mul_le_mul_right _
          (PaperLib.Equiv.Perm.natAbs_spechtCharValue_le_standardCount τ σ)
      _ ≤ TauCeti.standardCount D_μ * (N * max D m) ^ D :=
        YoungDiagram.standardCount_mul_pow_le_of_le hτ_le hN hrow h2D
          (YoungDiagram.card_ofPartition τ)
      _ ≤ 1 * (N * max D f) ^ D * TauCeti.standardCount D_μ := by
        rw [one_mul, mul_comm]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
          (Nat.mul_le_mul_left N (max_le_max_left D hm_le_f)) D)
      _ ≤ ((0 + q).choose q * D ^ q) * (N * max D f) ^ D * TauCeti.standardCount D_μ :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1_le_pq)
  | succ s ih =>
    intro m τ σ hτ_le hs_succ hsum_le
    classical
    obtain ⟨k, hk_filt⟩ := Multiset.card_pos_iff_exists_mem.mp
      (by omega : 0 < (σ.parts.filter (L ≤ ·)).card)
    obtain ⟨hk_mem, hk_ge⟩ := Multiset.mem_filter.mp hk_filt
    have hmn := TauCeti.spechtCharValue_eq_sum_rimHook_removePart τ σ hk_mem
    let σ' : (m - k).Partition := Nat.Partition.partitionWithPartEquiv
      (Nat.succ_le_of_lt (σ.parts_pos hk_mem)) (Nat.Partition.le_of_mem_parts hk_mem) ⟨σ, hk_mem⟩
    have hσ'_parts : σ'.parts = σ.parts.erase k :=
      Nat.Partition.partitionWithPartEquiv_apply_parts _ _ ⟨σ, hk_mem⟩
    have hσ'_card : (σ'.parts.filter (L ≤ ·)).card = s := by
      have her : (σ.parts.erase k).filter (L ≤ ·) = (σ.parts.filter (L ≤ ·)).erase k := by
        rw [← Multiset.cons_erase hk_mem, Multiset.filter_cons_of_pos _ hk_ge,
          Multiset.erase_cons_head, Multiset.erase_cons_head]
      rw [hσ'_parts, her, Multiset.card_erase_of_mem hk_filt, hs_succ]
      rfl
    have hσ'_sum : (σ'.parts.filter (· < L)).sum ≤ f := by
      have her : (σ.parts.erase k).filter (· < L) = σ.parts.filter (· < L) := by
        rw [← Multiset.cons_erase hk_mem, Multiset.filter_cons_of_neg _ (by omega),
          Multiset.erase_cons_head]
      rwa [hσ'_parts, her]
    set D_τ := YoungDiagram.ofPartition τ
    have hbot_τ_le : (YoungDiagram.botDiagram D_τ).card ≤ D :=
      hbot_μ_card ▸ Finset.card_le_card fun c hc ↦ ((YoungDiagram.botDiagram D_μ).mem_cells _).mpr
        (YoungDiagram.botDiagram_mono hτ_le
          (((YoungDiagram.botDiagram D_τ).mem_cells _).mp hc))
    set q := (YoungDiagram.botDiagram D_τ).card / L
    have hq_le_D : q ≤ D := (Nat.div_le_self _ _).trans hbot_τ_le
    let S_rim := (Finset.univ : Finset (m - k).Partition).filter
      fun τ' ↦ D_τ.IsRimHook (YoungDiagram.ofPartition τ')
    have htri : (TauCeti.spechtCharValue τ σ).natAbs ≤
        ∑ τ' ∈ S_rim, (TauCeti.spechtCharValue τ' σ').natAbs := by
      rw [hmn]
      change (∑ τ' ∈ S_rim, (-1) ^ D_τ.rimHookHeight (YoungDiagram.ofPartition τ') *
        TauCeti.spechtCharValue τ' σ').natAbs ≤ _
      have haux : ∀ u : Finset (m - k).Partition,
          (∑ τ' ∈ u, (-1) ^ D_τ.rimHookHeight (YoungDiagram.ofPartition τ') *
            TauCeti.spechtCharValue τ' σ').natAbs ≤
          ∑ τ' ∈ u, (TauCeti.spechtCharValue τ' σ').natAbs := fun u ↦ by
        induction u using Finset.cons_induction with
        | empty => simp
        | cons a u _ ihu =>
          rw [Finset.sum_cons, Finset.sum_cons]
          refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ ihu)
          rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul]
      exact haux S_rim
    let minRow : ∀ x : {τ' // τ' ∈ S_rim}, ℕ := fun x ↦
      (D_τ.rimHookRows (YoungDiagram.ofPartition x.val)).min'
        (Finset.mem_filter.mp x.property).2.rimHookRows_nonempty
    have hminRow_eq : ∀ (x : {τ' // τ' ∈ S_rim}) {a b : ℕ},
        D_τ.rimHookRows (YoungDiagram.ofPartition x.val) = Finset.Icc a b → minRow x = a :=
      fun x {_ _} hab ↦ min_rimHookRows_eq_aux (Finset.mem_filter.mp x.property).2 hab
    let S₀ := S_rim.attach.filter fun x ↦ minRow x = 0
    let S₁ := S_rim.attach.filter fun x ↦ 1 ≤ minRow x
    have hS_part : S_rim.attach = S₀ ∪ S₁ := by
      ext x
      simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_attach, true_and]
      rcases Nat.eq_zero_or_pos (minRow x) with h0 | hp
      · exact ⟨fun _ ↦ Or.inl h0, fun _ ↦ trivial⟩
      · exact ⟨fun _ ↦ Or.inr hp, fun _ ↦ trivial⟩
    have hS_disj := (Finset.disjoint_left (s := S₀) (t := S₁)).mpr fun _ h0 h1 ↦ by
      have ha := (Finset.mem_filter.mp h0).2
      have hb := (Finset.mem_filter.mp h1).2
      omega
    have hS₀_card : S₀.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ by
      have hx0 := (Finset.mem_filter.mp hx).2
      have hy0 := (Finset.mem_filter.mp hy).2
      have hrx := (Finset.mem_filter.mp x.property).2
      have hry := (Finset.mem_filter.mp y.property).2
      obtain ⟨ax, bx, _, habx⟩ := hrx.exists_rimHookRows_eq_Icc
      obtain ⟨ay, by_, _, haby⟩ := hry.exists_rimHookRows_eq_Icc
      have hax : ax = 0 := (hminRow_eq x habx).symm.trans hx0
      have hay : ay = 0 := (hminRow_eq y haby).symm.trans hy0
      subst hax
      subst hay
      exact Subtype.ext (YoungDiagram.ofPartition_injective
        (PaperLib.YoungDiagram.IsRimHook.eq_of_card_eq_of_min_rimHookRows_eq hrx hry
          (by rw [YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition]) habx haby))
    have hS₁_card : S₁.card ≤ D := by
      let f_row : {x // x ∈ S₁} → Fin D := fun ⟨x, hx⟩ ↦
        have h1 : 1 ≤ minRow x := (Finset.mem_filter.mp hx).2
        have hr := (Finset.mem_filter.mp x.property).2
        ⟨minRow x - 1, by
          obtain ⟨a, b, _, hab⟩ := hr.exists_rimHookRows_eq_Icc
          have hmin := hminRow_eq x hab
          have hb_col := hr.lt_colLen_of_rimHookRows_eq_Icc hab
          have hle_ab := hr.le_of_rimHookRows_eq_Icc hab
          have hcol_le := YoungDiagram.colLen_le_of_le hτ_le 0
          omega⟩
      have hf_inj : Function.Injective f_row := fun ⟨x, hx⟩ ⟨y, hy⟩ heq ↦ by
        have hx1 := (Finset.mem_filter.mp hx).2
        have hy1 := (Finset.mem_filter.mp hy).2
        have hrx := (Finset.mem_filter.mp x.property).2
        have hry := (Finset.mem_filter.mp y.property).2
        obtain ⟨ax, bx, _, habx⟩ := hrx.exists_rimHookRows_eq_Icc
        obtain ⟨ay, by_, _, haby⟩ := hry.exists_rimHookRows_eq_Icc
        have hv : minRow x - 1 = minRow y - 1 := congrArg Fin.val heq
        rw [hminRow_eq x habx] at hx1 hv
        rw [hminRow_eq y haby] at hy1 hv
        have ha_eq : ax = ay := by omega
        subst ha_eq
        exact Subtype.ext (Subtype.ext (YoungDiagram.ofPartition_injective
          (PaperLib.YoungDiagram.IsRimHook.eq_of_card_eq_of_min_rimHookRows_eq hrx hry
            (by rw [YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition]) habx haby)))
      exact (Fintype.card_coe _).symm.trans_le
        ((Fintype.card_le_of_injective f_row hf_inj).trans_eq (Fintype.card_fin D))
    let B := (N * max D f) ^ D * TauCeti.standardCount D_μ
    let F (s' q' : ℕ) : ℕ := (s' + q').choose q' * D ^ q'
    have hFB_eq (s' q' : ℕ) :
        (s' + q').choose q' * D ^ q' * (N * max D f) ^ D * TauCeti.standardCount D_μ =
          F s' q' * B := by
      dsimp only [F, B]
      ring
    have hF_mono : ∀ s' q₁ q₂ : ℕ, q₁ ≤ q₂ → q₂ ≤ D → F s' q₁ * B ≤ F s' q₂ * B := by
      intro s' q₁ q₂ hq hqD
      refine Nat.mul_le_mul_right B ?_
      by_cases hD0 : D = 0
      · have h1 : q₁ = 0 := by omega
        have h2 : q₂ = 0 := by omega
        rw [h1, h2]
      · have hD1 : 1 ≤ D := Nat.pos_of_ne_zero hD0
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hq
        clear hq hqD
        induction d with
        | zero => simp
        | succ d ihd =>
          have hch_le : (s' + (q₁ + d)).choose (q₁ + d) ≤
              (s' + (q₁ + d + 1)).choose (q₁ + d + 1) := by
            rw [← add_assoc s' (q₁ + d) 1, Nat.choose_succ_succ]
            exact Nat.le_add_right _ _
          calc
            F s' q₁ ≤ (s' + (q₁ + d + 1)).choose (q₁ + d + 1) * D ^ (q₁ + d) * 1 := by
              rw [mul_one]
              exact ihd.trans (Nat.mul_le_mul_right _ hch_le)
            _ ≤ (s' + (q₁ + d + 1)).choose (q₁ + d + 1) * D ^ (q₁ + d) * D :=
              Nat.mul_le_mul_left _ hD1
            _ = F s' (q₁ + (d + 1)) := by
              dsimp only [F]
              rw [← add_assoc q₁ d 1, pow_succ, mul_assoc]
    have hS₀_term : ∀ x ∈ S₀,
        (TauCeti.spechtCharValue x.val σ').natAbs * (N - 2 * D) ^ (2 * D) ≤ F s q * B := by
      intro x _
      have hr := (Finset.mem_filter.mp x.property).2
      have hq' : (YoungDiagram.botDiagram (YoungDiagram.ofPartition x.val)).card / L ≤ q :=
        Nat.div_le_div_right (Finset.card_le_card fun c hc ↦
          ((YoungDiagram.botDiagram D_τ).mem_cells _).mpr
            (YoungDiagram.botDiagram_mono hr.le
              (((YoungDiagram.botDiagram (YoungDiagram.ofPartition x.val)).mem_cells _).mp hc)))
      have hih := ih (m - k) x.val σ' (hr.le.trans hτ_le) hσ'_card hσ'_sum
      rw [hFB_eq] at hih
      exact hih.trans (hF_mono s _ q hq' hq_le_D)
    have hS₁_bot : ∀ x ∈ S₁,
        (YoungDiagram.botDiagram (YoungDiagram.ofPartition x.val)).card + k =
          (YoungDiagram.botDiagram D_τ).card := by
      intro x hx
      have h1 : 1 ≤ minRow x := (Finset.mem_filter.mp hx).2
      have hr := (Finset.mem_filter.mp x.property).2
      obtain ⟨a, b, _, hab⟩ := hr.exists_rimHookRows_eq_Icc
      have ha1 : 1 ≤ a := (hminRow_eq x hab) ▸ h1
      have hr0_eq : (YoungDiagram.ofPartition x.val).rowLen 0 = D_τ.rowLen 0 :=
        YoungDiagram.rowLen_eq_of_notMem_rimHookRows hr.le (by
          rw [hab, Finset.mem_Icc]
          omega)
      have hc_τ := YoungDiagram.rowLen_zero_add_card_botDiagram D_τ
      have hc_x := YoungDiagram.rowLen_zero_add_card_botDiagram (YoungDiagram.ofPartition x.val)
      have hc_m : D_τ.card = m := YoungDiagram.card_ofPartition τ
      have hc_mk : (YoungDiagram.ofPartition x.val).card = m - k :=
          YoungDiagram.card_ofPartition x.val
      have hk_le_m : k ≤ m := Nat.Partition.le_of_mem_parts hk_mem
      omega
    have hsum_bound : (∑ x ∈ S_rim.attach,
        (TauCeti.spechtCharValue x.val σ').natAbs * (N - 2 * D) ^ (2 * D)) ≤ F (s + 1) q * B := by
      rw [hS_part, Finset.sum_union hS_disj]
      have hb0 : (∑ x ∈ S₀, (TauCeti.spechtCharValue x.val σ').natAbs * (N - 2 * D) ^ (2 * D)) ≤
          F s q * B := by
        refine (Finset.sum_le_sum hS₀_term).trans ?_
        rw [Finset.sum_const, smul_eq_mul]
        exact (Nat.mul_le_mul_right _ hS₀_card).trans_eq (one_mul _)
      rcases Nat.eq_zero_or_pos q with hq0 | hq_pos
      · have hS₁_emp : S₁ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
          have hb_eq := hS₁_bot x hx
          have hlt_L := Nat.lt_of_div_eq_zero hL hq0
          omega
        rw [hS₁_emp, Finset.sum_empty, add_zero]
        have hF0 : F s q = F (s + 1) q := by simp [F, hq0]
        rwa [← hF0]
      · have hS₁_term : ∀ x ∈ S₁,
            (TauCeti.spechtCharValue x.val σ').natAbs * (N - 2 * D) ^ (2 * D) ≤
              F s (q - 1) * B := by
          intro x hx
          have hr := (Finset.mem_filter.mp x.property).2
          have hb_eq := hS₁_bot x hx
          have hq' : (YoungDiagram.botDiagram (YoungDiagram.ofPartition x.val)).card / L ≤
              q - 1 := by
            have hle_sub : (YoungDiagram.botDiagram (YoungDiagram.ofPartition x.val)).card + L ≤
                (YoungDiagram.botDiagram D_τ).card := by omega
            have hd := Nat.div_le_div_right (c := L) hle_sub
            rw [Nat.add_div_right _ hL] at hd
            change _ + 1 ≤ q at hd
            omega
          have hih := ih (m - k) x.val σ' (hr.le.trans hτ_le) hσ'_card hσ'_sum
          rw [hFB_eq] at hih
          exact hih.trans (hF_mono s _ (q - 1) hq' (by omega))
        have hb1 : (∑ x ∈ S₁, (TauCeti.spechtCharValue x.val σ').natAbs * (N - 2 * D) ^ (2 * D)) ≤
            D * (F s (q - 1) * B) := by
          refine (Finset.sum_le_sum hS₁_term).trans ?_
          rw [Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ hS₁_card
        have hpascal : F s q + D * F s (q - 1) ≤ F (s + 1) q := by
          set q' := q - 1
          have hq_eq : q = q' + 1 := (Nat.sub_add_cancel hq_pos).symm
          dsimp only [F]
          rw [hq_eq, pow_succ]
          have hmono_ch : (s + q').choose q' ≤ (s + q' + 1).choose q' :=
            Nat.choose_le_choose q' (Nat.le_succ _)
          have hch_eq : (s + (q' + 1)).choose (q' + 1) + (s + q' + 1).choose q' =
              (s + 1 + (q' + 1)).choose (q' + 1) := by
            rw [show s + 1 + (q' + 1) = (s + q' + 1) + 1 by omega, ← add_assoc s q' 1,
              Nat.choose_succ_succ, add_comm]
            rfl
          calc
            (s + (q' + 1)).choose (q' + 1) * (D ^ q' * D) + D * ((s + q').choose q' * D ^ q') =
                ((s + (q' + 1)).choose (q' + 1) + (s + q').choose q') * (D ^ q' * D) := by ring
            _ ≤ ((s + (q' + 1)).choose (q' + 1) + (s + q' + 1).choose q') * (D ^ q' * D) :=
              Nat.mul_le_mul_right _ (Nat.add_le_add_left hmono_ch _)
            _ = (s + 1 + (q' + 1)).choose (q' + 1) * (D ^ q' * D) := by rw [hch_eq]
        exact (Nat.add_le_add hb0 hb1).trans
          ((by ring : F s q * B + D * (F s (q - 1) * B) = (F s q + D * F s (q - 1)) * B).trans_le
            (Nat.mul_le_mul_right B hpascal))
    rw [hFB_eq]
    exact (Nat.mul_le_mul_right _ htri).trans
      ((Finset.sum_mul _ _ _).trans_le (((Finset.sum_attach S_rim _).symm).trans_le hsum_bound))

/-- **Pascal Murnaghan–Nakayama Specht character bound.** -/
theorem natAbs_spechtChar_mul_pow_le_of_sum_parts_lt {N D L f : ℕ}
    (hL : 1 ≤ L) (h2D : 2 * D ≤ N) {μ : N.Partition}
    (hdepth : (YoungDiagram.ofPartition μ).rowLen 0 = N - D ∨
      (YoungDiagram.ofPartition μ).colLen 0 = N - D)
    {g : Equiv.Perm (Fin N)} (hparts : (g.partition.parts.filter (· < L)).sum ≤ f) :
    (TauCeti.spechtChar μ g).natAbs * (N - 2 * D) ^ (2 * D) ≤
      (N + D / L).choose (D / L) * D ^ (D / L) * (N * max D f) ^ D *
        TauCeti.standardCount (YoungDiagram.ofPartition μ) := by
  have hcard_le_sum : ∀ ms : Multiset ℕ, (∀ x ∈ ms, 1 ≤ x) → ms.card ≤ ms.sum := fun ms ↦ by
    induction ms using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      intro h1
      rw [Multiset.card_cons, Multiset.sum_cons, Nat.add_comm t.card 1]
      exact Nat.add_le_add (h1 a (Multiset.mem_cons_self a t))
        (ih fun x hx ↦ h1 x (Multiset.mem_cons_of_mem hx))
  have hrow_case : ∀ ν : N.Partition, (YoungDiagram.ofPartition ν).rowLen 0 = N - D →
      (TauCeti.spechtChar ν g).natAbs * (N - 2 * D) ^ (2 * D) ≤
        (N + D / L).choose (D / L) * D ^ (D / L) * (N * max D f) ^ D *
          TauCeti.standardCount (YoungDiagram.ofPartition ν) := fun ν hrow ↦ by
    let ρ := (TauCeti.partitionEquivConjClasses N).symm (ConjClasses.mk g)
    have hρ_parts : ρ.parts = g.partition.parts :=
      TauCeti.parts_partitionEquivConjClasses_symm_mk N g
    have hs_le : (ρ.parts.filter (L ≤ ·)).card ≤ N :=
      (Multiset.card_le_card (Multiset.filter_le _ _)).trans
        ((hcard_le_sum ρ.parts fun _ hx ↦ ρ.parts_pos hx).trans_eq ρ.parts_sum)
    have hbot_card : (YoungDiagram.botDiagram (YoungDiagram.ofPartition ν)).card = D := by
      have h1 := YoungDiagram.rowLen_zero_add_card_botDiagram (YoungDiagram.ofPartition ν)
      have h2 := YoungDiagram.card_ofPartition ν
      omega
    have hpmn := spechtCharValue_pascal_mn hL (YoungDiagram.card_ofPartition ν) hrow h2D
      _ N ν ρ le_rfl rfl (hρ_parts ▸ hparts)
    rw [← TauCeti.spechtChar_eq_value ν g, hbot_card] at hpmn
    exact hpmn.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.choose_le_choose (D / L) (Nat.add_le_add_right hs_le _)))))
  rcases hdepth with hrow | hcol
  · exact hrow_case μ hrow
  · have hrow_conj : (YoungDiagram.ofPartition μ.conjugate).rowLen 0 = N - D := by
      rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose, hcol]
    have habs_eq : (TauCeti.spechtChar μ.conjugate g).natAbs =
        (TauCeti.spechtChar μ g).natAbs := by
      rw [TauCeti.spechtChar_conjugate, Int.natAbs_mul]
      rcases Int.units_eq_one_or (Equiv.Perm.sign g) with hs | hs
      · simp [hs]
      · simp [hs]
    simpa only [habs_eq, YoungDiagram.ofPartition_conjugate, TauCeti.standardCount_transpose] using
      hrow_case μ.conjugate hrow_conj

end IntermediateDepthCharBound

end Equiv.Perm

/-! ### 3. Subgroup invariant-dimension trace bound and random-conjugate projection contraction -/

namespace ContRepresentation

section RandomConjugateProjections

private theorem starProjection_eq_avg_invariants {H U : Type*} [Group H] [Fintype H]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
    (π : ContRepresentation ℂ H U) (hπ : π.IsUnitary) :
    let _ : π.invariants.HasOrthogonalProjection :=
      Submodule.HasOrthogonalProjection.ofCompleteSpace _
    (π.invariants.starProjection).toLinearMap =
      ((Fintype.card H : ℂ)⁻¹) • ∑ h : H, (π h).toLinearMap := by
  let _ : CompleteSpace U := FiniteDimensional.completeSpace ℂ U
  let W := π.invariants
  let _ : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  let A : U →ₗ[ℂ] U := ((Fintype.card H : ℂ)⁻¹) • ∑ h : H, (π h).toLinearMap
  have hcard_ne : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine LinearMap.ext fun u ↦ ?_
  have hAu_mem : A u ∈ W := fun g ↦ by
    dsimp only [A]
    rw [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
    refine congrArg (((Fintype.card H : ℂ)⁻¹) • ·) ?_
    rw [Finset.sum_congr rfl fun h _ ↦
      show π g ((π h).toLinearMap u) = (π (g * h)).toLinearMap u from
        (apply_mul_apply π g h u).symm]
    exact Fintype.sum_equiv (Equiv.mulLeft g)
      (fun h : H ↦ (π (g * h)).toLinearMap u) (fun h : H ↦ (π h).toLinearMap u) (fun _ ↦ rfl)
  have hAu_sub_orth : u - A u ∈ Wᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [inner_sub_right, sub_eq_zero]
    dsimp only [A]
    rw [LinearMap.smul_apply, LinearMap.sum_apply, inner_smul_right, inner_sum]
    have hterm (h : H) : ⟪w, (π h).toLinearMap u⟫_ℂ = ⟪w, u⟫_ℂ := by
      conv_lhs => rw [← hw h]
      exact isUnitary_inner_map hπ h w u
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_ne]
  have hdiff_mem : W.starProjection u - A u ∈ W ⊓ Wᗮ :=
    ⟨W.sub_mem (Submodule.starProjection_apply_mem W u) hAu_mem, by
      rw [show W.starProjection u - A u = (u - A u) - (u - W.starProjection u) by abel]
      exact Wᗮ.sub_mem hAu_sub_orth (Submodule.sub_starProjection_mem_orthogonal u)⟩
  rw [Submodule.inf_orthogonal_eq_bot] at hdiff_mem
  exact sub_eq_zero.mp ((Submodule.mem_bot ℂ).mp hdiff_mem)

private theorem trace_starProjection_eq_finrank {U : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
    (W : Submodule ℂ U) :
    let _ : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
    LinearMap.trace ℂ U (W.starProjection).toLinearMap = (Module.finrank ℂ W : ℂ) := by
  let _ : CompleteSpace U := FiniteDimensional.completeSpace ℂ U
  let _ : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  let P := W.starProjection
  have hPw (w : W) : P (w : U) = (w : U) := Submodule.starProjection_eq_self_iff.mpr w.property
  have hPwp (wp : Wᗮ) : P (wp : U) = 0 := by
    have hm : P (wp : U) ∈ W ⊓ Wᗮ := ⟨Submodule.starProjection_apply_mem W _, by
      simpa using Wᗮ.sub_mem wp.property (Submodule.sub_starProjection_mem_orthogonal (K :=
          W) (wp : U))⟩
    rw [Submodule.inf_orthogonal_eq_bot] at hm
    exact (Submodule.mem_bot ℂ).mp hm
  let eqv : U ≃ₗ[ℂ] W × Wᗮ :=
    { toFun := fun u ↦ (⟨P u, Submodule.starProjection_apply_mem W u⟩,
        ⟨u - P u, Submodule.sub_starProjection_mem_orthogonal u⟩)
      invFun := fun p ↦ (p.1 : U) + (p.2 : U)
      left_inv := fun u ↦ add_sub_cancel (P u) u
      right_inv := fun ⟨w, wp⟩ ↦ Prod.ext (Subtype.ext (by simp [map_add, hPw w, hPwp wp]))
        (Subtype.ext (by simp [map_add, hPw w, hPwp wp]))
      map_add' := fun x y ↦ Prod.ext
        (Subtype.ext (by simp only [map_add, Prod.mk_add_mk, Submodule.coe_add]))
        (Subtype.ext (by
          simp only [map_add, Prod.mk_add_mk, Submodule.coe_add]
          abel))
      map_smul' := fun c x ↦ Prod.ext
        (Subtype.ext (by simp only [map_smul, RingHom.id_apply, Prod.smul_mk, SetLike.val_smul]))
        (Subtype.ext (by
          simp only [map_smul, RingHom.id_apply, Prod.smul_mk, SetLike.val_smul, smul_sub])) }
  have hconj : eqv.conj P.toLinearMap =
      LinearMap.prodMap (LinearMap.id : W →ₗ[ℂ] W) (0 : Wᗮ →ₗ[ℂ] Wᗮ) :=
    LinearMap.ext fun ⟨w, wp⟩ ↦ Prod.ext
      (Subtype.ext (by
        change P (P ((w : U) + (wp : U))) = (w : U)
        simp [map_add, hPw w, hPwp wp]))
      (Subtype.ext (by
        change P ((w : U) + (wp : U)) - P (P ((w : U) + (wp : U))) = 0
        simp [map_add, hPw w, hPwp wp]))
  have htr := LinearMap.trace_conj' P.toLinearMap eqv
  rw [hconj, LinearMap.trace_prodMap', LinearMap.trace_id, map_zero, add_zero] at htr
  exact htr.symm

/-- **Invariant-subspace dimension bound via character norms.** -/
theorem finrank_invariants_le_avg_norm_trace {G U : Type*} [Group G]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
    (π : ContRepresentation ℂ G U) (hπ : π.IsUnitary)
    (H' : Subgroup G) [Fintype H'] :
    (Fintype.card H' : ℝ) * (Module.finrank ℂ ((π.restrict H'.subtype).invariants) : ℝ) ≤
      ∑ h : H', ‖LinearMap.trace ℂ U (π h.val).toLinearMap‖ := by
  let _ : CompleteSpace U := FiniteDimensional.completeSpace ℂ U
  have hunit' : (π.restrict H'.subtype).IsUnitary :=
    (isUnitary_iff_norm_map _).mpr fun h u ↦ hπ.norm_map h.val u
  have havg := congrArg (LinearMap.trace ℂ U)
    (starProjection_eq_avg_invariants (π.restrict H'.subtype) hunit')
  rw [trace_starProjection_eq_finrank, map_smul, map_sum, smul_eq_mul] at havg
  have hcard_ne : (Fintype.card H' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmul : (Fintype.card H' : ℂ) *
      (Module.finrank ℂ ((π.restrict H'.subtype).invariants) : ℂ) =
      ∑ h : H', LinearMap.trace ℂ U (π h.val).toLinearMap := by
    rw [havg, mul_inv_cancel_left₀ hcard_ne]
    rfl
  have hnorm := congrArg (‖·‖) hmul
  rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast] at hnorm
  exact hnorm.le.trans (norm_sum_le _ _)

private def iterConjOp {G U : Type*} [AddCommMonoid U] [Module ℂ U]
    [TopologicalSpace U] (Q : G → U →L[ℂ] U) : ∀ k : ℕ, (Fin k → G) → U →L[ℂ] U
  | 0, _ => ContinuousLinearMap.id ℂ U
  | k + 1, w => (Q (w 0)).comp (iterConjOp Q k (fun j ↦ w j.succ))

/-- **Random-conjugate invariant-projection contraction.** -/
theorem exists_conjugates_displacement_of_sum_lt_one {G : Type*} [Group G] [Finite G]
    [DecidableEq G] {Γ H' : Subgroup G} (hH : H' ≤ Γ)
    {S : Finset Γ} {ε : ℝ} (hε : 0 < ε)
    (hkaz : ε ≤ Group.kazhdanConstant Γ (S : Set Γ))
    {m : ℕ} (hm : 1 ≤ m)
    {I : Type*} [Fintype I] {U : I → Type*}
    [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℂ (U i)]
    [∀ i, FiniteDimensional ℂ (U i)] [∀ i, Nontrivial (U i)]
    (π : ∀ i : I, ContRepresentation ℂ G (U i))
    (hπ : ∀ i : I, (π i).IsUnitary)
    (hirr : ∀ (i : I) (W : Submodule ℂ (U i)),
      (∀ g : G, ∀ w ∈ W, π i g w ∈ W) → W = ⊥ ∨ W = ⊤)
    (hsum : (∑ i : I, 4 * (Module.finrank ℂ (U i) : ℝ) *
      ((Module.finrank ℂ (((π i).restrict H'.subtype).invariants) : ℝ) /
        (Module.finrank ℂ (U i) : ℝ)) ^ m) < 1) :
    ∃ W : Finset G, W.card ≤ m ∧
      ∀ (i : I) (u : U i), ‖u‖ = 1 →
        ∃ g ∈ S.image Subtype.val ∪ W, ε / (6 * (m : ℝ)) ≤ ‖π i g u - u‖ := by
  let hH'_le := hH
  let S_Γ := S
  let ε_Γ := ε
  let hε_Γ := hε
  let hkaz_Γ := hkaz
  let hsum_lt := hsum
  let _ : Fintype G := Fintype.ofFinite G
  let _ : ∀ i : I, CompleteSpace (U i) := fun i ↦ FiniteDimensional.completeSpace ℂ (U i)
  let WH (i : I) : Submodule ℂ (U i) := ((π i).restrict H'.subtype).invariants
  let WΓ (i : I) : Submodule ℂ (U i) := ((π i).restrict Γ.subtype).invariants
  let _ : ∀ i : I, (WH i).HasOrthogonalProjection :=
    fun i ↦ Submodule.HasOrthogonalProjection.ofCompleteSpace (WH i)
  let _ : ∀ i : I, (WΓ i).HasOrthogonalProjection :=
    fun i ↦ Submodule.HasOrthogonalProjection.ofCompleteSpace (WΓ i)
  let P (i : I) : U i →L[ℂ] U i := (WH i).starProjection
  let Q (i : I) (g : G) : U i →L[ℂ] U i := (π i g).comp ((P i).comp (π i g⁻¹))
  have hP_norm_le (i : I) (x : U i) : ‖P i x‖ ≤ ‖x‖ := by
    have horth : ⟪P i x, x - P i x⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal (WH i) (x - P i x)).mp
        (Submodule.sub_starProjection_mem_orthogonal x) (P i x)
        (Submodule.starProjection_apply_mem (WH i) x)
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (P i x) (x - P i x) horth
    rw [add_sub_cancel] at hpyth
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [norm_nonneg (x - P i x)])
  have hQ_norm_le (i : I) (g : G) (x : U i) : ‖Q i g x‖ ≤ ‖x‖ := by
    change ‖π i g (P i (π i g⁻¹ x))‖ ≤ ‖x‖
    rw [(hπ i).norm_map g]
    exact (hP_norm_le i _).trans_eq ((hπ i).norm_map g⁻¹ x)
  have hQ_self_inner (i : I) (g : G) (x : U i) : ⟪Q i g x, Q i g x⟫_ℂ = ⟪Q i g x, x⟫_ℂ := by
    let y := π i g⁻¹ x
    change ⟪π i g (P i y), π i g (P i y)⟫_ℂ = ⟪π i g (P i y), x⟫_ℂ
    rw [isUnitary_inner_map (hπ i) g]
    have h0 : ⟪P i y, y - P i y⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal (WH i) (y - P i y)).mp
        (Submodule.sub_starProjection_mem_orthogonal y) (P i y)
        (Submodule.starProjection_apply_mem (WH i) y)
    have hy : ⟪P i y, P i y⟫_ℂ = ⟪P i y, y⟫_ℂ :=
      (sub_eq_zero.mp ((inner_sub_right (P i y) y (P i y)).symm.trans h0)).symm
    have hgx : π i g y = x := by
      dsimp only [y]
      rw [← apply_mul_apply, mul_inv_cancel, map_one, one_apply_eq_self]
    rw [hy, ← hgx]
    exact (isUnitary_inner_map (hπ i) g (P i y) y).symm
  have hQ_sum (i : I) : (∑ g : G, (Q i g).toLinearMap) =
      (((Fintype.card G : ℂ) * (Module.finrank ℂ (WH i) : ℂ)) /
        (Module.finrank ℂ (U i) : ℂ)) • LinearMap.id := by
    let S : U i →ₗ[ℂ] U i := ∑ g : G, (Q i g).toLinearMap
    have hcomm : ∀ x : G, S ∘ₗ (π i x).toLinearMap = (π i x).toLinearMap ∘ₗ S := fun x ↦ by
      ext u
      simp only [S, LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
      change (∑ d : G, Q i d (π i x u)) = ∑ g : G, π i x (Q i g u)
      have hterm (g : G) : π i x (Q i g u) = Q i (x * g) (π i x u) := by
        change π i x (π i g (P i (π i g⁻¹ u))) =
          π i (x * g) (P i (π i (x * g)⁻¹ (π i x u)))
        rw [← apply_mul_apply, ← apply_mul_apply, show (x * g)⁻¹ * x = g⁻¹ by group]
      simp_rw [hterm]
      exact (Fintype.sum_equiv (Equiv.mulLeft x)
        (fun g : G ↦ Q i (x * g) (π i x u)) (fun g : G ↦ Q i g (π i x u)) (fun _ ↦ rfl)).symm
    have hS := eq_trace_div_finrank_smul_of_irreducible
      ((π i).toRepresentation ℂ G (U i)) (hirr i) S hcomm
    have htr_g (g : G) : LinearMap.trace ℂ (U i) (Q i g).toLinearMap =
        (Module.finrank ℂ (WH i) : ℂ) := by
      let eqv : U i ≃ₗ[ℂ] U i :=
        { toFun := π i g, invFun := π i g⁻¹,
          left_inv := fun v ↦ by rw [← apply_mul_apply, inv_mul_cancel, map_one, one_apply_eq_self],
          right_inv := fun v ↦ by
            rw [← apply_mul_apply, mul_inv_cancel, map_one, one_apply_eq_self],
          map_add' := map_add (π i g), map_smul' := map_smul (π i g) }
      have hconj : (Q i g).toLinearMap = eqv.conj (P i).toLinearMap := LinearMap.ext fun _ ↦ rfl
      rw [hconj, LinearMap.trace_conj', trace_starProjection_eq_finrank]
    have htr_S : LinearMap.trace ℂ (U i) S =
        (Fintype.card G : ℂ) * (Module.finrank ℂ (WH i) : ℂ) := by
      dsimp only [S]
      rw [map_sum, Finset.sum_congr rfl fun g _ ↦ htr_g g, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    rwa [htr_S] at hS
  have hQ_step_sq (i : I) (y : U i) :
      (∑ g : G, ‖Q i g y‖ ^ 2) =
        ((Fintype.card G : ℝ) * (Module.finrank ℂ (WH i) : ℝ) /
          (Module.finrank ℂ (U i) : ℝ)) * ‖y‖ ^ 2 := by
    have hre_g (g : G) : ‖Q i g y‖ ^ 2 = RCLike.re ⟪Q i g y, y⟫_ℂ := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (Q i g y), hQ_self_inner i g y]
    simp_rw [hre_g]
    rw [← map_sum, ← sum_inner]
    have hsum_y := LinearMap.congr_fun (hQ_sum i) y
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.id_apply] at hsum_y
    change RCLike.re ⟪∑ x : G, (Q i x).toLinearMap y, y⟫_ℂ = _
    set r_sc : ℝ := (Fintype.card G : ℝ) * (Module.finrank ℂ (WH i) : ℝ) /
      (Module.finrank ℂ (U i) : ℝ)
    have hsum_r : (∑ x : G, (Q i x).toLinearMap y) = ((r_sc : ℝ) : ℂ) • y := by
      rw [hsum_y]
      dsimp only [r_sc]
      push_cast
      rfl
    have hcast : (r_sc : ℂ) * ((‖y‖ : ℂ) ^ 2) = ((r_sc * ‖y‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hsum_r, inner_smul_left, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      RCLike.re_to_complex, Complex.conj_ofReal, hcast, Complex.ofReal_re]
  have hiter_exp : ∀ (k : ℕ) (i : I) (v : U i),
      (∑ w : Fin k → G, ‖iterConjOp (Q i) k w v‖ ^ 2) =
        ((Fintype.card G : ℝ) : ℝ) ^ k *
          ((Module.finrank ℂ (WH i) : ℝ) / (Module.finrank ℂ (U i) : ℝ)) ^ k * ‖v‖ ^ 2 := fun k ↦ by
    induction k with
    | zero =>
      intro i v
      simp [iterConjOp, Finset.univ_unique]
    | succ k ih =>
      intro i v
      let e : (G × (Fin k → G)) ≃ (Fin (k + 1) → G) :=
        { toFun := fun p ↦ Fin.cons p.1 p.2
          invFun := fun w ↦ (w 0, fun j ↦ w j.succ)
          left_inv := fun ⟨g, w'⟩ ↦ by simp
          right_inv := fun w ↦ funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j }
      rw [← Fintype.sum_equiv e
        (fun p : G × (Fin k → G) ↦ ‖Q i p.1 (iterConjOp (Q i) k p.2 v)‖ ^ 2)
        (fun w : Fin (k + 1) → G ↦ ‖iterConjOp (Q i) (k + 1) w v‖ ^ 2)
        (fun ⟨g, w'⟩ ↦ by simp [e, iterConjOp]), Fintype.sum_prod_type_right]
      simp_rw [hQ_step_sq i, ← Finset.mul_sum, ih i v]
      ring
  let b (i : I) := stdOrthonormalBasis ℂ (U i)
  have hG_pow_pos : (0 : ℝ) < (Fintype.card G : ℝ) ^ m :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) m
  let score (w : Fin m → G) : ℝ :=
    ∑ i : I, 4 * ∑ j : Fin (Module.finrank ℂ (U i)), ‖iterConjOp (Q i) m w (b i j)‖ ^ 2
  have hsum_score : (∑ w : Fin m → G, score w) < (Fintype.card (Fin m → G) : ℝ) := by
    dsimp only [score]
    rw [Finset.sum_comm]
    have hi_eq (i : I) : (∑ w : Fin m → G,
        4 * ∑ j : Fin (Module.finrank ℂ (U i)), ‖iterConjOp (Q i) m w (b i j)‖ ^ 2) =
        (Fintype.card G : ℝ) ^ m * (4 * (Module.finrank ℂ (U i) : ℝ) *
          ((Module.finrank ℂ (WH i) : ℝ) / (Module.finrank ℂ (U i) : ℝ)) ^ m) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hj_eq (j : Fin (Module.finrank ℂ (U i))) :
          (∑ w : Fin m → G, ‖iterConjOp (Q i) m w (b i j)‖ ^ 2) =
            (Fintype.card G : ℝ) ^ m *
              ((Module.finrank ℂ (WH i) : ℝ) / (Module.finrank ℂ (U i) : ℝ)) ^ m := by
        rw [hiter_exp m i (b i j), (b i).orthonormal.1 j, one_pow, mul_one]
      simp_rw [hj_eq]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    simp_rw [hi_eq, ← Finset.mul_sum]
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    dsimp only [WH]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hsum_lt hG_pow_pos
  obtain ⟨w₀, _, hw₀_lt⟩ := Finset.exists_lt_of_sum_lt (show (∑ w : Fin m → G, score w) <
    ∑ _w : Fin m → G, (1 : ℝ) by simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      hsum_score)
  let W_conj : Finset G := Finset.univ.image w₀
  refine ⟨W_conj, Finset.card_image_le.trans (by simp), fun i u hu1 ↦ ?_⟩
  have hnorm_iter_le : ‖iterConjOp (Q i) m w₀ u‖ ≤ 1 / 2 := by
    have hexp_u : iterConjOp (Q i) m w₀ u =
        ∑ j : Fin (Module.finrank ℂ (U i)), ((b i).repr u j) • iterConjOp (Q i) m w₀ (b i j) := by
      conv_lhs => rw [← (b i).sum_repr u]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _
    have htri_u : ‖iterConjOp (Q i) m w₀ u‖ ≤
        ∑ j : Fin (Module.finrank ℂ (U i)),
          ‖(b i).repr u j‖ * ‖iterConjOp (Q i) m w₀ (b i j)‖ := by
      rw [hexp_u]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by rw [norm_smul])
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j ↦ ‖(b i).repr u j‖) (fun j ↦ ‖iterConjOp (Q i) m w₀ (b i j)‖)
    have hrepr_sq : (∑ j : Fin (Module.finrank ℂ (U i)), ‖(b i).repr u j‖ ^ 2) = 1 := by
      rw [← EuclideanSpace.norm_sq_eq ((b i).repr u), LinearIsometryEquiv.norm_map, hu1, one_pow]
    rw [hrepr_sq, one_mul] at hcs
    have hle1 : ‖iterConjOp (Q i) m w₀ u‖ ^ 2 ≤
        ∑ j : Fin (Module.finrank ℂ (U i)), ‖iterConjOp (Q i) m w₀ (b i j)‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) htri_u 2).trans hcs
    have hle2 : 4 * ∑ j : Fin (Module.finrank ℂ (U i)),
        ‖iterConjOp (Q i) m w₀ (b i j)‖ ^ 2 ≤ score w₀ :=
      Finset.single_le_sum (f := fun i' ↦
        4 * ∑ j : Fin (Module.finrank ℂ (U i')), ‖iterConjOp (Q i') m w₀ (b i' j)‖ ^ 2)
        (fun _ _ ↦ by positivity) (Finset.mem_univ i)
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by linarith)
  have htelescope : ∀ (k : ℕ) (wk : Fin k → G),
      ‖iterConjOp (Q i) k wk u - u‖ ≤ ∑ r : Fin k, ‖Q i (wk r) u - u‖ := fun k ↦ by
    induction k with
    | zero =>
      intro _
      simp [iterConjOp]
    | succ k ih =>
      intro wk
      rw [Fin.sum_univ_succ]
      change ‖Q i (wk 0) (iterConjOp (Q i) k (fun j ↦ wk j.succ) u) - u‖ ≤ _
      have hsplit : Q i (wk 0) (iterConjOp (Q i) k (fun j ↦ wk j.succ) u) - u =
          Q i (wk 0) (iterConjOp (Q i) k (fun j ↦ wk j.succ) u - u) + (Q i (wk 0) u - u) := by
        rw [map_sub]
        abel
      rw [hsplit, add_comm]
      exact (norm_add_le _ _).trans (add_le_add le_rfl
        ((hQ_norm_le i (wk 0) _).trans (ih (fun j ↦ wk j.succ))))
  have hhalf_le : (1 / 2 : ℝ) ≤ ∑ r : Fin m, ‖Q i (w₀ r) u - u‖ := by
    have hrev : ‖u‖ - ‖iterConjOp (Q i) m w₀ u‖ ≤ ‖iterConjOp (Q i) m w₀ u - u‖ := by
      rw [norm_sub_rev]
      exact norm_sub_norm_le u (iterConjOp (Q i) m w₀ u)
    linarith [hu1, hnorm_iter_le, htelescope m w₀]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hex_r : ∃ r : Fin m, 1 / (2 * (m : ℝ)) ≤ ‖Q i (w₀ r) u - u‖ := by
    by_contra! hall
    have hsum_lt_half : (∑ r : Fin m, ‖Q i (w₀ r) u - u‖) < 1 / 2 := by
      calc
        (∑ r : Fin m, ‖Q i (w₀ r) u - u‖) < ∑ _r : Fin m, (1 / (2 * (m : ℝ))) :=
          Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
            fun r _ ↦ hall r
        _ = 1 / 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hm_pos.ne']
    linarith
  obtain ⟨r₀, hr₀_ge⟩ := hex_r
  by_cases hw_disp : ε_Γ / (6 * (m : ℝ)) ≤ ‖π i (w₀ r₀) u - u‖
  · exact ⟨w₀ r₀, Finset.mem_union_right _ (Finset.mem_image_of_mem w₀ (Finset.mem_univ r₀)),
      hw_disp⟩
  · push Not at hw_disp
    let u' : U i := π i (w₀ r₀)⁻¹ u
    have hgu' : π i (w₀ r₀) u' = u := by
      dsimp only [u']
      rw [← apply_mul_apply, mul_inv_cancel, map_one, one_apply_eq_self]
    have hu'_dist_WH : 1 / (2 * (m : ℝ)) ≤ ‖u' - P i u'‖ := by
      have h1 : Q i (w₀ r₀) u - u = π i (w₀ r₀) (P i u' - u') := by
        change π i (w₀ r₀) (P i u') - u = π i (w₀ r₀) (P i u' - u')
        rw [map_sub, hgu']
      rwa [h1, (hπ i).norm_map, norm_sub_rev] at hr₀_ge
    let v : U i := u' - (WΓ i).starProjection u'
    have hv_orth : v ∈ (WΓ i)ᗮ := Submodule.sub_starProjection_mem_orthogonal u'
    have hWΓ_le_WH : WΓ i ≤ WH i := fun x hx h ↦ hx ⟨h.val, hH'_le h.property⟩
    have hv_ge : 1 / (2 * (m : ℝ)) ≤ ‖v‖ := by
      have hsplit_v : v = (P i u' - (WΓ i).starProjection u') + (u' - P i u') := by
        change u' - (WΓ i).starProjection u' = _
        abel
      have hw_mem : P i u' - (WΓ i).starProjection u' ∈ WH i :=
        (WH i).sub_mem (Submodule.starProjection_apply_mem (WH i) u')
          (hWΓ_le_WH (Submodule.starProjection_apply_mem (WΓ i) u'))
      have h0 : ⟪P i u' - (WΓ i).starProjection u', u' - P i u'⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal (WH i) (u' - P i u')).mp
          (Submodule.sub_starProjection_mem_orthogonal u') _ hw_mem
      have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0
      rw [← hsplit_v] at hpyth
      have hnn := sq_nonneg ‖P i u' - (WΓ i).starProjection u'‖
      exact hu'_dist_WH.trans ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith))
    have hunit_Γ : ((π i).restrict Γ.subtype).IsUnitary :=
      (isUnitary_iff_norm_map _).mpr fun γ x ↦ (hπ i).norm_map γ.val x
    have hperp_inv : ∀ γ : Γ, ∀ x ∈ (WΓ i)ᗮ, ((π i).restrict Γ.subtype) γ x ∈ (WΓ i)ᗮ :=
      fun γ x hx ↦ (Submodule.mem_orthogonal _ _).mpr fun w hw ↦ by
        change ⟪w, π i γ.val x⟫_ℂ = 0
        have hiso := isUnitary_inner_map (hπ i) γ.val (π i γ.val⁻¹ w) x
        have hcancel : π i γ.val (π i γ.val⁻¹ w) = w := by
          rw [← apply_mul_apply, mul_inv_cancel, map_one, one_apply_eq_self]
        have hw' : π i γ.val⁻¹ w = w := hw γ⁻¹
        rw [hcancel, hw'] at hiso
        exact hiso.trans ((Submodule.mem_orthogonal _ _).mp hx w hw)
    have hSΓ_ne : (S_Γ : Set Γ).Nonempty := Set.ne_empty_iff_nonempty.mp fun hemp ↦ by
      rw [hemp, Group.kazhdanConstant_empty] at hkaz_Γ
      linarith
    let ρ_perp := ((π i).restrict Γ.subtype).subrepresentation (WΓ i)ᗮ hperp_inv
    have hbot_perp : ρ_perp.invariants = ⊥ := eq_bot_iff.mpr fun ⟨x, hx⟩ hinv ↦ by
      have hx_in : x ∈ WΓ i := fun γ ↦ by
        have hg := congrArg Subtype.val (hinv γ)
        rwa [coe_subrepresentation_apply] at hg
      exact (Submodule.mem_bot ℂ).mpr (Subtype.ext ((Submodule.mem_bot ℂ).mp
        (Submodule.inf_orthogonal_eq_bot (WΓ i) ▸ ⟨hx_in, hx⟩)))
    obtain ⟨s, hs_set, hs_kaz⟩ := Group.exists_mem_kazhdanConstant_mul_norm_le_of_finite hSΓ_ne
      ρ_perp (hunit_Γ.subrepresentation hperp_inv) hbot_perp (⟨v, hv_orth⟩ : (WΓ i)ᗮ)
    have hs_fin : s ∈ S_Γ := Finset.mem_coe.mp hs_set
    have hs_disp : ε_Γ * ‖v‖ ≤ ‖π i s.val v - v‖ :=
      (mul_le_mul_of_nonneg_right hkaz_Γ (norm_nonneg v)).trans (hs_kaz.trans_eq (by
        rw [← Submodule.norm_coe, Submodule.coe_sub, coe_subrepresentation_apply]
        rfl))
    have hs_u' : ε_Γ / (2 * (m : ℝ)) ≤ ‖π i s.val u' - u'‖ := by
      have hw_fix : π i s.val ((WΓ i).starProjection u') = (WΓ i).starProjection u' :=
        (Submodule.starProjection_apply_mem (WΓ i) u') s
      have heq_sv : π i s.val u' - u' = π i s.val v - v := by
        dsimp only [v]
        rw [map_sub, hw_fix]
        abel
      rw [heq_sv, div_eq_mul_one_div]
      exact (mul_le_mul_of_nonneg_left hv_ge hε_Γ.le).trans hs_disp
    have hu'_dist_u : ‖u' - u‖ < ε_Γ / (6 * (m : ℝ)) := by
      rw [← (hπ i).norm_map (w₀ r₀) (u' - u), show π i (w₀ r₀) (u' - u) = u - π i (w₀ r₀) u by
        rw [map_sub, hgu'], norm_sub_rev]
      exact hw_disp
    have htri_s : ‖π i s.val u' - u'‖ ≤ 2 * ‖u' - u‖ + ‖π i s.val u - u‖ := by
      rw [show π i s.val u' - u' = π i s.val (u' - u) + ((π i s.val u - u) + (u - u')) by
        rw [map_sub]
        abel]
      have hle1 := norm_add_le (π i s.val (u' - u)) ((π i s.val u - u) + (u - u'))
      have hle2 := norm_add_le (π i s.val u - u) (u - u')
      rw [(hπ i).norm_map s.val (u' - u)] at hle1
      rw [norm_sub_rev u u'] at hle2
      linarith
    have h3 : ε_Γ / (2 * (m : ℝ)) = 3 * (ε_Γ / (6 * (m : ℝ))) := by ring
    exact ⟨s.val, Finset.mem_union_left _ (Finset.mem_image_of_mem Subtype.val hs_fin), by linarith⟩

end RandomConjugateProjections

end ContRepresentation
