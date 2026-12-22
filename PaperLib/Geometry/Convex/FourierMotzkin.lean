module

public import PaperLib.Geometry.Convex.MixedPolyhedron

import Mathlib.Tactic.Linarith

/-!
# Fourier–Motzkin Coordinate Projection for Closed and Mixed Polyhedra

Coordinate projection along finite-dimensional real factors preserves closed convex polyhedra
(`TauCeti.IsConvexPolyhedron`), mixed halfspace polyhedra (`Convex.IsMixedPolyhedron`), and finite
polyhedral unions (`Convex.IsPolyhedralUnion`) over any real topological vector space `E`:

- **Closed polyhedral projection**: `Prod.fst '' P` preserves `TauCeti.IsConvexPolyhedron` for
  `P ⊆ E × ℝ`, `P ⊆ E × (Fin d → ℝ)`, and `P ⊆ E × EuclideanSpace ℝ (Fin d)`.
- **Mixed polyhedral projection**: `Prod.fst '' P` and `Prod.snd '' P` preserve
  `Convex.IsMixedPolyhedron` and `Convex.IsPolyhedralUnion` across product and Euclidean factors.
- **Example projection**: projecting the planar open-closed wedge `0 < t ≤ x` onto its
  first coordinate yields the open ray `(0, ∞)`.

## Main declarations

- `Convex.exists_real_of_finsets`.
- `Convex.isConvexPolyhedron_fst_image_prod_real`, `Convex.isConvexPolyhedron_fst_image_pi`,
  `Convex.isConvexPolyhedron_fst_image_euclidean`.
- `Convex.IsMixedPolyhedron.exists_fst_image_prod_real`,
  `Convex.IsMixedPolyhedron.exists_fst_image_pi`,
  `Convex.IsMixedPolyhedron.exists_fst_image_euclidean`,
  `Convex.IsMixedPolyhedron.exists_snd_image_pi`,
  `Convex.IsMixedPolyhedron.exists_snd_image_euclidean`.
- `Convex.IsPolyhedralUnion.exists_fst_image_pi`,
  `Convex.IsPolyhedralUnion.exists_fst_image_euclidean`,
  `Convex.IsPolyhedralUnion.exists_snd_image_pi`,
  `Convex.IsPolyhedralUnion.exists_snd_image_euclidean`.
- `Convex.wedgeProdSet`, `Convex.fst_image_wedgeProdSet_eq_Ioi`,
  `Convex.isMixedPolyhedron_fst_image_wedgeProdSet`.

## References

* Forrest Laine, *Mathematical Program Networks*, arXiv:2404.03767 (2024) (source licensed under
  CC BY 4.0).
-/

public section

open Set

namespace Convex

section FourierMotzkin

/-- Finite Fourier–Motzkin interval elimination in `ℝ`: there exists `t : ℝ` simultaneously
above `L₁` (`≤`), strictly above `L₂` (`<`), below `U₁` (`≤`), and strictly below `U₂` (`<`)
if and only if every pair of lower and upper bounds is compatible. -/
theorem exists_real_of_finsets (L₁ L₂ U₁ U₂ : Finset ℝ) :
    (∃ t : ℝ, (∀ l ∈ L₁, l ≤ t) ∧ (∀ l ∈ L₂, l < t) ∧
      (∀ u ∈ U₁, t ≤ u) ∧ (∀ u ∈ U₂, t < u)) ↔
    ((∀ l ∈ L₁, ∀ u ∈ U₁, l ≤ u) ∧ (∀ l ∈ L₁, ∀ u ∈ U₂, l < u) ∧
      (∀ l ∈ L₂, ∀ u ∈ U₁, l < u) ∧ (∀ l ∈ L₂, ∀ u ∈ U₂, l < u)) := by
  refine ⟨fun ⟨t, hL₁, hL₂, hU₁, hU₂⟩ ↦
    ⟨fun l hl u hu ↦ (hL₁ l hl).trans (hU₁ u hu),
      fun l hl u hu ↦ lt_of_le_of_lt (hL₁ l hl) (hU₂ u hu),
      fun l hl u hu ↦ lt_of_lt_of_le (hL₂ l hl) (hU₁ u hu),
      fun l hl u hu ↦ (hL₂ l hl).trans (hU₂ u hu)⟩, fun ⟨h11, h12, h21, h22⟩ ↦ ?_⟩
  have hL_lt : ∀ b : ℝ, (∀ l ∈ L₁ ∪ L₂, l < b) → (∀ l ∈ L₁, l ≤ b) ∧ (∀ l ∈ L₂, l < b) :=
    fun b hb ↦ ⟨fun l hl ↦ (hb l (Finset.mem_union_left L₂ hl)).le,
      fun l hl ↦ hb l (Finset.mem_union_right L₁ hl)⟩
  have hU_gt : ∀ b : ℝ, (∀ u ∈ U₁ ∪ U₂, b < u) → (∀ u ∈ U₁, b ≤ u) ∧ (∀ u ∈ U₂, b < u) :=
    fun b hb ↦ ⟨fun u hu ↦ (hb u (Finset.mem_union_left U₂ hu)).le,
      fun u hu ↦ hb u (Finset.mem_union_right U₁ hu)⟩
  by_cases hL : (L₁ ∪ L₂).Nonempty <;> by_cases hU : (U₁ ∪ U₂).Nonempty
  · let M := (L₁ ∪ L₂).max' hL; let m := (U₁ ∪ U₂).min' hU
    have hM := Finset.max'_mem (L₁ ∪ L₂) hL; have hm := Finset.min'_mem (U₁ ∪ U₂) hU
    have hMm : M ≤ m := by
      rcases Finset.mem_union.mp hM with hM₁ | hM₂ <;>
        rcases Finset.mem_union.mp hm with hm₁ | hm₂
      · exact h11 M hM₁ m hm₁
      · exact (h12 M hM₁ m hm₂).le
      · exact (h21 M hM₂ m hm₁).le
      · exact (h22 M hM₂ m hm₂).le
    rcases lt_or_eq_of_le hMm with hlt | heq
    · obtain ⟨h1, h2⟩ := hL_lt ((M + m) / 2)
        fun l hl ↦ lt_of_le_of_lt (Finset.le_max' _ l hl) (by linarith)
      obtain ⟨h3, h4⟩ := hU_gt ((M + m) / 2)
        fun u hu ↦ lt_of_lt_of_le (by linarith) (Finset.min'_le _ u hu)
      exact ⟨(M + m) / 2, h1, h2, h3, h4⟩
    · refine ⟨M, fun l hl ↦ Finset.le_max' _ l (Finset.mem_union_left L₂ hl), fun l hl ↦ ?_,
        fun u hu ↦ heq ▸ Finset.min'_le _ u (Finset.mem_union_left U₂ hu), fun u hu ↦ ?_⟩
      · rcases Finset.mem_union.mp hm with hm₁ | hm₂
        · exact heq ▸ h21 l hl m hm₁
        · exact heq ▸ h22 l hl m hm₂
      · rcases Finset.mem_union.mp hM with hM₁ | hM₂
        · exact h12 M hM₁ u hu
        · exact h22 M hM₂ u hu
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hU
    rcases hU with ⟨rfl, rfl⟩
    let M := (L₁ ∪ L₂).max' hL
    obtain ⟨h1, h2⟩ := hL_lt (M + 1)
      fun l hl ↦ lt_of_le_of_lt (Finset.le_max' _ l hl) (by linarith)
    exact ⟨M + 1, h1, h2, by simp, by simp⟩
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hL
    rcases hL with ⟨rfl, rfl⟩
    let m := (U₁ ∪ U₂).min' hU
    obtain ⟨h3, h4⟩ := hU_gt (m - 1)
      fun u hu ↦ lt_of_lt_of_le (by linarith) (Finset.min'_le _ u hu)
    exact ⟨m - 1, by simp, by simp, h3, h4⟩
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hL hU
    rcases hL with ⟨rfl, rfl⟩; rcases hU with ⟨rfl, rfl⟩; exact ⟨0, by simp⟩

private lemma continuousAffineMap_prod_real_decomp
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (φ : E × ℝ →ᴬ[ℝ] ℝ) :
    ∃ (α : E →ᴬ[ℝ] ℝ) (c : ℝ), ∀ x t, φ (x, t) = α x + c * t := by
  refine ⟨φ.comp (ContinuousAffineMap.prod (ContinuousAffineMap.id ℝ E)
    (ContinuousAffineMap.const ℝ E 0)), (φ : E × ℝ →ᵃ[ℝ] ℝ).linear (0, (1 : ℝ)), fun x t ↦ ?_⟩
  have hpt : (x, t) = t • ((0 : E), (1 : ℝ)) +ᵥ (x, (0 : ℝ)) := by ext <;> simp
  calc φ (x, t)
      = (φ : E × ℝ →ᵃ[ℝ] ℝ) (t • ((0 : E), (1 : ℝ)) +ᵥ (x, (0 : ℝ))) := by rw [← hpt]; rfl
    _ = (φ : E × ℝ →ᵃ[ℝ] ℝ).linear (t • ((0 : E), (1 : ℝ))) +ᵥ (φ : E × ℝ →ᵃ[ℝ] ℝ) (x, (0 : ℝ)) :=
        AffineMap.map_vadd (φ : E × ℝ →ᵃ[ℝ] ℝ) (x, (0 : ℝ)) (t • ((0 : E), (1 : ℝ)))
    _ = φ.comp (ContinuousAffineMap.prod (ContinuousAffineMap.id ℝ E)
          (ContinuousAffineMap.const ℝ E 0)) x +
          (φ : E × ℝ →ᵃ[ℝ] ℝ).linear (0, (1 : ℝ)) * t := by
        rw [(φ : E × ℝ →ᵃ[ℝ] ℝ).linear.map_smul t (0, (1 : ℝ)), vadd_eq_add, add_comm,
          smul_eq_mul, mul_comm]; rfl

private def snocCLM (d : ℕ) : (Fin d → ℝ) × ℝ →L[ℝ] (Fin (d + 1) → ℝ) where
  toFun p := Fin.snoc p.1 p.2
  map_add' p q := by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  map_smul' c p := by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  cont := by
    refine continuous_pi fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.snoc_last]; exact continuous_snd
    · simp only [Fin.snoc_castSucc]
      exact (continuous_apply j).comp (continuous_fst : Continuous fun p : (Fin d → ℝ) × ℝ ↦ p.1)

private lemma add_mul_nonpos_of_pos {a c t : ℝ} (hc : 0 < c) : a + c * t ≤ 0 ↔ t ≤ (-(c⁻¹)) * a :=
  have h : (-a) / c = (-(c⁻¹)) * a := by ring
  ⟨fun ha ↦ (le_div_iff₀' hc).mpr (by linarith) |>.trans_eq h,
    fun ht ↦ by have := (le_div_iff₀' hc).mp (ht.trans_eq h.symm); linarith⟩

private lemma add_mul_nonpos_of_neg {a c t : ℝ} (hc : c < 0) : a + c * t ≤ 0 ↔ (-c)⁻¹ * a ≤ t :=
  have hpos : 0 < -c := neg_pos.mpr hc
  have h : a / (-c) = (-c)⁻¹ * a := by ring
  ⟨fun ha ↦ h.symm.trans_le ((div_le_iff₀' hpos).mpr (by linarith)),
    fun ht ↦ by have := (div_le_iff₀' hpos).mp (h.trans_le ht); linarith⟩

private lemma add_mul_neg_of_pos {a c t : ℝ} (hc : 0 < c) : a + c * t < 0 ↔ t < (-(c⁻¹)) * a :=
  have h : (-a) / c = (-(c⁻¹)) * a := by ring
  ⟨fun ha ↦ (lt_div_iff₀' hc).mpr (by linarith) |>.trans_eq h,
    fun ht ↦ by have := (lt_div_iff₀' hc).mp (ht.trans_eq h.symm); linarith⟩

private lemma add_mul_neg_of_neg {a c t : ℝ} (hc : c < 0) : a + c * t < 0 ↔ (-c)⁻¹ * a < t :=
  have hpos : 0 < -c := neg_pos.mpr hc
  have h : a / (-c) = (-c)⁻¹ * a := by ring
  ⟨fun ha ↦ h.symm.trans_lt ((div_lt_iff₀' hpos).mpr (by linarith)),
    fun ht ↦ by have := (div_lt_iff₀' hpos).mp (h.trans_lt ht); linarith⟩

private lemma fst_image_prod_real_aux {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (m k : ℕ) (g : Fin m → (E × ℝ →ᴬ[ℝ] ℝ)) (h : Fin k → (E × ℝ →ᴬ[ℝ] ℝ)) :
    ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (_ : k = 0 → IsEmpty κ)
      (G : ι → (E →ᴬ[ℝ] ℝ)) (H : κ → (E →ᴬ[ℝ] ℝ)),
      Prod.fst '' {p : E × ℝ | (∀ i, g i p ≤ 0) ∧ (∀ j, h j p < 0)} =
        {x : E | (∀ i, G i x ≤ 0) ∧ (∀ j, H j x < 0)} := by
  classical
  choose αg cg hg using fun i ↦ continuousAffineMap_prod_real_decomp (g i)
  choose αh ch hh using fun j ↦ continuousAffineMap_prod_real_decomp (h j)
  let I₀ := {i : Fin m // cg i = 0}; let Ipos := {i : Fin m // 0 < cg i}
  let Ineg := {i : Fin m // cg i < 0}; let J₀ := {j : Fin k // ch j = 0}
  let Jpos := {j : Fin k // 0 < ch j}; let Jneg := {j : Fin k // ch j < 0}
  let g₀ : I₀ → (E →ᴬ[ℝ] ℝ) := fun i ↦ αg i.val; let h₀ : J₀ → (E →ᴬ[ℝ] ℝ) := fun j ↦ αh j.val
  let l₁ : Ineg → (E →ᴬ[ℝ] ℝ) := fun i ↦ (-cg i.val)⁻¹ • αg i.val
  let l₂ : Jneg → (E →ᴬ[ℝ] ℝ) := fun j ↦ (-ch j.val)⁻¹ • αh j.val
  let u₁ : Ipos → (E →ᴬ[ℝ] ℝ) := fun i ↦ (-(cg i.val)⁻¹) • αg i.val
  let u₂ : Jpos → (E →ᴬ[ℝ] ℝ) := fun j ↦ (-(ch j.val)⁻¹) • αh j.val
  have hmem : ∀ (x : E) (t : ℝ),
      (x, t) ∈ {p : E × ℝ | (∀ i, g i p ≤ 0) ∧ (∀ j, h j p < 0)} ↔
        ((∀ i : I₀, g₀ i x ≤ 0) ∧ (∀ j : J₀, h₀ j x < 0)) ∧
        ((∀ i : Ineg, l₁ i x ≤ t) ∧ (∀ j : Jneg, l₂ j x < t) ∧
          (∀ i : Ipos, t ≤ u₁ i x) ∧ (∀ j : Jpos, t < u₂ j x)) := by
    intro x t
    simp only [Set.mem_ofPred_eq, hg, hh, g₀, h₀, l₁, l₂, u₁, u₂,
      ContinuousAffineMap.smul_apply, smul_eq_mul]
    refine ⟨fun ⟨hgi, hhj⟩ ↦ ⟨⟨fun i ↦ by simpa [i.property] using hgi i.val,
        fun j ↦ by simpa [j.property] using hhj j.val⟩,
      fun i ↦ (add_mul_nonpos_of_neg i.property).mp (hgi i.val),
      fun j ↦ (add_mul_neg_of_neg j.property).mp (hhj j.val),
      fun i ↦ (add_mul_nonpos_of_pos i.property).mp (hgi i.val),
      fun j ↦ (add_mul_neg_of_pos j.property).mp (hhj j.val)⟩,
      fun ⟨⟨hg₀, hh₀⟩, hl₁, hl₂, hu₁, hu₂⟩ ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩
    · rcases lt_trichotomy (cg i) 0 with hlt | heq | hgt
      · exact (add_mul_nonpos_of_neg hlt).mpr (hl₁ ⟨i, hlt⟩)
      · simpa [heq] using hg₀ ⟨i, heq⟩
      · exact (add_mul_nonpos_of_pos hgt).mpr (hu₁ ⟨i, hgt⟩)
    · rcases lt_trichotomy (ch j) 0 with hlt | heq | hgt
      · exact (add_mul_neg_of_neg hlt).mpr (hl₂ ⟨j, hlt⟩)
      · simpa [heq] using hh₀ ⟨j, heq⟩
      · exact (add_mul_neg_of_pos hgt).mpr (hu₂ ⟨j, hgt⟩)
  let G : I₀ ⊕ (Ineg × Ipos) → (E →ᴬ[ℝ] ℝ) := Sum.elim g₀ fun p ↦ l₁ p.1 - u₁ p.2
  let κ := J₀ ⊕ ((Ineg × Jpos) ⊕ ((Jneg × Ipos) ⊕ (Jneg × Jpos)))
  let H : κ → (E →ᴬ[ℝ] ℝ) :=
    Sum.elim h₀ (Sum.elim (fun p ↦ l₁ p.1 - u₂ p.2)
      (Sum.elim (fun p ↦ l₂ p.1 - u₁ p.2) (fun p ↦ l₂ p.1 - u₂ p.2)))
  have himg : Prod.fst '' {p : E × ℝ | (∀ i, g i p ≤ 0) ∧ (∀ j, h j p < 0)} =
      {x : E | (∀ i, G i x ≤ 0) ∧ (∀ j, H j x < 0)} := by
    ext x
    rw [show (x ∈ Prod.fst '' {p : E × ℝ | (∀ i, g i p ≤ 0) ∧ (∀ j, h j p < 0)}) ↔
      ∃ t : ℝ, (x, t) ∈ {p : E × ℝ | (∀ i, g i p ≤ 0) ∧ (∀ j, h j p < 0)} by simp]
    simp_rw [hmem x]; rw [exists_and_left]
    have hfm := exists_real_of_finsets (Finset.univ.image fun i : Ineg ↦ l₁ i x)
      (Finset.univ.image fun j : Jneg ↦ l₂ j x) (Finset.univ.image fun i : Ipos ↦ u₁ i x)
      (Finset.univ.image fun j : Jpos ↦ u₂ j x)
    simp only [Finset.mem_image, Finset.mem_univ, true_and,
      forall_exists_index, forall_apply_eq_imp_iff] at hfm
    simp only [Set.mem_ofPred_eq, G, H, κ, Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall,
      ContinuousAffineMap.sub_apply, sub_nonpos, sub_lt_zero]
    rw [hfm]; tauto
  refine ⟨I₀ ⊕ (Ineg × Ipos), κ, inferInstance, inferInstance, ?_, G, H, himg⟩
  rintro rfl
  dsimp [κ, J₀, Jpos, Jneg]
  infer_instance

private lemma fst_image_pi_of_step.{u} {C : ∀ {X : Type u} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X], Set X → Prop}
    (hpre : ∀ {X Y : Type u} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
      [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] {u : Set Y},
      C u → ∀ A : X →ᴬ[ℝ] Y, C (A ⁻¹' u))
    (hstep : ∀ {X : Type u} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
      {P : Set (X × ℝ)}, C P → C (Prod.fst '' P))
    {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {d : ℕ} {P : Set (E × (Fin d → ℝ))} (hP : C P) : C (Prod.fst '' P) := by
  induction d generalizing E with
  | zero =>
    let A : E →ᴬ[ℝ] E × (Fin 0 → ℝ) :=
      ContinuousAffineMap.prod (ContinuousAffineMap.id ℝ E) (ContinuousAffineMap.const ℝ E 0)
    have himg : Prod.fst '' P = A ⁻¹' P := by
      ext x; dsimp [A]
      simp only [mem_image, Prod.exists, exists_and_right, exists_eq_right, mem_preimage,
        ContinuousAffineMap.prod_apply, ContinuousAffineMap.coe_id, id_eq,
        ContinuousAffineMap.coe_const, Function.const_apply]
      exact ⟨fun ⟨y, hy⟩ ↦ Subsingleton.elim y 0 ▸ hy, fun h0 ↦ ⟨0, h0⟩⟩
    rw [himg]; exact hpre hP A
  | succ d ih =>
    let fstE := (ContinuousLinearMap.fst ℝ E (Fin d → ℝ)).comp
      (ContinuousLinearMap.fst ℝ (E × (Fin d → ℝ)) ℝ)
    let sndR := (snocCLM d).comp ((ContinuousLinearMap.snd ℝ E (Fin d → ℝ)).prodMap
      (ContinuousLinearMap.id ℝ ℝ))
    let e : (E × (Fin d → ℝ)) × ℝ →ᴬ[ℝ] E × (Fin (d + 1) → ℝ) :=
      (fstE.prod sndR).toContinuousAffineMap
    have hstep2 := ih (hstep (hpre hP e))
    have himg : Prod.fst '' (Prod.fst '' (e ⁻¹' P)) = Prod.fst '' P := by
      ext x
      simp only [mem_image, Prod.exists, exists_and_right, exists_eq_right, mem_preimage]
      refine ⟨fun ⟨y, t, hyt⟩ ↦ ⟨Fin.snoc y t, hyt⟩, fun ⟨z, hz⟩ ↦
        ⟨fun i ↦ z i.castSucc, z (Fin.last d), ?_⟩⟩
      have hez : e ((x, fun i ↦ z i.castSucc), z (Fin.last d)) = (x, z) := by
        refine Prod.ext rfl ?_
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [e, fstE, sndR, snocCLM]
      rwa [hez]
    rwa [himg] at hstep2

/-- One-dimensional closed Fourier–Motzkin projection: `Prod.fst '' P` preserves
`TauCeti.IsConvexPolyhedron` for `P ⊆ E × ℝ`. -/
theorem isConvexPolyhedron_fst_image_prod_real
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {P : Set (E × ℝ)} (hP : TauCeti.IsConvexPolyhedron P) :
    TauCeti.IsConvexPolyhedron (Prod.fst '' P) := by
  rw [TauCeti.isConvexPolyhedron_iff] at hP
  obtain ⟨m, g, rfl⟩ := hP
  have hP0 : {p : E × ℝ | ∀ i, g i p ≤ 0} =
      {p : E × ℝ | (∀ i, g i p ≤ 0) ∧
        (∀ j : Fin 0, (Fin.elim0 : Fin 0 → (E × ℝ →ᴬ[ℝ] ℝ)) j p < 0)} := by
    ext p; simp
  rw [hP0]
  obtain ⟨ι, κ, _, _, hk0, G, H, himg⟩ := fst_image_prod_real_aux m 0 g Fin.elim0
  have : IsEmpty κ := hk0 rfl
  rw [himg, show {x : E | (∀ i, G i x ≤ 0) ∧ (∀ j, H j x < 0)} = {x : E | ∀ i, G i x ≤ 0}
    by ext x; simp]
  exact TauCeti.isConvexPolyhedron_setOf_forall G

/-- Multi-dimensional closed Fourier–Motzkin projection in product topology: `Prod.fst '' P`
preserves `TauCeti.IsConvexPolyhedron` for `P ⊆ E × (Fin d → ℝ)`. -/
theorem isConvexPolyhedron_fst_image_pi
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {d : ℕ} {P : Set (E × (Fin d → ℝ))} (hP : TauCeti.IsConvexPolyhedron P) :
    TauCeti.IsConvexPolyhedron (Prod.fst '' P) :=
  fst_image_pi_of_step (fun hu A ↦ hu.preimage A)
    (fun hu ↦ isConvexPolyhedron_fst_image_prod_real hu) hP

/-- Multi-dimensional closed Fourier–Motzkin projection in Euclidean topology: `Prod.fst '' P`
preserves `TauCeti.IsConvexPolyhedron` for `P ⊆ E × EuclideanSpace ℝ (Fin d)`. -/
theorem isConvexPolyhedron_fst_image_euclidean
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {d : ℕ} {P : Set (E × EuclideanSpace ℝ (Fin d))} (hP : TauCeti.IsConvexPolyhedron P) :
    TauCeti.IsConvexPolyhedron (Prod.fst '' P) := by
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)
  let Φ : E × (Fin d → ℝ) →ᴬ[ℝ] E × EuclideanSpace ℝ (Fin d) :=
    (ContinuousAffineMap.id ℝ E).prodMap (L.symm : (Fin d → ℝ) →L[ℝ] _).toContinuousAffineMap
  have himg : Prod.fst '' (Φ ⁻¹' P) = Prod.fst '' P := by
    ext x; dsimp [Φ]
    simp only [mem_image, Prod.exists, exists_and_right, exists_eq_right, mem_preimage,
      ContinuousAffineMap.prodMap_apply, ContinuousAffineMap.coe_id, id_eq,
      ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousLinearEquiv.coe_coe]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨L.symm y, hy⟩, fun ⟨z, hz⟩ ↦ ⟨L z, by simpa using hz⟩⟩
  rw [← himg]; exact isConvexPolyhedron_fst_image_pi (hP.preimage Φ)

/-- One-dimensional Fourier–Motzkin projection: the first-coordinate projection `Prod.fst '' P`
of a mixed halfspace polyhedron `P ⊆ E × ℝ` is a mixed halfspace polyhedron in `E`. -/
theorem IsMixedPolyhedron.exists_fst_image_prod_real
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {P : Set (E × ℝ)} (hP : IsMixedPolyhedron P) :
    IsMixedPolyhedron (Prod.fst '' P) := by
  obtain ⟨m, k, g, h, rfl⟩ := hP
  obtain ⟨ι, κ, _, _, _, G, H, himg⟩ := fst_image_prod_real_aux m k g h
  rw [himg]; exact isMixedPolyhedron_setOf_forall G H

/-- Multi-dimensional Fourier–Motzkin projection in product topology: `Prod.fst '' P` preserves
`Convex.IsMixedPolyhedron` for `P ⊆ E × (Fin d → ℝ)`. -/
theorem IsMixedPolyhedron.exists_fst_image_pi
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {d : ℕ} {P : Set (E × (Fin d → ℝ))} (hP : IsMixedPolyhedron P) :
    IsMixedPolyhedron (Prod.fst '' P) :=
  fst_image_pi_of_step (fun hu A ↦ hu.preimage A) (fun hu ↦ hu.exists_fst_image_prod_real) hP

/-- Multi-dimensional Fourier–Motzkin projection in Euclidean topology: `Prod.fst '' P` preserves
`Convex.IsMixedPolyhedron` for `P ⊆ E × EuclideanSpace ℝ (Fin d)`. -/
theorem IsMixedPolyhedron.exists_fst_image_euclidean
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {d : ℕ} {P : Set (E × EuclideanSpace ℝ (Fin d))} (hP : IsMixedPolyhedron P) :
    IsMixedPolyhedron (Prod.fst '' P) := by
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)
  let Φ : E × (Fin d → ℝ) →ᴬ[ℝ] E × EuclideanSpace ℝ (Fin d) :=
    (ContinuousAffineMap.id ℝ E).prodMap (L.symm : (Fin d → ℝ) →L[ℝ] _).toContinuousAffineMap
  have himg : Prod.fst '' (Φ ⁻¹' P) = Prod.fst '' P := by
    ext x; dsimp [Φ]
    simp only [mem_image, Prod.exists, exists_and_right, exists_eq_right, mem_preimage,
      ContinuousAffineMap.prodMap_apply, ContinuousAffineMap.coe_id, id_eq,
      ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousLinearEquiv.coe_coe]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨L.symm y, hy⟩, fun ⟨z, hz⟩ ↦ ⟨L z, by simpa using hz⟩⟩
  rw [← himg]; exact (hP.preimage Φ).exists_fst_image_pi

/-- Second-coordinate Fourier–Motzkin projection in product topology: `Prod.snd '' P` preserves
`Convex.IsMixedPolyhedron` for `P ⊆ (Fin d → ℝ) × E`. -/
theorem IsMixedPolyhedron.exists_snd_image_pi
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {d : ℕ} {P : Set ((Fin d → ℝ) × E)} (hP : IsMixedPolyhedron P) :
    IsMixedPolyhedron (Prod.snd '' P) := by
  let swap : E × (Fin d → ℝ) →ᴬ[ℝ] (Fin d → ℝ) × E :=
    ((ContinuousLinearMap.snd ℝ E (Fin d → ℝ)).prod
      (ContinuousLinearMap.fst ℝ E (Fin d → ℝ))).toContinuousAffineMap
  have himg : Prod.fst '' (swap ⁻¹' P) = Prod.snd '' P := by
    ext x; simp [swap]
  rw [← himg]; exact (hP.preimage swap).exists_fst_image_pi

/-- Second-coordinate Fourier–Motzkin projection in Euclidean topology: `Prod.snd '' P` preserves
`Convex.IsMixedPolyhedron` for `P ⊆ EuclideanSpace ℝ (Fin d) × E`. -/
theorem IsMixedPolyhedron.exists_snd_image_euclidean
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d) × E)} (hP : IsMixedPolyhedron P) :
    IsMixedPolyhedron (Prod.snd '' P) := by
  let swap : E × EuclideanSpace ℝ (Fin d) →ᴬ[ℝ] EuclideanSpace ℝ (Fin d) × E :=
    ((ContinuousLinearMap.snd ℝ E (EuclideanSpace ℝ (Fin d))).prod
      (ContinuousLinearMap.fst ℝ E (EuclideanSpace ℝ (Fin d)))).toContinuousAffineMap
  have himg : Prod.fst '' (swap ⁻¹' P) = Prod.snd '' P := by
    ext x; simp [swap]
  rw [← himg]; exact (hP.preimage swap).exists_fst_image_euclidean

/-- Fourier–Motzkin projection for polyhedral unions in product topology: `Prod.fst '' U`
preserves `Convex.IsPolyhedralUnion` for `U ⊆ E × (Fin d → ℝ)`. -/
theorem IsPolyhedralUnion.exists_fst_image_pi
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {d : ℕ} {U : Set (E × (Fin d → ℝ))} (hU : IsPolyhedralUnion U) :
    IsPolyhedralUnion (Prod.fst '' U) := by
  obtain ⟨n, P, hP, rfl⟩ := hU
  rw [image_iUnion]
  exact isPolyhedralUnion_iUnion (fun i ↦ Prod.fst '' P i)
    fun i ↦ (hP i).exists_fst_image_pi

/-- Fourier–Motzkin projection for polyhedral unions: `Prod.fst '' U` preserves
`Convex.IsPolyhedralUnion` for `U ⊆ E × EuclideanSpace ℝ (Fin d)`. -/
theorem IsPolyhedralUnion.exists_fst_image_euclidean
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {d : ℕ} {U : Set (E × EuclideanSpace ℝ (Fin d))} (hU : IsPolyhedralUnion U) :
    IsPolyhedralUnion (Prod.fst '' U) := by
  obtain ⟨n, P, hP, rfl⟩ := hU
  rw [image_iUnion]
  exact isPolyhedralUnion_iUnion (fun i ↦ Prod.fst '' P i)
    fun i ↦ (hP i).exists_fst_image_euclidean

/-- Second-coordinate Fourier–Motzkin projection for polyhedral unions in product topology:
`Prod.snd '' U` preserves `Convex.IsPolyhedralUnion` for `U ⊆ (Fin d → ℝ) × E`. -/
theorem IsPolyhedralUnion.exists_snd_image_pi
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {d : ℕ} {U : Set ((Fin d → ℝ) × E)} (hU : IsPolyhedralUnion U) :
    IsPolyhedralUnion (Prod.snd '' U) := by
  obtain ⟨n, P, hP, rfl⟩ := hU
  rw [image_iUnion]
  exact isPolyhedralUnion_iUnion (fun i ↦ Prod.snd '' P i)
    fun i ↦ (hP i).exists_snd_image_pi

/-- Second-coordinate Fourier–Motzkin projection for polyhedral unions: `Prod.snd '' U` preserves
`Convex.IsPolyhedralUnion` for `U ⊆ EuclideanSpace ℝ (Fin d) × E`. -/
theorem IsPolyhedralUnion.exists_snd_image_euclidean
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d) × E)} (hU : IsPolyhedralUnion U) :
    IsPolyhedralUnion (Prod.snd '' U) := by
  obtain ⟨n, P, hP, rfl⟩ := hU
  rw [image_iUnion]
  exact isPolyhedralUnion_iUnion (fun i ↦ Prod.snd '' P i)
    fun i ↦ (hP i).exists_snd_image_euclidean

end FourierMotzkin

section Examples

/-- The planar open-closed wedge `{(x, t) ∈ ℝ × ℝ | t - x ≤ 0 ∧ -t < 0}` (equivalently
`0 < t ≤ x`), whose first-coordinate projection is the open ray `(0, ∞)`. -/
@[expose] def wedgeProdSet : Set (ℝ × ℝ) :=
  {p | p.2 - p.1 ≤ 0 ∧ -p.2 < 0}

/-- Definitional unfolding of `Convex.wedgeProdSet`. -/
theorem wedgeProdSet_def :
    wedgeProdSet = {p : ℝ × ℝ | p.2 - p.1 ≤ 0 ∧ -p.2 < 0} := rfl

/-- Membership characterization for `Convex.wedgeProdSet`. -/
@[simp, grind =]
theorem mem_wedgeProdSet_iff {p : ℝ × ℝ} :
    p ∈ wedgeProdSet ↔ p.2 - p.1 ≤ 0 ∧ -p.2 < 0 := Iff.rfl

/-- `Convex.wedgeProdSet` is a mixed halfspace polyhedron in `ℝ × ℝ`. -/
theorem isMixedPolyhedron_wedgeProdSet : IsMixedPolyhedron wedgeProdSet := by
  let g : Fin 1 → (ℝ × ℝ →ᴬ[ℝ] ℝ) := fun _ ↦
    (ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
  let h : Fin 1 → (ℝ × ℝ →ᴬ[ℝ] ℝ) := fun _ ↦
    (-ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
  have heq : wedgeProdSet = {p : ℝ × ℝ | (∀ i, g i p ≤ 0) ∧ (∀ j, h j p < 0)} := by
    ext p; simp [wedgeProdSet, g, h]
  exact heq ▸ isMixedPolyhedron_setOf_forall g h

/-- Projecting `Convex.wedgeProdSet` onto its first coordinate yields `Set.Ioi 0`. -/
theorem fst_image_wedgeProdSet_eq_Ioi : Prod.fst '' wedgeProdSet = Ioi (0 : ℝ) := by
  ext x
  simp only [mem_image, Prod.exists, exists_and_right, exists_eq_right, mem_wedgeProdSet_iff,
    mem_Ioi, sub_nonpos, neg_lt_zero]
  exact ⟨fun ⟨t, htx, ht0⟩ ↦ ht0.trans_le htx, fun hx ↦ ⟨x, le_rfl, hx⟩⟩

/-- The projected open ray `Prod.fst '' Convex.wedgeProdSet` is a mixed halfspace polyhedron. -/
theorem isMixedPolyhedron_fst_image_wedgeProdSet :
    IsMixedPolyhedron (Prod.fst '' wedgeProdSet) :=
  isMixedPolyhedron_wedgeProdSet.exists_fst_image_prod_real

end Examples

end Convex
