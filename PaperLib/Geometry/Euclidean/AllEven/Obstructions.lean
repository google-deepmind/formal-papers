module

public import PaperLib.Geometry.Euclidean.AllEven.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Singly-Determined Obstructions, Affine Invariance, and Admissible Lifts

Singly-determined direction obstructions, four-line and four-plane lower bounds in $\mathbb{R}^2$
and $\mathbb{R}^3$, implication between the Kalmanovich--Nivasch and Seoane-Sepúlveda conjectures,
full `AffineEquiv` invariance, and preservation of all-evenness under admissible lifts:

* **Singly-determined obstructions and four-line/plane bounds**:
  `EuclideanGeometry.exists_odd_lineProjectionCount_of_singlyDetermines`,
  `EuclideanGeometry.SinglyDetermines.not_isLineAllEven`,
  `EuclideanGeometry.SinglyDetermines.not_isAllEven`,
  `EuclideanGeometry.four_le_lineProjectionCount_of_isAllEven` (in $\mathbb{R}^2$), and
  `EuclideanGeometry.four_le_planeProjectionCount_of_isAllEven` (in $\mathbb{R}^3$).
* **Conjecture implication**:
  `EuclideanGeometry.kalmanovichNivaschLineConjecture_implies_seoaneSepulvedaConjecture`.
* **Affine invariance**: `EuclideanGeometry.isAllEven_map_affineEquiv`,
  `EuclideanGeometry.isLineAllEven_map_affineEquiv`,
  `EuclideanGeometry.singlyDetermines_map_affineEquiv`, and
  `EuclideanGeometry.isHeightRigid_map_affineEquiv`.
* **Admissible lifts**: `EuclideanGeometry.isLineAllEven_liftPointSet_iff` ($A \subset \mathbb{R}^2$
  is all-even iff its admissible spatial lift $\widetilde{A}_z \subset \mathbb{R}^3$ is
  line-all-even).

## References

* Daniel Kalmanovich, Gabriel Nivasch, *All-even sets in $\mathbb{R}^2$ and $\mathbb{R}^3$*,
  arXiv:2610.38864 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization RealInnerProductSpace

namespace EuclideanGeometry

/-! ### Singly-Determined Directions and Projection Lower Bounds -/

section SinglyDeterminedObstructions

private theorem neg_inner_sub_of_eq_neg_one_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p q p' q' u : E} {c : ℝ} (hc : c = -1)
    (hvec : q' - p' = c • (q - p)) :
    ⟪p', u⟫ - ⟪q', u⟫ = ⟪q, u⟫ - ⟪p, u⟫ := by
  rw [← inner_sub_left, ← neg_sub q' p', inner_neg_left, hvec, hc, neg_one_smul, inner_neg_left,
    neg_neg, inner_sub_left]

/-- If $S \subset \mathbb{R}^d$ singly determines a direction $\ell$, then $S$ admits an odd
line direction. -/
theorem exists_odd_lineProjectionCount_of_singlyDetermines {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))} {ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin d))}
    (h : SinglyDetermines S ℓ) :
    ∃ ℓ' : ℙ ℝ (EuclideanSpace ℝ (Fin d)), Odd (lineProjectionCount S ℓ') := by
  rcases (singlyDetermines_iff.mp h) with ⟨p, hp, q, hq, hpq, rfl, huniq⟩
  have hcard_ge : 2 ≤ S.card := by
    have hsub : ({p, q} : Finset (EuclideanSpace ℝ (Fin d))) ⊆ S := by
      classical
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    calc 2 = ({p, q} : Finset (EuclideanSpace ℝ (Fin d))).card := by
            classical exact (Finset.card_pair hpq).symm
      _ ≤ S.card := Finset.card_le_card hsub
  have hd : 1 ≤ d := by
    by_contra hd0
    have hd_eq : d = 0 := by omega
    subst hd_eq
    exact hpq (Subsingleton.elim p q)
  by_cases heven : Even S.card
  · classical
    let ℓ₀ := Projectivization.mk ℝ (q - p) (sub_ne_zero.mpr hpq.symm)
    refine ⟨ℓ₀, ?_⟩
    have himg : (ℓ₀.submodule.mkQ '' (S : Set (EuclideanSpace ℝ (Fin d)))) =
        (ℓ₀.submodule.mkQ '' ((S.erase p : Finset (EuclideanSpace ℝ (Fin d))) :
          Set (EuclideanSpace ℝ (Fin d)))) := by
      ext y
      simp only [Set.mem_image, SetLike.mem_coe, Finset.mem_erase]
      constructor
      · rintro ⟨r, hr, rfl⟩
        by_cases hrp : r = p
        · subst hrp
          refine ⟨q, ⟨hpq.symm, hq⟩, ?_⟩
          exact ((mkQ_eq_iff_projectivization_mk_eq r q hpq ℓ₀).mpr rfl).symm
        · exact ⟨r, ⟨hrp, hr⟩, rfl⟩
      · rintro ⟨r, ⟨_, hr⟩, rfl⟩
        exact ⟨r, hr, rfl⟩
    have hinj : Set.InjOn ℓ₀.submodule.mkQ
        ((S.erase p : Finset (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) := by
      intro r hr s hs hrs
      rw [Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_coe] at hr hs
      by_contra hne
      have hdir : Projectivization.mk ℝ (s - r) (sub_ne_zero.mpr (Ne.symm hne)) = ℓ₀ :=
        (mkQ_eq_iff_projectivization_mk_eq r s hne ℓ₀).mp hrs
      rcases huniq r hr.1 s hs.1 hne hdir with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact hr.2 rfl
      · exact hs.2 rfl
    have hcount : lineProjectionCount S ℓ₀ = S.card - 1 := by
      rw [lineProjectionCount_def, himg, hinj.ncard_image, Set.ncard_coe_finset,
        Finset.card_erase_of_mem hp]
    rw [hcount]
    obtain ⟨k, hk⟩ := heven
    have hk1 : 1 ≤ k := by omega
    refine ⟨k - 1, ?_⟩
    omega
  · by_cases hd2 : 2 ≤ d
    · obtain ⟨ℓ', hℓ'⟩ := exists_notMem_secantDirections hd2 S
      exact ⟨ℓ', (lineProjectionCount_eq_card_of_notMem_secantDirections hℓ').symm ▸
        Nat.not_even_iff_odd.mp heven⟩
    · have hd1 : d = 1 := by omega
      subst hd1
      exfalso
      have hcard_gt : 2 < S.card := by
        rcases Nat.even_or_odd S.card with he | ⟨k, hk⟩
        · exact absurd he heven
        · omega
      have herase_card : 1 < (S.erase p).card := by
        rw [Finset.card_erase_of_mem hp]
        omega
      obtain ⟨r, hr, hrpq⟩ := Finset.exists_mem_ne herase_card q
      have hr_mem : r ∈ S := (Finset.mem_erase.mp hr).2
      have hrp : r ≠ p := (Finset.mem_erase.mp hr).1
      have hdir : Projectivization.mk ℝ (r - p) (sub_ne_zero.mpr hrp) =
          Projectivization.mk ℝ (q - p) (sub_ne_zero.mpr (Ne.symm hpq)) := by
        rw [projectivization_mk_eq_iff_areParallelVec, areParallelVec_iff]
        have hq0 : (q - p) 0 ≠ 0 := by
          intro h0
          apply hpq
          ext i
          fin_cases i
          exact (sub_eq_zero.mp h0).symm
        have hr0 : (r - p) 0 ≠ 0 := by
          intro h0
          apply hrp
          ext i
          fin_cases i
          exact sub_eq_zero.mp h0
        refine ⟨(r - p) 0 / (q - p) 0, div_ne_zero hr0 hq0, ?_⟩
        ext i
        fin_cases i
        change (r - p) 0 = ((r - p) 0 / (q - p) 0) * (q - p) 0
        field_simp
      rcases huniq p hp r hr_mem hrp.symm hdir with ⟨_, rfl⟩ | ⟨h1, _⟩
      · exact hrpq rfl
      · exact hpq h1

/-- No set singly determining a direction is line-all-even. -/
theorem SinglyDetermines.not_isLineAllEven {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))} {ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin d))}
    (h : SinglyDetermines S ℓ) : ¬ IsLineAllEven S := by
  intro hLAE
  obtain ⟨ℓ', hodd⟩ := exists_odd_lineProjectionCount_of_singlyDetermines h
  exact (Nat.not_odd_iff_even.mpr ((isLineAllEven_iff.mp hLAE).2 ℓ')) hodd

/-- In dimension $d \ge 2$, no set singly determining a direction is all-even. -/
theorem SinglyDetermines.not_isAllEven {d : ℕ} (hd : 2 ≤ d)
    {S : Finset (EuclideanSpace ℝ (Fin d))} {ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin d))}
    (h : SinglyDetermines S ℓ) : ¬ IsAllEven S := by
  intro hAE
  obtain ⟨ℓ', hodd⟩ := exists_odd_lineProjectionCount_of_singlyDetermines h
  obtain ⟨ℓ'', hodd'⟩ := exists_odd_planeProjectionCount_of_odd_lineProjectionCount_two_le
    hd ⟨ℓ', hodd⟩
  exact (Nat.not_odd_iff_even.mpr ((isAllEven_iff.mp hAE).2 ℓ'')) hodd'

/-- For every planar all-even set $S \subset \mathbb{R}^2$ and every direction
$\ell \in \mathbb{P}(\mathbb{R}^2)$, at least $4$ affine lines parallel to $\ell$ meet $S$. -/
theorem four_le_lineProjectionCount_of_isAllEven
    {S : Finset (EuclideanSpace ℝ (Fin 2))} (hS : IsAllEven S)
    (ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin 2))) :
    4 ≤ lineProjectionCount S ℓ := by
  classical
  have hLAE := (isAllEven_finTwo_iff_isLineAllEven S).mp hS
  have hge1 := one_le_lineProjectionCount hS.nonempty ℓ
  have heven := (isLineAllEven_iff.mp hLAE).2 ℓ
  by_contra hlt
  have h2 : lineProjectionCount S ℓ = 2 := by
    rcases heven with ⟨k, hk⟩
    omega
  induction ℓ using Projectivization.ind with
  | h u hu =>
    rw [lineProjectionCount_mk] at h2
    obtain ⟨y₁, y₂, hy₁₂, himg⟩ := Set.ncard_eq_two.mp h2
    let S₁ := S.filter fun x ↦ (ℝ ∙ u).mkQ x = y₁
    let S₂ := S.filter fun x ↦ (ℝ ∙ u).mkQ x = y₂
    have hS₁_ne : S₁.Nonempty := by
      have hy₁ : y₁ ∈ (ℝ ∙ u).mkQ '' (S : Set (EuclideanSpace ℝ (Fin 2))) := by
        rw [himg]
        simp
      rcases hy₁ with ⟨x, hx, rfl⟩
      exact ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
    have hS₂_ne : S₂.Nonempty := by
      have hy₂ : y₂ ∈ (ℝ ∙ u).mkQ '' (S : Set (EuclideanSpace ℝ (Fin 2))) := by
        rw [himg]
        simp
      rcases hy₂ with ⟨x, hx, rfl⟩
      exact ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
    obtain ⟨p, hp, hp_min⟩ := Finset.exists_min_image S₁ (fun x ↦ ⟪x, u⟫) hS₁_ne
    obtain ⟨q, hq, hq_max⟩ := Finset.exists_max_image S₂ (fun x ↦ ⟪x, u⟫) hS₂_ne
    have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
    have hqS : q ∈ S := (Finset.mem_filter.mp hq).1
    have hpy₁ : (ℝ ∙ u).mkQ p = y₁ := (Finset.mem_filter.mp hp).2
    have hqy₂ : (ℝ ∙ u).mkQ q = y₂ := (Finset.mem_filter.mp hq).2
    have hpq : p ≠ q := fun h ↦ hy₁₂ (hpy₁.symm.trans (h ▸ hqy₂))
    let ℓ₀ := Projectivization.mk ℝ (q - p) (sub_ne_zero.mpr hpq.symm)
    have hsingly : SinglyDetermines S ℓ₀ := by
      rw [singlyDetermines_iff]
      refine ⟨p, hpS, q, hqS, hpq, rfl, fun p' hp'S q' hq'S hpq' hdir ↦ ?_⟩
      rw [projectivization_mk_eq_iff_areParallelVec, areParallelVec_iff] at hdir
      rcases hdir with ⟨c, hc, hvec⟩
      have hmem_pair : ∀ x ∈ S, (ℝ ∙ u).mkQ x = y₁ ∨ (ℝ ∙ u).mkQ x = y₂ := by
        intro x hx
        have hmx : (ℝ ∙ u).mkQ x ∈ (ℝ ∙ u).mkQ '' (S : Set (EuclideanSpace ℝ (Fin 2))) :=
          ⟨x, hx, rfl⟩
        rw [himg] at hmx
        simpa using hmx
      have hmkQ_diff : (ℝ ∙ u).mkQ q' - (ℝ ∙ u).mkQ p' = c • (y₂ - y₁) := by
        rw [← map_sub, hvec, map_smul, map_sub, hpy₁, hqy₂]
      have hsame_fiber : ∀ x y : EuclideanSpace ℝ (Fin 2),
          (ℝ ∙ u).mkQ x = (ℝ ∙ u).mkQ y → ⟪x, u⟫ = ⟪y, u⟫ → x = y := by
        intro x y hxy hinner
        rw [eq_comm, ← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ,
          Submodule.mem_span_singleton] at hxy
        rcases hxy with ⟨t, ht⟩
        have htu : ⟪t • u, u⟫ = 0 := by
          rw [ht, inner_sub_left, sub_eq_zero]
          exact hinner.symm
        rw [real_inner_smul_left, mul_eq_zero] at htu
        rcases htu with rfl | huu
        · rw [zero_smul] at ht
          exact (sub_eq_zero.mp ht.symm).symm
        · exact absurd (inner_self_eq_zero.mp huu) hu
      rcases hmem_pair p' hp'S with hp'₁ | hp'₂ <;> rcases hmem_pair q' hq'S with hq'₁ | hq'₂
      · exfalso
        rw [hp'₁, hq'₁, sub_self] at hmkQ_diff
        rcases smul_eq_zero.mp hmkQ_diff.symm with rfl | hy0
        · exact hc rfl
        · exact hy₁₂ (sub_eq_zero.mp hy0).symm
      · have hc1 : c = 1 := by
          rw [hp'₁, hq'₂] at hmkQ_diff
          have h0 : (c - 1) • (y₂ - y₁) = 0 := by
            rw [sub_smul, one_smul, ← hmkQ_diff, sub_self]
          rcases smul_eq_zero.mp h0 with hc1 | hy0
          · exact sub_eq_zero.mp hc1
          · exact absurd (sub_eq_zero.mp hy0).symm hy₁₂
        have hinner_eq : ⟪q', u⟫ - ⟪p', u⟫ = ⟪q, u⟫ - ⟪p, u⟫ := by
          rw [← inner_sub_left, hvec, hc1, one_smul, inner_sub_left]
        have hp_le : ⟪p, u⟫ ≤ ⟪p', u⟫ := hp_min p' (Finset.mem_filter.mpr ⟨hp'S, hp'₁⟩)
        have hq_le : ⟪q', u⟫ ≤ ⟪q, u⟫ := hq_max q' (Finset.mem_filter.mpr ⟨hq'S, hq'₂⟩)
        have hp_in : ⟪p', u⟫ = ⟪p, u⟫ := by linarith
        have hq_in : ⟪q', u⟫ = ⟪q, u⟫ := by linarith
        exact Or.inl ⟨hsame_fiber p' p (hp'₁.trans hpy₁.symm) hp_in,
          hsame_fiber q' q (hq'₂.trans hqy₂.symm) hq_in⟩
      · have hc1 : c = -1 := by
          rw [hp'₂, hq'₁] at hmkQ_diff
          have h0 : (c + 1) • (y₂ - y₁) = 0 := by
            rw [add_smul, one_smul, ← hmkQ_diff]
            abel
          rcases smul_eq_zero.mp h0 with hc1 | hy0
          · exact eq_neg_of_add_eq_zero_left hc1
          · exact absurd (sub_eq_zero.mp hy0).symm hy₁₂
        have hinner_eq := neg_inner_sub_of_eq_neg_one_smul (u := u) hc1 hvec
        have hq_le : ⟪p, u⟫ ≤ ⟪q', u⟫ := hp_min q' (Finset.mem_filter.mpr ⟨hq'S, hq'₁⟩)
        have hp_le : ⟪p', u⟫ ≤ ⟪q, u⟫ := hq_max p' (Finset.mem_filter.mpr ⟨hp'S, hp'₂⟩)
        have hp_in : ⟪p', u⟫ = ⟪q, u⟫ := by linarith
        have hq_in : ⟪q', u⟫ = ⟪p, u⟫ := by linarith
        exact Or.inr ⟨hsame_fiber p' q (hp'₂.trans hqy₂.symm) hp_in,
          hsame_fiber q' p (hq'₁.trans hpy₁.symm) hq_in⟩
      · exfalso
        rw [hp'₂, hq'₂, sub_self] at hmkQ_diff
        rcases smul_eq_zero.mp hmkQ_diff.symm with rfl | hy0
        · exact hc rfl
        · exact hy₁₂ (sub_eq_zero.mp hy0).symm
    exact hsingly.not_isAllEven (by omega) hS

/-- For every spatial all-even set $S \subset \mathbb{R}^3$ and every direction
$\ell \in \mathbb{P}(\mathbb{R}^3)$, at least $4$ affine planes orthogonal to $\ell$ meet $S$. -/
theorem four_le_planeProjectionCount_of_isAllEven
    {S : Finset (EuclideanSpace ℝ (Fin 3))} (hS : IsAllEven S)
    (ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin 3))) :
    4 ≤ planeProjectionCount S ℓ := by
  classical
  have hge1 := one_le_planeProjectionCount hS.nonempty ℓ
  have heven := (isAllEven_iff.mp hS).2 ℓ
  by_contra hlt
  have h2 : planeProjectionCount S ℓ = 2 := by
    rcases heven with ⟨k, hk⟩
    omega
  induction ℓ using Projectivization.ind with
  | h w hw =>
    rw [planeProjectionCount_mk] at h2
    obtain ⟨z₁, z₂, hz₁₂, himg⟩ := Set.ncard_eq_two.mp h2
    let S₁ := S.filter fun x ↦ ⟪x, w⟫ = z₁
    let S₂ := S.filter fun x ↦ ⟪x, w⟫ = z₂
    have hS₁_ne : S₁.Nonempty := by
      have hz₁ : z₁ ∈ (fun x ↦ ⟪x, w⟫) '' (S : Set (EuclideanSpace ℝ (Fin 3))) := by
        rw [himg]
        simp
      rcases hz₁ with ⟨x, hx, rfl⟩
      exact ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
    have hS₂_ne : S₂.Nonempty := by
      have hz₂ : z₂ ∈ (fun x ↦ ⟪x, w⟫) '' (S : Set (EuclideanSpace ℝ (Fin 3))) := by
        rw [himg]
        simp
      rcases hz₂ with ⟨x, hx, rfl⟩
      exact ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
    have hfin_orth : Module.finrank ℝ (ℝ ∙ w)ᗮ = 2 := by
      have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ w)
      rw [finrank_span_singleton hw, finrank_euclideanSpace_fin] at hsum
      omega
    let b : Module.Basis (Fin 2) ℝ (ℝ ∙ w)ᗮ := Module.finBasisOfFinrankEq ℝ (ℝ ∙ w)ᗮ hfin_orth
    let u : EuclideanSpace ℝ (Fin 3) := b 0
    let v : EuclideanSpace ℝ (Fin 3) := b 1
    obtain ⟨m₁, hm₁_mem, hm₁_min⟩ := Finset.exists_min_image S₁ (fun x ↦ ⟪x, u⟫) hS₁_ne
    let S₁' := S₁.filter fun x ↦ ⟪x, u⟫ = ⟪m₁, u⟫
    have hS₁'_ne : S₁'.Nonempty := ⟨m₁, Finset.mem_filter.mpr ⟨hm₁_mem, rfl⟩⟩
    obtain ⟨p, hp', hp_min⟩ := Finset.exists_min_image S₁' (fun x ↦ ⟪x, v⟫) hS₁'_ne
    have hp : p ∈ S₁ := (Finset.mem_filter.mp hp').1
    have hpu_eq : ⟪p, u⟫ = ⟪m₁, u⟫ := (Finset.mem_filter.mp hp').2
    obtain ⟨M₂, hM₂_mem, hM₂_max⟩ := Finset.exists_max_image S₂ (fun x ↦ ⟪x, u⟫) hS₂_ne
    let S₂' := S₂.filter fun x ↦ ⟪x, u⟫ = ⟪M₂, u⟫
    have hS₂'_ne : S₂'.Nonempty := ⟨M₂, Finset.mem_filter.mpr ⟨hM₂_mem, rfl⟩⟩
    obtain ⟨q, hq', hq_max⟩ := Finset.exists_max_image S₂' (fun x ↦ ⟪x, v⟫) hS₂'_ne
    have hq : q ∈ S₂ := (Finset.mem_filter.mp hq').1
    have hqu_eq : ⟪q, u⟫ = ⟪M₂, u⟫ := (Finset.mem_filter.mp hq').2
    have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
    have hqS : q ∈ S := (Finset.mem_filter.mp hq).1
    have hpw : ⟪p, w⟫ = z₁ := (Finset.mem_filter.mp hp).2
    have hqw : ⟪q, w⟫ = z₂ := (Finset.mem_filter.mp hq).2
    have hpq : p ≠ q := fun h ↦ hz₁₂ (hpw.symm.trans (h ▸ hqw))
    have huniq_coord : ∀ x y : EuclideanSpace ℝ (Fin 3),
        ⟪x, w⟫ = ⟪y, w⟫ → ⟪x, u⟫ = ⟪y, u⟫ → ⟪x, v⟫ = ⟪y, v⟫ → x = y := by
      intro x y hxw hxu hxv
      have hx_orth : x - y ∈ (ℝ ∙ w)ᗮ := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, sub_eq_zero]
        exact hxw
      have hinner_orth : ∀ z ∈ (ℝ ∙ w)ᗮ, ⟪x - y, z⟫ = 0 := by
        intro z hz
        have hz_val : z = ∑ i : Fin 2, b.repr ⟨z, hz⟩ i • (b i : EuclideanSpace ℝ (Fin 3)) := by
          have h1 : (⟨z, hz⟩ : (ℝ ∙ w)ᗮ) = ∑ i : Fin 2, b.repr ⟨z, hz⟩ i • b i :=
            (b.sum_repr ⟨z, hz⟩).symm
          have h2 := congrArg Subtype.val h1
          simp only [Submodule.coe_sum, SetLike.val_smul] at h2
          exact h2
        rw [hz_val, inner_sum]
        simp only [real_inner_smul_right, Fin.sum_univ_two]
        have hu0 : ⟪x - y, u⟫ = 0 := by rw [inner_sub_left, sub_eq_zero]; exact hxu
        have hv0 : ⟪x - y, v⟫ = 0 := by rw [inner_sub_left, sub_eq_zero]; exact hxv
        change (b.repr ⟨z, hz⟩ 0) * ⟪x - y, u⟫ + (b.repr ⟨z, hz⟩ 1) * ⟪x - y, v⟫ = 0
        rw [hu0, hv0, mul_zero, mul_zero, add_zero]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp (hinner_orth (x - y) hx_orth))
    let ℓ₀ := Projectivization.mk ℝ (q - p) (sub_ne_zero.mpr hpq.symm)
    have hsingly : SinglyDetermines S ℓ₀ := by
      rw [singlyDetermines_iff]
      refine ⟨p, hpS, q, hqS, hpq, rfl, fun p' hp'S q' hq'S hpq' hdir ↦ ?_⟩
      rw [projectivization_mk_eq_iff_areParallelVec, areParallelVec_iff] at hdir
      rcases hdir with ⟨c, hc, hvec⟩
      have hmem_pair : ∀ x ∈ S, ⟪x, w⟫ = z₁ ∨ ⟪x, w⟫ = z₂ := by
        intro x hx
        have hmx : ⟪x, w⟫ ∈ (fun y ↦ ⟪y, w⟫) '' (S : Set (EuclideanSpace ℝ (Fin 3))) :=
          ⟨x, hx, rfl⟩
        rw [himg] at hmx
        simpa using hmx
      have hw_diff : ⟪q', w⟫ - ⟪p', w⟫ = c * (z₂ - z₁) := by
        rw [← inner_sub_left, hvec, real_inner_smul_left, inner_sub_left, hpw, hqw]
      rcases hmem_pair p' hp'S with hp'₁ | hp'₂ <;> rcases hmem_pair q' hq'S with hq'₁ | hq'₂
      · exfalso
        rw [hp'₁, hq'₁, sub_self] at hw_diff
        rcases mul_eq_zero.mp hw_diff.symm with rfl | hz0
        · exact hc rfl
        · exact hz₁₂ (sub_eq_zero.mp hz0).symm
      · have hc1 : c = 1 := by
          rw [hp'₁, hq'₂] at hw_diff
          have h0 : (c - 1) * (z₂ - z₁) = 0 := by linarith
          rcases mul_eq_zero.mp h0 with hc1 | hz0
          · exact sub_eq_zero.mp hc1
          · exact absurd (sub_eq_zero.mp hz0).symm hz₁₂
        have hu_diff : ⟪q', u⟫ - ⟪p', u⟫ = ⟪q, u⟫ - ⟪p, u⟫ := by
          rw [← inner_sub_left, hvec, hc1, one_smul, inner_sub_left]
        have hp_le_u : ⟪p, u⟫ ≤ ⟪p', u⟫ := by
          rw [hpu_eq]
          exact hm₁_min p' (Finset.mem_filter.mpr ⟨hp'S, hp'₁⟩)
        have hq_le_u : ⟪q', u⟫ ≤ ⟪q, u⟫ := by
          rw [hqu_eq]
          exact hM₂_max q' (Finset.mem_filter.mpr ⟨hq'S, hq'₂⟩)
        have hpu_in : ⟪p', u⟫ = ⟪p, u⟫ := by linarith
        have hqu_in : ⟪q', u⟫ = ⟪q, u⟫ := by linarith
        have hv_diff : ⟪q', v⟫ - ⟪p', v⟫ = ⟪q, v⟫ - ⟪p, v⟫ := by
          rw [← inner_sub_left, hvec, hc1, one_smul, inner_sub_left]
        have hp_le_v : ⟪p, v⟫ ≤ ⟪p', v⟫ := hp_min p'
          (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp'S, hp'₁⟩, hpu_in.trans hpu_eq⟩)
        have hq_le_v : ⟪q', v⟫ ≤ ⟪q, v⟫ := hq_max q'
          (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hq'S, hq'₂⟩, hqu_in.trans hqu_eq⟩)
        have hpv_in : ⟪p', v⟫ = ⟪p, v⟫ := by linarith
        have hqv_in : ⟪q', v⟫ = ⟪q, v⟫ := by linarith
        exact Or.inl ⟨huniq_coord p' p (hp'₁.trans hpw.symm) hpu_in hpv_in,
          huniq_coord q' q (hq'₂.trans hqw.symm) hqu_in hqv_in⟩
      · have hc1 : c = -1 := by
          rw [hp'₂, hq'₁] at hw_diff
          have h0 : (c + 1) * (z₂ - z₁) = 0 := by linarith
          rcases mul_eq_zero.mp h0 with hc1 | hz0
          · linarith
          · exact absurd (sub_eq_zero.mp hz0).symm hz₁₂
        have hu_diff := neg_inner_sub_of_eq_neg_one_smul (u := u) hc1 hvec
        have hq_le_u : ⟪p, u⟫ ≤ ⟪q', u⟫ := by
          rw [hpu_eq]
          exact hm₁_min q' (Finset.mem_filter.mpr ⟨hq'S, hq'₁⟩)
        have hp_le_u : ⟪p', u⟫ ≤ ⟪q, u⟫ := by
          rw [hqu_eq]
          exact hM₂_max p' (Finset.mem_filter.mpr ⟨hp'S, hp'₂⟩)
        have hpu_in : ⟪p', u⟫ = ⟪q, u⟫ := by linarith
        have hqu_in : ⟪q', u⟫ = ⟪p, u⟫ := by linarith
        have hv_diff := neg_inner_sub_of_eq_neg_one_smul (u := v) hc1 hvec
        have hq_le_v : ⟪p, v⟫ ≤ ⟪q', v⟫ := hp_min q'
          (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hq'S, hq'₁⟩, hqu_in.trans hpu_eq⟩)
        have hp_le_v : ⟪p', v⟫ ≤ ⟪q, v⟫ := hq_max p'
          (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp'S, hp'₂⟩, hpu_in.trans hqu_eq⟩)
        have hpv_in : ⟪p', v⟫ = ⟪q, v⟫ := by linarith
        have hqv_in : ⟪q', v⟫ = ⟪p, v⟫ := by linarith
        exact Or.inr ⟨huniq_coord p' q (hp'₂.trans hqw.symm) hpu_in hpv_in,
          huniq_coord q' p (hq'₁.trans hpw.symm) hqu_in hqv_in⟩
      · exfalso
        rw [hp'₂, hq'₂, sub_self] at hw_diff
        rcases mul_eq_zero.mp hw_diff.symm with rfl | hz0
        · exact hc rfl
        · exact hz₁₂ (sub_eq_zero.mp hz0).symm
    exact hsingly.not_isAllEven (by omega) hS

end SinglyDeterminedObstructions

/-! ### Conjecture Implication and Affine Invariance -/

section ConjectureAndInvariance

/-- The Kalmanovich--Nivasch line-all-even conjecture in $\mathbb{R}^3$ implies the
Seoane-Sepúlveda weak all-even conjecture in $\mathbb{R}^3$. -/
theorem kalmanovichNivaschLineConjecture_implies_seoaneSepulvedaConjecture :
    KalmanovichNivaschLineConjecture → SeoaneSepulvedaConjecture := by
  rw [kalmanovichNivaschLineConjecture_iff, seoaneSepulvedaConjecture_iff]
  intro hKN S hAE
  exact hKN S hAE.affineSpan_eq_top hAE.isLineAllEven

private theorem isAllEven_map_affineEquiv_aux {d : ℕ}
    (φ : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    {S : Finset (EuclideanSpace ℝ (Fin d))} (hS : IsAllEven S) :
    IsAllEven (S.map φ.toEquiv.toEmbedding) := by
  rw [isAllEven_iff]
  refine ⟨Finset.Nonempty.map (f := φ.toEquiv.toEmbedding) hS.nonempty, fun ℓ ↦ ?_⟩
  induction ℓ using Projectivization.ind with
  | h u hu =>
    let A := φ.linear
    let A' := A.toLinearMap.adjoint
    have hA'_inj : Function.Injective A' := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      by_contra hv0
      obtain ⟨x, hx⟩ := A.surjective v
      have hnorm : ⟪v, v⟫ = 0 := by
        calc ⟪v, v⟫ = ⟪A x, v⟫ := by rw [hx]
          _ = ⟪x, A' v⟫ := (LinearMap.adjoint_inner_right _ _ _).symm
          _ = 0 := by rw [hv, inner_zero_right]
      exact hv0 (inner_self_eq_zero.mp hnorm)
    have hu' : A' u ≠ 0 := by
      intro h0
      exact hu (hA'_inj (by simpa using h0))
    have heven := (isAllEven_iff.mp hS).2 (Projectivization.mk ℝ (A' u) hu')
    convert heven using 1
    simp only [planeProjectionCount_mk, Finset.coe_map, Equiv.coe_toEmbedding,
      AffineEquiv.coe_toEquiv, Set.image_image]
    refine ncard_image_eq_of_kernel_eq fun p _ q _ ↦ ?_
    have hφ_sub : ∀ x y : EuclideanSpace ℝ (Fin d), φ x - φ y = A (x - y) := by
      intro x y
      rw [← vsub_eq_sub, ← vsub_eq_sub]
      exact (φ.toAffineMap.linear_apply_vsub x y).symm
    rw [← sub_eq_zero, ← inner_sub_left, hφ_sub p q]
    change ⟪A.toLinearMap (p - q), u⟫ = 0 ↔ ⟪p, A' u⟫ = ⟪q, A' u⟫
    rw [← LinearMap.adjoint_inner_right A.toLinearMap (p - q) u, inner_sub_left, sub_eq_zero]

/-- Invertible affine transformations preserve `EuclideanGeometry.IsAllEven`. -/
theorem isAllEven_map_affineEquiv {d : ℕ}
    (φ : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (S : Finset (EuclideanSpace ℝ (Fin d))) :
    IsAllEven (S.map φ.toEquiv.toEmbedding) ↔ IsAllEven S := by
  refine ⟨fun h ↦ ?_, isAllEven_map_affineEquiv_aux φ⟩
  have hinv : (S.map φ.toEquiv.toEmbedding).map φ.symm.toEquiv.toEmbedding = S := by
    ext x
    simp
  rw [← hinv]
  exact isAllEven_map_affineEquiv_aux φ.symm h

private theorem isLineAllEven_map_affineEquiv_aux {d : ℕ}
    (φ : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    {S : Finset (EuclideanSpace ℝ (Fin d))} (hS : IsLineAllEven S) :
    IsLineAllEven (S.map φ.toEquiv.toEmbedding) := by
  rw [isLineAllEven_iff]
  refine ⟨Finset.Nonempty.map (f := φ.toEquiv.toEmbedding) hS.nonempty, fun ℓ ↦ ?_⟩
  induction ℓ using Projectivization.ind with
  | h u hu =>
    let A := φ.linear
    have hu' : A.symm u ≠ 0 := by
      intro h0
      exact hu (A.symm.injective (by simpa using h0))
    have heven := (isLineAllEven_iff.mp hS).2 (Projectivization.mk ℝ (A.symm u) hu')
    convert heven using 1
    simp only [lineProjectionCount_mk, Finset.coe_map, Equiv.coe_toEmbedding,
      AffineEquiv.coe_toEquiv, Set.image_image]
    refine ncard_image_eq_of_kernel_eq fun p _ q _ ↦ ?_
    rw [eq_comm (a := (ℝ ∙ u).mkQ (φ p)), ← sub_eq_zero, ← LinearMap.map_sub,
      ← LinearMap.mem_ker, Submodule.ker_mkQ, Submodule.mem_span_singleton]
    rw [eq_comm (a := (ℝ ∙ A.symm u).mkQ p), ← sub_eq_zero, ← LinearMap.map_sub,
      ← LinearMap.mem_ker, Submodule.ker_mkQ, Submodule.mem_span_singleton]
    have hφ_sub : φ q - φ p = A (q - p) := by
      rw [← vsub_eq_sub, ← vsub_eq_sub]
      exact (φ.toAffineMap.linear_apply_vsub q p).symm
    rw [hφ_sub]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c, ?_⟩
      apply A.injective
      rw [map_smul, A.apply_symm_apply, hc]
    · rintro ⟨c, hc⟩
      refine ⟨c, ?_⟩
      calc c • u = c • A (A.symm u) := by rw [A.apply_symm_apply]
        _ = A (c • A.symm u) := (map_smul A c _).symm
        _ = A (q - p) := by rw [hc]

/-- Invertible affine transformations preserve `EuclideanGeometry.IsLineAllEven`. -/
theorem isLineAllEven_map_affineEquiv {d : ℕ}
    (φ : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (S : Finset (EuclideanSpace ℝ (Fin d))) :
    IsLineAllEven (S.map φ.toEquiv.toEmbedding) ↔ IsLineAllEven S := by
  refine ⟨fun h ↦ ?_, isLineAllEven_map_affineEquiv_aux φ⟩
  have hinv : (S.map φ.toEquiv.toEmbedding).map φ.symm.toEquiv.toEmbedding = S := by
    ext x
    simp
  rw [← hinv]
  exact isLineAllEven_map_affineEquiv_aux φ.symm h

/-- Invertible affine transformations preserve `EuclideanGeometry.SinglyDetermines`. -/
theorem singlyDetermines_map_affineEquiv {d : ℕ}
    (φ : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (S : Finset (EuclideanSpace ℝ (Fin d))) (ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin d))) :
    SinglyDetermines (S.map φ.toEquiv.toEmbedding)
      (Projectivization.map φ.linear.toLinearMap φ.linear.injective ℓ) ↔
      SinglyDetermines S ℓ := by
  rw [singlyDetermines_iff, singlyDetermines_iff]
  have hφ_sub : ∀ x y : EuclideanSpace ℝ (Fin d), φ y - φ x = φ.linear (y - x) := by
    intro x y
    rw [← vsub_eq_sub, ← vsub_eq_sub]
    exact (φ.toAffineMap.linear_apply_vsub y x).symm
  have hdir_iff : ∀ (x y : EuclideanSpace ℝ (Fin d)) (hxy : x ≠ y)
      (hxy' : φ x ≠ φ y),
      Projectivization.mk ℝ (φ y - φ x) (sub_ne_zero.mpr hxy'.symm) =
        Projectivization.map φ.linear.toLinearMap φ.linear.injective ℓ ↔
        Projectivization.mk ℝ (y - x) (sub_ne_zero.mpr hxy.symm) = ℓ := by
    intro x y hxy hxy'
    have hmk : Projectivization.mk ℝ (φ y - φ x) (sub_ne_zero.mpr hxy'.symm) =
        Projectivization.map φ.linear.toLinearMap φ.linear.injective
          (Projectivization.mk ℝ (y - x) (sub_ne_zero.mpr hxy.symm)) := by
      rw [Projectivization.map_mk]
      simp [hφ_sub x y]
    rw [hmk]
    exact (Projectivization.map_injective φ.linear.toLinearMap φ.linear.injective).eq_iff
  constructor
  · rintro ⟨p', hp', q', hq', hpq', hdir, huniq⟩
    rcases Finset.mem_map.mp hp' with ⟨p, hp, rfl⟩
    rcases Finset.mem_map.mp hq' with ⟨q, hq, rfl⟩
    have hpq : p ≠ q := fun h ↦ hpq' (h ▸ rfl)
    refine ⟨p, hp, q, hq, hpq, (hdir_iff p q hpq hpq').mp hdir,
      fun r hr s hs hrs hdirs ↦ ?_⟩
    have hrs' : φ r ≠ φ s := fun h ↦ hrs (φ.injective h)
    rcases huniq (φ r) (Finset.mem_map.mpr ⟨r, hr, rfl⟩)
        (φ s) (Finset.mem_map.mpr ⟨s, hs, rfl⟩) hrs'
        ((hdir_iff r s hrs hrs').mpr hdirs) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨φ.injective h1, φ.injective h2⟩
    · exact Or.inr ⟨φ.injective h1, φ.injective h2⟩
  · rintro ⟨p, hp, q, hq, hpq, hdir, huniq⟩
    have hpq' : φ p ≠ φ q := fun h ↦ hpq (φ.injective h)
    refine ⟨φ p, Finset.mem_map.mpr ⟨p, hp, rfl⟩, φ q, Finset.mem_map.mpr ⟨q, hq, rfl⟩,
      hpq', (hdir_iff p q hpq hpq').mpr hdir, fun r' hr' s' hs' hrs' hdirs' ↦ ?_⟩
    rcases Finset.mem_map.mp hr' with ⟨r, hr, rfl⟩
    rcases Finset.mem_map.mp hs' with ⟨s, hs, rfl⟩
    have hrs : r ≠ s := fun h ↦ hrs' (h ▸ rfl)
    rcases huniq r hr s hs hrs ((hdir_iff r s hrs hrs').mp hdirs') with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

private theorem isHeightRigid_map_affineEquiv_aux
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    {A : Finset (EuclideanSpace ℝ (Fin 2))} (hA : IsHeightRigid A) :
    IsHeightRigid (A.map φ.toEquiv.toEmbedding) := by
  rw [isHeightRigid_iff] at hA ⊢
  intro z' hz'
  let z : A → ℝ := fun a ↦ z' ⟨φ a.val, Finset.mem_map.mpr ⟨a.val, a.property, rfl⟩⟩
  have hφ_sub : ∀ x y : EuclideanSpace ℝ (Fin 2), φ y - φ x = φ.linear (y - x) := by
    intro x y
    rw [← vsub_eq_sub, ← vsub_eq_sub]
    exact (φ.toAffineMap.linear_apply_vsub y x).symm
  have hz : IsAdmissibleHeight A z := by
    rw [isAdmissibleHeight_iff] at hz' ⊢
    intro p q r s c hc hvec
    have hvec' : φ q.val - φ p.val = c • (φ s.val - φ r.val) := by
      rw [hφ_sub p.val q.val, hφ_sub r.val s.val, hvec, map_smul]
    exact hz' ⟨φ p.val, Finset.mem_map.mpr ⟨p.val, p.property, rfl⟩⟩
      ⟨φ q.val, Finset.mem_map.mpr ⟨q.val, q.property, rfl⟩⟩
      ⟨φ r.val, Finset.mem_map.mpr ⟨r.val, r.property, rfl⟩⟩
      ⟨φ s.val, Finset.mem_map.mpr ⟨s.val, s.property, rfl⟩⟩ c hc hvec'
  obtain ⟨f, hf⟩ := hA z hz
  refine ⟨f.comp φ.symm.toAffineMap, fun ⟨x', hx'⟩ ↦ ?_⟩
  rcases Finset.mem_map.mp hx' with ⟨x, hx, rfl⟩
  simp only [AffineMap.coe_comp, AffineEquiv.coe_toAffineMap, Function.comp_apply,
    Equiv.coe_toEmbedding, AffineEquiv.coe_toEquiv]
  rw [AffineEquiv.symm_apply_apply]
  exact hf ⟨x, hx⟩

/-- Planar affine transformations preserve `EuclideanGeometry.IsHeightRigid`. -/
theorem isHeightRigid_map_affineEquiv
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsHeightRigid (A.map φ.toEquiv.toEmbedding) ↔ IsHeightRigid A := by
  refine ⟨fun h ↦ ?_, isHeightRigid_map_affineEquiv_aux φ⟩
  have hinv : (A.map φ.toEquiv.toEmbedding).map φ.symm.toEquiv.toEmbedding = A := by
    ext x
    simp
  rw [← hinv]
  exact isHeightRigid_map_affineEquiv_aux φ.symm h

private theorem lineProjectionCount_liftPointSet_eq {A : Finset (EuclideanSpace ℝ (Fin 2))}
    {z : A → ℝ} (hz : IsAdmissibleHeight A z) {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ A) (hq : q ∈ A) (hpq : p ≠ q)
    (hlift : liftPoint q (z ⟨q, hq⟩) - liftPoint p (z ⟨p, hp⟩) ≠ 0) :
    lineProjectionCount (liftPointSet A z)
      (Projectivization.mk ℝ (liftPoint q (z ⟨q, hq⟩) - liftPoint p (z ⟨p, hp⟩)) hlift) =
      lineProjectionCount A (Projectivization.mk ℝ (q - p) (sub_ne_zero.mpr hpq.symm)) := by
  classical
  let ℓ := Projectivization.mk ℝ (q - p) (sub_ne_zero.mpr hpq.symm)
  let ℓ_hat := Projectivization.mk ℝ (liftPoint q (z ⟨q, hq⟩) - liftPoint p (z ⟨p, hp⟩)) hlift
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun a ↦
    if ha : a ∈ A then liftPoint a (z ⟨a, ha⟩) else 0
  have himg : (ℓ_hat.submodule.mkQ '' (liftPointSet A z : Set (EuclideanSpace ℝ (Fin 3)))) =
      ((ℓ_hat.submodule.mkQ ∘ f) '' (A : Set (EuclideanSpace ℝ (Fin 2)))) := by
    ext y
    simp only [Set.mem_image, SetLike.mem_coe, mem_liftPointSet_iff, Function.comp_apply]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a, ha, by simp [f, ha]⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨liftPoint a (z ⟨a, ha⟩), ⟨a, ha, rfl⟩, by simp [f, ha]⟩
  rw [lineProjectionCount_def, lineProjectionCount_def, himg]
  refine (ncard_image_eq_of_kernel_eq fun r hr s hs ↦ ?_).symm
  by_cases hrs : r = s
  · subst hrs
    simp only
  · have hr' : r ∈ A := hr
    have hs' : s ∈ A := hs
    have hfrs : f r ≠ f s := by
      dsimp only [f]
      simp only [dite_eq_left, hr', hs']
      intro heq
      exact hrs (liftPoint_injective heq).1
    change ℓ.submodule.mkQ r = ℓ.submodule.mkQ s ↔
      ℓ_hat.submodule.mkQ (f r) = ℓ_hat.submodule.mkQ (f s)
    rw [mkQ_eq_iff_projectivization_mk_eq r s hrs ℓ,
      mkQ_eq_iff_projectivization_mk_eq (f r) (f s) hfrs ℓ_hat,
      projectivization_mk_eq_iff_areParallelVec, projectivization_mk_eq_iff_areParallelVec,
      areParallelVec_iff, areParallelVec_iff]
    dsimp only [f]
    simp only [dite_eq_left, hr', hs']
    constructor
    · rintro ⟨c, hc, hvec⟩
      refine ⟨c, hc, ?_⟩
      have hz_eq := (isAdmissibleHeight_iff.mp hz) ⟨r, hr⟩ ⟨s, hs⟩ ⟨p, hp⟩ ⟨q, hq⟩ c hc hvec
      ext i
      fin_cases i
      · simpa using congrArg (· 0) hvec
      · simpa using congrArg (· 1) hvec
      · simpa using hz_eq
    · rintro ⟨c, hc, hvec⟩
      refine ⟨c, hc, ?_⟩
      ext i
      fin_cases i
      · simpa using congrArg (· 0) hvec
      · simpa using congrArg (· 1) hvec

/-- For an admissible height function $z \colon A \to \mathbb{R}$, $A$ is all-even if and only if
its spatial lift $\widetilde{A}_z \subset \mathbb{R}^3$ is line-all-even. -/
theorem isLineAllEven_liftPointSet_iff {A : Finset (EuclideanSpace ℝ (Fin 2))}
    {z : A → ℝ} (hz : IsAdmissibleHeight A z) :
    IsAllEven A ↔ IsLineAllEven (liftPointSet A z) := by
  by_cases heven : Even A.card
  · constructor
    · intro hA
      rw [isLineAllEven_iff]
      refine ⟨liftPointSet_nonempty.mpr hA.nonempty, fun ℓ_hat ↦ ?_⟩
      by_contra hodd
      have hodd' := Nat.not_even_iff_odd.mp hodd
      have hsec : ℓ_hat ∈ secantDirections (liftPointSet A z) := by
        by_contra hnot
        rw [lineProjectionCount_eq_card_of_notMem_secantDirections hnot, card_liftPointSet] at hodd'
        exact (Nat.not_odd_iff_even.mpr heven) hodd'
      rcases mem_secantDirections_iff.mp hsec with ⟨p', hp', q', hq', hpq', rfl⟩
      rcases mem_liftPointSet_iff.mp hp' with ⟨p, hp, rfl⟩
      rcases mem_liftPointSet_iff.mp hq' with ⟨q, hq, rfl⟩
      have hpq : p ≠ q := fun h ↦ hpq' (by subst h; rfl)
      rw [lineProjectionCount_liftPointSet_eq hz hp hq hpq] at hodd'
      have hLAE := (isAllEven_finTwo_iff_isLineAllEven A).mp hA
      exact (Nat.not_odd_iff_even.mpr ((isLineAllEven_iff.mp hLAE).2 _)) hodd'
    · intro hLift
      rw [isAllEven_finTwo_iff_isLineAllEven, isLineAllEven_iff]
      refine ⟨liftPointSet_nonempty.mp hLift.nonempty, fun ℓ ↦ ?_⟩
      by_contra hodd
      have hodd' := Nat.not_even_iff_odd.mp hodd
      have hsec : ℓ ∈ secantDirections A := by
        by_contra hnot
        rw [lineProjectionCount_eq_card_of_notMem_secantDirections hnot] at hodd'
        exact (Nat.not_odd_iff_even.mpr heven) hodd'
      rcases mem_secantDirections_iff.mp hsec with ⟨p, hp, q, hq, hpq, rfl⟩
      have hlift_ne : liftPoint q (z ⟨q, hq⟩) - liftPoint p (z ⟨p, hp⟩) ≠ 0 :=
        sub_ne_zero.mpr (fun h ↦ hpq (liftPoint_injective h).1.symm)
      rw [← lineProjectionCount_liftPointSet_eq hz hp hq hpq hlift_ne] at hodd'
      exact (Nat.not_odd_iff_even.mpr ((isLineAllEven_iff.mp hLift).2 _)) hodd'
  · refine iff_of_false (fun hA ↦ heven (IsAllEven.even_card (by omega) hA))
      (fun hLift ↦ heven ?_)
    have hcard := IsLineAllEven.even_card (by omega : 1 ≤ 3) hLift
    rwa [card_liftPointSet] at hcard

end ConjectureAndInvariance

end EuclideanGeometry
