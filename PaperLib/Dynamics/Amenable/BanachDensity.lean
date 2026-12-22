module

public import PaperLib.Dynamics.OrbitEquivalence.ClopenCastle
public import TauCeti.GroupTheory.Amenable.Basic

import TauCeti.GroupTheory.Amenable.DiscreteFoelner

/-!
# Følner Invariance and Banach Densities

This module develops `(F, ε)`-invariance of finite subsets of a group `G`, Kerr–Szabó subset
stability and large-cardinality Følner forcing, and lower and upper Banach densities of subsets
under a group action `MulAction G Y`.

## Main declarations

- `Group.IsFolnerInvariant`, `Group.isFolnerInvariant_def`, `Group.isFolnerInvariant_iff`,
  `Group.isFolnerInvariant_iff_card_inf'`, `Group.isFolnerInvariant_image_mul_right`,
  `Group.amenable_iff_forall_isFolnerInvariant`: `(F, ε)`-invariance of finite group subsets and
  its exact bridges to `MulAction.IsFoelnerShape` and `TauCeti.Amenable`.
- `Group.exists_isFolnerInvariant_of_subset_card_ge`: Kerr–Szabó subset stability for
  `(K, ε)`-invariant sets.
- `Group.exists_isFolnerInvariant_card_gt`: large-cardinality Følner forcing on infinite groups.
- `MulAction.orbitDensity`, `MulAction.lowerBanachDensityOn`, `MulAction.upperBanachDensityOn`,
  `MulAction.lowerBanachDensity`, `MulAction.upperBanachDensity`: orbit densities and lower/upper
  Banach densities with bounds, monotonicity, complement duality, left-translate invariance,
  amenable subadditivity/superadditivity, covering lower bounds, and density-to-Følner counting.

## References

* Petr Naryshkin, *URP, comparison, mean dimension, and sharp shift embeddability*,
  arXiv:2410.01757 (2024) (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped Pointwise symmDiff

/-! ### `(F, ε)`-invariance of finite subsets of a group -/

namespace Group

section IsFolnerInvariant

variable {G : Type*} [Group G]

/-- A finite subset `S ⊆ G` is `(F, ε)`-invariant if `S` is nonempty and, whenever `F` is
nonempty, the common intersection `⋂ g ∈ F, g • S` has cardinality strictly greater than
`(1 - ε) * S.card`. -/
def IsFolnerInvariant (F : Finset G) (ε : ℝ) (S : Finset G) : Prop :=
  S.Nonempty ∧ (F.Nonempty →
    (1 - ε) * (S.card : ℝ) < (((⋂ g ∈ F, g • (S : Set G)).ncard : ℕ) : ℝ))

/-- Definitional unfolding of `Group.IsFolnerInvariant`. -/
theorem isFolnerInvariant_def (F : Finset G) (ε : ℝ) (S : Finset G) :
    IsFolnerInvariant F ε S = (S.Nonempty ∧ (F.Nonempty →
      (1 - ε) * (S.card : ℝ) < (((⋂ g ∈ F, g • (S : Set G)).ncard : ℕ) : ℝ))) := by rfl

/-- Equivalence characterization of `Group.IsFolnerInvariant`. -/
@[grind =]
theorem isFolnerInvariant_iff {F : Finset G} {ε : ℝ} {S : Finset G} :
    IsFolnerInvariant F ε S ↔ S.Nonempty ∧ (F.Nonempty →
      (1 - ε) * (S.card : ℝ) < (((⋂ g ∈ F, g • (S : Set G)).ncard : ℕ) : ℝ)) := by rfl

private lemma coe_inf'_smul [DecidableEq G] {F : Finset G} (hF : F.Nonempty) (S : Finset G) :
    ((F.inf' hF (fun g ↦ g • S) : Finset G) : Set G) = ⋂ g ∈ F, g • (S : Set G) := by
  ext x; simp [Finset.mem_inf', Finset.mem_smul_finset, Set.mem_smul_set]

/-- Under `[DecidableEq G]`, `(F, ε)`-invariance is expressed directly via `Finset.inf'`. -/
theorem isFolnerInvariant_iff_card_inf' [DecidableEq G] {F : Finset G} {ε : ℝ} {S : Finset G} :
    IsFolnerInvariant F ε S ↔ S.Nonempty ∧ ∀ hF : F.Nonempty,
      (1 - ε) * (S.card : ℝ) < ((F.inf' hF (fun g ↦ g • S)).card : ℝ) := by
  rw [isFolnerInvariant_iff]
  exact and_congr_right fun _ ↦ forall_congr' fun hF ↦ by
    rw [← coe_inf'_smul hF S, Set.ncard_coe_finset]

/-- A `(F, ε)`-invariant finite subset is nonempty. -/
theorem IsFolnerInvariant.nonempty {F : Finset G} {ε : ℝ} {S : Finset G}
    (h : IsFolnerInvariant F ε S) : S.Nonempty := h.1

/-- `(F, ε)`-invariance is antitone in the test set `F`. -/
theorem IsFolnerInvariant.of_subset {F₁ F₂ : Finset G} {ε : ℝ} {S : Finset G}
    (hsub : F₁ ⊆ F₂) (h : IsFolnerInvariant F₂ ε S) : IsFolnerInvariant F₁ ε S := by
  refine ⟨h.1, fun hF₁ ↦ ?_⟩
  obtain ⟨_, hg₀⟩ := id hF₁
  have hfin : (⋂ g ∈ F₁, g • (S : Set G)).Finite :=
    (S.finite_toSet.smul_set).subset (Set.biInter_subset_of_mem hg₀)
  exact (h.2 (hF₁.mono hsub)).trans_le
    (by exact_mod_cast Set.ncard_le_ncard (Set.biInter_subset_biInter_left hsub) hfin)

/-- `(F, ε)`-invariance is antitone in the test set `F`. -/
theorem antitone_isFolnerInvariant (ε : ℝ) (S : Finset G) :
    Antitone (fun F : Finset G ↦ IsFolnerInvariant F ε S) := fun _ _ hsub h ↦ h.of_subset hsub

/-- `(F, ε)`-invariance is monotone in the tolerance `ε`. -/
theorem IsFolnerInvariant.mono_eps {F : Finset G} {ε₁ ε₂ : ℝ} {S : Finset G}
    (hε : ε₁ ≤ ε₂) (h : IsFolnerInvariant F ε₁ S) : IsFolnerInvariant F ε₂ S :=
  ⟨h.1, fun hF ↦ (mul_le_mul_of_nonneg_right (sub_le_sub_left hε 1)
    (Nat.cast_nonneg _)).trans_lt (h.2 hF)⟩

/-- `(F, ε)`-invariance is monotone in the tolerance `ε`. -/
theorem monotone_isFolnerInvariant (F : Finset G) (S : Finset G) :
    Monotone (fun ε : ℝ ↦ IsFolnerInvariant F ε S) := fun _ _ hε h ↦ h.mono_eps hε

/-- Right-translation invariance of `Group.IsFolnerInvariant`. -/
theorem isFolnerInvariant_image_mul_right [DecidableEq G] {F : Finset G} {ε : ℝ}
    {S : Finset G} (h : G) :
    IsFolnerInvariant F ε (S.image (· * h)) ↔ IsFolnerInvariant F ε S := by
  have hinj : Function.Injective (· * h : G → G) := mul_left_injective h
  rw [isFolnerInvariant_iff_card_inf', isFolnerInvariant_iff_card_inf',
    Finset.card_image_of_injective S hinj]
  refine and_congr Finset.image_nonempty (forall_congr' fun hF ↦ ?_)
  have hinf : F.inf' hF (fun g ↦ g • S.image (· * h)) =
      (F.inf' hF (fun g ↦ g • S)).image (· * h) := by
    ext x; simp only [Finset.mem_inf', Finset.mem_smul_finset, Finset.mem_image, smul_eq_mul]
    refine ⟨fun hx ↦ ?_, fun ⟨_, hy, hx⟩ g hg ↦ ?_⟩
    · obtain ⟨g₀, hg₀⟩ := hF; obtain ⟨_, ⟨s, hs, rfl⟩, hyx⟩ := hx g₀ hg₀
      refine ⟨g₀ * s, fun g hg ↦ ?_, by rw [← hyx, mul_assoc]⟩
      obtain ⟨_, ⟨s', hs', rfl⟩, hzx⟩ := hx g hg
      exact ⟨s', hs', hinj (by dsimp only; rw [mul_assoc, hzx, ← hyx, ← mul_assoc])⟩
    · obtain ⟨s, hs, rfl⟩ := hy g hg; exact ⟨s * h, ⟨s, hs, rfl⟩, hx ▸ (mul_assoc g s h).symm⟩
  rw [hinf, Finset.card_image_of_injective _ hinj]

/-- Right translates of a `(F, ε)`-invariant set remain `(F, ε)`-invariant. -/
theorem IsFolnerInvariant.image_mul_right [DecidableEq G] {F : Finset G} {ε : ℝ}
    {S : Finset G} (hS : IsFolnerInvariant F ε S) (h : G) :
    IsFolnerInvariant F ε (S.image (· * h)) := (isFolnerInvariant_image_mul_right h).2 hS

/-- If `F` is nonempty and `S` is `(F, ε)`-invariant with `ε ≤ 1`, then `F.card ≤ S.card`. -/
theorem IsFolnerInvariant.card_le_of_le_one {F : Finset G} {ε : ℝ} {S : Finset G}
    (hF : F.Nonempty) (hε : ε ≤ 1) (hS : IsFolnerInvariant F ε S) : F.card ≤ S.card := by
  have hpos : (0 : ℝ) < (((⋂ g ∈ F, g • (S : Set G)).ncard : ℕ) : ℝ) :=
    (mul_nonneg (sub_nonneg.2 hε) (Nat.cast_nonneg _)).trans_lt (hS.2 hF)
  obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (by exact_mod_cast hpos.ne')
  classical
  have hsub : F.image (fun g ↦ g⁻¹ * x) ⊆ S := fun _ hy ↦ by
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hy
    have hxg := Set.mem_iInter₂.1 hx g hg
    rw [Set.mem_smul_set_iff_inv_smul_mem] at hxg; simpa [smul_eq_mul] using hxg
  exact (Finset.card_image_of_injective F fun _ _ h ↦
    inv_injective (mul_left_injective x h)).symm.trans_le (Finset.card_le_card hsub)

/-- If `1 ∈ K` and `S` is `(K, ε)`-invariant, then for every `g ∈ K`, `|S \ g • S| < ε * |S|`. -/
theorem IsFolnerInvariant.ncard_sdiff_lt {K : Finset G} {ε : ℝ} {S : Finset G}
    (h1 : (1 : G) ∈ K) {g : G} (hg : g ∈ K) (hS : IsFolnerInvariant K ε S) :
    (((S : Set G) \ (g • (S : Set G))).ncard : ℝ) < ε * (S.card : ℝ) := by
  classical
  let hK : K.Nonempty := ⟨1, h1⟩
  have hsub : K.inf' hK (fun k ↦ k • S) ⊆ S ∩ (g • S) := fun x hx ↦ by
    rw [Finset.mem_inf'] at hx; exact Finset.mem_inter.2 ⟨by simpa using hx 1 h1, hx g hg⟩
  have hlt : (1 - ε) * (S.card : ℝ) < ((S ∩ (g • S)).card : ℝ) :=
    ((isFolnerInvariant_iff_card_inf'.1 hS).2 hK).trans_le
      (by exact_mod_cast Finset.card_le_card hsub)
  have hreal : ((S \ (g • S)).card : ℝ) + ((S ∩ (g • S)).card : ℝ) = (S.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_inter S (g • S)
  rw [← Finset.coe_smul_finset, ← Finset.coe_sdiff, Set.ncard_coe_finset]; linarith

private lemma card_smul_sdiff_eq [DecidableEq G] (g : G) (S : Finset G) :
    ((g • S) \ S).card = (S \ (g • S)).card := by
  have h1 := Finset.card_sdiff_add_card_inter (g • S) S
  have h2 := Finset.card_sdiff_add_card_inter S (g • S)
  have hcard := Finset.card_smul_finset g S; rw [Finset.inter_comm] at h1; omega

private lemma card_symmDiff_smul_eq [DecidableEq G] (g : G) (S : Finset G) :
    (((g • S) ∆ S).card : ℝ) = 2 * ((S \ (g • S)).card : ℝ) := by
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  push_cast; rw [card_smul_sdiff_eq g S]; ring

/-- Bridge from `Group.IsFolnerInvariant (insert 1 K) ε S` to
`MulAction.IsFoelnerShape K (2 * ε) S`. -/
theorem IsFolnerInvariant.isFoelnerShape [DecidableEq G] {K : Finset G} {ε : ℝ} {S : Finset G}
    (hS : IsFolnerInvariant (insert 1 K) ε S) : MulAction.IsFoelnerShape K (2 * ε) S := by
  rw [MulAction.isFoelnerShape_iff_card_symmDiff]; intro g hg
  have hlt := hS.ncard_sdiff_lt (Finset.mem_insert_self 1 K) (Finset.mem_insert_of_mem hg)
  rw [← Finset.coe_smul_finset, ← Finset.coe_sdiff, Set.ncard_coe_finset] at hlt
  rw [card_symmDiff_smul_eq]; linarith

/-- Bridge from `MulAction.IsFoelnerShape K ε S` to `Group.IsFolnerInvariant`. -/
theorem _root_.MulAction.IsFoelnerShape.isFolnerInvariant {K : Finset G} {ε : ℝ} {S : Finset G}
    (hne : S.Nonempty) (hS : MulAction.IsFoelnerShape K ε S) :
    IsFolnerInvariant K ((K.card : ℝ) * ε / 2) S := by
  classical
  rw [MulAction.isFoelnerShape_iff_card_symmDiff] at hS
  rw [isFolnerInvariant_iff_card_inf']; refine ⟨hne, fun hK ↦ ?_⟩
  have hpart := Finset.card_sdiff_add_card_inter S (K.inf' hK (fun g ↦ g • S))
  rw [Finset.inter_comm] at hpart
  have hsdiff_sub :
      S \ K.inf' hK (fun g ↦ g • S) ⊆ K.biUnion (fun g ↦ S \ (g • S)) := fun x hx ↦ by
    rw [Finset.mem_sdiff, Finset.mem_inf'] at hx; push Not at hx
    obtain ⟨hxS, g, hgK, hxg⟩ := hx
    exact Finset.mem_biUnion.2 ⟨g, hgK, Finset.mem_sdiff.2 ⟨hxS, hxg⟩⟩
  have hsdiff_sum :
      ((S \ K.inf' hK (fun g ↦ g • S)).card : ℝ) ≤ ∑ g ∈ K, ((S \ (g • S)).card : ℝ) :=
    by exact_mod_cast (Finset.card_le_card hsdiff_sub).trans Finset.card_biUnion_le
  have hsum_lt : ∑ g ∈ K, ((S \ (g • S)).card : ℝ) < ∑ _g ∈ K, (ε / 2 * (S.card : ℝ)) :=
    Finset.sum_lt_sum_of_nonempty hK fun g hg ↦ by linarith [hS g hg, card_symmDiff_smul_eq g S]
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_lt
  have hinter : ((K.inf' hK (fun g ↦ g • S) ∩ S).card : ℝ) ≤
      ((K.inf' hK (fun g ↦ g • S)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card Finset.inter_subset_left
  have hreal : (S.card : ℝ) = ((S \ K.inf' hK (fun g ↦ g • S)).card : ℝ) +
      ((K.inf' hK (fun g ↦ g • S) ∩ S).card : ℝ) := by exact_mod_cast hpart.symm
  linarith

/-- Existence of `(F, ε)`-invariant subsets for all `(F, ε)` is equivalent to existence of
nonempty `(K, ε)`-invariant Følner shapes for all `(K, ε)`. -/
theorem exists_isFolnerInvariant_iff_exists_isFoelnerShape :
    (∀ (F : Finset G) (ε : ℝ), 0 < ε → ∃ S : Finset G, IsFolnerInvariant F ε S) ↔
      (∀ (K : Finset G) (ε : ℝ), 0 < ε →
        ∃ S : Finset G, S.Nonempty ∧ MulAction.IsFoelnerShape K ε S) := by
  classical
  refine ⟨fun h K ε hε ↦ ?_, fun h F ε hε ↦ ?_⟩
  · obtain ⟨S, hS⟩ := h (insert 1 K) (ε / 2) (half_pos hε)
    exact ⟨S, hS.1, by convert hS.isFoelnerShape using 2; ring⟩
  · let m : ℝ := max (F.card : ℝ) 1
    have hm : 0 < m := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    obtain ⟨S, hSne, hS⟩ := h F (2 * ε / m) (by positivity)
    refine ⟨S, (hS.isFolnerInvariant hSne).mono_eps ?_⟩
    calc (F.card : ℝ) * (2 * ε / m) / 2 ≤ m * (2 * ε / m) / 2 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by norm_num)
      _ = ε := by field_simp [hm.ne']

/-- A discrete group `G` is amenable if and only if for every finite `F : Finset G` and `ε > 0`
there exists a `(F, ε)`-invariant finite subset `S : Finset G`. -/
theorem amenable_iff_forall_isFolnerInvariant [TopologicalSpace G] [DiscreteTopology G] :
    TauCeti.Amenable G ↔
      ∀ (F : Finset G) (ε : ℝ), 0 < ε → ∃ S : Finset G, IsFolnerInvariant F ε S := by
  classical
  rw [TauCeti.amenable_iff_exists_finset, exists_isFolnerInvariant_iff_exists_isFoelnerShape]
  exact forall₃_congr fun K ε _ ↦ exists_congr fun S ↦ by
    rw [MulAction.isFoelnerShape_iff_card_symmDiff]

/-- An amenable discrete group admits `(F, ε)`-invariant finite subsets for every `F` and `ε`. -/
theorem Amenable.exists_isFolnerInvariant [TopologicalSpace G] [DiscreteTopology G]
    [TauCeti.Amenable G] (F : Finset G) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset G, IsFolnerInvariant F ε S := amenable_iff_forall_isFolnerInvariant.1 ‹_› F ε hε

/-- **Kerr–Szabó subset stability**: for any finite `K : Finset G` and `δ > 0`, there exists
`ε > 0` with `ε < 1 / 2` such that for every `(K, ε)`-invariant `F : Finset G` and every `F' ⊆ F`
with `(1 - ε) * F.card ≤ F'.card`, `F'` is `(K, δ)`-invariant. -/
theorem exists_isFolnerInvariant_of_subset_card_ge (K : Finset G) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧
      ∀ {F F' : Finset G}, IsFolnerInvariant K ε F → F' ⊆ F →
        (1 - ε) * (F.card : ℝ) ≤ (F'.card : ℝ) → IsFolnerInvariant K δ F' := by
  classical
  let m : ℝ := (K.card : ℝ) + 1
  have hm : 0 < m := by positivity
  let ε : ℝ := min (1 / 4) ((min δ 1) / (2 * m))
  have hmε_le : m * ε ≤ min δ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hm.le).trans_eq (by field_simp [hm.ne'])
  have hmε_lt_δ : m * ε < δ :=
    hmε_le.trans_lt ((half_lt_self (lt_min hδ zero_lt_one)).trans_le (min_le_left _ _))
  have hmε_lt_one : m * ε < 1 :=
    hmε_le.trans_lt ((half_lt_self (lt_min hδ zero_lt_one)).trans_le (min_le_right _ _))
  have hε_half : ε < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨ε, lt_min (by norm_num) (by positivity), hε_half, fun {F F'} hF hsub hcard ↦ ?_⟩
  have hFcard_pos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.2 hF.1.card_pos
  have hF'ne : F'.Nonempty := Finset.card_pos.1
    (by exact_mod_cast (mul_pos (by linarith) hFcard_pos).trans_le hcard)
  rw [isFolnerInvariant_iff_card_inf'] at hF ⊢; refine ⟨hF'ne, fun hK ↦ ?_⟩
  let I := K.inf' hK (fun g ↦ g • F); let I' := K.inf' hK (fun g ↦ g • F')
  have hI_diff : I \ I' ⊆ K.biUnion (fun g ↦ g • (F \ F')) := fun x hx ↦ by
    rw [Finset.mem_sdiff, Finset.mem_inf', Finset.mem_inf'] at hx; push Not at hx
    obtain ⟨hxI, g, hgK, hxg⟩ := hx; obtain ⟨y, hyF, rfl⟩ := Finset.mem_smul_finset.1 (hxI g hgK)
    exact Finset.mem_biUnion.2 ⟨g, hgK, Finset.mem_smul_finset.2
      ⟨y, Finset.mem_sdiff.2 ⟨hyF, fun hyF' ↦ hxg (Finset.mem_smul_finset.2 ⟨y, hyF', rfl⟩)⟩, rfl⟩⟩
  have hI'subI : I' ⊆ I := fun x hx ↦ by
    rw [Finset.mem_inf'] at hx ⊢
    intro g hg
    obtain ⟨y, hy, hyx⟩ := Finset.mem_smul_finset.1 (hx g hg)
    exact Finset.mem_smul_finset.2 ⟨y, hsub hy, hyx⟩
  have hcard_diff_FF' : ((F \ F').card : ℝ) ≤ ε * (F.card : ℝ) := by
    have : ((F \ F').card : ℝ) + (F'.card : ℝ) = (F.card : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub
    linarith
  have hcard_I_diff : ((I \ I').card : ℝ) ≤ (K.card : ℝ) * ε * (F.card : ℝ) := by
    have hnat : ((I \ I').card : ℝ) ≤ (K.card : ℝ) * ((F \ F').card : ℝ) := by
      exact_mod_cast ((Finset.card_le_card hI_diff).trans Finset.card_biUnion_le).trans_eq
        (by simp [Finset.card_smul_finset])
    exact hnat.trans (by nlinarith [show (0 : ℝ) ≤ K.card from Nat.cast_nonneg _])
  have hI_split : ((I \ I').card : ℝ) + (I'.card : ℝ) = (I.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hI'subI
  have hI'_gt : (1 - m * ε) * (F.card : ℝ) < (I'.card : ℝ) := by
    have hI_gt := hF.2 hK; have : m * ε = (K.card : ℝ) * ε + ε := by dsimp [m]; ring
    linarith
  rcases le_or_gt (1 - δ) 0 with hδ1 | hδ1
  · exact (mul_nonpos_of_nonpos_of_nonneg hδ1 (Nat.cast_nonneg _)).trans_lt
      ((mul_pos (by linarith) hFcard_pos).trans hI'_gt)
  · have hF'leF : (F'.card : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    exact (mul_le_mul_of_nonneg_left hF'leF hδ1.le).trans_lt
      ((mul_lt_mul_of_pos_right (by linarith) hFcard_pos).trans hI'_gt)

/-- **Large-cardinality Følner forcing**: on an infinite group `G`, for any finite `K : Finset G`,
`ε > 0`, and `M : ℝ`, there exist finite `K' ⊇ K` and `δ > 0` with `δ ≤ ε` such that every
`(K', δ)`-invariant finite subset `S` is `(K, ε)`-invariant and has cardinality strictly greater
than `M`. -/
theorem exists_isFolnerInvariant_card_gt [Infinite G] (K : Finset G) {ε : ℝ} (hε : 0 < ε)
    (M : ℝ) :
    ∃ K' : Finset G, K ⊆ K' ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧
      ∀ {S : Finset G}, IsFolnerInvariant K' δ S → IsFolnerInvariant K ε S ∧ M < (S.card : ℝ) := by
  classical
  obtain ⟨N, hMN⟩ := exists_nat_gt (max M 0)
  obtain ⟨T, hTcard⟩ := Infinite.exists_subset_card_eq G (max 1 N)
  refine ⟨K ∪ T, Finset.subset_union_left, min ε (1 / 2), lt_min hε (by norm_num),
    min_le_left _ _, fun {S} hS ↦ ?_⟩
  have hK'ne : (K ∪ T).Nonempty := (Finset.card_pos.1 (by omega)).mono Finset.subset_union_right
  have hle := hS.card_le_of_le_one hK'ne ((min_le_right _ _).trans (by norm_num))
  have hNK' : N ≤ (K ∪ T).card := by
    have : max 1 N ≤ (K ∪ T).card := hTcard ▸ Finset.card_le_card Finset.subset_union_right
    omega
  exact ⟨(hS.of_subset Finset.subset_union_left).mono_eps (min_le_left _ _),
    (le_max_left M 0).trans_lt (hMN.trans_le (by exact_mod_cast hNK'.trans hle))⟩

/-! ### Non-vacuity witnesses for `Group.IsFolnerInvariant` -/

/-- Positive `[Nontrivial]` witness: `{ofAdd 0, ofAdd 1, ofAdd 2}` in `Multiplicative ℤ` is
`({ofAdd 0, ofAdd 1}, 1 / 2)`-invariant. -/
theorem isFolnerInvariant_interval_multiplicative_int :
    IsFolnerInvariant
      ({Multiplicative.ofAdd (0 : ℤ), Multiplicative.ofAdd 1} : Finset (Multiplicative ℤ))
      (1 / 2 : ℝ)
      ({Multiplicative.ofAdd (0 : ℤ), Multiplicative.ofAdd 1,
        Multiplicative.ofAdd 2} : Finset (Multiplicative ℤ)) := by
  classical
  let e : ℤ → Multiplicative ℤ := Multiplicative.ofAdd
  let S : Finset (Multiplicative ℤ) := {e 0, e 1, e 2}
  rw [isFolnerInvariant_iff_card_inf']; refine ⟨⟨e 0, Finset.mem_insert_self _ _⟩, fun hF ↦ ?_⟩
  have hsub : ({e 1, e 2} : Finset (Multiplicative ℤ)) ⊆ ({e 0, e 1} : Finset _).inf' hF (· • S) :=
    fun x hx ↦ (Finset.mem_inf' hF).2 fun g hg ↦ Finset.mem_smul_finset.2 (by
      rcases Finset.mem_insert.1 hx with rfl | hx <;>
        rcases Finset.mem_insert.1 hg with rfl | hg <;>
        simp_all [S, e, ← ofAdd_add])
  have h2 : (2 : ℝ) ≤ ((({e 0, e 1} : Finset _).inf' hF (· • S)).card : ℝ) := by
    exact_mod_cast (Finset.card_pair (Multiplicative.ofAdd.injective.ne
      (by decide : (1 : ℤ) ≠ 2))) ▸ Finset.card_le_card hsub
  have hS3 : (S.card : ℝ) ≤ 3 := by exact_mod_cast (Finset.card_le_three : S.card ≤ 3)
  linarith

/-- Negative `[Nontrivial]` witness: `{1}` in `Multiplicative ℤ` is not
`({ofAdd 0, ofAdd 1}, 1 / 2)`-invariant. -/
theorem not_isFolnerInvariant_singleton_multiplicative_int :
    ¬ IsFolnerInvariant
      ({Multiplicative.ofAdd (0 : ℤ), Multiplicative.ofAdd 1} : Finset (Multiplicative ℤ))
      (1 / 2 : ℝ) ({1} : Finset (Multiplicative ℤ)) := by
  classical
  rw [isFolnerInvariant_iff_card_inf']; rintro ⟨_, h⟩
  let F : Finset (Multiplicative ℤ) := {Multiplicative.ofAdd (0 : ℤ), Multiplicative.ofAdd 1}
  have hF : F.Nonempty := ⟨_, Finset.mem_insert_self _ _⟩
  have hemp : F.inf' hF (fun g ↦ g • ({1} : Finset (Multiplicative ℤ))) = ∅ := by
    ext x; simp only [Finset.mem_inf', Finset.notMem_empty, iff_false]; intro hx
    have hx0 : x = Multiplicative.ofAdd (0 : ℤ) := by
      simpa [Finset.mem_smul_finset] using hx _ (Finset.mem_insert_self _ _)
    have hx1 : x = Multiplicative.ofAdd (1 : ℤ) := by
      simpa [Finset.mem_smul_finset] using
        hx _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have : (0 : ℤ) = 1 := Multiplicative.ofAdd.injective (hx0.symm.trans hx1); omega
  have hlt := h hF; rw [hemp, Finset.card_empty, Finset.card_singleton] at hlt; norm_num at hlt

end IsFolnerInvariant

end Group

/-! ### Orbit densities and lower/upper Banach densities -/

namespace MulAction

section BanachDensity

variable (G : Type*) [Group G] {Y : Type*} [MulAction G Y]

/-- Orbit density of `A ⊆ Y` along `F ⊆ G` at `y : Y`, defined as
`#{g ∈ F | g • y ∈ A} / |F|`. -/
noncomputable def orbitDensity (A : Set Y) (F : Finset G) (y : Y) : ℝ :=
  (({g : G | g ∈ F ∧ g • y ∈ A}.ncard : ℕ) : ℝ) / (F.card : ℝ)

/-- Definitional unfolding of `MulAction.orbitDensity`. -/
theorem orbitDensity_def (A : Set Y) (F : Finset G) (y : Y) :
    orbitDensity G A F y =
      (({g : G | g ∈ F ∧ g • y ∈ A}.ncard : ℕ) : ℝ) / (F.card : ℝ) := by rfl

/-- Lower Banach density of `A ⊆ Y` relative to a finite subset `F ⊆ G`. -/
noncomputable def lowerBanachDensityOn (A : Set Y) (F : Finset G) : ℝ :=
  sInf (Set.range (orbitDensity G A F))

/-- Definitional unfolding of `MulAction.lowerBanachDensityOn`. -/
theorem lowerBanachDensityOn_def (A : Set Y) (F : Finset G) :
    lowerBanachDensityOn G A F = sInf (Set.range (orbitDensity G A F)) := by rfl

/-- Upper Banach density of `A ⊆ Y` relative to a finite subset `F ⊆ G`. -/
noncomputable def upperBanachDensityOn (A : Set Y) (F : Finset G) : ℝ :=
  sSup (Set.range (orbitDensity G A F))

/-- Definitional unfolding of `MulAction.upperBanachDensityOn`. -/
theorem upperBanachDensityOn_def (A : Set Y) (F : Finset G) :
    upperBanachDensityOn G A F = sSup (Set.range (orbitDensity G A F)) := by rfl

/-- Lower Banach density of `A ⊆ Y`, defined as `sup_{F} lowerBanachDensityOn G A F`. -/
noncomputable def lowerBanachDensity (A : Set Y) : ℝ :=
  sSup {r : ℝ | ∃ F : Finset G, F.Nonempty ∧ r = lowerBanachDensityOn G A F}

/-- Definitional unfolding of `MulAction.lowerBanachDensity`. -/
theorem lowerBanachDensity_def (A : Set Y) :
    lowerBanachDensity G A =
      sSup {r : ℝ | ∃ F : Finset G, F.Nonempty ∧ r = lowerBanachDensityOn G A F} := by rfl

/-- Upper Banach density of `A ⊆ Y`, defined as `inf_{F} upperBanachDensityOn G A F`. -/
noncomputable def upperBanachDensity (A : Set Y) : ℝ :=
  sInf {r : ℝ | ∃ F : Finset G, F.Nonempty ∧ r = upperBanachDensityOn G A F}

/-- Definitional unfolding of `MulAction.upperBanachDensity`. -/
theorem upperBanachDensity_def (A : Set Y) :
    upperBanachDensity G A =
      sInf {r : ℝ | ∃ F : Finset G, F.Nonempty ∧ r = upperBanachDensityOn G A F} := by rfl

variable {G}

private lemma orbitDensity_eq_filter_card_div (A : Set Y) (F : Finset G) (y : Y)
    [DecidablePred (fun g : G ↦ g • y ∈ A)] :
    orbitDensity G A F y = ((F.filter (fun g ↦ g • y ∈ A)).card : ℝ) / (F.card : ℝ) := by
  rw [orbitDensity_def, show {g : G | g ∈ F ∧ g • y ∈ A} =
    ((F.filter (fun g ↦ g • y ∈ A) : Finset G) : Set G) by ext g; simp, Set.ncard_coe_finset]

/-- For a free action, `orbitDensity G A F y` equals `|A ∩ F • {y}| / |F|`. -/
theorem orbitDensity_eq_ncard_inter_div (hfree : ∀ (g : G) (x : Y), g • x = x → g = 1)
    (A : Set Y) (F : Finset G) (y : Y) :
    orbitDensity G A F y =
      (((A ∩ ((F : Set G) • ({y} : Set Y))).ncard : ℕ) : ℝ) / (F.card : ℝ) := by
  rw [orbitDensity_def]
  have hinj : Function.Injective (fun g : G ↦ g • y) := fun g₁ g₂ heq ↦ (eq_of_inv_mul_eq_one
    (hfree (g₂⁻¹ * g₁) y (by dsimp at heq; rw [mul_smul, heq, inv_smul_smul]))).symm
  have himg : (fun g : G ↦ g • y) '' {g : G | g ∈ F ∧ g • y ∈ A} =
      A ∩ ((F : Set G) • ({y} : Set Y)) := by
    ext z; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_smul,
      Set.mem_singleton_iff, Finset.mem_coe]
    exact ⟨fun ⟨g, ⟨hgF, hgy⟩, hz⟩ ↦ hz ▸ ⟨hgy, g, hgF, y, rfl, rfl⟩,
      fun ⟨hzA, g, hgF, _, rfl, hz⟩ ↦ ⟨g, ⟨hgF, hz ▸ hzA⟩, hz⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ hinj]

/-- Orbit density is nonnegative. -/
theorem orbitDensity_nonneg (A : Set Y) (F : Finset G) (y : Y) : 0 ≤ orbitDensity G A F y := by
  rw [orbitDensity_def]; positivity

/-- Orbit density is at most `1`. -/
theorem orbitDensity_le_one (A : Set Y) (F : Finset G) (y : Y) : orbitDensity G A F y ≤ 1 := by
  rw [orbitDensity_def]; by_cases hF : F.card = 0
  · simp [hF]
  · rw [div_le_one (Nat.cast_pos.2 (Nat.pos_of_ne_zero hF))]
    have hsub : {g : G | g ∈ F ∧ g • y ∈ A} ⊆ (F : Set G) := fun _ h ↦ h.1
    exact_mod_cast (Set.ncard_coe_finset F) ▸ Set.ncard_le_ncard hsub F.finite_toSet

/-- Orbit density is monotone in the subset `A`. -/
theorem orbitDensity_mono {A B : Set Y} (hAB : A ⊆ B) (F : Finset G) (y : Y) :
    orbitDensity G A F y ≤ orbitDensity G B F y := by
  rw [orbitDensity_def, orbitDensity_def]
  have hsub : {g : G | g ∈ F ∧ g • y ∈ A} ⊆ {g : G | g ∈ F ∧ g • y ∈ B} :=
    fun _ h ↦ ⟨h.1, hAB h.2⟩
  have hfin : {g : G | g ∈ F ∧ g • y ∈ B}.Finite := F.finite_toSet.subset fun _ h ↦ h.1
  exact div_le_div_of_nonneg_right (by exact_mod_cast Set.ncard_le_ncard hsub hfin)
    (Nat.cast_nonneg _)

@[simp]
theorem orbitDensity_empty (F : Finset G) (y : Y) : orbitDensity G (∅ : Set Y) F y = 0 := by
  simp [orbitDensity_def]

/-- Orbit density of `Set.univ` along any nonempty finite set is `1`. -/
theorem orbitDensity_univ {F : Finset G} (hF : F.Nonempty) (y : Y) :
    orbitDensity G (Set.univ : Set Y) F y = 1 := by
  rw [orbitDensity_def, show {g : G | g ∈ F ∧ g • y ∈ (Set.univ : Set Y)} = (F : Set G) by
    ext g; simp, Set.ncard_coe_finset, div_self (by exact_mod_cast hF.card_pos.ne')]

/-- Complement identity for `orbitDensity` along nonempty `F`. -/
theorem orbitDensity_compl (A : Set Y) {F : Finset G} (hF : F.Nonempty) (y : Y) :
    orbitDensity G Aᶜ F y = 1 - orbitDensity G A F y := by
  classical
  rw [orbitDensity_eq_filter_card_div, orbitDensity_eq_filter_card_div]
  have hreal : ((F.filter (fun g ↦ g • y ∈ A)).card : ℝ) +
      ((F.filter (fun g ↦ g • y ∈ Aᶜ)).card : ℝ) = (F.card : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := F) (p := fun g ↦ g • y ∈ A)
  have hFpos : (F.card : ℝ) ≠ 0 := by exact_mod_cast hF.card_pos.ne'
  field_simp [hFpos]; linarith

/-- Left-translate identity for `orbitDensity`. -/
theorem orbitDensity_smul_set [DecidableEq G] (g : G) (A : Set Y) (F : Finset G) (y : Y) :
    orbitDensity G (g • A) F y = orbitDensity G A (g⁻¹ • F) y := by
  rw [orbitDensity_def, orbitDensity_def]
  have himg : (g⁻¹ * ·) '' {k : G | k ∈ F ∧ k • y ∈ g • A} =
      {k : G | k ∈ g⁻¹ • F ∧ k • y ∈ A} := by
    ext k; simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_smul_finset, smul_eq_mul]
    exact ⟨fun ⟨h, ⟨hhF, hhy⟩, hk⟩ ↦ hk ▸ ⟨⟨h, hhF, rfl⟩,
        by rwa [Set.mem_smul_set_iff_inv_smul_mem, ← mul_smul] at hhy⟩,
      fun ⟨⟨h, hhF, hk⟩, hhy⟩ ↦ ⟨h, ⟨hhF, by
        rw [Set.mem_smul_set_iff_inv_smul_mem, ← mul_smul]; exact hk ▸ hhy⟩, hk⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ (mul_right_injective g⁻¹), Finset.card_smul_finset]

/-- Subadditivity of `orbitDensity`. -/
theorem orbitDensity_union_le (A B : Set Y) (F : Finset G) (y : Y) :
    orbitDensity G (A ∪ B) F y ≤ orbitDensity G A F y + orbitDensity G B F y := by
  classical
  rw [orbitDensity_eq_filter_card_div, orbitDensity_eq_filter_card_div,
    orbitDensity_eq_filter_card_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : F.filter (fun g ↦ g • y ∈ A ∪ B) ⊆
      F.filter (fun g ↦ g • y ∈ A) ∪ F.filter (fun g ↦ g • y ∈ B) := fun g hg ↦ by
    simp only [Finset.mem_filter, Finset.mem_union, Set.mem_union] at hg ⊢; tauto
  exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Finite additivity of `orbitDensity` on disjoint sets. -/
theorem orbitDensity_union_eq_of_disjoint {A B : Set Y} (hAB : Disjoint A B)
    (F : Finset G) (y : Y) :
    orbitDensity G (A ∪ B) F y = orbitDensity G A F y + orbitDensity G B F y := by
  classical
  rw [orbitDensity_eq_filter_card_div, orbitDensity_eq_filter_card_div,
    orbitDensity_eq_filter_card_div, ← add_div]
  have heq : F.filter (fun g ↦ g • y ∈ A ∪ B) =
      F.filter (fun g ↦ g • y ∈ A) ∪ F.filter (fun g ↦ g • y ∈ B) := by
    ext g; simp [Set.mem_union]; tauto
  have hdisj : Disjoint (F.filter (fun g ↦ g • y ∈ A)) (F.filter (fun g ↦ g • y ∈ B)) :=
    Finset.disjoint_left.2 fun _ hA hB ↦
      Set.disjoint_left.1 hAB (Finset.mem_filter.1 hA).2 (Finset.mem_filter.1 hB).2
  rw [heq, Finset.card_union_of_disjoint hdisj, Nat.cast_add]

private lemma bddBelow_range_orbitDensity (A : Set Y) (F : Finset G) :
    BddBelow (Set.range (orbitDensity G A F)) := ⟨0, fun _ ⟨y, hy⟩ ↦ hy ▸ orbitDensity_nonneg A F y⟩

private lemma bddAbove_range_orbitDensity (A : Set Y) (F : Finset G) :
    BddAbove (Set.range (orbitDensity G A F)) := ⟨1, fun _ ⟨y, hy⟩ ↦ hy ▸ orbitDensity_le_one A F y⟩

private lemma csInf_one_sub {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddAbove S) :
    sInf ((fun x ↦ 1 - x) '' S) = 1 - sSup S := by
  have hbdd' : BddBelow ((fun x ↦ 1 - x) '' S) :=
    ⟨1 - sSup S, fun _ ⟨x, hx, hy⟩ ↦ hy ▸ sub_le_sub_left (le_csSup hbdd hx) 1⟩
  refine le_antisymm ?_ (le_csInf (hne.image _) fun _ ⟨x, hx, hy⟩ ↦
    hy ▸ sub_le_sub_left (le_csSup hbdd hx) 1)
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le']; refine csSup_le hne fun x hx ↦ ?_
  rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
  exact csInf_le hbdd' (Set.mem_image_of_mem (1 - ·) hx)

private lemma csSup_one_sub {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddBelow S) :
    sSup ((fun x ↦ 1 - x) '' S) = 1 - sInf S := by
  have hbdd' : BddAbove ((fun x ↦ 1 - x) '' S) :=
    ⟨1 - sInf S, fun _ ⟨x, hx, hy⟩ ↦ hy ▸ sub_le_sub_left (csInf_le hbdd hx) 1⟩
  refine le_antisymm (csSup_le (hne.image _) fun _ ⟨x, hx, hy⟩ ↦
    hy ▸ sub_le_sub_left (csInf_le hbdd hx) 1) ?_
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']; refine le_csInf hne fun x hx ↦ ?_
  rw [sub_le_iff_le_add, add_comm, ← sub_le_iff_le_add]
  exact le_csSup hbdd' (Set.mem_image_of_mem (1 - ·) hx)

/-- `lowerBanachDensityOn G A F` is nonnegative. -/
theorem lowerBanachDensityOn_nonneg (A : Set Y) (F : Finset G) :
    0 ≤ lowerBanachDensityOn G A F := by
  rcases isEmpty_or_nonempty Y with _ | _
  · simp [lowerBanachDensityOn_def, Set.range_eq_empty]
  · exact le_csInf (Set.range_nonempty _) fun _ ⟨y, hy⟩ ↦ hy ▸ orbitDensity_nonneg A F y

/-- `lowerBanachDensityOn G A F` is at most `1`. -/
theorem lowerBanachDensityOn_le_one (A : Set Y) (F : Finset G) :
    lowerBanachDensityOn G A F ≤ 1 := by
  rcases isEmpty_or_nonempty Y with _ | ⟨⟨y⟩⟩
  · simp [lowerBanachDensityOn_def, Set.range_eq_empty]
  · exact (csInf_le (bddBelow_range_orbitDensity A F) ⟨y, rfl⟩).trans (orbitDensity_le_one A F y)

/-- `upperBanachDensityOn G A F` is nonnegative. -/
theorem upperBanachDensityOn_nonneg (A : Set Y) (F : Finset G) :
    0 ≤ upperBanachDensityOn G A F := by
  rcases isEmpty_or_nonempty Y with _ | ⟨⟨y⟩⟩
  · simp [upperBanachDensityOn_def, Set.range_eq_empty]
  · exact (orbitDensity_nonneg A F y).trans (le_csSup (bddAbove_range_orbitDensity A F) ⟨y, rfl⟩)

/-- `upperBanachDensityOn G A F` is at most `1`. -/
theorem upperBanachDensityOn_le_one (A : Set Y) (F : Finset G) :
    upperBanachDensityOn G A F ≤ 1 := by
  rcases isEmpty_or_nonempty Y with _ | _
  · simp [upperBanachDensityOn_def, Set.range_eq_empty]
  · exact csSup_le (Set.range_nonempty _) fun _ ⟨y, hy⟩ ↦ hy ▸ orbitDensity_le_one A F y

/-- Relative lower Banach density does not exceed relative upper Banach density. -/
theorem lowerBanachDensityOn_le_upperBanachDensityOn [Nonempty Y] (A : Set Y) (F : Finset G) :
    lowerBanachDensityOn G A F ≤ upperBanachDensityOn G A F :=
  let ⟨y⟩ := ‹Nonempty Y›
  (csInf_le (bddBelow_range_orbitDensity A F) ⟨y, rfl⟩).trans
    (le_csSup (bddAbove_range_orbitDensity A F) ⟨y, rfl⟩)

/-- Monotonicity of `lowerBanachDensityOn`. -/
theorem lowerBanachDensityOn_mono [Nonempty Y] {A B : Set Y} (hAB : A ⊆ B) (F : Finset G) :
    lowerBanachDensityOn G A F ≤ lowerBanachDensityOn G B F :=
  le_csInf (Set.range_nonempty _) fun _ ⟨y, hy⟩ ↦ hy ▸
    (csInf_le (bddBelow_range_orbitDensity A F) ⟨y, rfl⟩).trans (orbitDensity_mono hAB F y)

/-- Monotonicity of `upperBanachDensityOn`. -/
theorem upperBanachDensityOn_mono [Nonempty Y] {A B : Set Y} (hAB : A ⊆ B) (F : Finset G) :
    upperBanachDensityOn G A F ≤ upperBanachDensityOn G B F :=
  csSup_le (Set.range_nonempty _) fun _ ⟨y, hy⟩ ↦ hy ▸
    (orbitDensity_mono hAB F y).trans (le_csSup (bddAbove_range_orbitDensity B F) ⟨y, rfl⟩)

/-- Complement identity for `lowerBanachDensityOn`. -/
theorem lowerBanachDensityOn_compl [Nonempty Y] (A : Set Y) {F : Finset G} (hF : F.Nonempty) :
    lowerBanachDensityOn G Aᶜ F = 1 - upperBanachDensityOn G A F := by
  rw [lowerBanachDensityOn_def, upperBanachDensityOn_def,
    show Set.range (orbitDensity G Aᶜ F) = (fun x ↦ 1 - x) '' Set.range (orbitDensity G A F) by
      ext r; simp [orbitDensity_compl A hF],
    csInf_one_sub (Set.range_nonempty _) (bddAbove_range_orbitDensity A F)]

/-- Complement identity for `upperBanachDensityOn`. -/
theorem upperBanachDensityOn_compl [Nonempty Y] (A : Set Y) {F : Finset G} (hF : F.Nonempty) :
    upperBanachDensityOn G Aᶜ F = 1 - lowerBanachDensityOn G A F := by
  rw [upperBanachDensityOn_def, lowerBanachDensityOn_def,
    show Set.range (orbitDensity G Aᶜ F) = (fun x ↦ 1 - x) '' Set.range (orbitDensity G A F) by
      ext r; simp [orbitDensity_compl A hF],
    csSup_one_sub (Set.range_nonempty _) (bddBelow_range_orbitDensity A F)]

/-- Left-translate identity for `lowerBanachDensityOn`. -/
theorem lowerBanachDensityOn_smul_set [DecidableEq G] (g : G) (A : Set Y) (F : Finset G) :
    lowerBanachDensityOn G (g • A) F = lowerBanachDensityOn G A (g⁻¹ • F) := by
  simp only [lowerBanachDensityOn_def, funext (orbitDensity_smul_set g A F)]

/-- Left-translate identity for `upperBanachDensityOn`. -/
theorem upperBanachDensityOn_smul_set [DecidableEq G] (g : G) (A : Set Y) (F : Finset G) :
    upperBanachDensityOn G (g • A) F = upperBanachDensityOn G A (g⁻¹ • F) := by
  simp only [upperBanachDensityOn_def, funext (orbitDensity_smul_set g A F)]

/-- Finite subadditivity of `upperBanachDensityOn`. -/
theorem upperBanachDensityOn_union_le [Nonempty Y] (A B : Set Y) (F : Finset G) :
    upperBanachDensityOn G (A ∪ B) F ≤ upperBanachDensityOn G A F + upperBanachDensityOn G B F :=
  csSup_le (Set.range_nonempty _) fun _ ⟨y, hy⟩ ↦ hy ▸ (orbitDensity_union_le A B F y).trans
    (add_le_add (le_csSup (bddAbove_range_orbitDensity A F) ⟨y, rfl⟩)
      (le_csSup (bddAbove_range_orbitDensity B F) ⟨y, rfl⟩))

/-- Disjoint superadditivity of `lowerBanachDensityOn`. -/
theorem le_lowerBanachDensityOn_union_of_disjoint [Nonempty Y] {A B : Set Y}
    (hAB : Disjoint A B) (F : Finset G) :
    lowerBanachDensityOn G A F + lowerBanachDensityOn G B F ≤ lowerBanachDensityOn G (A ∪ B) F :=
  le_csInf (Set.range_nonempty _) fun _ ⟨y, hy⟩ ↦ hy ▸
    (add_le_add (csInf_le (bddBelow_range_orbitDensity A F) ⟨y, rfl⟩)
      (csInf_le (bddBelow_range_orbitDensity B F) ⟨y, rfl⟩)).trans_eq
      (orbitDensity_union_eq_of_disjoint hAB F y).symm

private lemma lowerBanachDensity_set_nonempty (A : Set Y) :
    {r : ℝ | ∃ F : Finset G, F.Nonempty ∧ r = lowerBanachDensityOn G A F}.Nonempty :=
  ⟨_, {1}, Finset.singleton_nonempty 1, rfl⟩

private lemma upperBanachDensity_set_nonempty (A : Set Y) :
    {r : ℝ | ∃ F : Finset G, F.Nonempty ∧ r = upperBanachDensityOn G A F}.Nonempty :=
  ⟨_, {1}, Finset.singleton_nonempty 1, rfl⟩

private lemma bddAbove_lowerBanachDensity_set (A : Set Y) :
    BddAbove {r : ℝ | ∃ F : Finset G, F.Nonempty ∧ r = lowerBanachDensityOn G A F} :=
  ⟨1, fun _ ⟨F, _, h⟩ ↦ h ▸ lowerBanachDensityOn_le_one A F⟩

private lemma bddBelow_upperBanachDensity_set (A : Set Y) :
    BddBelow {r : ℝ | ∃ F : Finset G, F.Nonempty ∧ r = upperBanachDensityOn G A F} :=
  ⟨0, fun _ ⟨F, _, h⟩ ↦ h ▸ upperBanachDensityOn_nonneg A F⟩

/-- `lowerBanachDensity G A` is nonnegative. -/
theorem lowerBanachDensity_nonneg (A : Set Y) : 0 ≤ lowerBanachDensity G A :=
  (lowerBanachDensityOn_nonneg A {1}).trans
    (le_csSup (bddAbove_lowerBanachDensity_set A) ⟨{1}, Finset.singleton_nonempty 1, rfl⟩)

/-- `lowerBanachDensity G A` is at most `1`. -/
theorem lowerBanachDensity_le_one (A : Set Y) : lowerBanachDensity G A ≤ 1 :=
  csSup_le (lowerBanachDensity_set_nonempty A) fun _ ⟨F, _, h⟩ ↦ h ▸ lowerBanachDensityOn_le_one A F

/-- `upperBanachDensity G A` is nonnegative. -/
theorem upperBanachDensity_nonneg (A : Set Y) : 0 ≤ upperBanachDensity G A :=
  le_csInf (upperBanachDensity_set_nonempty A) fun _ ⟨F, _, h⟩ ↦ h ▸ upperBanachDensityOn_nonneg A F

/-- `upperBanachDensity G A` is at most `1`. -/
theorem upperBanachDensity_le_one (A : Set Y) : upperBanachDensity G A ≤ 1 :=
  (csInf_le (bddBelow_upperBanachDensity_set A) ⟨{1}, Finset.singleton_nonempty 1, rfl⟩).trans
    (upperBanachDensityOn_le_one A {1})

/-- `lowerBanachDensityOn G A F ≤ lowerBanachDensity G A` for every nonempty `F`. -/
theorem lowerBanachDensityOn_le_lowerBanachDensity (A : Set Y) {F : Finset G} (hF : F.Nonempty) :
    lowerBanachDensityOn G A F ≤ lowerBanachDensity G A :=
  le_csSup (bddAbove_lowerBanachDensity_set A) ⟨F, hF, rfl⟩

/-- `upperBanachDensity G A ≤ upperBanachDensityOn G A F` for every nonempty `F`. -/
theorem upperBanachDensity_le_upperBanachDensityOn (A : Set Y) {F : Finset G} (hF : F.Nonempty) :
    upperBanachDensity G A ≤ upperBanachDensityOn G A F :=
  csInf_le (bddBelow_upperBanachDensity_set A) ⟨F, hF, rfl⟩

/-- Lower Banach density is monotone in the subset `A`. -/
theorem lowerBanachDensity_mono [Nonempty Y] {A B : Set Y} (hAB : A ⊆ B) :
    lowerBanachDensity G A ≤ lowerBanachDensity G B :=
  csSup_le (lowerBanachDensity_set_nonempty A) fun _ ⟨F, hF, h⟩ ↦ h ▸
    (lowerBanachDensityOn_mono hAB F).trans (lowerBanachDensityOn_le_lowerBanachDensity B hF)

/-- Upper Banach density is monotone in the subset `A`. -/
theorem upperBanachDensity_mono [Nonempty Y] {A B : Set Y} (hAB : A ⊆ B) :
    upperBanachDensity G A ≤ upperBanachDensity G B :=
  le_csInf (upperBanachDensity_set_nonempty B) fun _ ⟨F, hF, h⟩ ↦ h ▸
    (upperBanachDensity_le_upperBanachDensityOn A hF).trans (upperBanachDensityOn_mono hAB F)

/-- Complement duality: `upperBanachDensity G Aᶜ = 1 - lowerBanachDensity G A`. -/
theorem upperBanachDensity_compl [Nonempty Y] (A : Set Y) :
    upperBanachDensity G Aᶜ = 1 - lowerBanachDensity G A := by
  rw [upperBanachDensity_def, lowerBanachDensity_def]
  have hset : {r : ℝ | ∃ F : Finset G, F.Nonempty ∧ r = upperBanachDensityOn G Aᶜ F} =
      (fun x ↦ 1 - x) ''
        {r : ℝ | ∃ F : Finset G, F.Nonempty ∧ r = lowerBanachDensityOn G A F} := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨fun ⟨F, hF, hr⟩ ↦ ⟨lowerBanachDensityOn G A F, ⟨F, hF, rfl⟩,
      hr ▸ (upperBanachDensityOn_compl A hF).symm⟩,
      fun ⟨_, ⟨F, hF, hr⟩, h⟩ ↦ ⟨F, hF, h ▸ hr ▸ (upperBanachDensityOn_compl A hF).symm⟩⟩
  rw [hset, csInf_one_sub (lowerBanachDensity_set_nonempty A) (bddAbove_lowerBanachDensity_set A)]

/-- Complement duality: `lowerBanachDensity G Aᶜ = 1 - upperBanachDensity G A`. -/
theorem lowerBanachDensity_compl [Nonempty Y] (A : Set Y) :
    lowerBanachDensity G Aᶜ = 1 - upperBanachDensity G A := by
  have h := upperBanachDensity_compl (G := G) Aᶜ; rw [compl_compl] at h; linarith

/-- Left-translate invariance of lower Banach density. -/
theorem lowerBanachDensity_smul_set (g : G) (A : Set Y) :
    lowerBanachDensity G (g • A) = lowerBanachDensity G A := by
  classical
  rw [lowerBanachDensity_def, lowerBanachDensity_def]; congr 1; ext r; simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨F, hF, h⟩ ↦ ⟨g⁻¹ • F, hF.smul_finset, h.trans (lowerBanachDensityOn_smul_set g A F)⟩,
    fun ⟨F, hF, h⟩ ↦ ⟨g • F, hF.smul_finset,
      h.trans (by rw [lowerBanachDensityOn_smul_set, inv_smul_smul])⟩⟩

/-- Left-translate invariance of upper Banach density. -/
theorem upperBanachDensity_smul_set (g : G) (A : Set Y) :
    upperBanachDensity G (g • A) = upperBanachDensity G A := by
  classical
  rw [upperBanachDensity_def, upperBanachDensity_def]; congr 1; ext r; simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨F, hF, h⟩ ↦ ⟨g⁻¹ • F, hF.smul_finset, h.trans (upperBanachDensityOn_smul_set g A F)⟩,
    fun ⟨F, hF, h⟩ ↦ ⟨g • F, hF.smul_finset,
      h.trans (by rw [upperBanachDensityOn_smul_set, inv_smul_smul])⟩⟩

/-! ### Fubini orbit-averaging bounds and density-to-Følner counting -/

private lemma sum_orbitDensity_mul_eq [DecidableEq G] (A : Set Y) {F₁ : Finset G}
    (hF₁ : F₁.Nonempty) (S : Finset G) (y : Y) [DecidablePred (fun k : G ↦ k • y ∈ A)] :
    (∑ h ∈ S, orbitDensity G A F₁ (h • y)) * (F₁.card : ℝ) =
      ∑ g ∈ F₁, (((g • S).filter (fun k ↦ k • y ∈ A)).card : ℝ) := by
  classical
  have h1 : ∀ h ∈ S, orbitDensity G A F₁ (h • y) * (F₁.card : ℝ) =
      ((F₁.filter (fun g ↦ g • (h • y) ∈ A)).card : ℝ) := fun h _ ↦ by
    rw [orbitDensity_eq_filter_card_div, div_mul_cancel₀ _ (by exact_mod_cast hF₁.card_pos.ne')]
  rw [Finset.sum_mul, Finset.sum_congr rfl h1]
  have hnat : ∑ h ∈ S, (F₁.filter (fun g ↦ g • (h • y) ∈ A)).card =
      ∑ g ∈ F₁, ((g • S).filter (fun k ↦ k • y ∈ A)).card := by
    simp only [Finset.card_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Finset.smul_finset_def, Finset.sum_image (fun a _ b _ hab ↦
      mul_right_injective g (by simpa [smul_eq_mul] using hab))]
    exact Finset.sum_congr rfl fun h _ ↦ by simp [smul_eq_mul, mul_smul]
  exact_mod_cast hnat

private lemma filter_card_sdiff_bound [DecidableEq G] (S : Finset G) (g : G) (P : G → Prop)
    [DecidablePred P] :
    ((S.filter P).card : ℝ) ≤ (((g • S).filter P).card : ℝ) + ((S \ (g • S)).card : ℝ) ∧
    (((g • S).filter P).card : ℝ) ≤ ((S.filter P).card : ℝ) + (((g • S) \ S).card : ℝ) := by
  have h1 : S.filter P ⊆ ((g • S).filter P) ∪ (S \ (g • S)) := fun x hx ↦ by
    rw [Finset.mem_filter] at hx
    exact if hxg : x ∈ g • S then Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hxg, hx.2⟩)
      else Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hx.1, hxg⟩)
  have h2 : (g • S).filter P ⊆ (S.filter P) ∪ ((g • S) \ S) := fun x hx ↦ by
    rw [Finset.mem_filter] at hx
    exact if hxS : x ∈ S then Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hxS, hx.2⟩)
      else Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hx.1, hxS⟩)
  exact ⟨by exact_mod_cast (Finset.card_le_card h1).trans (Finset.card_union_le _ _),
    by exact_mod_cast (Finset.card_le_card h2).trans (Finset.card_union_le _ _)⟩

/-- If `F₁` is nonempty and `S` is `(insert 1 F₁, ε)`-invariant, then for every `y : Y`,
`orbitDensity G A S y < upperBanachDensityOn G A F₁ + ε`. -/
theorem orbitDensity_lt_upperBanachDensityOn_add [DecidableEq G] (A : Set Y) {F₁ S : Finset G}
    (hF₁ : F₁.Nonempty) {ε : ℝ} (hS : Group.IsFolnerInvariant (insert 1 F₁) ε S) (y : Y) :
    orbitDensity G A S y < upperBanachDensityOn G A F₁ + ε := by
  classical
  have hF₁pos : (0 : ℝ) < (F₁.card : ℝ) := Nat.cast_pos.2 hF₁.card_pos
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.2 hS.1.card_pos
  have hsum_lt : (F₁.card : ℝ) * ((S.filter (fun k ↦ k • y ∈ A)).card : ℝ) <
      (∑ g ∈ F₁, (((g • S).filter (fun k ↦ k • y ∈ A)).card : ℝ)) +
        (F₁.card : ℝ) * (ε * (S.card : ℝ)) := by
    have h1 : ∑ _g ∈ F₁, ((S.filter (fun k ↦ k • y ∈ A)).card : ℝ) <
        ∑ g ∈ F₁, ((((g • S).filter (fun k ↦ k • y ∈ A)).card : ℝ) + ε * (S.card : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty hF₁ fun g hg ↦ by
        have hlt := hS.ncard_sdiff_lt (Finset.mem_insert_self 1 F₁) (Finset.mem_insert_of_mem hg)
        rw [← Finset.coe_smul_finset, ← Finset.coe_sdiff, Set.ncard_coe_finset] at hlt
        linarith [(filter_card_sdiff_bound S g (fun k ↦ k • y ∈ A)).1]
    simpa [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] using h1
  have hfub : ∑ g ∈ F₁, (((g • S).filter (fun k ↦ k • y ∈ A)).card : ℝ) ≤
      (S.card : ℝ) * upperBanachDensityOn G A F₁ * (F₁.card : ℝ) := by
    rw [← sum_orbitDensity_mul_eq A hF₁ S y]
    exact mul_le_mul_of_nonneg_right ((Finset.sum_le_sum fun h _ ↦
      le_csSup (bddAbove_range_orbitDensity A F₁) ⟨h • y, rfl⟩).trans_eq
      (by rw [upperBanachDensityOn_def]; simp)) hF₁pos.le
  rw [orbitDensity_eq_filter_card_div, div_lt_iff₀ hSpos]
  exact lt_of_mul_lt_mul_left (by linarith) hF₁pos.le

/-- If `F₁` is nonempty and `S` is `(insert 1 F₁, ε)`-invariant, then for every `y : Y`,
`lowerBanachDensityOn G A F₁ < orbitDensity G A S y + ε`. -/
theorem lowerBanachDensityOn_lt_orbitDensity_add [DecidableEq G] (A : Set Y) {F₁ S : Finset G}
    (hF₁ : F₁.Nonempty) {ε : ℝ} (hS : Group.IsFolnerInvariant (insert 1 F₁) ε S) (y : Y) :
    lowerBanachDensityOn G A F₁ < orbitDensity G A S y + ε := by
  classical
  have hF₁pos : (0 : ℝ) < (F₁.card : ℝ) := Nat.cast_pos.2 hF₁.card_pos
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.2 hS.1.card_pos
  have hsum_lt : (∑ g ∈ F₁, (((g • S).filter (fun k ↦ k • y ∈ A)).card : ℝ)) <
      (F₁.card : ℝ) * (((S.filter (fun k ↦ k • y ∈ A)).card : ℝ) + ε * (S.card : ℝ)) := by
    have h1 : ∑ g ∈ F₁, (((g • S).filter (fun k ↦ k • y ∈ A)).card : ℝ) <
        ∑ _g ∈ F₁, (((S.filter (fun k ↦ k • y ∈ A)).card : ℝ) + ε * (S.card : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty hF₁ fun g hg ↦ by
        have hlt := hS.ncard_sdiff_lt (Finset.mem_insert_self 1 F₁) (Finset.mem_insert_of_mem hg)
        rw [← Finset.coe_smul_finset, ← Finset.coe_sdiff, Set.ncard_coe_finset] at hlt
        have hcard_eq : (((g • S) \ S).card : ℝ) = ((S \ (g • S)).card : ℝ) := by
          exact_mod_cast Group.card_smul_sdiff_eq g S
        linarith [(filter_card_sdiff_bound S g (fun k ↦ k • y ∈ A)).2]
    simpa [Finset.sum_const, nsmul_eq_mul, mul_add] using h1
  have hfub : (S.card : ℝ) * lowerBanachDensityOn G A F₁ * (F₁.card : ℝ) ≤
      ∑ g ∈ F₁, (((g • S).filter (fun k ↦ k • y ∈ A)).card : ℝ) := by
    rw [← sum_orbitDensity_mul_eq A hF₁ S y]
    refine mul_le_mul_of_nonneg_right ((by simp only [Finset.sum_const, nsmul_eq_mul] :
      (S.card : ℝ) * lowerBanachDensityOn G A F₁ = ∑ _h ∈ S, lowerBanachDensityOn G A F₁).trans_le
      (Finset.sum_le_sum fun h _ ↦ csInf_le (bddBelow_range_orbitDensity A F₁) ⟨h • y, rfl⟩))
      hF₁pos.le
  rw [orbitDensity_eq_filter_card_div, ← sub_lt_iff_lt_add, lt_div_iff₀ hSpos]
  have hdiv : (S.card : ℝ) * lowerBanachDensityOn G A F₁ <
      ((S.filter (fun k ↦ k • y ∈ A)).card : ℝ) + ε * (S.card : ℝ) :=
    lt_of_mul_lt_mul_left (by linarith) hF₁pos.le
  linarith

/-- Relative upper Banach density bound along a `(insert 1 F₁, ε)`-invariant set. -/
theorem upperBanachDensityOn_le_add_of_isFolnerInvariant [DecidableEq G] [Nonempty Y]
    (A : Set Y) {F₁ S : Finset G} (hF₁ : F₁.Nonempty) {ε : ℝ}
    (hS : Group.IsFolnerInvariant (insert 1 F₁) ε S) :
    upperBanachDensityOn G A S ≤ upperBanachDensityOn G A F₁ + ε :=
  csSup_le (Set.range_nonempty _) fun _ ⟨y, hy⟩ ↦
    hy ▸ (orbitDensity_lt_upperBanachDensityOn_add A hF₁ hS y).le

/-- Relative lower Banach density bound along a `(insert 1 F₁, ε)`-invariant set. -/
theorem sub_le_lowerBanachDensityOn_of_isFolnerInvariant [DecidableEq G] [Nonempty Y]
    (A : Set Y) {F₁ S : Finset G} (hF₁ : F₁.Nonempty) {ε : ℝ}
    (hS : Group.IsFolnerInvariant (insert 1 F₁) ε S) :
    lowerBanachDensityOn G A F₁ - ε ≤ lowerBanachDensityOn G A S :=
  le_csInf (Set.range_nonempty _) fun _ ⟨y, hy⟩ ↦
    by linarith [lowerBanachDensityOn_lt_orbitDensity_add A hF₁ hS y]

/-- **Density-to-Følner counting lemma (upper density)**: if `upperBanachDensity G A < c`, then
there exist finite `K : Finset G` and `ε > 0` such that for every `(K, ε)`-invariant `S : Finset G`
and every `y : Y`, `orbitDensity G A S y < c`. -/
theorem exists_isFolnerInvariant_orbitDensity_lt_of_upperBanachDensity_lt (A : Set Y) {c : ℝ}
    (hc : upperBanachDensity G A < c) :
    ∃ K : Finset G, ∃ ε : ℝ, 0 < ε ∧
      ∀ {S : Finset G}, Group.IsFolnerInvariant K ε S → ∀ y : Y, orbitDensity G A S y < c := by
  classical
  obtain ⟨_, ⟨F₁, hF₁, rfl⟩, hlt⟩ :=
    (csInf_lt_iff (bddBelow_upperBanachDensity_set A) (upperBanachDensity_set_nonempty A)).1 hc
  exact ⟨insert 1 F₁, c - upperBanachDensityOn G A F₁, sub_pos.2 hlt, fun hS y ↦
    by linarith [orbitDensity_lt_upperBanachDensityOn_add A hF₁ hS y]⟩

/-- **Density-to-Følner counting lemma (lower density)**: if `c < lowerBanachDensity G B`, then
there exist finite `K : Finset G` and `ε > 0` such that for every `(K, ε)`-invariant `S : Finset G`
and every `y : Y`, `c < orbitDensity G B S y`. -/
theorem exists_isFolnerInvariant_lt_orbitDensity_of_lt_lowerBanachDensity (B : Set Y) {c : ℝ}
    (hc : c < lowerBanachDensity G B) :
    ∃ K : Finset G, ∃ ε : ℝ, 0 < ε ∧
      ∀ {S : Finset G}, Group.IsFolnerInvariant K ε S → ∀ y : Y, c < orbitDensity G B S y := by
  classical
  obtain ⟨_, ⟨F₁, hF₁, rfl⟩, hlt⟩ :=
    (lt_csSup_iff (bddAbove_lowerBanachDensity_set B) (lowerBanachDensity_set_nonempty B)).1 hc
  exact ⟨insert 1 F₁, lowerBanachDensityOn G B F₁ - c, sub_pos.2 hlt, fun hS y ↦
    by linarith [lowerBanachDensityOn_lt_orbitDensity_add B hF₁ hS y]⟩

private lemma approx_lowerBanachDensity (A : Set Y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Finset G, F.Nonempty ∧ lowerBanachDensity G A - δ < lowerBanachDensityOn G A F := by
  obtain ⟨_, ⟨F, hF, rfl⟩, h⟩ := (lt_csSup_iff (bddAbove_lowerBanachDensity_set (G := G) A)
    (lowerBanachDensity_set_nonempty (G := G) A)).1 (sub_lt_self (lowerBanachDensity G A) hδ)
  exact ⟨F, hF, h⟩

private lemma approx_upperBanachDensity (A : Set Y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Finset G, F.Nonempty ∧ upperBanachDensityOn G A F < upperBanachDensity G A + δ := by
  obtain ⟨_, ⟨F, hF, rfl⟩, h⟩ := (csInf_lt_iff (bddBelow_upperBanachDensity_set (G := G) A)
    (upperBanachDensity_set_nonempty (G := G) A)).1
    (lt_add_of_pos_right (upperBanachDensity G A) hδ)
  exact ⟨F, hF, h⟩

section AmenableBanachDensity

variable [TopologicalSpace G] [DiscreteTopology G] [TauCeti.Amenable G]

/-- For an amenable discrete group acting on a nonempty set `Y`, lower Banach density never
exceeds upper Banach density. -/
theorem lowerBanachDensity_le_upperBanachDensity [Nonempty Y] (A : Set Y) :
    lowerBanachDensity G A ≤ upperBanachDensity G A := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_; classical
  obtain ⟨F₁, hF₁, hlt1⟩ := approx_lowerBanachDensity (G := G) A (δ := ε / 4) (by positivity)
  obtain ⟨F₂, hF₂, hlt2⟩ := approx_upperBanachDensity (G := G) A (δ := ε / 4) (by positivity)
  obtain ⟨S, hS⟩ := Group.Amenable.exists_isFolnerInvariant
    (insert 1 (F₁ ∪ F₂)) (ε := ε / 4) (by positivity)
  linarith [sub_le_lowerBanachDensityOn_of_isFolnerInvariant A hF₁
      (hS.of_subset (Finset.insert_subset_insert 1 Finset.subset_union_left)),
    upperBanachDensityOn_le_add_of_isFolnerInvariant A hF₂
      (hS.of_subset (Finset.insert_subset_insert 1 Finset.subset_union_right)),
    lowerBanachDensityOn_le_upperBanachDensityOn A S]

/-- Finite subadditivity of upper Banach density for actions of amenable discrete groups. -/
theorem upperBanachDensity_union_le [Nonempty Y] (A B : Set Y) :
    upperBanachDensity G (A ∪ B) ≤ upperBanachDensity G A + upperBanachDensity G B := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_; classical
  obtain ⟨F₁, hF₁, hltA⟩ := approx_upperBanachDensity (G := G) A (δ := ε / 4) (by positivity)
  obtain ⟨F₂, hF₂, hltB⟩ := approx_upperBanachDensity (G := G) B (δ := ε / 4) (by positivity)
  obtain ⟨S, hS⟩ := Group.Amenable.exists_isFolnerInvariant
    (insert 1 (F₁ ∪ F₂)) (ε := ε / 4) (by positivity)
  linarith [upperBanachDensity_le_upperBanachDensityOn (A ∪ B) hS.1,
    upperBanachDensityOn_union_le A B S,
    upperBanachDensityOn_le_add_of_isFolnerInvariant A hF₁
      (hS.of_subset (Finset.insert_subset_insert 1 Finset.subset_union_left)),
    upperBanachDensityOn_le_add_of_isFolnerInvariant B hF₂
      (hS.of_subset (Finset.insert_subset_insert 1 Finset.subset_union_right))]

/-- Superadditivity of lower Banach density on disjoint subsets for actions of amenable discrete
groups. -/
theorem le_lowerBanachDensity_union_of_disjoint [Nonempty Y] {A B : Set Y} (hAB : Disjoint A B) :
    lowerBanachDensity G A + lowerBanachDensity G B ≤ lowerBanachDensity G (A ∪ B) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_; classical
  obtain ⟨F₁, hF₁, hltA⟩ := approx_lowerBanachDensity (G := G) A (δ := ε / 4) (by positivity)
  obtain ⟨F₂, hF₂, hltB⟩ := approx_lowerBanachDensity (G := G) B (δ := ε / 4) (by positivity)
  obtain ⟨S, hS⟩ := Group.Amenable.exists_isFolnerInvariant
    (insert 1 (F₁ ∪ F₂)) (ε := ε / 4) (by positivity)
  linarith [sub_le_lowerBanachDensityOn_of_isFolnerInvariant A hF₁
      (hS.of_subset (Finset.insert_subset_insert 1 Finset.subset_union_left)),
    sub_le_lowerBanachDensityOn_of_isFolnerInvariant B hF₂
      (hS.of_subset (Finset.insert_subset_insert 1 Finset.subset_union_right)),
    le_lowerBanachDensityOn_union_of_disjoint hAB S,
    lowerBanachDensityOn_le_lowerBanachDensity (A ∪ B) hS.1]

end AmenableBanachDensity

/-- If `M` is nonempty and `(M : Set G) • U = Set.univ`, then
`1 / M.card ≤ lowerBanachDensity G U`. -/
theorem one_div_card_le_lowerBanachDensity_of_smul_eq_univ [Nonempty Y] {M : Finset G}
    (hM : M.Nonempty) {U : Set Y} (hcov : (M : Set G) • U = Set.univ) :
    (1 : ℝ) / (M.card : ℝ) ≤ lowerBanachDensity G U := by
  classical
  let F : Finset G := M.image Inv.inv
  refine (le_csInf (Set.range_nonempty _) ?_).trans
    (lowerBanachDensityOn_le_lowerBanachDensity U (hM.image Inv.inv))
  rintro _ ⟨y, rfl⟩
  obtain ⟨m, hm, u, hu, hmu⟩ := Set.mem_smul.1 (hcov ▸ Set.mem_univ y)
  have hfin : {g : G | g ∈ F ∧ g • y ∈ U}.Finite := F.finite_toSet.subset fun _ h ↦ h.1
  have hncard : 1 ≤ {g : G | g ∈ F ∧ g • y ∈ U}.ncard :=
    Nat.succ_le_of_lt ((Set.ncard_pos hfin).2
      ⟨m⁻¹, Finset.mem_image_of_mem _ hm, by simpa [← hmu, inv_smul_smul] using hu⟩)
  rw [orbitDensity_def, Finset.card_image_of_injective M inv_injective]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hncard) (Nat.cast_nonneg _)

/-! ### Non-vacuity witnesses for Banach densities -/

@[simp]
theorem lowerBanachDensity_empty [Nonempty Y] : lowerBanachDensity G (∅ : Set Y) = 0 :=
  le_antisymm (csSup_le (lowerBanachDensity_set_nonempty _) fun _ ⟨F, _, h⟩ ↦ h ▸
    csInf_le (bddBelow_range_orbitDensity ∅ F) ⟨Classical.arbitrary Y, orbitDensity_empty F _⟩)
    (lowerBanachDensity_nonneg _)

@[simp]
theorem upperBanachDensity_empty : upperBanachDensity G (∅ : Set Y) = 0 := by
  refine le_antisymm ((upperBanachDensity_le_upperBanachDensityOn ∅
    (Finset.singleton_nonempty 1)).trans ?_) (upperBanachDensity_nonneg _)
  rcases isEmpty_or_nonempty Y with _ | _
  · simp [upperBanachDensityOn_def, Set.range_eq_empty]
  · exact csSup_le (Set.range_nonempty _) fun _ ⟨y, hy⟩ ↦ hy ▸ (orbitDensity_empty _ y).le

@[simp]
theorem lowerBanachDensity_univ [Nonempty Y] : lowerBanachDensity G (Set.univ : Set Y) = 1 :=
  le_antisymm (lowerBanachDensity_le_one _) ((le_csInf (Set.range_nonempty _) fun _ ⟨y, hy⟩ ↦
    hy ▸ (orbitDensity_univ (Finset.singleton_nonempty (1 : G)) y).ge).trans
      (lowerBanachDensityOn_le_lowerBanachDensity (G := G) _ (Finset.singleton_nonempty 1)))

@[simp]
theorem upperBanachDensity_univ [Nonempty Y] : upperBanachDensity G (Set.univ : Set Y) = 1 :=
  le_antisymm (upperBanachDensity_le_one _) (le_csInf (upperBanachDensity_set_nonempty _)
    fun _ ⟨F, hF, h⟩ ↦ h ▸ (orbitDensity_univ hF (Classical.arbitrary Y)).ge.trans
      (le_csSup (bddAbove_range_orbitDensity _ F) ⟨Classical.arbitrary Y, rfl⟩))

/-- Positive `[Nontrivial]` witness: `{true}` under `Equiv.Perm Bool` has lower Banach density
`1 / 2`. -/
theorem lowerBanachDensity_singleton_true_perm_bool :
    lowerBanachDensity (Equiv.Perm Bool) ({true} : Set Bool) = 1 / 2 := by
  have horb : ∀ b : Bool,
      orbitDensity (Equiv.Perm Bool) ({true} : Set Bool) Finset.univ b = 1 / 2 := fun b ↦ by
    have hcard : (Finset.univ : Finset (Equiv.Perm Bool)).card = 2 := by decide
    have hfilt : (Finset.univ.filter fun g : Equiv.Perm Bool ↦ g • b = true).card = 1 := by
      cases b <;> decide
    rw [orbitDensity_eq_filter_card_div, show (Finset.univ.filter fun g : Equiv.Perm Bool ↦
      g • b ∈ ({true} : Set Bool)) = Finset.univ.filter fun g ↦ g • b = true by rfl,
      hfilt, hcard]; norm_num
  have hlb : lowerBanachDensityOn (Equiv.Perm Bool) ({true} : Set Bool) Finset.univ = 1 / 2 := by
    simp [lowerBanachDensityOn_def, horb]
  refine le_antisymm (csSup_le (lowerBanachDensity_set_nonempty _) fun _ ⟨F, hF, h⟩ ↦ ?_)
    (hlb ▸ lowerBanachDensityOn_le_lowerBanachDensity _ Finset.univ_nonempty)
  have hF_avg : (∑ h ∈ (Finset.univ : Finset (Equiv.Perm Bool)),
      orbitDensity (Equiv.Perm Bool) ({true} : Set Bool) F (h • true)) =
      (Finset.univ : Finset (Equiv.Perm Bool)).card * (1 / 2 : ℝ) := by
    have hterm : ∀ g ∈ F, ((Finset.filter (fun k : Equiv.Perm Bool ↦ k • true ∈ ({true} : Set Bool))
        (g • (Finset.univ : Finset (Equiv.Perm Bool)))).card : ℝ) =
        (Finset.univ : Finset (Equiv.Perm Bool)).card * (1 / 2 : ℝ) := fun g _ ↦ by
      rw [show g • (Finset.univ : Finset (Equiv.Perm Bool)) = Finset.univ by ext σ; simp]
      have ho := horb true; rw [orbitDensity_eq_filter_card_div] at ho
      rw [mul_comm]
      exact (div_eq_iff (by exact_mod_cast Finset.univ_nonempty.card_pos.ne')).1 ho
    have hfub := sum_orbitDensity_mul_eq (G := Equiv.Perm Bool) ({true} : Set Bool) hF
      Finset.univ true
    exact mul_right_cancel₀ (by exact_mod_cast hF.card_pos.ne' : (F.card : ℝ) ≠ 0)
      (by rw [hfub, Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_comm])
  have hle_sum : ((Finset.univ : Finset (Equiv.Perm Bool)).card : ℝ) *
      lowerBanachDensityOn (Equiv.Perm Bool) ({true} : Set Bool) F ≤
      ∑ h ∈ (Finset.univ : Finset (Equiv.Perm Bool)),
        orbitDensity (Equiv.Perm Bool) ({true} : Set Bool) F (h • true) :=
    (by simp : _ = ∑ _h ∈ (Finset.univ : Finset (Equiv.Perm Bool)),
      lowerBanachDensityOn (Equiv.Perm Bool) ({true} : Set Bool) F).trans_le
      (Finset.sum_le_sum fun k _ ↦ csInf_le (bddBelow_range_orbitDensity _ F) ⟨k • true, rfl⟩)
  rw [hF_avg] at hle_sum
  exact h ▸ le_of_mul_le_mul_left hle_sum (by exact_mod_cast Finset.univ_nonempty.card_pos)

/-- Positive `[Nontrivial]` witness: `{true}` under `Equiv.Perm Bool` has upper Banach density
`1 / 2`. -/
theorem upperBanachDensity_singleton_true_perm_bool :
    upperBanachDensity (Equiv.Perm Bool) ({true} : Set Bool) = 1 / 2 := by
  have hsmul : Equiv.swap true false • ({true} : Set Bool) = {false} := by
    ext b; cases b <;> simp [Equiv.Perm.smul_def]
  have hcompl : ({true} : Set Bool)ᶜ = {false} := by ext b; cases b <;> simp
  rw [← compl_compl ({true} : Set Bool), upperBanachDensity_compl, hcompl, ← hsmul,
    lowerBanachDensity_smul_set, lowerBanachDensity_singleton_true_perm_bool]; norm_num

/-- Separation witness on `Multiplicative ℤ`: `{g | 0 ≤ g.toAdd}` has lower Banach density `0`. -/
theorem lowerBanachDensity_nonneg_multiplicative_int :
    lowerBanachDensity (Multiplicative ℤ) {g : Multiplicative ℤ | (0 : ℤ) ≤ g.toAdd} = 0 := by
  let A : Set (Multiplicative ℤ) := {g : Multiplicative ℤ | (0 : ℤ) ≤ g.toAdd}
  refine le_antisymm (csSup_le (lowerBanachDensity_set_nonempty A) fun _ ⟨F, hF, h⟩ ↦ ?_)
    (lowerBanachDensity_nonneg A)
  let y : Multiplicative ℤ := Multiplicative.ofAdd (-F.sup' hF Multiplicative.toAdd - 1)
  have hemp : {g : Multiplicative ℤ | g ∈ F ∧ g • y ∈ A} = ∅ := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, A, smul_eq_mul]
    intro hg hmem; have := Finset.le_sup' Multiplicative.toAdd hg
    simp only [toAdd_mul, toAdd_ofAdd, y] at hmem; omega
  have horb : orbitDensity (Multiplicative ℤ) A F y = 0 := by
    rw [orbitDensity_def, hemp, Set.ncard_empty, Nat.cast_zero, zero_div]
  exact h ▸ horb ▸ csInf_le (bddBelow_range_orbitDensity A F) ⟨y, rfl⟩

/-- Separation witness on `Multiplicative ℤ`: `{g | 0 ≤ g.toAdd}` has upper Banach density `1`. -/
theorem upperBanachDensity_nonneg_multiplicative_int :
    upperBanachDensity (Multiplicative ℤ) {g : Multiplicative ℤ | (0 : ℤ) ≤ g.toAdd} = 1 := by
  let A : Set (Multiplicative ℤ) := {g : Multiplicative ℤ | (0 : ℤ) ≤ g.toAdd}
  refine le_antisymm (upperBanachDensity_le_one A)
    (le_csInf (upperBanachDensity_set_nonempty A) fun _ ⟨F, hF, h⟩ ↦ ?_)
  let y : Multiplicative ℤ := Multiplicative.ofAdd (-F.inf' hF Multiplicative.toAdd)
  have hall : {g : Multiplicative ℤ | g ∈ F ∧ g • y ∈ A} = (F : Set (Multiplicative ℤ)) := by
    ext g; simp only [Set.mem_ofPred_eq, Finset.mem_coe, and_iff_left_iff_imp, A, smul_eq_mul]
    intro hg; have := Finset.inf'_le Multiplicative.toAdd hg
    simp only [toAdd_mul, toAdd_ofAdd, y]; omega
  have horb : orbitDensity (Multiplicative ℤ) A F y = 1 := by
    rw [orbitDensity_def, hall, Set.ncard_coe_finset, div_self (by exact_mod_cast hF.card_pos.ne')]
  exact h ▸ horb ▸ le_csSup (bddAbove_range_orbitDensity A F) ⟨y, rfl⟩

end BanachDensity

end MulAction
