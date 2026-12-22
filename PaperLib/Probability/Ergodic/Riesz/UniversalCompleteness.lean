module

public import PaperLib.Probability.Ergodic.Riesz.UniversalCompletion
public import PaperLib.Algebra.VectorLattice.Projection

import Mathlib.Tactic.Linarith

/-!
# Dedekind and Lateral Completeness of the Universal Completion $E^u$

This module establishes the order-completeness properties of `VectorLattice.UniversalCompletion`
for any Dedekind complete real vector lattice `E` and `e ≥ 0`:

1. **Dedekind completeness (`VectorLattice.instIsDedekindCompleteUniversalCompletion`)**:
   every nonempty bounded-above subset of `UniversalCompletion e he` admits a least upper bound,
   constructed sectionwise over an upper-bound orthogonal partition of `e`.
2. **Lateral completeness (`VectorLattice.isLaterallyComplete_universalCompletion`)**:
   every nonempty pairwise disjoint subset of nonnegative elements in `UniversalCompletion e he`
   admits a least upper bound, constructed by gluing carrier fragments `compOf p (a.val p)` and
   completing by `e - r₀`.

## Main declarations

- `VectorLattice.instIsDedekindCompleteUniversalCompletion`
- `VectorLattice.isLaterallyComplete_universalCompletion`

## References

* Youssef Azouzi, Marwa Masmoudi, *Some characterizations of ergodicity in Riesz spaces*,
  arXiv:2312.12454 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace VectorLattice

open PaperLib.VectorLattice

section CompletenessHelpers

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E] {e : E} {he : 0 ≤ e}

omit [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E] in
private lemma disjoint_of_le_of_nonneg {a b a' b' : E} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haa : a ≤ a') (hbb : b ≤ b') (hd : Disjoint a' b') : Disjoint a b :=
  disjoint_of_abs_le_left (by rwa [abs_of_nonneg ha, abs_of_nonneg (ha.trans haa)])
    (disjoint_of_abs_le_right (by rwa [abs_of_nonneg hb, abs_of_nonneg (hb.trans hbb)]) hd)

omit [IsDedekindComplete E] in
private lemma disjoint_of_mem_principalBand {a b y : E} (hy : y ∈ principalBand a)
    (hab : Disjoint a b) : Disjoint y b :=
  ((principalBand_le_iff (isBand_disjointComplementSubmodule {b})).mpr
    fun _ hz ↦ Set.mem_singleton_iff.mp hz ▸ hab) hy b (Set.mem_singleton b)

omit [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E] in
private lemma isFragment_inf_left {u v : E} (he' : 0 ≤ e)
    (hu : IsFragment u e) (hv : IsFragment v e) : IsFragment (u ⊓ v) u :=
  ((hu.inf_mem he' hv).le_iff_isFragment_of_nonneg he' hu).mp inf_le_left

omit [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E] in
private lemma isFragment_inf_right {u v : E} (he' : 0 ≤ e)
    (hu : IsFragment u e) (hv : IsFragment v e) : IsFragment (u ⊓ v) v :=
  ((hu.inf_mem he' hv).le_iff_isFragment_of_nonneg he' hv).mp inf_le_right

private noncomputable def pickL (a b : PreUniversalElem e he) (r : E) : E := by
  classical
  exact if h : ∃ p ∈ a.part.carrier, ∃ q ∈ b.part.carrier, r = p ⊓ q then
    principalBandProj r (a.val h.choose)
  else 0

private noncomputable def pickR (a b : PreUniversalElem e he) (r : E) : E := by
  classical
  exact if h : ∃ p ∈ a.part.carrier, ∃ q ∈ b.part.carrier, r = p ⊓ q then
    principalBandProj r (b.val h.choose_spec.2.choose)
  else 0

private lemma pickL_inf {a b : PreUniversalElem e he} {p q : E}
    (hp : p ∈ a.part.carrier) (hq : q ∈ b.part.carrier) :
    pickL a b (p ⊓ q) = principalBandProj (p ⊓ q) (a.val p) := by
  classical
  have hex : ∃ p' ∈ a.part.carrier, ∃ q' ∈ b.part.carrier, p ⊓ q = p' ⊓ q' := ⟨p, hp, q, hq, rfl⟩
  dsimp only [pickL]
  split_ifs
  set p' := hex.choose
  have hp' := hex.choose_spec.1
  have hpq_eq : p ⊓ q = p' ⊓ hex.choose_spec.2.choose := hex.choose_spec.2.choose_spec.2
  rcases eq_or_ne p' p with hpp | hpp
  · rw [hpp]
  · have hpq0 := le_inf (a.part.nonneg he hp) (b.part.nonneg he hq)
    have hd : p ⊓ q = 0 := by
      have hdisj := (disjoint_iff_of_nonneg hpq0 hpq0).mp
        (disjoint_of_le_of_nonneg hpq0 hpq0 inf_le_left (le_trans (le_of_eq hpq_eq) inf_le_left)
          (a.part.pairwiseDisjoint hp hp' (Ne.symm hpp)))
      rwa [inf_idem] at hdisj
    rw [hd, principalBandProj_zero_left, principalBandProj_zero_left]

private lemma pickR_inf {a b : PreUniversalElem e he} {p q : E}
    (hp : p ∈ a.part.carrier) (hq : q ∈ b.part.carrier) :
    pickR a b (p ⊓ q) = principalBandProj (p ⊓ q) (b.val q) := by
  classical
  have hex : ∃ p' ∈ a.part.carrier, ∃ q' ∈ b.part.carrier, p ⊓ q = p' ⊓ q' := ⟨p, hp, q, hq, rfl⟩
  dsimp only [pickR]
  split_ifs
  set q' := hex.choose_spec.2.choose
  have hq' := hex.choose_spec.2.choose_spec.1
  have hpq_eq : p ⊓ q = hex.choose ⊓ q' := hex.choose_spec.2.choose_spec.2
  rcases eq_or_ne q' q with hqq | hqq
  · rw [hqq]
  · have hpq0 := le_inf (a.part.nonneg he hp) (b.part.nonneg he hq)
    have hd : p ⊓ q = 0 := by
      have hdisj := (disjoint_iff_of_nonneg hpq0 hpq0).mp
        (disjoint_of_le_of_nonneg hpq0 hpq0 inf_le_right (le_trans (le_of_eq hpq_eq) inf_le_right)
          (b.part.pairwiseDisjoint hq hq' (Ne.symm hqq)))
      rwa [inf_idem] at hdisj
    rw [hd, principalBandProj_zero_left, principalBandProj_zero_left]

private lemma pickL_mem {a b : PreUniversalElem e he} {r : E}
    (hr : r ∈ (a.part.refine he b.part).carrier) : pickL a b r ∈ principalOrderIdeal r := by
  rcases hr with ⟨p, hp, q, hq, rfl⟩; rw [pickL_inf hp hq]
  exact principalBandProj_mem_principalOrderIdeal
    (isFragment_inf_left he (a.part.isFragment p hp) (b.part.isFragment q hq)) (a.mem p hp)

private lemma pickR_mem {a b : PreUniversalElem e he} {r : E}
    (hr : r ∈ (a.part.refine he b.part).carrier) : pickR a b r ∈ principalOrderIdeal r := by
  rcases hr with ⟨p, hp, q, hq, rfl⟩; rw [pickR_inf hp hq]
  exact principalBandProj_mem_principalOrderIdeal
    (isFragment_inf_right he (a.part.isFragment p hp) (b.part.isFragment q hq)) (b.mem q hq)

private noncomputable def refL (a b : PreUniversalElem e he) : PreUniversalElem e he :=
  ⟨a.part.refine he b.part, pickL a b, fun _ ↦ pickL_mem⟩

private noncomputable def refR (a b : PreUniversalElem e he) : PreUniversalElem e he :=
  ⟨a.part.refine he b.part, pickR a b, fun _ ↦ pickR_mem⟩

private lemma mk_eq_refL (a b : PreUniversalElem e he) :
    (UniversalCompletion.mk a : UniversalCompletion e he) = UniversalCompletion.mk (refL a b) := by
  refine UniversalCompletion.mk_sound fun p hp q hq ↦ ?_
  rcases hq with ⟨p', hp', q', hq', rfl⟩
  dsimp only [refL]
  rw [pickL_inf hp' hq', ← principalBandProj_eq_self_of_mem_principalOrderIdeal
      (a.part.nonneg he hp) (a.mem p hp), principalBandProj_principalBandProj he
      ((a.part.isFragment p' hp').inf_mem he (b.part.isFragment q' hq'))
      (a.part.isFragment p hp)]
  rcases eq_or_ne p p' with rfl | hne
  · rw [principalBandProj_principalBandProj he (a.part.isFragment p hp)
        ((a.part.isFragment p hp).inf_mem he (b.part.isFragment q' hq')),
      inf_of_le_right inf_le_left, inf_of_le_left inf_le_left]
  · have hd := disjoint_of_le_of_nonneg (a.part.nonneg he hp)
      (le_inf (a.part.nonneg he hp') (b.part.nonneg he hq')) le_rfl inf_le_left
      (a.part.pairwiseDisjoint hp hp' hne)
    rw [(disjoint_iff_of_nonneg (le_inf (a.part.nonneg he hp') (b.part.nonneg he hq'))
        (a.part.nonneg he hp)).mp hd.symm, principalBandProj_zero_left,
      principalBandProj_eq_zero_of_disjoint_of_mem_principalOrderIdeal hd
        (by rw [← pickL_inf hp' hq']; exact pickL_mem ⟨p', hp', q', hq', rfl⟩)]

private lemma mk_eq_refR (a b : PreUniversalElem e he) :
    (UniversalCompletion.mk b : UniversalCompletion e he) = UniversalCompletion.mk (refR a b) := by
  refine UniversalCompletion.mk_sound fun q hq p hp ↦ ?_
  rcases hp with ⟨p', hp', q', hq', rfl⟩
  dsimp only [refR]
  rw [pickR_inf hp' hq', ← principalBandProj_eq_self_of_mem_principalOrderIdeal
      (b.part.nonneg he hq) (b.mem q hq), principalBandProj_principalBandProj he
      ((a.part.isFragment p' hp').inf_mem he (b.part.isFragment q' hq'))
      (b.part.isFragment q hq)]
  rcases eq_or_ne q q' with rfl | hne
  · rw [principalBandProj_principalBandProj he (b.part.isFragment q hq)
        ((a.part.isFragment p' hp').inf_mem he (b.part.isFragment q hq)),
      inf_of_le_right inf_le_right, inf_of_le_left inf_le_right]
  · have hd := disjoint_of_le_of_nonneg (b.part.nonneg he hq)
      (le_inf (a.part.nonneg he hp') (b.part.nonneg he hq')) le_rfl inf_le_right
      (b.part.pairwiseDisjoint hq hq' hne)
    rw [(disjoint_iff_of_nonneg (le_inf (a.part.nonneg he hp') (b.part.nonneg he hq'))
        (b.part.nonneg he hq)).mp hd.symm, principalBandProj_zero_left,
      principalBandProj_eq_zero_of_disjoint_of_mem_principalOrderIdeal hd
        (by rw [← pickR_inf hp' hq']; exact pickR_mem ⟨p', hp', q', hq', rfl⟩)]

end CompletenessHelpers

section UniversalCompletenessInstances

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E] {e : E} {he : 0 ≤ e}

/-- The universal completion `UniversalCompletion e he` is Dedekind complete. -/
instance instIsDedekindCompleteUniversalCompletion :
    IsDedekindComplete (UniversalCompletion e he) where
  exists_isLUB S hne hbdd := by
    let _ : IsArchimedeanLatticeGroup E :=
      IsDedekindComplete.isArchimedeanLatticeGroup ‹IsDedekindComplete E›
    obtain ⟨s₀, hs₀⟩ := hne; obtain ⟨b₀, hb₀⟩ := hbdd
    suffices hnn : ∀ (T : Set (UniversalCompletion e he)), T.Nonempty →
        (∀ t ∈ T, 0 ≤ t) → BddAbove T → ∃ u : UniversalCompletion e he, IsLUB T u by
      let T : Set (UniversalCompletion e he) := (fun s ↦ (s ⊔ s₀) - s₀) '' S
      obtain ⟨v, hv⟩ := hnn T ⟨(s₀ ⊔ s₀) - s₀, s₀, hs₀, rfl⟩
        (by rintro _ ⟨s, _, rfl⟩; exact sub_nonneg.mpr le_sup_right)
        ⟨(b₀ ⊔ s₀) - s₀, by
          rintro _ ⟨s, hs, rfl⟩; exact sub_le_sub_right (sup_le_sup_right (hb₀ hs) s₀) s₀⟩
      refine ⟨v + s₀, ⟨fun s hs ↦ ?_, fun w hw ↦ ?_⟩⟩
      · calc s ≤ s ⊔ s₀ := le_sup_left
          _ = ((s ⊔ s₀) - s₀) + s₀ := (sub_add_cancel _ _).symm
          _ ≤ v + s₀ := add_le_add_left (hv.1 ⟨s, hs, rfl⟩) s₀
      · refine le_sub_iff_add_le.mp (hv.2 ?_)
        rintro _ ⟨s, hs, rfl⟩
        exact sub_le_sub_right (sup_le (hw hs) (hw hs₀)) s₀
    clear S s₀ hs₀ b₀ hb₀
    intro S hne hnonneg ⟨u₀, hu₀⟩
    obtain ⟨a₀, rfl⟩ := UniversalCompletion.exists_rep u₀
    let P := a₀.part
    let S_p (p : E) : Set E :=
      {y : E | ∃ (a : PreUniversalElem e he),
        (UniversalCompletion.mk a : UniversalCompletion e he) ∈ S ∧
        ∃ q ∈ a.part.carrier, y = principalBandProj (p ⊓ q) (a.val q)}
    have hSp_ne : ∀ p ∈ P.carrier, (S_p p).Nonempty := fun p _ ↦ by
      obtain ⟨s₁, hs₁⟩ := hne; obtain ⟨a₁, rfl⟩ := UniversalCompletion.exists_rep s₁
      obtain ⟨q₁, hq₁⟩ := a₁.part.nonempty; exact ⟨_, a₁, hs₁, q₁, hq₁, rfl⟩
    have hSp_bdd : ∀ p ∈ P.carrier, a₀.val p ∈ upperBounds (S_p p) := by
      rintro p hp _ ⟨a, ha, q, hq, rfl⟩
      have hle :
          (UniversalCompletion.mk a : UniversalCompletion e he) ≤ UniversalCompletion.mk a₀ :=
        hu₀ ha
      rw [mk_eq_refL a a₀, mk_eq_refR a a₀] at hle
      dsimp only [refL, refR] at hle
      rw [UniversalCompletion.le_mk_iff] at hle
      have h1 := hle (q ⊓ p) ⟨q, hq, p, hp, rfl⟩
      rw [pickL_inf hq hp, pickR_inf hq hp, inf_comm q p] at h1
      obtain ⟨s₁, hs₁⟩ := hne
      have h0u₀ : (0 : UniversalCompletion e he) ≤ UniversalCompletion.mk a₀ :=
        (hnonneg s₁ hs₁).trans (hu₀ hs₁)
      rw [UniversalCompletion.zero_eq_mk_on P, UniversalCompletion.le_mk_iff] at h0u₀
      exact h1.trans (bandProj_le _ _ (h0u₀ p hp))
    let f (p : E) : E := latticeSup (S_p p)
    have hf_lub : ∀ p ∈ P.carrier, IsLUB (S_p p) (f p) := fun p hp ↦
      isLUB_latticeSup (IsDedekindComplete.exists_isLUB (hSp_ne p hp) ⟨a₀.val p, hSp_bdd p hp⟩)
    have hf_mem : ∀ p ∈ P.carrier, f p ∈ principalOrderIdeal p := fun p hp ↦ by
      obtain ⟨_, a₁, ha₁, q₁, hq₁, rfl⟩ := hSp_ne p hp
      have h0s : (0 : UniversalCompletion e he) ≤ UniversalCompletion.mk a₁ := hnonneg _ ha₁
      rw [UniversalCompletion.zero_eq_mk_on a₁.part, UniversalCompletion.le_mk_iff] at h0s
      exact (isOrderIdeal_principalOrderIdeal p).mem_of_nonneg_of_le
        ((bandProj_nonneg _ _ (h0s q₁ hq₁)).trans ((hf_lub p hp).1 ⟨a₁, ha₁, q₁, hq₁, rfl⟩))
        ((hf_lub p hp).2 (hSp_bdd p hp)) (a₀.mem p hp)
    let c₀ : PreUniversalElem e he := ⟨P, f, hf_mem⟩
    refine ⟨UniversalCompletion.mk c₀, ⟨fun s hs ↦ ?_, fun w hw ↦ ?_⟩⟩
    · obtain ⟨a, rfl⟩ := UniversalCompletion.exists_rep s
      rw [mk_eq_refL a c₀, mk_eq_refR a c₀]
      dsimp only [refL, refR]
      rw [UniversalCompletion.le_mk_iff]
      rintro _ ⟨q, hq, p, hp, rfl⟩
      rw [pickL_inf hq hp, pickR_inf hq hp, inf_comm q p]
      dsimp only [c₀]
      rw [principalBandProj_def,
        ← (bandProj_eq_self_iff _).mpr (bandProj_mem (principalBand (p ⊓ q)) _ (a.val q))]
      exact bandProj_mono _ _ ((hf_lub p hp).1 ⟨a, hs, q, hq, rfl⟩)
    · obtain ⟨b, rfl⟩ := UniversalCompletion.exists_rep w
      rw [mk_eq_refL c₀ b, mk_eq_refR c₀ b]
      dsimp only [refL, refR]
      rw [UniversalCompletion.le_mk_iff]
      rintro _ ⟨p, hp, r, hr, rfl⟩
      rw [pickL_inf hp hr, pickR_inf hp hr]
      dsimp only [c₀]
      have hp_f := P.isFragment p hp; have hr_f := b.part.isFragment r hr
      have hpr_f := hp_f.inf_mem he hr_f
      obtain ⟨s₁, hs₁⟩ := hne
      have h0w : (0 : UniversalCompletion e he) ≤ UniversalCompletion.mk b :=
        (hnonneg s₁ hs₁).trans (hw hs₁)
      rw [UniversalCompletion.zero_eq_mk_on b.part, UniversalCompletion.le_mk_iff] at h0w
      have hub : ∀ y ∈ S_p p,
          principalBandProj (p ⊓ r) y ≤ principalBandProj (p ⊓ r) (b.val r) := by
        rintro _ ⟨a, ha, q, hq, rfl⟩
        have hq_f := a.part.isFragment q hq
        have hle_ab :
            (UniversalCompletion.mk a : UniversalCompletion e he) ≤ UniversalCompletion.mk b :=
          hw ha
        rw [mk_eq_refL a b, mk_eq_refR a b] at hle_ab
        dsimp only [refL, refR] at hle_ab
        rw [UniversalCompletion.le_mk_iff] at hle_ab
        have hqr_le := hle_ab (q ⊓ r) ⟨q, hq, r, hr, rfl⟩
        rw [pickL_inf hq hr, pickR_inf hq hr] at hqr_le
        rw [principalBandProj_principalBandProj he hpr_f (hp_f.inf_mem he hq_f),
          show (p ⊓ r) ⊓ (p ⊓ q) = p ⊓ (q ⊓ r) by ac_rfl,
          ← principalBandProj_principalBandProj he hp_f (hq_f.inf_mem he hr_f)]
        calc principalBandProj p (principalBandProj (q ⊓ r) (a.val q))
            ≤ principalBandProj p (principalBandProj (q ⊓ r) (b.val r)) := bandProj_mono _ _ hqr_le
          _ = principalBandProj (p ⊓ (q ⊓ r)) (b.val r) :=
              principalBandProj_principalBandProj he hp_f (hq_f.inf_mem he hr_f) (b.val r)
          _ = principalBandProj q (principalBandProj (p ⊓ r) (b.val r)) := by
              rw [show p ⊓ (q ⊓ r) = q ⊓ (p ⊓ r) by ac_rfl,
                ← principalBandProj_principalBandProj he hq_f hpr_f]
          _ ≤ principalBandProj (p ⊓ r) (b.val r) :=
              bandProj_le _ _ (bandProj_nonneg _ _ (h0w r hr))
      have hfp_le : f p ≤
          principalBandProj (p ⊓ r) (b.val r) + (f p - principalBandProj (p ⊓ r) (f p)) := by
        refine (hf_lub p hp).2 fun y hy ↦ ?_
        have hy_le : y ≤ f p := (hf_lub p hp).1 hy
        have hrem : y - principalBandProj (p ⊓ r) y ≤ f p - principalBandProj (p ⊓ r) (f p) := by
          have hdiff : principalBandProj (p ⊓ r) (f p - y) ≤ f p - y :=
            bandProj_le _ _ (sub_nonneg.mpr hy_le)
          rw [map_sub] at hdiff
          have h1 : principalBandProj (p ⊓ r) (f p) + y ≤ f p + principalBandProj (p ⊓ r) y := by
            have h2 : principalBandProj (p ⊓ r) (f p) ≤
                principalBandProj (p ⊓ r) y + (f p - y) := sub_le_iff_le_add'.mp hdiff
            have h3 := add_le_add_left h2 y
            calc principalBandProj (p ⊓ r) (f p) + y
                ≤ (principalBandProj (p ⊓ r) y + (f p - y)) + y := h3
              _ = f p + principalBandProj (p ⊓ r) y := by
                  rw [add_assoc, sub_add_cancel, add_comm]
          calc y - principalBandProj (p ⊓ r) y
              = (principalBandProj (p ⊓ r) (f p) + y) -
                  (principalBandProj (p ⊓ r) (f p) + principalBandProj (p ⊓ r) y) := by abel
            _ ≤ (f p + principalBandProj (p ⊓ r) y) -
                  (principalBandProj (p ⊓ r) (f p) + principalBandProj (p ⊓ r) y) :=
                sub_le_sub_right h1 _
            _ = f p - principalBandProj (p ⊓ r) (f p) := by abel
        calc y = principalBandProj (p ⊓ r) y + (y - principalBandProj (p ⊓ r) y) :=
              (add_sub_cancel _ _).symm
          _ ≤ principalBandProj (p ⊓ r) (b.val r) + (f p - principalBandProj (p ⊓ r) (f p)) :=
              add_le_add (hub y hy) hrem
      have h2 := add_le_add_right hfp_le (principalBandProj (p ⊓ r) (f p))
      have h3 :
          f p + principalBandProj (p ⊓ r) (f p) ≤ f p + principalBandProj (p ⊓ r) (b.val r) := by
        simpa [sub_add_cancel, add_comm, add_left_comm] using h2
      exact le_of_add_le_add_left h3

/-- The universal completion `UniversalCompletion e he` is laterally complete. -/
theorem isLaterallyComplete_universalCompletion :
    IsLaterallyComplete (UniversalCompletion e he) := by
  intro S hne hnonneg hdisj
  let _ : IsArchimedeanLatticeGroup E :=
    IsDedekindComplete.isArchimedeanLatticeGroup ‹IsDedekindComplete E›
  let rep (s : S) : PreUniversalElem e he :=
    Classical.choose (UniversalCompletion.exists_rep s.val)
  have hrep : ∀ s : S, (UniversalCompletion.mk (rep s) : UniversalCompletion e he) = s.val :=
    fun s ↦ Classical.choose_spec (UniversalCompletion.exists_rep s.val)
  have hval0 : ∀ (s : S) {p : E}, p ∈ (rep s).part.carrier → 0 ≤ (rep s).val p := by
    intro s p hp
    have h0s : (0 : UniversalCompletion e he) ≤ UniversalCompletion.mk (rep s) :=
      (hrep s).symm ▸ hnonneg s.val s.property
    rw [UniversalCompletion.zero_eq_mk_on (rep s).part, UniversalCompletion.le_mk_iff] at h0s
    exact h0s p hp
  let supp (s : S) (p : E) : E := compOf p ((rep s).val p)
  let C₀ : Set E := {q : E | ∃ (s : S) (p : E) (hp : p ∈ (rep s).part.carrier), q = supp s p}
  have hC₀_ne : C₀.Nonempty := by
    obtain ⟨s₀, hs₀⟩ := hne; obtain ⟨p₀, hp₀⟩ := (rep ⟨s₀, hs₀⟩).part.nonempty
    exact ⟨_, ⟨s₀, hs₀⟩, p₀, hp₀, rfl⟩
  have hC₀_frag : ∀ q ∈ C₀, IsFragment q e := by
    rintro _ ⟨s, p, hp, rfl⟩
    exact (isFragment_compOf p ((rep s).val p)).trans ((rep s).part.isFragment p hp)
  have hdisj_ne : ∀ (s₁ : S) {p₁ : E}, p₁ ∈ (rep s₁).part.carrier →
      ∀ (s₂ : S) {p₂ : E}, p₂ ∈ (rep s₂).part.carrier →
      (s₁ ≠ s₂ ∨ p₁ ≠ p₂) → Disjoint (supp s₁ p₁) (supp s₂ p₂) := by
    intro s₁ p₁ hp₁ s₂ p₂ hp₂ hne_sp
    rcases eq_or_ne s₁ s₂ with rfl | hs12
    · have hp12 : p₁ ≠ p₂ := hne_sp.resolve_left (not_not.mpr rfl)
      exact disjoint_of_le_of_nonneg
        (compOf_nonneg ((rep s₁).part.nonneg he hp₁) ((rep s₁).val p₁))
        (compOf_nonneg ((rep s₁).part.nonneg he hp₂) ((rep s₁).val p₂))
        (compOf_le ((rep s₁).part.nonneg he hp₁) _)
        (compOf_le ((rep s₁).part.nonneg he hp₂) _)
        ((rep s₁).part.pairwiseDisjoint hp₁ hp₂ hp12)
    · have hinf_s : (UniversalCompletion.mk (rep s₁) : UniversalCompletion e he) ⊓
          UniversalCompletion.mk (rep s₂) = 0 := by
        rw [hrep s₁, hrep s₂, ← abs_of_nonneg (hnonneg s₁.val s₁.property),
          ← abs_of_nonneg (hnonneg s₂.val s₂.property)]
        exact (disjoint_iff s₁.val s₂.val).mp (hdisj s₁.property s₂.property
            (Subtype.coe_ne_coe.mpr hs12))
      rw [mk_eq_refL (rep s₁) (rep s₂), mk_eq_refR (rep s₁) (rep s₂),
        UniversalCompletion.zero_eq_mk_on ((rep s₁).part.refine he (rep s₂).part)] at hinf_s
      dsimp only [refL, refR] at hinf_s
      rw [UniversalCompletion.inf_mk, UniversalCompletion.mk_eq_mk_iff] at hinf_s
      have hinf_p := hinf_s (p₁ ⊓ p₂) ⟨p₁, hp₁, p₂, hp₂, rfl⟩
      rw [pickL_inf hp₁ hp₂, pickR_inf hp₁ hp₂] at hinf_p
      set r := p₁ ⊓ p₂
      have hr_f := ((rep s₁).part.isFragment p₁ hp₁).inf_mem he ((rep s₂).part.isFragment p₂ hp₂)
      have hr0 := (hr_f.nonneg_of_nonneg he).1
      have hq₁0 := compOf_nonneg ((rep s₁).part.nonneg he hp₁) ((rep s₁).val p₁)
      have hq₂0 := compOf_nonneg ((rep s₂).part.nonneg he hp₂) ((rep s₂).val p₂)
      have hq₁₂_eq : supp s₁ p₁ ⊓ supp s₂ p₂ =
          (compOf r (principalBandProj r ((rep s₁).val p₁))) ⊓
            (compOf r (principalBandProj r ((rep s₂).val p₂))) := by
        rw [← principalBandProj_eq_self_of_mem_principalOrderIdeal hr0
            ((isOrderIdeal_principalOrderIdeal r).mem_of_nonneg_of_le (le_inf hq₁0 hq₂0)
              (le_inf (inf_le_of_left_le (compOf_le ((rep s₁).part.nonneg he hp₁) _))
                (inf_le_of_right_le (compOf_le ((rep s₂).part.nonneg he hp₂) _)))
              (mem_principalOrderIdeal_self r)),
          (isLatticeHom_principalBandProj r).map_inf,
            principalBandProj_compOf_eq_compOf ((rep s₁).part.nonneg he hp₁)
              (isFragment_inf_left he ((rep s₁).part.isFragment p₁ hp₁)
                ((rep s₂).part.isFragment p₂ hp₂)) (hval0 s₁ hp₁),
            principalBandProj_compOf_eq_compOf ((rep s₂).part.nonneg he hp₂)
              (isFragment_inf_right he ((rep s₁).part.isFragment p₁ hp₁)
                ((rep s₂).part.isFragment p₂ hp₂)) (hval0 s₂ hp₂)]
      refine (disjoint_iff_of_nonneg hq₁0 hq₂0).mpr (hq₁₂_eq.trans ?_)
      have hd_proj : Disjoint (principalBandProj r ((rep s₁).val p₁))
          (principalBandProj r ((rep s₂).val p₂)) :=
        (disjoint_iff_of_nonneg (bandProj_nonneg _ _ (hval0 s₁ hp₁))
          (bandProj_nonneg _ _ (hval0 s₂ hp₂))).mpr hinf_p
      have hd1 : Disjoint (compOf r (principalBandProj r ((rep s₁).val p₁)))
          (principalBandProj r ((rep s₂).val p₂)) :=
        disjoint_of_mem_principalBand (bandProj_mem _ _ r) hd_proj
      exact (disjoint_iff_of_nonneg (compOf_nonneg hr0 _) (compOf_nonneg hr0 _)).mp
        (disjoint_of_mem_principalBand (bandProj_mem _ _ r) hd1.symm).symm
  have hC₀_disj : C₀.Pairwise Disjoint := by
    rintro _ ⟨s₁, p₁, hp₁, rfl⟩ _ ⟨s₂, p₂, hp₂, rfl⟩ hne_q
    refine hdisj_ne s₁ hp₁ s₂ hp₂ ?_
    by_contra! hsame
    rcases hsame with ⟨rfl, rfl⟩
    exact hne_q rfl
  let r₀ := latticeSup C₀
  have hr₀_lub : IsLUB C₀ r₀ := isLUB_latticeSup (IsDedekindComplete.exists_isLUB hC₀_ne
    ⟨e, fun q hq ↦ ((hC₀_frag q hq).nonneg_of_nonneg he).2⟩)
  have hr₀_frag : IsFragment r₀ e := by
    obtain ⟨q₀, hq₀⟩ := hC₀_ne
    have hr₀0 : 0 ≤ r₀ := ((hC₀_frag q₀ hq₀).nonneg_of_nonneg he).1.trans (hr₀_lub.1 hq₀)
    have hr₀e : r₀ ≤ e := hr₀_lub.2 fun q hq ↦ ((hC₀_frag q hq).nonneg_of_nonneg he).2
    refine (disjoint_iff_of_nonneg hr₀0 (sub_nonneg.mpr hr₀e)).mpr ?_
    refine le_antisymm ((isLUB_image_inf_right hr₀_lub (e - r₀)).2 ?_)
      (le_inf hr₀0 (sub_nonneg.mpr hr₀e))
    rintro _ ⟨q, hq, rfl⟩
    exact le_of_eq ((disjoint_iff_of_nonneg ((hC₀_frag q hq).nonneg_of_nonneg he).1
      (sub_nonneg.mpr hr₀e)).mp (disjoint_of_le_of_nonneg
        ((hC₀_frag q hq).nonneg_of_nonneg he).1 (sub_nonneg.mpr hr₀e) le_rfl
        (sub_le_sub_left (hr₀_lub.1 hq) e) (hC₀_frag q hq)))
  have hd_compl : ∀ q ∈ C₀, Disjoint (e - r₀) q := fun q hq ↦
    (disjoint_of_le_of_nonneg ((hC₀_frag q hq).nonneg_of_nonneg he).1 (sub_nonneg.mpr
      (hr₀_frag.nonneg_of_nonneg he).2) le_rfl (sub_le_sub_left (hr₀_lub.1 hq) e)
      (hC₀_frag q hq)).symm
  let P : OrthPartition e :=
    { carrier := insert (e - r₀) C₀
      nonempty := ⟨e - r₀, Set.mem_insert _ _⟩
      isFragment := by
        rintro q (rfl | hq)
        · change Disjoint (e - r₀) (e - (e - r₀))
          rw [sub_sub_cancel]; exact hr₀_frag.symm
        · exact hC₀_frag q hq
      pairwiseDisjoint := by
        rintro q₁ (rfl | hq₁) q₂ (rfl | hq₂) hne_q
        · exact absurd rfl hne_q
        · exact hd_compl q₂ hq₂
        · exact (hd_compl q₁ hq₁).symm
        · exact hC₀_disj hq₁ hq₂ hne_q
      isLUB_carrier := ⟨by
          rintro q (rfl | hq)
          exacts [sub_le_self e (hr₀_frag.nonneg_of_nonneg he).1,
            ((hC₀_frag q hq).nonneg_of_nonneg he).2],
        fun w hw ↦ by
          calc e = (e - r₀) + r₀ := (sub_add_cancel e r₀).symm
            _ = (e - r₀) ⊔ r₀ :=
                add_eq_sup_of_disjoint_of_nonneg (sub_nonneg.mpr (hr₀_frag.nonneg_of_nonneg he).2)
                  (hr₀_frag.nonneg_of_nonneg he).1 hr₀_frag.symm
            _ ≤ w := sup_le (hw (Set.mem_insert _ _))
                (hr₀_lub.2 fun q hq ↦ hw (Set.mem_insert_of_mem _ hq))⟩ }
  let f (q : E) : E := by
    classical
    exact if h : ∃ (s : S) (p : E) (hp : p ∈ (rep s).part.carrier), q = supp s p then
      principalBandProj q ((rep h.choose).val h.choose_spec.choose)
    else 0
  have hf_mem : ∀ q ∈ P.carrier, f q ∈ principalOrderIdeal q := fun q _ ↦ by
    dsimp only [f]; split_ifs with h
    · exact Eq.subst
        (motive := fun x ↦
          principalBandProj x ((rep h.choose).val h.choose_spec.choose) ∈ principalOrderIdeal x)
        h.choose_spec.choose_spec.2.symm
        (principalBandProj_mem_principalOrderIdeal
          (isFragment_compOf _ _) ((rep h.choose).mem _ h.choose_spec.choose_spec.1))
    · exact (principalOrderIdeal q).zero_mem
  have hf_supp : ∀ (s : S) (p : E) (hp : p ∈ (rep s).part.carrier),
      f (supp s p) = (rep s).val p := fun s p hp ↦ by
    have hex : ∃ (s' : S) (p' : E) (hp' : p' ∈ (rep s').part.carrier), supp s p = supp s' p' :=
      ⟨s, p, hp, rfl⟩
    dsimp only [f]
    split_ifs
    set s' := hex.choose; set p' := hex.choose_spec.choose
    have hp' := hex.choose_spec.choose_spec.1
    have heq_supp : supp s p = supp s' p' := hex.choose_spec.choose_spec.2
    change principalBandProj (supp s p) ((rep s').val p') = (rep s).val p
    rw [heq_supp, principalBandProj_compOf_of_mem_principalOrderIdeal ((rep s').part.nonneg he hp')
      (hval0 s' hp') ((rep s').mem p' hp')]
    by_cases hsp : supp s p = 0
    · have h1 : (rep s).val p = 0 := by
        rw [← principalBandProj_compOf_of_mem_principalOrderIdeal ((rep s).part.nonneg he hp)
            (hval0 s hp) ((rep s).mem p hp)]
        change principalBandProj (supp s p) _ = 0; rw [hsp, principalBandProj_zero_left]
      have hsupp_p' : supp s' p' = 0 := heq_supp.symm.trans hsp
      have h2 : (rep s').val p' = 0 := by
        rw [← principalBandProj_compOf_of_mem_principalOrderIdeal ((rep s').part.nonneg he hp')
            (hval0 s' hp') ((rep s').mem p' hp')]
        change principalBandProj (supp s' p') _ = 0; rw [hsupp_p', principalBandProj_zero_left]
      rw [h1, h2]
    · have hsame : s = s' ∧ p = p' := by
        classical
        by_contra! hne_sp
        have hne_or : s ≠ s' ∨ p ≠ p' :=
          if hs : s = s' then Or.inr (hne_sp hs) else Or.inl hs
        have hd' : Disjoint (supp s p) (supp s' p') := hdisj_ne s hp s' hp' hne_or
        have htmp : supp s' p' = supp s p := heq_supp.symm
        have hd_self : Disjoint (supp s p) (supp s p) := htmp ▸ hd'
        have hsp0 : supp s p = 0 := by
          change compOf p ((rep s).val p) = 0
          rw [← abs_of_nonneg (compOf_nonneg ((rep s).part.nonneg he hp) _)]
          simpa [disjoint_iff] using hd_self
        exact hsp hsp0
      obtain ⟨hs_eq, hp_eq⟩ := hsame
      change (rep s').val p' = (rep s).val p
      rw [hs_eq, hp_eq]
  let c₀ : PreUniversalElem e he := ⟨P, f, hf_mem⟩
  refine ⟨UniversalCompletion.mk c₀, ⟨fun s hs ↦ ?_, fun w hw ↦ ?_⟩⟩
  · have hsr :
        (UniversalCompletion.mk (rep ⟨s, hs⟩) : UniversalCompletion e he) = s := hrep ⟨s, hs⟩
    rw [← hsr, mk_eq_refL (rep ⟨s, hs⟩) c₀, mk_eq_refR (rep ⟨s, hs⟩) c₀]
    dsimp only [refL, refR]
    rw [UniversalCompletion.le_mk_iff]
    rintro _ ⟨p, hp, q, hq, rfl⟩
    rw [pickL_inf hp hq, pickR_inf hp hq]
    dsimp only [c₀]
    by_cases hqp : q = supp ⟨s, hs⟩ p
    · subst hqp
      rw [hf_supp ⟨s, hs⟩ p hp,
        inf_of_le_right (compOf_le ((rep ⟨s, hs⟩).part.nonneg he hp) _),
        principalBandProj_compOf_of_mem_principalOrderIdeal ((rep ⟨s, hs⟩).part.nonneg he hp)
          (hval0 ⟨s, hs⟩ hp) ((rep ⟨s, hs⟩).mem p hp)]
    · have hd_qp : Disjoint q (supp ⟨s, hs⟩ p) :=
        P.pairwiseDisjoint hq (Set.mem_insert_of_mem _ ⟨⟨s, hs⟩, p, hp, rfl⟩) hqp
      have hband : (rep ⟨s, hs⟩).val p ∈ principalBand (supp ⟨s, hs⟩ p) := by
        rw [← principalBandProj_compOf_of_mem_principalOrderIdeal ((rep ⟨s, hs⟩).part.nonneg he hp)
          (hval0 ⟨s, hs⟩ hp) ((rep ⟨s, hs⟩).mem p hp)]
        exact bandProj_mem _ _ _
      have hd_val : Disjoint q ((rep ⟨s, hs⟩).val p) :=
        (disjoint_of_mem_principalBand hband hd_qp.symm).symm
      have hzero : principalBandProj (p ⊓ q) ((rep ⟨s, hs⟩).val p) = 0 := by
        rw [← principalBandProj_eq_self_of_mem_principalOrderIdeal ((rep ⟨s, hs⟩).part.nonneg he hp)
            ((rep ⟨s, hs⟩).mem p hp),
          principalBandProj_principalBandProj he
            (((rep ⟨s, hs⟩).part.isFragment p hp).inf_mem he (P.isFragment q hq))
            ((rep ⟨s, hs⟩).part.isFragment p hp)]
        refine (bandProj_eq_zero_iff _).mpr fun v hv ↦ ?_
        exact (disjoint_of_mem_principalBand hv
          (disjoint_of_le_of_nonneg (le_inf (le_inf ((rep ⟨s, hs⟩).part.nonneg he hp)
            (P.nonneg he hq)) ((rep ⟨s, hs⟩).part.nonneg he hp)) (hval0 ⟨s, hs⟩ hp)
            (inf_le_of_left_le inf_le_right) le_rfl hd_val)).symm
      rw [hzero]; refine bandProj_nonneg _ _ ?_
      dsimp only [f]; split_ifs with h
      · exact bandProj_nonneg _ _ (hval0 _ h.choose_spec.choose_spec.1)
      · exact le_rfl
  · obtain ⟨b, rfl⟩ := UniversalCompletion.exists_rep w
    rw [mk_eq_refL c₀ b, mk_eq_refR c₀ b]
    dsimp only [refL, refR]
    rw [UniversalCompletion.le_mk_iff]
    rintro _ ⟨q, hq, r, hr, rfl⟩
    rw [pickL_inf hq hr, pickR_inf hq hr]
    obtain ⟨s₀, hs₀⟩ := hne
    have hb0 : 0 ≤ b.val r := by
      have h0w : (0 : UniversalCompletion e he) ≤ UniversalCompletion.mk b :=
        (hnonneg s₀ hs₀).trans (hw hs₀)
      rw [UniversalCompletion.zero_eq_mk_on b.part, UniversalCompletion.le_mk_iff] at h0w
      exact h0w r hr
    dsimp only [c₀]
    rcases hq with rfl | ⟨s, p, hp, rfl⟩
    · have hf0 : f (e - r₀) = 0 := by
        dsimp only [f]
        split_ifs with hnot
        · set s := hnot.choose; set p := hnot.choose_spec.choose
          have hp := hnot.choose_spec.choose_spec.1
          have heq : e - r₀ = supp s p := hnot.choose_spec.choose_spec.2
          have hd := hd_compl (supp s p) ⟨s, p, hp, rfl⟩; rw [← heq] at hd
          have h0 : e - r₀ = 0 := by
            rw [← abs_of_nonneg (sub_nonneg.mpr (hr₀_frag.nonneg_of_nonneg he).2)]
            simpa [disjoint_iff] using hd
          have hsp0 : supp s p = 0 := heq.symm.trans h0
          have hval_zero : (rep s).val p = 0 := by
            rw [← principalBandProj_compOf_of_mem_principalOrderIdeal ((rep s).part.nonneg he hp)
              (hval0 s hp) ((rep s).mem p hp)]
            change principalBandProj (supp s p) _ = 0; rw [hsp0, principalBandProj_zero_left]
          change principalBandProj (e - r₀) ((rep s).val p) = 0
          rw [h0, hval_zero, principalBandProj_zero_left]
        · rfl
      rw [hf0, map_zero]; exact bandProj_nonneg _ _ hb0
    · rw [hf_supp s p hp]
      have hsw : (UniversalCompletion.mk (rep s) : UniversalCompletion e he) ≤
          UniversalCompletion.mk b := (hrep s).symm ▸ hw s.property
      rw [mk_eq_refL (rep s) b, mk_eq_refR (rep s) b] at hsw
      dsimp only [refL, refR] at hsw
      rw [UniversalCompletion.le_mk_iff] at hsw
      have hpr := hsw (p ⊓ r) ⟨p, hp, r, hr, rfl⟩
      rw [pickL_inf hp hr, pickR_inf hp hr] at hpr
      have hq_le_p : supp s p ⊓ r ≤ p ⊓ r :=
        inf_le_inf_right r (compOf_le ((rep s).part.nonneg he hp) _)
      have hq_f :=
        ((isFragment_compOf p ((rep s).val p)).trans ((rep s).part.isFragment p hp)).inf_mem
          he (b.part.isFragment r hr)
      have hp_f := ((rep s).part.isFragment p hp).inf_mem he (b.part.isFragment r hr)
      calc principalBandProj (supp s p ⊓ r) ((rep s).val p)
          = principalBandProj (supp s p ⊓ r) (principalBandProj (p ⊓ r) ((rep s).val p)) := by
            rw [principalBandProj_principalBandProj he hq_f hp_f, inf_of_le_left hq_le_p]
        _ ≤ principalBandProj (supp s p ⊓ r) (principalBandProj (p ⊓ r) (b.val r)) :=
            bandProj_mono _ _ hpr
        _ = principalBandProj (supp s p ⊓ r) (b.val r) := by
            rw [principalBandProj_principalBandProj he hq_f hp_f, inf_of_le_left hq_le_p]

end UniversalCompletenessInstances

end VectorLattice
