module

public import PaperLib.Combinatorics.StructuralDecomposition.PolyhedralChord

/-!
# Medial Lenses and the Empty Boundary Triangle Theorem

Establishes the first two medial-graph pillars for the sufficiency direction of Steinitz's
Polyhedral Realization Theorem:

1. **Initial Medial Lens Existence** (`exists_isLens`): every `PolyhedralMap` possesses at least
   one medial lens obtained from a first-return straight geodesic loop.
2. **Empty Boundary Triangle Theorem** (`exists_empty_boundary_triangle`): every area-minimal
   medial lens `R` contains a triangular medial face `T ∈ R` (`medialFaceSize M T = 3`) having
   both an interior neighbor in `R` and an exterior neighbor outside `R`.
-/

@[expose] public section

namespace SimpleGraph

section PolyhedralLens

open Equiv Equiv.Perm TauCeti

variable {D : Type} [Fintype D]

/-! ### 1. Local Medial & Cyclic-Arc Helpers -/

private theorem medialStep_eq (M : PolyhedralMap D) (p : D × Bool) :
    medialStep M p = (medialRot M ^ 2) (medialInv M p) := rfl

private theorem medialFaceRot_eq (M : PolyhedralMap D) (p : D × Bool) :
    medialFaceRot M p = medialInv M (medialRot M p) := rfl

private theorem regionCurvature_eq (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face)) :
    regionCurvature M R = ∑ f ∈ R, ((4 : ℤ) - (medialFaceSize M f : ℤ)) := rfl

private theorem medialRot_pow_four_apply (M : PolyhedralMap D) (p : D × Bool) :
    (medialRot M ^ 4) p = p := by
  rw [medialRot_pow_four, Perm.one_apply]

private theorem medialRot_sq_sq_apply (M : PolyhedralMap D) (p : D × Bool) :
    (medialRot M ^ 2) ((medialRot M ^ 2) p) = p := by
  rw [← Perm.mul_apply, ← pow_add, show (2 : ℕ) + 2 = 4 from rfl, medialRot_pow_four_apply]

private theorem medialRot_apply_cube (M : PolyhedralMap D) (p : D × Bool) :
    medialRot M ((medialRot M ^ 3) p) = p := by
  rw [← Perm.mul_apply, ← pow_succ', medialRot_pow_four_apply]

private theorem medialRot_apply_sq (M : PolyhedralMap D) (p : D × Bool) :
    medialRot M ((medialRot M ^ 2) p) = (medialRot M ^ 3) p := by
  rw [← Perm.mul_apply, ← pow_succ']

private theorem medialRot_sq_apply (M : PolyhedralMap D) (p : D × Bool) :
    (medialRot M ^ 2) (medialRot M p) = (medialRot M ^ 3) p := by
  rw [← Perm.mul_apply, ← pow_succ]

private theorem medialStep_inv_pow (M : PolyhedralMap D) (p : D × Bool) :
    ∀ t k : ℕ, t ≤ k →
      (medialStep M ^ t) (medialInv M ((medialStep M ^ k) p)) =
        medialInv M ((medialStep M ^ (k - t)) p) := by
  intro t
  induction t with
  | zero => intro k _; simp
  | succ t ih =>
    intro k htk
    have h1 : k - t = (k - (t + 1)) + 1 := by omega
    rw [pow_succ', Perm.mul_apply, ih k (by omega), h1, pow_succ', Perm.mul_apply,
      medialStep_eq, medialStep_eq, medialInv_apply_self, medialRot_sq_sq_apply]

private theorem isMedInterior_mono (M : PolyhedralMap D)
    {U V : Finset (M.Vert ⊕ M.Face)} (hUV : U ⊆ V) {v : dartVert (medialRot M)}
    (hv : IsMedInterior M U v) : IsMedInterior M V v :=
  fun p hp ↦ hUV (hv p hp)

private theorem not_isMedInterior_of_bd (M : PolyhedralMap D)
    {U : Finset (M.Vert ⊕ M.Face)} {p : D × Bool}
    (hnot : medialFaceOf M (medialInv M p) ∉ U) :
    ¬ IsMedInterior M U (dartVertMk (medialRot M) p) := by
  intro hint
  have h3 : medialFaceOf M ((medialRot M ^ 3) p) ∈ U :=
    hint _ (dartVertMk_pow (medialRot M) 3 p)
  rw [medialFaceOf_medialInv, ← medialRot_pow_three] at hnot
  exact hnot h3

private theorem isMedStraight_of_not_corner (M : PolyhedralMap D)
    {U : Finset (M.Vert ⊕ M.Face)} (hU : IsConvexDisk M U)
    {L : ℕ} {γ : Fin L → D × Bool} (hγ : IsMedialSimpleCycle M γ)
    (hγ_sides : ∀ i : Fin L,
      medialFaceOf M (γ i) ∈ U ∧ medialFaceOf M (medialInv M (γ i)) ∉ U)
    (hγ_out : ∀ p : D × Bool, (∀ i : Fin L, p ≠ γ i ∧ p ≠ medialInv M (γ i)) →
      (medialFaceOf M p ∈ U ↔ medialFaceOf M (medialInv M p) ∈ U))
    {i : Fin L} (hnc : ¬ IsMedCorner M U (dartVertMk (medialRot M) (γ i))) :
    IsMedStraight M U (dartVertMk (medialRot M) (γ i)) := by
  have hprops := boundary_cycle_props_of_isConvexDisk M hU hγ hγ_sides hγ_out
  obtain ⟨R', _, _, hR'_sides, hR'_out, _, hR'_turns, _, _, _, _, _, _, _⟩ :=
    simple_cycle_separates_medial M hγ
  have hUR' : U = R' :=
    eq_of_same_boundary_cycle M (by have := hγ.1; omega) hγ_sides hγ_out hR'_sides hR'_out
  set q := medialInv M (γ (cyclePrev i))
  have hsc : (medialRot M).SameCycle q (γ i) :=
    dartVertMk_eq_iff.mp (by rw [hγ.2.2 (cyclePrev i), cycleNext_cyclePrev])
  have hno_ref : ∀ v, ¬ IsMedReflex M U v := (reflexCount_eq_zero_iff M U).mp hU.2.2.1.1
  rcases (medialRot_orbit_eq M q (γ i)).mp hsc with h0 | h1 | h2 | h3
  · exact absurd h0 (hγ.ne_inv i (cyclePrev i))
  · exact absurd (hUR' ▸ (hR'_turns i).2.2 h1) (hno_ref _)
  · exact (hprops.2.1 i).2.mpr h2
  · exact absurd ((hprops.2.1 i).1.mpr h3) hnc

private theorem arcDist_lt_iff_between {L : ℕ} {a b c : Fin L}
    (hb : 0 < arcDist a b) (hcb : arcDist a b < arcDist a c) :
    0 < arcDist b c ∧ arcDist b c < arcDist b a := by
  have hba : arcDist a b + arcDist b a = L :=
    arcDist_add_symm (fun h ↦ by rw [h, arcDist_self] at hb; omega)
  have htri : arcDist a b + arcDist b c = arcDist a c := arcDist_tri hcb
  have hlt := arcDist_lt a c
  omega

private theorem arcDist_between_rev {L : ℕ} {a b c : Fin L}
    (h1 : 0 < arcDist b c) (h2 : arcDist b c < arcDist b a) :
    arcDist a b < arcDist a c := by
  have hab : a ≠ b := fun h ↦ by rw [h, arcDist_self] at h2; omega
  have hsum : arcDist a b + arcDist b a = L := arcDist_add_symm hab
  have hEq : arcIdx a (arcDist a b + arcDist b c) = c := by
    rw [← arcIdx_add, arcIdx_arcDist, arcIdx_arcDist]
  have hdist : arcDist a c = arcDist a b + arcDist b c := by
    have h := arcDist_arcIdx a (show arcDist a b + arcDist b c < L by omega)
    rwa [hEq] at h
  omega

private theorem arcDist_between_fwd {L : ℕ} {a b c : Fin L}
    (h1 : 0 < arcDist a c) (h2 : arcDist a c < arcDist a b) :
    0 < arcDist c b ∧ arcDist c b < arcDist a b := by
  have htri := arcDist_tri h2
  omega

private theorem arcIdx_fin_add {L : ℕ} (a : Fin L) (k : ℕ) (hk : a.val + k < L) :
    arcIdx a k = ⟨a.val + k, hk⟩ := by
  have h0 : arcIdx ⟨0, by omega⟩ (a.val + k) = ⟨a.val + k, hk⟩ := by
    apply Fin.ext
    have h1 : arcIdx (⟨0, by omega⟩ : Fin L) (a.val + k) =
        ⟨(0 + (a.val + k)) % L, Nat.mod_lt _ (by omega)⟩ := rfl
    rw [h1]; dsimp only; rw [zero_add, Nat.mod_eq_of_lt hk]
  have ha0 : arcIdx ⟨0, by omega⟩ a.val = a := by
    apply Fin.ext
    have h1 : arcIdx (⟨0, by omega⟩ : Fin L) a.val =
        ⟨(0 + a.val) % L, Nat.mod_lt _ (by omega)⟩ := rfl
    rw [h1]; dsimp only; rw [zero_add, Nat.mod_eq_of_lt a.isLt]
  conv_lhs => rw [← ha0]
  rw [arcIdx_add, h0]

private theorem arcDist_fin_le {L : ℕ} {a b : Fin L} (hle : a.val ≤ b.val) :
    arcDist a b = b.val - a.val := by
  have hlt : b.val - a.val < L := by have := b.isLt; omega
  have heq : arcIdx a (b.val - a.val) = b := by
    rw [arcIdx_fin_add a (b.val - a.val) (by have := b.isLt; omega)]
    exact Fin.ext (by dsimp only; omega)
  have h := arcDist_arcIdx a hlt
  rwa [heq] at h

private theorem arcDist_fin_gt {L : ℕ} {a b : Fin L} (hgt : b.val < a.val) :
    arcDist a b = L - a.val + b.val := by
  have hba : arcDist b a = a.val - b.val := arcDist_fin_le (le_of_lt hgt)
  have hsum : arcDist a b + arcDist b a = L :=
    arcDist_add_symm (fun h ↦ by rw [h] at hgt; exact lt_irrefl _ hgt)
  omega

/-! ### 2. Initial Medial Lens Existence -/

/-- Every combinatorial $3$-polyhedral map admits at least one medial lens. -/
theorem exists_isLens (M : PolyhedralMap D) :
    ∃ R : Finset (M.Vert ⊕ M.Face), IsLens M R := by
  classical
  have hneV : Nonempty M.Vert := by
    have h4 := M.four_le_natCard_vert
    exact Nat.card_pos_iff.mp (by omega) |>.1
  obtain ⟨v₀⟩ := hneV
  obtain ⟨d₀, _⟩ := Quotient.exists_rep v₀
  set p₀ : D × Bool := (d₀, false)
  let seq (t : ℕ) : D × Bool := (medialStep M ^ t) p₀
  have hseq_succ : ∀ t : ℕ, seq (t + 1) = medialStep M (seq t) := fun t ↦ by
    dsimp only [seq]; rw [pow_succ', Perm.mul_apply]
  have hseq_v : ∀ t : ℕ,
      dartVertMk (medialRot M) (medialInv M (seq t)) =
        dartVertMk (medialRot M) (seq (t + 1)) := fun t ↦ by
    rw [hseq_succ, medialStep_eq]; exact (dartVertMk_pow (medialRot M) 2 _).symm
  have hex : ∃ t : ℕ, 0 < t ∧ ∃ s : ℕ, s < t ∧
      dartVertMk (medialRot M) (seq s) = dartVertMk (medialRot M) (seq t) := by
    refine ⟨orderOf (medialStep M), orderOf_pos _, 0, orderOf_pos _, ?_⟩
    dsimp only [seq]; rw [pow_zero, pow_orderOf_eq_one]
  obtain ⟨hT_pos, s, hslt, hsEq⟩ := Nat.find_spec hex
  set T : ℕ := Nat.find hex
  have hT_min : ∀ a b : ℕ, a < b → b < T →
      dartVertMk (medialRot M) (seq a) ≠ dartVertMk (medialRot M) (seq b) :=
    fun a b hab hbT hEq ↦ Nat.find_min hex hbT ⟨by omega, a, hab, hEq⟩
  set L : ℕ := T - s
  have hLpos : 0 < L := by omega
  let γ : Fin L → D × Bool := fun i ↦ seq (s + i.val)
  have hγ_inj : Function.Injective (fun i : Fin L ↦ dartVertMk (medialRot M) (γ i)) := by
    intro i j hEq
    dsimp only [γ] at hEq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hT_min (s + i.val) (s + j.val) (by omega) (by omega) hEq
    · exact hT_min (s + j.val) (s + i.val) (by omega) (by omega) hEq.symm
  have hγ_step_lt : ∀ i : Fin L, i.val + 1 < L → γ (cycleNext i) = medialStep M (γ i) :=
    fun i hi ↦ by
      have hn : (cycleNext i).val = i.val + 1 := by rw [cycleNext_val]; exact Nat.mod_eq_of_lt hi
      dsimp only [γ]; rw [hn, ← add_assoc, hseq_succ]
  have hγ_step : ∀ i : Fin L,
      dartVertMk (medialRot M) (medialInv M (γ i)) =
        dartVertMk (medialRot M) (γ (cycleNext i)) := fun i ↦ by
    by_cases hi : i.val + 1 < L
    · rw [hγ_step_lt i hi, medialStep_eq]; exact (dartVertMk_pow (medialRot M) 2 _).symm
    · have hlast : i.val + 1 = L := by omega
      have hn0 : (cycleNext i).val = 0 := by rw [cycleNext_val, hlast, Nat.mod_self]
      have hEq : s + i.val + 1 = T := by omega
      dsimp only [γ]; rw [hseq_v (s + i.val), hEq, ← hsEq, hn0, add_zero]
  have hL3 : 3 ≤ L := three_le_of_straight_loop M hLpos hγ_step hγ_step_lt
  have hγ_cyc : IsMedialSimpleCycle M γ := ⟨hL3, hγ_inj, hγ_step⟩
  obtain ⟨S, hS_ne, hS_prop, hS_sides, hS_out, hS_vout, hS_turns, hS_pinch, _, hS_bd, hS_χ,
    _, _, hC_χ⟩ := simple_cycle_separates_medial M hγ_cyc
  have hstr : ∀ i : Fin L, i.val ≠ 0 →
      γ i = (medialRot M ^ 2) (medialInv M (γ (cyclePrev i))) :=
    fun _ hi0 ↦ straight_of_step_lt M hγ_step_lt hi0
  set i₀ : Fin L := ⟨0, hLpos⟩
  set q₀ := medialInv M (γ (cyclePrev i₀))
  have hsc : (medialRot M).SameCycle q₀ (γ i₀) :=
    dartVertMk_eq_iff.mp (by rw [hγ_cyc.2.2 (cyclePrev i₀), cycleNext_cyclePrev])
  have hne0 : γ i₀ ≠ q₀ := hγ_cyc.ne_inv i₀ (cyclePrev i₀)
  have hnot_cr_out : ∀ v : dartVert (medialRot M),
      (∀ i : Fin L, dartVertMk (medialRot M) (γ i) ≠ v) →
      ¬ IsMedCorner M S v ∧ ¬ IsMedReflex M S v := fun v hv ↦ by
    obtain ⟨p, rfl⟩ := dartVert_exists_rep (medialRot M) v
    have hch := medVert_char_pred M S p
    rcases hS_vout _ hv with hint | hext
    · have h4 := (isMedInterior_iff_four M S p).mp hint
      rw [hch.1, hch.2.2.2]; constructor <;> tauto
    · have h4 := (isMedExterior_iff_four M S p).mp hext
      rw [hch.1, hch.2.2.2]; constructor <;> tauto
  have hnot_cr_pos : ∀ i : Fin L, i ≠ i₀ →
      ¬ IsMedCorner M S (dartVertMk (medialRot M) (γ i)) ∧
      ¬ IsMedReflex M S (dartVertMk (medialRot M) (γ i)) := fun i hne ↦ by
    obtain ⟨p, hp, h0, h1, h2, h3⟩ := (hS_turns i).2.1 (hstr i (Fin.val_ne_of_ne hne))
    have hch := medVert_char_pred M S p
    rw [← hp, hch.1, hch.2.2.2]; constructor <;> tauto
  rcases (medialRot_orbit_eq M q₀ (γ i₀)).mp hsc with h0 | h1 | h2 | h3
  · exact absurd h0 hne0
  · -- Right turn at `0`: `medCompl M S` has `reflex = 0`, `pinch = 0`, `corner ≤ 1`, `χ = 1`.
    have hS_c0 : cornerCount M S = 0 := by
      rw [cornerCount_eq_zero_iff]
      intro v
      by_cases hex : ∃ i : Fin L, dartVertMk (medialRot M) (γ i) = v
      · obtain ⟨i, rfl⟩ := hex
        by_cases hi : i = i₀
        · rw [hi]
          obtain ⟨p, hp, h0, h1, h2, h3⟩ := (hS_turns i₀).2.2 h1
          rw [← hp, (medVert_char_pred M S p).1]; tauto
        · exact (hnot_cr_pos i hi).1
      · push Not at hex; exact (hnot_cr_out v hex).1
    have hS_r1 : reflexCount M S ≤ 1 := by
      rw [reflexCount_def]
      have hsub : ({v : dartVert (medialRot M) | IsMedReflex M S v} : Set _) ⊆
          {dartVertMk (medialRot M) (γ i₀)} := by
        intro v hv
        change IsMedReflex M S v at hv
        by_contra hne
        by_cases hex : ∃ i : Fin L, dartVertMk (medialRot M) (γ i) = v
        · obtain ⟨i, rfl⟩ := hex
          exact (hnot_cr_pos i (fun h ↦ hne (congrArg _ (congrArg γ h)))).2 hv
        · push Not at hex; exact (hnot_cr_out v hex).2 hv
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by rw [Set.ncard_singleton])
    set C := medCompl M S
    have hC_ne : C.Nonempty := by
      by_contra hE
      rw [Finset.not_nonempty_iff_eq_empty] at hE
      apply hS_prop; ext x
      simp only [mem_medAllFaces, iff_true]
      by_contra hx
      have : x ∈ C := (mem_medCompl M S x).mpr hx
      rw [hE] at this; exact Finset.notMem_empty x this
    have hC_prop : C ≠ medAllFaces M := by
      obtain ⟨x, hx⟩ := hS_ne
      intro hEq
      have : x ∈ C := hEq ▸ mem_medAllFaces M x
      exact (mem_medCompl M S x).mp this hx
    have hC_loc : IsLocallyConvex M C := ⟨by simp [C, hS_c0], by simp [C, hS_pinch]⟩
    have hC_corn : cornerCount M C ≤ 2 := by simp only [C, cornerCount_compl]; omega
    have hgb := discrete_gauss_bonnet M C
    rw [hC_χ, hC_loc.1, hC_loc.2] at hgb
    exact ⟨C, hC_ne, hC_prop, hC_loc, hC_corn, by omega⟩
  · -- Straight or left turn at `0`: `S` is a convex disk with at most `1` corner.
    have hS_r0 : reflexCount M S = 0 := by
      rw [reflexCount_eq_zero_iff]
      intro v
      by_cases hex : ∃ i : Fin L, dartVertMk (medialRot M) (γ i) = v
      · obtain ⟨i, rfl⟩ := hex
        by_cases hi : i = i₀
        · rw [hi]
          obtain ⟨p, hp, h0, h1, h2, h3⟩ := (hS_turns i₀).2.1 h2
          rw [← hp, (medVert_char_pred M S p).2.2.2]; tauto
        · exact (hnot_cr_pos i hi).2
      · push Not at hex; exact (hnot_cr_out v hex).2
    have hS_c0 : cornerCount M S = 0 := by
      rw [cornerCount_eq_zero_iff]
      intro v
      by_cases hex : ∃ i : Fin L, dartVertMk (medialRot M) (γ i) = v
      · obtain ⟨i, rfl⟩ := hex
        by_cases hi : i = i₀
        · rw [hi]
          obtain ⟨p, hp, h0, h1, h2, h3⟩ := (hS_turns i₀).2.1 h2
          rw [← hp, (medVert_char_pred M S p).1]; tauto
        · exact (hnot_cr_pos i hi).1
      · push Not at hex; exact (hnot_cr_out v hex).1
    have hgb := discrete_gauss_bonnet M S
    rw [hS_χ, hS_r0, hS_pinch, hS_c0] at hgb
    exact ⟨S, hS_ne, hS_prop, ⟨hS_r0, hS_pinch⟩, by omega, by omega⟩
  · have hS_r0 : reflexCount M S = 0 := by
      rw [reflexCount_eq_zero_iff]
      intro v
      by_cases hex : ∃ i : Fin L, dartVertMk (medialRot M) (γ i) = v
      · obtain ⟨i, rfl⟩ := hex
        by_cases hi : i = i₀
        · rw [hi]
          obtain ⟨p, hp, h0, h1, h2, h3⟩ := (hS_turns i₀).1 h3
          rw [← hp, (medVert_char_pred M S p).2.2.2]; tauto
        · exact (hnot_cr_pos i hi).2
      · push Not at hex; exact (hnot_cr_out v hex).2
    have hS_conv : IsConvexDisk M S := ⟨hS_ne, hS_prop, ⟨hS_r0, hS_pinch⟩, hS_bd⟩
    have hS_c1 : cornerCount M S ≤ 2 := by
      rw [cornerCount_eq_ncard_cycle M hγ_cyc
        (boundary_cycle_props_of_isConvexDisk M hS_conv hγ_cyc hS_sides hS_out).2.2.1]
      have hsub : ({i : Fin L | IsMedCorner M S (dartVertMk (medialRot M) (γ i))} : Set _) ⊆
          {i₀} := fun i hi ↦ by
        by_contra hne; exact (hnot_cr_pos i hne).1 hi
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by rw [Set.ncard_singleton]; omega)
    exact ⟨S, isLens_of_isConvexDisk_cornerCount_le_two M hS_conv hS_c1⟩

/-! ### 3. Empty Boundary Triangle Theorem for Area-Minimal Lenses -/

/-- A **pinned boundary triangle** inside a medial lens `R` is a convex sub-disk `Δ ⊆ R` whose
simple boundary cycle `γ` has exactly $3$ corners `x, y, z` in cyclic order such that the side
`[y, z)` lies on `∂R` and the adjacent side `[z, x)` has length $1$. -/
private def IsPinnedTri (M : PolyhedralMap D) (R Δ : Finset (M.Vert ⊕ M.Face)) : Prop :=
  IsConvexDisk M Δ ∧ Δ ⊆ R ∧
    ∃ (L : ℕ) (γ : Fin L → D × Bool) (x y z : Fin L),
      IsMedialSimpleCycle M γ ∧
      (∀ i : Fin L, medialFaceOf M (γ i) ∈ Δ ∧ medialFaceOf M (medialInv M (γ i)) ∉ Δ) ∧
      (∀ p : D × Bool, (∀ i : Fin L, p ≠ γ i ∧ p ≠ medialInv M (γ i)) →
        (medialFaceOf M p ∈ Δ ↔ medialFaceOf M (medialInv M p) ∈ Δ)) ∧
      x ≠ y ∧ y ≠ z ∧ z ≠ x ∧
      arcDist x y + arcDist y z + arcDist z x = L ∧
      (∀ i : Fin L, IsMedCorner M Δ (dartVertMk (medialRot M) (γ i)) ↔
        i = x ∨ i = y ∨ i = z) ∧
      (∀ t : ℕ, t < arcDist y z →
        medialFaceOf M (medialInv M (γ (arcIdx y t))) ∉ R) ∧
      arcDist z x = 1

private theorem exists_pinnedTri_of_minimal_lens (M : PolyhedralMap D)
    {R : Finset (M.Vert ⊕ M.Face)} (hR : IsLens M R)
    (hRmin : ∀ R' : Finset (M.Vert ⊕ M.Face), IsLens M R' → R.card ≤ R'.card) :
    ∃ Δ : Finset (M.Vert ⊕ M.Face), IsPinnedTri M R Δ := by
  have hR_conv : IsConvexDisk M R := isConvexDisk_of_minimal_lens M hR hRmin
  obtain ⟨L, γ, hγ, hγ_sides, hγ_all, _, hγ_cov, _, _, _, _⟩ :=
    exists_boundary_cycle_of_isConvexDisk M hR_conv
  have hγ_out : ∀ p : D × Bool, (∀ i : Fin L, p ≠ γ i ∧ p ≠ medialInv M (γ i)) →
      (medialFaceOf M p ∈ R ↔ medialFaceOf M (medialInv M p) ∈ R) := fun p hp ↦ by
    constructor
    · intro h1; by_contra h2; obtain ⟨i, hi⟩ := hγ_all p h1 h2; exact (hp i).1 hi
    · intro h2; by_contra h1
      obtain ⟨i, hi⟩ := hγ_all (medialInv M p) h2 (by rwa [medialInv_apply_self])
      exact (hp i).2 (by rw [← hi, medialInv_apply_self])
  have hL3 : 3 ≤ L := hγ.1
  -- Since `cornerCount M R ≤ 2 < 3 ≤ L`, some boundary vertex `a₀` is straight.
  have hex_str : ∃ a₀ : Fin L, IsMedStraight M R (dartVertMk (medialRot M) (γ a₀)) := by
    by_contra hall
    push Not at hall
    have hall_c : ({i : Fin L | IsMedCorner M R (dartVertMk (medialRot M) (γ i))} : Set _) =
        Set.univ := by
      ext i; simp only [Set.mem_ofPred, Set.mem_univ, iff_true]
      by_contra hnc
      exact hall i (isMedStraight_of_not_corner M hR_conv hγ hγ_sides hγ_out hnc)
    have hcc := cornerCount_eq_ncard_cycle M hγ hγ_cov
    rw [hall_c, Set.ncard_univ, Nat.card_fin] at hcc
    have := hR.2.2.2.1; omega
  obtain ⟨a₀, ha₀_str⟩ := hex_str
  -- First ray shot from `a₀` identifies the two separated corners `c₁, c₂` of `R`.
  obtain ⟨b₀, _, _, _, _, _, hb₀a₀, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ⟨c₁, hc₁_pos, hc₁_lt, hc₁_corn⟩, ⟨c₂, hc₂_pos, hc₂_lt, hc₂_corn⟩, _, _, _⟩ :=
    shoot_ray_splits_convex M hRmin hR_conv (Finset.Subset.refl R) hγ hγ_sides hγ_out a₀ ha₀_str
  have hc₁_ne_c₂ : c₁ ≠ c₂ := fun hEq ↦ by
    rw [hEq] at hc₁_pos hc₁_lt
    have := arcDist_between_rev hc₁_pos hc₁_lt
    omega
  have hall_corn : ∀ i : Fin L, IsMedCorner M R (dartVertMk (medialRot M) (γ i)) ↔
      i = c₁ ∨ i = c₂ := by
    intro i
    refine ⟨fun hi ↦ ?_, fun h ↦ h.elim (fun h ↦ h ▸ hc₁_corn) (fun h ↦ h ▸ hc₂_corn)⟩
    by_contra hne; push Not at hne
    have hsub : ({i, c₁, c₂} : Set (Fin L)) ⊆
        {j : Fin L | IsMedCorner M R (dartVertMk (medialRot M) (γ j))} := by
      rintro j (rfl | rfl | rfl)
      · exact hi
      · exact hc₁_corn
      · exact hc₂_corn
    have h3 : ({i, c₁, c₂} : Set (Fin L)).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [hne.1, hne.2]) (Set.toFinite _),
        Set.ncard_insert_of_notMem (by simp [hc₁_ne_c₂]) (Set.toFinite _),
        Set.ncard_singleton]
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [h3, ← cornerCount_eq_ncard_cycle M hγ hγ_cov] at hle
    have := hR.2.2.2.1; omega
  -- `c₁` and `c₂` are separated by `a₀` and `b₀`, so `a := cycleNext c₁` is straight.
  have hc₁_lt_a₀ : arcDist a₀ c₁ > arcDist a₀ b₀ := arcDist_between_rev hc₁_pos hc₁_lt
  have hc₁_ne_a₀ : c₁ ≠ a₀ := fun h ↦ by
    rw [h, arcDist_self] at hc₁_lt_a₀; omega
  have ha_ne_c₁ : cycleNext c₁ ≠ c₁ := cycleNext_ne_self (by omega) c₁
  have ha_ne_c₂ : cycleNext c₁ ≠ c₂ := fun hEq ↦ by
    have h1 : arcDist c₁ a₀ = 1 + arcDist (cycleNext c₁) a₀ := by
      have hd1 : arcDist c₁ (cycleNext c₁) = 1 := arcDist_cycleNext_self (by omega) c₁
      have hpos : 0 < arcDist c₁ a₀ := arcDist_pos_of_ne hc₁_ne_a₀
      by_cases h1a : arcDist c₁ a₀ = 1
      · have : cycleNext c₁ = a₀ := by
          rw [← arcIdx_arcDist c₁ a₀, h1a, arcIdx_succ, arcIdx_zero]
        rw [this] at hEq
        rw [← hEq, arcDist_self] at hc₂_pos; omega
      · have := arcDist_tri (a := c₁) (b := a₀) (c := cycleNext c₁) (by rw [hd1]; omega)
        omega
    have hca : arcDist c₁ a₀ < arcDist b₀ a₀ := (arcDist_between_fwd hc₁_pos hc₁_lt).2
    have hsum : arcDist a₀ b₀ + arcDist b₀ a₀ = L := arcDist_add_symm hb₀a₀.symm
    have hdist_c₁a₀ : arcDist c₁ a₀ = L - arcDist a₀ c₁ := by
      have hsum2 := arcDist_add_symm hc₁_ne_a₀
      omega
    have hstep : arcDist c₁ c₂ = 1 := by rw [← hEq]; exact arcDist_cycleNext_self (by omega) c₁
    have h2 : arcDist c₁ c₂ = arcDist c₁ a₀ + arcDist a₀ c₂ := by
      have h3 : arcIdx c₁ (arcDist c₁ a₀ + arcDist a₀ c₂) = c₂ := by
        rw [← arcIdx_add, arcIdx_arcDist, arcIdx_arcDist]
      have h4 := arcDist_arcIdx c₁ (show arcDist c₁ a₀ + arcDist a₀ c₂ < L by omega)
      rwa [h3] at h4
    omega
  set a : Fin L := cycleNext c₁
  have ha_str : IsMedStraight M R (dartVertMk (medialRot M) (γ a)) :=
    isMedStraight_of_not_corner M hR_conv hγ hγ_sides hγ_out
      (by rw [hall_corn]; exact not_or.mpr ⟨ha_ne_c₁, ha_ne_c₂⟩)
  -- Second ray shot from `a = cycleNext c₁` yields the pinned boundary triangle `U₁`.
  obtain ⟨b, m, hm, σ, U₁, _, hba, hb_str, hU₁_conv, _, hU₁_sub, _, _, _, _, _,
    hγ₁_cyc, hU₁_sides, hU₁_out, _, _, _, hU₁_corn, _,
    ⟨cL, hcL_pos, hcL_lt, hcL_corn⟩, ⟨cR, hcR_pos, hcR_lt, hcR_corn⟩, _, _, _⟩ :=
    shoot_ray_splits_convex M hRmin hR_conv (Finset.Subset.refl R) hγ hγ_sides hγ_out a ha_str
  have ha_c₁ : arcDist c₁ a = 1 := arcDist_cycleNext_self (by omega) c₁
  have hc₁_a : arcDist a c₁ = L - 1 := by
    have := arcDist_add_symm ha_ne_c₁.symm; omega
  have hb_ne_c₁ : b ≠ c₁ := fun h ↦ by
    rw [h] at hb_str
    obtain ⟨p, hp, h0, h1, h2, h3⟩ := hb_str
    rw [← hp, (medVert_char_pred M R p).1] at hc₁_corn; tauto
  have hba_eq : arcDist b a = arcDist b c₁ + 1 := by
    have hbc_lt : arcDist b c₁ < L - 1 := by
      have h1 : arcDist b c₁ < L := arcDist_lt b c₁
      by_contra hge
      have heq : arcDist b c₁ = L - 1 := by omega
      have hcb : arcDist c₁ b = 1 := by
        have := arcDist_add_symm hb_ne_c₁; omega
      have hba' : b = a := by
        rw [← arcIdx_arcDist c₁ b, hcb, arcIdx_succ, arcIdx_zero]
      exact hba hba'
    have h1 : arcIdx b (arcDist b c₁ + 1) = a := by
      rw [arcIdx_succ, arcIdx_arcDist]
    rw [← h1, arcDist_arcIdx b (by omega)]
  have hcR_eq : cR = c₂ := by
    rcases (hall_corn cR).mp hcR_corn with rfl | rfl
    · have := arcDist_lt a b; omega
    · rfl
  have hcL_eq : cL = c₁ := by
    rcases (hall_corn cL).mp hcL_corn with rfl | rfl
    · rfl
    · exfalso
      rw [hcR_eq] at hcR_pos hcR_lt
      have := arcDist_between_rev hcL_pos hcL_lt; omega
  set d₁ := arcDist b a
  set L₁ := m + d₁
  set γ₁ := concatArcs σ (subArc γ b a)
  set x₁ : Fin L₁ := ⟨0, by omega⟩
  set y₁ : Fin L₁ := ⟨m, by omega⟩
  set z₁ : Fin L₁ := ⟨m + arcDist b c₁, by omega⟩
  have hbc₁_pos : 0 < arcDist b c₁ := arcDist_pos_of_ne hb_ne_c₁
  refine ⟨U₁, hU₁_conv, hU₁_sub, L₁, γ₁, x₁, y₁, z₁, hγ₁_cyc, hU₁_sides, hU₁_out,
    fun h ↦ by have := congrArg Fin.val h; dsimp only [x₁, y₁] at this; omega,
    fun h ↦ by have := congrArg Fin.val h; dsimp only [y₁, z₁] at this; omega,
    fun h ↦ by have := congrArg Fin.val h; dsimp only [z₁, x₁] at this; omega, ?_, ?_, ?_, ?_⟩
  · rw [arcDist_fin_le (show x₁.val ≤ y₁.val by dsimp only [x₁, y₁]; omega),
      arcDist_fin_le (show y₁.val ≤ z₁.val by dsimp only [y₁, z₁]; omega),
      arcDist_fin_gt (show x₁.val < z₁.val by dsimp only [x₁, z₁]; omega)]
    dsimp only [x₁, y₁, z₁, L₁, d₁]; omega
  · intro i
    rw [hU₁_corn i]
    constructor
    · rintro (h0 | hm' | ⟨hgt, hc⟩)
      · left; exact Fin.ext h0
      · right; left; exact Fin.ext hm'
      · right; right
        have hi2 := i.isLt
        have hlt_d₁ : i.val - m < d₁ := by omega
        rcases (hall_corn _).mp hc with h1 | h2
        · apply Fin.ext; dsimp only [z₁]
          have hdist : arcDist b (arcIdx b (i.val - m)) = i.val - m :=
            arcDist_arcIdx b (lt_trans hlt_d₁ (arcDist_lt b a))
          rw [h1] at hdist; omega
        · exfalso
          rw [hcR_eq] at hcR_pos hcR_lt
          have hdist : arcDist b c₂ = i.val - m := by
            rw [← h2]; exact arcDist_arcIdx b (lt_trans hlt_d₁ (arcDist_lt b a))
          have := arcDist_between_rev (a := a) (b := b) (c := c₂) (by omega) (by omega)
          omega
    · rintro (rfl | rfl | rfl)
      · left; rfl
      · right; left; rfl
      · right; right
        refine ⟨by dsimp only [z₁]; omega, ?_⟩
        have hsub : z₁.val - m = arcDist b c₁ := by dsimp only [z₁]; omega
        rw [hsub, arcIdx_arcDist]; exact hc₁_corn
  · intro t ht
    have hyz : arcDist y₁ z₁ = arcDist b c₁ := by
      rw [arcDist_fin_le (show y₁.val ≤ z₁.val by dsimp only [y₁, z₁]; omega)]
      dsimp only [y₁, z₁]; omega
    rw [hyz] at ht
    have hidx : arcIdx y₁ t = ⟨m + t, by omega⟩ := by
      rw [arcIdx_fin_add y₁ t (by dsimp only [y₁, L₁, d₁]; omega)]
    rw [hidx]
    dsimp only [γ₁]
    rw [concatArcs_right _ _ _ (by dsimp only; omega), subArc_apply]
    exact (hγ_sides _).2
  · rw [arcDist_fin_gt (show x₁.val < z₁.val by dsimp only [x₁, z₁]; omega)]
    dsimp only [x₁, z₁, L₁, d₁]; omega

private theorem pinnedTri_length_three_of_minimal (M : PolyhedralMap D)
    {R Δ : Finset (M.Vert ⊕ M.Face)}
    (hRmin : ∀ R' : Finset (M.Vert ⊕ M.Face), IsLens M R' → R.card ≤ R'.card)
    (hΔ : IsPinnedTri M R Δ)
    (hΔmin : ∀ Δ' : Finset (M.Vert ⊕ M.Face), IsPinnedTri M R Δ' → Δ.card ≤ Δ'.card) :
    ∃ (γ : Fin 3 → D × Bool),
      IsMedialSimpleCycle M γ ∧
      (∀ i : Fin 3, medialFaceOf M (γ i) ∈ Δ ∧ medialFaceOf M (medialInv M (γ i)) ∉ Δ) ∧
      (∀ p : D × Bool, (∀ i : Fin 3, p ≠ γ i ∧ p ≠ medialInv M (γ i)) →
        (medialFaceOf M p ∈ Δ ↔ medialFaceOf M (medialInv M p) ∈ Δ)) ∧
      (∀ i : Fin 3, IsMedCorner M Δ (dartVertMk (medialRot M) (γ i))) ∧
      (∃ i : Fin 3, medialFaceOf M (medialInv M (γ i)) ∉ R) := by
  rcases hΔ with ⟨hΔ_conv, hΔR, L, γ, x, y, z, hγ, hγ_sides, hγ_out, hxy, hyz, hzx, hsum,
    hcorn, hbdR, hpin⟩
  have hxy_pos : 0 < arcDist x y := arcDist_pos_of_ne hxy
  have hyz_pos : 0 < arcDist y z := arcDist_pos_of_ne hyz
  by_cases hyz1 : arcDist y z = 1
  · -- Both `[y, z)` and `[z, x)` have length 1; prove `arcDist x y = 1` so `L = 3`.
    have hxy1 : arcDist x y = 1 := by
      by_contra hne1
      have hxy2 : 2 ≤ arcDist x y := by omega
      set a := cycleNext x
      have hxa : arcDist x a = 1 := arcDist_cycleNext_self (by have := hγ.1; omega) x
      have ha_ne_x : a ≠ x := cycleNext_ne_self (by have := hγ.1; omega) x
      have ha_ne_y : a ≠ y := fun h ↦ by rw [h] at hxa; omega
      have hxz : arcDist x z = arcDist x y + 1 := by
        have h1 : arcIdx x (arcDist x y + 1) = z := by
          rw [← hyz1, ← arcIdx_add, arcIdx_arcDist, arcIdx_arcDist]
        rw [← h1, arcDist_arcIdx x (by omega)]
      have ha_ne_z : a ≠ z := fun h ↦ by rw [h] at hxa; omega
      have ha_str : IsMedStraight M Δ (dartVertMk (medialRot M) (γ a)) :=
        isMedStraight_of_not_corner M hΔ_conv hγ hγ_sides hγ_out
          (by rw [hcorn]; exact fun h ↦ h.elim ha_ne_x (fun h' ↦ h'.elim ha_ne_y ha_ne_z))
      obtain ⟨b, _, _, _, _, _, hba, hb_str, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        ⟨cL, hcL_pos, hcL_lt, hcL_corn⟩, ⟨cR, hcR_pos, hcR_lt, hcR_corn⟩, _, _, _⟩ :=
        shoot_ray_splits_convex M hRmin hΔ_conv hΔR hγ hγ_sides hγ_out a ha_str
      have hb_nc : ¬ IsMedCorner M Δ (dartVertMk (medialRot M) (γ b)) := fun hc ↦ by
        obtain ⟨p, hp, h0, h1, h2, h3⟩ := hb_str
        rw [← hp, (medVert_char_pred M Δ p).1] at hc; tauto
      have hb_ne : b ≠ x ∧ b ≠ y ∧ b ≠ z := by
        rw [hcorn] at hb_nc; push Not at hb_nc; exact ⟨hb_nc.1, hb_nc.2.1, hb_nc.2.2⟩
      have hxb_pos : 0 < arcDist x b := arcDist_pos_of_ne hb_ne.1.symm
      have hxb_lt : arcDist x b < arcDist x y := by
        have hlt := arcDist_lt x b
        by_contra hge
        have hcases : arcDist x b = arcDist x y ∨ arcDist x b = arcDist x y + 1 := by omega
        rcases hcases with h1 | h2
        · have : b = y := by rw [← arcIdx_arcDist x b, h1, arcIdx_arcDist]
          exact hb_ne.2.1 this
        · have : b = z := by rw [← arcIdx_arcDist x b, h2, ← hxz, arcIdx_arcDist]
          exact hb_ne.2.2 this
      have hab_pos : 0 < arcDist a b := arcDist_pos_of_ne hba.symm
      have hxb_gt1 : 1 < arcDist x b := by
        by_contra hle
        have h1 : arcDist x b = 1 := by omega
        have : b = a := by rw [← arcIdx_arcDist x b, h1, ← hxa, arcIdx_arcDist]
        exact hba this
      have hab_eq : arcDist a b = arcDist x b - 1 := by
        have htri := arcDist_tri (a := x) (b := b) (c := a) (by omega)
        omega
      rcases (hcorn cR).mp hcR_corn with hcR | hcR | hcR
      · rw [hcR] at hcR_pos hcR_lt
        have hax : arcDist a x = L - 1 := by
          have := arcDist_add_symm ha_ne_x.symm; omega
        omega
      · rw [hcR] at hcR_pos hcR_lt
        have hay : arcDist a y = arcDist x y - 1 := by
          have htri := arcDist_tri (a := x) (b := y) (c := a) (by omega)
          omega
        omega
      · rw [hcR] at hcR_pos hcR_lt
        have haz : arcDist a z = arcDist x y := by
          have htri := arcDist_tri (a := x) (b := z) (c := a) (by omega)
          omega
        omega
    have hL3 : L = 3 := by omega
    subst hL3
    refine ⟨γ, hγ, hγ_sides, hγ_out, fun i ↦ ?_, y, ?_⟩
    · rw [hcorn]
      have hx := x.isLt; have hy := y.isLt; have hz := z.isLt; have hi := i.isLt
      have h1 : x.val ≠ y.val := Fin.val_ne_of_ne hxy
      have h2 : y.val ≠ z.val := Fin.val_ne_of_ne hyz
      have h3 : z.val ≠ x.val := Fin.val_ne_of_ne hzx
      by_cases hix : i = x
      · exact Or.inl hix
      · by_cases hiy : i = y
        · exact Or.inr (Or.inl hiy)
        · right; right; apply Fin.ext
          have h4 : i.val ≠ x.val := Fin.val_ne_of_ne hix
          have h5 : i.val ≠ y.val := Fin.val_ne_of_ne hiy
          omega
    · have h0 := hbdR 0 (by omega)
      rwa [arcIdx_zero] at h0
  · -- `2 ≤ arcDist y z`: shoot from `a := cyclePrev z` and eliminate both `m = 1` and `m ≥ 2`.
    exfalso
    have hyz2 : 2 ≤ arcDist y z := by omega
    have hL4 : 4 ≤ L := by omega
    set a := cyclePrev z
    have hya : arcDist y a = arcDist y z - 1 := by
      have h1 : a = arcIdx y (arcDist y z - 1) := by
        rw [← cyclePrev_arcIdx y hyz_pos, arcIdx_arcDist]
      rw [h1, arcDist_arcIdx y (by omega)]
    have haz : arcDist a z = 1 := by
      have h1 : cycleNext a = z := cycleNext_cyclePrev z
      rw [← h1]; exact arcDist_cycleNext_self (by omega) a
    have hax : arcDist a x = 2 := by
      have h1 : arcIdx a 2 = x := by
        rw [show (2 : ℕ) = arcDist a z + arcDist z x by omega, ← arcIdx_add,
          arcIdx_arcDist, arcIdx_arcDist]
      have h2 := arcDist_arcIdx a (show 2 < L by omega)
      rwa [h1] at h2
    have hay : arcDist a y = 2 + arcDist x y := by
      have h1 : arcIdx a (2 + arcDist x y) = y := by
        rw [← arcIdx_add, ← hax, arcIdx_arcDist, arcIdx_arcDist]
      have h2 := arcDist_arcIdx a (show 2 + arcDist x y < L by omega)
      rwa [h1] at h2
    have ha_ne : a ≠ x ∧ a ≠ y ∧ a ≠ z := by
      refine ⟨fun h ↦ by rw [h, arcDist_self] at hax; omega,
        fun h ↦ by rw [h, arcDist_self] at hay; omega,
        fun h ↦ by rw [h, arcDist_self] at haz; omega⟩
    have ha_str : IsMedStraight M Δ (dartVertMk (medialRot M) (γ a)) :=
      isMedStraight_of_not_corner M hΔ_conv hγ hγ_sides hγ_out
        (by rw [hcorn]; exact fun h ↦ h.elim ha_ne.1 (fun h' ↦ h'.elim ha_ne.2.1 ha_ne.2.2))
    obtain ⟨b, m, hm, σ, U₁, U₂, hba, hb_str, hU₁_conv, hU₂_conv, hU₁_sub, hU₂_sub, _, _,
      hU₁_lt, hU₂_lt, hγ₁_cyc, hU₁_sides, hU₁_out, hγ₂_cyc, hU₂_sides, hU₂_out,
      hU₁_corn, hU₂_corn, ⟨cL, hcL_pos, hcL_lt, hcL_corn⟩, ⟨cR, hcR_pos, hcR_lt, hcR_corn⟩,
      hσ_eq, hσ_int, hσ_end⟩ :=
      shoot_ray_splits_convex M hRmin hΔ_conv hΔR hγ hγ_sides hγ_out a ha_str
    have hb_nc : ¬ IsMedCorner M Δ (dartVertMk (medialRot M) (γ b)) := fun hc ↦ by
      obtain ⟨p, hp, h0, h1, h2, h3⟩ := hb_str
      rw [← hp, (medVert_char_pred M Δ p).1] at hc; tauto
    have hb_ne : b ≠ x ∧ b ≠ y ∧ b ≠ z := by
      rw [hcorn] at hb_nc; push Not at hb_nc; exact ⟨hb_nc.1, hb_nc.2.1, hb_nc.2.2⟩
    let d₁ := arcDist b a
    let d₂ := arcDist a b
    have hdsum : d₂ + d₁ = L := arcDist_add_symm hba.symm
    have hd₂_pos : 0 < d₂ := arcDist_pos_of_ne hba.symm
    have hd₂_ne1 : d₂ ≠ 1 :=
      fun h ↦ hb_ne.2.2 (by rw [← arcIdx_arcDist a b, show arcDist a b = 1 from h,
        ← haz, arcIdx_arcDist])
    have hd₂_ne2 : d₂ ≠ 2 :=
      fun h ↦ hb_ne.1 (by rw [← arcIdx_arcDist a b, show arcDist a b = 2 from h,
        ← hax, arcIdx_arcDist])
    have hd₂_ne_y : d₂ ≠ 2 + arcDist x y :=
      fun h ↦ hb_ne.2.1 (by rw [← arcIdx_arcDist a b,
        show arcDist a b = 2 + arcDist x y from h, ← hay, arcIdx_arcDist])
    have hcL_gt : d₂ < arcDist a cL := arcDist_between_rev hcL_pos hcL_lt
    have hd₂_range : 2 < d₂ ∧ d₂ < 2 + arcDist x y := by
      rcases (hcorn cL).mp hcL_corn with hcL | hcL | hcL
      · rw [hcL] at hcL_gt; omega
      · rw [hcL] at hcL_gt; omega
      · rw [hcL] at hcL_gt; omega
    have hby : arcDist b y = 2 + arcDist x y - d₂ := by
      have htri := arcDist_tri (a := a) (b := y) (c := b) (by omega)
      omega
    have hd₁_eq : d₁ = arcDist b y + arcDist y a := by omega
    let γ₁ := concatArcs σ (subArc γ b a)
    let L₁ := m + d₁
    let x₁ : Fin L₁ := ⟨m, by omega⟩
    let y₁ : Fin L₁ := ⟨m + arcDist b y, by omega⟩
    let z₁ : Fin L₁ := ⟨0, by omega⟩
    have hU₁_corn3 : ∀ i : Fin L₁, IsMedCorner M U₁ (dartVertMk (medialRot M) (γ₁ i)) ↔
        i = x₁ ∨ i = y₁ ∨ i = z₁ := by
      intro i
      rw [hU₁_corn i]
      constructor
      · rintro (h0 | hm' | ⟨hgt, hc⟩)
        · right; right; exact Fin.ext h0
        · left; exact Fin.ext hm'
        · right; left
          have hi2 := i.isLt
          have hdist : arcDist b (arcIdx b (i.val - m)) = i.val - m :=
            arcDist_arcIdx b (lt_trans (by omega) (arcDist_lt b a))
          have hgt_d₂ : d₂ < arcDist a (arcIdx b (i.val - m)) :=
            arcDist_between_rev (by omega) (by omega)
          rcases (hcorn _).mp hc with h1 | h2 | h3
          · rw [h1] at hgt_d₂; omega
          · rw [h2] at hdist; exact Fin.ext (by dsimp only [y₁]; omega)
          · rw [h3] at hgt_d₂; omega
      · rintro (rfl | rfl | rfl)
        · right; left; rfl
        · right; right
          refine ⟨by dsimp only [y₁]; omega, ?_⟩
          have hsub : y₁.val - m = arcDist b y := by dsimp only [y₁]; omega
          rw [hsub, arcIdx_arcDist, hcorn]; exact Or.inr (Or.inl rfl)
        · left; rfl
    by_cases hm1 : m = 1
    · -- Subcase `m = 1`: `U₁` is directly a strictly smaller pinned boundary triangle!
      have hU₁_pin : IsPinnedTri M R U₁ := by
        refine ⟨hU₁_conv, hU₁_sub.trans hΔR, L₁, γ₁, x₁, y₁, z₁, hγ₁_cyc, hU₁_sides, hU₁_out,
          fun h ↦ by have := congrArg Fin.val h; dsimp only [x₁, y₁] at this; omega,
          fun h ↦ by have := congrArg Fin.val h; dsimp only [y₁, z₁] at this; omega,
          fun h ↦ by have := congrArg Fin.val h; dsimp only [z₁, x₁] at this; omega,
          ?_, hU₁_corn3, ?_, ?_⟩
        · rw [arcDist_fin_le (show x₁.val ≤ y₁.val by dsimp only [x₁, y₁]; omega),
            arcDist_fin_gt (show z₁.val < y₁.val by dsimp only [y₁, z₁]; omega),
            arcDist_fin_le (show z₁.val ≤ x₁.val by dsimp only [x₁, z₁]; omega)]
          dsimp only [x₁, y₁, z₁, L₁]; omega
        · intro t ht
          have hyz₁ : arcDist y₁ z₁ = arcDist y a := by
            rw [arcDist_fin_gt (show z₁.val < y₁.val by dsimp only [y₁, z₁]; omega)]
            dsimp only [y₁, z₁, L₁]; omega
          rw [hyz₁] at ht
          have hidx : arcIdx y₁ t = ⟨m + arcDist b y + t, by omega⟩ :=
            arcIdx_fin_add y₁ t (by dsimp only [y₁, L₁]; omega)
          rw [hidx]; dsimp only [γ₁]
          rw [concatArcs_right _ _ _ (by dsimp only; omega), subArc_apply]
          dsimp only
          have hsub : m + arcDist b y + t - m = arcDist b y + t := by omega
          rw [hsub, ← arcIdx_add, arcIdx_arcDist]
          exact hbdR t (by omega)
        · rw [arcDist_fin_le (show z₁.val ≤ x₁.val by dsimp only [x₁, z₁]; omega)]
          dsimp only [x₁, z₁]; omega
      have := hΔmin U₁ hU₁_pin; omega
    · -- Subcase `2 ≤ m`: shoot the perpendicular ray from `w = σ 1` into `U₂` and `U₁`.
      have hm2 : 2 ≤ m := by omega
      let σRev : Fin m → D × Bool := fun k ↦ medialInv M (σ ⟨m - 1 - k.val, by omega⟩)
      let γ₂ := concatArcs (subArc γ a b) σRev
      let L₂ := d₂ + m
      let w₂ : Fin L₂ := ⟨d₂ + m - 1, by omega⟩
      have hw₂_str : IsMedStraight M U₂ (dartVertMk (medialRot M) (γ₂ w₂)) :=
        isMedStraight_of_not_corner M hU₂_conv hγ₂_cyc hU₂_sides hU₂_out fun hc ↦ by
          rw [hU₂_corn w₂] at hc
          dsimp only [w₂] at hc; omega
      obtain ⟨c₂, mU, hmU, σU, _, _, hc₂w₂, hc₂_str, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, ⟨cuL, hcuL_pos, hcuL_lt, hcuL_corn⟩, ⟨cuR, hcuR_pos, hcuR_lt, hcuR_corn⟩,
        hσU_eq, hσU_int, hσU_end⟩ :=
        shoot_ray_splits_convex M hRmin hU₂_conv (hU₂_sub.trans hΔR)
          hγ₂_cyc hU₂_sides hU₂_out w₂ hw₂_str
      -- Prove `2 < c₂.1 < d₂` (so `b'' := arcIdx a c₂.1` lies strictly on `(x, b)`).
      have hc₂_nc : ¬ IsMedCorner M U₂ (dartVertMk (medialRot M) (γ₂ c₂)) := fun hc ↦ by
        obtain ⟨p, hp, h0, h1, h2, h3⟩ := hc₂_str
        rw [← hp, (medVert_char_pred M U₂ p).1] at hc; tauto
      have hc₂_ne0 : c₂.val ≠ 0 := fun h ↦ hc₂_nc ((hU₂_corn c₂).mpr (Or.inl h))
      have hc₂_ned : c₂.val ≠ d₂ := fun h ↦ hc₂_nc ((hU₂_corn c₂).mpr (Or.inr (Or.inl h)))
      have hc₂_lt_d₂ : c₂.val < d₂ := by
        by_contra hge
        have hc₂_lt_w₂ : c₂.val < w₂.val := by
          have hc₂2 := c₂.isLt; have hne : c₂.val ≠ w₂.val := Fin.val_ne_of_ne hc₂w₂
          dsimp only [w₂, L₂] at hne hc₂2 ⊢; omega
        have hdist_c₂w₂ : arcDist c₂ w₂ = w₂.val - c₂.val := arcDist_fin_le (le_of_lt hc₂_lt_w₂)
        have hcuL_val : cuL.val = c₂.val + arcDist c₂ cuL := by
          have hidx := arcIdx_arcDist c₂ cuL
          have hw₂2 := w₂.isLt
          rw [arcIdx_fin_add c₂ (arcDist c₂ cuL) (by omega)] at hidx
          exact congrArg Fin.val hidx.symm
        rw [hU₂_corn cuL] at hcuL_corn
        omega
      have hc₂_gt2 : 2 < c₂.val := by
        have hne1 : c₂.val ≠ 1 := fun h ↦ hc₂_nc ((hU₂_corn c₂).mpr (Or.inr (Or.inr ⟨by omega,
          hc₂_lt_d₂, by rw [h, ← haz, arcIdx_arcDist, hcorn]; exact Or.inr (Or.inr rfl)⟩)))
        have hne2 : c₂.val ≠ 2 := fun h ↦ hc₂_nc ((hU₂_corn c₂).mpr (Or.inr (Or.inr ⟨by omega,
          hc₂_lt_d₂, by rw [h, ← hax, arcIdx_arcDist, hcorn]; exact Or.inl rfl⟩)))
        omega
      -- Shoot from `w₁ := ⟨1, _⟩` in `U₁`.
      let w₁ : Fin L₁ := ⟨1, by omega⟩
      have hw₁_str : IsMedStraight M U₁ (dartVertMk (medialRot M) (γ₁ w₁)) :=
        isMedStraight_of_not_corner M hU₁_conv hγ₁_cyc hU₁_sides hU₁_out fun hc ↦ by
          rw [hU₁_corn3 w₁] at hc
          rcases hc with h | h | h <;>
            (have := congrArg Fin.val h; dsimp only [w₁, x₁, y₁, z₁] at this; omega)
      obtain ⟨c₁, mD, hmD, σD, V₁, _, hc₁w₁, hc₁_str, hV₁_conv, _, hV₁_sub, _, _, _, hV₁_lt, _,
        hγV₁_cyc, hV₁_sides, hV₁_out, _, _, _, hV₁_corn, _,
        ⟨cdL, hcdL_pos, hcdL_lt, hcdL_corn⟩, ⟨cdR, hcdR_pos, hcdR_lt, hcdR_corn⟩,
        hσD_eq, hσD_int, hσD_end⟩ :=
        shoot_ray_splits_convex M hRmin hU₁_conv (hU₁_sub.trans hΔR)
          hγ₁_cyc hU₁_sides hU₁_out w₁ hw₁_str
      have hc₁_nc : ¬ IsMedCorner M U₁ (dartVertMk (medialRot M) (γ₁ c₁)) := fun hc ↦ by
        obtain ⟨p, hp, h0, h1, h2, h3⟩ := hc₁_str
        rw [← hp, (medVert_char_pred M U₁ p).1] at hc; tauto
      have hc₁_ne : c₁.val ≠ 0 ∧ c₁.val ≠ m ∧ c₁.val ≠ m + arcDist b y := by
        rw [hU₁_corn3 c₁] at hc₁_nc; push Not at hc₁_nc
        exact ⟨Fin.val_ne_of_ne hc₁_nc.2.2, Fin.val_ne_of_ne hc₁_nc.1, Fin.val_ne_of_ne hc₁_nc.2.1⟩
      have hc₁_gt_m : m < c₁.val := by
        by_contra hle
        have hw₁_lt_c₁ : w₁.val < c₁.val := by
          have hne : c₁.val ≠ w₁.val := Fin.val_ne_of_ne hc₁w₁
          dsimp only [w₁] at hne ⊢; omega
        have hdist_w₁c₁ : arcDist w₁ c₁ = c₁.val - 1 := arcDist_fin_le (le_of_lt hw₁_lt_c₁)
        have hcdR_val : cdR.val = 1 + arcDist w₁ cdR := by
          have hidx := arcIdx_arcDist w₁ cdR
          have hc₁2 := c₁.isLt
          have hw₁_val : w₁.val = 1 := rfl
          rw [arcIdx_fin_add w₁ (arcDist w₁ cdR) (by omega)] at hidx
          exact congrArg Fin.val hidx.symm
        rw [hU₁_corn3 cdR] at hcdR_corn
        rcases hcdR_corn with h | h | h <;>
          (have := congrArg Fin.val h; dsimp only [x₁, y₁, z₁] at this; omega)
      by_cases hc₁_bd : m + arcDist b y < c₁.val
      · -- Case 1: `c₁` lands on `(y₁, z₁) ⊂ ∂R`: `V₁` is a strictly smaller pinned triangle!
        let dV := arcDist c₁ w₁
        have hc₁2 := c₁.isLt
        have hdV_eq : dV = L₁ - c₁.val + 1 :=
          arcDist_fin_gt (show w₁.val < c₁.val by dsimp only [w₁]; omega)
        let γV := concatArcs σD (subArc γ₁ c₁ w₁)
        let LV := mD + dV
        let xV : Fin LV := ⟨0, by omega⟩
        let yV : Fin LV := ⟨mD, by omega⟩
        let zV : Fin LV := ⟨mD + (L₁ - c₁.val), by omega⟩
        have hV₁_pin : IsPinnedTri M R V₁ := by
          refine ⟨hV₁_conv, hV₁_sub.trans (hU₁_sub.trans hΔR), LV, γV, xV, yV, zV,
            hγV₁_cyc, hV₁_sides, hV₁_out,
            fun h ↦ by have := congrArg Fin.val h; dsimp only [xV, yV] at this; omega,
            fun h ↦ by have := congrArg Fin.val h; dsimp only [yV, zV] at this; omega,
            fun h ↦ by have := congrArg Fin.val h; dsimp only [zV, xV] at this; omega,
            ?_, ?_, ?_, ?_⟩
          · rw [arcDist_fin_le (show xV.val ≤ yV.val by dsimp only [xV, yV]; omega),
              arcDist_fin_le (show yV.val ≤ zV.val by dsimp only [yV, zV]; omega),
              arcDist_fin_gt (show xV.val < zV.val by dsimp only [xV, zV]; omega)]
            dsimp only [xV, yV, zV, LV]; omega
          · intro i
            rw [hV₁_corn i]
            constructor
            · rintro (h0 | hm' | ⟨hgt, hc⟩)
              · left; exact Fin.ext h0
              · right; left; exact Fin.ext hm'
              · right; right
                have hi2 := i.isLt
                have hdist : arcDist c₁ (arcIdx c₁ (i.val - mD)) = i.val - mD :=
                  arcDist_arcIdx c₁ (lt_trans (by omega) (arcDist_lt c₁ w₁))
                rw [hU₁_corn3] at hc
                rcases hc with h1 | h2 | h3
                · rw [h1, arcDist_fin_gt (show x₁.val < c₁.val by dsimp only [x₁]; omega)] at hdist
                  dsimp only [x₁] at hdist; omega
                · rw [h2, arcDist_fin_gt (show y₁.val < c₁.val by dsimp only [y₁]; omega)] at hdist
                  dsimp only [y₁] at hdist; omega
                · rw [h3, arcDist_fin_gt (show z₁.val < c₁.val by dsimp only [z₁]; omega)] at hdist
                  dsimp only [z₁] at hdist
                  exact Fin.ext (by dsimp only [zV]; omega)
            · rintro (rfl | rfl | rfl)
              · left; rfl
              · right; left; rfl
              · right; right
                refine ⟨by dsimp only [zV]; omega, ?_⟩
                have hsub : zV.val - mD = arcDist c₁ z₁ := by
                  rw [arcDist_fin_gt (show z₁.val < c₁.val by dsimp only [z₁]; omega)]
                  dsimp only [zV, z₁]; omega
                rw [hsub, arcIdx_arcDist, hU₁_corn3]; exact Or.inr (Or.inr rfl)
          · intro t ht
            have hyzV : arcDist yV zV = L₁ - c₁.val := by
              rw [arcDist_fin_le (show yV.val ≤ zV.val by dsimp only [yV, zV]; omega)]
              dsimp only [yV, zV]; omega
            rw [hyzV] at ht
            have hidx : arcIdx yV t = ⟨mD + t, by omega⟩ :=
              arcIdx_fin_add yV t (by dsimp only [yV, LV]; omega)
            rw [hidx]; dsimp only [γV]
            rw [concatArcs_right _ _ _ (by dsimp only; omega), subArc_apply]
            dsimp only
            have hsub1 : mD + t - mD = t := by omega
            rw [hsub1, arcIdx_fin_add c₁ t (by omega)]
            dsimp only [γ₁]
            rw [concatArcs_right _ _ _ (by dsimp only; omega), subArc_apply]
            dsimp only
            have hsub2 : c₁.val + t - m = arcDist b y + (c₁.val - m - arcDist b y + t) := by omega
            rw [hsub2, ← arcIdx_add, arcIdx_arcDist]
            exact hbdR _ (by omega)
          · rw [arcDist_fin_gt (show xV.val < zV.val by dsimp only [xV, zV]; omega)]
            dsimp only [xV, zV, LV]; omega
        have := hΔmin V₁ hV₁_pin; omega
      · -- Case 2: `m < c₁.1 < m + arcDist b y`: straight geodesic through `w` hits `(x, y)` twice!
        have hc₁_lt_y₁ : c₁.val < m + arcDist b y := by omega
        let b'' : Fin L := arcIdx a c₂.val
        let b' : Fin L := arcIdx b (c₁.val - m)
        have hab'' : arcDist a b'' = c₂.val := arcDist_arcIdx a (by omega)
        have hbb' : arcDist b b' = c₁.val - m := arcDist_arcIdx b (by omega)
        have hab' : arcDist a b' = d₂ + (c₁.val - m) := by
          have h1 : arcIdx a (d₂ + (c₁.val - m)) = b' := by
            rw [← arcIdx_add, arcIdx_arcDist]
          have h2 := arcDist_arcIdx a (show d₂ + (c₁.val - m) < L by omega)
          rwa [h1] at h2
        have hb''_str : IsMedStraight M Δ (dartVertMk (medialRot M) (γ b'')) :=
          isMedStraight_of_not_corner M hΔ_conv hγ hγ_sides hγ_out fun hc ↦ by
            rw [hcorn] at hc
            rcases hc with h | h | h <;> (rw [h] at hab''; omega)
        obtain ⟨b₃, m₃, hm₃, σ₃, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, ⟨c₃, hc₃_pos, hc₃_lt, hc₃_corn⟩, hσ₃_eq, hσ₃_int, hσ₃_end⟩ :=
          shoot_ray_splits_convex M hRmin hΔ_conv hΔR hγ hγ_sides hγ_out b'' hb''_str
        -- Match `(medialStep M ^ t) (medialRot M (γ b''))` with reversed `σU` followed by `σD`.
        have hγ₂_c₂ : γ₂ c₂ = γ b'' := by
          dsimp only [γ₂]; rw [concatArcs_left _ _ c₂ hc₂_lt_d₂, subArc_apply]
        have hγ₁_c₁ : γ₁ c₁ = γ b' := by
          dsimp only [γ₁]; rw [concatArcs_right _ _ c₁ (by omega), subArc_apply]
        have hγ₂_w₂ : γ₂ w₂ = medialInv M (σ ⟨0, hm⟩) := by
          dsimp only [γ₂, σRev]
          rw [concatArcs_right _ _ w₂ (by dsimp only [w₂]; omega)]
          congr 2; apply Fin.ext; dsimp only [w₂]; omega
        have hγ₁_w₁ : γ₁ w₁ = σ ⟨1, hm2⟩ := by
          dsimp only [γ₁]; rw [concatArcs_left _ _ w₁ (by dsimp only [w₁]; omega)]
        have hstart_eq : medialRot M (γ b'') = medialInv M (σU ⟨mU - 1, by omega⟩) := by
          rw [← hγ₂_c₂, hσU_end]
        have hmid_eq : (medialStep M ^ mU) (medialRot M (γ b'')) =
            medialRot M (γ₁ w₁) := by
          have hsplit : ∀ p : D × Bool,
              (medialStep M ^ mU) p = medialStep M ((medialStep M ^ (mU - 1)) p) := fun p ↦ by
            rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hmU]
          rw [hstart_eq, hσU_eq ⟨mU - 1, by omega⟩, hsplit,
            medialStep_inv_pow M _ (mU - 1) (mU - 1) (le_refl _), Nat.sub_self, pow_zero,
            Perm.one_apply, medialStep_eq, medialInv_apply_self]
          change (medialRot M ^ 2) (medialRot M (γ₂ w₂)) = medialRot M (γ₁ w₁)
          rw [hγ₂_w₂, hγ₁_w₁, hσ_eq ⟨1, hm2⟩, hσ_eq ⟨0, hm⟩, pow_one, pow_zero, Perm.one_apply,
            medialStep_eq, medialRot_sq_apply, medialRot_apply_sq]
        have hseq_int : ∀ t : ℕ, 0 < t → t < mU + mD →
            IsMedInterior M Δ (dartVertMk (medialRot M)
              ((medialStep M ^ t) (medialRot M (γ b'')))) := by
          intro t ht_pos ht_lt
          by_cases htm : t < mU
          · rw [hstart_eq, hσU_eq ⟨mU - 1, by omega⟩,
              medialStep_inv_pow M _ t (mU - 1) (by omega)]
            have hv : dartVertMk (medialRot M)
                (medialInv M ((medialStep M ^ (mU - 1 - t)) (medialRot M (γ₂ w₂)))) =
                dartVertMk (medialRot M) (σU ⟨mU - t, by omega⟩) := by
              have hstep_u : σU ⟨mU - t, by omega⟩ =
                  (medialStep M ^ ((mU - 1 - t) + 1)) (medialRot M (γ₂ w₂)) := by
                rw [hσU_eq ⟨mU - t, by omega⟩]
                exact congrArg (fun k ↦ (medialStep M ^ k) (medialRot M (γ₂ w₂)))
                  (show (⟨mU - t, by omega⟩ : Fin mU).val = (mU - 1 - t) + 1 by dsimp only; omega)
              rw [hstep_u, pow_succ', Perm.mul_apply, medialStep_eq]
              exact (dartVertMk_pow (medialRot M) 2 _).symm
            rw [hv]
            exact isMedInterior_mono M hU₂_sub (hσU_int ⟨mU - t, by omega⟩ (by dsimp only; omega))
          · by_cases hteq : t = mU
            · rw [hteq, hmid_eq, hγ₁_w₁, dartVertMk_apply]
              exact hσ_int ⟨1, hm2⟩ (by dsimp only; omega)
            · have hsub : t = (t - mU) + mU := by omega
              rw [hsub, pow_add, Perm.mul_apply, hmid_eq, ← hσD_eq ⟨t - mU, by omega⟩]
              exact isMedInterior_mono M hU₁_sub (hσD_int ⟨t - mU, by omega⟩ (by dsimp only; omega))
        have hseq_end : dartVertMk (medialRot M)
            ((medialStep M ^ (mU + mD)) (medialRot M (γ b''))) =
            dartVertMk (medialRot M) (γ b') := by
          have hsplitD : ∀ p : D × Bool,
              (medialStep M ^ mD) p = medialStep M ((medialStep M ^ (mD - 1)) p) := fun p ↦ by
            rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hmD]
          rw [add_comm mU mD, pow_add, Perm.mul_apply, hmid_eq, hsplitD,
            ← hσD_eq ⟨mD - 1, by omega⟩, medialStep_eq]
          have h1 : dartVertMk (medialRot M) ((medialRot M ^ 2)
              (medialInv M (σD ⟨mD - 1, by omega⟩))) =
              dartVertMk (medialRot M) (medialInv M (σD ⟨mD - 1, by omega⟩)) :=
            dartVertMk_pow (medialRot M) 2 _
          rw [h1, hσD_end, dartVertMk_apply]
          exact congrArg (dartVertMk (medialRot M)) hγ₁_c₁
        have hσ₃_end_v : dartVertMk (medialRot M)
            ((medialStep M ^ m₃) (medialRot M (γ b''))) =
            dartVertMk (medialRot M) (γ b₃) := by
          have hsplit3 : ∀ p : D × Bool,
              (medialStep M ^ m₃) p = medialStep M ((medialStep M ^ (m₃ - 1)) p) := fun p ↦ by
            rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hm₃]
          rw [hsplit3, ← hσ₃_eq ⟨m₃ - 1, by omega⟩, medialStep_eq]
          have h1 := dartVertMk_pow (medialRot M) 2 (medialInv M (σ₃ ⟨m₃ - 1, by omega⟩))
          rw [h1, hσ₃_end, dartVertMk_apply]
        have hm₃_eq : m₃ = mU + mD := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hint := hseq_int m₃ hm₃ hlt
            rw [hσ₃_end_v] at hint
            exact not_isMedInterior_of_bd M (hγ_sides b₃).2 hint
          · have hint := hσ₃_int ⟨mU + mD, hgt⟩ (by dsimp only; omega)
            rw [hσ₃_eq ⟨mU + mD, hgt⟩, hseq_end] at hint
            exact not_isMedInterior_of_bd M (hγ_sides b').2 hint
        have hb₃_eq : b₃ = b' := by
          apply hγ.2.1
          dsimp only
          rw [← hσ₃_end_v, hm₃_eq, hseq_end]
        rw [hb₃_eq] at hc₃_lt
        have hb''b' : arcDist b'' b' = arcDist a b' - arcDist a b'' := by
          have htri := arcDist_tri (a := a) (b := b') (c := b'') (by omega)
          omega
        have hc₃_val : arcDist a c₃ = arcDist a b'' + arcDist b'' c₃ := by
          have h1 : arcIdx a (arcDist a b'' + arcDist b'' c₃) = c₃ := by
            rw [← arcIdx_add, arcIdx_arcDist, arcIdx_arcDist]
          have h2 := arcDist_arcIdx a (show arcDist a b'' + arcDist b'' c₃ < L by omega)
          rwa [h1] at h2
        have hab''_le : arcDist a b'' ≤ arcDist a b' :=
          le_of_lt (lt_trans (hab''.symm ▸ hc₂_lt_d₂)
            (hab'.symm ▸ Nat.lt_add_of_pos_right (Nat.sub_pos_of_lt hc₁_gt_m)))
        have hc₃_lo : 2 < arcDist a c₃ :=
          calc 2 < c₂.val := hc₂_gt2
            _ = arcDist a b'' := hab''.symm
            _ < arcDist a b'' + arcDist b'' c₃ := Nat.lt_add_of_pos_right hc₃_pos
            _ = arcDist a c₃ := hc₃_val.symm
        have hc₃_hi : arcDist a c₃ < 2 + arcDist x y :=
          calc arcDist a c₃ = arcDist a b'' + arcDist b'' c₃ := hc₃_val
            _ < arcDist a b'' + arcDist b'' b' := Nat.add_lt_add_left hc₃_lt _
            _ = arcDist a b' := by rw [hb''b', Nat.add_sub_of_le hab''_le]
            _ = d₂ + (c₁.val - m) := hab'
            _ < d₂ + arcDist b y := Nat.add_lt_add_left
                (Nat.sub_lt_left_of_lt_add (le_of_lt hc₁_gt_m) hc₁_lt_y₁) _
            _ = 2 + arcDist x y := by rw [hby, Nat.add_sub_of_le (le_of_lt hd₂_range.2)]
        rcases (hcorn c₃).mp hc₃_corn with hc₃ | hc₃ | hc₃
        · rw [hc₃, hax] at hc₃_lo; exact Nat.lt_irrefl _ hc₃_lo
        · rw [hc₃, hay] at hc₃_hi; exact Nat.lt_irrefl _ hc₃_hi
        · rw [hc₃, haz] at hc₃_lo; exact Nat.not_lt_of_ge (Nat.le_succ 1) hc₃_lo

/-- **Empty Boundary Triangle Theorem**: every area-minimal medial lens `R` contains a triangular
medial face `T ∈ R` (`medialFaceSize M T = 3`) incident to at least one face inside `R` and at
least one face outside `R`. -/
theorem exists_empty_boundary_triangle (M : PolyhedralMap D)
    {R : Finset (M.Vert ⊕ M.Face)} (hR : IsLens M R)
    (hRmin : ∀ R' : Finset (M.Vert ⊕ M.Face), IsLens M R' → R.card ≤ R'.card) :
    ∃ T ∈ R, medialFaceSize M T = 3 ∧
      (∃ p : D × Bool, medialFaceOf M p = T ∧ medialFaceOf M (medialInv M p) ∈ R) ∧
      (∃ q : D × Bool, medialFaceOf M q = T ∧ medialFaceOf M (medialInv M q) ∉ R) := by
  classical
  have hex : ∃ n : ℕ, ∃ Δ : Finset (M.Vert ⊕ M.Face), IsPinnedTri M R Δ ∧ Δ.card = n := by
    obtain ⟨Δ, hΔ⟩ := exists_pinnedTri_of_minimal_lens M hR hRmin
    exact ⟨Δ.card, Δ, hΔ, rfl⟩
  obtain ⟨Δ, hΔ, hΔcard⟩ := Nat.find_spec hex
  have hΔmin : ∀ Δ' : Finset (M.Vert ⊕ M.Face), IsPinnedTri M R Δ' → Δ.card ≤ Δ'.card :=
    fun Δ' hΔ' ↦ by rw [hΔcard]; exact Nat.find_min' hex ⟨Δ', hΔ', rfl⟩
  have hΔ_conv : IsConvexDisk M Δ := hΔ.1
  have hΔR : Δ ⊆ R := hΔ.2.1
  obtain ⟨γ, hγ, hγ_sides, hγ_out, hγ_corn, iout, hiout⟩ :=
    pinnedTri_length_three_of_minimal M hRmin hΔ hΔmin
  obtain ⟨_, hγ_turns, _, _⟩ :=
    boundary_cycle_props_of_isConvexDisk M hΔ_conv hγ hγ_sides hγ_out
  have hfr : ∀ i : Fin 3, medialFaceRot M (γ i) = γ (cyclePrev i) := fun i ↦ by
    have h3 := (hγ_turns i).1.mp (hγ_corn i)
    rw [medialFaceRot_eq, h3, medialRot_apply_cube, medialInv_apply_self]
  have hrot : ∀ i : Fin 3, medialRot M (γ i) = medialInv M (γ (cyclePrev i)) := fun i ↦ by
    have h3 := (hγ_turns i).1.mp (hγ_corn i)
    rw [h3, medialRot_apply_cube]
  have hcp0 : cyclePrev (0 : Fin 3) = 2 := Fin.ext (by rw [cyclePrev_val]; decide)
  have hcp1 : cyclePrev (1 : Fin 3) = 0 := Fin.ext (by rw [cyclePrev_val]; decide)
  have hcp2 : cyclePrev (2 : Fin 3) = 1 := Fin.ext (by rw [cyclePrev_val]; decide)
  set T := medialFaceOf M (γ 0)
  have hT_R : T ∈ R := hΔR (hγ_sides 0).1
  have hT2 : medialFaceOf M (γ 2) = T := by
    rw [← hcp0, ← hfr 0, medialFaceOf_faceRot]
  have hT1 : medialFaceOf M (γ 1) = T := by
    rw [← hcp2, ← hfr 2, medialFaceOf_faceRot, hT2]
  have hT_face : ∀ i : Fin 3, medialFaceOf M (γ i) = T := fun i ↦ by
    fin_cases i
    · exact rfl
    · exact hT1
    · exact hT2
  have hset : ({q : D × Bool | medialFaceOf M q = T} : Set (D × Bool)) = {γ 0, γ 1, γ 2} := by
    ext q
    simp only [Set.mem_ofPred, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hq
      obtain ⟨k, hk⟩ := sameCycle_iff_exists_nat_pow.mp ((medialFaceOf_eq_iff M).mp hq.symm)
      rw [← hk]
      clear hq hk q
      induction k with
      | zero => left; rfl
      | succ k ih =>
        rw [pow_succ', Perm.mul_apply]
        rcases ih with h | h | h
        · rw [h, hfr 0, hcp0]; right; right; rfl
        · rw [h, hfr 1, hcp1]; left; rfl
        · rw [h, hfr 2, hcp2]; right; left; rfl
    · rintro (rfl | rfl | rfl)
      · exact hT_face 0
      · exact hT_face 1
      · exact hT_face 2
  have hγ_inj : Function.Injective γ :=
    fun i j h ↦ hγ.2.1 (congrArg (dartVertMk (medialRot M)) h)
  have hT_size : medialFaceSize M T = 3 := by
    rw [← card_medialFace_darts, hset, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
      Set.ncard_singleton]
    · simp [hγ_inj.ne]
    · simp [hγ_inj.ne]
  have hin : ∃ p : D × Bool, medialFaceOf M p = T ∧ medialFaceOf M (medialInv M p) ∈ R := by
    by_contra hno
    push Not at hno
    have hcornR : ∀ i : Fin 3, IsMedCorner M R (dartVertMk (medialRot M) (γ i)) := fun i ↦ by
      have hp0 : medialFaceOf M (γ i) ∈ R := by rw [hT_face i]; exact hT_R
      have hp1 : medialFaceOf M (medialRot M (γ i)) ∉ R := by
        rw [hrot i]; exact hno _ (hT_face _)
      have hp3 : medialFaceOf M ((medialRot M ^ 3) (γ i)) ∉ R := by
        rw [medialRot_pow_three, ← medialFaceOf_medialInv]; exact hno _ (hT_face i)
      have hp2 : medialFaceOf M ((medialRot M ^ 2) (γ i)) ∉ R := fun h2 ↦
        (pinchCount_eq_zero_iff M R).mp hR.2.2.1.2 (dartVertMk (medialRot M) (γ i))
          ⟨γ i, rfl, hp0, hp1, h2, hp3⟩
      exact ⟨γ i, rfl, hp0, hp1, hp2, hp3⟩
    let : Finite (dartVert (medialRot M)) := Quotient.finite _
    have hsub : Set.range (fun i : Fin 3 ↦ dartVertMk (medialRot M) (γ i)) ⊆
        {v : dartVert (medialRot M) | IsMedCorner M R v} := by
      rintro v ⟨i, rfl⟩; exact hcornR i
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_range_of_injective hγ.2.1, Nat.card_eq_fintype_card, Fintype.card_fin] at hle
    have hc2 := hR.2.2.2.1
    rw [cornerCount_def] at hc2
    omega
  exact ⟨T, hT_R, hT_size, hin, γ iout, hT_face iout, hiout⟩

end PolyhedralLens

end SimpleGraph
