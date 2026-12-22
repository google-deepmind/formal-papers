module

public import PaperLib.Combinatorics.StructuralDecomposition.PolyhedralDisk

/-!
# Geodesic Ray Shooting, Teardrop Elimination, and Convex Chord Splitting

Develops the straight-geodesic (`medialStep`) ray-shooting engine on the $4$-regular medial map
$\mathrm{Med}(M)$ of a `PolyhedralMap` $M$:

- `isLens_of_isConvexDisk_cornerCount_le_two`: every convex medial disk with at most $2$ corners
  is a medial lens (`IsLens`).
- `IsTeardrop` and `exists_lens_subset_of_teardrop`: strong-induction elimination of any
  $1$-reflex teardrop into a contained medial lens.
- `shoot_ray_splits_convex`: master chord-splitting theorem inside an area-minimal medial lens,
  partitioning any convex sub-disk `U ⊆ R` along a straight chord from any straight boundary
  vertex `a` into two disjoint convex sub-disks `U₁, U₂ ⊂ U` whose boundary arcs strictly
  separate the corners of `U`.
-/

@[expose] public section

namespace SimpleGraph

section PolyhedralChord

open Equiv Equiv.Perm TauCeti

variable {D : Type} [Fintype D]

/-! ### 1. Local Rotation Helpers and Single-Corner / Convex-Cycle Utilities -/

private theorem medialStep_eq (M : PolyhedralMap D) (p : D × Bool) :
    medialStep M p = (medialRot M ^ 2) (medialInv M p) := rfl

private theorem medialRot_pow_four_apply (M : PolyhedralMap D) (p : D × Bool) :
    (medialRot M ^ 4) p = p := by
  rw [medialRot_pow_four, Perm.one_apply]

private theorem medialRot_sq_sq_apply (M : PolyhedralMap D) (p : D × Bool) :
    (medialRot M ^ 2) ((medialRot M ^ 2) p) = p := by
  rw [← Perm.mul_apply, ← pow_add, show (2 : ℕ) + 2 = 4 from rfl, medialRot_pow_four_apply]

private theorem medialRot_cube_apply (M : PolyhedralMap D) (p : D × Bool) :
    (medialRot M ^ 3) (medialRot M p) = p := by
  rw [← Perm.mul_apply, ← pow_succ, medialRot_pow_four_apply]

private theorem medialRot_apply_cube (M : PolyhedralMap D) (p : D × Bool) :
    medialRot M ((medialRot M ^ 3) p) = p := by
  rw [← Perm.mul_apply, ← pow_succ', medialRot_pow_four_apply]

private theorem medialRot_cube_cube (M : PolyhedralMap D) (p : D × Bool) :
    (medialRot M ^ 3) ((medialRot M ^ 3) p) = (medialRot M ^ 2) p := by
  rw [← Perm.mul_apply, ← pow_add, show (3 : ℕ) + 3 = 2 + 4 from rfl, pow_add, Perm.mul_apply,
    medialRot_pow_four_apply]

private theorem medialRot_apply_sq (M : PolyhedralMap D) (p : D × Bool) :
    medialRot M ((medialRot M ^ 2) p) = (medialRot M ^ 3) p := by
  rw [← Perm.mul_apply, ← pow_succ']

private theorem medialFaceOf_inv_eq_cube (M : PolyhedralMap D) (p : D × Bool) :
    medialFaceOf M (medialInv M p) = medialFaceOf M ((medialRot M ^ 3) p) := by
  rw [medialFaceOf_medialInv, ← medialRot_pow_three]

private theorem not_isMedReflex_of_straight (M : PolyhedralMap D)
    {U : Finset (M.Vert ⊕ M.Face)} {v : dartVert (medialRot M)}
    (hs : IsMedStraight M U v) : ¬ IsMedReflex M U v := by
  rcases hs with ⟨p, rfl, hp0, hp1, hp2, hp3⟩
  rw [(medVert_char_pred M U p).2.2.2]; tauto

private theorem not_isMedReflex_of_corner (M : PolyhedralMap D)
    {U : Finset (M.Vert ⊕ M.Face)} {v : dartVert (medialRot M)}
    (hc : IsMedCorner M U v) : ¬ IsMedReflex M U v := by
  rcases hc with ⟨p, rfl, hp0, hp1, hp2, hp3⟩
  rw [(medVert_char_pred M U p).2.2.2]; tauto

private theorem not_isMedCorner_of_straight (M : PolyhedralMap D)
    {U : Finset (M.Vert ⊕ M.Face)} {v : dartVert (medialRot M)}
    (hs : IsMedStraight M U v) : ¬ IsMedCorner M U v := by
  rcases hs with ⟨p, rfl, hp0, hp1, hp2, hp3⟩
  rw [(medVert_char_pred M U p).1]; tauto

private theorem not_isMedCorner_of_two_adj (M : PolyhedralMap D)
    {U : Finset (M.Vert ⊕ M.Face)} {p : D × Bool}
    (hp0 : medialFaceOf M p ∈ U) (hp3 : medialFaceOf M ((medialRot M ^ 3) p) ∈ U) :
    ¬ IsMedCorner M U (dartVertMk (medialRot M) p) := by
  rw [(medVert_char_pred M U p).1]; tauto

private theorem not_cr_of_int_or_ext (M : PolyhedralMap D)
    {U : Finset (M.Vert ⊕ M.Face)} {v : dartVert (medialRot M)}
    (hv : IsMedInterior M U v ∨ IsMedExterior M U v) :
    ¬ IsMedCorner M U v ∧ ¬ IsMedReflex M U v := by
  obtain ⟨p, rfl⟩ := dartVert_exists_rep (medialRot M) v
  have hchar := medVert_char_pred M U p
  rcases hv with hint | hext
  · have h4 := (isMedInterior_iff_four M U p).mp hint
    rw [hchar.1, hchar.2.2.2]; constructor <;> tauto
  · have h4 := (isMedExterior_iff_four M U p).mp hext
    rw [hchar.1, hchar.2.2.2]; constructor <;> tauto

private theorem isConvexDisk_of_simple_cycle_no_right (M : PolyhedralMap D)
    {L : ℕ} {γ : Fin L → D × Bool} {W : Finset (M.Vert ⊕ M.Face)}
    (hW_ne : W.Nonempty) (hW_prop : W ≠ medAllFaces M)
    (hW_vout : ∀ v : dartVert (medialRot M),
      (∀ i : Fin L, dartVertMk (medialRot M) (γ i) ≠ v) →
        IsMedInterior M W v ∨ IsMedExterior M W v)
    (hW_turns : ∀ i : Fin L,
      let q := medialInv M (γ (cyclePrev i))
      (γ i = (medialRot M ^ 3) q → IsMedCorner M W (dartVertMk (medialRot M) (γ i))) ∧
      (γ i = (medialRot M ^ 2) q → IsMedStraight M W (dartVertMk (medialRot M) (γ i))) ∧
      (γ i = medialRot M q → IsMedReflex M W (dartVertMk (medialRot M) (γ i))))
    (hW_pinch : pinchCount M W = 0) (hW_bd : boundaryCycleCount M W = 1)
    (hno_right : ∀ i : Fin L,
      γ i = (medialRot M ^ 2) (medialInv M (γ (cyclePrev i))) ∨
      γ i = (medialRot M ^ 3) (medialInv M (γ (cyclePrev i)))) :
    IsConvexDisk M W := by
  have href : reflexCount M W = 0 := by
    rw [reflexCount_eq_zero_iff]
    intro v
    by_cases hex : ∃ i : Fin L, dartVertMk (medialRot M) (γ i) = v
    · obtain ⟨i, rfl⟩ := hex
      rcases hno_right i with h2 | h3
      · exact not_isMedReflex_of_straight M ((hW_turns i).2.1 h2)
      · exact not_isMedReflex_of_corner M ((hW_turns i).1 h3)
    · push Not at hex
      exact (not_cr_of_int_or_ext M (hW_vout v hex)).2
  exact ⟨hW_ne, hW_prop, ⟨href, hW_pinch⟩, hW_bd⟩

/-- Every convex medial disk with at most $2$ convex corners is a medial lens. -/
theorem isLens_of_isConvexDisk_cornerCount_le_two (M : PolyhedralMap D)
    {U : Finset (M.Vert ⊕ M.Face)} (hU : IsConvexDisk M U) (hc : cornerCount M U ≤ 2) :
    IsLens M U := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hχ, _⟩ := exists_boundary_cycle_of_isConvexDisk M hU
  have hgb := discrete_gauss_bonnet M U
  rw [hχ, hU.2.2.1.1, hU.2.2.1.2] at hgb
  exact ⟨hU.1, hU.2.1, hU.2.2.1, hc, by omega⟩

private theorem isLens_of_simple_cycle_single_corner (M : PolyhedralMap D)
    {L : ℕ} {γ : Fin L → D × Bool} {W : Finset (M.Vert ⊕ M.Face)}
    (hγ : IsMedialSimpleCycle M γ) (k₀ : Fin L)
    (hW_ne : W.Nonempty) (hW_prop : W ≠ medAllFaces M)
    (hW_sides : ∀ i : Fin L,
      medialFaceOf M (γ i) ∈ W ∧ medialFaceOf M (medialInv M (γ i)) ∉ W)
    (hW_out : ∀ p : D × Bool, (∀ i : Fin L, p ≠ γ i ∧ p ≠ medialInv M (γ i)) →
      (medialFaceOf M p ∈ W ↔ medialFaceOf M (medialInv M p) ∈ W))
    (hW_vout : ∀ v : dartVert (medialRot M),
      (∀ i : Fin L, dartVertMk (medialRot M) (γ i) ≠ v) →
        IsMedInterior M W v ∨ IsMedExterior M W v)
    (hW_turns : ∀ i : Fin L,
      let q := medialInv M (γ (cyclePrev i))
      (γ i = (medialRot M ^ 3) q → IsMedCorner M W (dartVertMk (medialRot M) (γ i))) ∧
      (γ i = (medialRot M ^ 2) q → IsMedStraight M W (dartVertMk (medialRot M) (γ i))) ∧
      (γ i = medialRot M q → IsMedReflex M W (dartVertMk (medialRot M) (γ i))))
    (hW_pinch : pinchCount M W = 0) (hW_bd : boundaryCycleCount M W = 1)
    (hstr : ∀ i : Fin L, i ≠ k₀ →
      γ i = (medialRot M ^ 2) (medialInv M (γ (cyclePrev i))))
    (hk₀ : γ k₀ = (medialRot M ^ 2) (medialInv M (γ (cyclePrev k₀))) ∨
      γ k₀ = (medialRot M ^ 3) (medialInv M (γ (cyclePrev k₀)))) :
    IsLens M W := by
  have hconv : IsConvexDisk M W :=
    isConvexDisk_of_simple_cycle_no_right M hW_ne hW_prop hW_vout hW_turns hW_pinch hW_bd
      fun i ↦ if hi : i = k₀ then hi ▸ hk₀ else Or.inl (hstr i hi)
  have hcov := (boundary_cycle_props_of_isConvexDisk M hconv hγ hW_sides hW_out).2.2.1
  have hcorn : cornerCount M W ≤ 2 := by
    rw [cornerCount_eq_ncard_cycle M hγ hcov]
    have hsub : ({i : Fin L | IsMedCorner M W (dartVertMk (medialRot M) (γ i))} : Set (Fin L)) ⊆
        {k₀} := by
      intro i hi
      by_contra hne
      exact not_isMedCorner_of_straight M ((hW_turns i).2.1 (hstr i hne)) hi
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by rw [Set.ncard_singleton]; omega)
  exact isLens_of_isConvexDisk_cornerCount_le_two M hconv hcorn

private theorem faces_around_straight (M : PolyhedralMap D)
    {U : Finset (M.Vert ⊕ M.Face)} {L : ℕ} {γ : Fin L → D × Bool}
    (hγ_sides : ∀ i : Fin L,
      medialFaceOf M (γ i) ∈ U ∧ medialFaceOf M (medialInv M (γ i)) ∉ U)
    {i : Fin L}
    (hstr : γ i = (medialRot M ^ 2) (medialInv M (γ (cyclePrev i)))) :
    medialFaceOf M (γ i) ∈ U ∧
    medialFaceOf M (medialRot M (γ i)) ∈ U ∧
    medialFaceOf M ((medialRot M ^ 2) (γ i)) ∉ U ∧
    medialFaceOf M ((medialRot M ^ 3) (γ i)) ∉ U := by
  set q := medialInv M (γ (cyclePrev i))
  have h0 : medialFaceOf M (γ i) ∈ U := (hγ_sides i).1
  have h3 : medialFaceOf M ((medialRot M ^ 3) (γ i)) ∉ U := by
    rw [← medialFaceOf_inv_eq_cube]; exact (hγ_sides i).2
  have h2 : medialFaceOf M ((medialRot M ^ 2) (γ i)) ∉ U := by
    rw [hstr, medialRot_sq_sq_apply]; exact (hγ_sides (cyclePrev i)).2
  have h1 : medialFaceOf M (medialRot M (γ i)) ∈ U := by
    rw [hstr, medialRot_apply_sq, ← medialFaceOf_inv_eq_cube, medialInv_apply_self]
    exact (hγ_sides (cyclePrev i)).1
  exact ⟨h0, h1, h2, h3⟩

private theorem unique_interior_dart_at_straight (M : PolyhedralMap D)
    {U : Finset (M.Vert ⊕ M.Face)} {L : ℕ} {γ : Fin L → D × Bool}
    (hγ_sides : ∀ i : Fin L,
      medialFaceOf M (γ i) ∈ U ∧ medialFaceOf M (medialInv M (γ i)) ∉ U)
    {i : Fin L}
    (hstr : γ i = (medialRot M ^ 2) (medialInv M (γ (cyclePrev i))))
    {r : D × Bool} (hrv : dartVertMk (medialRot M) r = dartVertMk (medialRot M) (γ i))
    (hr0 : medialFaceOf M r ∈ U) (hr3 : medialFaceOf M ((medialRot M ^ 3) r) ∈ U) :
    r = medialRot M (γ i) := by
  obtain ⟨_, _, h2, h3⟩ := faces_around_straight M hγ_sides hstr
  have hsc : (medialRot M).SameCycle (γ i) r := dartVertMk_eq_iff.mp hrv.symm
  rcases (medialRot_orbit_eq M (γ i) r).mp hsc with rfl | rfl | rfl | rfl
  · exact absurd hr3 h3
  · rfl
  · exact absurd hr0 h2
  · exact absurd hr0 h3

/-! ### 2. Teardrops and the Unified Ray-Shooting Engine -/

/-- A **teardrop** is a nonempty proper medial face region `T` with connected complement bounded
on its left by a simple medial cycle `γ` that is straight at every `i ≠ 0` and turns right
(reflex) at `i = 0`. -/
def IsTeardrop (M : PolyhedralMap D) (T : Finset (M.Vert ⊕ M.Face)) : Prop :=
  T.Nonempty ∧ T ≠ medAllFaces M ∧ componentCount M (medCompl M T) = 1 ∧
    ∃ (L : ℕ) (γ : Fin L → D × Bool),
      IsMedialSimpleCycle M γ ∧
      (∀ i : Fin L, medialFaceOf M (γ i) ∈ T ∧ medialFaceOf M (medialInv M (γ i)) ∉ T) ∧
      (∀ p : D × Bool, (∀ i : Fin L, p ≠ γ i ∧ p ≠ medialInv M (γ i)) →
        (medialFaceOf M p ∈ T ↔ medialFaceOf M (medialInv M p) ∈ T)) ∧
      (∀ v : dartVert (medialRot M),
        (∀ i : Fin L, dartVertMk (medialRot M) (γ i) ≠ v) →
          IsMedInterior M T v ∨ IsMedExterior M T v) ∧
      (∀ i : Fin L, i.val ≠ 0 →
        γ i = (medialRot M ^ 2) (medialInv M (γ (cyclePrev i)))) ∧
      (∀ i : Fin L, i.val = 0 →
        γ i = medialRot M (medialInv M (γ (cyclePrev i))))

private theorem exists_notMem_of_ne_medAllFaces (M : PolyhedralMap D)
    {U : Finset (M.Vert ⊕ M.Face)} (hU : U ≠ medAllFaces M) :
    ∃ f : M.Vert ⊕ M.Face, f ∉ U := by
  by_contra hall
  push Not at hall
  apply hU
  ext f
  simp only [mem_medAllFaces, iff_true]
  exact hall f

private theorem exists_lens_or_teardrop_of_interior_loop (M : PolyhedralMap D)
    {U : Finset (M.Vert ⊕ M.Face)} (hU_prop : U ≠ medAllFaces M)
    (hcompC : componentCount M (medCompl M U) = 1)
    {L : ℕ} {γ : Fin L → D × Bool} (hγ : IsMedialSimpleCycle M γ)
    (hγ_in : ∀ i : Fin L,
      medialFaceOf M (γ i) ∈ U ∧ medialFaceOf M (medialInv M (γ i)) ∈ U)
    (hγ_str : ∀ i : Fin L, i.val ≠ 0 →
      γ i = (medialRot M ^ 2) (medialInv M (γ (cyclePrev i)))) :
    ∃ S : Finset (M.Vert ⊕ M.Face),
      S ⊆ U ∧ S.card < U.card ∧ (IsLens M S ∨ IsTeardrop M S) := by
  have hLpos : 0 < L := by have := hγ.1; omega
  obtain ⟨f₀, hf₀U⟩ := exists_notMem_of_ne_medAllFaces M hU_prop
  -- Orient `γ` so that `f₀` lies outside its left region `S`.
  have horient : ∃ γ' : Fin L → D × Bool,
      IsMedialSimpleCycle M γ' ∧
      (∀ i : Fin L, medialFaceOf M (γ' i) ∈ U ∧ medialFaceOf M (medialInv M (γ' i)) ∈ U) ∧
      (∀ i : Fin L, i.val ≠ 0 →
        γ' i = (medialRot M ^ 2) (medialInv M (γ' (cyclePrev i)))) ∧
      ∃ S : Finset (M.Vert ⊕ M.Face),
        S.Nonempty ∧ S ≠ medAllFaces M ∧ f₀ ∉ S ∧
        (∀ i : Fin L, medialFaceOf M (γ' i) ∈ S ∧ medialFaceOf M (medialInv M (γ' i)) ∉ S) ∧
        (∀ p : D × Bool, (∀ i : Fin L, p ≠ γ' i ∧ p ≠ medialInv M (γ' i)) →
          (medialFaceOf M p ∈ S ↔ medialFaceOf M (medialInv M p) ∈ S)) ∧
        (∀ v : dartVert (medialRot M),
          (∀ i : Fin L, dartVertMk (medialRot M) (γ' i) ≠ v) →
            IsMedInterior M S v ∨ IsMedExterior M S v) ∧
        (∀ i : Fin L,
          let q := medialInv M (γ' (cyclePrev i))
          (γ' i = (medialRot M ^ 3) q → IsMedCorner M S (dartVertMk (medialRot M) (γ' i))) ∧
          (γ' i = (medialRot M ^ 2) q → IsMedStraight M S (dartVertMk (medialRot M) (γ' i))) ∧
          (γ' i = medialRot M q → IsMedReflex M S (dartVertMk (medialRot M) (γ' i)))) ∧
        pinchCount M S = 0 ∧ boundaryCycleCount M S = 1 ∧
        componentCount M (medCompl M S) = 1 := by
    obtain ⟨S₀, hS₀_ne, hS₀_prop, hS₀_sides, hS₀_out, hS₀_vout, hS₀_turns, hS₀_pinch,
      _, hS₀_bd, _, hS₀_compC, _, _⟩ := simple_cycle_separates_medial M hγ
    by_cases hf₀S : f₀ ∉ S₀
    · exact ⟨γ, hγ, hγ_in, hγ_str, S₀, hS₀_ne, hS₀_prop, hf₀S, hS₀_sides, hS₀_out,
        hS₀_vout, hS₀_turns, hS₀_pinch, hS₀_bd, hS₀_compC⟩
    · push Not at hf₀S
      obtain ⟨hγ'_cyc, _, hγ'_prev⟩ := isMedialSimpleCycle_cycleRev0 M hγ
      have hγ'_apply : ∀ i : Fin L,
          cycleRev0 M γ i = medialInv M (γ (cyclePrev ⟨(L - i.val) % L, Nat.mod_lt _ hLpos⟩)) :=
        fun _ ↦ rfl
      have hγ'_in : ∀ i : Fin L,
          medialFaceOf M (cycleRev0 M γ i) ∈ U ∧
            medialFaceOf M (medialInv M (cycleRev0 M γ i)) ∈ U := fun i ↦ by
        rw [hγ'_apply i, medialInv_apply_self]
        exact ⟨(hγ_in _).2, (hγ_in _).1⟩
      have hγ'_str : ∀ i : Fin L, i.val ≠ 0 →
          cycleRev0 M γ i = (medialRot M ^ 2) (medialInv M (cycleRev0 M γ (cyclePrev i))) := by
        intro i hi0
        set k : Fin L := ⟨(L - i.val) % L, Nat.mod_lt _ hLpos⟩
        have hk0 : k.val ≠ 0 := by
          dsimp only [k]
          have hi := i.isLt
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [hγ'_prev i, medialInv_apply_self, hγ'_apply i]
        have hstep := hγ_str k hk0
        have hrot := congrArg (fun x ↦ (medialRot M ^ 2) x) hstep
        rw [medialRot_sq_sq_apply] at hrot
        exact hrot.symm
      obtain ⟨S₁, hS₁_ne, hS₁_prop, hS₁_sides, hS₁_out, hS₁_vout, hS₁_turns, hS₁_pinch,
        _, hS₁_bd, _, hS₁_compC, _, _⟩ := simple_cycle_separates_medial M hγ'_cyc
      have hC_sides : ∀ i : Fin L,
          medialFaceOf M (cycleRev0 M γ i) ∈ medCompl M S₀ ∧
            medialFaceOf M (medialInv M (cycleRev0 M γ i)) ∉ medCompl M S₀ := fun i ↦ by
        rw [mem_medCompl, mem_medCompl, hγ'_apply i, medialInv_apply_self]
        exact ⟨(hS₀_sides _).2, not_not.mpr (hS₀_sides _).1⟩
      have hC_out : ∀ p : D × Bool,
          (∀ i : Fin L, p ≠ cycleRev0 M γ i ∧ p ≠ medialInv M (cycleRev0 M γ i)) →
          (medialFaceOf M p ∈ medCompl M S₀ ↔
            medialFaceOf M (medialInv M p) ∈ medCompl M S₀) := fun p hp ↦ by
        rw [mem_medCompl, mem_medCompl]
        apply not_congr
        apply hS₀_out p
        intro j
        set k : Fin L := ⟨(L - (cycleNext j).val) % L, Nat.mod_lt _ hLpos⟩
        have hprev_k : cyclePrev ⟨(L - k.val) % L, Nat.mod_lt _ hLpos⟩ = j := by
          have hkk : (L - k.val) % L = (cycleNext j).val := by
            have hn := (cycleNext j).isLt
            by_cases hn0 : (cycleNext j).val = 0
            · have hk0 : k.val = 0 := by
                dsimp only [k]; rw [hn0, Nat.sub_zero, Nat.mod_self]
              rw [hk0, Nat.sub_zero, Nat.mod_self, hn0]
            · have hk_val : k.val = L - (cycleNext j).val := Nat.mod_eq_of_lt (by omega)
              rw [hk_val, show L - (L - (cycleNext j).val) = (cycleNext j).val by omega,
                Nat.mod_eq_of_lt hn]
          have hfin : (⟨(L - k.val) % L, Nat.mod_lt _ hLpos⟩ : Fin L) = cycleNext j := Fin.ext hkk
          rw [hfin, cyclePrev_cycleNext]
        have hEqk : cycleRev0 M γ k = medialInv M (γ j) := by
          rw [hγ'_apply k, hprev_k]
        have hpk := hp k
        rw [hEqk, medialInv_apply_self] at hpk
        exact ⟨hpk.2, hpk.1⟩
      have hS₁_eq : S₁ = medCompl M S₀ :=
        eq_of_same_boundary_cycle M hLpos hS₁_sides hS₁_out hC_sides hC_out
      have hf₀S₁ : f₀ ∉ S₁ := by
        rw [hS₁_eq, mem_medCompl]; exact not_not.mpr hf₀S
      exact ⟨cycleRev0 M γ, hγ'_cyc, hγ'_in, hγ'_str, S₁, hS₁_ne, hS₁_prop, hf₀S₁, hS₁_sides,
        hS₁_out, hS₁_vout, hS₁_turns, hS₁_pinch, hS₁_bd, hS₁_compC⟩
  obtain ⟨γ', hγ', hγ'_in, hγ'_str, S, hS_ne, hS_prop, hf₀S, hS_sides, hS_out, hS_vout,
    hS_turns, hS_pinch, hS_bd, hS_compC⟩ := horient
  have hS_sub : S ⊆ U :=
    region_subset_of_cycle_edges_in M hcompC hS_out (fun i ↦ Or.inl (hγ'_in i).1)
      ⟨f₀, hf₀U, hf₀S⟩
  have hS_lt : S.card < U.card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hS_sub, fun hEq ↦ ?_⟩
    have h1 := (hγ'_in ⟨0, hLpos⟩).2
    rw [← hEq] at h1
    exact (hS_sides ⟨0, hLpos⟩).2 h1
  set i₀ : Fin L := ⟨0, hLpos⟩
  set q₀ := medialInv M (γ' (cyclePrev i₀))
  have hsc : (medialRot M).SameCycle q₀ (γ' i₀) :=
    dartVertMk_eq_iff.mp (by rw [hγ'.2.2 (cyclePrev i₀), cycleNext_cyclePrev])
  have hne0 : γ' i₀ ≠ q₀ := hγ'.ne_inv i₀ (cyclePrev i₀)
  rcases (medialRot_orbit_eq M q₀ (γ' i₀)).mp hsc with h0 | h1 | h2 | h3
  · exact absurd h0 hne0
  · refine ⟨S, hS_sub, hS_lt, Or.inr ⟨hS_ne, hS_prop, hS_compC, L, γ', hγ', hS_sides, hS_out,
      hS_vout, hγ'_str, fun i hi ↦ ?_⟩⟩
    have hii₀ : i = i₀ := Fin.ext hi
    rw [hii₀]; exact h1
  · refine ⟨S, hS_sub, hS_lt, Or.inl ?_⟩
    exact isLens_of_simple_cycle_single_corner M hγ' i₀ hS_ne hS_prop hS_sides hS_out
      hS_vout hS_turns hS_pinch hS_bd (fun i hne ↦ hγ'_str i (Fin.val_ne_of_ne hne)) (Or.inl h2)
  · refine ⟨S, hS_sub, hS_lt, Or.inl ?_⟩
    exact isLens_of_simple_cycle_single_corner M hγ' i₀ hS_ne hS_prop hS_sides hS_out
      hS_vout hS_turns hS_pinch hS_bd (fun i hne ↦ hγ'_str i (Fin.val_ne_of_ne hne)) (Or.inr h3)

/-- Any simple straight-stepped medial loop has length at least $3$. -/
theorem three_le_of_straight_loop (M : PolyhedralMap D)
    {L : ℕ} (hL : 0 < L) {γ : Fin L → D × Bool}
    (hstep : ∀ i : Fin L, dartVertMk (medialRot M) (medialInv M (γ i)) =
      dartVertMk (medialRot M) (γ (cycleNext i)))
    (hstep_lt : ∀ i : Fin L, i.val + 1 < L → γ (cycleNext i) = medialStep M (γ i)) :
    3 ≤ L := by
  by_contra hlt3
  have hcases : L = 1 ∨ L = 2 := by omega
  rcases hcases with h1 | h2
  · have h0 := hstep (⟨0, by omega⟩ : Fin L)
    have hn0 : cycleNext (⟨0, by omega⟩ : Fin L) = ⟨0, by omega⟩ :=
      Fin.ext (by rw [cycleNext_val]; dsimp only; rw [h1])
    rw [hn0] at h0
    exact medial_no_loops M _ (dartVertMk_eq_iff.mp h0.symm)
  · have h0 := hstep (⟨0, by omega⟩ : Fin L)
    have h1 := hstep (⟨1, by omega⟩ : Fin L)
    have hn0 : cycleNext (⟨0, by omega⟩ : Fin L) = ⟨1, by omega⟩ :=
      Fin.ext (by rw [cycleNext_val]; dsimp only; rw [h2])
    have hn1 : cycleNext (⟨1, by omega⟩ : Fin L) = ⟨0, by omega⟩ :=
      Fin.ext (by rw [cycleNext_val]; dsimp only; rw [h2])
    rw [hn0] at h0; rw [hn1] at h1
    have hpar := medial_no_parallel M (dartVertMk_eq_iff.mp h0)
      (by rw [medialInv_apply_self]; exact dartVertMk_eq_iff.mp h1.symm)
    have hms : γ ⟨1, by omega⟩ = medialStep M (γ ⟨0, by omega⟩) := by
      rw [← hn0]; exact hstep_lt ⟨0, by omega⟩ (show 0 + 1 < L by omega)
    rw [hms] at hpar
    exact medialStep_not_sameCycle_inv M (γ ⟨0, by omega⟩) ⟨1, by simpa using hpar.symm⟩

/-- Every nonzero index along a `medialStep`-advanced loop satisfies the straight-turn identity. -/
theorem straight_of_step_lt (M : PolyhedralMap D)
    {L : ℕ} {γ : Fin L → D × Bool}
    (hstep_lt : ∀ i : Fin L, i.val + 1 < L → γ (cycleNext i) = medialStep M (γ i))
    {i : Fin L} (hi0 : i.val ≠ 0) :
    γ i = (medialRot M ^ 2) (medialInv M (γ (cyclePrev i))) := by
  have hp_lt : (cyclePrev i).val + 1 < L := by
    rw [cyclePrev_val]
    have hi := i.isLt
    have h1 : (i.val + L - 1) % L = i.val - 1 := by
      have h2 : i.val + L - 1 = (i.val - 1) + L := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]; omega
  have h := hstep_lt (cyclePrev i) hp_lt
  rw [cycleNext_cyclePrev] at h
  exact h

private theorem ray_first_hit (M : PolyhedralMap D)
    {U : Finset (M.Vert ⊕ M.Face)} (hU_prop : U ≠ medAllFaces M)
    (hcompC : componentCount M (medCompl M U) = 1)
    {L : ℕ} {γ : Fin L → D × Bool}
    (hγ_vout : ∀ v : dartVert (medialRot M),
      (∀ i : Fin L, dartVertMk (medialRot M) (γ i) ≠ v) →
        IsMedInterior M U v ∨ IsMedExterior M U v)
    (a : Fin L) (p₀ : D × Bool)
    (hp₀_v : dartVertMk (medialRot M) p₀ = dartVertMk (medialRot M) (γ a))
    (hp₀_in : medialFaceOf M p₀ ∈ U ∧ medialFaceOf M (medialInv M p₀) ∈ U) :
    (∃ (m : ℕ) (_ : 1 ≤ m) (b : Fin L),
      let σ : Fin m → D × Bool := fun k ↦ (medialStep M ^ k.val) p₀
      Function.Injective (fun k : Fin m ↦ dartVertMk (medialRot M) (σ k)) ∧
      (∀ k : Fin m, medialFaceOf M (σ k) ∈ U ∧ medialFaceOf M (medialInv M (σ k)) ∈ U) ∧
      (∀ k : Fin m, 0 < k.val → ∀ i : Fin L,
        dartVertMk (medialRot M) (σ k) ≠ dartVertMk (medialRot M) (γ i)) ∧
      (∀ k : Fin m, 0 < k.val → IsMedInterior M U (dartVertMk (medialRot M) (σ k))) ∧
      dartVertMk (medialRot M) (medialInv M (σ ⟨m - 1, by omega⟩)) =
        dartVertMk (medialRot M) (γ b)) ∨
    (∃ S : Finset (M.Vert ⊕ M.Face),
      S ⊆ U ∧ S.card < U.card ∧ (IsLens M S ∨ IsTeardrop M S)) := by
  classical
  let seq (t : ℕ) : D × Bool := (medialStep M ^ t) p₀
  have hseq_succ : ∀ t : ℕ, seq (t + 1) = medialStep M (seq t) := fun t ↦ by
    dsimp only [seq]; rw [pow_succ', Perm.mul_apply]
  have hseq_v : ∀ t : ℕ,
      dartVertMk (medialRot M) (medialInv M (seq t)) =
        dartVertMk (medialRot M) (seq (t + 1)) := fun t ↦ by
    rw [hseq_succ, medialStep_eq]; exact (dartVertMk_pow (medialRot M) 2 _).symm
  have hex : ∃ t : ℕ, 0 < t ∧
      ((∃ b : Fin L, dartVertMk (medialRot M) (seq t) = dartVertMk (medialRot M) (γ b)) ∨
       (∃ s : ℕ, 0 < s ∧ s < t ∧
         dartVertMk (medialRot M) (seq s) = dartVertMk (medialRot M) (seq t))) := by
    refine ⟨orderOf (medialStep M), orderOf_pos _, Or.inl ⟨a, ?_⟩⟩
    dsimp only [seq]; rw [pow_orderOf_eq_one, Perm.one_apply, hp₀_v]
  obtain ⟨hT_pos, hT_hit⟩ := Nat.find_spec hex
  set T : ℕ := Nat.find hex
  have hT_no_bd : ∀ k : ℕ, 0 < k → k < T →
      ∀ i : Fin L, dartVertMk (medialRot M) (seq k) ≠ dartVertMk (medialRot M) (γ i) :=
    fun k hkpos hklt i hEq ↦ Nat.find_min hex hklt ⟨hkpos, Or.inl ⟨i, hEq⟩⟩
  have hT_no_self : ∀ s k : ℕ, 0 < s → s < k → k < T →
      dartVertMk (medialRot M) (seq s) ≠ dartVertMk (medialRot M) (seq k) :=
    fun s k hs hsk hklt hEq ↦ Nat.find_min hex hklt ⟨by omega, Or.inr ⟨s, hs, hsk, hEq⟩⟩
  have hT_inj : Function.Injective (fun k : Fin T ↦ dartVertMk (medialRot M) (seq k.val)) := by
    intro i j hEq
    dsimp only at hEq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · by_cases hi0 : i.val = 0
      · rw [hi0] at hEq
        have hv0 : dartVertMk (medialRot M) (seq 0) = dartVertMk (medialRot M) (γ a) := hp₀_v
        exact hT_no_bd j.val (by omega) j.isLt a (hEq.symm.trans hv0)
      · exact hT_no_self i.val j.val (by omega) hlt j.isLt hEq
    · by_cases hj0 : j.val = 0
      · rw [hj0] at hEq
        have hv0 : dartVertMk (medialRot M) (seq 0) = dartVertMk (medialRot M) (γ a) := hp₀_v
        exact hT_no_bd i.val (by omega) i.isLt a (hEq.trans hv0)
      · exact hT_no_self j.val i.val (by omega) hgt i.isLt hEq.symm
  have hT_in_int : ∀ k : ℕ, k < T →
      (medialFaceOf M (seq k) ∈ U ∧ medialFaceOf M (medialInv M (seq k)) ∈ U) ∧
      (0 < k → IsMedInterior M U (dartVertMk (medialRot M) (seq k))) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨hp₀_in, fun h ↦ absurd h (by omega)⟩
    | succ k ih =>
      intro hkT
      obtain ⟨⟨_, hk_α⟩, _⟩ := ih (by omega)
      have hnot_bd : ∀ i : Fin L,
          dartVertMk (medialRot M) (γ i) ≠ dartVertMk (medialRot M) (seq (k + 1)) :=
        fun i hEq ↦ hT_no_bd (k + 1) (by omega) hkT i hEq.symm
      have hint : IsMedInterior M U (dartVertMk (medialRot M) (seq (k + 1))) := by
        rcases hγ_vout _ hnot_bd with h | hext
        · exact h
        · exact absurd hk_α (hext (medialInv M (seq k)) (hseq_v k))
      refine ⟨⟨hint _ rfl, ?_⟩, fun _ ↦ hint⟩
      rw [medialFaceOf_inv_eq_cube]
      exact hint _ (dartVertMk_pow (medialRot M) 3 _)
  rcases hT_hit with ⟨b, hb⟩ | ⟨s, hspos, hslt, hsEq⟩
  · left
    refine ⟨T, hT_pos, b, hT_inj, fun k ↦ (hT_in_int k.val k.isLt).1,
      fun k hk ↦ hT_no_bd k.val hk k.isLt, fun k hk ↦ (hT_in_int k.val k.isLt).2 hk, ?_⟩
    have h1 := hseq_v (T - 1)
    rw [Nat.sub_add_cancel hT_pos] at h1
    exact h1.trans hb
  · right
    set L' : ℕ := T - s
    have hL'pos : 0 < L' := by omega
    let γL : Fin L' → D × Bool := fun i ↦ seq (s + i.val)
    have hγL_inj : Function.Injective (fun i : Fin L' ↦ dartVertMk (medialRot M) (γL i)) := by
      intro i j hEq
      have hfin := hT_inj (a₁ := ⟨s + i.val, by omega⟩) (a₂ := ⟨s + j.val, by omega⟩) hEq
      have hval := congrArg Fin.val hfin; dsimp only at hval
      exact Fin.ext (by omega)
    have hγL_step_lt : ∀ i : Fin L', i.val + 1 < L' →
        γL (cycleNext i) = medialStep M (γL i) := fun i hi ↦ by
      have hn : (cycleNext i).val = i.val + 1 := by
        rw [cycleNext_val]; exact Nat.mod_eq_of_lt hi
      dsimp only [γL]; rw [hn, ← add_assoc, hseq_succ]
    have hγL_step : ∀ i : Fin L',
        dartVertMk (medialRot M) (medialInv M (γL i)) =
          dartVertMk (medialRot M) (γL (cycleNext i)) := fun i ↦ by
      by_cases hi : i.val + 1 < L'
      · rw [hγL_step_lt i hi, medialStep_eq]
        exact (dartVertMk_pow (medialRot M) 2 _).symm
      · have hlast : i.val + 1 = L' := by omega
        have hn0 : (cycleNext i).val = 0 := by rw [cycleNext_val, hlast, Nat.mod_self]
        have hEq : s + i.val + 1 = T := by omega
        dsimp only [γL]
        rw [hseq_v (s + i.val), hEq, ← hsEq, hn0, add_zero]
    have hL'3 : 3 ≤ L' := three_le_of_straight_loop M hL'pos hγL_step hγL_step_lt
    have hγL_str : ∀ i : Fin L', i.val ≠ 0 →
        γL i = (medialRot M ^ 2) (medialInv M (γL (cyclePrev i))) :=
      fun _ hi0 ↦ straight_of_step_lt M hγL_step_lt hi0
    exact exists_lens_or_teardrop_of_interior_loop M hU_prop hcompC
      ⟨hL'3, hγL_inj, hγL_step⟩ (fun i ↦ (hT_in_int (s + i.val) (by omega)).1) hγL_str

/-! ### 3. Teardrop Elimination -/

/-- Every teardrop contains a medial lens. -/
theorem exists_lens_subset_of_teardrop (M : PolyhedralMap D)
    {T : Finset (M.Vert ⊕ M.Face)} (hT : IsTeardrop M T) :
    ∃ R : Finset (M.Vert ⊕ M.Face), R ⊆ T ∧ IsLens M R := by
  suffices h : ∀ n : ℕ, ∀ T : Finset (M.Vert ⊕ M.Face), T.card = n →
      IsTeardrop M T → ∃ R : Finset (M.Vert ⊕ M.Face), R ⊆ T ∧ IsLens M R from
    h T.card T rfl hT
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T hcard hT
    rcases hT with ⟨_, hT_prop, hT_compC, L, γ, hγ, hγ_sides, hγ_out, hγ_vout, hγ_str, hγ_ref0⟩
    have hLpos : 0 < L := by have := hγ.1; omega
    set i₀ : Fin L := ⟨0, hLpos⟩
    set q₀ := medialInv M (γ (cyclePrev i₀))
    have hγ0 : γ i₀ = medialRot M q₀ := hγ_ref0 i₀ rfl
    set p₀ := (medialRot M ^ 2) q₀
    have hp₀_v : dartVertMk (medialRot M) p₀ = dartVertMk (medialRot M) (γ i₀) := by
      rw [hγ0]
      exact (dartVertMk_pow (medialRot M) 2 q₀).trans (dartVertMk_apply (medialRot M) q₀).symm
    have hq₀_notT : medialFaceOf M q₀ ∉ T := (hγ_sides (cyclePrev i₀)).2
    have hρ3q₀_inT : medialFaceOf M ((medialRot M ^ 3) q₀) ∈ T := by
      rw [← medialFaceOf_inv_eq_cube, medialInv_apply_self]
      exact (hγ_sides (cyclePrev i₀)).1
    have hp₀_α_inT : medialFaceOf M (medialInv M p₀) ∈ T := by
      rw [medialFaceOf_inv_eq_cube]
      have h1 : (medialRot M ^ 3) p₀ = medialRot M q₀ := by
        dsimp only [p₀]
        rw [← Perm.mul_apply, ← pow_add, show (3 : ℕ) + 2 = 1 + 4 from rfl, pow_add, pow_one,
          Perm.mul_apply, medialRot_pow_four_apply]
      rw [h1, ← hγ0]
      exact (hγ_sides i₀).1
    have hp₀_not_γ : ∀ i : Fin L, p₀ ≠ γ i ∧ p₀ ≠ medialInv M (γ i) := fun i ↦ by
      refine ⟨fun hEq ↦ ?_, fun hEq ↦ ?_⟩
      · have hv : dartVertMk (medialRot M) (γ i) = dartVertMk (medialRot M) (γ i₀) := by
          rw [← hEq]; exact hp₀_v
        have hi : i = i₀ := hγ.2.1 hv
        rw [hi, hγ0] at hEq
        have h21 : (2 : Fin 4) = 1 := medialRot_four_distinct M q₀ (by simpa [p₀] using hEq)
        exact absurd h21 (by decide)
      · have hv : dartVertMk (medialRot M) (γ (cycleNext i)) =
            dartVertMk (medialRot M) (γ i₀) := by
          rw [← hγ.2.2 i, ← hEq]; exact hp₀_v
        have hi : cycleNext i = i₀ := hγ.2.1 hv
        have hip : i = cyclePrev i₀ := by rw [← hi, cyclePrev_cycleNext]
        rw [hip] at hEq
        have h20 : (2 : Fin 4) = 0 := medialRot_four_distinct M q₀ (by simpa [p₀, q₀] using hEq)
        exact absurd h20 (by decide)
    have hp₀_inT : medialFaceOf M p₀ ∈ T := (hγ_out p₀ hp₀_not_γ).mpr hp₀_α_inT
    rcases ray_first_hit M hT_prop hT_compC hγ_vout i₀ p₀ hp₀_v ⟨hp₀_inT, hp₀_α_inT⟩ with
      ⟨m, hm, b, hσ_inj, hσ_in, hσ_disj, _, hσ_end⟩ | ⟨S, hS_sub, hS_lt, hS_or⟩
    · set σ : Fin m → D × Bool := fun k ↦ (medialStep M ^ k.val) p₀
      set r := medialInv M (σ ⟨m - 1, by omega⟩)
      have hr_inT : medialFaceOf M r ∈ T := (hσ_in ⟨m - 1, by omega⟩).2
      have hr3_inT : medialFaceOf M ((medialRot M ^ 3) r) ∈ T := by
        rw [← medialFaceOf_inv_eq_cube, medialInv_apply_self]
        exact (hσ_in ⟨m - 1, by omega⟩).1
      have hr_ne_p₀ : r ≠ p₀ := fun hEq ↦ by
        have hsc : (medialStep M).SameCycle p₀ (medialInv M p₀) :=
          ⟨((m - 1 : ℕ) : ℤ), by
            rw [zpow_natCast]
            have := congrArg (medialInv M) hEq
            rw [medialInv_apply_self] at this
            exact this⟩
        exact medialStep_not_sameCycle_inv M p₀ hsc
      by_cases hb0 : b = i₀
      · -- Subcase 1a: ray returns to the reflex vertex `v₀` at `(medialRot M ^ 3) q₀`.
        have hrv : dartVertMk (medialRot M) r = dartVertMk (medialRot M) q₀ := by
          rw [hσ_end, hb0, hγ0]; exact (dartVertMk_apply (medialRot M) q₀)
        have hr_eq : r = (medialRot M ^ 3) q₀ := by
          rcases (medialRot_orbit_eq M q₀ r).mp (dartVertMk_eq_iff.mp hrv.symm) with
            h0 | h1 | h2 | h3
          · rw [h0] at hr_inT; exact absurd hr_inT hq₀_notT
          · rw [h1, medialRot_cube_apply] at hr3_inT; exact absurd hr3_inT hq₀_notT
          · exact absurd h2 hr_ne_p₀
          · exact h3
        have hσ_step_lt : ∀ k : Fin m, k.val + 1 < m →
            σ (cycleNext k) = medialStep M (σ k) := fun k hk ↦ by
          have hn : (cycleNext k).val = k.val + 1 := by
            rw [cycleNext_val]; exact Nat.mod_eq_of_lt hk
          dsimp only [σ]; rw [hn, pow_succ', Perm.mul_apply]
        have hσ_step : ∀ k : Fin m,
            dartVertMk (medialRot M) (medialInv M (σ k)) =
              dartVertMk (medialRot M) (σ (cycleNext k)) := fun k ↦ by
          by_cases hk : k.val + 1 < m
          · rw [hσ_step_lt k hk, medialStep_eq]
            exact (dartVertMk_pow (medialRot M) 2 _).symm
          · have hk2 := k.isLt
            have hlast : k.val + 1 = m := by omega
            have hn0 : (cycleNext k).val = 0 := by rw [cycleNext_val, hlast, Nat.mod_self]
            have hk_eq : k = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hk_eq, hσ_end, hb0, ← hp₀_v]
            have h0 : σ (cycleNext ⟨m - 1, by omega⟩) = p₀ := by
              dsimp only [σ]; rw [← hk_eq, hn0, pow_zero, Perm.one_apply]
            rw [h0]
        have hm3 : 3 ≤ m := three_le_of_straight_loop M hm hσ_step hσ_step_lt
        have hσ_cyc : IsMedialSimpleCycle M σ := ⟨hm3, hσ_inj, hσ_step⟩
        obtain ⟨S, hS_ne, hS_prop, hS_sides, hS_out, hS_vout, hS_turns, hS_pinch, _, hS_bd,
          _, _, _, _⟩ := simple_cycle_separates_medial M hσ_cyc
        have hprev0 : cyclePrev (⟨0, hm⟩ : Fin m) = ⟨m - 1, by omega⟩ :=
          Fin.ext (by rw [cyclePrev_val]; dsimp only; rw [zero_add, Nat.mod_eq_of_lt (by omega)])
        have hturn0 : σ ⟨0, hm⟩ =
            (medialRot M ^ 3) (medialInv M (σ (cyclePrev ⟨0, hm⟩))) := by
          rw [hprev0]
          change p₀ = (medialRot M ^ 3) r
          rw [hr_eq, medialRot_cube_cube]
        have hstr_pos : ∀ k : Fin m, k ≠ ⟨0, hm⟩ →
            σ k = (medialRot M ^ 2) (medialInv M (σ (cyclePrev k))) :=
          fun _ hkne ↦ straight_of_step_lt M hσ_step_lt (Fin.val_ne_of_ne hkne)
        have hS_lens : IsLens M S :=
          isLens_of_simple_cycle_single_corner M hσ_cyc ⟨0, hm⟩ hS_ne hS_prop hS_sides hS_out
            hS_vout hS_turns hS_pinch hS_bd hstr_pos (Or.inr hturn0)
        have hq₀_notS : medialFaceOf M q₀ ∉ S := by
          have hc0 : IsMedCorner M S (dartVertMk (medialRot M) p₀) := (hS_turns ⟨0, hm⟩).1 hturn0
          have hp₀_S : medialFaceOf M p₀ ∈ S := (hS_sides ⟨0, hm⟩).1
          rw [(medVert_char_pred M S p₀).1] at hc0
          have h2not : medialFaceOf M ((medialRot M ^ 2) p₀) ∉ S := by tauto
          rwa [show (medialRot M ^ 2) p₀ = q₀ from medialRot_sq_sq_apply M q₀] at h2not
        have hS_sub : S ⊆ T :=
          region_subset_of_cycle_edges_in M hT_compC hS_out (fun k ↦ Or.inl (hσ_in k).1)
            ⟨medialFaceOf M q₀, hq₀_notT, hq₀_notS⟩
        exact ⟨S, hS_sub, hS_lens⟩
      · -- Subcase 1b: ray hits a straight boundary vertex `b ≠ 0`.
        have hb0_val : b.val ≠ 0 := Fin.val_ne_of_ne hb0
        have hr_eq : r = medialRot M (γ b) :=
          unique_interior_dart_at_straight M hγ_sides (hγ_str b hb0_val) hσ_end hr_inT hr3_inT
        set d := arcDist b i₀
        have hd_pos : 1 ≤ d := arcDist_pos_of_ne hb0
        let γ₁ := concatArcs σ (subArc γ b i₀)
        have hdisj : ∀ (k : Fin m) (j : Fin d),
            dartVertMk (medialRot M) (σ k) ≠ dartVertMk (medialRot M) (subArc γ b i₀ j) := by
          intro k j hEq
          rw [subArc_apply] at hEq
          by_cases hk0 : k.val = 0
          · have hk_eq : k = ⟨0, hm⟩ := Fin.ext hk0
            rw [hk_eq] at hEq
            have h0 : dartVertMk (medialRot M) (γ i₀) =
                dartVertMk (medialRot M) (γ (arcIdx b j.val)) := hp₀_v.symm.trans hEq
            have hi_eq : i₀ = arcIdx b j.val := hγ.2.1 h0
            have hd_eq : arcDist b i₀ = j.val := by
              rw [hi_eq, arcDist_arcIdx b (lt_trans j.isLt (arcDist_lt b i₀))]
            have hj2 := j.isLt; omega
          · exact hσ_disj k (by omega) (arcIdx b j.val) hEq
        have hjoin₁ : dartVertMk (medialRot M) (medialInv M (σ ⟨m - 1, by omega⟩)) =
            dartVertMk (medialRot M) (subArc γ b i₀ ⟨0, hd_pos⟩) := by
          rw [subArc_apply, arcIdx_zero]; exact hσ_end
        have hjoin₂ : dartVertMk (medialRot M)
            (medialInv M (subArc γ b i₀ ⟨d - 1, by omega⟩)) =
            dartVertMk (medialRot M) (σ ⟨0, hm⟩) := by
          rw [subArc_last γ hb0, hγ.2.2 (cyclePrev i₀), cycleNext_cyclePrev]
          exact hp₀_v.symm
        have hno2 : m = 1 → d = 1 →
            medialInv M (σ ⟨0, hm⟩) ≠ subArc γ b i₀ ⟨0, hd_pos⟩ := fun _ _ hEq ↦ by
          rw [subArc_apply, arcIdx_zero] at hEq
          have h1 : medialFaceOf M p₀ = medialFaceOf M (medialInv M (γ b)) := by
            have := congrArg (medialInv M) hEq
            rw [medialInv_apply_self] at this
            exact congrArg (medialFaceOf M) this
          exact (hγ_sides b).2 (h1 ▸ hp₀_inT)
        have hγ₁_cyc : IsMedialSimpleCycle M γ₁ :=
          isMedialSimpleCycle_concatArcs M hm hd_pos hσ_inj (subArc_inj M hγ b i₀) hdisj
            (fun k hk ↦ by
              change dartVertMk (medialRot M) (medialInv M ((medialStep M ^ k) p₀)) =
                dartVertMk (medialRot M) ((medialStep M ^ (k + 1)) p₀)
              rw [pow_succ', Perm.mul_apply, medialStep_eq]
              exact (dartVertMk_pow (medialRot M) 2 _).symm)
            (subArc_step M hγ b i₀) hjoin₁ hjoin₂ hno2
        obtain ⟨S, hS_ne, hS_prop, hS_sides, hS_out, hS_vout, hS_turns, hS_pinch, _, hS_bd,
          _, _, _, _⟩ := simple_cycle_separates_medial M hγ₁_cyc
        set km : Fin (m + d) := ⟨m, by omega⟩
        have hγ₁_m : γ₁ km = γ b := by
          dsimp only [γ₁, km]; rw [concatArcs_right _ _ _ (le_refl m)]
          simp [subArc_apply]
        have hturn_m : γ₁ km =
            (medialRot M ^ 3) (medialInv M (γ₁ (cyclePrev km))) := by
          have hp := (concatArcs_cyclePrev hm hd_pos σ (subArc γ b i₀) km).2.2.1 rfl
          rw [hγ₁_m]
          dsimp only [γ₁]
          rw [hp]
          change γ b = (medialRot M ^ 3) r
          rw [hr_eq, medialRot_cube_apply]
        have hstr_ne : ∀ i : Fin (m + d), i ≠ km →
            γ₁ i = (medialRot M ^ 2) (medialInv M (γ₁ (cyclePrev i))) := by
          intro i hne
          have hcp := concatArcs_cyclePrev hm hd_pos σ (subArc γ b i₀) i
          dsimp only [γ₁]
          by_cases hi0 : i.val = 0
          · rw [hcp.1 hi0, subArc_last γ hb0, concatArcs_left _ _ i (by omega)]
            change (medialStep M ^ i.val) p₀ = (medialRot M ^ 2) q₀
            rw [hi0, pow_zero, Perm.one_apply]
          · by_cases him : i.val < m
            · rw [hcp.2.1 (by omega) him, concatArcs_left _ _ i him]
              change (medialStep M ^ i.val) p₀ = medialStep M ((medialStep M ^ (i.val - 1)) p₀)
              conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ i.val by omega), pow_succ',
                Perm.mul_apply]
            · have hm_lt : m < i.val := by
                have hne_val : i.val ≠ m := fun hEq ↦ hne (Fin.ext hEq)
                omega
              rw [hcp.2.2.2 hm_lt, concatArcs_right _ _ i (by omega), subArc_apply, subArc_apply,
                ← cyclePrev_arcIdx b (by omega)]
              have hc_ne : arcIdx b (i.val - m) ≠ i₀ := fun hEq ↦ by
                have h1 : arcDist b (arcIdx b (i.val - m)) = i.val - m :=
                  arcDist_arcIdx b (lt_trans (by omega) (arcDist_lt b i₀))
                rw [hEq] at h1; omega
              exact hγ_str _ (Fin.val_ne_of_ne hc_ne)
        have hS_lens : IsLens M S :=
          isLens_of_simple_cycle_single_corner M hγ₁_cyc km hS_ne hS_prop hS_sides hS_out
            hS_vout hS_turns hS_pinch hS_bd hstr_ne (Or.inr hturn_m)
        have hγ₁_inT : ∀ i : Fin (m + d),
            medialFaceOf M (γ₁ i) ∈ T ∨ medialFaceOf M (medialInv M (γ₁ i)) ∈ T := fun i ↦ by
          left
          dsimp only [γ₁]
          by_cases hi : i.val < m
          · rw [concatArcs_left _ _ i hi]; exact (hσ_in ⟨i.val, hi⟩).1
          · rw [concatArcs_right _ _ i (by omega), subArc_apply]; exact (hγ_sides _).1
        have hwit : medialFaceOf M (medialInv M (γ b)) ∉ T ∧
            medialFaceOf M (medialInv M (γ b)) ∉ S :=
          ⟨(hγ_sides b).2, by rw [← hγ₁_m]; exact (hS_sides km).2⟩
        have hS_sub : S ⊆ T :=
          region_subset_of_cycle_edges_in M hT_compC hS_out hγ₁_inT ⟨_, hwit⟩
        exact ⟨S, hS_sub, hS_lens⟩
    · rcases hS_or with hS_lens | hS_td
      · exact ⟨S, hS_sub, hS_lens⟩
      · obtain ⟨R, hR_sub, hR_lens⟩ := ih S.card (by omega) S rfl hS_td
        exact ⟨R, hR_sub.trans hS_sub, hR_lens⟩

/-! ### 4. Master Chord-Splitting Theorem inside an Area-Minimal Lens -/

/-- **Master Chord-Splitting Theorem**: inside an area-minimal medial lens `R`, shooting a
straight `medialStep`-ray from any straight boundary vertex `a` of a convex medial disk `U ⊆ R`
produces a clean chord `σ` hitting another straight boundary vertex `b ≠ a` that partitions `U`
into two disjoint convex sub-disks `U₁, U₂ ⊂ U`, each strictly smaller than `U`, with exact
boundary cycles and corners, and with at least one corner of `U` strictly inside each open
boundary arc `(b, a)` and `(a, b)`. -/
theorem shoot_ray_splits_convex (M : PolyhedralMap D)
    {R U : Finset (M.Vert ⊕ M.Face)}
    (hRmin : ∀ R' : Finset (M.Vert ⊕ M.Face), IsLens M R' → R.card ≤ R'.card)
    (hU : IsConvexDisk M U) (hUR : U ⊆ R)
    {L : ℕ} {γ : Fin L → D × Bool} (hγ : IsMedialSimpleCycle M γ)
    (hγ_sides : ∀ i : Fin L,
      medialFaceOf M (γ i) ∈ U ∧ medialFaceOf M (medialInv M (γ i)) ∉ U)
    (hγ_out : ∀ p : D × Bool, (∀ i : Fin L, p ≠ γ i ∧ p ≠ medialInv M (γ i)) →
      (medialFaceOf M p ∈ U ↔ medialFaceOf M (medialInv M p) ∈ U))
    (a : Fin L) (ha_str : IsMedStraight M U (dartVertMk (medialRot M) (γ a))) :
    ∃ (b : Fin L) (m : ℕ) (_ : 1 ≤ m) (σ : Fin m → D × Bool)
      (U₁ U₂ : Finset (M.Vert ⊕ M.Face)),
      b ≠ a ∧
      IsMedStraight M U (dartVertMk (medialRot M) (γ b)) ∧
      let γ₁ := concatArcs σ (subArc γ b a)
      let σRev : Fin m → D × Bool := fun k ↦ medialInv M (σ ⟨m - 1 - k.val, by omega⟩)
      let γ₂ := concatArcs (subArc γ a b) σRev
      IsConvexDisk M U₁ ∧ IsConvexDisk M U₂ ∧
      U₁ ⊆ U ∧ U₂ ⊆ U ∧ Disjoint U₁ U₂ ∧
      (∀ f : M.Vert ⊕ M.Face, f ∈ U ↔ f ∈ U₁ ∨ f ∈ U₂) ∧
      U₁.card < U.card ∧ U₂.card < U.card ∧
      IsMedialSimpleCycle M γ₁ ∧
      (∀ i : Fin (m + arcDist b a),
        medialFaceOf M (γ₁ i) ∈ U₁ ∧ medialFaceOf M (medialInv M (γ₁ i)) ∉ U₁) ∧
      (∀ p : D × Bool, (∀ i : Fin (m + arcDist b a), p ≠ γ₁ i ∧ p ≠ medialInv M (γ₁ i)) →
        (medialFaceOf M p ∈ U₁ ↔ medialFaceOf M (medialInv M p) ∈ U₁)) ∧
      IsMedialSimpleCycle M γ₂ ∧
      (∀ i : Fin (arcDist a b + m),
        medialFaceOf M (γ₂ i) ∈ U₂ ∧ medialFaceOf M (medialInv M (γ₂ i)) ∉ U₂) ∧
      (∀ p : D × Bool, (∀ i : Fin (arcDist a b + m), p ≠ γ₂ i ∧ p ≠ medialInv M (γ₂ i)) →
        (medialFaceOf M p ∈ U₂ ↔ medialFaceOf M (medialInv M p) ∈ U₂)) ∧
      (∀ i : Fin (m + arcDist b a),
        IsMedCorner M U₁ (dartVertMk (medialRot M) (γ₁ i)) ↔
          i.val = 0 ∨ i.val = m ∨
          (m < i.val ∧ IsMedCorner M U (dartVertMk (medialRot M) (γ (arcIdx b (i.val - m)))))) ∧
      (∀ i : Fin (arcDist a b + m),
        IsMedCorner M U₂ (dartVertMk (medialRot M) (γ₂ i)) ↔
          i.val = 0 ∨ i.val = arcDist a b ∨
          (0 < i.val ∧ i.val < arcDist a b ∧
            IsMedCorner M U (dartVertMk (medialRot M) (γ (arcIdx a i.val))))) ∧
      (∃ c : Fin L, 0 < arcDist b c ∧ arcDist b c < arcDist b a ∧
        IsMedCorner M U (dartVertMk (medialRot M) (γ c))) ∧
      (∃ c : Fin L, 0 < arcDist a c ∧ arcDist a c < arcDist a b ∧
        IsMedCorner M U (dartVertMk (medialRot M) (γ c))) ∧
      (∀ k : Fin m, σ k = (medialStep M ^ k.val) (medialRot M (γ a))) ∧
      (∀ k : Fin m, 0 < k.val → IsMedInterior M U (dartVertMk (medialRot M) (σ k))) ∧
      medialInv M (σ ⟨m - 1, by omega⟩) = medialRot M (γ b) := by
  obtain ⟨_, _, _, _, _, _, _, _, hU_comp, _, hU_compC⟩ :=
    exists_boundary_cycle_of_isConvexDisk M hU
  obtain ⟨_, hγ_turns, _, hγ_vout⟩ :=
    boundary_cycle_props_of_isConvexDisk M hU hγ hγ_sides hγ_out
  have ha_eq : γ a = (medialRot M ^ 2) (medialInv M (γ (cyclePrev a))) :=
    (hγ_turns a).2.mp ha_str
  set p₀ := medialRot M (γ a)
  have hp₀_v : dartVertMk (medialRot M) p₀ = dartVertMk (medialRot M) (γ a) :=
    dartVertMk_apply (medialRot M) (γ a)
  have hp₀_in : medialFaceOf M p₀ ∈ U ∧ medialFaceOf M (medialInv M p₀) ∈ U := by
    refine ⟨(faces_around_straight M hγ_sides ha_eq).2.1, ?_⟩
    rw [medialFaceOf_inv_eq_cube, medialRot_cube_apply]
    exact (hγ_sides a).1
  rcases ray_first_hit M hU.2.1 hU_compC hγ_vout a p₀ hp₀_v hp₀_in with
    ⟨m, hm, b, hσ_inj, hσ_in, hσ_disj, hσ_int, hσ_end⟩ | ⟨S, hS_sub, hS_lt, hS_or⟩
  · set σ : Fin m → D × Bool := fun k ↦ (medialStep M ^ k.val) p₀
    set r := medialInv M (σ ⟨m - 1, by omega⟩)
    have hr_inU : medialFaceOf M r ∈ U := (hσ_in ⟨m - 1, by omega⟩).2
    have hr3_inU : medialFaceOf M ((medialRot M ^ 3) r) ∈ U := by
      rw [← medialFaceOf_inv_eq_cube, medialInv_apply_self]
      exact (hσ_in ⟨m - 1, by omega⟩).1
    have hb_not_corn : ¬ IsMedCorner M U (dartVertMk (medialRot M) (γ b)) := by
      rw [← hσ_end]; exact not_isMedCorner_of_two_adj M hr_inU hr3_inU
    have hγ_turn_cases : ∀ i : Fin L,
        γ i = (medialRot M ^ 2) (medialInv M (γ (cyclePrev i))) ∨
        γ i = (medialRot M ^ 3) (medialInv M (γ (cyclePrev i))) := fun i ↦ by
      set qi := medialInv M (γ (cyclePrev i))
      have hsc : (medialRot M).SameCycle qi (γ i) :=
        dartVertMk_eq_iff.mp (by rw [hγ.2.2 (cyclePrev i), cycleNext_cyclePrev])
      have hno_ref : ∀ v, ¬ IsMedReflex M U v := (reflexCount_eq_zero_iff M U).mp hU.2.2.1.1
      obtain ⟨R', _, _, hR'_sides, hR'_out, _, hR'_turns, _, _, _, _, _, _, _⟩ :=
        simple_cycle_separates_medial M hγ
      have hUR' : U = R' :=
        eq_of_same_boundary_cycle M (by have := hγ.1; omega) hγ_sides hγ_out hR'_sides hR'_out
      rcases (medialRot_orbit_eq M qi (γ i)).mp hsc with h0 | h1 | h2 | h3
      · exact absurd h0 (hγ.ne_inv i (cyclePrev i))
      · exact absurd (hUR' ▸ (hR'_turns i).2.2 h1) (hno_ref _)
      · exact Or.inl h2
      · exact Or.inr h3
    have hb_str : IsMedStraight M U (dartVertMk (medialRot M) (γ b)) := by
      rcases hγ_turn_cases b with h2 | h3
      · exact (hγ_turns b).2.mpr h2
      · exact absurd ((hγ_turns b).1.mpr h3) hb_not_corn
    have hb_eq : γ b = (medialRot M ^ 2) (medialInv M (γ (cyclePrev b))) :=
      (hγ_turns b).2.mp hb_str
    have hr_eq : r = medialRot M (γ b) :=
      unique_interior_dart_at_straight M hγ_sides hb_eq hσ_end hr_inU hr3_inU
    have hba : b ≠ a := fun hEq ↦ by
      have hrp : r = p₀ := by rw [hr_eq, hEq]
      have hsc : (medialStep M).SameCycle p₀ (medialInv M p₀) :=
        ⟨((m - 1 : ℕ) : ℤ), by
          rw [zpow_natCast]
          have := congrArg (medialInv M) hrp
          rw [medialInv_apply_self] at this
          exact this⟩
      exact medialStep_not_sameCycle_inv M p₀ hsc
    -- Build `γ₁ = concatArcs σ (subArc γ b a)` and `U₁`.
    set d₁ := arcDist b a
    set d₂ := arcDist a b
    have hd₁_pos : 1 ≤ d₁ := arcDist_pos_of_ne hba
    have hd₂_pos : 1 ≤ d₂ := arcDist_pos_of_ne hba.symm
    let γ₁ := concatArcs σ (subArc γ b a)
    have hσ_step : ∀ (k : ℕ) (hk : k + 1 < m),
        dartVertMk (medialRot M) (medialInv M (σ ⟨k, by omega⟩)) =
          dartVertMk (medialRot M) (σ ⟨k + 1, hk⟩) := fun k hk ↦ by
      change dartVertMk (medialRot M) (medialInv M ((medialStep M ^ k) p₀)) =
        dartVertMk (medialRot M) ((medialStep M ^ (k + 1)) p₀)
      rw [pow_succ', Perm.mul_apply, medialStep_eq]
      exact (dartVertMk_pow (medialRot M) 2 _).symm
    have hdisj₁ : ∀ (k : Fin m) (j : Fin d₁),
        dartVertMk (medialRot M) (σ k) ≠ dartVertMk (medialRot M) (subArc γ b a j) := by
      intro k j hEq
      rw [subArc_apply] at hEq
      by_cases hk0 : k.val = 0
      · have hk_eq : k = ⟨0, hm⟩ := Fin.ext hk0
        rw [hk_eq] at hEq
        have h0 : dartVertMk (medialRot M) (γ a) =
            dartVertMk (medialRot M) (γ (arcIdx b j.val)) := hp₀_v.symm.trans hEq
        have ha_idx : a = arcIdx b j.val := hγ.2.1 h0
        have hd_eq : arcDist b a = j.val := by
          rw [ha_idx, arcDist_arcIdx b (lt_trans j.isLt (arcDist_lt b a))]
        have hj2 := j.isLt; omega
      · exact hσ_disj k (by omega) (arcIdx b j.val) hEq
    have hγ₁_cyc : IsMedialSimpleCycle M γ₁ :=
      isMedialSimpleCycle_concatArcs M hm hd₁_pos hσ_inj (subArc_inj M hγ b a) hdisj₁
        hσ_step (subArc_step M hγ b a)
        (by rw [subArc_apply, arcIdx_zero]; exact hσ_end)
        (by rw [subArc_last γ hba, hγ.2.2 (cyclePrev a), cycleNext_cyclePrev]; exact hp₀_v.symm)
        (fun _ _ hEq ↦ by
          rw [subArc_apply, arcIdx_zero] at hEq
          have h1 : medialFaceOf M p₀ = medialFaceOf M (medialInv M (γ b)) := by
            have := congrArg (medialInv M) hEq
            rw [medialInv_apply_self] at this
            exact congrArg (medialFaceOf M) this
          exact (hγ_sides b).2 (h1 ▸ hp₀_in.1))
    obtain ⟨U₁, hU₁_ne, hU₁_prop, hU₁_sides, hU₁_out, hU₁_vout, hU₁_turns, hU₁_pinch,
      hU₁_comp, hU₁_bd, _, _, _, _⟩ := simple_cycle_separates_medial M hγ₁_cyc
    have hγ₁_turn_eq : ∀ i : Fin (m + d₁),
        (i.val = 0 → γ₁ i = (medialRot M ^ 3) (medialInv M (γ₁ (cyclePrev i)))) ∧
        (0 < i.val → i.val < m → γ₁ i = (medialRot M ^ 2) (medialInv M (γ₁ (cyclePrev i)))) ∧
        (i.val = m → γ₁ i = (medialRot M ^ 3) (medialInv M (γ₁ (cyclePrev i)))) ∧
        (m < i.val →
          γ₁ i = γ (arcIdx b (i.val - m)) ∧
          γ₁ (cyclePrev i) = γ (cyclePrev (arcIdx b (i.val - m)))) := by
      intro i
      have hcp := concatArcs_cyclePrev hm hd₁_pos σ (subArc γ b a) i
      refine ⟨fun hi0 ↦ ?_, fun h1 h2 ↦ ?_, fun him ↦ ?_, fun h1 ↦ ?_⟩
      · dsimp only [γ₁]
        rw [hcp.1 hi0, subArc_last γ hba, concatArcs_left _ _ i (by omega)]
        change (medialStep M ^ i.val) p₀ = (medialRot M ^ 3) (medialInv M (γ (cyclePrev a)))
        rw [hi0, pow_zero, Perm.one_apply]
        dsimp only [p₀]; rw [ha_eq, medialRot_apply_sq]
      · dsimp only [γ₁]
        rw [hcp.2.1 h1 h2, concatArcs_left _ _ i h2]
        change (medialStep M ^ i.val) p₀ = medialStep M ((medialStep M ^ (i.val - 1)) p₀)
        conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ i.val by omega), pow_succ', Perm.mul_apply]
      · dsimp only [γ₁]
        rw [hcp.2.2.1 him, concatArcs_right _ _ i (by omega), subArc_apply]
        dsimp only
        have hz : i.val - m = 0 := by omega
        rw [hz, arcIdx_zero]
        change γ b = (medialRot M ^ 3) r
        rw [hr_eq, medialRot_cube_apply]
      · refine ⟨by dsimp only [γ₁]; rw [concatArcs_right _ _ i (by omega), subArc_apply], ?_⟩
        dsimp only [γ₁]
        rw [hcp.2.2.2 h1, subArc_apply, ← cyclePrev_arcIdx b (by omega)]
    have hU₁_conv : IsConvexDisk M U₁ :=
      isConvexDisk_of_simple_cycle_no_right M hU₁_ne hU₁_prop hU₁_vout hU₁_turns
        hU₁_pinch hU₁_bd fun i ↦ by
          have ht := hγ₁_turn_eq i
          by_cases hi0 : i.val = 0
          · exact Or.inr (ht.1 hi0)
          · by_cases him : i.val < m
            · exact Or.inl (ht.2.1 (by omega) him)
            · by_cases hEq : i.val = m
              · exact Or.inr (ht.2.2.1 hEq)
              · obtain ⟨h1, h2⟩ := ht.2.2.2 (by omega)
                rw [h1, h2]; exact hγ_turn_cases _
    have hU₁_props := boundary_cycle_props_of_isConvexDisk M hU₁_conv hγ₁_cyc hU₁_sides hU₁_out
    have hU₁_corn : ∀ i : Fin (m + d₁),
        IsMedCorner M U₁ (dartVertMk (medialRot M) (γ₁ i)) ↔
          i.val = 0 ∨ i.val = m ∨
          (m < i.val ∧ IsMedCorner M U (dartVertMk (medialRot M) (γ (arcIdx b (i.val - m))))) := by
      intro i
      have ht := hγ₁_turn_eq i
      by_cases hi0 : i.val = 0
      · simp only [hi0, true_or, iff_true]; exact (hU₁_props.2.1 i).1.mpr (ht.1 hi0)
      · by_cases him : i.val < m
        · have hnot : ¬ (i.val = 0 ∨ i.val = m ∨
              (m < i.val ∧ IsMedCorner M U (dartVertMk (medialRot M) (γ (arcIdx b (i.val -
                  m)))))) :=
            by omega
          simp only [hnot, iff_false]
          exact not_isMedCorner_of_straight M ((hU₁_turns i).2.1 (ht.2.1 (by omega) him))
        · by_cases hEq : i.val = m
          · simp only [hEq, true_or, or_true, iff_true]
            exact (hU₁_props.2.1 i).1.mpr (ht.2.2.1 hEq)
          · have hm_lt : m < i.val := by omega
            obtain ⟨h1, h2⟩ := ht.2.2.2 hm_lt
            simp only [hi0, hEq, hm_lt, true_and, false_or]
            rw [(hU₁_props.2.1 i).1, h1, h2, ← (hγ_turns (arcIdx b (i.val - m))).1]
    -- Build `σRev`, `γ₂ = concatArcs (subArc γ a b) σRev`, and `U₂`.
    let σRev : Fin m → D × Bool := fun k ↦ medialInv M (σ ⟨m - 1 - k.val, by omega⟩)
    have hσRev_v0 : dartVertMk (medialRot M) (σRev ⟨0, hm⟩) =
        dartVertMk (medialRot M) (γ b) := by
      dsimp only [σRev]
      have hf : (⟨m - 1 - 0, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hf]; exact hσ_end
    have hσRev_vpos : ∀ (k : Fin m) (_ : 0 < k.val),
        dartVertMk (medialRot M) (σRev k) =
          dartVertMk (medialRot M) (σ ⟨m - k.val, by have := k.isLt; omega⟩) := fun k hk ↦ by
      dsimp only [σRev]
      have hk2 := k.isLt
      have h1 := hσ_step (m - 1 - k.val) (by omega)
      have hf : (⟨m - 1 - k.val + 1, by omega⟩ : Fin m) = ⟨m - k.val, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hf] at h1; exact h1
    have hσRev_inj : Function.Injective (fun k : Fin m ↦ dartVertMk (medialRot M) (σRev k)) := by
      intro k₁ k₂ hEq
      dsimp only at hEq
      have hk12 := k₁.isLt; have hk22 := k₂.isLt
      by_cases h1 : k₁.val = 0 <;> by_cases h2 : k₂.val = 0
      · exact Fin.ext (by omega)
      · have hk1 : k₁ = ⟨0, hm⟩ := Fin.ext h1
        rw [hk1, hσRev_v0, hσRev_vpos k₂ (by omega)] at hEq
        exact absurd hEq.symm (hσ_disj ⟨m - k₂.val, by omega⟩ (by dsimp only; omega) b)
      · have hk2 : k₂ = ⟨0, hm⟩ := Fin.ext h2
        rw [hk2, hσRev_v0, hσRev_vpos k₁ (by omega)] at hEq
        exact absurd hEq (hσ_disj ⟨m - k₁.val, by omega⟩ (by dsimp only; omega) b)
      · rw [hσRev_vpos k₁ (by omega), hσRev_vpos k₂ (by omega)] at hEq
        have hval := congrArg Fin.val (hσ_inj hEq); dsimp only at hval
        exact Fin.ext (by omega)
    have hσRev_step : ∀ (k : ℕ) (hk : k + 1 < m),
        dartVertMk (medialRot M) (medialInv M (σRev ⟨k, by omega⟩)) =
          dartVertMk (medialRot M) (σRev ⟨k + 1, hk⟩) := fun k hk ↦ by
      rw [hσRev_vpos ⟨k + 1, hk⟩ (by dsimp only; omega)]
      dsimp only [σRev]
      rw [medialInv_apply_self]
      congr 2; apply Fin.ext; dsimp only; omega
    have hdisj₂ : ∀ (j : Fin d₂) (k : Fin m),
        dartVertMk (medialRot M) (subArc γ a b j) ≠ dartVertMk (medialRot M) (σRev k) := by
      intro j k hEq
      rw [subArc_apply] at hEq
      have hk2 := k.isLt
      by_cases hk0 : k.val = 0
      · have hk_eq : k = ⟨0, hm⟩ := Fin.ext hk0
        rw [hk_eq, hσRev_v0] at hEq
        have hb_idx : arcIdx a j.val = b := hγ.2.1 hEq
        have hd_eq : arcDist a b = j.val := by
          rw [← hb_idx, arcDist_arcIdx a (lt_trans j.isLt (arcDist_lt a b))]
        have hj2 := j.isLt; omega
      · rw [hσRev_vpos k (by omega)] at hEq
        exact hσ_disj ⟨m - k.val, by omega⟩ (by dsimp only; omega) (arcIdx a j.val) hEq.symm
    let γ₂ := concatArcs (subArc γ a b) σRev
    have hγ₂_cyc : IsMedialSimpleCycle M γ₂ :=
      isMedialSimpleCycle_concatArcs M hd₂_pos hm (subArc_inj M hγ a b) hσRev_inj hdisj₂
        (subArc_step M hγ a b) hσRev_step
        (by rw [subArc_last γ hba.symm, hγ.2.2 (cyclePrev b), cycleNext_cyclePrev, hσRev_v0])
        (by
          dsimp only [σRev]
          have h0 : (⟨m - 1 - (m - 1), by omega⟩ : Fin m) = ⟨0, hm⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [h0, medialInv_apply_self, subArc_apply, arcIdx_zero]
          exact hp₀_v)
        (fun _ _ hEq ↦ by
          rw [subArc_apply, arcIdx_zero] at hEq
          dsimp only [σRev] at hEq
          have hf : (⟨m - 1 - 0, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hf] at hEq
          exact (hγ_sides a).2 (hEq.symm ▸ hr_inU))
    obtain ⟨U₂, hU₂_ne, hU₂_prop, hU₂_sides, hU₂_out, hU₂_vout, hU₂_turns, hU₂_pinch,
      _, hU₂_bd, _, _, _, _⟩ := simple_cycle_separates_medial M hγ₂_cyc
    have hγ₂_turn_eq : ∀ i : Fin (d₂ + m),
        (i.val = 0 → γ₂ i = (medialRot M ^ 3) (medialInv M (γ₂ (cyclePrev i)))) ∧
        (0 < i.val → i.val < d₂ →
          γ₂ i = γ (arcIdx a i.val) ∧ γ₂ (cyclePrev i) = γ (cyclePrev (arcIdx a i.val))) ∧
        (i.val = d₂ → γ₂ i = (medialRot M ^ 3) (medialInv M (γ₂ (cyclePrev i)))) ∧
        (d₂ < i.val → γ₂ i = (medialRot M ^ 2) (medialInv M (γ₂ (cyclePrev i)))) := by
      intro i
      have hcp := concatArcs_cyclePrev hd₂_pos hm (subArc γ a b) σRev i
      refine ⟨fun hi0 ↦ ?_, fun h1 h2 ↦ ?_, fun hid ↦ ?_, fun h1 ↦ ?_⟩
      · dsimp only [γ₂]
        rw [hcp.1 hi0]
        dsimp only [σRev]; rw [concatArcs_left _ _ i (by omega), subArc_apply]
        have hf : (⟨m - 1 - (m - 1), by omega⟩ : Fin m) = ⟨0, hm⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hf, medialInv_apply_self, hi0, arcIdx_zero]
        change γ a = (medialRot M ^ 3) p₀
        dsimp only [p₀]; rw [medialRot_cube_apply]
      · refine ⟨by dsimp only [γ₂]; rw [concatArcs_left _ _ i h2, subArc_apply], ?_⟩
        dsimp only [γ₂]
        rw [hcp.2.1 h1 h2, subArc_apply, ← cyclePrev_arcIdx a h1]
      · dsimp only [γ₂]
        rw [hcp.2.2.1 hid, subArc_last γ hba.symm]
        dsimp only [σRev]; rw [concatArcs_right _ _ i (by omega)]
        have hf : (⟨m - 1 - (i.val - d₂), by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hf]
        change r = (medialRot M ^ 3) (medialInv M (γ (cyclePrev b)))
        rw [hr_eq, hb_eq, medialRot_apply_sq]
      · dsimp only [γ₂]
        rw [hcp.2.2.2 h1]
        dsimp only [σRev]
        rw [concatArcs_right _ _ i (by omega), medialInv_apply_self]
        set t := m - 1 - (i.val - d₂)
        have hi2 := i.isLt
        have ht_succ : m - 1 - (i.val - d₂ - 1) = t + 1 := by omega
        have hf : (⟨m - 1 - (i.val - d₂ - 1), by omega⟩ : Fin m) = ⟨t + 1, by omega⟩ :=
          Fin.ext ht_succ
        rw [hf]
        change medialInv M ((medialStep M ^ t) p₀) =
          (medialRot M ^ 2) ((medialStep M ^ (t + 1)) p₀)
        rw [show (medialStep M ^ (t + 1)) p₀ = medialStep M ((medialStep M ^ t) p₀) by
            rw [pow_succ', Perm.mul_apply],
          medialStep_eq, medialRot_sq_sq_apply]
    have hU₂_conv : IsConvexDisk M U₂ :=
      isConvexDisk_of_simple_cycle_no_right M hU₂_ne hU₂_prop hU₂_vout hU₂_turns
        hU₂_pinch hU₂_bd fun i ↦ by
          have ht := hγ₂_turn_eq i
          by_cases hi0 : i.val = 0
          · exact Or.inr (ht.1 hi0)
          · by_cases hid : i.val < d₂
            · obtain ⟨h1, h2⟩ := ht.2.1 (by omega) hid
              rw [h1, h2]; exact hγ_turn_cases _
            · by_cases hEq : i.val = d₂
              · exact Or.inr (ht.2.2.1 hEq)
              · exact Or.inl (ht.2.2.2 (by omega))
    have hU₂_props := boundary_cycle_props_of_isConvexDisk M hU₂_conv hγ₂_cyc hU₂_sides hU₂_out
    have hU₂_corn : ∀ i : Fin (d₂ + m),
        IsMedCorner M U₂ (dartVertMk (medialRot M) (γ₂ i)) ↔
          i.val = 0 ∨ i.val = d₂ ∨
          (0 < i.val ∧ i.val < d₂ ∧
            IsMedCorner M U (dartVertMk (medialRot M) (γ (arcIdx a i.val)))) := by
      intro i
      have ht := hγ₂_turn_eq i
      by_cases hi0 : i.val = 0
      · simp only [hi0, true_or, iff_true]; exact (hU₂_props.2.1 i).1.mpr (ht.1 hi0)
      · by_cases hid : i.val < d₂
        · have hpos : 0 < i.val := by omega
          have hne_d : i.val ≠ d₂ := by omega
          obtain ⟨h1, h2⟩ := ht.2.1 hpos hid
          simp only [hi0, hne_d, hpos, hid, true_and, false_or]
          rw [(hU₂_props.2.1 i).1, h1, h2, ← (hγ_turns (arcIdx a i.val)).1]
        · by_cases hEq : i.val = d₂
          · simp only [hEq, true_or, or_true, iff_true]
            exact (hU₂_props.2.1 i).1.mpr (ht.2.2.1 hEq)
          · have hnot : ¬ (i.val = 0 ∨ i.val = d₂ ∨
                (0 < i.val ∧ i.val < d₂ ∧
                  IsMedCorner M U (dartVertMk (medialRot M) (γ (arcIdx a i.val))))) := by omega
            simp only [hnot, iff_false]
            exact not_isMedCorner_of_straight M ((hU₂_turns i).2.1 (ht.2.2.2 (by omega)))
    -- Establish `U₁ ⊆ U`, `U₂ ⊆ U`, `Disjoint U₁ U₂`, and `U = U₁ ⊔ U₂`.
    have hU₁_sub : U₁ ⊆ U := by
      refine region_subset_of_cycle_edges_in M hU_compC hU₁_out (fun i ↦ Or.inl ?_)
        ⟨medialFaceOf M (medialInv M (γ b)), (hγ_sides b).2, ?_⟩
      · dsimp only [γ₁]
        by_cases hi : i.val < m
        · rw [concatArcs_left _ _ i hi]; exact (hσ_in ⟨i.val, hi⟩).1
        · rw [concatArcs_right _ _ i (by omega), subArc_apply]; exact (hγ_sides _).1
      · have hEq : γ₁ ⟨m, by omega⟩ = γ b := by
          dsimp only [γ₁]; rw [concatArcs_right _ _ _ (le_refl m)]; simp [subArc_apply]
        rw [← hEq]; exact (hU₁_sides ⟨m, by omega⟩).2
    have hU₂_sub : U₂ ⊆ U := by
      refine region_subset_of_cycle_edges_in M hU_compC hU₂_out (fun i ↦ Or.inl ?_)
        ⟨medialFaceOf M (medialInv M (γ a)), (hγ_sides a).2, ?_⟩
      · dsimp only [γ₂]
        by_cases hi : i.val < d₂
        · rw [concatArcs_left _ _ i hi, subArc_apply]; exact (hγ_sides _).1
        · rw [concatArcs_right _ _ i (by omega)]; exact (hσ_in _).2
      · have hEq : γ₂ ⟨0, by omega⟩ = γ a := by
          dsimp only [γ₂]; rw [concatArcs_left _ _ _ hd₂_pos]; simp [subArc_apply]
        rw [← hEq]; exact (hU₂_sides ⟨0, by omega⟩).2
    have hdisj_U : Disjoint U₁ U₂ := by
      have hsub_C : U₂ ⊆ medCompl M U₁ := by
        refine region_subset_of_cycle_edges_in M
          (by rw [medCompl_involutive]; exact hU₁_comp) hU₂_out ?_ ?_
        · intro i
          by_cases hi : i.val < d₂
          · right
            rw [mem_medCompl]
            have hEq : γ₂ i = γ (arcIdx a i.val) := by
              dsimp only [γ₂]; rw [concatArcs_left _ _ i hi, subArc_apply]
            rw [hEq]
            exact fun hmem ↦ (hγ_sides (arcIdx a i.val)).2 (hU₁_sub hmem)
          · left
            rw [mem_medCompl]
            have hi2 := i.isLt
            have hEq : γ₂ i = medialInv M (γ₁ ⟨m - 1 - (i.val - d₂), by omega⟩) := by
              dsimp only [γ₂, γ₁, σRev]
              rw [concatArcs_right _ _ i (by omega),
                concatArcs_left _ _ _ (by dsimp only; omega)]
            rw [hEq]; exact (hU₁_sides ⟨m - 1 - (i.val - d₂), by omega⟩).2
        · refine ⟨medialFaceOf M p₀, ?_, ?_⟩
          · rw [mem_medCompl, not_not]
            have hEq : γ₁ ⟨0, by omega⟩ = p₀ := by
              dsimp only [γ₁, σ]; rw [concatArcs_left _ _ _ hm]; simp
            rw [← hEq]; exact (hU₁_sides ⟨0, by omega⟩).1
          · have hEq : medialInv M (γ₂ ⟨d₂ + m - 1, by omega⟩) = p₀ := by
              dsimp only [γ₂, σRev]
              rw [concatArcs_right _ _ _ (by dsimp only; omega), medialInv_apply_self]
              have hf : (⟨m - 1 - (d₂ + m - 1 - d₂), by omega⟩ : Fin m) = ⟨0, hm⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [hf]; simp [σ]
            rw [← hEq]; exact (hU₂_sides ⟨d₂ + m - 1, by omega⟩).2
      exact Finset.disjoint_left.mpr fun f hf₁ hf₂ ↦ (mem_medCompl M U₁ f).mp (hsub_C hf₂) hf₁
    have hmem_p₀ : medialFaceOf M p₀ ∈ U₁ := by
      have hEq : γ₁ ⟨0, by omega⟩ = p₀ := by
        dsimp only [γ₁, σ]; rw [concatArcs_left _ _ _ hm]; simp
      rw [← hEq]; exact (hU₁_sides ⟨0, by omega⟩).1
    have hmem_r : medialFaceOf M r ∈ U₂ := by
      have hEq : γ₂ ⟨d₂, by omega⟩ = r := by
        dsimp only [γ₂, σRev]
        rw [concatArcs_right _ _ _ (le_refl d₂)]
        congr 2; apply Fin.ext; dsimp only; omega
      rw [← hEq]; exact (hU₂_sides ⟨d₂, by omega⟩).1
    have hγ₁_cross : ∀ i : Fin (m + d₁), medialFaceOf M (medialInv M (γ₁ i)) ∈ U →
        medialFaceOf M (γ₁ i) ∈ U₁ ∧ medialFaceOf M (medialInv M (γ₁ i)) ∈ U₂ := by
      intro i hα
      have him : i.val < m := by
        by_contra hge
        have hEq : γ₁ i = γ (arcIdx b (i.val - m)) := by
          dsimp only [γ₁]; rw [concatArcs_right _ _ i (by omega), subArc_apply]
        rw [hEq] at hα; exact (hγ_sides _).2 hα
      refine ⟨(hU₁_sides i).1, ?_⟩
      have hEq : γ₂ ⟨d₂ + (m - 1 - i.val), by omega⟩ = medialInv M (γ₁ i) := by
        dsimp only [γ₂, γ₁, σRev]
        rw [concatArcs_right _ _ _ (by dsimp only; omega), concatArcs_left _ _ i him]
        congr 2; apply Fin.ext; dsimp only; omega
      rw [← hEq]; exact (hU₂_sides ⟨d₂ + (m - 1 - i.val), by omega⟩).1
    have hγ₂_cross : ∀ i : Fin (d₂ + m), medialFaceOf M (medialInv M (γ₂ i)) ∈ U →
        medialFaceOf M (γ₂ i) ∈ U₂ ∧ medialFaceOf M (medialInv M (γ₂ i)) ∈ U₁ := by
      intro i hα
      have hid : d₂ ≤ i.val := by
        by_contra hlt
        have hEq : γ₂ i = γ (arcIdx a i.val) := by
          dsimp only [γ₂]; rw [concatArcs_left _ _ i (by omega), subArc_apply]
        rw [hEq] at hα; exact (hγ_sides _).2 hα
      refine ⟨(hU₂_sides i).1, ?_⟩
      have hi2 := i.isLt
      have hEq : γ₁ ⟨m - 1 - (i.val - d₂), by omega⟩ = medialInv M (γ₂ i) := by
        dsimp only [γ₁, γ₂, σRev]
        rw [concatArcs_left _ _ _ (by dsimp only; omega), concatArcs_right _ _ i hid,
          medialInv_apply_self]
      rw [← hEq]; exact (hU₁_sides ⟨m - 1 - (i.val - d₂), by omega⟩).1
    have hunion : ∀ f : M.Vert ⊕ M.Face, f ∈ U ↔ f ∈ U₁ ∨ f ∈ U₂ := by
      refine mem_union_of_componentCount_eq_one M hU_comp hU₁_sub hU₂_sub
        ⟨medialFaceOf M p₀, Or.inl hmem_p₀⟩ ?_
      intro p hp hαp
      by_cases h1 : ∃ i : Fin (m + d₁), p = γ₁ i ∨ p = medialInv M (γ₁ i)
      · rcases h1 with ⟨i, rfl | rfl⟩
        · obtain ⟨hl, hr⟩ := hγ₁_cross i hαp
          exact ⟨fun _ ↦ Or.inr hr, fun _ ↦ Or.inl hl⟩
        · rw [medialInv_apply_self] at hαp ⊢
          obtain ⟨hl, hr⟩ := hγ₁_cross i hp
          exact ⟨fun _ ↦ Or.inl hl, fun _ ↦ Or.inr hr⟩
      · by_cases h2 : ∃ i : Fin (d₂ + m), p = γ₂ i ∨ p = medialInv M (γ₂ i)
        · rcases h2 with ⟨i, rfl | rfl⟩
          · obtain ⟨hr, hl⟩ := hγ₂_cross i hαp
            exact ⟨fun _ ↦ Or.inl hl, fun _ ↦ Or.inr hr⟩
          · rw [medialInv_apply_self] at hαp ⊢
            obtain ⟨hr, hl⟩ := hγ₂_cross i hp
            exact ⟨fun _ ↦ Or.inr hr, fun _ ↦ Or.inl hl⟩
        · push Not at h1 h2
          rw [hU₁_out p h1, hU₂_out p h2]
    have hU₁_lt : U₁.card < U.card := by
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hU₁_sub, fun hEq ↦ ?_⟩
      exact Finset.disjoint_left.mp hdisj_U (hEq ▸ hU₂_sub hmem_r) hmem_r
    have hU₂_lt : U₂.card < U.card := by
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hU₂_sub, fun hEq ↦ ?_⟩
      exact Finset.disjoint_left.mp hdisj_U hmem_p₀ (hEq ▸ hU₁_sub hmem_p₀)
    have hU_le_R : U.card ≤ R.card := Finset.card_le_card hUR
    -- Both open arcs `(b, a)` and `(a, b)` must contain a corner of `U` (else smaller lens).
    have hcorn_ba : ∃ c : Fin L, 0 < arcDist b c ∧ arcDist b c < d₁ ∧
        IsMedCorner M U (dartVertMk (medialRot M) (γ c)) := by
      by_contra hno; push Not at hno
      have hc_le : cornerCount M U₁ ≤ 2 := by
        rw [cornerCount_eq_ncard_cycle M hγ₁_cyc hU₁_props.2.2.1]
        have hsub : ({i : Fin (m + d₁) |
            IsMedCorner M U₁ (dartVertMk (medialRot M) (γ₁ i))} : Set _) ⊆
            {⟨0, by omega⟩, ⟨m, by omega⟩} := by
          intro i hi
          change IsMedCorner M U₁ (dartVertMk (medialRot M) (γ₁ i)) at hi
          rw [hU₁_corn i] at hi
          rcases hi with h0 | hm' | ⟨hgt, hcu⟩
          · exact Or.inl (Fin.ext h0)
          · exact Or.inr (Fin.ext hm')
          · exfalso
            have hi2 := i.isLt
            have hd_eq : arcDist b (arcIdx b (i.val - m)) = i.val - m :=
              arcDist_arcIdx b (lt_trans (by omega) (arcDist_lt b a))
            exact hno (arcIdx b (i.val - m)) (by omega) (by omega) hcu
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
          ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton]))
      have hlens := isLens_of_isConvexDisk_cornerCount_le_two M hU₁_conv hc_le
      have := hRmin U₁ hlens
      omega
    have hcorn_ab : ∃ c : Fin L, 0 < arcDist a c ∧ arcDist a c < d₂ ∧
        IsMedCorner M U (dartVertMk (medialRot M) (γ c)) := by
      by_contra hno; push Not at hno
      have hc_le : cornerCount M U₂ ≤ 2 := by
        rw [cornerCount_eq_ncard_cycle M hγ₂_cyc hU₂_props.2.2.1]
        have hsub : ({i : Fin (d₂ + m) |
            IsMedCorner M U₂ (dartVertMk (medialRot M) (γ₂ i))} : Set _) ⊆
            {⟨0, by omega⟩, ⟨d₂, by omega⟩} := by
          intro i hi
          change IsMedCorner M U₂ (dartVertMk (medialRot M) (γ₂ i)) at hi
          rw [hU₂_corn i] at hi
          rcases hi with h0 | hd' | ⟨hpos, hlt, hcu⟩
          · exact Or.inl (Fin.ext h0)
          · exact Or.inr (Fin.ext hd')
          · exfalso
            have hd_eq : arcDist a (arcIdx a i.val) = i.val :=
              arcDist_arcIdx a (lt_trans hlt (arcDist_lt a b))
            exact hno (arcIdx a i.val) (by omega) (by omega) hcu
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
          ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton]))
      have hlens := isLens_of_isConvexDisk_cornerCount_le_two M hU₂_conv hc_le
      have := hRmin U₂ hlens
      omega
    exact ⟨b, m, hm, σ, U₁, U₂, hba, hb_str, hU₁_conv, hU₂_conv, hU₁_sub, hU₂_sub, hdisj_U,
      hunion, hU₁_lt, hU₂_lt, hγ₁_cyc, hU₁_sides, hU₁_out, hγ₂_cyc, hU₂_sides, hU₂_out,
      hU₁_corn, hU₂_corn, hcorn_ba, hcorn_ab, fun _ ↦ rfl, hσ_int, hr_eq⟩
  · exfalso
    have hU_le_R : U.card ≤ R.card := Finset.card_le_card hUR
    rcases hS_or with hS_lens | hS_td
    · have := hRmin S hS_lens; omega
    · obtain ⟨L₀, hL₀_sub, hL₀_lens⟩ := exists_lens_subset_of_teardrop M hS_td
      have hL₀_le : L₀.card ≤ S.card := Finset.card_le_card hL₀_sub
      have := hRmin L₀ hL₀_lens; omega

end PolyhedralChord

end SimpleGraph
