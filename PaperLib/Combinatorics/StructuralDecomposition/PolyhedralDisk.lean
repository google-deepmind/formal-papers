module

public import PaperLib.Combinatorics.StructuralDecomposition.PolyhedralCycle

/-!
# Convex Medial Disks and Cycle-Splicing Combinators

Develops the convex-disk geometry and cycle-splicing combinators on the $4$-regular medial map
$\mathrm{Med}(M)$ of a `PolyhedralMap` $M$:

- `region_subset_of_cycle_edges_in`, `mem_union_of_componentCount_eq_one`, and
  `eq_of_same_boundary_cycle`: connectivity lemmas comparing medial face regions separated by
  simple medial cycles.
- `arcDist`, `arcIdx`, `subArc`, `concatArcs`, and `cycleRev0`: algebraic arc-splicing and
  cycle-reversal combinators on `Fin L`.
- `IsConvexDisk`, `isConvexDisk_of_minimal_lens`, `exists_boundary_cycle_of_isConvexDisk`, and
  `boundary_cycle_props_of_isConvexDisk`: extracts the unique simple boundary cycle $\gamma$ of
  every convex medial disk from the single non-interior orbit of `cappedRot M U`.
-/

@[expose] public section

namespace SimpleGraph

section PolyhedralDisk

open Equiv Equiv.Perm TauCeti

variable {D : Type} [Fintype D]

/-! ### 1. Connectivity, Subset, Partition, and Cycle-Splicing Combinators -/

private theorem isPretransitive_of_componentCount_eq_one (M : PolyhedralMap D)
    {A : Finset (M.Vert ⊕ M.Face)} (hc : componentCount M A = 1) :
    MulAction.IsPretransitive
      (Subgroup.closure ({cappedRot M A, cappedInv M A} : Set (Perm (MedDartSub M A))))
      (MedDartSub M A) := by
  rw [componentCount_def] at hc
  let G : Subgroup (Perm (MedDartSub M A)) :=
    Subgroup.closure ({cappedRot M A, cappedInv M A} : Set (Perm (MedDartSub M A)))
  have hsub : Subsingleton (MulAction.orbitRel.Quotient G (MedDartSub M A)) :=
    (Nat.card_eq_one_iff_unique.mp hc).1
  refine ⟨fun x y ↦ ?_⟩
  have hEq : Quotient.mk (MulAction.orbitRel G (MedDartSub M A)) y =
      Quotient.mk (MulAction.orbitRel G (MedDartSub M A)) x := Subsingleton.elim _ _
  exact Quotient.exact hEq

private theorem closure_invariant_two {X : Type*} (a b : Perm X) (P : X → Prop)
    (ha : ∀ x : X, P (a x) ↔ P x) (hb : ∀ x : X, P (b x) ↔ P x) :
    ∀ g ∈ Subgroup.closure ({a, b} : Set (Perm X)), ∀ x : X, P (g x) ↔ P x := by
  intro g hg
  refine Subgroup.closure_induction
    (fun s hs ↦ by
      rcases hs with rfl | rfl
      · exact ha
      · exact hb)
    (fun _ ↦ Iff.rfl)
    (fun s t _ _ hs ht x ↦ (hs (t x)).trans (ht x))
    (fun s _ hs x ↦ by
      have h1 : s (s⁻¹ x) = x := by rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
      exact (hs (s⁻¹ x)).symm.trans (by rw [h1])) hg

/-- If `medCompl M U` is connected, `S` only changes membership across edges of a cycle `γ` whose
every edge has at least one incident face in `U`, and some face lies outside both `U` and `S`,
then `S ⊆ U`. -/
theorem region_subset_of_cycle_edges_in (M : PolyhedralMap D)
    {U S : Finset (M.Vert ⊕ M.Face)} {L : ℕ} {γ : Fin L → D × Bool}
    (hcompC : componentCount M (medCompl M U) = 1)
    (hS_out : ∀ p : D × Bool, (∀ i : Fin L, p ≠ γ i ∧ p ≠ medialInv M (γ i)) →
      (medialFaceOf M p ∈ S ↔ medialFaceOf M (medialInv M p) ∈ S))
    (hγ_in_U : ∀ i : Fin L,
      medialFaceOf M (γ i) ∈ U ∨ medialFaceOf M (medialInv M (γ i)) ∈ U)
    (hwit : ∃ f : M.Vert ⊕ M.Face, f ∉ U ∧ f ∉ S) :
    S ⊆ U := by
  classical
  let C := medCompl M U
  let G : Subgroup (Perm (MedDartSub M C)) :=
    Subgroup.closure ({cappedRot M C, cappedInv M C} : Set (Perm (MedDartSub M C)))
  have hpre : MulAction.IsPretransitive G (MedDartSub M C) :=
    isPretransitive_of_componentCount_eq_one M hcompC
  let P (x : MedDartSub M C) : Prop := medialFaceOf M x.val ∉ S
  have hP_face : ∀ x : MedDartSub M C, P (cappedFaceRot M C x) ↔ P x := fun x ↦ by
    change medialFaceOf M (medialFaceRot M x.val) ∉ S ↔ medialFaceOf M x.val ∉ S
    rw [medialFaceOf_faceRot]
  have hP_inv : ∀ x : MedDartSub M C, P (cappedInv M C x) ↔ P x := fun x ↦ by
    by_cases hmem : medialFaceOf M (medialInv M x.val) ∈ C
    · have hx1 : medialFaceOf M x.val ∉ U := (mem_medCompl M U _).mp x.mem
      have hx2 : medialFaceOf M (medialInv M x.val) ∉ U := (mem_medCompl M U _).mp hmem
      have hnot : ∀ i : Fin L, x.val ≠ γ i ∧ x.val ≠ medialInv M (γ i) := fun i ↦
        ⟨fun hEq ↦ by
          rcases hγ_in_U i with h1 | h2
          · rw [← hEq] at h1; exact hx1 h1
          · rw [← hEq] at h2; exact hx2 h2,
         fun hEq ↦ by
          rcases hγ_in_U i with h1 | h2
          · have h' : medialInv M x.val = γ i := by rw [hEq, medialInv_apply_self]
            rw [← h'] at h1; exact hx2 h1
          · rw [← hEq] at h2; exact hx1 h2⟩
      change medialFaceOf M (cappedInv M C x).val ∉ S ↔ medialFaceOf M x.val ∉ S
      rw [cappedInv_apply_of_mem M C x hmem]
      exact not_congr (hS_out x.val hnot).symm
    · rw [cappedInv_apply_of_notMem M C x hmem]
  have hP_rot : ∀ x : MedDartSub M C, P (cappedRot M C x) ↔ P x := fun x ↦ by
    have hmul : cappedRot M C x = cappedInv M C (cappedFaceRot M C x) := rfl
    rw [hmul, hP_inv, hP_face]
  have hP_G := closure_invariant_two (cappedRot M C) (cappedInv M C) P hP_rot hP_inv
  obtain ⟨f₀, hf₀U, hf₀S⟩ := hwit
  obtain ⟨v₀, hv₀⟩ := (medialFaceEquiv M).surjective f₀
  obtain ⟨p₀, rfl⟩ := dartVert_exists_rep _ v₀
  rw [medialFaceEquiv_mk] at hv₀
  let q₀ : MedDartSub M C := ⟨p₀, (mem_medCompl M U _).mpr (hv₀.symm ▸ hf₀U)⟩
  have hPq₀ : P q₀ := by change medialFaceOf M p₀ ∉ S; rwa [hv₀]
  intro f hfS
  by_contra hfU
  obtain ⟨v, hv⟩ := (medialFaceEquiv M).surjective f
  obtain ⟨p, rfl⟩ := dartVert_exists_rep _ v
  rw [medialFaceEquiv_mk] at hv
  let q : MedDartSub M C := ⟨p, (mem_medCompl M U _).mpr (hv.symm ▸ hfU)⟩
  obtain ⟨⟨g, hg⟩, hgp⟩ := hpre.exists_smul_eq q₀ q
  have hPq : P q := by
    have h1 := (hP_G g hg q₀).mpr hPq₀
    rwa [show g q₀ = q from hgp] at h1
  exact hPq (hv.symm ▸ hfS)

/-- If `U` is connected, `U₁, U₂ ⊆ U`, some face lies in `U₁` or `U₂`, and no interior edge of
`U` crosses between `U₁ ∪ U₂` and `U \ (U₁ ∪ U₂)`, then every face of `U` lies in `U₁` or `U₂`.
-/
theorem mem_union_of_componentCount_eq_one (M : PolyhedralMap D)
    {U U₁ U₂ : Finset (M.Vert ⊕ M.Face)}
    (hcomp : componentCount M U = 1)
    (hsub₁ : U₁ ⊆ U) (hsub₂ : U₂ ⊆ U)
    (hne : ∃ f : M.Vert ⊕ M.Face, f ∈ U₁ ∨ f ∈ U₂)
    (hint : ∀ p : D × Bool, medialFaceOf M p ∈ U → medialFaceOf M (medialInv M p) ∈ U →
      ((medialFaceOf M p ∈ U₁ ∨ medialFaceOf M p ∈ U₂) ↔
        (medialFaceOf M (medialInv M p) ∈ U₁ ∨ medialFaceOf M (medialInv M p) ∈ U₂))) :
    ∀ f : M.Vert ⊕ M.Face, f ∈ U ↔ f ∈ U₁ ∨ f ∈ U₂ := by
  classical
  let G : Subgroup (Perm (MedDartSub M U)) :=
    Subgroup.closure ({cappedRot M U, cappedInv M U} : Set (Perm (MedDartSub M U)))
  have hpre : MulAction.IsPretransitive G (MedDartSub M U) :=
    isPretransitive_of_componentCount_eq_one M hcomp
  let P (x : MedDartSub M U) : Prop := medialFaceOf M x.val ∈ U₁ ∨ medialFaceOf M x.val ∈ U₂
  have hP_face : ∀ x : MedDartSub M U, P (cappedFaceRot M U x) ↔ P x := fun x ↦ by
    dsimp only [P]; rw [cappedFaceRot_val, medialFaceOf_faceRot]
  have hP_inv : ∀ x : MedDartSub M U, P (cappedInv M U x) ↔ P x := fun x ↦ by
    by_cases hmem : medialFaceOf M (medialInv M x.val) ∈ U
    · dsimp only [P]
      rw [cappedInv_apply_of_mem M U x hmem]
      exact (hint x.val x.mem hmem).symm
    · rw [cappedInv_apply_of_notMem M U x hmem]
  have hP_rot : ∀ x : MedDartSub M U, P (cappedRot M U x) ↔ P x := fun x ↦ by
    have hmul : cappedRot M U x = cappedInv M U (cappedFaceRot M U x) := rfl
    rw [hmul, hP_inv, hP_face]
  have hP_G := closure_invariant_two (cappedRot M U) (cappedInv M U) P hP_rot hP_inv
  obtain ⟨f₀, hf₀⟩ := hne
  have hf₀U : f₀ ∈ U := hf₀.elim (fun h ↦ hsub₁ h) (fun h ↦ hsub₂ h)
  obtain ⟨v₀, hv₀⟩ := (medialFaceEquiv M).surjective f₀
  obtain ⟨p₀, rfl⟩ := dartVert_exists_rep _ v₀
  rw [medialFaceEquiv_mk] at hv₀
  let q₀ : MedDartSub M U := ⟨p₀, hv₀.symm ▸ hf₀U⟩
  have hPq₀ : P q₀ := by dsimp only [P]; rwa [hv₀]
  intro f
  refine ⟨fun hfU ↦ ?_, fun hf ↦ hf.elim (fun h ↦ hsub₁ h) (fun h ↦ hsub₂ h)⟩
  obtain ⟨v, hv⟩ := (medialFaceEquiv M).surjective f
  obtain ⟨p, rfl⟩ := dartVert_exists_rep _ v
  rw [medialFaceEquiv_mk] at hv
  let q : MedDartSub M U := ⟨p, hv.symm ▸ hfU⟩
  obtain ⟨⟨g, hg⟩, hgp⟩ := hpre.exists_smul_eq q₀ q
  have hPq : P q := by
    have h1 := (hP_G g hg q₀).mpr hPq₀
    rwa [show g q₀ = q from hgp] at h1
  dsimp only [P] at hPq
  rwa [hv] at hPq

/-- Two medial face regions sharing the exact same oriented boundary cycle are equal. -/
theorem eq_of_same_boundary_cycle (M : PolyhedralMap D)
    {U R : Finset (M.Vert ⊕ M.Face)} {L : ℕ} {γ : Fin L → D × Bool} (hL : 0 < L)
    (hU_sides : ∀ i : Fin L,
      medialFaceOf M (γ i) ∈ U ∧ medialFaceOf M (medialInv M (γ i)) ∉ U)
    (hU_out : ∀ p : D × Bool, (∀ i : Fin L, p ≠ γ i ∧ p ≠ medialInv M (γ i)) →
      (medialFaceOf M p ∈ U ↔ medialFaceOf M (medialInv M p) ∈ U))
    (hR_sides : ∀ i : Fin L,
      medialFaceOf M (γ i) ∈ R ∧ medialFaceOf M (medialInv M (γ i)) ∉ R)
    (hR_out : ∀ p : D × Bool, (∀ i : Fin L, p ≠ γ i ∧ p ≠ medialInv M (γ i)) →
      (medialFaceOf M p ∈ R ↔ medialFaceOf M (medialInv M p) ∈ R)) :
    U = R := by
  classical
  let P (p : D × Bool) : Prop := medialFaceOf M p ∈ U ↔ medialFaceOf M p ∈ R
  have hP_face : ∀ p : D × Bool, P (medialFaceRot M p) ↔ P p := fun p ↦ by
    dsimp only [P]; rw [medialFaceOf_faceRot]
  have hP_inv : ∀ p : D × Bool, P (medialInv M p) ↔ P p := fun p ↦ by
    by_cases hcy : ∃ i : Fin L, p = γ i ∨ p = medialInv M (γ i)
    · rcases hcy with ⟨i, rfl | rfl⟩
      · exact ⟨fun _ ↦ ⟨fun _ ↦ (hR_sides i).1, fun _ ↦ (hU_sides i).1⟩,
          fun _ ↦ ⟨fun h ↦ absurd h (hU_sides i).2, fun h ↦ absurd h (hR_sides i).2⟩⟩
      · rw [medialInv_apply_self]
        exact ⟨fun _ ↦ ⟨fun h ↦ absurd h (hU_sides i).2,
            fun h ↦ absurd h (hR_sides i).2⟩,
          fun _ ↦ ⟨fun _ ↦ (hR_sides i).1, fun _ ↦ (hU_sides i).1⟩⟩
    · push Not at hcy
      dsimp only [P]
      rw [← hU_out p hcy, ← hR_out p hcy]
  have hP_rot : ∀ p : D × Bool, P (medialRot M p) ↔ P p := fun p ↦ by
    have hmul : medialRot M p = medialInv M (medialFaceRot M p) := by
      change medialRot M p = medialInv M ((medialInv M * medialRot M) p)
      rw [Perm.mul_apply, medialInv_apply_self]
    rw [hmul, hP_inv, hP_face]
  have hP_G := closure_invariant_two (medialRot M) (medialInv M) P hP_rot hP_inv
  have hP0 : P (γ ⟨0, hL⟩) :=
    ⟨fun _ ↦ (hR_sides ⟨0, hL⟩).1, fun _ ↦ (hU_sides ⟨0, hL⟩).1⟩
  ext f
  obtain ⟨v, hv⟩ := (medialFaceEquiv M).surjective f
  obtain ⟨p, rfl⟩ := dartVert_exists_rep _ v
  rw [medialFaceEquiv_mk] at hv
  obtain ⟨⟨g, hg⟩, hgp⟩ := (medial_pretransitive M).exists_smul_eq (γ ⟨0, hL⟩) p
  have hPp : P p := by
    have h1 := (hP_G g hg (γ ⟨0, hL⟩)).mpr hP0
    rwa [show g (γ ⟨0, hL⟩) = p from hgp] at h1
  dsimp only [P] at hPp
  rwa [hv] at hPp

/-- Forward cyclic distance from `a` to `b` on `Fin L`. -/
def arcDist {L : ℕ} (a b : Fin L) : ℕ :=
  (b.val + L - a.val) % L

@[simp]
theorem arcDist_self {L : ℕ} (a : Fin L) : arcDist a a = 0 := by
  dsimp only [arcDist]
  have ha := a.isLt
  have : a.val + L - a.val = L := by omega
  rw [this, Nat.mod_self]

theorem arcDist_pos_of_ne {L : ℕ} {a b : Fin L} (hne : a ≠ b) : 0 < arcDist a b := by
  dsimp only [arcDist]
  have ha := a.isLt; have hb := b.isLt; have hval : a.val ≠ b.val := Fin.val_ne_of_ne hne
  by_cases hlt : a.val < b.val
  · have : b.val + L - a.val = (b.val - a.val) + L := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem arcDist_lt {L : ℕ} (a b : Fin L) : arcDist a b < L :=
  Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 a))

theorem arcDist_add_symm {L : ℕ} {a b : Fin L} (hne : a ≠ b) :
    arcDist a b + arcDist b a = L := by
  dsimp only [arcDist]
  have ha := a.isLt; have hb := b.isLt; have hval : a.val ≠ b.val := Fin.val_ne_of_ne hne
  by_cases hlt : a.val < b.val
  · have h1 : (b.val + L - a.val) % L = b.val - a.val := by
      have : b.val + L - a.val = (b.val - a.val) + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (a.val + L - b.val) % L = a.val + L - b.val := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]; omega
  · have h1 : (b.val + L - a.val) % L = b.val + L - a.val := Nat.mod_eq_of_lt (by omega)
    have h2 : (a.val + L - b.val) % L = a.val - b.val := by
      have : a.val + L - b.val = (a.val - b.val) + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]; omega

theorem arcDist_cycleNext_self {L : ℕ} (hL : 2 ≤ L) (a : Fin L) :
    arcDist a (cycleNext a) = 1 := by
  dsimp only [arcDist]
  rw [cycleNext_val]
  have ha := a.isLt
  by_cases hlast : a.val + 1 = L
  · rw [hlast, Nat.mod_self, zero_add]
    have hsub : L - a.val = 1 := by omega
    rw [hsub, Nat.mod_eq_of_lt (by omega)]
  · have hm : (a.val + 1) % L = a.val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hm]
    have : a.val + 1 + L - a.val = 1 + L := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem arcDist_eq_zero_iff {L : ℕ} (a b : Fin L) : arcDist a b = 0 ↔ a = b := by
  constructor
  · intro h
    by_contra hne
    have := arcDist_pos_of_ne hne
    omega
  · rintro rfl; exact arcDist_self a

/-- Forward index shifted by `k` steps from `a` on `Fin L`. -/
def arcIdx {L : ℕ} (a : Fin L) (k : ℕ) : Fin L :=
  ⟨(a.val + k) % L, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 a))⟩

@[simp]
theorem arcIdx_zero {L : ℕ} (a : Fin L) : arcIdx a 0 = a :=
  Fin.ext (by dsimp only [arcIdx]; rw [add_zero, Nat.mod_eq_of_lt a.isLt])

theorem arcIdx_succ {L : ℕ} (a : Fin L) (k : ℕ) :
    arcIdx a (k + 1) = cycleNext (arcIdx a k) := by
  apply Fin.ext
  rw [cycleNext_val]
  dsimp only [arcIdx]
  rw [← add_assoc, Nat.mod_add_mod]

theorem arcIdx_add {L : ℕ} (a : Fin L) (m n : ℕ) :
    arcIdx (arcIdx a m) n = arcIdx a (m + n) := by
  apply Fin.ext
  dsimp only [arcIdx]
  rw [Nat.mod_add_mod, add_assoc]

theorem arcIdx_arcDist {L : ℕ} (a b : Fin L) : arcIdx a (arcDist a b) = b := by
  apply Fin.ext
  dsimp only [arcIdx, arcDist]
  have ha := a.isLt; have hb := b.isLt
  by_cases hle : a.val ≤ b.val
  · have h1 : (b.val + L - a.val) % L = b.val - a.val := by
      have : b.val + L - a.val = (b.val - a.val) + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, Nat.add_sub_of_le hle, Nat.mod_eq_of_lt hb]
  · have h1 : (b.val + L - a.val) % L = b.val + L - a.val := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : a.val + (b.val + L - a.val) = b.val + L := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hb]

theorem arcDist_arcIdx {L : ℕ} (a : Fin L) {k : ℕ} (hk : k < L) :
    arcDist a (arcIdx a k) = k := by
  dsimp only [arcDist, arcIdx]
  have ha := a.isLt
  by_cases hsum : a.val + k < L
  · rw [Nat.mod_eq_of_lt hsum]
    have : a.val + k + L - a.val = k + L := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  · have hm : (a.val + k) % L = a.val + k - L := by
      have h1 : a.val + k = (a.val + k - L) + L := by omega
      conv_lhs => rw [h1]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hm]
    have : a.val + k - L + L - a.val = k := by omega
    rw [this, Nat.mod_eq_of_lt hk]

theorem arcDist_tri {L : ℕ} {a b c : Fin L} (h : arcDist a c < arcDist a b) :
    arcDist a c + arcDist c b = arcDist a b := by
  set k := arcDist a c
  set d := arcDist a b
  have hlt : d - k < L := lt_of_le_of_lt (Nat.sub_le _ _) (arcDist_lt a b)
  have hb : arcIdx c (d - k) = b := by
    have hc : arcIdx a k = c := arcIdx_arcDist a c
    rw [← hc, arcIdx_add, Nat.add_sub_of_le (le_of_lt h)]
    exact arcIdx_arcDist a b
  have hcb : arcDist c b = d - k := by
    rw [← hb, arcDist_arcIdx c hlt]
  omega

theorem cyclePrev_arcIdx {L : ℕ} (a : Fin L) {k : ℕ} (hk : 0 < k) :
    cyclePrev (arcIdx a k) = arcIdx a (k - 1) := by
  have h1 : cycleNext (arcIdx a (k - 1)) = arcIdx a k := by
    rw [← arcIdx_succ, Nat.sub_add_cancel hk]
  exact (congrArg cyclePrev h1.symm).trans (cyclePrev_cycleNext _)

/-- Forward sub-arc of a cycle `γ : Fin L → D × Bool` from `a` to `b` (`arcDist a b` darts). -/
def subArc {L : ℕ} (γ : Fin L → D × Bool) (a b : Fin L) : Fin (arcDist a b) → D × Bool :=
  fun k ↦ γ (arcIdx a k.val)

omit [Fintype D] in
@[simp]
theorem subArc_apply {L : ℕ} (γ : Fin L → D × Bool) (a b : Fin L) (k : Fin (arcDist a b)) :
    subArc γ a b k = γ (arcIdx a k.val) := rfl

omit [Fintype D] in
theorem subArc_last {L : ℕ} (γ : Fin L → D × Bool) {a b : Fin L} (hne : a ≠ b) :
    subArc γ a b ⟨arcDist a b - 1, Nat.sub_lt (arcDist_pos_of_ne hne) Nat.one_pos⟩ =
      γ (cyclePrev b) := by
  dsimp only [subArc]
  congr 1
  have h1 : cycleNext (arcIdx a (arcDist a b - 1)) = b := by
    rw [← arcIdx_succ, Nat.sub_add_cancel (arcDist_pos_of_ne hne), arcIdx_arcDist]
  have h2 : arcIdx a (arcDist a b - 1) = cyclePrev b :=
    (cyclePrev_cycleNext (arcIdx a (arcDist a b - 1))).symm.trans (congrArg cyclePrev h1)
  exact h2

theorem subArc_inj (M : PolyhedralMap D) {L : ℕ} {γ : Fin L → D × Bool}
    (hγ : IsMedialSimpleCycle M γ) (a b : Fin L) :
    Function.Injective
      (fun k : Fin (arcDist a b) ↦ dartVertMk (medialRot M) (subArc γ a b k)) := by
  intro k₁ k₂ hEq
  have hidx : arcIdx a k₁.val = arcIdx a k₂.val := hγ.2.1 hEq
  have h1 := arcDist_arcIdx a (lt_trans k₁.isLt (arcDist_lt a b))
  have h2 := arcDist_arcIdx a (lt_trans k₂.isLt (arcDist_lt a b))
  exact Fin.ext (by rw [← h1, hidx, h2])

theorem subArc_step (M : PolyhedralMap D) {L : ℕ} {γ : Fin L → D × Bool}
    (hγ : IsMedialSimpleCycle M γ) (a b : Fin L) (k : ℕ) (hk : k + 1 < arcDist a b) :
    dartVertMk (medialRot M) (medialInv M (subArc γ a b ⟨k, by omega⟩)) =
      dartVertMk (medialRot M) (subArc γ a b ⟨k + 1, hk⟩) := by
  rw [subArc_apply, subArc_apply, hγ.2.2, ← arcIdx_succ]

/-- Reversal of a medial cycle `γ : Fin L → D × Bool` keeping base vertex `v(γ 0)` at `0`. -/
def cycleRev0 (M : PolyhedralMap D) {L : ℕ} (γ : Fin L → D × Bool) : Fin L → D × Bool :=
  fun i ↦ medialInv M (γ (cyclePrev ⟨(L - i.val) % L,
    Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i))⟩))

@[simp]
theorem cycleRev0_zero (M : PolyhedralMap D) {L : ℕ} (γ : Fin L → D × Bool) (hL : 0 < L) :
    cycleRev0 M γ ⟨0, hL⟩ = medialInv M (γ (cyclePrev ⟨0, hL⟩)) := by
  dsimp only [cycleRev0]
  congr 3
  apply Fin.ext
  dsimp only
  rw [Nat.sub_zero, Nat.mod_self]

theorem isMedialSimpleCycle_cycleRev0 (M : PolyhedralMap D) {L : ℕ} {γ : Fin L → D × Bool}
    (hγ : IsMedialSimpleCycle M γ) :
    IsMedialSimpleCycle M (cycleRev0 M γ) ∧
    (∀ i : Fin L,
      dartVertMk (medialRot M) (cycleRev0 M γ i) =
        dartVertMk (medialRot M) (γ ⟨(L - i.val) % L,
          Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i))⟩)) ∧
    (∀ i : Fin L,
      cycleRev0 M γ (cyclePrev i) =
        medialInv M (γ ⟨(L - i.val) % L,
          Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i))⟩)) := by
  rcases hγ with ⟨hL, hinj, hstep⟩
  have hidx_val : ∀ i : Fin L,
      dartVertMk (medialRot M) (cycleRev0 M γ i) =
        dartVertMk (medialRot M) (γ ⟨(L - i.val) % L,
          Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i))⟩) := fun i ↦ by
    dsimp only [cycleRev0]
    rw [hstep, cycleNext_cyclePrev]
  have hprev_eq : ∀ i : Fin L,
      cycleRev0 M γ (cyclePrev i) =
        medialInv M (γ ⟨(L - i.val) % L,
          Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i))⟩) := fun i ↦ by
    dsimp only [cycleRev0]
    congr 2
    apply Fin.ext
    rw [cyclePrev_val]
    dsimp only
    rw [cyclePrev_val]
    have hi := i.isLt
    by_cases h0 : i.val = 0
    · rw [h0, zero_add, Nat.sub_zero, Nat.mod_self]
      have h1 : (L - 1) % L = L - 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have h2 : (L - (L - 1)) % L = 1 := by
        have : L - (L - 1) = 1 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      rw [h2]
      have h3 : 1 + L - 1 = L := by omega
      rw [h3, Nat.mod_self]
    · have h1 : (i.val + L - 1) % L = i.val - 1 := by
        have : i.val + L - 1 = (i.val - 1) + L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      by_cases hi1 : i.val = 1
      · rw [hi1, Nat.sub_self, Nat.sub_zero, Nat.mod_self, zero_add]
      · have h2 : (L - (i.val - 1)) % L = L - i.val + 1 := by
          have : L - (i.val - 1) = L - i.val + 1 := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        rw [h2]
        have h3 : L - i.val + 1 + L - 1 = (L - i.val) + L := by omega
        rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hinj' :
      Function.Injective (fun i : Fin L ↦ dartVertMk (medialRot M) (cycleRev0 M γ i)) := by
    intro i j hEq
    dsimp only at hEq
    rw [hidx_val i, hidx_val j] at hEq
    have hval := congrArg Fin.val (hinj hEq)
    dsimp only at hval
    have hi := i.isLt; have hj := j.isLt
    apply Fin.ext
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    · omega
    · rw [hi0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
    · rw [hj0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
  have hstep' : ∀ i : Fin L,
      dartVertMk (medialRot M) (medialInv M (cycleRev0 M γ i)) =
        dartVertMk (medialRot M) (cycleRev0 M γ (cycleNext i)) := fun i ↦ by
    have h1 := hprev_eq (cycleNext i)
    rw [cyclePrev_cycleNext] at h1
    rw [hidx_val (cycleNext i), h1, medialInv_apply_self]
  exact ⟨⟨hL, hinj', hstep'⟩, hidx_val, hprev_eq⟩

/-- Concatenation of two open medial arcs `σ` and `τ`. -/
def concatArcs {m n : ℕ} (σ : Fin m → D × Bool) (τ : Fin n → D × Bool) :
    Fin (m + n) → D × Bool :=
  fun i ↦ if h : i.val < m then σ ⟨i.val, h⟩ else τ ⟨i.val - m, by omega⟩

omit [Fintype D] in
@[simp]
theorem concatArcs_left {m n : ℕ} (σ : Fin m → D × Bool) (τ : Fin n → D × Bool)
    (i : Fin (m + n)) (hi : i.val < m) :
    concatArcs σ τ i = σ ⟨i.val, hi⟩ := by
  simp only [concatArcs, hi, ↓reduceDIte]

omit [Fintype D] in
@[simp]
theorem concatArcs_right {m n : ℕ} (σ : Fin m → D × Bool) (τ : Fin n → D × Bool)
    (i : Fin (m + n)) (hi : m ≤ i.val) :
    concatArcs σ τ i = τ ⟨i.val - m, by omega⟩ := by
  have hnot : ¬ i.val < m := by omega
  simp only [concatArcs, hnot, ↓reduceDIte]

omit [Fintype D] in
theorem concatArcs_cyclePrev {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (σ : Fin m → D × Bool) (τ : Fin n → D × Bool) (i : Fin (m + n)) :
    (i.val = 0 → concatArcs σ τ (cyclePrev i) = τ ⟨n - 1, by omega⟩) ∧
    (∀ h1 : 0 < i.val, ∀ h2 : i.val < m,
      concatArcs σ τ (cyclePrev i) = σ ⟨i.val - 1, by omega⟩) ∧
    (i.val = m → concatArcs σ τ (cyclePrev i) = σ ⟨m - 1, by omega⟩) ∧
    (∀ h1 : m < i.val,
      concatArcs σ τ (cyclePrev i) = τ ⟨i.val - m - 1, by omega⟩) := by
  have hi := i.isLt
  refine ⟨fun h0 ↦ ?_, fun h1 h2 ↦ ?_, fun hEq ↦ ?_, fun h1 ↦ ?_⟩
  · have hp : (cyclePrev i).val = m + n - 1 := by
      rw [cyclePrev_val, h0, zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [concatArcs_right _ _ _ (by omega)]
    congr 1; apply Fin.ext; dsimp only; omega
  · have hp : (cyclePrev i).val = i.val - 1 := by
      rw [cyclePrev_val]
      have : i.val + (m + n) - 1 = (i.val - 1) + (m + n) := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [concatArcs_left _ _ _ (by omega)]
    congr 1; apply Fin.ext; exact hp
  · have hp : (cyclePrev i).val = m - 1 := by
      rw [cyclePrev_val]
      have : i.val + (m + n) - 1 = (m - 1) + (m + n) := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [concatArcs_left _ _ _ (by omega)]
    congr 1; apply Fin.ext; exact hp
  · have hp : (cyclePrev i).val = i.val - 1 := by
      rw [cyclePrev_val]
      have : i.val + (m + n) - 1 = (i.val - 1) + (m + n) := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [concatArcs_right _ _ _ (by omega)]
    congr 1; apply Fin.ext; dsimp only; omega

theorem isMedialSimpleCycle_concatArcs (M : PolyhedralMap D) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n)
    {σ : Fin m → D × Bool} {τ : Fin n → D × Bool}
    (hσ_inj : Function.Injective (fun k : Fin m ↦ dartVertMk (medialRot M) (σ k)))
    (hτ_inj : Function.Injective (fun j : Fin n ↦ dartVertMk (medialRot M) (τ j)))
    (hdisj : ∀ (k : Fin m) (j : Fin n),
      dartVertMk (medialRot M) (σ k) ≠ dartVertMk (medialRot M) (τ j))
    (hσ_step : ∀ (k : ℕ) (hk : k + 1 < m),
      dartVertMk (medialRot M) (medialInv M (σ ⟨k, by omega⟩)) =
        dartVertMk (medialRot M) (σ ⟨k + 1, hk⟩))
    (hτ_step : ∀ (j : ℕ) (hj : j + 1 < n),
      dartVertMk (medialRot M) (medialInv M (τ ⟨j, by omega⟩)) =
        dartVertMk (medialRot M) (τ ⟨j + 1, hj⟩))
    (hjoin₁ : dartVertMk (medialRot M) (medialInv M (σ ⟨m - 1, by omega⟩)) =
      dartVertMk (medialRot M) (τ ⟨0, by omega⟩))
    (hjoin₂ : dartVertMk (medialRot M) (medialInv M (τ ⟨n - 1, by omega⟩)) =
      dartVertMk (medialRot M) (σ ⟨0, by omega⟩))
    (hno2 : m = 1 → n = 1 → medialInv M (σ ⟨0, by omega⟩) ≠ τ ⟨0, by omega⟩) :
    IsMedialSimpleCycle M (concatArcs σ τ) := by
  have hL3 : 3 ≤ m + n := by
    by_contra hlt
    have hm1 : m = 1 := by omega
    have hn1 : n = 1 := by omega
    have h1 : dartVertMk (medialRot M) (medialInv M (σ ⟨0, by omega⟩)) =
        dartVertMk (medialRot M) (τ ⟨0, by omega⟩) := by
      have : (⟨0, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by omega)
      rw [this]; exact hjoin₁
    have h2 : dartVertMk (medialRot M) (medialInv M (τ ⟨0, by omega⟩)) =
        dartVertMk (medialRot M) (σ ⟨0, by omega⟩) := by
      have : (⟨0, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by omega)
      rw [this]; exact hjoin₂
    have hpar := medial_no_parallel M (dartVertMk_eq_iff.mp h1)
      (by rw [medialInv_apply_self]; exact dartVertMk_eq_iff.mp h2.symm)
    exact hno2 hm1 hn1 hpar
  refine ⟨hL3, ?_, ?_⟩
  · intro i j hEq
    dsimp only at hEq
    by_cases hi : i.val < m <;> by_cases hj : j.val < m
    · rw [concatArcs_left _ _ i hi, concatArcs_left _ _ j hj] at hEq
      have := congrArg Fin.val (hσ_inj hEq); exact Fin.ext this
    · rw [concatArcs_left _ _ i hi, concatArcs_right _ _ j (by omega)] at hEq
      exact absurd hEq (hdisj _ _)
    · rw [concatArcs_right _ _ i (by omega), concatArcs_left _ _ j hj] at hEq
      exact absurd hEq.symm (hdisj _ _)
    · rw [concatArcs_right _ _ i (by omega), concatArcs_right _ _ j (by omega)] at hEq
      have := congrArg Fin.val (hτ_inj hEq); dsimp only at this; exact Fin.ext (by omega)
  · intro i
    have hi := i.isLt
    by_cases him : i.val < m
    · rw [concatArcs_left _ _ i him]
      by_cases hlast : i.val + 1 < m
      · have hn_val : (cycleNext i).val = i.val + 1 := by
          rw [cycleNext_val]; exact Nat.mod_eq_of_lt (by omega)
        rw [concatArcs_left _ _ (cycleNext i) (by omega)]
        have hf : (⟨(cycleNext i).val, by omega⟩ : Fin m) = ⟨i.val + 1, hlast⟩ := Fin.ext hn_val
        rw [hf]; exact hσ_step i.val hlast
      · have hEq : i.val = m - 1 := by omega
        have hn_val : (cycleNext i).val = m := by
          rw [cycleNext_val, Nat.mod_eq_of_lt (by omega)]; omega
        rw [concatArcs_right _ _ (cycleNext i) (by omega)]
        have hf1 : (⟨i.val, him⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext hEq
        have hf2 : (⟨(cycleNext i).val - m, by omega⟩ : Fin n) = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hf1, hf2]; exact hjoin₁
    · rw [concatArcs_right _ _ i (by omega)]
      by_cases hlast : i.val + 1 < m + n
      · have hn_val : (cycleNext i).val = i.val + 1 := by
          rw [cycleNext_val]; exact Nat.mod_eq_of_lt hlast
        rw [concatArcs_right _ _ (cycleNext i) (by omega)]
        have hf : (⟨(cycleNext i).val - m, by omega⟩ : Fin n) = ⟨i.val - m + 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hf]; exact hτ_step (i.val - m) (by omega)
      · have hEq : i.val - m = n - 1 := by omega
        have hn_val : (cycleNext i).val = 0 := by
          rw [cycleNext_val]
          have : i.val + 1 = m + n := by omega
          rw [this, Nat.mod_self]
        rw [concatArcs_left _ _ (cycleNext i) (by omega)]
        have hf1 : (⟨i.val - m, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext hEq
        have hf2 : (⟨(cycleNext i).val, by omega⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext hn_val
        rw [hf1, hf2]; exact hjoin₂

/-! ### 2. Convex Medial Disks and Boundary Cycle Extraction -/

/-- A **convex medial disk** is a nonempty proper locally convex face region `U` of `Med(M)` with
a single boundary cycle (`boundaryCycleCount M U = 1`). -/
def IsConvexDisk (M : PolyhedralMap D) (U : Finset (M.Vert ⊕ M.Face)) : Prop :=
  U.Nonempty ∧ U ≠ medAllFaces M ∧ IsLocallyConvex M U ∧ boundaryCycleCount M U = 1

/-- Every area-minimal medial lens is a convex medial disk. -/
theorem isConvexDisk_of_minimal_lens (M : PolyhedralMap D) {R : Finset (M.Vert ⊕ M.Face)}
    (hR : IsLens M R)
    (hmin : ∀ R' : Finset (M.Vert ⊕ M.Face), IsLens M R' → R.card ≤ R'.card) :
    IsConvexDisk M R := by
  obtain ⟨R₀, hsub, hR₀, _, hbd, _⟩ := exists_connected_lens_subset M hR
  have hEq : R₀ = R := Finset.eq_of_subset_of_card_le hsub (hmin R₀ hR₀)
  rw [← hEq]
  exact ⟨hR₀.1, hR₀.2.1, hR₀.2.2.1, hbd⟩

/-- Counting corners of `U` along a simple boundary cycle `γ` covering all corners of `U`. -/
theorem cornerCount_eq_ncard_cycle (M : PolyhedralMap D)
    {U : Finset (M.Vert ⊕ M.Face)} {L : ℕ} {γ : Fin L → D × Bool}
    (hγ : IsMedialSimpleCycle M γ)
    (hcov : ∀ v : dartVert (medialRot M),
      IsMedCorner M U v → ∃ i : Fin L, dartVertMk (medialRot M) (γ i) = v) :
    cornerCount M U =
      ({i : Fin L | IsMedCorner M U (dartVertMk (medialRot M) (γ i))} : Set (Fin L)).ncard := by
  classical
  let : Fintype (dartVert (medialRot M)) := @Fintype.ofFinite _ (Quotient.finite _)
  rw [cornerCount_def, Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  symm
  refine Finset.card_bij (fun i _ ↦ dartVertMk (medialRot M) (γ i))
    (fun i hi ↦ by
      rw [Set.mem_toFinset] at hi ⊢
      exact hi)
    (fun i _ j _ hEq ↦ hγ.2.1 hEq)
    (fun v hv ↦ by
      rw [Set.mem_toFinset] at hv
      obtain ⟨i, rfl⟩ := hcov v hv
      exact ⟨i, (Set.mem_toFinset).mpr hv, rfl⟩)

/-- Every convex medial disk `U` is bounded by a unique simple closed medial cycle `γ` (with `U`
on its left) enumerating all boundary darts of `U`, with exact corner/straight turn
characterization, connectivity of both `U` and `medCompl M U`, and `regionEulerCap M U = 1`. -/
theorem exists_boundary_cycle_of_isConvexDisk (M : PolyhedralMap D)
    {U : Finset (M.Vert ⊕ M.Face)} (hU : IsConvexDisk M U) :
    ∃ (L : ℕ) (γ : Fin L → D × Bool),
      IsMedialSimpleCycle M γ ∧
      (∀ i : Fin L, medialFaceOf M (γ i) ∈ U ∧ medialFaceOf M (medialInv M (γ i)) ∉ U) ∧
      (∀ p : D × Bool, medialFaceOf M p ∈ U → medialFaceOf M (medialInv M p) ∉ U →
        ∃ i : Fin L, p = γ i) ∧
      (∀ i : Fin L,
        let q := medialInv M (γ (cyclePrev i))
        (IsMedCorner M U (dartVertMk (medialRot M) (γ i)) ↔ γ i = (medialRot M ^ 3) q) ∧
        (IsMedStraight M U (dartVertMk (medialRot M) (γ i)) ↔ γ i = (medialRot M ^ 2) q)) ∧
      (∀ v : dartVert (medialRot M),
        IsMedCorner M U v → ∃ i : Fin L, dartVertMk (medialRot M) (γ i) = v) ∧
      (∀ v : dartVert (medialRot M),
        (∀ i : Fin L, dartVertMk (medialRot M) (γ i) ≠ v) →
          IsMedInterior M U v ∨ IsMedExterior M U v) ∧
      componentCount M U = 1 ∧ regionEulerCap M U = 1 ∧
      componentCount M (medCompl M U) = 1 := by
  classical
  rcases hU with ⟨hUne, hUprop, ⟨href, hpinch⟩, hbd1⟩
  have hno_ref : ∀ v : dartVert (medialRot M), ¬ IsMedReflex M U v :=
    (reflexCount_eq_zero_iff M U).mp href
  have hno_pinch : ∀ v : dartVert (medialRot M), ¬ IsMedPinch M U v :=
    (pinchCount_eq_zero_iff M U).mp hpinch
  let Bd : Type := {p : MedDartSub M U // medialFaceOf M (medialInv M p.val) ∉ U}
  have hBd_ne : Nonempty Bd := by
    by_contra hE
    rw [not_nonempty_iff] at hE
    have hclosed_inv : ∀ p : D × Bool,
        medialFaceOf M p ∈ U → medialFaceOf M (medialInv M p) ∈ U := fun p hp ↦ by
      by_contra hnot
      exact IsEmpty.false (⟨⟨p, hp⟩, hnot⟩ : Bd)
    have hclosed_rot : ∀ p : D × Bool,
        medialFaceOf M p ∈ U → medialFaceOf M (medialRot M p) ∈ U := fun p hp ↦ by
      have hmul : medialRot M p = medialInv M (medialFaceRot M p) := by
        change medialRot M p = medialInv M ((medialInv M * medialRot M) p)
        rw [Perm.mul_apply, medialInv_apply_self]
      rw [hmul]; apply hclosed_inv; rwa [medialFaceOf_faceRot]
    have hclosed_G : ∀ g ∈ Subgroup.closure
        ({medialRot M, medialInv M} : Set (Perm (D × Bool))),
        ∀ p : D × Bool, medialFaceOf M p ∈ U → medialFaceOf M (g p) ∈ U := by
      intro g hg
      refine Subgroup.closure_induction
        (fun a ha ↦ by
          rcases ha with rfl | rfl
          · exact hclosed_rot
          · exact hclosed_inv)
        (fun _ hp ↦ hp)
        (fun a b _ _ ha hb p hp ↦ ha _ (hb _ hp))
        (fun a _ ha p hp ↦ by
          have hpos : 0 < orderOf a := orderOf_pos a
          have hinv : a⁻¹ = a ^ (orderOf a - 1) := by
            apply inv_eq_of_mul_eq_one_right
            rw [← pow_succ', Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
          rw [hinv]
          have hpow : ∀ n : ℕ, medialFaceOf M ((a ^ n) p) ∈ U := by
            intro n; induction n with
            | zero => exact hp
            | succ n ih => rw [pow_succ', Perm.mul_apply]; exact ha _ ih
          exact hpow (orderOf a - 1)) hg
    obtain ⟨f₀, hf₀⟩ := hUne
    obtain ⟨v₀, hv₀⟩ := (medialFaceEquiv M).surjective f₀
    obtain ⟨p₀, rfl⟩ := dartVert_exists_rep _ v₀
    rw [medialFaceEquiv_mk] at hv₀
    apply hUprop; ext f; simp only [mem_medAllFaces, iff_true]
    obtain ⟨v, hv⟩ := (medialFaceEquiv M).surjective f
    obtain ⟨p, rfl⟩ := dartVert_exists_rep _ v
    rw [medialFaceEquiv_mk] at hv
    obtain ⟨⟨g, hg⟩, hgp⟩ := (medial_pretransitive M).exists_smul_eq p₀ p
    rw [← hv, ← show g p₀ = p from hgp]
    exact hclosed_G g hg p₀ (hv₀.symm ▸ hf₀)
  -- At every `p : Bd`, `f(ρ² p) ∉ U` and `f(ρ³ p) ∉ U` (only corner or straight possible).
  have hBd_faces : ∀ p : Bd,
      medialFaceOf M ((medialRot M ^ 2) p.val.val) ∉ U ∧
      medialFaceOf M ((medialRot M ^ 3) p.val.val) ∉ U := fun p ↦ by
    have h3 : medialFaceOf M ((medialRot M ^ 3) p.val.val) ∉ U := by
      rw [medialRot_pow_three, ← medialFaceOf_medialInv]; exact p.property
    refine ⟨fun h2 ↦ ?_, h3⟩
    by_cases h1 : medialFaceOf M (medialRot M p.val.val) ∈ U
    · exact hno_ref (dartVertMk (medialRot M) p.val.val) ⟨p.val.val, rfl, p.val.mem, h1, h2, h3⟩
    · exact hno_pinch (dartVertMk (medialRot M) p.val.val) ⟨p.val.val, rfl, p.val.mem, h1, h2, h3⟩
  -- Boundary darts have pairwise distinct base vertices.
  have hBd_vert_inj : Function.Injective (fun p : Bd ↦ dartVertMk (medialRot M) p.val.val) := by
    intro p₁ p₂ hEq
    have hsc : (medialRot M).SameCycle p₁.val.val p₂.val.val := dartVertMk_eq_iff.mp hEq
    have h23 := hBd_faces p₁
    rcases (medialRot_orbit_eq M p₁.val.val p₂.val.val).mp hsc with h0 | h1 | h2 | h3
    · exact Subtype.ext (MedDartSub.ext h0.symm)
    · exfalso
      have hα : medialFaceOf M (medialInv M p₂.val.val) = medialFaceOf M p₁.val.val := by
        rw [h1, medialFaceOf_medialInv]
        have : (medialRot M)⁻¹ (medialRot M p₁.val.val) = p₁.val.val := by
          rw [← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
        rw [this]
      exact p₂.property (hα.symm ▸ p₁.val.mem)
    · exact absurd (h2 ▸ p₂.val.mem) h23.1
    · exact absurd (h3 ▸ p₂.val.mem) h23.2
  -- First-return map `bdPrev : Bd → Bd` induced by `cappedRot M U`.
  have hα_faceRot : ∀ q : D × Bool,
      medialFaceOf M (medialInv M (medialFaceRot M q)) = medialFaceOf M (medialRot M q) :=
    fun q ↦ by
      change medialFaceOf M (medialInv M ((medialInv M * medialRot M) q)) = _
      rw [Perm.mul_apply, medialInv_apply_self]
  let bdPrevFun : Bd → Bd := fun p ↦
    if h1 : medialFaceOf M (medialRot M p.val.val) ∈ U then
      ⟨cappedRot M U (cappedRot M U p.val), by
        have hstep1 : (cappedRot M U p.val).val = medialRot M p.val.val :=
          cappedRot_apply_of_mem M U p.val h1
        have h2 : medialFaceOf M (medialRot M (cappedRot M U p.val).val) ∉ U := by
          rw [hstep1, (medialRot_pow_step M p.val.val).1]; exact (hBd_faces p).1
        rw [cappedRot_apply_of_notMem M U (cappedRot M U p.val) h2, hα_faceRot]
        exact h2⟩
    else
      ⟨cappedRot M U p.val, by
        rw [cappedRot_apply_of_notMem M U p.val h1, hα_faceRot]; exact h1⟩
  have hbdPrev_head : ∀ p : Bd,
      dartVertMk (medialRot M) (medialInv M (bdPrevFun p).val.val) =
        dartVertMk (medialRot M) p.val.val := fun p ↦ by
    dsimp only [bdPrevFun]
    by_cases h1 : medialFaceOf M (medialRot M p.val.val) ∈ U
    · simp only [h1, ↓reduceDIte]
      have hstep1 : (cappedRot M U p.val).val = medialRot M p.val.val :=
        cappedRot_apply_of_mem M U p.val h1
      have h2 : medialFaceOf M (medialRot M (cappedRot M U p.val).val) ∉ U := by
        rw [hstep1, (medialRot_pow_step M p.val.val).1]; exact (hBd_faces p).1
      rw [cappedRot_apply_of_notMem M U (cappedRot M U p.val) h2]
      have hinv : medialInv M (medialFaceRot M (cappedRot M U p.val).val) =
          (medialRot M ^ 2) p.val.val := by
        change medialInv M ((medialInv M * medialRot M) (cappedRot M U p.val).val) = _
        rw [Perm.mul_apply, medialInv_apply_self, hstep1, (medialRot_pow_step M p.val.val).1]
      rw [hinv]; exact dartVertMk_pow (medialRot M) 2 p.val.val
    · simp only [h1, ↓reduceDIte]
      rw [cappedRot_apply_of_notMem M U p.val h1]
      have hinv : medialInv M (medialFaceRot M p.val.val) = medialRot M p.val.val := by
        change medialInv M ((medialInv M * medialRot M) p.val.val) = _
        rw [Perm.mul_apply, medialInv_apply_self]
      rw [hinv]; exact dartVertMk_apply (medialRot M) p.val.val
  have hbdPrev_inj : Function.Injective bdPrevFun := fun p₁ p₂ hEq ↦
    hBd_vert_inj ((hbdPrev_head p₁).symm.trans ((congrArg (fun x : Bd ↦
      dartVertMk (medialRot M) (medialInv M x.val.val)) hEq).trans (hbdPrev_head p₂)))
  let bdPrev : Perm Bd :=
    Equiv.ofBijective bdPrevFun (Finite.injective_iff_bijective.mp hbdPrev_inj)
  let bdNext : Perm Bd := bdPrev⁻¹
  -- Transitivity of `bdPrev` on `Bd` from `boundaryCycleCount M U = 1`.
  have hbdPrev_trans : ∀ p₁ p₂ : Bd, bdPrev.SameCycle p₁ p₂ := by
    have hcard1 : Nat.card {c : dartVert (cappedRot M U) // ¬ IsCappedInteriorOrb M U c} = 1 := by
      rw [← boundaryCycleCount_eq_natCard]; exact hbd1
    have hsub : Subsingleton {c : dartVert (cappedRot M U) // ¬ IsCappedInteriorOrb M U c} :=
      (Nat.card_eq_one_iff_unique.mp hcard1).1
    have hnot_int : ∀ p : Bd, ¬ IsCappedInteriorOrb M U (dartVertMk (cappedRot M U) p.val) :=
      fun p hint ↦ (hBd_faces p).2
        ((isCappedInteriorOrb_mk M U p.val).mp hint _ (dartVertMk_pow (medialRot M) 3 p.val.val))
    have hpow_ind : ∀ n : ℕ, ∀ p₁ p₂ : Bd,
        (cappedRot M U ^ n) p₁.val = p₂.val → bdPrev.SameCycle p₁ p₂ := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro p₁ p₂ hn
        by_cases h0 : n = 0
        · subst h0; simp only [pow_zero, Perm.one_apply] at hn
          rw [Subtype.ext hn]
        · by_cases h1 : medialFaceOf M (medialRot M p₁.val.val) ∈ U
          · have hne1 : n ≠ 1 := by
              intro hEq1; subst hEq1
              rw [pow_one] at hn
              have hval : (cappedRot M U p₁.val).val = medialRot M p₁.val.val :=
                cappedRot_apply_of_mem M U p₁.val h1
              have hp2 : p₂.val.val = medialRot M p₁.val.val := by rw [← hn, hval]
              have hα : medialFaceOf M (medialInv M p₂.val.val) = medialFaceOf M p₁.val.val := by
                rw [hp2, medialFaceOf_medialInv]
                have : (medialRot M)⁻¹ (medialRot M p₁.val.val) = p₁.val.val := by
                  rw [← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
                rw [this]
              exact p₂.property (hα.symm ▸ p₁.val.mem)
            have hn2 : 2 ≤ n := by omega
            have hstep : (bdPrev p₁).val = (cappedRot M U ^ 2) p₁.val := by
              change (bdPrevFun p₁).val = (cappedRot M U ^ 2) p₁.val
              dsimp only [bdPrevFun]
              simp only [h1, ↓reduceDIte, sq, Perm.mul_apply]
            have hn' : (cappedRot M U ^ (n - 2)) (bdPrev p₁).val = p₂.val := by
              rw [hstep, ← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hn2, hn]
            have hsc := ih (n - 2) (by omega) (bdPrev p₁) p₂ hn'
            exact (Perm.SameCycle.rfl.apply_right).trans hsc
          · have hstep : (bdPrev p₁).val = cappedRot M U p₁.val := by
              change (bdPrevFun p₁).val = cappedRot M U p₁.val
              dsimp only [bdPrevFun]; simp only [h1, ↓reduceDIte]
            have hn' : (cappedRot M U ^ (n - 1)) (bdPrev p₁).val = p₂.val := by
              rw [hstep, ← Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel (by omega), hn]
            have hsc := ih (n - 1) (by omega) (bdPrev p₁) p₂ hn'
            exact (Perm.SameCycle.rfl.apply_right).trans hsc
    intro p₁ p₂
    have hEq : (⟨dartVertMk (cappedRot M U) p₁.val, hnot_int p₁⟩ :
        {c : dartVert (cappedRot M U) // ¬ IsCappedInteriorOrb M U c}) =
        ⟨dartVertMk (cappedRot M U) p₂.val, hnot_int p₂⟩ := Subsingleton.elim _ _
    have hsc : (cappedRot M U).SameCycle p₁.val p₂.val :=
      dartVertMk_eq_iff.mp (congrArg Subtype.val hEq)
    obtain ⟨n, hn⟩ := sameCycle_iff_exists_nat_pow.mp hsc
    exact hpow_ind n p₁ p₂ hn
  -- Enumerate `Bd` cyclically by `bdNext`.
  obtain ⟨p₀⟩ := hBd_ne
  let L : ℕ := Fintype.card Bd
  have hLpos : 0 < L := Fintype.card_pos_iff.mpr ⟨p₀⟩
  have hbdNext_trans : ∀ p : Bd, bdNext.SameCycle p₀ p := fun p ↦ by
    obtain ⟨z, hz⟩ := hbdPrev_trans p₀ p
    exact ⟨-z, by rw [show bdNext = bdPrev⁻¹ from rfl, inv_zpow, zpow_neg, inv_inv, hz]⟩
  have hpow_inj : Function.Injective (fun i : Fin L ↦ (bdNext ^ i.val) p₀) := by
    intro i j hEq
    dsimp only at hEq
    by_contra hne
    have hlt_ex : ∃ d : ℕ, 0 < d ∧ d < L ∧ (bdNext ^ d) p₀ = p₀ := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · refine ⟨j.val - i.val, by omega, by omega, ?_⟩
        apply (bdNext ^ i.val).injective
        rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt), hEq]
      · refine ⟨i.val - j.val, by omega, by omega, ?_⟩
        apply (bdNext ^ j.val).injective
        rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hgt), hEq]
    obtain ⟨d, hdpos, hdlt, hd⟩ := hlt_ex
    have hsurj : Function.Surjective (fun k : Fin d ↦ (bdNext ^ k.val) p₀) := by
      intro p
      obtain ⟨k, hk⟩ := sameCycle_iff_exists_nat_pow.mp (hbdNext_trans p)
      refine ⟨⟨k % d, Nat.mod_lt k hdpos⟩, ?_⟩
      have hmod : ∀ n : ℕ, (bdNext ^ n) p₀ = (bdNext ^ (n % d)) p₀ := by
        intro n
        have hdiv := Nat.div_add_mod n d
        have hmul : ∀ q : ℕ, (bdNext ^ (d * q)) p₀ = p₀ := by
          intro q; induction q with
          | zero => simp
          | succ q ih => rw [Nat.mul_succ, pow_add, Perm.mul_apply, hd, ih]
        conv_lhs => rw [← hdiv, add_comm, pow_add, Perm.mul_apply, hmul]
      dsimp only
      rw [← hmod k, hk]
    have hcard := Fintype.card_le_of_surjective _ hsurj
    rw [Fintype.card_fin] at hcard
    omega
  have hpow_surj : Function.Surjective (fun i : Fin L ↦ (bdNext ^ i.val) p₀) :=
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hpow_inj, by simp [L]⟩).2
  have hpow_L : (bdNext ^ L) p₀ = p₀ := by
    obtain ⟨k, hk⟩ := hpow_surj ((bdNext ^ L) p₀)
    dsimp only at hk
    by_cases hk0 : k.val = 0
    · rw [hk0, pow_zero, Perm.one_apply] at hk; exact hk.symm
    · exfalso
      have hEq : (bdNext ^ (L - k.val)) p₀ = (bdNext ^ 0) p₀ := by
        apply (bdNext ^ k.val).injective
        rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt k.isLt), pow_zero,
          Perm.one_apply, hk.symm]
      have := hpow_inj (a₁ := ⟨L - k.val, by omega⟩) (a₂ := ⟨0, hLpos⟩) hEq
      have hval := congrArg Fin.val this; dsimp only at hval; omega
  let γ : Fin L → D × Bool := fun i ↦ ((bdNext ^ i.val) p₀).val.val
  have hγ_step : ∀ i : Fin L,
      dartVertMk (medialRot M) (medialInv M (γ i)) =
        dartVertMk (medialRot M) (γ (cycleNext i)) := fun i ↦ by
    have hnext_pow : (bdNext ^ (cycleNext i).val) p₀ = bdNext ((bdNext ^ i.val) p₀) := by
      rw [cycleNext_val]
      by_cases hlast : i.val + 1 = L
      · rw [hlast, Nat.mod_self, pow_zero, Perm.one_apply, ← Perm.mul_apply, ← pow_succ',
          hlast, hpow_L]
      · rw [Nat.mod_eq_of_lt (by omega), pow_succ', Perm.mul_apply]
    have hprev_eq : bdPrev ((bdNext ^ (cycleNext i).val) p₀) = (bdNext ^ i.val) p₀ := by
      rw [hnext_pow]
      change bdPrev (bdPrev⁻¹ ((bdNext ^ i.val) p₀)) = _
      rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
    dsimp only [γ]
    rw [← hprev_eq]
    exact hbdPrev_head ((bdNext ^ (cycleNext i).val) p₀)
  have hγ_inj : Function.Injective (fun i : Fin L ↦ dartVertMk (medialRot M) (γ i)) :=
    fun i j hEq ↦ hpow_inj (hBd_vert_inj hEq)
  have hγ_sides : ∀ i : Fin L,
      medialFaceOf M (γ i) ∈ U ∧ medialFaceOf M (medialInv M (γ i)) ∉ U :=
    fun i ↦ ⟨((bdNext ^ i.val) p₀).val.mem, ((bdNext ^ i.val) p₀).property⟩
  have hγ_all : ∀ p : D × Bool,
      medialFaceOf M p ∈ U → medialFaceOf M (medialInv M p) ∉ U → ∃ i : Fin L, p = γ i :=
    fun p hp hαp ↦ by
      obtain ⟨i, hi⟩ := hpow_surj ⟨⟨p, hp⟩, hαp⟩
      exact ⟨i, (congrArg (fun x : Bd ↦ x.val.val) hi).symm⟩
  have hL3 : 3 ≤ L := by
    by_contra hlt
    have hcases : L = 1 ∨ L = 2 := by omega
    rcases hcases with h1 | h2
    · have h0 := hγ_step (⟨0, by omega⟩ : Fin L)
      have hn0 : cycleNext (⟨0, by omega⟩ : Fin L) = ⟨0, by omega⟩ :=
        Fin.ext (by rw [cycleNext_val]; dsimp only; rw [h1])
      rw [hn0] at h0
      exact medial_no_loops M _ (dartVertMk_eq_iff.mp h0.symm)
    · have h0 := hγ_step (⟨0, by omega⟩ : Fin L)
      have h1 := hγ_step (⟨1, by omega⟩ : Fin L)
      have hn0 : cycleNext (⟨0, by omega⟩ : Fin L) = ⟨1, by omega⟩ :=
        Fin.ext (by rw [cycleNext_val]; dsimp only; rw [h2])
      have hn1 : cycleNext (⟨1, by omega⟩ : Fin L) = ⟨0, by omega⟩ :=
        Fin.ext (by rw [cycleNext_val]; dsimp only; rw [h2])
      rw [hn0] at h0; rw [hn1] at h1
      have hpar := medial_no_parallel M (dartVertMk_eq_iff.mp h0)
        (by rw [medialInv_apply_self]; exact dartVertMk_eq_iff.mp h1.symm)
      exact (hγ_sides ⟨0, by omega⟩).2 (hpar.symm ▸ (hγ_sides ⟨1, by omega⟩).1)
  have hγ_cyc : IsMedialSimpleCycle M γ := ⟨hL3, hγ_inj, hγ_step⟩
  -- Identify `U` with the left side `R'` from `simple_cycle_separates_medial M hγ_cyc`.
  obtain ⟨R', _, _, hR'_sides, hR'_out, hR'_vout, hR'_turns, _, hR'_comp, _, hR'_χ,
    hR'_compC, _, _⟩ := simple_cycle_separates_medial M hγ_cyc
  have hU_out : ∀ p : D × Bool, (∀ i : Fin L, p ≠ γ i ∧ p ≠ medialInv M (γ i)) →
      (medialFaceOf M p ∈ U ↔ medialFaceOf M (medialInv M p) ∈ U) := fun p hp ↦ by
    constructor
    · intro h1; by_contra h2
      obtain ⟨i, hi⟩ := hγ_all p h1 h2; exact (hp i).1 hi
    · intro h2; by_contra h1
      obtain ⟨i, hi⟩ := hγ_all (medialInv M p) h2 (by rwa [medialInv_apply_self])
      exact (hp i).2 (by rw [← hi, medialInv_apply_self])
  have hUR' : U = R' :=
    eq_of_same_boundary_cycle M hLpos hγ_sides hU_out hR'_sides hR'_out
  subst hUR'
  have hturns_iff : ∀ i : Fin L,
      let q := medialInv M (γ (cyclePrev i))
      (IsMedCorner M U (dartVertMk (medialRot M) (γ i)) ↔ γ i = (medialRot M ^ 3) q) ∧
      (IsMedStraight M U (dartVertMk (medialRot M) (γ i)) ↔ γ i = (medialRot M ^ 2) q) := by
    intro i
    set q := medialInv M (γ (cyclePrev i))
    have hsc : (medialRot M).SameCycle q (γ i) :=
      dartVertMk_eq_iff.mp (by rw [hγ_step (cyclePrev i), cycleNext_cyclePrev])
    have hnot1 : γ i ≠ medialRot M q := fun h1 ↦ hno_ref _ ((hR'_turns i).2.2 h1)
    have hnot0 : γ i ≠ q := hγ_cyc.ne_inv i (cyclePrev i)
    have hcases : γ i = (medialRot M ^ 2) q ∨ γ i = (medialRot M ^ 3) q := by
      rcases (medialRot_orbit_eq M q (γ i)).mp hsc with h0 | h1 | h2 | h3
      · exact absurd h0 hnot0
      · exact absurd h1 hnot1
      · exact Or.inl h2
      · exact Or.inr h3
    constructor
    · refine ⟨fun hc ↦ ?_, (hR'_turns i).1⟩
      rcases hcases with h2 | h3
      · exfalso
        obtain ⟨p, hvp, hp0, hp1, hp2, hp3⟩ := (hR'_turns i).2.1 h2
        rw [← hvp, (medVert_char_pred M U p).1] at hc
        tauto
      · exact h3
    · refine ⟨fun hs ↦ ?_, (hR'_turns i).2.1⟩
      rcases hcases with h2 | h3
      · exact h2
      · exfalso
        obtain ⟨p, hvp, hp0, hp1, hp2, hp3⟩ := (hR'_turns i).1 h3
        rw [← hvp, (medVert_char_pred M U p).2.1] at hs
        tauto
  have hcov_corn : ∀ v : dartVert (medialRot M),
      IsMedCorner M U v → ∃ i : Fin L, dartVertMk (medialRot M) (γ i) = v := fun v hv ↦ by
    rcases hv with ⟨p, rfl, hp0, _, _, hp3⟩
    have hα : medialFaceOf M (medialInv M p) ∉ U := by
      rw [medialFaceOf_medialInv, ← medialRot_pow_three]; exact hp3
    obtain ⟨i, rfl⟩ := hγ_all p hp0 hα
    exact ⟨i, rfl⟩
  exact ⟨L, γ, hγ_cyc, hγ_sides, hγ_all, hturns_iff, hcov_corn, hR'_vout,
    hR'_comp, hR'_χ, hR'_compC⟩

/-- Completeness of any simple boundary cycle `γ` bounding a convex disk `U` on its left. -/
theorem boundary_cycle_props_of_isConvexDisk (M : PolyhedralMap D)
    {U : Finset (M.Vert ⊕ M.Face)} {L : ℕ} {γ : Fin L → D × Bool}
    (hU : IsConvexDisk M U) (hγ : IsMedialSimpleCycle M γ)
    (hγ_sides : ∀ i : Fin L,
      medialFaceOf M (γ i) ∈ U ∧ medialFaceOf M (medialInv M (γ i)) ∉ U)
    (hγ_out : ∀ p : D × Bool, (∀ i : Fin L, p ≠ γ i ∧ p ≠ medialInv M (γ i)) →
      (medialFaceOf M p ∈ U ↔ medialFaceOf M (medialInv M p) ∈ U)) :
    (∀ p : D × Bool, medialFaceOf M p ∈ U → medialFaceOf M (medialInv M p) ∉ U →
      ∃ i : Fin L, p = γ i) ∧
    (∀ i : Fin L,
      let q := medialInv M (γ (cyclePrev i))
      (IsMedCorner M U (dartVertMk (medialRot M) (γ i)) ↔ γ i = (medialRot M ^ 3) q) ∧
      (IsMedStraight M U (dartVertMk (medialRot M) (γ i)) ↔ γ i = (medialRot M ^ 2) q)) ∧
    (∀ v : dartVert (medialRot M),
      IsMedCorner M U v → ∃ i : Fin L, dartVertMk (medialRot M) (γ i) = v) ∧
    (∀ v : dartVert (medialRot M),
      (∀ i : Fin L, dartVertMk (medialRot M) (γ i) ≠ v) →
        IsMedInterior M U v ∨ IsMedExterior M U v) := by
  have hno_ref : ∀ v : dartVert (medialRot M), ¬ IsMedReflex M U v :=
    (reflexCount_eq_zero_iff M U).mp hU.2.2.1.1
  obtain ⟨R', _, _, hR'_sides, hR'_out, hR'_vout, hR'_turns, _, _, _, _, _, _, _⟩ :=
    simple_cycle_separates_medial M hγ
  have hEq : U = R' :=
    eq_of_same_boundary_cycle M (by have := hγ.1; omega) hγ_sides hγ_out hR'_sides hR'_out
  subst hEq
  have hall : ∀ p : D × Bool, medialFaceOf M p ∈ U → medialFaceOf M (medialInv M p) ∉ U →
      ∃ i : Fin L, p = γ i := fun p hp hαp ↦ by
    by_contra hnot; push Not at hnot
    have hout : ∀ i : Fin L, p ≠ γ i ∧ p ≠ medialInv M (γ i) := fun i ↦
      ⟨hnot i, fun hEq ↦ (hγ_sides i).2 (hEq ▸ hp)⟩
    exact hαp ((hγ_out p hout).mp hp)
  have hturns_iff : ∀ i : Fin L,
      let q := medialInv M (γ (cyclePrev i))
      (IsMedCorner M U (dartVertMk (medialRot M) (γ i)) ↔ γ i = (medialRot M ^ 3) q) ∧
      (IsMedStraight M U (dartVertMk (medialRot M) (γ i)) ↔ γ i = (medialRot M ^ 2) q) := by
    intro i
    set q := medialInv M (γ (cyclePrev i))
    have hsc : (medialRot M).SameCycle q (γ i) :=
      dartVertMk_eq_iff.mp (by rw [hγ.2.2 (cyclePrev i), cycleNext_cyclePrev])
    have hnot1 : γ i ≠ medialRot M q := fun h1 ↦ hno_ref _ ((hR'_turns i).2.2 h1)
    have hnot0 : γ i ≠ q := hγ.ne_inv i (cyclePrev i)
    have hcases : γ i = (medialRot M ^ 2) q ∨ γ i = (medialRot M ^ 3) q := by
      rcases (medialRot_orbit_eq M q (γ i)).mp hsc with h0 | h1 | h2 | h3
      · exact absurd h0 hnot0
      · exact absurd h1 hnot1
      · exact Or.inl h2
      · exact Or.inr h3
    constructor
    · refine ⟨fun hc ↦ ?_, (hR'_turns i).1⟩
      rcases hcases with h2 | h3
      · exfalso
        obtain ⟨p, hvp, hp0, hp1, hp2, hp3⟩ := (hR'_turns i).2.1 h2
        rw [← hvp, (medVert_char_pred M U p).1] at hc
        tauto
      · exact h3
    · refine ⟨fun hs ↦ ?_, (hR'_turns i).2.1⟩
      rcases hcases with h2 | h3
      · exact h2
      · exfalso
        obtain ⟨p, hvp, hp0, hp1, hp2, hp3⟩ := (hR'_turns i).1 h3
        rw [← hvp, (medVert_char_pred M U p).2.1] at hs
        tauto
  have hcov : ∀ v : dartVert (medialRot M),
      IsMedCorner M U v → ∃ i : Fin L, dartVertMk (medialRot M) (γ i) = v := fun v hv ↦ by
    rcases hv with ⟨p, rfl, hp0, _, _, hp3⟩
    have hα : medialFaceOf M (medialInv M p) ∉ U := by
      rw [medialFaceOf_medialInv, ← medialRot_pow_three]; exact hp3
    obtain ⟨i, rfl⟩ := hall p hp0 hα
    exact ⟨i, rfl⟩
  exact ⟨hall, hturns_iff, hcov, hR'_vout⟩

end PolyhedralDisk

end SimpleGraph
