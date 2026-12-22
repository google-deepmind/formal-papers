module

public import PaperLib.Combinatorics.StructuralDecomposition.PolyhedralMedial

/-!
# Capped Submap, Boundary Cycles, and Connected Lenses

Develops the capped-submap Euler-characteristic and connected-component decomposition theory on the
$4$-regular medial map $\mathrm{Med}(M)$ of a `PolyhedralMap` $M$:

- Restricts $(\rho, \alpha, \varphi)$ to the darts `MedDartSub M R` of any face region `R`,
  establishing `regionEulerCap + boundaryCycleCount ≤ 2 * componentCount` and
  `componentCount M R ≤ boundaryCycleCount M R` for every proper region `R ≠ medAllFaces M`.
- Extracts from any medial lens `R` a connected lens subset `R₀ ⊆ R` with `componentCount = 1`,
  `boundaryCycleCount = 1`, and `regionEulerCap = 1` (`exists_connected_lens_subset`).
-/

@[expose] public section

namespace SimpleGraph

section PolyhedralJordan

open Equiv Equiv.Perm TauCeti

variable {D : Type} [Fintype D]

/-! ### 1. Capped Submap, Boundary Cycles, and Connected Lenses -/

/-- The subset of medial darts lying in faces of a region `R`. -/
@[ext]
structure MedDartSub (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face)) : Type where
  /-- The underlying medial dart. -/
  val : D × Bool
  /-- Membership of the incident medial face in `R`. -/
  mem : medialFaceOf M val ∈ R

instance (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face)) :
    Finite (MedDartSub M R) :=
  Finite.of_injective MedDartSub.val fun _ _ h ↦ MedDartSub.ext h

noncomputable instance (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face)) :
    Fintype (MedDartSub M R) :=
  Fintype.ofFinite _

/-- Restriction of the medial face rotation `medialFaceRot M` to `MedDartSub M R`. -/
def cappedFaceRot (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face)) :
    Perm (MedDartSub M R) where
  toFun p := ⟨medialFaceRot M p.val, by rw [medialFaceOf_faceRot]; exact p.mem⟩
  invFun p := ⟨(medialFaceRot M)⁻¹ p.val, by
    have h := medialFaceOf_faceRot M ((medialFaceRot M)⁻¹ p.val)
    have hinv : medialFaceRot M ((medialFaceRot M)⁻¹ p.val) = p.val := by
      rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
    rw [hinv] at h
    rw [← h]; exact p.mem⟩
  left_inv p := MedDartSub.ext (by
    change (medialFaceRot M)⁻¹ (medialFaceRot M p.val) = p.val
    rw [← Perm.mul_apply, inv_mul_cancel, Perm.one_apply])
  right_inv p := MedDartSub.ext (by
    change medialFaceRot M ((medialFaceRot M)⁻¹ p.val) = p.val
    rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply])

/-- Capped edge involution on `MedDartSub M R`: pairs interior edges `{p, α p}` with both incident
faces in `R`, and fixes every boundary dart `p` whose partner lies outside `R`. -/
noncomputable def cappedInv (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face)) :
    Perm (MedDartSub M R) := by
  classical
  exact
    { toFun := fun p ↦
        if h : medialFaceOf M (medialInv M p.val) ∈ R then ⟨medialInv M p.val, h⟩ else p
      invFun := fun p ↦
        if h : medialFaceOf M (medialInv M p.val) ∈ R then ⟨medialInv M p.val, h⟩ else p
      left_inv := fun p ↦ by
        by_cases h : medialFaceOf M (medialInv M p.val) ∈ R
        · simp only [h, ↓reduceDIte, medialInv_apply_self, p.mem]
        · simp only [h, ↓reduceDIte]
      right_inv := fun p ↦ by
        by_cases h : medialFaceOf M (medialInv M p.val) ∈ R
        · simp only [h, ↓reduceDIte, medialInv_apply_self, p.mem]
        · simp only [h, ↓reduceDIte] }

/-- Capped vertex rotation `cappedInv M R * cappedFaceRot M R` on `MedDartSub M R`. -/
noncomputable def cappedRot (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face)) :
    Perm (MedDartSub M R) :=
  cappedInv M R * cappedFaceRot M R

@[simp]
theorem cappedFaceRot_val (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face))
    (p : MedDartSub M R) :
    (cappedFaceRot M R p).val = medialFaceRot M p.val := rfl

theorem cappedInv_involutive (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face)) :
    Function.Involutive (cappedInv M R) := by
  intro p
  classical
  change (if h : medialFaceOf M (medialInv M (cappedInv M R p).val) ∈ R then
      ⟨medialInv M (cappedInv M R p).val, h⟩ else cappedInv M R p) = p
  have hp : cappedInv M R p =
      if h : medialFaceOf M (medialInv M p.val) ∈ R then ⟨medialInv M p.val, h⟩ else p := rfl
  by_cases h : medialFaceOf M (medialInv M p.val) ∈ R
  · simp only [hp, h, ↓reduceDIte, medialInv_apply_self, p.mem]
  · simp only [hp, h, ↓reduceDIte]

theorem cappedInv_apply_of_mem (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face))
    (p : MedDartSub M R) (h : medialFaceOf M (medialInv M p.val) ∈ R) :
    (cappedInv M R p).val = medialInv M p.val := by
  classical
  have hp : cappedInv M R p =
      if h' : medialFaceOf M (medialInv M p.val) ∈ R then ⟨medialInv M p.val, h'⟩ else p := rfl
  simp only [hp, h, ↓reduceDIte]

theorem cappedInv_apply_of_notMem (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face))
    (p : MedDartSub M R) (h : medialFaceOf M (medialInv M p.val) ∉ R) :
    cappedInv M R p = p := by
  classical
  have hp : cappedInv M R p =
      if h' : medialFaceOf M (medialInv M p.val) ∈ R then ⟨medialInv M p.val, h'⟩ else p := rfl
  simp only [hp, h, ↓reduceDIte]

theorem cappedInv_mul_cappedRot (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face)) :
    cappedInv M R * cappedRot M R = cappedFaceRot M R := by
  rw [cappedRot, ← mul_assoc]
  have h1 : cappedInv M R * cappedInv M R = 1 := Equiv.ext (cappedInv_involutive M R)
  rw [h1, one_mul]

theorem cappedRot_apply_of_mem (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face))
    (p : MedDartSub M R) (h : medialFaceOf M (medialRot M p.val) ∈ R) :
    (cappedRot M R p).val = medialRot M p.val := by
  rw [cappedRot, Perm.mul_apply]
  have hinv : medialInv M (cappedFaceRot M R p).val = medialRot M p.val := by
    rw [cappedFaceRot_val]
    change medialInv M ((medialInv M * medialRot M) p.val) = medialRot M p.val
    rw [Perm.mul_apply, medialInv_apply_self]
  rw [cappedInv_apply_of_mem M R (cappedFaceRot M R p) (by rwa [hinv]), hinv]

theorem cappedRot_apply_of_notMem (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face))
    (p : MedDartSub M R) (h : medialFaceOf M (medialRot M p.val) ∉ R) :
    (cappedRot M R p).val = medialFaceRot M p.val := by
  rw [cappedRot, Perm.mul_apply]
  have hinv : medialInv M (cappedFaceRot M R p).val = medialRot M p.val := by
    rw [cappedFaceRot_val]
    change medialInv M ((medialInv M * medialRot M) p.val) = medialRot M p.val
    rw [Perm.mul_apply, medialInv_apply_self]
  rw [cappedInv_apply_of_notMem M R (cappedFaceRot M R p) (by rwa [hinv]), cappedFaceRot_val]

theorem involutionEdgeCount_cappedInv (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face)) :
    involutionEdgeCount (cappedInv M R) = interiorEdgeCount M R := by
  classical
  have h1 := two_mul_involutionEdgeCount (cappedInv_involutive M R)
  have h2 := two_mul_interiorEdgeCount M R
  have hcard : Fintype.card {p : MedDartSub M R // cappedInv M R p ≠ p} =
      ({p : D × Bool |
        medialFaceOf M p ∈ R ∧ medialFaceOf M (medialInv M p) ∈ R} : Set _).ncard := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
    refine Nat.card_congr
      { toFun := fun ⟨p, hp⟩ ↦ ⟨p.val, p.mem, by
          by_contra hnot
          exact hp (cappedInv_apply_of_notMem M R p hnot)⟩
        invFun := fun ⟨p, hp1, hp2⟩ ↦ ⟨⟨p, hp1⟩, fun hEq ↦ by
          have hval := congrArg MedDartSub.val hEq
          rw [cappedInv_apply_of_mem M R ⟨p, hp1⟩ hp2] at hval
          exact medialInv_ne_self M p hval⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  omega

theorem orbitCount_cappedFaceRot (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face)) :
    orbitCount (cappedFaceRot M R) = R.card := by
  classical
  let e : dartVert (cappedFaceRot M R) ≃ {f : M.Vert ⊕ M.Face // f ∈ R} :=
    dartVertEquivOfMap (cappedFaceRot M R) (fun p ↦ ⟨medialFaceOf M p.val, p.mem⟩)
      (fun p ↦ Subtype.ext (by dsimp only; rw [cappedFaceRot_val, medialFaceOf_faceRot]))
      (fun ⟨f, hf⟩ ↦ by
        obtain ⟨p, hp⟩ := (medialFaceEquiv M).surjective f
        obtain ⟨q, rfl⟩ := dartVert_exists_rep _ p
        rw [medialFaceEquiv_mk] at hp
        exact ⟨⟨q, hp ▸ hf⟩, Subtype.ext hp⟩)
      (fun p q h ↦ by
        have hEq : medialFaceOf M p.val = medialFaceOf M q.val := congrArg Subtype.val h
        obtain ⟨k, hk⟩ := sameCycle_iff_exists_nat_pow.mp ((medialFaceOf_eq_iff M).mp hEq)
        refine ⟨(k : ℤ), ?_⟩
        rw [zpow_natCast]
        apply MedDartSub.ext
        have hpow : ∀ n : ℕ, ((cappedFaceRot M R ^ n) p).val = (medialFaceRot M ^ n) p.val := by
          intro n; induction n with
          | zero => rfl
          | succ n ih =>
            rw [pow_succ', Perm.mul_apply, cappedFaceRot_val, ih, pow_succ', Perm.mul_apply]
        rw [hpow, hk])
  rw [orbitCount_def]
  change Nat.card (dartVert (cappedFaceRot M R)) = R.card
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

theorem interiorVert_orbit_cappedRot (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face))
    {p : MedDartSub M R} (hint : IsMedInterior M R (dartVertMk (medialRot M) p.val)) :
    ∀ q : MedDartSub M R,
      (cappedRot M R).SameCycle p q ↔ (medialRot M).SameCycle p.val q.val := by
  have hstep : ∀ (n : ℕ), ((cappedRot M R ^ n) p).val = (medialRot M ^ n) p.val := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply]
      have hmem : medialFaceOf M (medialRot M ((cappedRot M R ^ n) p).val) ∈ R := by
        rw [ih]
        exact hint _ (by
          rw [← Perm.mul_apply, ← pow_succ']
          exact dartVertMk_pow (medialRot M) (n + 1) p.val)
      rw [cappedRot_apply_of_mem M R _ hmem, ih]
  intro q
  constructor
  · intro hsc
    obtain ⟨k, hk⟩ := sameCycle_iff_exists_nat_pow.mp hsc
    refine ⟨(k : ℤ), ?_⟩
    rw [zpow_natCast, ← hstep k, hk]
  · intro hsc
    obtain ⟨k, hk⟩ := sameCycle_iff_exists_nat_pow.mp hsc
    refine ⟨(k : ℤ), ?_⟩
    rw [zpow_natCast]
    apply MedDartSub.ext
    rw [hstep k, hk]

/-- Predicate picking out `cappedRot M R`-orbits that arise from interior vertices of `R`. -/
def IsCappedInteriorOrb (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face)) :
    dartVert (cappedRot M R) → Prop :=
  Quotient.lift (fun p : MedDartSub M R ↦ IsMedInterior M R (dartVertMk (medialRot M) p.val))
    (fun p₁ p₂ hsc ↦ propext ⟨fun h1 ↦ by
      have h := (interiorVert_orbit_cappedRot M R h1 p₂).mp hsc
      rwa [← dartVertMk_eq_iff.mpr h], fun h2 ↦ by
      have h := (interiorVert_orbit_cappedRot M R h2 p₁).mp hsc.symm
      rwa [← dartVertMk_eq_iff.mpr h]⟩)

@[simp]
theorem isCappedInteriorOrb_mk (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face))
    (p : MedDartSub M R) :
    IsCappedInteriorOrb M R (dartVertMk (cappedRot M R) p) ↔
      IsMedInterior M R (dartVertMk (medialRot M) p.val) := Iff.rfl

theorem natCard_cappedInteriorOrb (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face)) :
    Nat.card {c : dartVert (cappedRot M R) // IsCappedInteriorOrb M R c} =
      interiorVertCount M R := by
  classical
  let e : {v : dartVert (medialRot M) // IsMedInterior M R v} ≃
      {c : dartVert (cappedRot M R) // IsCappedInteriorOrb M R c} :=
    { toFun := fun ⟨v, hv⟩ ↦
        let p := Classical.choose (dartVert_exists_rep (medialRot M) v)
        have hp : dartVertMk (medialRot M) p = v :=
          Classical.choose_spec (dartVert_exists_rep (medialRot M) v)
        ⟨dartVertMk (cappedRot M R) ⟨p, hv p hp⟩,
          by rw [isCappedInteriorOrb_mk, hp]; exact hv⟩
      invFun := fun ⟨c, hc⟩ ↦
        let p := Classical.choose (dartVert_exists_rep (cappedRot M R) c)
        have hp : dartVertMk (cappedRot M R) p = c :=
          Classical.choose_spec (dartVert_exists_rep (cappedRot M R) c)
        ⟨dartVertMk (medialRot M) p.val, by rwa [← hp, isCappedInteriorOrb_mk] at hc⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        apply Subtype.ext
        dsimp only
        set p := Classical.choose (dartVert_exists_rep (medialRot M) v)
        have hp : dartVertMk (medialRot M) p = v :=
          Classical.choose_spec (dartVert_exists_rep (medialRot M) v)
        set q := Classical.choose (dartVert_exists_rep (cappedRot M R)
          (dartVertMk (cappedRot M R) ⟨p, hv p hp⟩))
        have hq : dartVertMk (cappedRot M R) q = dartVertMk (cappedRot M R) ⟨p, hv p hp⟩ :=
          Classical.choose_spec (dartVert_exists_rep (cappedRot M R) _)
        have hsc := (interiorVert_orbit_cappedRot M R (hp.symm ▸ hv) q).mp
          (dartVertMk_eq_iff.mp hq.symm)
        exact (dartVertMk_eq_iff.mpr hsc).symm.trans hp
      right_inv := fun ⟨c, hc⟩ ↦ by
        apply Subtype.ext
        dsimp only
        set q := Classical.choose (dartVert_exists_rep (cappedRot M R) c)
        have hq : dartVertMk (cappedRot M R) q = c :=
          Classical.choose_spec (dartVert_exists_rep (cappedRot M R) c)
        have hq_int : IsMedInterior M R (dartVertMk (medialRot M) q.val) := by
          rwa [← hq, isCappedInteriorOrb_mk] at hc
        set p := Classical.choose (dartVert_exists_rep (medialRot M)
          (dartVertMk (medialRot M) q.val))
        have hp : dartVertMk (medialRot M) p = dartVertMk (medialRot M) q.val :=
          Classical.choose_spec (dartVert_exists_rep (medialRot M) _)
        have hsc := (interiorVert_orbit_cappedRot M R hq_int ⟨p, hq_int p hp⟩).mpr
          (dartVertMk_eq_iff.mp hp.symm)
        exact (dartVertMk_eq_iff.mpr hsc).symm.trans hq }
  rw [interiorVertCount_def, ← Nat.card_coe_set_eq]
  exact Nat.card_congr e.symm

theorem interiorVertCount_le_orbitCount_cappedRot (M : PolyhedralMap D)
    (R : Finset (M.Vert ⊕ M.Face)) :
    interiorVertCount M R ≤ orbitCount (cappedRot M R) := by
  let : Finite (dartVert (cappedRot M R)) := Quotient.finite _
  rw [← natCard_cappedInteriorOrb, orbitCount_def]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- Number of boundary cycles of `R` (orbits of `cappedRot M R` not arising from interior
vertices). -/
noncomputable def boundaryCycleCount (M : PolyhedralMap D)
    (R : Finset (M.Vert ⊕ M.Face)) : ℕ :=
  orbitCount (cappedRot M R) - interiorVertCount M R

theorem boundaryCycleCount_eq_natCard (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face)) :
    boundaryCycleCount M R =
      Nat.card {c : dartVert (cappedRot M R) // ¬ IsCappedInteriorOrb M R c} := by
  classical
  let : Finite (dartVert (cappedRot M R)) := Quotient.finite _
  let : Fintype (dartVert (cappedRot M R)) := Fintype.ofFinite _
  have hsum : Nat.card {c : dartVert (cappedRot M R) // IsCappedInteriorOrb M R c} +
      Nat.card {c : dartVert (cappedRot M R) // ¬ IsCappedInteriorOrb M R c} =
      Nat.card (dartVert (cappedRot M R)) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    simp only [Fintype.card_subtype]
    simpa only [Finset.card_univ] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun c : dartVert (cappedRot M R) ↦ IsCappedInteriorOrb M R c)
  have h1 := natCard_cappedInteriorOrb M R
  rw [boundaryCycleCount, orbitCount_def]
  change Nat.card (dartVert (cappedRot M R)) - interiorVertCount M R = _
  omega

/-- Number of connected components of `R` (`⟨cappedRot M R, cappedInv M R⟩`-orbits on
`MedDartSub M R`). -/
noncomputable def componentCount (M : PolyhedralMap D)
    (R : Finset (M.Vert ⊕ M.Face)) : ℕ :=
  Nat.card (MulAction.orbitRel.Quotient
    (Subgroup.closure ({cappedRot M R, cappedInv M R} : Set (Perm (MedDartSub M R))))
    (MedDartSub M R))

theorem componentCount_def (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face)) :
    componentCount M R =
      Nat.card (MulAction.orbitRel.Quotient
        (Subgroup.closure ({cappedRot M R, cappedInv M R} : Set (Perm (MedDartSub M R))))
        (MedDartSub M R)) := rfl

theorem dartEulerChar_capped_eq (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face)) :
    dartEulerChar (cappedRot M R) (cappedInv M R) =
      regionEulerCap M R + (boundaryCycleCount M R : ℤ) := by
  have hle := interiorVertCount_le_orbitCount_cappedRot M R
  rw [dartEulerChar_def, cappedInv_mul_cappedRot, involutionEdgeCount_cappedInv,
    orbitCount_cappedFaceRot, regionEulerCap_def, boundaryCycleCount]
  omega

theorem regionEulerCap_add_boundaryCycleCount_le (M : PolyhedralMap D)
    (R : Finset (M.Vert ⊕ M.Face)) :
    regionEulerCap M R + (boundaryCycleCount M R : ℤ) ≤ 2 * (componentCount M R : ℤ) := by
  rw [← dartEulerChar_capped_eq]
  exact dartEulerChar_le_two_mul_orbits (cappedRot M R) (cappedInv M R)

/-- Every connected component of a proper region `R ≠ medAllFaces M` contains at least one
boundary cycle, so `componentCount M R ≤ boundaryCycleCount M R`. -/
theorem componentCount_le_boundaryCycleCount (M : PolyhedralMap D)
    (R : Finset (M.Vert ⊕ M.Face)) (hproper : R ≠ medAllFaces M) :
    componentCount M R ≤ boundaryCycleCount M R := by
  classical
  let : Finite (dartVert (cappedRot M R)) := Quotient.finite _
  let G : Subgroup (Perm (MedDartSub M R)) :=
    Subgroup.closure ({cappedRot M R, cappedInv M R} : Set (Perm (MedDartSub M R)))
  have hρ_mem : cappedRot M R ∈ G := Subgroup.subset_closure (by simp)
  have hα_mem : cappedInv M R ∈ G := Subgroup.subset_closure (by simp)
  have hex_bd : ∀ C : MulAction.orbitRel.Quotient G (MedDartSub M R),
      ∃ p : MedDartSub M R,
        Quotient.mk (MulAction.orbitRel G (MedDartSub M R)) p = C ∧
        ¬ IsMedInterior M R (dartVertMk (medialRot M) p.val) := by
    intro C
    by_contra hAll
    push Not at hAll
    obtain ⟨p₀, hp₀⟩ := Quotient.exists_rep C
    let S : Set (D × Bool) := {q : D × Bool | ∃ hq : medialFaceOf M q ∈ R,
      Quotient.mk (MulAction.orbitRel G (MedDartSub M R)) ⟨q, hq⟩ = C}
    have hS_rot : ∀ q ∈ S, medialRot M q ∈ S := by
      rintro q ⟨hq, hqC⟩
      have hint := hAll ⟨q, hq⟩ hqC
      have hmem : medialFaceOf M (medialRot M q) ∈ R :=
        hint _ (dartVertMk_apply (medialRot M) q)
      refine ⟨hmem, ?_⟩
      have hstep : cappedRot M R ⟨q, hq⟩ = ⟨medialRot M q, hmem⟩ :=
        MedDartSub.ext (cappedRot_apply_of_mem M R ⟨q, hq⟩ hmem)
      rw [← hstep, ← hqC]
      exact Quotient.sound ⟨⟨cappedRot M R, hρ_mem⟩, rfl⟩
    have hS_inv : ∀ q ∈ S, medialInv M q ∈ S := by
      rintro q ⟨hq, hqC⟩
      have hint := hAll ⟨q, hq⟩ hqC
      have hmem : medialFaceOf M (medialInv M q) ∈ R := by
        rw [medialFaceOf_medialInv]
        exact hint _ (dartVertMk_symm_apply (medialRot M) q)
      refine ⟨hmem, ?_⟩
      have hstep : cappedInv M R ⟨q, hq⟩ = ⟨medialInv M q, hmem⟩ :=
        MedDartSub.ext (cappedInv_apply_of_mem M R ⟨q, hq⟩ hmem)
      rw [← hstep, ← hqC]
      exact Quotient.sound ⟨⟨cappedInv M R, hα_mem⟩, rfl⟩
    have hS_all : ∀ q : D × Bool, q ∈ S := by
      intro q
      obtain ⟨⟨g, hg⟩, hgp⟩ := (medial_pretransitive M).exists_smul_eq p₀.val q
      have hpres : ∀ h ∈ Subgroup.closure
          ({medialRot M, medialInv M} : Set (Perm (D × Bool))),
          ∀ x ∈ S, h x ∈ S := by
        intro h hh
        refine Subgroup.closure_induction
          (fun x hx ↦ by
            rcases hx with rfl | rfl
            · exact hS_rot
            · exact hS_inv)
          (fun x hx ↦ hx)
          (fun a b _ _ ha hb x hx ↦ ha _ (hb _ hx))
          (fun a _ ha x hx ↦ ?_) hh
        have hpos : 0 < orderOf a := orderOf_pos a
        have hinv : a⁻¹ = a ^ (orderOf a - 1) := by
          apply inv_eq_of_mul_eq_one_right
          rw [← pow_succ', Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
        rw [hinv]
        have hpow : ∀ n : ℕ, (a ^ n) x ∈ S := by
          intro n; induction n with
          | zero => exact hx
          | succ n ih => rw [pow_succ', Perm.mul_apply]; exact ha _ ih
        exact hpow (orderOf a - 1)
      have hp0_mem : p₀.val ∈ S := ⟨p₀.mem, hp₀⟩
      rw [← hgp]
      exact hpres g hg p₀.val hp0_mem
    apply hproper
    ext f
    simp only [mem_medAllFaces, iff_true]
    obtain ⟨v, hv⟩ := (medialFaceEquiv M).surjective f
    obtain ⟨q, rfl⟩ := dartVert_exists_rep _ v
    rw [medialFaceEquiv_mk] at hv
    rw [← hv]
    exact (hS_all q).1
  rw [componentCount, boundaryCycleCount_eq_natCard]
  let f : MulAction.orbitRel.Quotient G (MedDartSub M R) →
      {c : dartVert (cappedRot M R) // ¬ IsCappedInteriorOrb M R c} := fun C ↦
    let p := Classical.choose (hex_bd C)
    have hp := Classical.choose_spec (hex_bd C)
    ⟨dartVertMk (cappedRot M R) p, by rw [isCappedInteriorOrb_mk]; exact hp.2⟩
  have hfinj : Function.Injective f := by
    intro C₁ C₂ hEq
    dsimp only [f] at hEq
    set p₁ := Classical.choose (hex_bd C₁)
    have hp₁ := Classical.choose_spec (hex_bd C₁)
    set p₂ := Classical.choose (hex_bd C₂)
    have hp₂ := Classical.choose_spec (hex_bd C₂)
    have hsc : (cappedRot M R).SameCycle p₁ p₂ :=
      dartVertMk_eq_iff.mp (congrArg Subtype.val hEq)
    obtain ⟨z, hz⟩ := hsc
    rw [← hp₁.1, ← hp₂.1]
    exact Quotient.sound ⟨⟨cappedRot M R ^ (-z), G.zpow_mem hρ_mem (-z)⟩, by
      change (cappedRot M R ^ (-z)) p₂ = p₁
      rw [← hz, ← Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Perm.one_apply]⟩
  exact Nat.card_le_card_of_injective f hfinj

theorem boundaryCycleCount_eq_one_of_connected (M : PolyhedralMap D)
    (R : Finset (M.Vert ⊕ M.Face)) (hproper : R ≠ medAllFaces M)
    (hc : componentCount M R = 1) (hχ : 1 ≤ regionEulerCap M R) :
    boundaryCycleCount M R = 1 ∧ regionEulerCap M R = 1 := by
  have h1 := regionEulerCap_add_boundaryCycleCount_le M R
  have h2 := componentCount_le_boundaryCycleCount M R hproper
  omega

/-- Every medial lens `R` contains a connected lens `R₀ ⊆ R` with a single boundary cycle and
capped Euler characteristic `1`. -/
theorem exists_connected_lens_subset (M : PolyhedralMap D) {R : Finset (M.Vert ⊕ M.Face)}
    (hR : IsLens M R) :
    ∃ R₀ : Finset (M.Vert ⊕ M.Face),
      R₀ ⊆ R ∧ IsLens M R₀ ∧ componentCount M R₀ = 1 ∧
      boundaryCycleCount M R₀ = 1 ∧ regionEulerCap M R₀ = 1 := by
  classical
  let : Finite (dartVert (medialRot M)) := Quotient.finite _
  rcases hR with ⟨hne, hproper, ⟨href, hpinch⟩, hcorn, hcurv⟩
  let G : Subgroup (Perm (MedDartSub M R)) :=
    Subgroup.closure ({cappedRot M R, cappedInv M R} : Set (Perm (MedDartSub M R)))
  have hρ_mem : cappedRot M R ∈ G := Subgroup.subset_closure (by simp)
  have hα_mem : cappedInv M R ∈ G := Subgroup.subset_closure (by simp)
  have hφ_mem : cappedFaceRot M R ∈ G := by
    rw [← cappedInv_mul_cappedRot]; exact G.mul_mem hα_mem hρ_mem
  let mkG (p : MedDartSub M R) : MulAction.orbitRel.Quotient G (MedDartSub M R) :=
    Quotient.mk (MulAction.orbitRel G (MedDartSub M R)) p
  have hsame_face : ∀ p q : MedDartSub M R, medialFaceOf M p.val = medialFaceOf M q.val →
      mkG p = mkG q := by
    intro p q hEq
    obtain ⟨k, hk⟩ := sameCycle_iff_exists_nat_pow.mp ((medialFaceOf_eq_iff M).mp hEq)
    have hpow : ∀ n : ℕ, ((cappedFaceRot M R ^ n) p).val = (medialFaceRot M ^ n) p.val := by
      intro n; induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Perm.mul_apply, cappedFaceRot_val, ih, pow_succ', Perm.mul_apply]
    have hq : (cappedFaceRot M R ^ k) p = q := MedDartSub.ext (by rw [hpow, hk])
    exact Quotient.sound ⟨⟨cappedFaceRot M R ^ (- (k : ℤ)), G.zpow_mem hφ_mem _⟩, by
      change (cappedFaceRot M R ^ (- (k : ℤ))) q = p
      rw [← hq, ← zpow_natCast, ← Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
        Perm.one_apply]⟩
  -- Because `pinchCount M R = 0`, darts of `R` at the same medial vertex lie in the same `G`-orbit
  have hsame_vert : ∀ p q : MedDartSub M R,
      dartVertMk (medialRot M) p.val = dartVertMk (medialRot M) q.val → mkG p = mkG q := by
    intro p q hv
    have hstep1 : ∀ (a : MedDartSub M R) (ha : medialFaceOf M (medialRot M a.val) ∈ R),
        mkG ⟨medialRot M a.val, ha⟩ = mkG a := fun a ha ↦ by
      have h1 : cappedRot M R a = ⟨medialRot M a.val, ha⟩ :=
        MedDartSub.ext (cappedRot_apply_of_mem M R a ha)
      rw [← h1]
      exact Quotient.sound ⟨⟨cappedRot M R, hρ_mem⟩, rfl⟩
    have hsc := (medialRot_orbit_eq M p.val q.val).mp (dartVertMk_eq_iff.mp hv)
    rcases hsc with h0 | h1 | h2 | h3
    · exact congrArg mkG (MedDartSub.ext h0.symm)
    · have hq' : q = ⟨medialRot M p.val, h1 ▸ q.mem⟩ := MedDartSub.ext h1
      rw [hq']; exact (hstep1 p _).symm
    · -- `q.1 = (medialRot M ^ 2) p.1`
      by_cases h1m : medialFaceOf M (medialRot M p.val) ∈ R
      · have h2' : medialRot M (medialRot M p.val) = q.val := by
          rw [h2, (medialRot_pow_step M p.val).1]
        have hq' : q = ⟨medialRot M (medialRot M p.val), h2' ▸ q.mem⟩ := MedDartSub.ext h2'.symm
        rw [hq']
        exact ((hstep1 ⟨medialRot M p.val, h1m⟩ _).trans (hstep1 p h1m)).symm
      · by_cases h3m : medialFaceOf M ((medialRot M ^ 3) p.val) ∈ R
        · have h3' : medialRot M q.val = (medialRot M ^ 3) p.val := by
            rw [h2]; exact (medialRot_pow_step M p.val).2.1
          have h4' : medialRot M ((medialRot M ^ 3) p.val) = p.val :=
            (medialRot_pow_step M p.val).2.2.1
          have hp' : p = ⟨medialRot M ((medialRot M ^ 3) p.val), h4' ▸ p.mem⟩ :=
            MedDartSub.ext h4'.symm
          have hstep_a : mkG ⟨(medialRot M ^ 3) p.val, h3m⟩ = mkG q := by
            have := hstep1 q (h3'.symm ▸ h3m)
            convert this using 2; exact MedDartSub.ext h3'.symm
          rw [hp']
          exact (hstep1 ⟨(medialRot M ^ 3) p.val, h3m⟩ _).trans hstep_a
        · exfalso
          have hpinch_v : IsMedPinch M R (dartVertMk (medialRot M) p.val) :=
            ⟨p.val, rfl, p.mem, h1m, h2 ▸ q.mem, h3m⟩
          have hpos : 0 < pinchCount M R :=
            (Set.ncard_pos (Set.toFinite _)).mpr ⟨dartVertMk (medialRot M) p.val, hpinch_v⟩
          omega
    · have h4' : medialRot M q.val = p.val := by rw [h3]; exact (medialRot_pow_step M p.val).2.2.1
      have hp' : p = ⟨medialRot M q.val, h4' ▸ p.mem⟩ := MedDartSub.ext h4'.symm
      rw [hp']; exact hstep1 q _
  -- Define component face subsets `comp C` for each `G`-orbit `C`
  let comp (C : MulAction.orbitRel.Quotient G (MedDartSub M R)) :
      Finset (M.Vert ⊕ M.Face) :=
    R.filter fun f ↦ ∃ p : MedDartSub M R, medialFaceOf M p.val = f ∧ mkG p = C
  have hmem_comp : ∀ (C : MulAction.orbitRel.Quotient G (MedDartSub M R)) (p : MedDartSub M R),
      medialFaceOf M p.val ∈ comp C ↔ mkG p = C := fun C p ↦ by
    simp only [comp, Finset.mem_filter, p.mem, true_and]
    exact ⟨fun ⟨q, hq, hqC⟩ ↦ (hsame_face p q hq.symm).trans hqC,
      fun h ↦ ⟨p, rfl, h⟩⟩
  have hcomp_sub : ∀ C, comp C ⊆ R := fun C ↦ Finset.filter_subset _ _
  have hcomp_ne : ∀ C, (comp C).Nonempty := fun C ↦ by
    obtain ⟨p, hp⟩ := Quotient.exists_rep C
    exact ⟨medialFaceOf M p.val, (hmem_comp C p).mpr hp⟩
  have hcomp_disj :
      ∀ C₁ C₂, C₁ ≠ C₂ → Disjoint (comp C₁) (comp C₂) := fun C₁ C₂ hne' ↦
    Finset.disjoint_left.mpr fun f h1 h2 ↦ by
      rcases (Finset.mem_filter.mp h1).2 with ⟨p₁, hp₁, hC₁⟩
      rcases (Finset.mem_filter.mp h2).2 with ⟨p₂, hp₂, hC₂⟩
      exact hne' (hC₁.symm.trans ((hsame_face p₁ p₂ (hp₁.trans hp₂.symm)).trans hC₂))
  let : Fintype (MulAction.orbitRel.Quotient G (MedDartSub M R)) := Fintype.ofFinite _
  have hcomp_union : Finset.univ.biUnion comp = R := by
    ext f
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, comp, Finset.mem_filter]
    constructor
    · rintro ⟨_, hf, _⟩; exact hf
    · intro hf
      obtain ⟨v, hv⟩ := (medialFaceEquiv M).surjective f
      obtain ⟨p, rfl⟩ := dartVert_exists_rep _ v
      rw [medialFaceEquiv_mk] at hv
      exact ⟨mkG ⟨p, hv ▸ hf⟩, hf, ⟨p, hv ▸ hf⟩, hv, rfl⟩
  -- Every vertex `v` either meets zero components or meets exactly one component identically to `R`
  have hvert_comp : ∀ (C : MulAction.orbitRel.Quotient G (MedDartSub M R))
      (v : dartVert (medialRot M)),
      (∃ p : MedDartSub M R, dartVertMk (medialRot M) p.val = v ∧ mkG p = C) →
      (IsMedCorner M (comp C) v ↔ IsMedCorner M R v) ∧
      (IsMedReflex M (comp C) v ↔ IsMedReflex M R v) ∧
      (IsMedPinch M (comp C) v ↔ IsMedPinch M R v) := by
    rintro C v ⟨p₀, hp₀, hC₀⟩
    have hmem_v : ∀ q : D × Bool,
        dartVertMk (medialRot M) q = dartVertMk (medialRot M) p₀.val →
        (medialFaceOf M q ∈ comp C ↔ medialFaceOf M q ∈ R) := fun q hq ↦
      ⟨fun h ↦ hcomp_sub C h, fun h ↦
        (hmem_comp C ⟨q, h⟩).mpr ((hsame_vert ⟨q, h⟩ p₀ hq).trans hC₀)⟩
    rw [← hp₀]
    have h1 := medVert_char_pred M (comp C) p₀.val
    have h2 := medVert_char_pred M R p₀.val
    dsimp only at h1 h2
    have hm0 := hmem_v p₀.val rfl
    have hm1 := hmem_v (medialRot M p₀.val) (dartVertMk_apply _ _)
    have hm2 := hmem_v ((medialRot M ^ 2) p₀.val) (dartVertMk_pow _ 2 _)
    have hm3 := hmem_v ((medialRot M ^ 3) p₀.val) (dartVertMk_pow _ 3 _)
    rw [h1.1, h2.1, h1.2.2.1, h2.2.2.1, h1.2.2.2, h2.2.2.2, hm0, hm1, hm2, hm3]
    exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
  have hcomp_no_ref : ∀ C, reflexCount M (comp C) = 0 := fun C ↦ by
    have hempty : ({v : dartVert (medialRot M) | IsMedReflex M (comp C) v} : Set _) = ∅ := by
      ext v; simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
      intro hv
      rcases hv with ⟨p, hp, h0, h1, h2, h3⟩
      have hvR : IsMedReflex M R v :=
        ((hvert_comp C v ⟨⟨p, hcomp_sub C h0⟩, hp,
          (hmem_comp C ⟨p, hcomp_sub C h0⟩).mp h0⟩).2.1).mp ⟨p, hp, h0, h1, h2, h3⟩
      have hpos : 0 < reflexCount M R :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, hvR⟩
      omega
    rw [reflexCount_def, hempty, Set.ncard_empty]
  have hcomp_no_pinch : ∀ C, pinchCount M (comp C) = 0 := fun C ↦ by
    have hempty : ({v : dartVert (medialRot M) | IsMedPinch M (comp C) v} : Set _) = ∅ := by
      ext v; simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
      intro hv
      rcases hv with ⟨p, hp, h0, h1, h2, h3⟩
      have hvR : IsMedPinch M R v :=
        ((hvert_comp C v ⟨⟨p, hcomp_sub C h0⟩, hp,
          (hmem_comp C ⟨p, hcomp_sub C h0⟩).mp h0⟩).2.2).mp ⟨p, hp, h0, h1, h2, h3⟩
      have hpos : 0 < pinchCount M R :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, hvR⟩
      omega
    rw [pinchCount_def, hempty, Set.ncard_empty]
  have hcorn_sum : ∑ C, cornerCount M (comp C) = cornerCount M R := by
    let : Fintype (dartVert (medialRot M)) := Fintype.ofFinite _
    have hset : ∀ S : Finset (M.Vert ⊕ M.Face),
        cornerCount M S = (Finset.univ.filter fun v : dartVert (medialRot M) ↦
          IsMedCorner M S v).card := fun S ↦ by
      rw [cornerCount_def, Set.ncard_eq_toFinset_card']; congr 1; ext v; simp
    simp_rw [hset]
    rw [← Finset.card_biUnion]
    · congr 1; ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨C, hvC⟩
        rcases hvC with ⟨p, hp, h0, h1, h2, h3⟩
        exact ((hvert_comp C v ⟨⟨p, hcomp_sub C h0⟩, hp,
          (hmem_comp C ⟨p, hcomp_sub C h0⟩).mp h0⟩).1).mp ⟨p, hp, h0, h1, h2, h3⟩
      · intro hvR
        rcases hvR with ⟨p, hp, h0, h1, h2, h3⟩
        refine ⟨mkG ⟨p, h0⟩, ?_⟩
        exact ((hvert_comp (mkG ⟨p, h0⟩) v ⟨⟨p, h0⟩, hp, rfl⟩).1).mpr
          ⟨p, hp, h0, h1, h2, h3⟩
    · intro C₁ _ C₂ _ hne'
      refine Finset.disjoint_left.mpr fun v h1 h2 ↦ ?_
      rcases (Finset.mem_filter.mp h1).2 with ⟨p₁, hp₁, h0₁, _, _, _⟩
      rcases (Finset.mem_filter.mp h2).2 with ⟨p₂, hp₂, h0₂, _, _, _⟩
      have hC₁ := (hmem_comp C₁ ⟨p₁, hcomp_sub C₁ h0₁⟩).mp h0₁
      have hC₂ := (hmem_comp C₂ ⟨p₂, hcomp_sub C₂ h0₂⟩).mp h0₂
      have hv12 := hsame_vert ⟨p₁, hcomp_sub C₁ h0₁⟩ ⟨p₂, hcomp_sub C₂ h0₂⟩
        (hp₁.trans hp₂.symm)
      exact hne' (hC₁.symm.trans (hv12.trans hC₂))
  have hcurv_sum : ∑ C, regionCurvature M (comp C) = regionCurvature M R := by
    have hsum := Finset.sum_biUnion (s := Finset.univ) (t := comp)
      (f := fun f ↦ (4 - (medialFaceSize M f : ℤ)))
      (fun C₁ _ C₂ _ hne' ↦ hcomp_disj C₁ C₂ hne')
    rw [hcomp_union] at hsum
    exact hsum.symm
  -- Therefore some component `C` has positive `regionCurvature + cornerCount`
  have htot : 4 ≤ ∑ C, (regionCurvature M (comp C) + (cornerCount M (comp C) : ℤ)) := by
    rw [Finset.sum_add_distrib, hcurv_sum, ← Nat.cast_sum, hcorn_sum]
    exact hcurv
  have hexC : ∃ C, 0 < regionCurvature M (comp C) + (cornerCount M (comp C) : ℤ) := by
    by_contra hAll
    push Not at hAll
    have hle0 : ∑ C, (regionCurvature M (comp C) + (cornerCount M (comp C) : ℤ)) ≤ 0 :=
      Finset.sum_nonpos fun C _ ↦ hAll C
    omega
  obtain ⟨C, hCpos⟩ := hexC
  have hgbC := discrete_gauss_bonnet M (comp C)
  rw [hcomp_no_ref C, hcomp_no_pinch C] at hgbC
  have hCcurv : 4 ≤ regionCurvature M (comp C) + (cornerCount M (comp C) : ℤ) := by omega
  have hCχ : 1 ≤ regionEulerCap M (comp C) := by omega
  have hCcorn : cornerCount M (comp C) ≤ 2 := by
    have hle : cornerCount M (comp C) ≤ ∑ C', cornerCount M (comp C') :=
      Finset.single_le_sum (f := fun C' ↦ cornerCount M (comp C'))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ C)
    omega
  have hCproper : comp C ≠ medAllFaces M := fun hEq ↦
    hproper (Finset.Subset.antisymm (fun f _ ↦ mem_medAllFaces M f) (hEq ▸ hcomp_sub C))
  -- Show `componentCount M (comp C) = 1`
  have hCconn : componentCount M (comp C) = 1 := by
    have hne_sub : Nonempty (MedDartSub M (comp C)) := by
      obtain ⟨f, hf⟩ := hcomp_ne C
      obtain ⟨v, hv⟩ := (medialFaceEquiv M).surjective f
      obtain ⟨p, rfl⟩ := dartVert_exists_rep _ v
      rw [medialFaceEquiv_mk] at hv
      exact ⟨⟨p, hv ▸ hf⟩⟩
    let GC : Subgroup (Perm (MedDartSub M (comp C))) :=
      Subgroup.closure ({cappedRot M (comp C), cappedInv M (comp C)} :
        Set (Perm (MedDartSub M (comp C))))
    have hρC : cappedRot M (comp C) ∈ GC := Subgroup.subset_closure (by simp)
    have hαC : cappedInv M (comp C) ∈ GC := Subgroup.subset_closure (by simp)
    let incl : MedDartSub M (comp C) → MedDartSub M R := fun p ↦ ⟨p.val, hcomp_sub C p.mem⟩
    have hincl_rot : ∀ p : MedDartSub M (comp C),
        incl (cappedRot M (comp C) p) = cappedRot M R (incl p) := fun p ↦ by
      apply MedDartSub.ext
      by_cases hm : medialFaceOf M (medialRot M p.val) ∈ R
      · have hmC : medialFaceOf M (medialRot M p.val) ∈ comp C := by
          have hpC : mkG (incl p) = C := (hmem_comp C (incl p)).mp p.mem
          exact (hmem_comp C ⟨medialRot M p.val, hm⟩).mpr
            ((hsame_vert ⟨medialRot M p.val, hm⟩ (incl p) (dartVertMk_apply _ _)).trans hpC)
        rw [cappedRot_apply_of_mem M (comp C) p hmC, cappedRot_apply_of_mem M R (incl p) hm]
      · have hmC : medialFaceOf M (medialRot M p.val) ∉ comp C := fun h ↦ hm (hcomp_sub C h)
        rw [cappedRot_apply_of_notMem M (comp C) p hmC, cappedRot_apply_of_notMem M R (incl p) hm]
    have hincl_inv : ∀ p : MedDartSub M (comp C),
        incl (cappedInv M (comp C) p) = cappedInv M R (incl p) := fun p ↦ by
      apply MedDartSub.ext
      by_cases hm : medialFaceOf M (medialInv M p.val) ∈ R
      · have hmC : medialFaceOf M (medialInv M p.val) ∈ comp C := by
          have hpC : mkG (incl p) = C := (hmem_comp C (incl p)).mp p.mem
          have h1 : cappedInv M R (incl p) = ⟨medialInv M p.val, hm⟩ :=
            MedDartSub.ext (cappedInv_apply_of_mem M R (incl p) hm)
          have h2 : mkG ⟨medialInv M p.val, hm⟩ = mkG (incl p) := by
            rw [← h1]; exact Quotient.sound ⟨⟨cappedInv M R, hα_mem⟩, rfl⟩
          exact (hmem_comp C ⟨medialInv M p.val, hm⟩).mpr (h2.trans hpC)
        rw [cappedInv_apply_of_mem M (comp C) p hmC, cappedInv_apply_of_mem M R (incl p) hm]
      · have hmC : medialFaceOf M (medialInv M p.val) ∉ comp C := fun h ↦ hm (hcomp_sub C h)
        rw [cappedInv_apply_of_notMem M (comp C) p hmC, cappedInv_apply_of_notMem M R (incl p) hm]
    have hpre : MulAction.IsPretransitive GC (MedDartSub M (comp C)) := by
      refine ⟨fun x y ↦ ?_⟩
      have hxC : mkG (incl x) = C := (hmem_comp C (incl x)).mp x.mem
      have hyC : mkG (incl y) = C := (hmem_comp C (incl y)).mp y.mem
      obtain ⟨⟨g, hg⟩, hgx⟩ := Quotient.exact (hxC.trans hyC.symm)
      -- Lift `g ∈ G` to `g' ∈ GC` preserving `incl`
      have hlift : ∀ h ∈ G,
          ∃ h' ∈ GC, ∀ z : MedDartSub M (comp C), incl (h' z) = h (incl z) := by
        intro h hh
        refine Subgroup.closure_induction
          (fun a ha ↦ by
            rcases ha with rfl | rfl
            · exact ⟨cappedRot M (comp C), hρC, hincl_rot⟩
            · exact ⟨cappedInv M (comp C), hαC, hincl_inv⟩)
          ⟨1, GC.one_mem, fun _ ↦ rfl⟩
          (fun a b _ _ ⟨a', ha', hae⟩ ⟨b', hb', hbe⟩ ↦
            ⟨a' * b', GC.mul_mem ha' hb', fun z ↦ by
              rw [Perm.mul_apply, Perm.mul_apply, hae, hbe]⟩)
          (fun a _ ⟨a', ha', hae⟩ ↦ ⟨a'⁻¹, GC.inv_mem ha', fun z ↦ by
            apply a.injective
            rw [← hae (a'⁻¹ z)]
            have h1 : a' (a'⁻¹ z) = z := by
              rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
            have h2 : a (a⁻¹ (incl z)) = incl z := by
              rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
            rw [h1, h2]⟩) hh
      obtain ⟨g', hg', hge⟩ := hlift g hg
      refine ⟨⟨g'⁻¹, GC.inv_mem hg'⟩, ?_⟩
      apply MedDartSub.ext
      have h1 := hge (g'⁻¹ x)
      have hg'x : g' (g'⁻¹ x) = x := by
        rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
      rw [hg'x] at h1
      have h2 : g (incl (g'⁻¹ x)) = g (incl y) := by
        rw [← h1]; exact hgx.symm
      exact congrArg (fun p : MedDartSub M R ↦ p.val) (g.injective h2)
    rw [componentCount]
    obtain ⟨x₀⟩ := hne_sub
    refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b ↦ ?_⟩, ⟨Quotient.mk _ x₀⟩⟩
    obtain ⟨x, rfl⟩ := Quotient.exists_rep a
    obtain ⟨y, rfl⟩ := Quotient.exists_rep b
    obtain ⟨g, hg⟩ := hpre.exists_smul_eq y x
    exact Quotient.sound ⟨g, hg⟩
  have ⟨hb1, hχ1⟩ := boundaryCycleCount_eq_one_of_connected M (comp C) hCproper hCconn hCχ
  exact ⟨comp C, hcomp_sub C, ⟨hcomp_ne C, hCproper, ⟨hcomp_no_ref C, hcomp_no_pinch C⟩,
    hCcorn, hCcurv⟩, hCconn, hb1, hχ1⟩

end PolyhedralJordan

end SimpleGraph
